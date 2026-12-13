import Percolator.Verify.TypedRewardFullTrace

/-!
Persistent reward accounting and transaction execution over a public-key account database.
Each transaction owns its serialization. No account cursor is retained between transactions.

This module defines the execution relation independently of accounting certificates. Fresh input
readback and writable commit bridge persistent accounting to compiled accounting. Claim liveness
uses the current database invariant and explicit runtime prerequisites. Direct default-handler
burn and sink success includes native lamport movement without assuming successful CPI execution.

A concrete two-transaction witness settles one epoch and starts another after fresh serialization.
Ownership and full config-key binding exclude state/vault aliases. Receipt-list completeness
and signed settlement liveness remain proof obligations.
The imported non-native `SettleReady` sink certificate cannot certify native wSOL, so it is not
used to claim native settlement liveness.
-/
namespace Percolator.Verify.TypedRewardAccountDbTrace

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardTraceInv

/-- `Chain` is LeanSVM's persistent account database, including the clock and key consistency. -/
abbrev AccountDb := Chain

/-- Persistent identities only. Transaction-local account views never occur in this layout. -/
structure RewardDbLayout where
  progId : Pubkey
  cfgKey : Pubkey
  quoteVaultKey : Pubkey
  targetEscrowKey : Pubkey
  activeEpoch? : Option Pubkey
  activeReceipts : List Pubkey
  settledEpochs : List (Pubkey × List Pubkey)

/-- Total byte lookup with the same absent-account convention as transaction serialization. -/
def dbData (c : AccountDb) (key : Pubkey) : ByteArray :=
  (c.acctOrEmpty key).data

def dbWord (c : AccountDb) (key : Pubkey) (off : UInt64) : UInt64 :=
  byteArrayReadU64 (dbData c key) off.toNat

def dbByte (c : AccountDb) (key : Pubkey) (off : UInt64) : UInt8 :=
  byteArrayRead (dbData c key) off.toNat

def dbEpoch (c : AccountDb) (key : Pubkey) (receipts : List Pubkey) : Epoch :=
  ⟨(dbWord c key EpochOff.quotePot).toNat,
    (dbWord c key EpochOff.totalBids).toNat,
    (dbWord c key EpochOff.virtBids).toNat,
    (dbWord c key EpochOff.quotePaid).toNat,
    (dbWord c key EpochOff.claimedBids).toNat,
    (dbWord c key EpochOff.claimedQuote).toNat,
    receipts.map (fun r => (dbWord c r BidOff.amount).toNat)⟩

theorem dbEpoch_congr {c d : AccountDb} {ep : Pubkey} {rs : List Pubkey}
    (epoch : dbData d ep = dbData c ep)
    (receipts : ∀ rc ∈ rs, dbData d rc = dbData c rc) : dbEpoch d ep rs = dbEpoch c ep rs := by
  unfold dbEpoch
  simp only [dbWord, epoch]
  congr 1
  exact List.map_congr_left fun rc hr => by rw [receipts rc hr]

def RewardDbLayout.epochs (L : RewardDbLayout) (c : AccountDb) : List Epoch :=
  L.settledEpochs.map (fun p => dbEpoch c p.1 p.2)

def RewardDbLayout.liability (L : RewardDbLayout) (c : AccountDb) : Nat :=
  ((L.epochs c).map Epoch.remaining).sum

/-- All currently tracked receipt identities, across the active and settled epochs. -/
def RewardDbLayout.receipts (L : RewardDbLayout) : List Pubkey :=
  L.activeReceipts ++ L.settledEpochs.flatMap Prod.snd

/-- Persistent owner observations use the same absent-account convention as serialization. -/
def dbOwner (c : AccountDb) (key : Pubkey) : Pubkey :=
  (c.acctOrEmpty key).owner

/-- A full on-chain public key, rather than just its first word. -/
def dbPubkey (c : AccountDb) (key : Pubkey) (off : UInt64) : Pubkey :=
  ⟨dbWord c key off, dbWord c key (off + 8),
    dbWord c key (off + 16), dbWord c key (off + 24)⟩

/-- Ownership separates reward state from token accounts. Config bytes pin both vault identities. -/
structure RewardDbBinding (L : RewardDbLayout) (c : AccountDb) : Prop where
  notToken : L.progId ≠ splTokenProgId
  notToken2022 : L.progId ≠ splToken2022ProgId
  cfgOwner : dbOwner c L.cfgKey = L.progId
  quoteOwner : dbOwner c L.quoteVaultKey = splTokenProgId
  targetOwner : dbOwner c L.targetEscrowKey = splTokenProgId ∨
    dbOwner c L.targetEscrowKey = splToken2022ProgId
  activeOwner : ∀ ep, L.activeEpoch? = some ep → dbOwner c ep = L.progId
  settledOwner : ∀ p ∈ L.settledEpochs, dbOwner c p.1 = L.progId
  receiptOwner : ∀ rc ∈ L.receipts, dbOwner c rc = L.progId
  quoteKey : dbPubkey c L.cfgKey RewOff.quoteVault = L.quoteVaultKey
  targetKey : dbPubkey c L.cfgKey RewOff.targetEscrow = L.targetEscrowKey

/-- Agave ownership prevents reward-owned state from aliasing either token vault. -/
theorem RewardDbBinding.not_vault {L : RewardDbLayout} {c : AccountDb}
    (binding : RewardDbBinding L c) {key : Pubkey} (owner : dbOwner c key = L.progId) :
    key ≠ L.quoteVaultKey ∧ key ≠ L.targetEscrowKey := by
  constructor
  · intro same
    rw [same, binding.quoteOwner] at owner
    exact binding.notToken owner.symm
  · intro same
    rw [same] at owner
    rcases binding.targetOwner with token | token2022
    · exact binding.notToken (owner.symm.trans token)
    · exact binding.notToken2022 (owner.symm.trans token2022)

/-- Accounting is read directly from persistent bytes, independently of any transaction layout.
The two uniqueness fields prevent counting an epoch or a receipt twice. -/
structure RewardDbInv (L : RewardDbLayout) (c : AccountDb) : Prop where
  quoteBacking :
    (dbWord c L.cfgKey RewOff.activeQuote).toNat +
      (dbWord c L.cfgKey RewOff.rolloverQuote).toNat +
      (dbWord c L.cfgKey RewOff.pendingClaims).toNat ≤
        (dbWord c L.quoteVaultKey SPL_TOKEN_AMOUNT_OFF).toNat
  targetBacking : ∀ ep, L.activeEpoch? = some ep →
    (dbWord c ep EpochOff.totalBids).toNat ≤ (dbWord c L.targetEscrowKey SPL_TOKEN_AMOUNT_OFF).toNat
  activeOpen : ∀ ep, L.activeEpoch? = some ep → dbByte c ep EpochOff.settled = 0
  activeAccounting : ∀ ep, L.activeEpoch? = some ep →
    let e := dbEpoch c ep L.activeReceipts
    e.quotePot = (dbWord c L.cfgKey RewOff.activeQuote).toNat ∧
      e.claimedBids = 0 ∧ e.claimedQuote = 0 ∧ e.unclaimed.sum = e.totalBids
  inactive : L.activeEpoch? = none → dbWord c L.cfgKey RewOff.activeQuote = 0
  epochs : ∀ p ∈ L.settledEpochs,
    (dbEpoch c p.1 p.2).Inv ∧ dbByte c p.1 EpochOff.settled = 1
  pendingBacking : L.liability c ≤ (dbWord c L.cfgKey RewOff.pendingClaims).toNat
  epochDistinct : (L.activeEpoch?.toList ++ L.settledEpochs.map Prod.fst).Nodup
  receiptDistinct : L.receipts.Nodup
  inactiveReceipts : L.activeEpoch? = none → L.activeReceipts = []
  binding : RewardDbBinding L c

private theorem member_le_sum {a : Nat} {xs : List Nat} (h : a ∈ xs) : a ≤ xs.sum := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h
      simp only [List.sum_cons]
      omega

theorem RewardDbInv.epoch_backing {L : RewardDbLayout} {c : AccountDb} (h : RewardDbInv L c)
    {p : Pubkey × List Pubkey} (hp : p ∈ L.settledEpochs) :
    (dbEpoch c p.1 p.2).remaining ≤ (dbWord c L.cfgKey RewOff.pendingClaims).toNat := by
  have mem : dbEpoch c p.1 p.2 ∈ L.epochs c := List.mem_map_of_mem hp
  exact Nat.le_trans (member_le_sum (List.mem_map_of_mem mem)) h.pendingBacking

/-- The persistent invariant supplies the claim arithmetic without serializing any other receipt. -/
theorem RewardDbInv.claim_bounds {L : RewardDbLayout} {c : AccountDb} (h : RewardDbInv L c)
    {ep rc : Pubkey} {rs : List Pubkey} (hp : (ep, rs) ∈ L.settledEpochs) (hr : rc ∈ rs) :
    let e := dbEpoch c ep rs
    let b := (dbWord c rc BidOff.amount).toNat
    e.claimedBids + b ≤ e.totalBids ∧ e.claimedQuote + e.payout b ≤ e.quotePaid ∧
      e.payout b ≤ (dbWord c L.cfgKey RewOff.pendingClaims).toNat ∧
      e.payout b ≤ (dbWord c L.quoteVaultKey SPL_TOKEN_AMOUNT_OFF).toNat := by
  have member : (dbWord c rc BidOff.amount).toNat ∈ (dbEpoch c ep rs).unclaimed :=
    List.mem_map_of_mem hr
  have bounds := (h.epochs (ep, rs) hp).1.claim_bounds member
  have backing := h.epoch_backing hp
  have vault := h.quoteBacking
  dsimp only at bounds backing
  dsimp only
  exact ⟨bounds.1, bounds.2.1, by omega, by omega⟩

/-- Backing supplies both settlement bucket bounds and the target-token debit bound. -/
theorem RewardDbInv.settle_bounds {L : RewardDbLayout} {c : AccountDb} (h : RewardDbInv L c)
    {ep : Pubkey} (active : L.activeEpoch? = some ep) :
    let e := dbEpoch c ep L.activeReceipts
    let paid := epochQuotePaidNat e.quotePot e.totalBids e.virtBids
    (dbWord c L.cfgKey RewOff.rolloverQuote).toNat + (e.quotePot - paid) < 2 ^ 64 ∧
      (dbWord c L.cfgKey RewOff.pendingClaims).toNat + paid < 2 ^ 64 ∧
      e.totalBids ≤ (dbWord c L.targetEscrowKey SPL_TOKEN_AMOUNT_OFF).toNat := by
  have pot := (h.activeAccounting ep active).1
  have paid := (epochQuotePaid_le_pot (dbEpoch c ep L.activeReceipts).quotePot
    (dbEpoch c ep L.activeReceipts).totalBids (dbEpoch c ep L.activeReceipts).virtBids).1
  have backing := h.quoteBacking
  have fit := (dbWord c L.quoteVaultKey SPL_TOKEN_AMOUNT_OFF).toNat_lt
  dsimp only
  exact ⟨by omega, by omega, h.targetBacking ep active⟩

def RewardDbLayout.init (L : RewardDbLayout) : RewardDbLayout :=
  { L with activeEpoch? := none, activeReceipts := [], settledEpochs := [] }

def RewardDbLayout.start (L : RewardDbLayout) (ep : Pubkey) : RewardDbLayout :=
  { L with activeEpoch? := some ep, activeReceipts := [] }

def RewardDbLayout.bid (L : RewardDbLayout) (rc : Pubkey) : RewardDbLayout :=
  { L with activeReceipts := if rc ∈ L.activeReceipts then L.activeReceipts else rc :: L.activeReceipts }

def RewardDbLayout.settle (L : RewardDbLayout) (ep : Pubkey) : RewardDbLayout :=
  { L with activeEpoch? := none, activeReceipts := [], settledEpochs := (ep, L.activeReceipts) :: L.settledEpochs }

/-- Views are chosen afresh for one serialization. They are not retained by the database layout. -/
def RewardDbLayout.atViews (L : RewardDbLayout) (view : Pubkey → AccountView) : Layout :=
  { cfg := view L.cfgKey
    quoteVault := view L.quoteVaultKey
    targetEscrow := view L.targetEscrowKey
    activeEpoch := L.activeEpoch?.map view
    activeReceipts := L.activeReceipts.map view
    settledEpochs := L.settledEpochs.map (fun p => (view p.1, p.2.map view)) }

/-- Input read linkage for the finite accounting observations of a transaction. This is not an
accounting-effect certificate: it relates persistent bytes to their transaction-local reads. -/
structure RewardDbReadback (L : RewardDbLayout) (c : AccountDb)
    (view : Pubkey → AccountView) (s : SvmState) : Prop where
  activeQuote : s.readU64 ((view L.cfgKey).dataPtr + RewOff.activeQuote) =
    dbWord c L.cfgKey RewOff.activeQuote
  rollover : s.readU64 ((view L.cfgKey).dataPtr + RewOff.rolloverQuote) =
    dbWord c L.cfgKey RewOff.rolloverQuote
  pending : s.readU64 ((view L.cfgKey).dataPtr + RewOff.pendingClaims) =
    dbWord c L.cfgKey RewOff.pendingClaims
  quote : splBalance s (view L.quoteVaultKey) = dbWord c L.quoteVaultKey SPL_TOKEN_AMOUNT_OFF
  target : splBalance s (view L.targetEscrowKey) = dbWord c L.targetEscrowKey SPL_TOKEN_AMOUNT_OFF
  activeData : ∀ key, L.activeEpoch? = some key →
    readEpoch s (view key) (L.activeReceipts.map view) = dbEpoch c key L.activeReceipts
  activeFlag : ∀ key, L.activeEpoch? = some key →
    s.readU8 ((view key).dataPtr + EpochOff.settled) = dbByte c key EpochOff.settled
  settledData : ∀ p ∈ L.settledEpochs,
    readEpoch s (view p.1) (p.2.map view) = dbEpoch c p.1 p.2
  settledFlag : ∀ p ∈ L.settledEpochs,
    s.readU8 ((view p.1).dataPtr + EpochOff.settled) = dbByte c p.1 EpochOff.settled

/-- Persistent solvency supplies the compiled accounting invariant at the new serialization. -/
theorem RewardDbInv.atViews {L : RewardDbLayout} {c : AccountDb}
    {view : Pubkey → AccountView} {s : SvmState}
    (inv : RewardDbInv L c) (reads : RewardDbReadback L c view s) :
    RewardTraceInv (L.atViews view) s := by
  have active {ep : AccountView} (h : (L.atViews view).activeEpoch = some ep) :
      ∃ key, L.activeEpoch? = some key ∧ view key = ep :=
    Option.map_eq_some_iff.mp h
  have liability : (L.atViews view).liability s = L.liability c := by
    unfold Layout.liability Layout.epochs RewardDbLayout.liability RewardDbLayout.epochs
    simp only [RewardDbLayout.atViews, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    dsimp only [Function.comp_apply]
    rw [reads.settledData p hp]
  constructor
  · change (s.readU64 ((view L.cfgKey).dataPtr + RewOff.activeQuote)).toNat +
      (s.readU64 ((view L.cfgKey).dataPtr + RewOff.rolloverQuote)).toNat +
      (s.readU64 ((view L.cfgKey).dataPtr + RewOff.pendingClaims)).toNat ≤
        (splBalance s (view L.quoteVaultKey)).toNat
    rw [reads.activeQuote, reads.rollover, reads.pending, reads.quote]
    exact inv.quoteBacking
  · intro ep hp
    obtain ⟨key, hk, rfl⟩ := active hp
    have eq := reads.activeData key hk
    have total := congrArg Epoch.totalBids eq
    change (readEpoch s (view key) (L.activeReceipts.map view)).totalBids ≤ _
    rw [total, show (L.atViews view).targetEscrow = view L.targetEscrowKey from rfl, reads.target]
    exact inv.targetBacking key hk
  · intro ep hp
    obtain ⟨key, hk, rfl⟩ := active hp
    rw [reads.activeFlag key hk]
    exact inv.activeOpen key hk
  · intro ep hp
    obtain ⟨key, hk, rfl⟩ := active hp
    change let e := readEpoch s (view key) (L.activeReceipts.map view)
      e.quotePot = (s.readU64 ((view L.cfgKey).dataPtr + RewOff.activeQuote)).toNat ∧
        e.claimedBids = 0 ∧ e.claimedQuote = 0 ∧ e.unclaimed.sum = e.totalBids
    dsimp only
    rw [reads.activeData key hk]
    rw [reads.activeQuote]
    exact inv.activeAccounting key hk
  · intro hp
    have idle : L.activeEpoch? = none := Option.map_eq_none_iff.mp hp
    change s.readU64 ((view L.cfgKey).dataPtr + RewOff.activeQuote) = 0
    rw [reads.activeQuote]
    exact inv.inactive idle
  · intro p hp
    change p ∈ L.settledEpochs.map (fun p => (view p.1, p.2.map view)) at hp
    obtain ⟨original, member, eq⟩ := List.mem_map.mp hp
    subst p
    rw [reads.settledData original member, reads.settledFlag original member]
    exact inv.epochs original member
  · rw [liability]
    change L.liability c ≤ (s.readU64 ((view L.cfgKey).dataPtr + RewOff.pendingClaims)).toNat
    rw [reads.pending]
    exact inv.pendingBacking

/-- Persistent identity conditions, independent of account bytes and transaction cursors. -/
structure RewardDbShape (L : RewardDbLayout) : Prop where
  epochDistinct : (L.activeEpoch?.toList ++ L.settledEpochs.map Prod.fst).Nodup
  receiptDistinct : L.receipts.Nodup
  inactiveReceipts : L.activeEpoch? = none → L.activeReceipts = []

/-- A database invariant includes the identity conditions required after committing an opcode. -/
theorem RewardDbInv.shape {L : RewardDbLayout} {c : AccountDb} (inv : RewardDbInv L c) :
    RewardDbShape L :=
  ⟨inv.epochDistinct, inv.receiptDistinct, inv.inactiveReceipts⟩

/-- Read linkage transports the compiled accounting result back to persistent pubkey observations. -/
theorem RewardDbInv.of_atViews {L : RewardDbLayout} {c : AccountDb}
    {view : Pubkey → AccountView} {s : SvmState}
    (inv : RewardTraceInv (L.atViews view) s) (reads : RewardDbReadback L c view s)
    (shape : RewardDbShape L) (binding : RewardDbBinding L c) : RewardDbInv L c := by
  have liability : (L.atViews view).liability s = L.liability c := by
    unfold Layout.liability Layout.epochs RewardDbLayout.liability RewardDbLayout.epochs
    simp only [RewardDbLayout.atViews, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    dsimp only [Function.comp_apply]
    rw [reads.settledData p hp]
  constructor
  · have backing := inv.quoteBacking
    change (s.readU64 ((view L.cfgKey).dataPtr + RewOff.activeQuote)).toNat +
      (s.readU64 ((view L.cfgKey).dataPtr + RewOff.rolloverQuote)).toNat +
      (s.readU64 ((view L.cfgKey).dataPtr + RewOff.pendingClaims)).toNat ≤
        (splBalance s (view L.quoteVaultKey)).toNat at backing
    rw [reads.activeQuote, reads.rollover, reads.pending, reads.quote] at backing
    exact backing
  · intro key hk
    have active : (L.atViews view).activeEpoch = some (view key) := by
      change L.activeEpoch?.map view = some (view key)
      rw [hk]
      rfl
    have backing := inv.targetBacking (view key) active
    change (readEpoch s (view key) (L.activeReceipts.map view)).totalBids ≤
      (splBalance s (view L.targetEscrowKey)).toNat at backing
    rw [reads.activeData key hk, reads.target] at backing
    exact backing
  · intro key hk
    have active : (L.atViews view).activeEpoch = some (view key) := by
      change L.activeEpoch?.map view = some (view key)
      rw [hk]
      rfl
    have flag := inv.activeOpen (view key) active
    rw [reads.activeFlag key hk] at flag
    exact flag
  · intro key hk
    have active : (L.atViews view).activeEpoch = some (view key) := by
      change L.activeEpoch?.map view = some (view key)
      rw [hk]
      rfl
    have accounting := inv.activeAccounting (view key) active
    change let e := readEpoch s (view key) (L.activeReceipts.map view)
      e.quotePot = (s.readU64 ((view L.cfgKey).dataPtr + RewOff.activeQuote)).toNat ∧
        e.claimedBids = 0 ∧ e.claimedQuote = 0 ∧ e.unclaimed.sum = e.totalBids at accounting
    dsimp only at accounting
    rw [reads.activeData key hk, reads.activeQuote] at accounting
    exact accounting
  · intro idle
    have inactive : (L.atViews view).activeEpoch = none := by
      change L.activeEpoch?.map view = none
      rw [idle]
      rfl
    have zero := inv.inactive inactive
    change s.readU64 ((view L.cfgKey).dataPtr + RewOff.activeQuote) = 0 at zero
    rw [reads.activeQuote] at zero
    exact zero
  · intro p hp
    have member : (view p.1, p.2.map view) ∈ (L.atViews view).settledEpochs :=
      List.mem_map_of_mem hp
    have accounting := inv.epochs (view p.1, p.2.map view) member
    dsimp only at accounting
    rw [reads.settledData p hp, reads.settledFlag p hp] at accounting
    exact accounting
  · have backing := inv.pendingBacking
    change (L.atViews view).liability s ≤
      (s.readU64 ((view L.cfgKey).dataPtr + RewOff.pendingClaims)).toNat at backing
    rw [liability, reads.pending] at backing
    exact backing
  · exact shape.epochDistinct
  · exact shape.receiptDistinct
  · exact shape.inactiveReceipts
  · exact binding

/-- Every invocation carries a new account list, signer list and instruction buffer. -/
structure RewardDbTxn where
  metas : List TxAccMeta
  signers : List Pubkey
  ix : ByteArray

def RewardDbTxn.serialize (tx : RewardDbTxn) (L : RewardDbLayout) (c : AccountDb) : SvmState :=
  serializeTxWithCpi c tx.metas tx.signers tx.ix L.progId defaultCpiHandler

/-- A slot's identity comes from this transaction's metas and this transaction's database. -/
theorem RewardDbTxn.serialized_key (tx : RewardDbTxn) (L : RewardDbLayout) (c : AccountDb)
    (bounds : AgaveTxBounds c tx.metas tx.signers tx.ix) {j : Nat} (hj : j < tx.metas.length)
    (nondup : ((txAccSpecs c tx.metas tx.signers)[j]'(by
      rw [txAccSpecs_length]
      exact hj)).isDup = false) :
    accKey (tx.serialize L c) (accPtr ACC_MEM_LO (txAccSpecs c tx.metas tx.signers) j) =
      (tx.metas[j]'hj).key := by
  unfold RewardDbTxn.serialize
  rw [serializeTxWithCpi_default]
  exact ChainLiveness.serializeTx_slot_accKey (c := c) (metas := tx.metas) (signers := tx.signers)
    (ix := tx.ix) (progId := L.progId) bounds hj nondup

/-- Distinct keys can occupy transaction-local slots in consecutive serializations.
This is a serialization theorem, not a successful multi-dispatch witness. -/
theorem RewardDbTxn.reserializes_distinct_keys (tx₁ tx₂ : RewardDbTxn) (L : RewardDbLayout)
    (c d : AccountDb) (bounds₁ : AgaveTxBounds c tx₁.metas tx₁.signers tx₁.ix)
    (bounds₂ : AgaveTxBounds d tx₂.metas tx₂.signers tx₂.ix)
    {i j : Nat} (hi : i < tx₁.metas.length) (hj : j < tx₂.metas.length)
    (nd₁ : ((txAccSpecs c tx₁.metas tx₁.signers)[i]'(by
      rw [txAccSpecs_length]
      exact hi)).isDup = false)
    (nd₂ : ((txAccSpecs d tx₂.metas tx₂.signers)[j]'(by
      rw [txAccSpecs_length]
      exact hj)).isDup = false)
    (different : (tx₁.metas[i]'hi).key ≠ (tx₂.metas[j]'hj).key) :
    accKey (tx₁.serialize L c) (accPtr ACC_MEM_LO (txAccSpecs c tx₁.metas tx₁.signers) i) ≠
      accKey (tx₂.serialize L d) (accPtr ACC_MEM_LO (txAccSpecs d tx₂.metas tx₂.signers) j) := by
  rw [tx₁.serialized_key L c bounds₁ hi nd₁, tx₂.serialized_key L d bounds₂ hj nd₂]
  exact different

def RewardDbTxn.execute (tx : RewardDbTxn) (L : RewardDbLayout) (c : AccountDb) : AccountDb :=
  executeChainTxnWithCpi c L.progId RewardModule.dispatch tx.metas tx.signers tx.ix defaultCpiHandler

/-- Read a persistent word through this transaction's freshly serialized non-duplicate slot. -/
theorem RewardDbTxn.serialized_word (tx : RewardDbTxn) (L : RewardDbLayout) (c : AccountDb)
    (bounds : AgaveTxBounds c tx.metas tx.signers tx.ix) {j : Nat} (hj : j < tx.metas.length)
    (nondup : ((txAccSpecs c tx.metas tx.signers)[j]'(by
      rw [txAccSpecs_length]
      exact hj)).isDup = false)
    {acct : ChainAcct} (existsAcct : c.accts (tx.metas[j]'hj).key = some acct)
    (off : UInt64) (fits : off.toNat + 8 ≤ acct.data.size) :
    (tx.serialize L c).readU64
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c tx.metas tx.signers) j) + off) =
      dbWord c (tx.metas[j]'hj).key off := by
  unfold RewardDbTxn.serialize
  rw [serializeTxWithCpi_default]
  have readback := ChainLiveness.serializeTx_slot_readU64_at c tx.metas tx.signers tx.ix L.progId
    bounds hj nondup existsAcct off fits
  unfold dbWord dbData Chain.acctOrEmpty
  rw [existsAcct]
  exact readback

/-- Settled flags and account tags have the same transaction-local readback as accounting words. -/
theorem RewardDbTxn.serialized_byte (tx : RewardDbTxn) (L : RewardDbLayout) (c : AccountDb)
    (bounds : AgaveTxBounds c tx.metas tx.signers tx.ix) {j : Nat} (hj : j < tx.metas.length)
    (nondup : ((txAccSpecs c tx.metas tx.signers)[j]'(by
      rw [txAccSpecs_length]
      exact hj)).isDup = false)
    {acct : ChainAcct} (existsAcct : c.accts (tx.metas[j]'hj).key = some acct)
    (off : UInt64) (fits : off.toNat < acct.data.size) :
    (tx.serialize L c).readU8
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c tx.metas tx.signers) j) + off) =
      dbByte c (tx.metas[j]'hj).key off := by
  unfold RewardDbTxn.serialize
  rw [serializeTxWithCpi_default]
  have readback := ChainLiveness.serializeTx_slot_readU8_at c tx.metas tx.signers tx.ix L.progId
    bounds hj nondup existsAcct off fits
  unfold dbByte dbData Chain.acctOrEmpty
  rw [existsAcct]
  exact readback

/-- A compiled post-state word survives writable commit when the slot owner and length are framed. -/
theorem RewardDbTxn.committed_word (tx : RewardDbTxn) (L : RewardDbLayout) (c : AccountDb)
    (post : SvmState) (bounds : AgaveTxBounds c tx.metas tx.signers tx.ix)
    {key : Pubkey} {acct : ChainAcct} (existsAcct : c.accts key = some acct)
    {j : Nat} (hj : j < tx.metas.length) (keyEq : (tx.metas[j]'hj).key = key)
    (nondup : ((txAccSpecs c tx.metas tx.signers)[j]'(by
      rw [txAccSpecs_length]
      exact hj)).isDup = false)
    (writable : (tx.metas[j]'hj).isWritable = true)
    (metadata : ∀ x, inSlotOwnerDataLen
      (accPtr ACC_MEM_LO (txAccSpecs c tx.metas tx.signers) j) x →
      post.mem x = (tx.serialize L c).mem x)
    (off : UInt64) (fits : off.toNat + 8 ≤ acct.data.size) :
    dbWord (commitTx c tx.metas tx.signers post) key off =
      post.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c tx.metas tx.signers) j) + off) := by
  have metadata' : ∀ x, inSlotOwnerDataLen
      (accPtr ACC_MEM_LO (txAccSpecs c tx.metas tx.signers) j) x →
      post.mem x = (serializeTx c tx.metas tx.signers tx.ix L.progId).mem x := by
    simpa only [RewardDbTxn.serialize, serializeTxWithCpi_default] using metadata
  obtain ⟨nextAcct, present, _, _, readback⟩ :=
    ChainLiveness.commitTx_writable_slot_u64 c tx.metas tx.signers tx.ix L.progId post
      bounds existsAcct hj keyEq nondup writable metadata' off fits rfl
  unfold dbWord dbData Chain.acctOrEmpty
  rw [present]
  exact readback

/-- Writable commit also preserves byte observations, including the settled flag. -/
theorem RewardDbTxn.committed_byte (tx : RewardDbTxn) (L : RewardDbLayout) (c : AccountDb)
    (post : SvmState) (bounds : AgaveTxBounds c tx.metas tx.signers tx.ix)
    {key : Pubkey} {acct : ChainAcct} (existsAcct : c.accts key = some acct)
    {j : Nat} (hj : j < tx.metas.length) (keyEq : (tx.metas[j]'hj).key = key)
    (nondup : ((txAccSpecs c tx.metas tx.signers)[j]'(by
      rw [txAccSpecs_length]
      exact hj)).isDup = false)
    (writable : (tx.metas[j]'hj).isWritable = true)
    (metadata : ∀ x, inSlotOwnerDataLen
      (accPtr ACC_MEM_LO (txAccSpecs c tx.metas tx.signers) j) x →
      post.mem x = (tx.serialize L c).mem x)
    (off : UInt64) (fits : off.toNat < acct.data.size) :
    dbByte (commitTx c tx.metas tx.signers post) key off =
      post.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c tx.metas tx.signers) j) + off) := by
  have metadata' : ∀ x, inSlotOwnerDataLen
      (accPtr ACC_MEM_LO (txAccSpecs c tx.metas tx.signers) j) x →
      post.mem x = (serializeTx c tx.metas tx.signers tx.ix L.progId).mem x := by
    simpa only [RewardDbTxn.serialize, serializeTxWithCpi_default] using metadata
  have writableKey : metaIsWritable tx.metas key = true := by
    rw [← keyEq]
    exact ChainLiveness.metaIsWritable_of_getElem tx.metas hj writable
  obtain ⟨nextAcct, present, _, _, _, bytes, _, _, _, _⟩ :=
    commitTx_writable_slot_read c tx.metas tx.signers tx.ix L.progId post key acct bounds
      existsAcct j hj keyEq nondup writableKey
      (fun x hx => metadata' x (Or.inl hx)) (fun x hx => metadata' x (Or.inr hx))
  unfold dbByte dbData Chain.acctOrEmpty
  rw [present]
  have readback := bytes off.toNat fits
  rw [UInt64.ofNat_toNat] at readback
  exact readback

/-- Read-only and omitted pubkeys retain all persistent bytes after writable commit. -/
theorem RewardDbTxn.committed_readonly (tx : RewardDbTxn) (c : AccountDb) (post : SvmState)
    {key : Pubkey} (readonly : metaIsWritable tx.metas key = false) :
    dbData (commitTx c tx.metas tx.signers post) key = dbData c key := by
  unfold dbData Chain.acctOrEmpty
  rw [commitTx_readOnly_eq c tx.metas tx.signers post readonly]

/-- A successful real dispatch followed by writable-account commit. No post-invariant is assumed. -/
def RewardDbTxn.Succeeds (tx : RewardDbTxn) (L : RewardDbLayout) (c d : AccountDb) : Prop :=
  (tx.metas[0]?).map TxAccMeta.key = some L.cfgKey ∧
  ∃ post, RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post ∧
    d = commitTx c tx.metas tx.signers post

theorem RewardDbTxn.Succeeds.execute {tx : RewardDbTxn} {L : RewardDbLayout} {c d : AccountDb}
    (run : tx.Succeeds L c d) : tx.execute L c = d := by
  obtain ⟨_, post, run, rfl⟩ := run
  unfold RewardDbTxn.execute executeChainTxnWithCpi
  change (match RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) with
    | .ok () s => commitTx c tx.metas tx.signers s
    | .err _ _ => c) = _
  rw [run]

/-- The five compiled accounting discharges can cross a writable commit, provided the transaction
readback and persistent identity conditions have been established. No database post-invariant is assumed. -/
theorem RewardDbTxn.compiled_preserves_inv {tx : RewardDbTxn} {L L' : RewardDbLayout} {c : AccountDb}
    {view nextView : Pubkey → AccountView} {post : SvmState}
    (inv : RewardDbInv L c) (before : RewardDbReadback L c view (tx.serialize L c))
    (compiled : Percolator.Verify.TypedRewardFullTrace.FullCompiledRewardStep
      (L.atViews view) (tx.serialize L c) (L'.atViews nextView) post)
    (after : RewardDbReadback L' (commitTx c tx.metas tx.signers post) nextView post)
    (shape : RewardDbShape L')
    (binding : RewardDbBinding L' (commitTx c tx.metas tx.signers post)) :
    RewardDbInv L' (commitTx c tx.metas tx.signers post) := by
  have input := inv.atViews before
  have trace :=
    (Percolator.Verify.TypedRewardFullTrace.FullCompiledRewardTrace.refl _ _).step compiled
  have output := Percolator.Verify.TypedRewardFullTrace.fullCompiledRewardTrace_preserves_inv input trace
  exact RewardDbInv.of_atViews output after shape binding

open Percolator.Verify.TypedRewardCompiledTrace
open Percolator.Verify.TypedRewardClaimTail

/-- Claim liveness uses the current database invariant, without a trace back to initialization.
All readiness premises describe input reads, account geometry, or the CPI authority. -/
theorem rewardDbTrace_claimQuote_liveness {L : RewardDbLayout} {cN : AccountDb} {tx : RewardDbTxn}
    {view : Pubkey → AccountView} {ep rc bd au dt qm tp : AccountView}
    {before after : List (AccountView × List AccountView)} {pre rest : List AccountView}
    (inv : RewardDbInv L cN) (reads : RewardDbReadback L cN view (tx.serialize L cN))
    (cfgMeta : (tx.metas[0]?).map TxAccMeta.key = some L.cfgKey)
    (inputs : CompiledClaimInput (tx.serialize L cN) (L.atViews view)
      ep rc bd au dt qm tp before after pre rest) :
    ∃ post, RewardModule.dispatch ACC_MEM_LO (tx.serialize L cN) = .ok () post ∧
      tx.Succeeds L cN (commitTx cN tx.metas tx.signers post) ∧
      tx.execute L cN = commitTx cN tx.metas tx.signers post ∧
      ClaimPost (view L.cfgKey) ep rc bd (view L.quoteVaultKey) dt (tx.serialize L cN) post := by
  have h := inv.atViews reads
  have epoch : (ep, pre ++ rc :: rest) ∈ (L.atViews view).settledEpochs := by
    rw [inputs.accounts.split]
    exact List.mem_append_right _ List.mem_cons_self
  have receipt : rc ∈ pre ++ rc :: rest := List.mem_append_right _ List.mem_cons_self
  obtain ⟨post, handler, effect⟩ := handleClaimQuote_exists_from_inv h epoch receipt
    inputs.valid inputs.len inputs.h0 inputs.h1 inputs.h2 inputs.h3 inputs.h4 inputs.h5 inputs.h6
    inputs.h7 inputs.h8 inputs.G inputs.room inputs.lam inputs.denomFit inputs.credit inputs.spl0
    inputs.base inputs.linked inputs.callerLen inputs.pda inputs.off
  have run := (compiled_claim_iff inputs.entry).mpr handler
  have succeeds : tx.Succeeds L cN (commitTx cN tx.metas tx.signers post) :=
    ⟨cfgMeta, post, run, rfl⟩
  exact ⟨post, run, succeeds, succeeds.execute, effect⟩

/-- External donations increase vault balances while preserving all other persistent data reads. -/
structure RewardDbDonation (L : RewardDbLayout) (c d : AccountDb) : Prop where
  vaultData : ∀ key, (key = L.quoteVaultKey ∨ key = L.targetEscrowKey) →
    ∀ i, (i < 64 ∨ 72 ≤ i) → byteArrayRead (dbData d key) i = byteArrayRead (dbData c key) i
  other : ∀ key, key ≠ L.quoteVaultKey → key ≠ L.targetEscrowKey → dbData d key = dbData c key
  quote : (dbWord c L.quoteVaultKey SPL_TOKEN_AMOUNT_OFF).toNat ≤
    (dbWord d L.quoteVaultKey SPL_TOKEN_AMOUNT_OFF).toNat
  target : (dbWord c L.targetEscrowKey SPL_TOKEN_AMOUNT_OFF).toNat ≤
    (dbWord d L.targetEscrowKey SPL_TOKEN_AMOUNT_OFF).toNat
  accounting : ∀ key, key = L.cfgKey ∨ key ∈ L.activeEpoch?.toList ∨
    key ∈ L.settledEpochs.map Prod.fst ∨ key ∈ L.receipts → dbData d key = dbData c key
  slotMono : c.slot ≤ d.slot
  owners : ∀ key, dbOwner d key = dbOwner c key

private theorem RewardDbDonation.active_epoch_eq {L : RewardDbLayout} {c d : AccountDb}
    (increase : RewardDbDonation L c d) {ep : Pubkey} (active : L.activeEpoch? = some ep) :
    dbEpoch d ep L.activeReceipts = dbEpoch c ep L.activeReceipts := by
  apply dbEpoch_congr
  · apply increase.accounting ep
    exact Or.inr (Or.inl (by simp only [active, Option.toList_some, List.mem_singleton]))
  · intro rc hr
    apply increase.accounting rc
    exact Or.inr (Or.inr (Or.inr (List.mem_append_left _ hr)))

private theorem RewardDbDonation.settled_epoch_eq {L : RewardDbLayout} {c d : AccountDb}
    (increase : RewardDbDonation L c d) {p : Pubkey × List Pubkey} (hp : p ∈ L.settledEpochs) :
    dbEpoch d p.1 p.2 = dbEpoch c p.1 p.2 := by
  apply dbEpoch_congr
  · exact increase.accounting p.1 (Or.inr (Or.inr (Or.inl (List.mem_map_of_mem hp))))
  · intro rc hr
    apply increase.accounting rc
    apply Or.inr
    apply Or.inr
    apply Or.inr
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, hr⟩)

/-- Unsolicited vault deposits preserve reward solvency and every tracked receipt obligation. -/
theorem RewardDbDonation.preserves_inv {L : RewardDbLayout} {c d : AccountDb}
    (increase : RewardDbDonation L c d) (h : RewardDbInv L c) : RewardDbInv L d := by
  have cfgData := increase.accounting L.cfgKey (Or.inl rfl)
  have cfg (off : UInt64) : dbWord d L.cfgKey off = dbWord c L.cfgKey off := by
    unfold dbWord
    rw [cfgData]
  have activeData (ep : Pubkey) (active : L.activeEpoch? = some ep) :
      dbData d ep = dbData c ep :=
    increase.accounting ep (Or.inr (Or.inl (by
      simp only [active, Option.toList_some, List.mem_singleton])))
  have settledData (p : Pubkey × List Pubkey) (hp : p ∈ L.settledEpochs) :
      dbData d p.1 = dbData c p.1 :=
    increase.accounting p.1 (Or.inr (Or.inr (Or.inl (List.mem_map_of_mem hp))))
  have liability : L.liability d = L.liability c := by
    unfold RewardDbLayout.liability RewardDbLayout.epochs
    congr 2
    exact List.map_congr_left fun p hp => by rw [increase.settled_epoch_eq hp]
  constructor
  · rw [cfg, cfg, cfg]
    exact Nat.le_trans h.quoteBacking increase.quote
  · intro ep active
    have total : dbWord d ep EpochOff.totalBids = dbWord c ep EpochOff.totalBids := by
      unfold dbWord
      rw [activeData ep active]
    rw [total]
    exact Nat.le_trans (h.targetBacking ep active) increase.target
  · intro ep active
    unfold dbByte
    rw [activeData ep active]
    exact h.activeOpen ep active
  · intro ep active
    rw [increase.active_epoch_eq active, cfg]
    exact h.activeAccounting ep active
  · intro inactive
    rw [cfg]
    exact h.inactive inactive
  · intro p hp
    rw [increase.settled_epoch_eq hp]
    have flag : dbByte d p.1 EpochOff.settled = dbByte c p.1 EpochOff.settled := by
      unfold dbByte
      rw [settledData p hp]
    rw [flag]
    exact h.epochs p hp
  · rw [liability, cfg]
    exact h.pendingBacking
  · exact h.epochDistinct
  · exact h.receiptDistinct
  · exact h.inactiveReceipts
  · refine ⟨h.binding.notToken, h.binding.notToken2022, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [increase.owners]
      exact h.binding.cfgOwner
    · rw [increase.owners]
      exact h.binding.quoteOwner
    · rw [increase.owners]
      exact h.binding.targetOwner
    · intro ep active
      rw [increase.owners]
      exact h.binding.activeOwner ep active
    · intro p hp
      rw [increase.owners]
      exact h.binding.settledOwner p hp
    · intro rc hr
      rw [increase.owners]
      exact h.binding.receiptOwner rc hr
    · unfold dbPubkey
      simp only [cfg]
      exact h.binding.quoteKey
    · unfold dbPubkey
      simp only [cfg]
      exact h.binding.targetKey

/-- The dependency names its strict Agave contract `CpiPolicyAgaveStrict`. -/
abbrev CpiAgaveStrict := CpiPolicyAgaveStrict

/-- Bind the accounting slots to persistent identities before running a compiled opcode.
Only the vault slots actually consumed by an opcode are required. -/
structure RewardDbTxn.Bound (tx : RewardDbTxn) (L : RewardDbLayout) (c : AccountDb) : Prop where
  bounds : AgaveTxBounds c tx.metas tx.signers tx.ix
  cfg : (tx.metas[0]?).map TxAccMeta.key = some L.cfgKey
  initQuote : byteArrayRead tx.ix 0 = 0 →
    (tx.metas[7]?).map TxAccMeta.key = some L.quoteVaultKey
  initTarget : byteArrayRead tx.ix 0 = 0 →
    (tx.metas[10]?).map TxAccMeta.key = some L.targetEscrowKey
  startQuote : byteArrayRead tx.ix 0 = 1 →
    (tx.metas[7]?).map TxAccMeta.key = some L.quoteVaultKey
  bidTarget : byteArrayRead tx.ix 0 = 2 →
    (tx.metas[5]?).map TxAccMeta.key = some L.targetEscrowKey
  settleTarget : byteArrayRead tx.ix 0 = 3 →
    (tx.metas[3]?).map TxAccMeta.key = some L.targetEscrowKey
  claimQuote : byteArrayRead tx.ix 0 = 4 →
    (tx.metas[5]?).map TxAccMeta.key = some L.quoteVaultKey
  cpi : CpiAgaveStrict L.progId defaultCpiHandler

/-- Successful opcodes use freshly serialized transactions. Account order is local to each step.
Slot binding and strict Agave CPI policy are explicit. Receipt-list completeness is not assumed. -/
inductive RewardDbStep : RewardDbLayout → AccountDb → RewardDbLayout → AccountDb → Prop
  | init {L : RewardDbLayout} {c d : AccountDb} {tx : RewardDbTxn}
      (opcode : byteArrayRead tx.ix 0 = 0) (bound : tx.Bound L c) (run : tx.Succeeds L c d) :
      RewardDbStep L c L.init d
  | startEpoch {L : RewardDbLayout} {c d : AccountDb} {tx : RewardDbTxn} (epKey : Pubkey)
      (idle : L.activeEpoch? = none) (fresh : epKey ∉ L.settledEpochs.map Prod.fst)
      (epochMeta : (tx.metas[1]?).map TxAccMeta.key = some epKey)
      (opcode : byteArrayRead tx.ix 0 = 1) (bound : tx.Bound L c) (run : tx.Succeeds L c d) :
      RewardDbStep L c (L.start epKey) d
  | submitBid {L : RewardDbLayout} {c d : AccountDb} {tx : RewardDbTxn}
      (epKey rcKey : Pubkey) (active : L.activeEpoch? = some epKey)
      (epochMeta : (tx.metas[1]?).map TxAccMeta.key = some epKey)
      (receiptMeta : (tx.metas[2]?).map TxAccMeta.key = some rcKey)
      (opcode : byteArrayRead tx.ix 0 = 2) (bound : tx.Bound L c) (run : tx.Succeeds L c d) :
      RewardDbStep L c (L.bid rcKey) d
  | settleEpoch {L : RewardDbLayout} {c d : AccountDb} {tx : RewardDbTxn}
      (epKey : Pubkey) (active : L.activeEpoch? = some epKey)
      (epochMeta : (tx.metas[1]?).map TxAccMeta.key = some epKey)
      (opcode : byteArrayRead tx.ix 0 = 3) (bound : tx.Bound L c) (run : tx.Succeeds L c d) :
      RewardDbStep L c (L.settle epKey) d
  | claimQuote {L : RewardDbLayout} {c d : AccountDb} {tx : RewardDbTxn} (epKey rcKey : Pubkey)
      (before after : List (Pubkey × List Pubkey)) (pre rest : List Pubkey)
      (split : L.settledEpochs = before ++ (epKey, pre ++ rcKey :: rest) :: after)
      (epochMeta : (tx.metas[1]?).map TxAccMeta.key = some epKey)
      (receiptMeta : (tx.metas[2]?).map TxAccMeta.key = some rcKey)
      (opcode : byteArrayRead tx.ix 0 = 4) (bound : tx.Bound L c) (run : tx.Succeeds L c d) :
      RewardDbStep L c { L with settledEpochs := before ++ (epKey, pre ++ rest) :: after } d
  | revert {L : RewardDbLayout} {c : AccountDb} {tx : RewardDbTxn} (code : UInt64) (failed : SvmState)
      (bound : tx.Bound L c)
      (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .err code failed) :
      RewardDbStep L c L c
  | slot (L : RewardDbLayout) (c : AccountDb) (next : UInt64) (mono : c.slot ≤ next) :
      RewardDbStep L c L { c with slot := next }
  | donation {L : RewardDbLayout} {c d : AccountDb} (increase : RewardDbDonation L c d) : RewardDbStep L c L d

inductive RewardDbTrace : RewardDbLayout → AccountDb → RewardDbLayout → AccountDb → Prop
  | refl (L : RewardDbLayout) (c : AccountDb) : RewardDbTrace L c L c
  | step {L₀ L₁ L₂ : RewardDbLayout} {c d e : AccountDb} :
      RewardDbTrace L₀ c L₁ d → RewardDbStep L₁ d L₂ e → RewardDbTrace L₀ c L₂ e

theorem RewardDbTrace.append {L₀ L₁ L₂ : RewardDbLayout} {c d e : AccountDb}
    (first : RewardDbTrace L₀ c L₁ d) (second : RewardDbTrace L₁ d L₂ e) :
    RewardDbTrace L₀ c L₂ e := by
  induction second with
  | refl => exact first
  | step _ step ih => exact (ih first).step step

/-- Slot changes cannot affect byte-based reward accounting. -/
theorem RewardDbInv.slot {L : RewardDbLayout} {c : AccountDb} (h : RewardDbInv L c) (next : UInt64) :
    RewardDbInv L { c with slot := next } :=
  ⟨h.quoteBacking, h.targetBacking, h.activeOpen, h.activeAccounting, h.inactive,
    h.epochs, h.pendingBacking, h.epochDistinct, h.receiptDistinct, h.inactiveReceipts,
    ⟨h.binding.notToken, h.binding.notToken2022, h.binding.cfgOwner, h.binding.quoteOwner,
      h.binding.targetOwner, h.binding.activeOwner, h.binding.settledOwner, h.binding.receiptOwner,
      h.binding.quoteKey, h.binding.targetKey⟩⟩

/-- Failed dispatches roll back the persistent database, including every account's lamports. -/
theorem RewardDbTxn.revert {tx : RewardDbTxn} {L : RewardDbLayout} {c : AccountDb}
    {code : UInt64} {failed : SvmState}
    (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .err code failed) :
    tx.execute L c = c := by
  unfold RewardDbTxn.execute executeChainTxnWithCpi
  change (match RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) with
    | .ok () s => commitTx c tx.metas tx.signers s
    | .err _ _ => c) = _
  rw [run]

/-- The current sink certificate is inconsistent with a native SPL source account. -/
theorem sinkIn_excludes_native {s : SvmState} {cfg esc tm tp au sink : AccountView} {tot : UInt64}
    (input : Percolator.Verify.TypedRewardSettleAndTrace.SinkIn s cfg esc tm tp au sink tot)
    (native : s.readU32 (esc.dataPtr + 109) ≠ 0) : False :=
  native input.spl.sourceNonNative

/-- SPL v1 dispatch is selected by the four program-key words, independently of account data. -/
private theorem spl_program_flags {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (program : isSplTokenV1Inv mem inv) :
    ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false ∧
    (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
      memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
      memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
      memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by
  rcases program with ⟨w0, w1, w2, w3⟩
  rw [w0, w1, w2, w3]
  decide

/-- Owner-authorized burn inputs at the runtime CPI boundary. Supply backing is a separate
prerequisite from the reward invariant's escrow backing. No execution result is assumed. -/
structure BurnCpiInput (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint auth : CpiAccountInfo) (amount : UInt64) : Prop where
  program : isSplTokenV1Inv mem inv
  length : 9 ≤ inv.dataLen
  opcode : mem inv.dataPtr = 8
  infos : inv.infos = [src, mint, auth]
  amountEq : memReadU64 mem (inv.dataPtr + 1) = amount
  sourceWritable : cpiCalleeIsWritable mem inv 0 src = true
  mintWritable : cpiCalleeIsWritable mem inv 1 mint = true
  authoritySigner : cpiCalleeIsSigner mem inv 2 auth = true
  sourceOwner : memEq32 mem src.ownerPtr inv.progKeyPtr = true
  mintOwner : memEq32 mem mint.ownerPtr inv.progKeyPtr = true
  sourceSize : src.dataLen = 165
  mintSize : mint.dataLen = 82
  mintInitialized : mem (mint.dataPtr + 45) = 1
  sourceInitialized : mem (src.dataPtr + 108) = 1
  sourceNonNative : memReadU32 mem (src.dataPtr + 109) = 0
  sourceMint : memEq32 mem src.dataPtr mint.keyPtr = true
  authorityOwner : memEq32 mem (src.dataPtr + 32) auth.keyPtr = true
  noMatchingDelegate : (memReadU32 mem (src.dataPtr + 72) == 1 &&
    memEq32 mem (src.dataPtr + 76) auth.keyPtr) = false
  debit : amount.toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat
  supply : amount.toNat ≤ (memReadU64 mem (mint.dataPtr + 36)).toNat

/-- Constructive non-native burn success under the actual default runtime handler. -/
theorem burnCpi_succeeds {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {src mint auth : CpiAccountInfo} {amount : UInt64}
    (input : BurnCpiInput mem inv src mint auth amount) :
    defaultCpiHandler mem inv = (0,
      memWriteU64 (memWriteU64 mem (src.dataPtr + 64)
        (memReadU64 mem (src.dataPtr + 64) - amount))
        (mint.dataPtr + 36) (memReadU64 mem (mint.dataPtr + 36) - amount)) := by
  have flags := spl_program_flags input.program
  have len := UInt64.le_iff_toNat_le.mp input.length
  have len1 : ¬ inv.dataLen < 1 := by
    intro lt
    have := UInt64.lt_iff_toNat_lt.mp lt
    change inv.dataLen.toNat < 1 at this
    change 9 ≤ inv.dataLen.toNat at len
    omega
  have len9 : ¬ inv.dataLen < 9 := UInt64.not_lt.mpr input.length
  have debit : ¬ memReadU64 mem (src.dataPtr + 64) < amount := by
    intro lt
    have := UInt64.lt_iff_toNat_lt.mp lt
    have := input.debit
    omega
  have supply : ¬ memReadU64 mem (mint.dataPtr + 36) < amount := by
    intro lt
    have := UInt64.lt_iff_toNat_lt.mp lt
    have := input.supply
    omega
  unfold defaultCpiHandler
  simp only [flags.1, flags.2, len1, input.opcode, input.infos, len9, input.amountEq,
    input.sourceWritable, input.mintWritable, input.authoritySigner, input.sourceOwner,
    input.mintOwner, input.sourceSize, input.mintSize, input.mintInitialized,
    input.sourceInitialized, input.sourceNonNative, input.sourceMint, input.authorityOwner,
    input.noMatchingDelegate, debit, supply, Bool.false_eq_true, Bool.not_true,
    Bool.false_and, Bool.false_or, decide_false, bne_self_eq_false, beq_self_eq_true,
    ↓reduceIte, show ((8 : UInt8) == 3) = false by decide,
    show ((8 : UInt8) == 12) = false by decide, show ((8 : UInt8) == 7) = false by decide]

/-- The explicit result of an owner-authorized transfer, before native lamport movement. -/
def sinkTokenMem (mem : UInt64 → UInt8) (src dst : CpiAccountInfo) (amount : UInt64) : UInt64 → UInt8 :=
  let debited := memWriteU64 mem (src.dataPtr + 64) (memReadU64 mem (src.dataPtr + 64) - amount)
  memWriteU64 debited (dst.dataPtr + 64) (memReadU64 debited (dst.dataPtr + 64) + amount)

/-- TransferChecked inputs allowing native and non-native sources. Native lamport checks are
stated on an explicit function of the input memory, so they assume no successful CPI. -/
structure SinkCpiInput (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo) (amount : UInt64) : Prop where
  program : isSplTokenV1Inv mem inv
  length : 10 ≤ inv.dataLen
  opcode : mem inv.dataPtr = 12
  infos : inv.infos = [src, mint, dst, auth]
  amountEq : memReadU64 mem (inv.dataPtr + 1) = amount
  sourceWritable : cpiCalleeIsWritable mem inv 0 src = true
  destWritable : cpiCalleeIsWritable mem inv 2 dst = true
  authoritySigner : cpiCalleeIsSigner mem inv 3 auth = true
  sourceOwner : memEq32 mem src.ownerPtr inv.progKeyPtr = true
  mintOwner : memEq32 mem mint.ownerPtr inv.progKeyPtr = true
  destOwner : memEq32 mem dst.ownerPtr inv.progKeyPtr = true
  sourceSize : src.dataLen = 165
  mintSize : mint.dataLen = 82
  destSize : dst.dataLen = 165
  mintInitialized : mem (mint.dataPtr + 45) = 1
  decimals : mem (mint.dataPtr + 44) = mem (inv.dataPtr + 9)
  sourceInitialized : mem (src.dataPtr + 108) = 1
  destInitialized : mem (dst.dataPtr + 108) = 1
  sourceMint : memEq32 mem src.dataPtr mint.keyPtr = true
  destMint : memEq32 mem src.dataPtr dst.dataPtr = true
  nativeMatch : (memReadU32 mem (src.dataPtr + 109) != 0) =
    (memReadU32 mem (dst.dataPtr + 109) != 0)
  authorityOwner : memEq32 mem (src.dataPtr + 32) auth.keyPtr = true
  noMatchingDelegate : (memReadU32 mem (src.dataPtr + 72) == 1 &&
    memEq32 mem (src.dataPtr + 76) auth.keyPtr) = false
  distinct : memEq32 mem src.keyPtr dst.keyPtr = false
  debit : amount.toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat
  credit : (memReadU64 (memWriteU64 mem (src.dataPtr + 64)
    (memReadU64 mem (src.dataPtr + 64) - amount)) (dst.dataPtr + 64)).toNat + amount.toNat < 2 ^ 64
  nativeDebit : memReadU32 mem (src.dataPtr + 109) ≠ 0 →
    amount.toNat ≤ (memReadU64 (sinkTokenMem mem src dst amount) src.lamportsPtr).toNat
  nativeCredit : memReadU32 mem (src.dataPtr + 109) ≠ 0 →
    (memReadU64 (sinkTokenMem mem src dst amount) dst.lamportsPtr).toNat + amount.toNat < 2 ^ 64

/-- Constructive sink success for both SPL tokens and native wSOL. The native branch moves
lamports as well as token amounts, using the actual default handler. -/
theorem sinkCpi_succeeds {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {src mint dst auth : CpiAccountInfo} {amount : UInt64}
    (input : SinkCpiInput mem inv src mint dst auth amount) :
    let tokens := sinkTokenMem mem src dst amount
    defaultCpiHandler mem inv = (0,
      if memReadU32 mem (src.dataPtr + 109) != 0 then
        memWriteU64 (memWriteU64 tokens src.lamportsPtr
          (memReadU64 tokens src.lamportsPtr - amount)) dst.lamportsPtr
          (memReadU64 tokens dst.lamportsPtr + amount)
      else tokens) := by
  have flags := spl_program_flags input.program
  have len := UInt64.le_iff_toNat_le.mp input.length
  have len1 : ¬ inv.dataLen < 1 := by
    intro lt
    have := UInt64.lt_iff_toNat_lt.mp lt
    change inv.dataLen.toNat < 1 at this
    change 10 ≤ inv.dataLen.toNat at len
    omega
  have len10 : ¬ inv.dataLen < 10 := UInt64.not_lt.mpr input.length
  have debit : ¬ memReadU64 mem (src.dataPtr + 64) < amount := by
    intro lt
    have := UInt64.lt_iff_toNat_lt.mp lt
    have := input.debit
    omega
  have credit := UInt64.not_lt.mpr ((u64_add_ge_self_iff _ _).mpr input.credit)
  have native (hn : memReadU32 mem (src.dataPtr + 109) ≠ 0) :
      ¬ memReadU64 (sinkTokenMem mem src dst amount) src.lamportsPtr < amount := by
    intro lt
    have := UInt64.lt_iff_toNat_lt.mp lt
    have := input.nativeDebit hn
    omega
  have nativeCredit (hn : memReadU32 mem (src.dataPtr + 109) ≠ 0) :=
    UInt64.not_lt.mpr ((u64_add_ge_self_iff _ _).mpr (input.nativeCredit hn))
  unfold defaultCpiHandler
  simp only [flags.1, flags.2, len1, input.opcode, input.infos, len10, input.amountEq,
    input.sourceWritable, input.destWritable, input.authoritySigner, input.sourceOwner,
    input.mintOwner, input.destOwner, input.sourceSize, input.mintSize, input.destSize,
    input.mintInitialized, input.decimals, input.sourceInitialized, input.destInitialized,
    input.sourceMint, input.destMint, ← input.nativeMatch, input.authorityOwner,
    input.noMatchingDelegate, input.distinct, debit, credit, Bool.false_eq_true, Bool.not_true,
    Bool.false_and, Bool.false_or, bne_self_eq_false, beq_self_eq_true,
    ↓reduceIte, show ((12 : UInt8) == 3) = false by decide]
  simp only [sinkTokenMem] at native nativeCredit ⊢
  change (if (memReadU32 mem (src.dataPtr + 109) != 0) = true then _ else _) = _
  by_cases hn : memReadU32 mem (src.dataPtr + 109) = 0
  · simp only [hn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  · have yes : (memReadU32 mem (src.dataPtr + 109) != 0) = true := by
      exact bne_iff_ne.mpr hn
    simp only [yes, ↓reduceIte, native hn, nativeCredit hn, decide_false, Bool.false_or,
      Bool.false_eq_true]

private def witnessKey (n : Nat) : Pubkey := ⟨UInt64.ofNat n, 0, 0, 0⟩

private def witnessBytes (size : Nat) (words : List (UInt64 × UInt64)) : ByteArray :=
  ⟨((List.range size).map fun i =>
    match words.find? (fun w => w.1.toNat ≤ i && i < w.1.toNat + 8) with
    | none => 0
    | some w => (w.2 >>> (UInt64.ofNat (i - w.1.toNat) * 8)).toUInt8).toArray⟩

private def witnessCfg : ByteArray :=
  witnessBytes 400
    [(0, MAGIC_REWARD.toUInt64), (RewOff.activeQuote, 10), (RewOff.activeEpochAcc, 2),
      (RewOff.targetEscrow, 4), (RewOff.targetMint, 5), (RewOff.targetTokProg, 6),
      (RewOff.percProg, 14), (RewOff.dex, 9), (RewOff.market, 10),
      (RewOff.quoteMint, 11), (RewOff.quoteVault, 8), (RewOff.minBatchQuote, 11)]

private def witnessDb : AccountDb :=
  { accts := fun key => some
      { key := key
        owner := if key = witnessKey 8 ∨ key = witnessKey 4 ∨ key = witnessKey 11
          then splTokenProgId else Pubkey.zero
        lamports := 0
        data := if key = witnessKey 1 then witnessCfg
          else if key = witnessKey 2 then
            witnessBytes 112 [(0, MAGIC_EPOCH.toUInt64), (EpochOff.cfg, 1), (EpochOff.quotePot, 10)]
          else if key = witnessKey 7 then witnessBytes 112 []
          else if key = witnessKey 8 then witnessBytes 165 [(64, 10)]
          else ByteArray.empty }
    keysConsistent := by
      intro key acct same
      cases same
      rfl }

private def witnessLayout : RewardDbLayout :=
  { progId := Pubkey.zero
    cfgKey := witnessKey 1
    quoteVaultKey := witnessKey 8
    targetEscrowKey := witnessKey 4
    activeEpoch? := some (witnessKey 2)
    activeReceipts := []
    settledEpochs := [] }

private def witnessSettleTx : RewardDbTxn :=
  { metas := [⟨witnessKey 1, true⟩, ⟨witnessKey 2, true⟩, ⟨witnessKey 3, false⟩,
      ⟨witnessKey 4, false⟩, ⟨witnessKey 5, false⟩, ⟨witnessKey 6, false⟩]
    signers := []
    ix := ⟨#[3]⟩ }

private def witnessResultOk : SvmStep Unit → Bool
  | .ok () _ => true
  | .err _ _ => false

private theorem witnessSettleOk :
    witnessResultOk (RewardModule.dispatch ACC_MEM_LO (witnessSettleTx.serialize witnessLayout witnessDb)) =
      true := by
  decide +kernel

private def witnessLayout1 : RewardDbLayout := witnessLayout.settle (witnessKey 2)

private def witnessDb1 : AccountDb := witnessSettleTx.execute witnessLayout witnessDb

private def witnessStartTx : RewardDbTxn :=
  { metas := [⟨witnessKey 1, true⟩, ⟨witnessKey 7, true⟩, ⟨witnessKey 9, false⟩,
      ⟨witnessKey 10, false⟩, ⟨witnessKey 3, false⟩, ⟨witnessKey 11, false⟩,
      ⟨witnessKey 12, false⟩, ⟨witnessKey 8, false⟩, ⟨splTokenProgId, false⟩,
      ⟨witnessKey 14, false⟩]
    signers := []
    ix := ⟨#[1]⟩ }

private theorem witnessStartOk :
    witnessResultOk (RewardModule.dispatch ACC_MEM_LO (witnessStartTx.serialize witnessLayout1 witnessDb1)) =
      true := by
  decide +kernel

private def witnessLayout2 : RewardDbLayout := witnessLayout1.start (witnessKey 7)

private def witnessDb2 : AccountDb := witnessStartTx.execute witnessLayout1 witnessDb1

private theorem witnessFinalReads :
    dbWord witnessDb2 (witnessKey 1) RewOff.activeQuote = 10 ∧
    dbWord witnessDb2 (witnessKey 1) RewOff.rolloverQuote = 0 ∧
    dbWord witnessDb2 (witnessKey 1) RewOff.pendingClaims = 0 ∧
    dbWord witnessDb2 (witnessKey 8) SPL_TOKEN_AMOUNT_OFF = 10 ∧
    dbWord witnessDb2 (witnessKey 4) SPL_TOKEN_AMOUNT_OFF = 0 ∧
    dbEpoch witnessDb2 (witnessKey 7) [] = ⟨10, 0, 0, 0, 0, 0, []⟩ ∧
    dbByte witnessDb2 (witnessKey 7) EpochOff.settled = 0 ∧
    dbEpoch witnessDb2 (witnessKey 2) [] = ⟨10, 0, 0, 0, 0, 0, []⟩ ∧
    dbByte witnessDb2 (witnessKey 2) EpochOff.settled = 1 := by
  decide +kernel

private theorem witnessInitialInv : RewardDbInv witnessLayout witnessDb := by
  constructor
  · decide +kernel
  · intro ep active
    change some (witnessKey 2) = some ep at active
    cases Option.some.inj active
    decide +kernel
  · intro ep active
    change some (witnessKey 2) = some ep at active
    cases Option.some.inj active
    decide +kernel
  · intro ep active
    change some (witnessKey 2) = some ep at active
    cases Option.some.inj active
    decide +kernel
  · intro idle
    change some (witnessKey 2) = none at idle
    cases idle
  · intro p member
    change p ∈ [] at member
    cases member
  · exact Nat.zero_le _
  · decide +kernel
  · exact List.nodup_nil
  · intro _
    rfl
  · constructor
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact Or.inl (by decide +kernel)
    · intro ep active
      change some (witnessKey 2) = some ep at active
      cases Option.some.inj active
      decide +kernel
    · intro p hp
      cases hp
    · intro rc hr
      cases hr
    · decide +kernel
    · decide +kernel

private theorem witnessSettleSucceeds : witnessSettleTx.Succeeds witnessLayout witnessDb witnessDb1 := by
  have ok := witnessSettleOk
  cases run : RewardModule.dispatch ACC_MEM_LO (witnessSettleTx.serialize witnessLayout witnessDb) with
  | ok value post =>
    cases value
    have succeeds : witnessSettleTx.Succeeds witnessLayout witnessDb
        (commitTx witnessDb witnessSettleTx.metas witnessSettleTx.signers post) :=
      ⟨rfl, post, run, rfl⟩
    change witnessSettleTx.Succeeds witnessLayout witnessDb (witnessSettleTx.execute witnessLayout witnessDb)
    rw [succeeds.execute]
    exact succeeds
  | err code failed =>
    rw [run] at ok
    cases ok

private theorem witnessSettleBound : witnessSettleTx.Bound witnessLayout witnessDb := by
  constructor
  · unfold AgaveTxBounds
    refine ⟨by decide +kernel, ?_, by decide +kernel⟩
    intro m hm
    simp only [witnessSettleTx, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _
    rfl
  · decide +kernel
  · exact defaultCpiHandler_satisfies_cpiPolicyAgaveStrict _

/-- A concrete persistent database executes a real, freshly serialized compiled settlement. -/
theorem rewardDbTrace_settle_witness :
    RewardDbInv witnessLayout witnessDb ∧ RewardDbTrace witnessLayout witnessDb witnessLayout1 witnessDb1 := by
  refine ⟨witnessInitialInv, (RewardDbTrace.refl _ _).step ?_⟩
  exact .settleEpoch (tx := witnessSettleTx) (witnessKey 2) rfl rfl
    (by decide +kernel) witnessSettleBound witnessSettleSucceeds

private theorem witnessStartSucceeds : witnessStartTx.Succeeds witnessLayout1 witnessDb1 witnessDb2 := by
  have ok := witnessStartOk
  cases run : RewardModule.dispatch ACC_MEM_LO (witnessStartTx.serialize witnessLayout1 witnessDb1) with
  | ok value post =>
    cases value
    have succeeds : witnessStartTx.Succeeds witnessLayout1 witnessDb1
        (commitTx witnessDb1 witnessStartTx.metas witnessStartTx.signers post) :=
      ⟨rfl, post, run, rfl⟩
    change witnessStartTx.Succeeds witnessLayout1 witnessDb1 (witnessStartTx.execute witnessLayout1 witnessDb1)
    rw [succeeds.execute]
    exact succeeds
  | err code failed =>
    rw [run] at ok
    cases ok

private theorem witnessFinalCfgOwner : dbOwner witnessDb2 (witnessKey 1) = Pubkey.zero := by
  decide +kernel

private theorem witnessFinalQuoteOwner : dbOwner witnessDb2 (witnessKey 8) = splTokenProgId := by
  decide +kernel

private theorem witnessFinalTargetOwner : dbOwner witnessDb2 (witnessKey 4) = splTokenProgId := by
  decide +kernel

private theorem witnessFinalActiveOwner : dbOwner witnessDb2 (witnessKey 7) = Pubkey.zero := by
  decide +kernel

private theorem witnessFinalSettledOwner : dbOwner witnessDb2 (witnessKey 2) = Pubkey.zero := by
  decide +kernel

private theorem witnessFinalQuoteKey :
    dbPubkey witnessDb2 (witnessKey 1) RewOff.quoteVault = witnessKey 8 := by
  decide +kernel

private theorem witnessFinalTargetKey :
    dbPubkey witnessDb2 (witnessKey 1) RewOff.targetEscrow = witnessKey 4 := by
  decide +kernel

private theorem witnessFinalBinding : RewardDbBinding witnessLayout2 witnessDb2 := by
  constructor
  · decide +kernel
  · decide +kernel
  · exact witnessFinalCfgOwner
  · exact witnessFinalQuoteOwner
  · exact Or.inl witnessFinalTargetOwner
  · intro ep active
    change some (witnessKey 7) = some ep at active
    cases Option.some.inj active
    exact witnessFinalActiveOwner
  · intro p hp
    change p ∈ [(witnessKey 2, [])] at hp
    have eq := List.mem_singleton.mp hp
    subst p
    exact witnessFinalSettledOwner
  · intro rc hr
    cases hr
  · exact witnessFinalQuoteKey
  · exact witnessFinalTargetKey

private theorem witnessFinalInv : RewardDbInv witnessLayout2 witnessDb2 := by
  obtain ⟨activeQuote, rollover, pending, quote, _, epoch2, open2, epoch1, settled1⟩ := witnessFinalReads
  constructor
  · change (dbWord witnessDb2 (witnessKey 1) RewOff.activeQuote).toNat +
      (dbWord witnessDb2 (witnessKey 1) RewOff.rolloverQuote).toNat +
      (dbWord witnessDb2 (witnessKey 1) RewOff.pendingClaims).toNat ≤
        (dbWord witnessDb2 (witnessKey 8) SPL_TOKEN_AMOUNT_OFF).toNat
    rw [activeQuote, rollover, pending, quote]
    decide +kernel
  · intro ep active
    change some (witnessKey 7) = some ep at active
    cases Option.some.inj active
    have total : (dbWord witnessDb2 (witnessKey 7) EpochOff.totalBids).toNat = 0 :=
      congrArg Epoch.totalBids epoch2
    change (dbWord witnessDb2 (witnessKey 7) EpochOff.totalBids).toNat ≤ _
    rw [total]
    exact Nat.zero_le _
  · intro ep active
    change some (witnessKey 7) = some ep at active
    cases Option.some.inj active
    exact open2
  · intro ep active
    change some (witnessKey 7) = some ep at active
    cases Option.some.inj active
    change let e := dbEpoch witnessDb2 (witnessKey 7) []
      e.quotePot = (dbWord witnessDb2 (witnessKey 1) RewOff.activeQuote).toNat ∧
        e.claimedBids = 0 ∧ e.claimedQuote = 0 ∧ e.unclaimed.sum = e.totalBids
    dsimp only
    rw [epoch2, activeQuote]
    decide +kernel
  · intro idle
    change some (witnessKey 7) = none at idle
    cases idle
  · intro p member
    change p ∈ [(witnessKey 2, [])] at member
    have eq := List.mem_singleton.mp member
    subst p
    rw [epoch1, settled1]
    constructor
    · constructor
      all_goals decide +kernel
    · rfl
  · change [(dbEpoch witnessDb2 (witnessKey 2) []).remaining].sum ≤
      (dbWord witnessDb2 (witnessKey 1) RewOff.pendingClaims).toNat
    rw [epoch1, pending]
    decide +kernel
  · decide +kernel
  · exact List.nodup_nil
  · intro _
    rfl
  · exact witnessFinalBinding

private theorem witnessStartSize0 :
    (witnessDb1.acctOrEmpty (witnessKey 1)).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  decide +kernel

private theorem witnessStartSize1 :
    (witnessDb1.acctOrEmpty (witnessKey 7)).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  decide +kernel

private theorem witnessStartSize2 :
    (witnessDb1.acctOrEmpty (witnessKey 9)).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  decide +kernel

private theorem witnessStartSize3 :
    (witnessDb1.acctOrEmpty (witnessKey 10)).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  decide +kernel

private theorem witnessStartSize4 :
    (witnessDb1.acctOrEmpty (witnessKey 3)).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  decide +kernel

private theorem witnessStartSize5 :
    (witnessDb1.acctOrEmpty (witnessKey 11)).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  decide +kernel

private theorem witnessStartSize6 :
    (witnessDb1.acctOrEmpty (witnessKey 12)).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  decide +kernel

private theorem witnessStartSize7 :
    (witnessDb1.acctOrEmpty (witnessKey 8)).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  decide +kernel

private theorem witnessStartSize8 :
    (witnessDb1.acctOrEmpty (splTokenProgId)).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  decide +kernel

private theorem witnessStartSize9 :
    (witnessDb1.acctOrEmpty (witnessKey 14)).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  decide +kernel

private theorem witnessStartBound : witnessStartTx.Bound witnessLayout1 witnessDb1 := by
  constructor
  · unfold AgaveTxBounds
    refine ⟨by decide +kernel, ?_, by decide +kernel⟩
    intro m hm
    simp only [witnessStartTx, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact witnessStartSize0
    · exact witnessStartSize1
    · exact witnessStartSize2
    · exact witnessStartSize3
    · exact witnessStartSize4
    · exact witnessStartSize5
    · exact witnessStartSize6
    · exact witnessStartSize7
    · exact witnessStartSize8
    · exact witnessStartSize9
  · rfl
  · intro opcode
    have impossible : (1 : UInt8) = 0 := opcode
    cases impossible
  · intro opcode
    have impossible : (1 : UInt8) = 0 := opcode
    cases impossible
  · intro _
    rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact defaultCpiHandler_satisfies_cpiPolicyAgaveStrict _

/-- Two real compiled transactions commit and reserialize different epoch pubkeys in slot one. -/
theorem rewardDbTrace_multi_tx_witness :
    RewardDbInv witnessLayout witnessDb ∧
    RewardDbTrace witnessLayout witnessDb witnessLayout2 witnessDb2 ∧
    RewardDbInv witnessLayout2 witnessDb2 ∧ witnessKey 7 ≠ witnessKey 2 ∧
    witnessSettleTx.Succeeds witnessLayout witnessDb witnessDb1 ∧
    witnessStartTx.Succeeds witnessLayout1 witnessDb1 witnessDb2 := by
  have settle := rewardDbTrace_settle_witness.2
  have start : RewardDbStep witnessLayout1 witnessDb1 witnessLayout2 witnessDb2 :=
    .startEpoch (tx := witnessStartTx) (witnessKey 7) rfl (by decide +kernel) rfl
      (by decide +kernel) witnessStartBound witnessStartSucceeds
  exact ⟨witnessInitialInv, settle.step start, witnessFinalInv, by decide +kernel,
    witnessSettleSucceeds, witnessStartSucceeds⟩

end Percolator.Verify.TypedRewardAccountDbTrace

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardAccountDbTrace."
