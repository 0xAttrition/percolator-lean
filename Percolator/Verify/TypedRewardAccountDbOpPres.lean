import Percolator.Verify.TypedRewardAccountDbClosureFinal

namespace Percolator.Verify.TypedRewardAccountDbOpPres

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardClaimTail
open Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedRewardCompiledTrace
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete

/-- Rebuild binding from pre-state owners and the unchanged vault-key bytes. -/
private theorem binding_rebuild {L : RewardDbLayout} {c d : AccountDb}
    (h : RewardDbBinding L c) (owners : ∀ key, dbOwner d key = dbOwner c key)
    (active : Option Pubkey) (receipts : List Pubkey) (settled : List (Pubkey × List Pubkey))
    (ha : ∀ ep, active = some ep → dbOwner c ep = L.progId)
    (hs : ∀ p ∈ settled, dbOwner c p.1 = L.progId)
    (hr : ∀ rc ∈ receipts ++ settled.flatMap Prod.snd, dbOwner c rc = L.progId)
    (quote : dbPubkey d L.cfgKey RewOff.quoteVault = dbPubkey c L.cfgKey RewOff.quoteVault)
    (target : dbPubkey d L.cfgKey RewOff.targetEscrow = dbPubkey c L.cfgKey RewOff.targetEscrow) :
    RewardDbBinding
      { L with activeEpoch? := active, activeReceipts := receipts, settledEpochs := settled } d := by
  refine ⟨h.notToken, h.notToken2022, ?_, ?_, ?_, ?_, ?_, ?_,
    quote.trans h.quoteKey, target.trans h.targetKey⟩
  · exact (owners _).trans h.cfgOwner
  · exact (owners _).trans h.quoteOwner
  · simpa only [owners] using h.targetOwner
  · intro ep member
    exact (owners _).trans (ha ep member)
  · intro p member
    exact (owners _).trans (hs p member)
  · intro rc member
    exact (owners _).trans (hr rc member)

/-- Config magic excludes successful reinitialization, and rollback retains the complete database. -/
theorem complete_op0_init_preserves {authPda : Pubkey} {L : RewardDbLayout} {c : AccountDb}
    {tx : RewardDbTxn} {cfg : AccountView}
    (inv : CompleteRewardDbInv authPda L c)
    (entry : DispatchAt ACC_MEM_LO (tx.serialize L c) cfg 0)
    (magic : (tx.serialize L c).readU32 (cfg.dataPtr + 0) =
      (dbWord c L.cfgKey RewOff.magic).toUInt32) :
    ∃ code failed, RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .err code failed ∧
      CompleteRewardDbInv authPda L (tx.execute L c) := by
  have room : StackRoom (tx.serialize L c) 144 := by
    change 144 ≤ STACK_MEM_HI.toNat ∧ STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat
    decide
  have initialized : (tx.serialize L c).readU32 (cfg.dataPtr + 0) ≠ 0 := by
    rw [magic, inv.epochs.cfgMagic]
    decide
  obtain ⟨code, failed, run⟩ :=
    compiled_init_rejects_initialized (l := L.atViews (fun _ => cfg)) entry room initialized
  exact ⟨code, failed, run, completeRewardDb_revert_preserves_inv inv run⟩

/-- Compiled start preserves the complete invariant across its explicit persistent write footprint. -/
theorem complete_op1_startEpoch_preserves {authPda epKey : Pubkey} {L : RewardDbLayout}
    {c d : AccountDb} {tx : RewardDbTxn} {post : SvmState} {view : Pubkey → AccountView}
    {dex mkt auth mint vault tok prog : AccountView} {dexKey mktKey dexVaultKey : Pubkey}
    (inv : CompleteRewardDbInv authPda L c)
    (idle : L.activeEpoch? = none) (fresh : epKey ∉ L.settledEpochs.map Prod.fst)
    (inputs : Percolator.Verify.TypedRewardFullTrace.CompiledStartInput
      (tx.serialize L c) (L.atViews view) (view epKey) dex mkt auth mint vault tok prog)
    (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post)
    (committed : d = commitTx c tx.metas tx.signers post)
    (before : RewardDbReadback L c view (tx.serialize L c))
    (after : RewardDbReadback (L.start epKey) d view post)
    (epochOwner : dbOwner c epKey = L.progId)
    (owners : ∀ key, dbOwner d key = dbOwner c key)
    (foreign : ∀ key ∈ [dexKey, mktKey, dexVaultKey], dbOwner c key ≠ L.progId)
    (footprint : ∀ key, key ≠ L.cfgKey → key ≠ epKey → key ≠ L.quoteVaultKey →
      key ∉ [dexKey, mktKey, dexVaultKey] → dbData d key = dbData c key)
    (cfgFrame : ∀ off : Nat, (off < 296 ∨ 328 ≤ off ∧ off < 352 ∨ 376 ≤ off) →
      byteArrayRead (dbData d L.cfgKey) off = byteArrayRead (dbData c L.cfgKey) off)
    (quoteFrame : ∀ off : Nat, (off < 64 ∨ 72 ≤ off) →
      byteArrayRead (dbData d L.quoteVaultKey) off = byteArrayRead (dbData c L.quoteVaultKey) off)
    (targetFrame : dbData d L.targetEscrowKey = dbData c L.targetEscrowKey)
    (epochBlank : (dbWord c epKey EpochOff.magic).toUInt32 = 0)
    (epochMagic : (dbWord d epKey EpochOff.magic).toUInt32 = MAGIC_EPOCH)
    (epochCfg : dbPubkey d epKey EpochOff.cfg = L.cfgKey)
    (epochSettled : dbByte d epKey EpochOff.settled = 0)
    (activeKey : dbPubkey d L.cfgKey RewOff.activeEpochAcc = epKey) :
    CompleteRewardDbInv authPda (L.start epKey) d := by
  have cfgMagic : dbWord d L.cfgKey RewOff.magic = dbWord c L.cfgKey RewOff.magic := by
    simp (disch := decide) only [dbWord, RewOff.magic, byteArrayReadU64, byteArrayReadU32,
      UInt64.reduceToNat, cfgFrame]
  have cfgPubkey (off : UInt64) (fit : off.toNat + 32 ≤ 296) :
      dbPubkey d L.cfgKey off = dbPubkey c L.cfgKey off := by
    have word (n : UInt64) (hn : n.toNat + 8 ≤ 296) :
        dbWord d L.cfgKey n = dbWord c L.cfgKey n := by
      simp (disch := omega) only [dbWord, byteArrayReadU64, byteArrayReadU32, cfgFrame]
    have offsets : (off + 8).toNat = off.toNat + 8 ∧
        (off + 16).toNat = off.toNat + 16 ∧ (off + 24).toNat = off.toNat + 24 := by
      repeat' constructor
      all_goals simp only [UInt64.toNat_add, UInt64.reduceToNat]
      all_goals omega
    simp only [dbPubkey]
    rw [word off (by omega), word (off + 8) (by omega),
      word (off + 16) (by omega), word (off + 24) (by omega)]
  have binding : RewardDbBinding (L.start epKey) d := by
    apply binding_rebuild inv.accounting.binding owners
    · intro ep member
      exact (Option.some.inj member) ▸ epochOwner
    · exact inv.accounting.binding.settledOwner
    · intro rc member
      exact inv.accounting.binding.receiptOwner rc (List.mem_append_right _ member)
    · exact cfgPubkey _ (by decide)
    · exact cfgPubkey _ (by decide)
  have cfgBump : dbByte d L.cfgKey RewOff.pdaBump = dbByte c L.cfgKey RewOff.pdaBump :=
    cfgFrame 4 (by decide)
  have nonbid : ∀ key, key = L.cfgKey ∨ key = epKey →
      (dbWord c key BidOff.magic).toUInt32 ≠ MAGIC_BID ∧
        (dbWord d key BidOff.magic).toUInt32 ≠ MAGIC_BID := by
    intro key changed
    rcases changed with rfl | rfl
    · rw [show BidOff.magic = RewOff.magic from rfl, cfgMagic, inv.epochs.cfgMagic]
      exact ⟨by decide, by decide⟩
    · rw [show BidOff.magic = EpochOff.magic from rfl, epochBlank, epochMagic]
      exact ⟨by decide, by decide⟩
  have receipt (rc ep : Pubkey) (epId : UInt64) :
      RewardReceiptBound (L.start epKey) d rc ep epId ↔ RewardReceiptBound L c rc ep epId := by
    by_cases changed : rc = L.cfgKey ∨ rc = epKey
    · obtain ⟨old, new⟩ := nonbid rc changed
      constructor
      · intro h
        exact False.elim (new h.2.1)
      · intro h
        exact False.elim (old h.2.1)
    · by_cases token : rc = L.quoteVaultKey
      · subst rc
        have old := inv.vault_owners.1
        constructor
        · intro h
          exact False.elim (old ((owners _).symm.trans h.1))
        · intro h
          exact False.elim (old h.1)
      · by_cases ext : rc ∈ [dexKey, mktKey, dexVaultKey]
        · have old := foreign rc ext
          constructor
          · intro h
            exact False.elim (old ((owners _).symm.trans h.1))
          · intro h
            exact False.elim (old h.1)
        · have data := footprint rc (fun h => changed (Or.inl h))
            (fun h => changed (Or.inr h)) token ext
          simp only [RewardReceiptBound, RewardDbLayout.start, dbPubkey, dbWord, data, owners]
  have settledData : ∀ p ∈ L.settledEpochs, dbData d p.1 = dbData c p.1 := by
    intro p member
    have old := inv.epochs.settled p member
    apply footprint p.1
    · intro same
      have magic := old.2.1
      rw [same, show EpochOff.magic = RewOff.magic from rfl, inv.epochs.cfgMagic] at magic
      exact (by decide : MAGIC_REWARD ≠ MAGIC_EPOCH) magic
    · intro same
      exact fresh (List.mem_map.mpr ⟨p, member, same⟩)
    · exact (inv.accounting.binding.not_vault old.1).1
    · intro ext
      exact foreign p.1 ext old.1
  have shape : RewardDbShape (L.start epKey) := by
    constructor
    · simpa only [RewardDbLayout.start, Option.toList_some, List.singleton_append,
        List.nodup_cons] using And.intro fresh inv.epochs.settledDistinct
    · simpa only [RewardDbLayout.receipts, RewardDbLayout.start, List.nil_append,
        inv.receipts.inactive idle] using inv.accounting.receiptDistinct
    · intro impossible
      cases impossible
  have compiled : Percolator.Verify.TypedRewardFullTrace.FullCompiledRewardStep
      (L.atViews view) (tx.serialize L c) ((L.start epKey).atViews view) post := by
    exact .start inputs run
  have accounting : RewardDbInv (L.start epKey) d := by
    rw [committed] at after binding ⊢
    exact RewardDbTxn.compiled_preserves_inv inv.accounting before compiled after shape binding
  have noFresh (rc : Pubkey) (epId : UInt64) : ¬ RewardReceiptBound L c rc epKey epId :=
    inv.receipts.untracked epKey (by simp only [idle, ne_eq, reduceCtorEq, not_false_eq_true])
      fresh rc epId
  refine ⟨accounting, ?_, ?_, ?_⟩
  · constructor
    · intro ep active rc
      have same : epKey = ep := Option.some.inj active
      subst ep
      simp only [RewardDbLayout.start, List.not_mem_nil, false_iff]
      exact fun h => noFresh rc _ ((receipt rc epKey _).mp h)
    · intro ep active rc epId h
      have same : epKey = ep := Option.some.inj active
      subst ep
      exact False.elim (noFresh rc epId ((receipt rc epKey epId).mp h))
    · intro impossible
      cases impossible
    · intro p member
      refine ⟨(inv.receipts.settled p member).1, ?_⟩
      intro rc
      rw [receipt]
      have word : dbWord d p.1 EpochOff.epochId = dbWord c p.1 EpochOff.epochId := by
        simp only [dbWord, settledData p member]
      rw [word]
      exact (inv.receipts.settled p member).2 rc
    · intro p member rc epId h
      exact inv.receipts.settledComplete p member rc epId ((receipt rc p.1 epId).mp h)
    · intro ep inactive untracked rc epId h
      exact inv.receipts.untracked ep (by simp only [idle, ne_eq, reduceCtorEq, not_false_eq_true])
        untracked rc epId
        ((receipt rc ep epId).mp h)
  · constructor
    · exact congrArg UInt64.toUInt32 cfgMagic |>.trans inv.epochs.cfgMagic
    · intro ep active
      have same : epKey = ep := Option.some.inj active
      subst ep
      exact ⟨accounting.binding.activeOwner epKey rfl, epochMagic, epochCfg, epochSettled,
        fresh, activeKey⟩
    · intro p member
      simpa only [RewardDbLayout.start, dbWord, dbPubkey, dbByte, settledData p member, owners]
        using inv.epochs.settled p member
    · exact inv.epochs.settledDistinct
  · have quotePubkey (off : UInt64) (fit : off.toNat + 32 ≤ 64) :
        dbPubkey d L.quoteVaultKey off = dbPubkey c L.quoteVaultKey off := by
      have word (n : UInt64) (hn : n.toNat + 8 ≤ 64) :
          dbWord d L.quoteVaultKey n = dbWord c L.quoteVaultKey n := by
        simp (disch := omega) only [dbWord, byteArrayReadU64, byteArrayReadU32, quoteFrame]
      have offsets : (off + 8).toNat = off.toNat + 8 ∧
          (off + 16).toNat = off.toNat + 16 ∧ (off + 24).toNat = off.toNat + 24 := by
        repeat' constructor
        all_goals simp only [UInt64.toNat_add, UInt64.reduceToNat]
        all_goals omega
      simp only [dbPubkey]
      rw [word off (by omega), word (off + 8) (by omega),
        word (off + 16) (by omega), word (off + 24) (by omega)]
    constructor
    · simpa only [RewardDbLayout.start, cfgBump] using inv.custody.derived
    · exact inv.custody.offCurve
    · exact (quotePubkey 32 (by decide)).trans inv.custody.quoteAuthority
    · simpa only [RewardDbLayout.start, dbPubkey, dbWord, targetFrame] using inv.custody.targetAuthority
    · simpa (disch := decide) only [RewardDbLayout.start, byteArrayReadU32, quoteFrame] using inv.custody.quoteDelegate
    · simpa only [RewardDbLayout.start, targetFrame] using inv.custody.targetDelegate
    · simpa (disch := decide) only [RewardDbLayout.start, byteArrayReadU32, quoteFrame]
        using inv.custody.quoteCloseAuthority
    · simpa only [RewardDbLayout.start, targetFrame] using inv.custody.targetCloseAuthority
    · exact (quoteFrame 108 (by decide)).trans inv.custody.quoteInitialized
    · simpa only [RewardDbLayout.start, dbByte, targetFrame] using inv.custody.targetInitialized
    · exact inv.custody.distinct
    · rw [show (L.start epKey).quoteVaultKey = L.quoteVaultKey from rfl, quotePubkey 0 (by decide)]
      exact inv.custody.quoteMint.trans (cfgPubkey RewOff.quoteMint (by decide)).symm
    · change dbPubkey d L.targetEscrowKey 0 = dbPubkey d L.cfgKey RewOff.targetMint
      rw [cfgPubkey RewOff.targetMint (by decide)]
      simpa only [RewardDbLayout.start, dbPubkey, dbWord, targetFrame] using inv.custody.targetMint
    · change dbOwner d L.targetEscrowKey = dbPubkey d L.cfgKey RewOff.targetTokProg
      rw [owners, cfgPubkey RewOff.targetTokProg (by decide)]
      exact inv.custody.targetProgram

/-- Compiled submit preserves exact receipt tracking for both a fresh bid and a top-up. -/
theorem complete_op2_submitBid_preserves {authPda epKey bidRecKey bidderTokKey : Pubkey}
    {L : RewardDbLayout} {c d : AccountDb} {tx : RewardDbTxn} {post : SvmState}
    {view : Pubkey → AccountView} {bidder mint tok : AccountView}
    (inv : CompleteRewardDbInv authPda L c)
    (_unsigned : authPda ∉ tx.signers)
    (active : L.activeEpoch? = some epKey)
    (inputs : Percolator.Verify.TypedRewardFullTrace.CompiledBidInput
      (tx.serialize L c) (L.atViews view) (view epKey) (view bidRecKey) bidder
      (view bidderTokKey) mint tok)
    (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post)
    (committed : d = commitTx c tx.metas tx.signers post)
    (before : RewardDbReadback L c view (tx.serialize L c))
    (after : RewardDbReadback (L.bid bidRecKey) d view post)
    (freshOwner : bidRecKey ∉ L.activeReceipts → dbOwner c bidRecKey = L.progId)
    (owners : ∀ key, dbOwner d key = dbOwner c key)
    (bidderForeign : dbOwner c bidderTokKey ≠ L.progId)
    (footprint : ∀ key, key ≠ epKey → key ≠ bidRecKey → key ≠ bidderTokKey →
      key ≠ L.targetEscrowKey → dbData d key = dbData c key)
    (cfgFrame : dbData d L.cfgKey = dbData c L.cfgKey)
    (quoteFrame : dbData d L.quoteVaultKey = dbData c L.quoteVaultKey)
    (epochFrame : ∀ off : Nat, (off < 64 ∨ 72 ≤ off) →
      byteArrayRead (dbData d epKey) off = byteArrayRead (dbData c epKey) off)
    (targetFrame : ∀ off : Nat, (off < 64 ∨ 72 ≤ off) →
      byteArrayRead (dbData d L.targetEscrowKey) off =
        byteArrayRead (dbData c L.targetEscrowKey) off)
    (receiptRead : (tx.serialize L c).readU32 ((view bidRecKey).dataPtr + BidOff.magic) =
      (dbWord c bidRecKey BidOff.magic).toUInt32)
    (receiptCase : ((dbWord c bidRecKey BidOff.magic).toUInt32 = 0 ∧
        bidRecKey ∉ L.activeReceipts) ∨ bidRecKey ∈ L.activeReceipts)
    (freshFields : bidRecKey ∉ L.activeReceipts →
      (dbWord d bidRecKey BidOff.magic).toUInt32 = MAGIC_BID ∧
      dbPubkey d bidRecKey BidOff.cfg = L.cfgKey ∧
      dbPubkey d bidRecKey BidOff.epochAcc = epKey ∧
      dbWord d bidRecKey BidOff.epochId = dbWord c epKey EpochOff.epochId)
    (topupFrame : bidRecKey ∈ L.activeReceipts → ∀ off : Nat, off < 112 →
      byteArrayRead (dbData d bidRecKey) off = byteArrayRead (dbData c bidRecKey) off) :
    CompleteRewardDbInv authPda (L.bid bidRecKey) d := by
  have prefixWord (key : Pubkey) (limit : Nat)
      (frame : ∀ off : Nat, off < limit →
        byteArrayRead (dbData d key) off = byteArrayRead (dbData c key) off)
      (off : UInt64) (fit : off.toNat + 8 ≤ limit) :
      dbWord d key off = dbWord c key off := by
    simp (disch := omega) only [dbWord, byteArrayReadU64, byteArrayReadU32, frame]
  have prefixPubkey (key : Pubkey) (limit : Nat)
      (frame : ∀ off : Nat, off < limit →
        byteArrayRead (dbData d key) off = byteArrayRead (dbData c key) off)
      (off : UInt64) (fit : off.toNat + 32 ≤ limit) (small : limit < 2 ^ 64) :
      dbPubkey d key off = dbPubkey c key off := by
    have offsets : (off + 8).toNat = off.toNat + 8 ∧
        (off + 16).toNat = off.toNat + 16 ∧ (off + 24).toNat = off.toNat + 24 := by
      repeat' constructor
      all_goals simp only [UInt64.toNat_add, UInt64.reduceToNat]
      all_goals omega
    simp only [dbPubkey]
    rw [prefixWord key limit frame off (by omega),
      prefixWord key limit frame (off + 8) (by omega),
      prefixWord key limit frame (off + 16) (by omega),
      prefixWord key limit frame (off + 24) (by omega)]
  have epPrefix := fun off h => epochFrame off (Or.inl h)
  have epWord (off : UInt64) (fit : off.toNat + 8 ≤ 64) :
      dbWord d epKey off = dbWord c epKey off := prefixWord epKey 64 epPrefix off fit
  have epId : dbWord d epKey EpochOff.epochId = dbWord c epKey EpochOff.epochId :=
    epWord _ (by decide)
  have oldActive := inv.epochs.active epKey active
  have oldTopup (member : bidRecKey ∈ L.activeReceipts) :
      RewardReceiptBound L c bidRecKey epKey (dbWord c epKey EpochOff.epochId) :=
    (inv.receipts.active epKey active bidRecKey).mp member
  have binding : RewardDbBinding (L.bid bidRecKey) d := by
    apply binding_rebuild inv.accounting.binding owners
    · exact inv.accounting.binding.activeOwner
    · exact inv.accounting.binding.settledOwner
    · intro rc member
      by_cases tracked : bidRecKey ∈ L.activeReceipts
      · simp only [ite_eq_left tracked] at member
        exact inv.accounting.binding.receiptOwner rc member
      · simp only [ite_eq_right tracked, List.mem_append, List.mem_cons] at member
        rcases member with (rfl | member) | member
        · exact freshOwner tracked
        · exact inv.accounting.binding.receiptOwner rc (List.mem_append_left _ member)
        · exact inv.accounting.binding.receiptOwner rc (List.mem_append_right _ member)
    · simp only [dbPubkey, dbWord, cfgFrame]
    · simp only [dbPubkey, dbWord, cfgFrame]
  have newReceipt : RewardReceiptBound (L.bid bidRecKey) d bidRecKey epKey
      (dbWord c epKey EpochOff.epochId) := by
    refine ⟨binding.receiptOwner bidRecKey ?_, ?_⟩
    · simp only [RewardDbLayout.receipts, RewardDbLayout.bid, List.mem_append]
      by_cases member : bidRecKey ∈ L.activeReceipts
      · simp only [ite_eq_left member]
        exact Or.inl member
      · simp only [ite_eq_right member, List.mem_cons, true_or, true_or]
    · by_cases member : bidRecKey ∈ L.activeReceipts
      · have frame := topupFrame member
        have old := oldTopup member
        have word := prefixWord bidRecKey 112 frame
        have pubkey := prefixPubkey bidRecKey 112 frame
        exact ⟨(congrArg UInt64.toUInt32 (word _ (by decide))).trans old.2.1,
          (pubkey _ (by decide) (by decide)).trans old.2.2.1,
          (pubkey _ (by decide) (by decide)).trans old.2.2.2.1,
          (word _ (by decide)).trans old.2.2.2.2⟩
      · exact freshFields member
  have oldOther (ep : Pubkey) (different : ep ≠ epKey) (epId : UInt64) :
      ¬ RewardReceiptBound L c bidRecKey ep epId := by
    intro h
    rcases receiptCase with fresh | member
    · exact (by decide : (0 : UInt32) ≠ MAGIC_BID) (fresh.1.symm.trans h.2.1)
    · exact different (h.2.2.2.1.symm.trans (oldTopup member).2.2.2.1)
  have newOther (ep : Pubkey) (different : ep ≠ epKey) (epId : UInt64) :
      ¬ RewardReceiptBound (L.bid bidRecKey) d bidRecKey ep epId := by
    intro h
    exact different (h.2.2.2.1.symm.trans newReceipt.2.2.2.1)
  have receipt (rc ep : Pubkey) (epId : UInt64) (different : rc ≠ bidRecKey) :
      RewardReceiptBound (L.bid bidRecKey) d rc ep epId ↔ RewardReceiptBound L c rc ep epId := by
    by_cases epoch : rc = epKey
    · subst rc
      have oldMagic := oldActive.2.1
      have newMagic := (congrArg UInt64.toUInt32 (epWord EpochOff.magic (by decide))).trans oldMagic
      constructor
      · intro h
        exact False.elim ((by decide : MAGIC_EPOCH ≠ MAGIC_BID) (newMagic.symm.trans h.2.1))
      · intro h
        exact False.elim ((by decide : MAGIC_EPOCH ≠ MAGIC_BID) (oldMagic.symm.trans h.2.1))
    · by_cases token : rc = bidderTokKey ∨ rc = L.targetEscrowKey
      · have foreign : dbOwner c rc ≠ L.progId := by
          rcases token with rfl | rfl
          · exact bidderForeign
          · exact inv.vault_owners.2
        constructor
        · intro h
          exact False.elim (foreign ((owners _).symm.trans h.1))
        · intro h
          exact False.elim (foreign h.1)
      · have data := footprint rc epoch different (fun h => token (Or.inl h))
          (fun h => token (Or.inr h))
        simp only [RewardReceiptBound, RewardDbLayout.bid, dbPubkey, dbWord, data, owners]
  have settledDifferent (p : Pubkey × List Pubkey) (member : p ∈ L.settledEpochs) : p.1 ≠ epKey := by
    intro same
    exact oldActive.2.2.2.2.1 (List.mem_map.mpr ⟨p, member, same⟩)
  have settledReceipt (p : Pubkey × List Pubkey) (member : p ∈ L.settledEpochs) :
      bidRecKey ∉ p.2 := by
    intro tracked
    exact oldOther p.1 (settledDifferent p member) _ ((inv.receipts.settled p member).2 _ |>.mp tracked)
  have settledData (p : Pubkey × List Pubkey) (member : p ∈ L.settledEpochs) :
      dbData d p.1 = dbData c p.1 := by
    have old := inv.epochs.settled p member
    apply footprint p.1 (settledDifferent p member)
    · intro same
      have magic := old.2.1
      rw [same] at magic
      rcases receiptCase with fresh | tracked
      · exact (by decide : (0 : UInt32) ≠ MAGIC_EPOCH) (fresh.1.symm.trans magic)
      · exact (by decide : MAGIC_BID ≠ MAGIC_EPOCH) ((oldTopup tracked).2.1.symm.trans magic)
    · intro same
      exact bidderForeign (same ▸ old.1)
    · exact (inv.accounting.binding.not_vault old.1).2
  have shape : RewardDbShape (L.bid bidRecKey) := by
    constructor
    · exact inv.accounting.epochDistinct
    · by_cases member : bidRecKey ∈ L.activeReceipts
      · simpa only [RewardDbLayout.receipts, RewardDbLayout.bid, ite_eq_left member]
          using inv.accounting.receiptDistinct
      · have absent : bidRecKey ∉ L.receipts := by
          simp only [RewardDbLayout.receipts, List.mem_append, not_or]
          refine ⟨member, ?_⟩
          intro h
          obtain ⟨p, hp, tracked⟩ := List.mem_flatMap.mp h
          exact settledReceipt p hp tracked
        simpa only [RewardDbLayout.receipts, RewardDbLayout.bid, ite_eq_right member,
          List.cons_append, List.nodup_cons] using And.intro absent inv.accounting.receiptDistinct
    · intro idle
      change L.activeEpoch? = none at idle
      rw [active] at idle
      cases idle
  have branch : ((dbWord c bidRecKey BidOff.magic).toUInt32 = 0) ↔
      bidRecKey ∉ L.activeReceipts := by
    constructor
    · intro blank member
      exact (by decide : (0 : UInt32) ≠ MAGIC_BID) (blank.symm.trans (oldTopup member).2.1)
    · intro absent
      rcases receiptCase with fresh | member
      · exact fresh.1
      · exact False.elim (absent member)
  have compiled : Percolator.Verify.TypedRewardFullTrace.FullCompiledRewardStep
      (L.atViews view) (tx.serialize L c) ((L.bid bidRecKey).atViews view) post := by
    have step := Percolator.Verify.TypedRewardFullTrace.FullCompiledRewardStep.bid inputs run
    have layout :
        { L.atViews view with
          activeReceipts := Percolator.Verify.TypedRewardFullTrace.bidNextReceipts
            (tx.serialize L c) (L.atViews view) (view bidRecKey) } = (L.bid bidRecKey).atViews view := by
      unfold Percolator.Verify.TypedRewardFullTrace.bidNextReceipts
      rw [receiptRead]
      by_cases member : bidRecKey ∈ L.activeReceipts
      · simp only [branch, member, not_true_eq_false, ite_false,
          RewardDbLayout.bid, ite_eq_left, RewardDbLayout.atViews]
      · simp only [branch, member, not_false_eq_true, ite_true,
          RewardDbLayout.bid, ite_false, RewardDbLayout.atViews, List.map_cons]
    rw [layout] at step
    exact step
  have accounting : RewardDbInv (L.bid bidRecKey) d := by
    rw [committed] at after binding ⊢
    exact RewardDbTxn.compiled_preserves_inv inv.accounting before compiled after shape binding
  refine ⟨accounting, ?_, ?_, ?_⟩
  · constructor
    · intro ep ha rc
      have same : epKey = ep := Option.some.inj (active.symm.trans ha)
      subst ep
      rw [epId]
      by_cases same : rc = bidRecKey
      · subst rc
        exact ⟨fun _ => newReceipt, fun _ => by
          simp only [RewardDbLayout.bid]
          split
          · assumption
          · exact List.mem_cons_self⟩
      · rw [receipt rc epKey _ same]
        have membership : rc ∈ (L.bid bidRecKey).activeReceipts ↔ rc ∈ L.activeReceipts := by
          simp only [RewardDbLayout.bid]
          split
          · rfl
          · simp only [List.mem_cons, same, false_or]
        rw [membership]
        exact inv.receipts.active epKey active rc
    · intro ep ha rc epId h
      have same : epKey = ep := Option.some.inj (active.symm.trans ha)
      subst ep
      by_cases same : rc = bidRecKey
      · subst rc
        simp only [RewardDbLayout.bid]
        split
        · assumption
        · exact List.mem_cons_self
      · have member := inv.receipts.activeComplete epKey active rc epId ((receipt rc epKey epId same).mp h)
        simp only [RewardDbLayout.bid]
        split
        · exact member
        · exact List.mem_cons_of_mem _ member
    · intro idle
      change L.activeEpoch? = none at idle
      rw [active] at idle
      cases idle
    · intro p member
      refine ⟨(inv.receipts.settled p member).1, ?_⟩
      intro rc
      have word : dbWord d p.1 EpochOff.epochId = dbWord c p.1 EpochOff.epochId := by
        simp only [dbWord, settledData p member]
      rw [word]
      by_cases same : rc = bidRecKey
      · subst rc
        exact iff_of_false (settledReceipt p member) (newOther p.1 (settledDifferent p member) _)
      · rw [receipt rc p.1 _ same]
        exact (inv.receipts.settled p member).2 rc
    · intro p member rc epId h
      by_cases same : rc = bidRecKey
      · subst rc
        exact False.elim (newOther p.1 (settledDifferent p member) epId h)
      · exact inv.receipts.settledComplete p member rc epId ((receipt rc p.1 epId same).mp h)
    · intro ep inactive untracked rc epId h
      by_cases same : rc = bidRecKey
      · subst rc
        apply newOther ep _ epId h
        intro same
        subst ep
        exact inactive active
      · exact inv.receipts.untracked ep inactive untracked rc epId ((receipt rc ep epId same).mp h)
  · constructor
    · simpa only [RewardDbLayout.bid, dbWord, cfgFrame] using inv.epochs.cfgMagic
    · intro ep ha
      have same : epKey = ep := Option.some.inj (active.symm.trans ha)
      subst ep
      refine ⟨(owners _).trans oldActive.1,
        (congrArg UInt64.toUInt32 (epWord _ (by decide))).trans oldActive.2.1,
        (prefixPubkey epKey 64 epPrefix _ (by decide) (by decide)).trans oldActive.2.2.1,
        (epochFrame 4 (by decide)).trans oldActive.2.2.2.1, oldActive.2.2.2.2.1, ?_⟩
      simpa only [RewardDbLayout.bid, dbPubkey, dbWord, cfgFrame] using oldActive.2.2.2.2.2
    · intro p member
      simpa only [RewardDbLayout.bid, dbWord, dbPubkey, dbByte, settledData p member, owners]
        using inv.epochs.settled p member
    · exact inv.epochs.settledDistinct
  · have targetPrefix := fun off h => targetFrame off (Or.inl h)
    have targetPubkey := prefixPubkey L.targetEscrowKey 64 targetPrefix
    constructor
    · simpa only [RewardDbLayout.bid, dbByte, cfgFrame] using inv.custody.derived
    · exact inv.custody.offCurve
    · simpa only [RewardDbLayout.bid, dbPubkey, dbWord, quoteFrame] using inv.custody.quoteAuthority
    · exact (targetPubkey 32 (by decide) (by decide)).trans inv.custody.targetAuthority
    · simpa only [RewardDbLayout.bid, quoteFrame] using inv.custody.quoteDelegate
    · simpa (disch := decide) only [RewardDbLayout.bid, byteArrayReadU32, targetFrame]
        using inv.custody.targetDelegate
    · simpa only [RewardDbLayout.bid, quoteFrame] using inv.custody.quoteCloseAuthority
    · simpa (disch := decide) only [RewardDbLayout.bid, byteArrayReadU32, targetFrame]
        using inv.custody.targetCloseAuthority
    · simpa only [RewardDbLayout.bid, dbByte, quoteFrame] using inv.custody.quoteInitialized
    · exact (targetFrame 108 (by decide)).trans inv.custody.targetInitialized
    · exact inv.custody.distinct
    · simpa only [RewardDbLayout.bid, dbPubkey, dbWord, quoteFrame, cfgFrame] using inv.custody.quoteMint
    · change dbPubkey d L.targetEscrowKey 0 = dbPubkey d L.cfgKey RewOff.targetMint
      rw [targetPubkey 0 (by decide) (by decide)]
      simpa only [dbPubkey, dbWord, cfgFrame] using inv.custody.targetMint
    · simpa only [RewardDbLayout.bid, owners, dbPubkey, dbWord, cfgFrame] using inv.custody.targetProgram


open Percolator.Verify.TypedRewardAccountDbClosureFinal
open Percolator.Verify.TypedRewardClaimExists
open Percolator.Verify.TypedRewardSettleAndTrace

/-- Runtime inputs for native settlement, including the raw CPI writeback prerequisites. -/
structure CompiledNativeSettleInput (s : SvmState) (l : Layout)
    (ep au tm tp sink : AccountView) where
  entry : DispatchAt ACC_MEM_LO s l.cfg 3
  c1 : AccountView.nextCursor l.cfg s = .ok ep s
  c2 : AccountView.nextCursor ep s = .ok au s
  c3 : AccountView.nextCursor au s = .ok l.targetEscrow s
  c4 : AccountView.nextCursor l.targetEscrow s = .ok tm s
  c5 : AccountView.nextCursor tm s = .ok tp s
  guards : SettleGuards s entry.n l.cfg ep au l.targetEscrow tm tp entry.pid
  geometry : GeoS l.cfg ep au l.targetEscrow tm tp sink
  core : SettleCore s l.cfg ep l.targetEscrow tm tp
  positive : 0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
  mode : s.readU8 (l.cfg.dataPtr + RewOff.burnMode) ≠ 0
  native : s.readU32 (l.targetEscrow.dataPtr + 109) ≠ 0
  handler : s.cpiHandler = defaultCpiHandler
  staging : ∀ z : SvmState, StackRoom z 457 →
    (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → z.mem x = s.mem x) → TailMeta s z →
    Nonempty (NativeSyscallStage s z entry.n l.cfg ep l.targetEscrow tm tp au sink
      (s.readU64 (ep.dataPtr + EpochOff.totalBids)) (s.readU8 (l.cfg.dataPtr + RewOff.pdaBump)))

/-- Both settlement paths are specified by execution inputs, without a post-state certificate. -/
inductive CompiledDbSettleInput (s : SvmState) (l : Layout)
    (ep au tm tp sink : AccountView) : Prop
  | spl (inputs : CompiledSettleInput ACC_MEM_LO s l ep au tm tp sink)
  | native (inputs : CompiledNativeSettleInput s l ep au tm tp sink)

/-- Actual compiled execution determines the settlement effect in either runtime mode. -/
theorem compiledDbSettle_effect {s t : SvmState} {l : Layout} {ep au tm tp sink : AccountView}
    (h : RewardTraceInv l s) (inputs : CompiledDbSettleInput s l ep au tm tp sink)
    (run : RewardModule.dispatch ACC_MEM_LO s = .ok () t) :
    SettlePost l.cfg ep l.targetEscrow tm sink s t ∨
      SettlePostNative l.cfg ep l.targetEscrow tm sink s t := by
  cases inputs with
  | spl inputs =>
    exact Or.inl (compiled_settle_discharge h inputs.entry inputs.active inputs.c1 inputs.c2
      inputs.c3 inputs.c4 inputs.c5 inputs.guards inputs.geometry inputs.accounts inputs.ready run).1
  | native inputs =>
    obtain ⟨post, executed, effect⟩ := settleEpoch_dispatch_wsol_sink
      inputs.entry.parse inputs.c1 inputs.c2 inputs.c3 inputs.c4 inputs.c5 inputs.guards
      inputs.geometry inputs.core inputs.entry.len inputs.entry.op inputs.positive inputs.mode
      inputs.native inputs.handler inputs.staging
    have same : post = t := by
      have eq := executed.symm.trans run
      cases eq
      rfl
    exact Or.inr (same ▸ effect)

/-- Compiled settlement moves every active receipt intact to the settled epoch, for SPL burn
and native wSOL sink execution, including custody under token and lamport debits. -/
theorem complete_op3_settleEpoch_preserves {authPda epKey mintKey sinkKey : Pubkey}
    {L : RewardDbLayout} {c d : AccountDb} {tx : RewardDbTxn} {post : SvmState}
    {view : Pubkey → AccountView} {au tp : AccountView}
    (inv : CompleteRewardDbInv authPda L c)
    (active : L.activeEpoch? = some epKey)
    (inputs : CompiledDbSettleInput (tx.serialize L c) (L.atViews view)
      (view epKey) au (view mintKey) tp (view sinkKey))
    (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post)
    (committed : d = commitTx c tx.metas tx.signers post)
    (frame : SettleFrame (L.atViews view) (view epKey) (tx.serialize L c) post)
    (before : RewardDbReadback L c view (tx.serialize L c))
    (after : RewardDbReadback (L.settle epKey) d view post)
    (owners : ∀ key, dbOwner d key = dbOwner c key)
    (foreign : ∀ key ∈ [mintKey, sinkKey], dbOwner c key ≠ L.progId)
    (footprint : ∀ key, key ≠ L.cfgKey → key ≠ epKey → key ≠ L.targetEscrowKey →
      key ∉ [mintKey, sinkKey] → dbData d key = dbData c key)
    (cfgFrame : ∀ off : Nat, off < 344 →
      byteArrayRead (dbData d L.cfgKey) off = byteArrayRead (dbData c L.cfgKey) off)
    (quoteFrame : dbData d L.quoteVaultKey = dbData c L.quoteVaultKey)
    (epochFrame : ∀ off : Nat, off ≠ 4 → (off < 72 ∨ 80 ≤ off) →
      byteArrayRead (dbData d epKey) off = byteArrayRead (dbData c epKey) off)
    (targetFrame : ∀ off : Nat, (off < 64 ∨ 72 ≤ off) →
      byteArrayRead (dbData d L.targetEscrowKey) off =
        byteArrayRead (dbData c L.targetEscrowKey) off) :
    CompleteRewardDbInv authPda (L.settle epKey) d := by
  have effect := compiledDbSettle_effect (inv.accounting.atViews before) inputs run
  have nativeAccounting {l : Layout} {ep esc tm sink : AccountView} {s t : SvmState}
      (h : RewardTraceInv l s) (active : l.activeEpoch = some ep)
      (post : Percolator.Verify.TypedRewardAccountDbClosureFinal.SettlePostNative
        l.cfg ep esc tm sink s t) (f : SettleFrame l ep s t) :
      RewardTraceInv (l.settle ep) t := by
    have ac := h.activeAccounting ep active
    have eq : readEpoch t ep l.activeReceipts =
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
  have prefixWord (key : Pubkey) (limit : Nat)
      (frame : ∀ off : Nat, off < limit →
        byteArrayRead (dbData d key) off = byteArrayRead (dbData c key) off)
      (off : UInt64) (fit : off.toNat + 8 ≤ limit) :
      dbWord d key off = dbWord c key off := by
    simp (disch := omega) only [dbWord, byteArrayReadU64, byteArrayReadU32, frame]
  have prefixPubkey (key : Pubkey) (limit : Nat)
      (frame : ∀ off : Nat, off < limit →
        byteArrayRead (dbData d key) off = byteArrayRead (dbData c key) off)
      (off : UInt64) (fit : off.toNat + 32 ≤ limit) (small : limit < 2 ^ 64) :
      dbPubkey d key off = dbPubkey c key off := by
    have offsets : (off + 8).toNat = off.toNat + 8 ∧
        (off + 16).toNat = off.toNat + 16 ∧ (off + 24).toNat = off.toNat + 24 := by
      repeat' constructor
      all_goals simp only [UInt64.toNat_add, UInt64.reduceToNat]
      all_goals omega
    simp only [dbPubkey]
    rw [prefixWord key limit frame off (by omega),
      prefixWord key limit frame (off + 8) (by omega),
      prefixWord key limit frame (off + 16) (by omega),
      prefixWord key limit frame (off + 24) (by omega)]
  have cfgPrefix := fun off h => cfgFrame off (by omega)
  have cfgWord := prefixWord L.cfgKey 344 cfgPrefix
  have cfgPubkey := prefixPubkey L.cfgKey 344 cfgPrefix
  have epPrefix : ∀ off : Nat, off < 40 →
      byteArrayRead (dbData d epKey) (off + 8) = byteArrayRead (dbData c epKey) (off + 8) := by
    intro off fit
    exact epochFrame (off + 8) (by omega) (Or.inl (by omega))
  have epWord (off : UInt64) (lo : 8 ≤ off.toNat) (hi : off.toNat + 8 ≤ 72) :
      dbWord d epKey off = dbWord c epKey off := by
    simp (disch := omega) only [dbWord, byteArrayReadU64, byteArrayReadU32, epochFrame]
  have epCfg : dbPubkey d epKey EpochOff.cfg = dbPubkey c epKey EpochOff.cfg := by
    simp only [dbPubkey]
    rw [epWord _ (by decide) (by decide), epWord _ (by decide) (by decide),
      epWord _ (by decide) (by decide), epWord _ (by decide) (by decide)]
  have lowWord (data : ByteArray) : (byteArrayReadU64 data 0).toUInt32 = byteArrayReadU32 data 0 := by
    change ((byteArrayReadU32 data 0).toUInt64 |||
      ((byteArrayReadU32 data 4).toUInt64 <<< 32)).toUInt32 = _
    rw [UInt64.toUInt32_or, UInt32.toUInt32_toUInt64]
    have shift (v : UInt64) : (v <<< 32).toUInt32 = 0 := by
      apply UInt32.toBitVec_inj.mp
      simp [UInt64.toBitVec_toUInt32]
    rw [shift, UInt32.or_zero]
  have epMagic : (dbWord d epKey EpochOff.magic).toUInt32 =
      (dbWord c epKey EpochOff.magic).toUInt32 := by
    simp (disch := decide) only [dbWord, EpochOff.magic, UInt64.reduceToNat, lowWord,
      byteArrayReadU32, epochFrame]
  have oldActive := inv.epochs.active epKey active
  have receipt (rc ep : Pubkey) (epId : UInt64) :
      RewardReceiptBound (L.settle epKey) d rc ep epId ↔ RewardReceiptBound L c rc ep epId := by
    by_cases cfg : rc = L.cfgKey
    · subst rc
      have magic := congrArg UInt64.toUInt32 (cfgWord RewOff.magic (by decide))
      rw [inv.epochs.cfgMagic] at magic
      constructor
      · intro h
        exact False.elim ((by decide : MAGIC_REWARD ≠ MAGIC_BID) (magic.symm.trans h.2.1))
      · intro h
        exact False.elim ((by decide : MAGIC_REWARD ≠ MAGIC_BID)
          (inv.epochs.cfgMagic.symm.trans h.2.1))
    · by_cases epoch : rc = epKey
      · subst rc
        constructor
        · intro h
          exact False.elim ((by decide : MAGIC_EPOCH ≠ MAGIC_BID)
            ((epMagic.trans oldActive.2.1).symm.trans h.2.1))
        · intro h
          exact False.elim ((by decide : MAGIC_EPOCH ≠ MAGIC_BID) (oldActive.2.1.symm.trans h.2.1))
      · by_cases token : rc = L.targetEscrowKey ∨ rc ∈ [mintKey, sinkKey]
        · have old : dbOwner c rc ≠ L.progId := by
            rcases token with rfl | external
            · exact inv.vault_owners.2
            · exact foreign rc external
          constructor
          · intro h
            exact False.elim (old ((owners _).symm.trans h.1))
          · intro h
            exact False.elim (old h.1)
        · have data := footprint rc cfg epoch (fun h => token (Or.inl h))
            (fun h => token (Or.inr h))
          simp only [RewardReceiptBound, RewardDbLayout.settle, dbPubkey, dbWord, data, owners]
  have settledData : ∀ p ∈ L.settledEpochs, dbData d p.1 = dbData c p.1 := by
    intro p member
    have old := inv.epochs.settled p member
    apply footprint p.1
    · intro same
      have magic := old.2.1
      rw [same, show EpochOff.magic = RewOff.magic from rfl, inv.epochs.cfgMagic] at magic
      exact (by decide : MAGIC_REWARD ≠ MAGIC_EPOCH) magic
    · intro same
      exact oldActive.2.2.2.2.1 (List.mem_map.mpr ⟨p, member, same⟩)
    · exact (inv.accounting.binding.not_vault old.1).2
    · intro external
      exact foreign p.1 external old.1
  have binding : RewardDbBinding (L.settle epKey) d := by
    apply binding_rebuild inv.accounting.binding owners
    · intro ep impossible
      cases impossible
    · intro p member
      rcases List.mem_cons.mp member with rfl | member
      · exact inv.accounting.binding.activeOwner epKey active
      · exact inv.accounting.binding.settledOwner p member
    · intro rc member
      simp only [List.nil_append, List.flatMap_cons] at member
      exact inv.accounting.binding.receiptOwner rc member
    · exact cfgPubkey _ (by decide) (by decide)
    · exact cfgPubkey _ (by decide) (by decide)
  have shape : RewardDbShape (L.settle epKey) := by
    constructor
    · simpa only [RewardDbLayout.settle, Option.toList_none, List.nil_append,
        List.map_cons, List.nodup_cons] using And.intro oldActive.2.2.2.2.1 inv.epochs.settledDistinct
    · simpa only [RewardDbLayout.receipts, RewardDbLayout.settle, List.nil_append,
        List.flatMap_cons] using inv.accounting.receiptDistinct
    · intro _
      rfl
  have traceAccounting : RewardTraceInv ((L.settle epKey).atViews view) post := by
    have ha : (L.atViews view).activeEpoch = some (view epKey) := by
      simp only [RewardDbLayout.atViews, active, Option.map_some]
    have result : RewardTraceInv ((L.atViews view).settle (view epKey)) post := by
      rcases effect with burn | native
      · exact settle_preserves (inv.accounting.atViews before) ha burn frame
      · exact nativeAccounting (inv.accounting.atViews before) ha native frame
    exact result
  have accounting : RewardDbInv (L.settle epKey) d := by
    rw [committed] at after binding ⊢
    exact RewardDbInv.of_atViews traceAccounting after shape binding
  have epId := epWord EpochOff.epochId (by decide) (by decide)
  refine ⟨accounting, ?_, ?_, ?_⟩
  · constructor
    · intro ep impossible
      cases impossible
    · intro ep impossible
      cases impossible
    · intro _
      rfl
    · intro p member
      rcases List.mem_cons.mp member with rfl | member
      · refine ⟨?_, ?_⟩
        · exact (List.nodup_append.mp inv.accounting.receiptDistinct).1
        · intro rc
          rw [receipt, epId]
          exact inv.receipts.active epKey active rc
      · refine ⟨(inv.receipts.settled p member).1, ?_⟩
        intro rc
        simp only [receipt, dbWord, settledData p member]
        exact (inv.receipts.settled p member).2 rc
    · intro p member rc epId h
      rcases List.mem_cons.mp member with rfl | member
      · exact inv.receipts.activeComplete epKey active rc epId ((receipt rc epKey epId).mp h)
      · exact inv.receipts.settledComplete p member rc epId ((receipt rc p.1 epId).mp h)
    · intro ep _ untracked rc epId h
      have absent : ep ∉ L.settledEpochs.map Prod.fst := by
        intro member
        exact untracked (List.mem_cons_of_mem _ member)
      have inactive : L.activeEpoch? ≠ some ep := by
        intro same
        have eq : epKey = ep := Option.some.inj (active.symm.trans same)
        exact untracked (eq ▸ List.mem_cons_self)
      exact inv.receipts.untracked ep inactive absent rc epId ((receipt rc ep epId).mp h)
  · constructor
    · exact (congrArg UInt64.toUInt32 (cfgWord RewOff.magic (by decide))).trans inv.epochs.cfgMagic
    · intro ep impossible
      cases impossible
    · intro p member
      rcases List.mem_cons.mp member with rfl | member
      · refine ⟨(owners _).trans oldActive.1, epMagic.trans oldActive.2.1,
          epCfg.trans oldActive.2.2.1, ?_⟩
        have settled := (accounting.epochs (epKey, L.activeReceipts) List.mem_cons_self).2
        rw [settled]
        decide
      · simpa only [RewardDbLayout.settle, dbWord, dbPubkey, dbByte, settledData p member, owners]
          using inv.epochs.settled p member
    · simpa only [RewardDbLayout.settle, List.map_cons, List.nodup_cons]
        using And.intro oldActive.2.2.2.2.1 inv.epochs.settledDistinct
  · have targetPrefix := fun off h => targetFrame off (Or.inl h)
    have targetPubkey := prefixPubkey L.targetEscrowKey 64 targetPrefix
    constructor
    · simpa only [RewardDbLayout.settle, dbByte, RewOff.pdaBump, UInt64.reduceToNat,
        cfgFrame 4 (by decide)] using inv.custody.derived
    · exact inv.custody.offCurve
    · simpa only [RewardDbLayout.settle, dbPubkey, dbWord, quoteFrame] using inv.custody.quoteAuthority
    · exact (targetPubkey 32 (by decide) (by decide)).trans inv.custody.targetAuthority
    · simpa only [RewardDbLayout.settle, quoteFrame] using inv.custody.quoteDelegate
    · simpa (disch := decide) only [RewardDbLayout.settle, byteArrayReadU32, targetFrame]
        using inv.custody.targetDelegate
    · simpa only [RewardDbLayout.settle, quoteFrame] using inv.custody.quoteCloseAuthority
    · simpa (disch := decide) only [RewardDbLayout.settle, byteArrayReadU32, targetFrame]
        using inv.custody.targetCloseAuthority
    · simpa only [RewardDbLayout.settle, dbByte, quoteFrame] using inv.custody.quoteInitialized
    · exact (targetFrame 108 (by decide)).trans inv.custody.targetInitialized
    · exact inv.custody.distinct
    · change dbPubkey d L.quoteVaultKey 0 = dbPubkey d L.cfgKey RewOff.quoteMint
      rw [cfgPubkey RewOff.quoteMint (by decide) (by decide)]
      simpa only [dbPubkey, dbWord, quoteFrame] using inv.custody.quoteMint
    · change dbPubkey d L.targetEscrowKey 0 = dbPubkey d L.cfgKey RewOff.targetMint
      rw [targetPubkey 0 (by decide) (by decide), cfgPubkey RewOff.targetMint (by decide) (by decide)]
      exact inv.custody.targetMint
    · change dbOwner d L.targetEscrowKey = dbPubkey d L.cfgKey RewOff.targetTokProg
      rw [owners, cfgPubkey RewOff.targetTokProg (by decide) (by decide)]
      exact inv.custody.targetProgram


/-- Compiled claim closes one live receipt and preserves accounting, exact tracking, and custody. -/
theorem complete_op4_claimQuote_preserves {authPda epKey bidRecKey destKey : Pubkey}
    {L : RewardDbLayout} {c d : AccountDb} {tx : RewardDbTxn} {post : SvmState}
    {view : Pubkey → AccountView} {bd au qm tp : AccountView}
    {beforeKeys afterKeys : List (Pubkey × List Pubkey)} {preKeys restKeys : List Pubkey}
    {beforeViews afterViews : List (AccountView × List AccountView)}
    {preViews restViews : List AccountView}
    (inv : CompleteRewardDbInv authPda L c)
    (split : L.settledEpochs = beforeKeys ++ (epKey, preKeys ++ bidRecKey :: restKeys) :: afterKeys)
    (inputs : CompiledClaimInput (tx.serialize L c) (L.atViews view)
      (view epKey) (view bidRecKey) bd au (view destKey) qm tp
      beforeViews afterViews preViews restViews)
    (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post)
    (committed : d = commitTx c tx.metas tx.signers post)
    (before : RewardDbReadback L c view (tx.serialize L c))
    (after : RewardDbReadback
      { L with settledEpochs := beforeKeys ++ (epKey, preKeys ++ restKeys) :: afterKeys } d view post)
    (layout : ({ L with settledEpochs := beforeKeys ++ (epKey, preKeys ++ restKeys) :: afterKeys }).atViews
        view = { L.atViews view with
          settledEpochs := beforeViews ++ (view epKey, preViews ++ restViews) :: afterViews })
    (owners : ∀ key, dbOwner d key = dbOwner c key)
    (foreign : dbOwner c destKey ≠ L.progId)
    (footprint : ∀ key, key ≠ L.cfgKey → key ≠ epKey → key ≠ bidRecKey →
      key ≠ L.quoteVaultKey → key ≠ destKey → dbData d key = dbData c key)
    (cfgFrame : ∀ off : Nat, off < 328 →
      byteArrayRead (dbData d L.cfgKey) off = byteArrayRead (dbData c L.cfgKey) off)
    (epochFrame : ∀ off : Nat, off < 96 →
      byteArrayRead (dbData d epKey) off = byteArrayRead (dbData c epKey) off)
    (quoteFrame : ∀ off : Nat, (off < 64 ∨ 72 ≤ off) →
      byteArrayRead (dbData d L.quoteVaultKey) off = byteArrayRead (dbData c L.quoteVaultKey) off)
    (targetFrame : dbData d L.targetEscrowKey = dbData c L.targetEscrowKey)
    (closed : (dbWord d bidRecKey BidOff.magic).toUInt32 = MAGIC_CLOSED) :
    CompleteRewardDbInv authPda
      { L with settledEpochs := beforeKeys ++ (epKey, preKeys ++ restKeys) :: afterKeys } d := by
  have prefixWord (key : Pubkey) (limit : Nat)
      (frame : ∀ off : Nat, off < limit →
        byteArrayRead (dbData d key) off = byteArrayRead (dbData c key) off)
      (off : UInt64) (fit : off.toNat + 8 ≤ limit) :
      dbWord d key off = dbWord c key off := by
    simp (disch := omega) only [dbWord, byteArrayReadU64, byteArrayReadU32, frame]
  have prefixPubkey (key : Pubkey) (limit : Nat)
      (frame : ∀ off : Nat, off < limit →
        byteArrayRead (dbData d key) off = byteArrayRead (dbData c key) off)
      (off : UInt64) (fit : off.toNat + 32 ≤ limit) (small : limit < 2 ^ 64) :
      dbPubkey d key off = dbPubkey c key off := by
    have offsets : (off + 8).toNat = off.toNat + 8 ∧
        (off + 16).toNat = off.toNat + 16 ∧ (off + 24).toNat = off.toNat + 24 := by
      repeat' constructor
      all_goals simp only [UInt64.toNat_add, UInt64.reduceToNat]
      all_goals omega
    simp only [dbPubkey]
    rw [prefixWord key limit frame off (by omega),
      prefixWord key limit frame (off + 8) (by omega),
      prefixWord key limit frame (off + 16) (by omega),
      prefixWord key limit frame (off + 24) (by omega)]
  let L' : RewardDbLayout :=
    { L with settledEpochs := beforeKeys ++ (epKey, preKeys ++ restKeys) :: afterKeys }
  have distinct :
      (beforeKeys.flatMap Prod.snd ++ preKeys ++ bidRecKey ::
        (restKeys ++ afterKeys.flatMap Prod.snd)).Nodup := by
    have nd := (List.nodup_append.mp inv.accounting.receiptDistinct).2.1
    simpa only [split, List.flatMap_append, List.flatMap_cons, List.append_assoc,
      List.cons_append] using nd
  have leftAbsent : bidRecKey ∉ beforeKeys.flatMap Prod.snd ++ preKeys := by
    intro h
    exact (List.nodup_append.mp distinct).2.2 _ h _ List.mem_cons_self rfl
  have rightAbsent : bidRecKey ∉ restKeys ++ afterKeys.flatMap Prod.snd :=
    (List.nodup_cons.mp (List.nodup_append.mp distinct).2.1).1
  have filterBefore : beforeKeys.map
      (fun p => (p.1, p.2.filter (fun rc => rc ≠ bidRecKey))) = beforeKeys := by
    refine Eq.trans ?_ (List.map_id' beforeKeys)
    apply List.map_congr_left
    intro p hp
    have absent : bidRecKey ∉ p.2 := by
      intro h
      exact leftAbsent (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hp, h⟩))
    have eq : p.2.filter (fun rc => rc ≠ bidRecKey) = p.2 := by
      apply List.filter_eq_self.mpr
      intro rc hr
      exact decide_eq_true (fun same => absent (same ▸ hr))
    exact congrArg (fun rs => (p.1, rs)) eq
  have filterAfter : afterKeys.map
      (fun p => (p.1, p.2.filter (fun rc => rc ≠ bidRecKey))) = afterKeys := by
    refine Eq.trans ?_ (List.map_id' afterKeys)
    apply List.map_congr_left
    intro p hp
    have absent : bidRecKey ∉ p.2 := by
      intro h
      exact rightAbsent (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, h⟩))
    have eq : p.2.filter (fun rc => rc ≠ bidRecKey) = p.2 := by
      apply List.filter_eq_self.mpr
      intro rc hr
      exact decide_eq_true (fun same => absent (same ▸ hr))
    exact congrArg (fun rs => (p.1, rs)) eq
  have filterPre : preKeys.filter (fun rc => rc ≠ bidRecKey) = preKeys := by
    apply List.filter_eq_self.mpr
    intro rc hr
    exact decide_eq_true (fun same => leftAbsent (List.mem_append_right _ (same ▸ hr)))
  have filterRest : restKeys.filter (fun rc => rc ≠ bidRecKey) = restKeys := by
    apply List.filter_eq_self.mpr
    intro rc hr
    exact decide_eq_true (fun same => rightAbsent (List.mem_append_left _ (same ▸ hr)))
  have removal : beforeKeys ++ (epKey, preKeys ++ restKeys) :: afterKeys =
      L.settledEpochs.map (fun p => (p.1, p.2.filter (fun rc => rc ≠ bidRecKey))) := by
    simp only [split, List.map_append, List.map_cons, List.filter_append, List.filter_cons,
      ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, reduceIte,
      filterBefore, filterAfter, filterPre, filterRest]
  have shape : RewardDbShape L' := by
    constructor
    · have eq : L'.settledEpochs.map Prod.fst = L.settledEpochs.map Prod.fst := by
        simp only [L', removal, List.map_map, Function.comp_def]
      rw [eq]
      exact inv.accounting.epochDistinct
    · have sub : List.Sublist L'.receipts L.receipts := by
        simp only [RewardDbLayout.receipts, L', split, List.flatMap_append,
          List.flatMap_cons]
        apply List.Sublist.append (List.Sublist.refl _)
        apply List.Sublist.append (List.Sublist.refl _)
        apply List.Sublist.append _ (List.Sublist.refl _)
        exact List.Sublist.append (List.Sublist.refl _) (List.Sublist.cons _ (List.Sublist.refl _))
      exact sub.nodup inv.accounting.receiptDistinct
    · exact inv.receipts.inactive
  have keys : L'.settledEpochs.map Prod.fst = L.settledEpochs.map Prod.fst := by
    simp only [L', removal, List.map_map, Function.comp_def]
  have member : (epKey, preKeys ++ bidRecKey :: restKeys) ∈ L.settledEpochs := by
    rw [split]
    exact List.mem_append_right _ List.mem_cons_self
  have oldReceipt := (inv.receipts.settled _ member).2 bidRecKey |>.mp
    (List.mem_append_right _ List.mem_cons_self)
  have notActive : bidRecKey ∉ L.activeReceipts := by
    intro tracked
    have both := inv.accounting.receiptDistinct
    have settled : bidRecKey ∈ L.settledEpochs.flatMap Prod.snd :=
      List.mem_flatMap.mpr ⟨_, member, List.mem_append_right _ List.mem_cons_self⟩
    exact (List.nodup_append.mp both).2.2 _ tracked _ settled rfl
  have cfgWord := prefixWord L.cfgKey 328 cfgFrame
  have cfgPubkey := prefixPubkey L.cfgKey 328 cfgFrame
  have binding : RewardDbBinding L' d := by
    apply binding_rebuild inv.accounting.binding owners
    · exact inv.accounting.binding.activeOwner
    · intro p member
      obtain ⟨q, hq, eq⟩ := List.mem_map.mp (removal ▸ member)
      exact eq ▸ inv.accounting.binding.settledOwner q hq
    · intro rc member
      rcases List.mem_append.mp member with member | member
      · exact inv.accounting.binding.receiptOwner rc (List.mem_append_left _ member)
      · obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp member
        obtain ⟨q, hq, eq⟩ := List.mem_map.mp (removal ▸ hp)
        subst p
        exact inv.accounting.binding.receiptOwner rc
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, (List.mem_filter.mp hr).1⟩))
    · exact cfgPubkey _ (by decide) (by decide)
    · exact cfgPubkey _ (by decide) (by decide)
  have epWord := prefixWord epKey 96 epochFrame
  have epPubkey := prefixPubkey epKey 96 epochFrame
  have receipt (rc ep : Pubkey) (epId : UInt64) :
      RewardReceiptBound L' d rc ep epId ↔ RewardReceiptBound L c rc ep epId ∧ rc ≠ bidRecKey := by
    by_cases same : rc = bidRecKey
    · subst rc
      simp only [ne_eq, not_true_eq_false, and_false, iff_false]
      intro h
      exact (by decide : MAGIC_CLOSED ≠ MAGIC_BID) (closed.symm.trans h.2.1)
    · have unchanged : RewardReceiptBound L' d rc ep epId ↔ RewardReceiptBound L c rc ep epId := by
        by_cases cfg : rc = L.cfgKey
        · subst rc
          have old := inv.epochs.cfgMagic
          have new := (congrArg UInt64.toUInt32 (cfgWord RewOff.magic (by decide))).trans old
          exact iff_of_false
            (fun h => (by decide : MAGIC_REWARD ≠ MAGIC_BID) (new.symm.trans h.2.1))
            (fun h => (by decide : MAGIC_REWARD ≠ MAGIC_BID) (old.symm.trans h.2.1))
        · by_cases epoch : rc = epKey
          · subst rc
            have old := (inv.epochs.settled _ member).2.1
            have new := (congrArg UInt64.toUInt32 (epWord EpochOff.magic (by decide))).trans old
            exact iff_of_false
              (fun h => (by decide : MAGIC_EPOCH ≠ MAGIC_BID) (new.symm.trans h.2.1))
              (fun h => (by decide : MAGIC_EPOCH ≠ MAGIC_BID) (old.symm.trans h.2.1))
          · by_cases token : rc = L.quoteVaultKey ∨ rc = destKey
            · have old : dbOwner c rc ≠ L.progId := by
                rcases token with rfl | rfl
                · exact inv.vault_owners.1
                · exact foreign
              exact iff_of_false (fun h => old ((owners _).symm.trans h.1)) (fun h => old h.1)
            · have data := footprint rc cfg epoch same (fun h => token (Or.inl h))
                (fun h => token (Or.inr h))
              simp only [RewardReceiptBound, L', dbPubkey, dbWord, data, owners]
      rw [unchanged]
      exact (and_iff_left same).symm
  have epochData (key : Pubkey) (owner : dbOwner c key = L.progId)
      (magic : (dbWord c key EpochOff.magic).toUInt32 = MAGIC_EPOCH) (different : key ≠ epKey) :
      dbData d key = dbData c key := by
    have cfgNe : key ≠ L.cfgKey := by
      intro same
      rw [same, show EpochOff.magic = RewOff.magic from rfl, inv.epochs.cfgMagic] at magic
      exact (by decide : MAGIC_REWARD ≠ MAGIC_EPOCH) magic
    have rcNe : key ≠ bidRecKey := by
      intro same
      rw [same, show EpochOff.magic = BidOff.magic from rfl, oldReceipt.2.1] at magic
      exact (by decide : MAGIC_BID ≠ MAGIC_EPOCH) magic
    exact footprint key cfgNe different rcNe (inv.accounting.binding.not_vault owner).1
      (fun same => foreign (same ▸ owner))
  have epochWord (key : Pubkey) (owner : dbOwner c key = L.progId)
      (magic : (dbWord c key EpochOff.magic).toUInt32 = MAGIC_EPOCH)
      (off : UInt64) (fit : off.toNat + 8 ≤ 96) : dbWord d key off = dbWord c key off := by
    by_cases same : key = epKey
    · subst key
      exact epWord off fit
    · simp only [dbWord, epochData key owner magic same]
  have accounting : RewardDbInv L' d := by
    have compiled : Percolator.Verify.TypedRewardFullTrace.FullCompiledRewardStep
        (L.atViews view) (tx.serialize L c) (L'.atViews view) post := by
      rw [layout]
      exact .claim inputs run
    rw [committed] at after binding ⊢
    exact RewardDbTxn.compiled_preserves_inv inv.accounting before compiled after shape binding
  refine ⟨accounting, ?_, ?_, ?_⟩
  · constructor
    · intro ep active rc
      have old := inv.epochs.active ep active
      rw [epochWord ep old.1 old.2.1 _ (by decide), receipt]
      rw [← inv.receipts.active ep active rc]
      exact (and_iff_left_of_imp (fun h (same : rc = bidRecKey) => notActive (same ▸ h))).symm
    · intro ep active rc epId h
      exact inv.receipts.activeComplete ep active rc epId ((receipt rc ep epId).mp h).1
    · exact inv.receipts.inactive
    · intro p hp
      obtain ⟨q, hq, eq⟩ := List.mem_map.mp (removal ▸ hp)
      subst p
      have old := inv.epochs.settled q hq
      refine ⟨(inv.receipts.settled q hq).1.filter _, ?_⟩
      intro rc
      rw [epochWord q.1 old.1 old.2.1 _ (by decide), receipt]
      simp only [List.mem_filter, decide_eq_true_eq, (inv.receipts.settled q hq).2 rc]
    · intro p hp rc epId h
      obtain ⟨q, hq, eq⟩ := List.mem_map.mp (removal ▸ hp)
      subst p
      have bound := (receipt rc q.1 epId).mp h
      exact List.mem_filter.mpr ⟨inv.receipts.settledComplete q hq rc epId bound.1,
        decide_eq_true bound.2⟩
    · intro ep inactive untracked rc epId h
      rw [keys] at untracked
      exact inv.receipts.untracked ep inactive untracked rc epId ((receipt rc ep epId).mp h).1
  · constructor
    · exact (congrArg UInt64.toUInt32 (cfgWord RewOff.magic (by decide))).trans inv.epochs.cfgMagic
    · intro ep active
      have old := inv.epochs.active ep active
      have different : ep ≠ epKey := by
        intro same
        exact old.2.2.2.2.1 (List.mem_map.mpr ⟨_, member, same.symm⟩)
      have data := epochData ep old.1 old.2.1 different
      change dbOwner d ep = L.progId ∧ _
      rw [cfgPubkey RewOff.activeEpochAcc (by decide) (by decide)]
      simpa only [L', dbWord, dbPubkey, dbByte, data, owners, keys] using old
    · intro p hp
      obtain ⟨q, hq, eq⟩ := List.mem_map.mp (removal ▸ hp)
      subst p
      have old := inv.epochs.settled q hq
      by_cases same : q.1 = epKey
      · rw [same] at old ⊢
        exact ⟨(owners _).trans old.1,
          (congrArg UInt64.toUInt32 (epWord _ (by decide))).trans old.2.1,
          (epPubkey _ (by decide) (by decide)).trans old.2.2.1,
          (fun h => old.2.2.2 ((epochFrame 4 (by decide)).symm.trans h))⟩
      · simpa only [L', dbWord, dbPubkey, dbByte, epochData q.1 old.1 old.2.1 same, owners] using old
    · rw [keys]
      exact inv.epochs.settledDistinct
  · have quotePubkey := prefixPubkey L.quoteVaultKey 64 (fun off h => quoteFrame off (Or.inl h))
    constructor
    · simpa only [L', dbByte, RewOff.pdaBump, UInt64.reduceToNat, cfgFrame 4 (by decide)]
        using inv.custody.derived
    · exact inv.custody.offCurve
    · exact (quotePubkey 32 (by decide) (by decide)).trans inv.custody.quoteAuthority
    · simpa only [L', dbPubkey, dbWord, targetFrame] using inv.custody.targetAuthority
    · simpa (disch := decide) only [L', byteArrayReadU32, quoteFrame] using inv.custody.quoteDelegate
    · simpa only [L', targetFrame] using inv.custody.targetDelegate
    · simpa (disch := decide) only [L', byteArrayReadU32, quoteFrame]
        using inv.custody.quoteCloseAuthority
    · simpa only [L', targetFrame] using inv.custody.targetCloseAuthority
    · exact (quoteFrame 108 (by decide)).trans inv.custody.quoteInitialized
    · simpa only [L', dbByte, targetFrame] using inv.custody.targetInitialized
    · exact inv.custody.distinct
    · change dbPubkey d L.quoteVaultKey 0 = dbPubkey d L.cfgKey RewOff.quoteMint
      rw [quotePubkey 0 (by decide) (by decide), cfgPubkey RewOff.quoteMint (by decide) (by decide)]
      exact inv.custody.quoteMint
    · change dbPubkey d L.targetEscrowKey 0 = dbPubkey d L.cfgKey RewOff.targetMint
      rw [cfgPubkey RewOff.targetMint (by decide) (by decide)]
      simpa only [dbPubkey, dbWord, targetFrame] using inv.custody.targetMint
    · change dbOwner d L.targetEscrowKey = dbPubkey d L.cfgKey RewOff.targetTokProg
      rw [owners, cfgPubkey RewOff.targetTokProg (by decide) (by decide)]
      exact inv.custody.targetProgram


/-- Verified compiled executions with persistent readback and explicit write footprints.
No constructor contains an invariant or an assumed invariant preservation function. -/
inductive VerifiedRewardDbStep (authPda : Pubkey) :
    RewardDbLayout → AccountDb → RewardDbLayout → AccountDb → Prop
  | init {L : RewardDbLayout} {c : AccountDb} {tx : RewardDbTxn} {cfg : AccountView}
      (entry : DispatchAt ACC_MEM_LO (tx.serialize L c) cfg 0)
      (magic : (tx.serialize L c).readU32 (cfg.dataPtr + 0) =
        (dbWord c L.cfgKey RewOff.magic).toUInt32) :
      VerifiedRewardDbStep authPda L c L (tx.execute L c)
  | startEpoch {epKey : Pubkey}
    {L : RewardDbLayout}
    {c d : AccountDb}
    {tx : RewardDbTxn}
    {post : SvmState}
    {view : Pubkey → AccountView}
    {dex mkt auth mint vault tok prog : AccountView}
    {dexKey mktKey dexVaultKey : Pubkey}
    (idle : L.activeEpoch? = none)
    (fresh : epKey ∉ L.settledEpochs.map Prod.fst)
    (inputs : Percolator.Verify.TypedRewardFullTrace.CompiledStartInput
      (tx.serialize L c) (L.atViews view) (view epKey) dex mkt auth mint vault tok prog)
    (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post)
    (committed : d = commitTx c tx.metas tx.signers post)
    (before : RewardDbReadback L c view (tx.serialize L c))
    (after : RewardDbReadback (L.start epKey) d view post)
    (epochOwner : dbOwner c epKey = L.progId)
    (owners : ∀ key, dbOwner d key = dbOwner c key)
    (foreign : ∀ key ∈ [dexKey, mktKey, dexVaultKey], dbOwner c key ≠ L.progId)
    (footprint : ∀ key, key ≠ L.cfgKey → key ≠ epKey → key ≠ L.quoteVaultKey →
      key ∉ [dexKey, mktKey, dexVaultKey] → dbData d key = dbData c key)
    (cfgFrame : ∀ off : Nat, (off < 296 ∨ 328 ≤ off ∧ off < 352 ∨ 376 ≤ off) →
      byteArrayRead (dbData d L.cfgKey) off = byteArrayRead (dbData c L.cfgKey) off)
    (quoteFrame : ∀ off : Nat, (off < 64 ∨ 72 ≤ off) →
      byteArrayRead (dbData d L.quoteVaultKey) off = byteArrayRead (dbData c L.quoteVaultKey) off)
    (targetFrame : dbData d L.targetEscrowKey = dbData c L.targetEscrowKey)
    (epochBlank : (dbWord c epKey EpochOff.magic).toUInt32 = 0)
    (epochMagic : (dbWord d epKey EpochOff.magic).toUInt32 = MAGIC_EPOCH)
    (epochCfg : dbPubkey d epKey EpochOff.cfg = L.cfgKey)
    (epochSettled : dbByte d epKey EpochOff.settled = 0)
    (activeKey : dbPubkey d L.cfgKey RewOff.activeEpochAcc = epKey)
    : VerifiedRewardDbStep authPda L c (L.start epKey) d
  | submitBid {epKey bidRecKey bidderTokKey : Pubkey}
    {L : RewardDbLayout}
    {c d : AccountDb}
    {tx : RewardDbTxn}
    {post : SvmState}
    {view : Pubkey → AccountView}
    {bidder mint tok : AccountView}
    (_unsigned : authPda ∉ tx.signers)
    (active : L.activeEpoch? = some epKey)
    (inputs : Percolator.Verify.TypedRewardFullTrace.CompiledBidInput
      (tx.serialize L c) (L.atViews view) (view epKey) (view bidRecKey) bidder
      (view bidderTokKey) mint tok)
    (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post)
    (committed : d = commitTx c tx.metas tx.signers post)
    (before : RewardDbReadback L c view (tx.serialize L c))
    (after : RewardDbReadback (L.bid bidRecKey) d view post)
    (freshOwner : bidRecKey ∉ L.activeReceipts → dbOwner c bidRecKey = L.progId)
    (owners : ∀ key, dbOwner d key = dbOwner c key)
    (bidderForeign : dbOwner c bidderTokKey ≠ L.progId)
    (footprint : ∀ key, key ≠ epKey → key ≠ bidRecKey → key ≠ bidderTokKey →
      key ≠ L.targetEscrowKey → dbData d key = dbData c key)
    (cfgFrame : dbData d L.cfgKey = dbData c L.cfgKey)
    (quoteFrame : dbData d L.quoteVaultKey = dbData c L.quoteVaultKey)
    (epochFrame : ∀ off : Nat, (off < 64 ∨ 72 ≤ off) →
      byteArrayRead (dbData d epKey) off = byteArrayRead (dbData c epKey) off)
    (targetFrame : ∀ off : Nat, (off < 64 ∨ 72 ≤ off) →
      byteArrayRead (dbData d L.targetEscrowKey) off =
        byteArrayRead (dbData c L.targetEscrowKey) off)
    (receiptRead : (tx.serialize L c).readU32 ((view bidRecKey).dataPtr + BidOff.magic) =
      (dbWord c bidRecKey BidOff.magic).toUInt32)
    (receiptCase : ((dbWord c bidRecKey BidOff.magic).toUInt32 = 0 ∧
        bidRecKey ∉ L.activeReceipts) ∨ bidRecKey ∈ L.activeReceipts)
    (freshFields : bidRecKey ∉ L.activeReceipts →
      (dbWord d bidRecKey BidOff.magic).toUInt32 = MAGIC_BID ∧
      dbPubkey d bidRecKey BidOff.cfg = L.cfgKey ∧
      dbPubkey d bidRecKey BidOff.epochAcc = epKey ∧
      dbWord d bidRecKey BidOff.epochId = dbWord c epKey EpochOff.epochId)
    (topupFrame : bidRecKey ∈ L.activeReceipts → ∀ off : Nat, off < 112 →
      byteArrayRead (dbData d bidRecKey) off = byteArrayRead (dbData c bidRecKey) off)
    : VerifiedRewardDbStep authPda L c (L.bid bidRecKey) d
  | settleEpoch {epKey mintKey sinkKey : Pubkey}
    {L : RewardDbLayout}
    {c d : AccountDb}
    {tx : RewardDbTxn}
    {post : SvmState}
    {view : Pubkey → AccountView}
    {au tp : AccountView}
    (active : L.activeEpoch? = some epKey)
    (inputs : CompiledDbSettleInput (tx.serialize L c) (L.atViews view)
      (view epKey) au (view mintKey) tp (view sinkKey))
    (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post)
    (committed : d = commitTx c tx.metas tx.signers post)
    (frame : SettleFrame (L.atViews view) (view epKey) (tx.serialize L c) post)
    (before : RewardDbReadback L c view (tx.serialize L c))
    (after : RewardDbReadback (L.settle epKey) d view post)
    (owners : ∀ key, dbOwner d key = dbOwner c key)
    (foreign : ∀ key ∈ [mintKey, sinkKey], dbOwner c key ≠ L.progId)
    (footprint : ∀ key, key ≠ L.cfgKey → key ≠ epKey → key ≠ L.targetEscrowKey →
      key ∉ [mintKey, sinkKey] → dbData d key = dbData c key)
    (cfgFrame : ∀ off : Nat, off < 344 →
      byteArrayRead (dbData d L.cfgKey) off = byteArrayRead (dbData c L.cfgKey) off)
    (quoteFrame : dbData d L.quoteVaultKey = dbData c L.quoteVaultKey)
    (epochFrame : ∀ off : Nat, off ≠ 4 → (off < 72 ∨ 80 ≤ off) →
      byteArrayRead (dbData d epKey) off = byteArrayRead (dbData c epKey) off)
    (targetFrame : ∀ off : Nat, (off < 64 ∨ 72 ≤ off) →
      byteArrayRead (dbData d L.targetEscrowKey) off =
        byteArrayRead (dbData c L.targetEscrowKey) off)
    : VerifiedRewardDbStep authPda L c (L.settle epKey) d
  | claimQuote {epKey bidRecKey destKey : Pubkey}
    {L : RewardDbLayout}
    {c d : AccountDb}
    {tx : RewardDbTxn}
    {post : SvmState}
    {view : Pubkey → AccountView}
    {bd au qm tp : AccountView}
    {beforeKeys afterKeys : List (Pubkey × List Pubkey)}
    {preKeys restKeys : List Pubkey}
    {beforeViews afterViews : List (AccountView × List AccountView)}
    {preViews restViews : List AccountView}
    (split : L.settledEpochs = beforeKeys ++ (epKey, preKeys ++ bidRecKey :: restKeys) :: afterKeys)
    (inputs : CompiledClaimInput (tx.serialize L c) (L.atViews view)
      (view epKey) (view bidRecKey) bd au (view destKey) qm tp
      beforeViews afterViews preViews restViews)
    (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post)
    (committed : d = commitTx c tx.metas tx.signers post)
    (before : RewardDbReadback L c view (tx.serialize L c))
    (after : RewardDbReadback
      { L with settledEpochs := beforeKeys ++ (epKey, preKeys ++ restKeys) :: afterKeys } d view post)
    (layout : ({ L with settledEpochs := beforeKeys ++ (epKey, preKeys ++ restKeys) :: afterKeys }).atViews
        view = { L.atViews view with
          settledEpochs := beforeViews ++ (view epKey, preViews ++ restViews) :: afterViews })
    (owners : ∀ key, dbOwner d key = dbOwner c key)
    (foreign : dbOwner c destKey ≠ L.progId)
    (footprint : ∀ key, key ≠ L.cfgKey → key ≠ epKey → key ≠ bidRecKey →
      key ≠ L.quoteVaultKey → key ≠ destKey → dbData d key = dbData c key)
    (cfgFrame : ∀ off : Nat, off < 328 →
      byteArrayRead (dbData d L.cfgKey) off = byteArrayRead (dbData c L.cfgKey) off)
    (epochFrame : ∀ off : Nat, off < 96 →
      byteArrayRead (dbData d epKey) off = byteArrayRead (dbData c epKey) off)
    (quoteFrame : ∀ off : Nat, (off < 64 ∨ 72 ≤ off) →
      byteArrayRead (dbData d L.quoteVaultKey) off = byteArrayRead (dbData c L.quoteVaultKey) off)
    (targetFrame : dbData d L.targetEscrowKey = dbData c L.targetEscrowKey)
    (closed : (dbWord d bidRecKey BidOff.magic).toUInt32 = MAGIC_CLOSED)
    : VerifiedRewardDbStep authPda L c
      { L with settledEpochs := beforeKeys ++ (epKey, preKeys ++ restKeys) :: afterKeys } d
  | revert {L : RewardDbLayout} {c : AccountDb} {tx : RewardDbTxn}
      {code : UInt64} {failed : SvmState}
      (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .err code failed) :
      VerifiedRewardDbStep authPda L c L (tx.execute L c)
  | slot (L : RewardDbLayout) (c : AccountDb) (next : UInt64) (mono : c.slot ≤ next) :
      VerifiedRewardDbStep authPda L c L { c with slot := next }
  | donation {L : RewardDbLayout} {c d : AccountDb} (increase : RewardDbDonation L c d) :
      VerifiedRewardDbStep authPda L c L d

/-- Every verified compiled step preserves all four components of the complete invariant. -/
theorem verifiedRewardDbStep_preserves_inv {authPda : Pubkey}
    {L L' : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv authPda L c) (step : VerifiedRewardDbStep authPda L c L' d) :
    CompleteRewardDbInv authPda L' d := by
  cases step with
  | init entry magic => exact (complete_op0_init_preserves inv entry magic).choose_spec.choose_spec.2
  | startEpoch idle fresh inputs run committed before after epochOwner owners foreign footprint cfgFrame quoteFrame
      targetFrame epochBlank epochMagic epochCfg epochSettled activeKey =>
    exact complete_op1_startEpoch_preserves inv
      idle fresh inputs run committed before
      after epochOwner owners foreign footprint cfgFrame
      quoteFrame targetFrame epochBlank epochMagic epochCfg epochSettled
      activeKey
  | submitBid _unsigned active inputs run committed before after freshOwner owners bidderForeign footprint cfgFrame
      quoteFrame epochFrame targetFrame receiptRead receiptCase freshFields topupFrame =>
    exact complete_op2_submitBid_preserves inv
      _unsigned active inputs run committed before
      after freshOwner owners bidderForeign footprint cfgFrame
      quoteFrame epochFrame targetFrame receiptRead receiptCase freshFields
      topupFrame
  | settleEpoch active inputs run committed frame before after owners foreign footprint cfgFrame
      quoteFrame epochFrame targetFrame =>
    exact complete_op3_settleEpoch_preserves inv
      active inputs run committed frame
      before after owners foreign footprint
      cfgFrame quoteFrame epochFrame targetFrame
  | claimQuote split inputs run committed before after layout owners foreign footprint cfgFrame
      epochFrame quoteFrame targetFrame closed =>
    exact complete_op4_claimQuote_preserves inv
      split inputs run committed before after
      layout owners foreign footprint cfgFrame
      epochFrame quoteFrame targetFrame closed
  | revert run => exact completeRewardDb_revert_preserves_inv inv run
  | slot => exact inv.slot _
  | donation increase => exact completeRewardDb_donation_preserves_inv inv increase

/-- Reflexive transitive closure of verified database executions. -/
inductive VerifiedRewardDbTrace (authPda : Pubkey) :
    RewardDbLayout → AccountDb → RewardDbLayout → AccountDb → Prop
  | refl (L : RewardDbLayout) (c : AccountDb) : VerifiedRewardDbTrace authPda L c L c
  | step {L₀ L₁ L₂ : RewardDbLayout} {c d e : AccountDb}
      (previous : VerifiedRewardDbTrace authPda L₀ c L₁ d)
      (next : VerifiedRewardDbStep authPda L₁ d L₂ e) : VerifiedRewardDbTrace authPda L₀ c L₂ e

/-- Complete database safety follows by induction over freshly serialized compiled executions. -/
theorem verifiedRewardDbTrace_preserves_inv {authPda : Pubkey}
    {L₀ L : RewardDbLayout} {c₀ c : AccountDb}
    (initial : CompleteRewardDbInv authPda L₀ c₀)
    (trace : VerifiedRewardDbTrace authPda L₀ c₀ L c) : CompleteRewardDbInv authPda L c := by
  induction trace with
  | refl => exact initial
  | step previous next ih => exact verifiedRewardDbStep_preserves_inv (ih initial) next

open Percolator.Verify.TypedRewardAccountDbClosureFinal
open Percolator.Verify.TypedRewardClaimExists
open Percolator.Verify.TypedRewardSettleAndTrace

/-- Settlement request guards apart from the settled flag and overflow bounds derived from safety. -/
structure VerifiedSettleRequest (s : SvmState) (cfg ep esc tm tp : AccountView) : Prop where
  activePos : 0 < (s.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat
  epKey : decide (readPubkey s ep.keyPtr =
      readPubkey s (cfg.dataPtr + RewOff.activeEpochAcc)) = true
  slotGe : (s.readU64 (ep.dataPtr + EpochOff.endSlot)).toNat ≤ s.slot.toNat
  escKey : decide (readPubkey s esc.keyPtr = readPubkey s (cfg.dataPtr + RewOff.targetEscrow)) = true
  tmKey : decide (readPubkey s tm.keyPtr = readPubkey s (cfg.dataPtr + RewOff.targetMint)) = true
  tpKey : decide (readPubkey s tp.keyPtr = readPubkey s (cfg.dataPtr + RewOff.targetTokProg)) = true
  room : StackRoom s 520
  align : s.stackSp.toNat % 8 = 0
  virt3 : (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat + 3 < 2 ^ 64
  denomFit : (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
    (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64

/-- Backing and epoch binding supply the missing runtime settlement obligations. -/
theorem complete_settleCore {authPda epKey : Pubkey} {L : RewardDbLayout} {c : AccountDb}
    {view : Pubkey → AccountView} {s : SvmState} {tm tp : AccountView}
    (inv : CompleteRewardDbInv authPda L c) (active : L.activeEpoch? = some epKey)
    (reads : RewardDbReadback L c view s)
    (request : VerifiedSettleRequest s (view L.cfgKey) (view epKey) (view L.targetEscrowKey) tm tp) :
    SettleCore s (view L.cfgKey) (view epKey) (view L.targetEscrowKey) tm tp := by
  have ha : (L.atViews view).activeEpoch = some (view epKey) := by
    simp only [RewardDbLayout.atViews, active, Option.map_some]
  have bounds := (inv.accounting.atViews reads).settle_bounds ha
  exact ⟨request.activePos, request.epKey,
    (reads.activeFlag epKey active).trans (inv.epochs.active epKey active).2.2.2.1,
    request.slotGe, request.escKey, request.tmKey, request.tpKey, request.room, request.align,
    request.virt3, request.denomFit, bounds.1, bounds.2.1⟩

/-- Trace-composed constructive settlement with spl burn and derived bucket bounds. -/
theorem verifiedRewardDbTrace_settleEpoch_liveness_spl_burn {authPda epKey : Pubkey}
    {L₀ L : RewardDbLayout} {c₀ c : AccountDb} {tx : RewardDbTxn}
    {view : Pubkey → AccountView} {n : UInt64}
    {au tm tp sink : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (initial : CompleteRewardDbInv authPda L₀ c₀)
    (trace : VerifiedRewardDbTrace authPda L₀ c₀ L c)
    (active : L.activeEpoch? = some epKey)
    (reads : RewardDbReadback L c view (tx.serialize L c))
    (request : VerifiedSettleRequest (tx.serialize L c)
      (view L.cfgKey) (view epKey) (view L.targetEscrowKey) tm tp)
    (parse : parseIxOnly ACC_MEM_LO (tx.serialize L c) = .ok (n, (view L.cfgKey), ix, pid) (tx.serialize L c))
    (c1 : AccountView.nextCursor (view L.cfgKey) (tx.serialize L c) = .ok (view epKey) (tx.serialize L c))
    (c2 : AccountView.nextCursor (view epKey) (tx.serialize L c) = .ok au (tx.serialize L c))
    (c3 : AccountView.nextCursor au (tx.serialize L c) = .ok (view L.targetEscrowKey) (tx.serialize L c))
    (c4 : AccountView.nextCursor (view L.targetEscrowKey) (tx.serialize L c) = .ok tm (tx.serialize L c))
    (c5 : AccountView.nextCursor tm (tx.serialize L c) = .ok tp (tx.serialize L c))
    (guards : SettleGuards (tx.serialize L c) n (view L.cfgKey) (view epKey) au (view L.targetEscrowKey) tm tp pid)
    (geo : GeoS (view L.cfgKey) (view epKey) au (view L.targetEscrowKey) tm tp sink)
    (len : decide (ix.len ≥ 1) = true) (op : (tx.serialize L c).readU8 ix.ptr = 3)
    (mode : (tx.serialize L c).readU8 ((view L.cfgKey).dataPtr + RewOff.burnMode) = 0)
    (handler : (tx.serialize L c).cpiHandler = defaultCpiHandler)
    (staging : ∀ z : SvmState, StackRoom z 457 →
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → z.mem x = (tx.serialize L c).mem x) → TailMeta (tx.serialize L c) z →
      Nonempty (BurnSyscallStage z (view L.cfgKey) (view L.targetEscrowKey) tm tp au
        ((tx.serialize L c).readU64 ((view epKey).dataPtr + EpochOff.totalBids))
        ((tx.serialize L c).readU8 ((view L.cfgKey).dataPtr + RewOff.pdaBump)))) :
    ∃ post, RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post ∧
      SettlePost (view L.cfgKey) (view epKey) (view L.targetEscrowKey) tm sink (tx.serialize L c) post := by
  have current := verifiedRewardDbTrace_preserves_inv initial trace
  have core := complete_settleCore current active reads request
  exact settleEpoch_dispatch_spl_burn
    parse c1 c2 c3 c4 c5 guards
    geo core len op mode handler staging

/-- Trace-composed constructive settlement with wsol sink and derived bucket bounds. -/
theorem verifiedRewardDbTrace_settleEpoch_liveness_wsol_sink {authPda epKey : Pubkey}
    {L₀ L : RewardDbLayout} {c₀ c : AccountDb} {tx : RewardDbTxn}
    {view : Pubkey → AccountView} {n : UInt64}
    {au tm tp sink : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (initial : CompleteRewardDbInv authPda L₀ c₀)
    (trace : VerifiedRewardDbTrace authPda L₀ c₀ L c)
    (active : L.activeEpoch? = some epKey)
    (reads : RewardDbReadback L c view (tx.serialize L c))
    (request : VerifiedSettleRequest (tx.serialize L c)
      (view L.cfgKey) (view epKey) (view L.targetEscrowKey) tm tp)
    (parse : parseIxOnly ACC_MEM_LO (tx.serialize L c) = .ok (n, (view L.cfgKey), ix, pid) (tx.serialize L c))
    (c1 : AccountView.nextCursor (view L.cfgKey) (tx.serialize L c) = .ok (view epKey) (tx.serialize L c))
    (c2 : AccountView.nextCursor (view epKey) (tx.serialize L c) = .ok au (tx.serialize L c))
    (c3 : AccountView.nextCursor au (tx.serialize L c) = .ok (view L.targetEscrowKey) (tx.serialize L c))
    (c4 : AccountView.nextCursor (view L.targetEscrowKey) (tx.serialize L c) = .ok tm (tx.serialize L c))
    (c5 : AccountView.nextCursor tm (tx.serialize L c) = .ok tp (tx.serialize L c))
    (guards : SettleGuards (tx.serialize L c) n (view L.cfgKey) (view epKey) au (view L.targetEscrowKey) tm tp pid)
    (geo : GeoS (view L.cfgKey) (view epKey) au (view L.targetEscrowKey) tm tp sink)
    (len : decide (ix.len ≥ 1) = true) (op : (tx.serialize L c).readU8 ix.ptr = 3)
    (positive : 0 < ((tx.serialize L c).readU64 ((view epKey).dataPtr + EpochOff.totalBids)).toNat)
    (mode : (tx.serialize L c).readU8 ((view L.cfgKey).dataPtr + RewOff.burnMode) ≠ 0)
    (native : (tx.serialize L c).readU32 ((view L.targetEscrowKey).dataPtr + 109) ≠ 0)
    (handler : (tx.serialize L c).cpiHandler = defaultCpiHandler)
    (staging : ∀ z : SvmState, StackRoom z 457 →
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → z.mem x = (tx.serialize L c).mem x) → TailMeta (tx.serialize L c) z →
      Nonempty (NativeSyscallStage (tx.serialize L c) z n (view L.cfgKey) (view epKey)
        (view L.targetEscrowKey) tm tp au sink
        ((tx.serialize L c).readU64 ((view epKey).dataPtr + EpochOff.totalBids))
        ((tx.serialize L c).readU8 ((view L.cfgKey).dataPtr + RewOff.pdaBump)))) :
    ∃ post, RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post ∧
      SettlePostNative (view L.cfgKey) (view epKey) (view L.targetEscrowKey) tm sink (tx.serialize L c) post := by
  have current := verifiedRewardDbTrace_preserves_inv initial trace
  have core := complete_settleCore current active reads request
  exact settleEpoch_dispatch_wsol_sink
    parse c1 c2 c3 c4 c5 guards
    geo core len op positive mode native handler
    staging

/-- The complete trace supplies claim counters and solvency to compiled claim execution. -/
theorem verifiedRewardDbTrace_claimQuote_liveness {authPda : Pubkey}
    {L₀ L : RewardDbLayout} {c₀ c : AccountDb} {tx : RewardDbTxn}
    {view : Pubkey → AccountView} {ep rc bd au dt qm tp : AccountView}
    {before after : List (AccountView × List AccountView)} {pre rest : List AccountView}
    (initial : CompleteRewardDbInv authPda L₀ c₀)
    (trace : VerifiedRewardDbTrace authPda L₀ c₀ L c) (reads : RewardDbReadback L c view (tx.serialize L c))
    (cfgMeta : (tx.metas[0]?).map TxAccMeta.key = some L.cfgKey)
    (inputs : CompiledClaimInput (tx.serialize L c) (L.atViews view)
      ep rc bd au dt qm tp before after pre rest) :
    ∃ post, RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post ∧
      tx.Succeeds L c (commitTx c tx.metas tx.signers post) ∧
      tx.execute L c = commitTx c tx.metas tx.signers post ∧
      ClaimPost (view L.cfgKey) ep rc bd (view L.quoteVaultKey) dt (tx.serialize L c) post := by
  exact (verifiedRewardDbTrace_preserves_inv initial trace).claimQuote_liveness reads cfgMeta inputs

end Percolator.Verify.TypedRewardAccountDbOpPres

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardAccountDbOpPres."
