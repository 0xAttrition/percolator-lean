import Percolator.Verify.TypedSameSlotPoolVaultWdRights

/-!
Mid-state pool ownership, original slot-length readback, and mid-to-post
CPI invariance bridge for `PercolatorVault` Op 3 (`WithdrawVault`) in Issue #138.
-/

namespace Percolator.Verify.TypedSameSlotPoolVaultWdCpi

open LeanSVM LeanSVM.Verify LeanSVM.CPI Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault Percolator.Verify.TypedShareLedgerVaultOps
open Percolator.Verify.TypedShareLedgerVaultWithdraw
open Percolator.Verify.TypedShareLedgerVaultWithdrawCommit
open Percolator.Verify.TypedShareLedgerVaultTakeover
open Percolator.Verify.TypedShareLedgerVaultTakeoverCommit
open Percolator.Verify.TypedSameSlotPoolTypes Percolator.Verify.TypedSameSlotPoolVaultPres
open Percolator.Verify.TypedSameSlotPoolVaultWdBook

theorem wd_mid_pool {p : Pool} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : Percolator.Verify.TypedVaultWithdrawExists.Accs} {payout mk nm : UInt64}
    {u t : SvmState} {b : TxSlotBundle c metas signers ix p.program 11}
    (hk : p.kind = .vault) (inv : PoolLedger p c)
    (st : WdStaged p c metas signers ix hCpi a payout mk nm u t b) :
    ∃ v, (commitTx c metas signers u).accts p.key = some v ∧ v.owner = p.program := by
  have hFacts := withdraw_pre_cpi_facts b st.nd st.frame
  by_cases hk0 : p.key = b.key 0
  · rw [hk0]
    have rb0 := TxCommitFrame.readback_of_fields st.poolWr (hFacts.1 0).1 (hFacts.1 0).2
    have hlu := commitTx_writable_at_slot c metas signers u st.poolWr.2
      (Nat.lt_of_lt_of_le (by decide) b.hLen) rfl (b.hNonDup 0 (st.nd 0))
    refine ⟨_, hlu, ?_⟩
    have ho := rb0.owner_eq.trans st.poolOwn
    simpa only [Chain.acctOrEmpty, hlu] using ho
  · obtain ⟨_, _, hInv⟩ := vault_live_of_ledger hk inv
    obtain ⟨v0, hv0⟩ := hInv.vaultPresent
    have hk1 : p.key ≠ b.key 1 := by
      intro eq
      obtain ⟨vl, hvl, _, hvsz, _⟩ := hInv.vaultLive
      have hsz : (b.acct 1).data.size = PvOff.size.toNat := by
        change (c.acctOrEmpty (b.key 1)).data.size = PvOff.size.toNat
        rw [← eq, Chain.acctOrEmpty, hvl]
        exact hvsz
      have h152 := st.recSz
      change (b.acct 1).data.size = 304 at hsz
      change (b.acct 1).data.size = 152 at h152
      omega
    obtain ⟨vm, hvm, hown, _, _⟩ := hFacts.2.present p.key v0 (fun hc => hc.elim hk0 hk1) hv0
    exact ⟨vm, hvm, hown.trans (by simpa only [Chain.acctOrEmpty, hv0] using hInv.vaultOwned)⟩

theorem wd_entry_lengths {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {u : SvmState}
    {b : TxSlotBundle c metas signers ix progId 11}
    (nd : ∀ i, b.nonDup i = true) (hFrame : MemStackOr b.sPre u (withdrawFootprint b)) :
    ∀ i, (u.readU64 ((txSlotLayout c metas signers ix progId hCpi b.hB).lamportsPtr i + 8)).toNat =
      (txSlotLayout c metas signers ix progId hCpi b.hB).origLen i := by
  let L := txSlotLayout c metas signers ix progId hCpi b.hB
  have hFacts := withdraw_pre_cpi_facts b nd hFrame
  have hSuf := Percolator.Verify.TypedShareLedgerVaultTrace.withdraw_suffix_frame b nd hFrame
  have hvalid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi b.hB
  intro i
  have hAddr : L.lamportsPtr i + 8 = L.slotPtr i + ABI.accDataLenOffset := by
    change L.slotPtr i + ABI.accLamportsOffset + 8 = _
    rw [u64_add_assoc]
    rfl
  rw [hAddr]
  have preLength : (b.sPre.readU64 (L.slotPtr i + ABI.accDataLenOffset)).toNat = L.origLen i := by
    have h := hvalid.slotsValid i.val.val i.val.isLt
    have ihi : i.val.val < (txAccSpecs c metas signers).length := i.val.isLt
    have nondup : ((txAccSpecs c metas signers)[i.val.val]'ihi).isDup = false := i.property
    unfold ValidAccSlot at h
    split at h
    · rename_i dup
      exact False.elim (Bool.false_ne_true (nondup.symm.trans dup))
    · have hdl := h.2.2.2.2.2.2.2.1
      rw [serializeTxWithCpi_readU64] at hdl
      exact congrArg UInt64.toNat hdl
  by_cases hlt : i.val.val < 11
  · let j : Fin 11 := ⟨i.val.val, hlt⟩
    have after := (hFacts.1 j).2
    have head := (b.slot_info (nd j)).2.2.2.2.2.2.1
    have hlt64 : (b.acct j).data.size < 2 ^ 64 := by
      have := (b.slot_info (nd j)).2.1
      omega
    have before : (b.sPre.readU64 (b.slotPtr j.val + ABI.accDataLenOffset)).toNat =
        (b.acct j).data.size := by
      rw [head, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64]
    exact after.trans (before.symm.trans preLength)
  · have hge : (b.slotPtr 3).toNat ≤ (L.slotPtr i).toNat := by
      change (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat ≤
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i.val.val).toNat
      rw [hvalid.accPtr_toNat (by rw [txAccSpecs_length]
                                  have := b.hLen
                                  omega),
          hvalid.accPtr_toNat (Nat.le_of_lt i.val.isLt)]
      have := accOffsetNat_mono (accs := txAccSpecs c metas signers) (by omega : 3 ≤ i.val.val)
        (Nat.le_of_lt i.val.isLt)
      omega
    have h80 : (L.slotPtr i + ABI.accDataLenOffset).toNat = (L.slotPtr i).toNat + 80 := by
      have := L.fits i
      exact u64_add_toNat_noWrap (by change (L.slotPtr i).toNat + 80 < 2 ^ 64
                                     omega)
    have hEq : u.readU64 (L.slotPtr i + ABI.accDataLenOffset) =
        b.sPre.readU64 (L.slotPtr i + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by have := L.fits i
                                   omega) (fun x hx => hSuf x (by unfold inSpan at hx
                                                                  omega))
    rw [hEq]
    exact preLength

theorem wd_mid_to_post {p : Pool} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {u t : SvmState} (hk : p.kind = .vault) (bounds : AgaveTxBounds c metas signers ix)
    (hMidPool : ∃ v, (commitTx c metas signers u).accts p.key = some v ∧ v.owner = p.program)
    (hOwned : ∀ (i : OriginalSlotIndex (txAccSpecs c metas signers)) (key : Pubkey) (exec : Bool),
      readPubkey u ((txSlotLayout c metas signers ix p.program hCpi bounds).ownerPtr i) =
        p.program →
      (readChainAcctFromSlot t key
        ((txSlotLayout c metas signers ix p.program hCpi bounds).slotPtr i) exec).owner =
        (readChainAcctFromSlot u key
          ((txSlotLayout c metas signers ix p.program hCpi bounds).slotPtr i) exec).owner ∧
      (readChainAcctFromSlot t key
        ((txSlotLayout c metas signers ix p.program hCpi bounds).slotPtr i) exec).data =
        (readChainAcctFromSlot u key
          ((txSlotLayout c metas signers ix p.program hCpi bounds).slotPtr i) exec).data)
    (hAssigned : ∀ (i : OriginalSlotIndex (txAccSpecs c metas signers)) (key : Pubkey) (exec : Bool),
      readPubkey u ((txSlotLayout c metas signers ix p.program hCpi bounds).ownerPtr i) ≠
        p.program →
      readPubkey t ((txSlotLayout c metas signers ix p.program hCpi bounds).ownerPtr i) =
        p.program →
      byteArrayReadU32 (readChainAcctFromSlot t key
        ((txSlotLayout c metas signers ix p.program hCpi bounds).slotPtr i) exec).data 0 = 0) :
    timing p (commitTx c metas signers t) = timing p (commitTx c metas signers u) ∧
      ∀ r, rights p (commitTx c metas signers t) r ≤
        rights p (commitTx c metas signers u) r := by
  let L := txSlotLayout c metas signers ix p.program hCpi bounds
  let mid := commitTx c metas signers u
  let post := commitTx c metas signers t
  have hTim : timing p post = timing p mid := by
    obtain ⟨am, ham, hown⟩ := hMidPool
    have hdata : (post.acctOrEmpty p.key).data = (mid.acctOrEmpty p.key).data := by
      by_cases wr : metaIsWritable metas p.key = true
      · obtain ⟨j, hj, keyEq, ndj, lookup⟩ := commitTx_writable_slot c metas signers u wr
        let i : OriginalSlotIndex (txAccSpecs c metas signers) :=
          ⟨⟨j, by simpa only [txAccSpecs_length] using hj⟩, ndj⟩
        have same : readChainAcctFromSlot u p.key (L.slotPtr i)
            (c.acctOrEmpty p.key).executable = am := Option.some.inj (lookup.symm.trans ham)
        have hOwnS : readPubkey u (L.ownerPtr i) = p.program := by
          change (readChainAcctFromSlot u p.key (L.slotPtr i)
            (c.acctOrEmpty p.key).executable).owner = p.program
          rw [same, hown]
        have hEq := hOwned i p.key (c.acctOrEmpty p.key).executable hOwnS
        have hPost : post.accts p.key = some (readChainAcctFromSlot t p.key (L.slotPtr i)
            (c.acctOrEmpty p.key).executable) :=
          commitTx_writable_at_slot c metas signers t wr hj keyEq ndj
        change (match post.accts p.key with | some a => a | none => _).data =
          (match mid.accts p.key with | some a => a | none => _).data
        rw [hPost, ham]
        exact hEq.2.trans (congrArg ChainAcct.data same)
      · have ro := Bool.eq_false_iff.mpr wr
        have hEq : post.accts p.key = mid.accts p.key :=
          (commitTx_readOnly_eq c metas signers t ro).trans
            (commitTx_readOnly_eq c metas signers u ro).symm
        simp only [Chain.acctOrEmpty, hEq]
    unfold timing
    simp only [hk, hdata]
  refine ⟨hTim, ?_⟩
  intro r
  unfold rights
  rw [hTim]
  change eligible (timing p mid) c.slot.toNat (receipt p post r) ≤
    eligible (timing p mid) c.slot.toNat (receipt p mid r)
  by_cases hcond : (liveReceiptB vaultReceiptLayout p.program p.key post r &&
      (byteArrayReadPubkey (post.acctOrEmpty r).data PvRecOff.owner.toNat == p.owner)) = true
  · by_cases wr : metaIsWritable metas r = true
    · simp only [Bool.and_eq_true] at hcond
      have hlive := hcond.1
      unfold liveReceiptB at hlive
      cases hp : post.accts r with
      | none =>
          simp only [hp] at hlive
          cases hlive
      | some bp =>
          simp only [hp, Bool.and_eq_true, beq_iff_eq] at hlive
          obtain ⟨j, hj, keyEq, ndj, lookup⟩ := commitTx_writable_slot c metas signers t wr
          let i : OriginalSlotIndex (txAccSpecs c metas signers) :=
            ⟨⟨j, by simpa only [txAccSpecs_length] using hj⟩, ndj⟩
          have same : readChainAcctFromSlot t r (L.slotPtr i) (c.acctOrEmpty r).executable = bp :=
            Option.some.inj (lookup.symm.trans hp)
          by_cases hOwnS : readPubkey u (L.ownerPtr i) = p.program
          · have hEq := hOwned i r (c.acctOrEmpty r).executable hOwnS
            have hMid : mid.accts r = some (readChainAcctFromSlot u r (L.slotPtr i)
                (c.acctOrEmpty r).executable) :=
              commitTx_writable_at_slot c metas signers u wr hj keyEq ndj
            have hdat : (post.acctOrEmpty r).data = (mid.acctOrEmpty r).data := by
              change (match post.accts r with | some a => a | none => _).data =
                (match mid.accts r with | some a => a | none => _).data
              rw [hp, hMid, ← same]
              exact hEq.2
            have hRecEq : receipt p post r = receipt p mid r := by
              have hEq1 : (readChainAcctFromSlot t r (L.slotPtr i)
                  (c.acctOrEmpty r).executable).owner =
                (readChainAcctFromSlot u r (L.slotPtr i)
                  (c.acctOrEmpty r).executable).owner := hEq.1
              have hEq2 : (readChainAcctFromSlot t r (L.slotPtr i)
                  (c.acctOrEmpty r).executable).data =
                (readChainAcctFromSlot u r (L.slotPtr i)
                  (c.acctOrEmpty r).executable).data := hEq.2
              unfold receipt liveReceiptB
              rw [hk, hp, hMid, hdat, ← same]
              dsimp only
              simp only [hEq1, hEq2]
            rw [hRecEq]
            exact Nat.le_refl _
          · have hOwnT : readPubkey t (L.ownerPtr i) = p.program := by
              change (readChainAcctFromSlot t r (L.slotPtr i)
                (c.acctOrEmpty r).executable).owner = p.program
              rw [same, hlive.1.1.1]
            have hZero := hAssigned i r (c.acctOrEmpty r).executable hOwnS hOwnT
            rw [same, hlive.1.2] at hZero
            exact False.elim (by cases hZero)
    · have ro := Bool.eq_false_iff.mpr wr
      have hEq : post.accts r = mid.accts r :=
        (commitTx_readOnly_eq c metas signers t ro).trans
          (commitTx_readOnly_eq c metas signers u ro).symm
      rw [receipt_eq_of_acct_eq hEq]
      exact Nat.le_refl _
  · have hzero : rights p post r = 0 :=
      vault_rights_zero_of_cond_false hk (Bool.eq_false_iff.mpr hcond)
    unfold rights at hzero
    rw [hTim] at hzero
    change eligible (timing p mid) c.slot.toNat (receipt p post r) = 0 at hzero
    rw [hzero]
    exact Nat.zero_le _

theorem wd_transfer_config (perc trail : AccountView) (accs amount vk count : Ptr)
    (bump : UInt8) :
    TakeoverConfig (cpiVaultTransfer7 perc accs IxOp.withdrawCollateral amount vk bump 1 trail count) := by
  unfold cpiVaultTransfer7
  iterate 8
    refine TakeoverConfig.bind (TakeoverConfig.pureM SvmPeel.PureOp.pureM) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.alloc _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.store8 _ _ _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.store64 _ _ _) (fun _ => ?_)
  iterate 7
    refine TakeoverConfig.bind (TakeoverConfig.write_meta _ _ _ _) (fun _ => ?_)
  iterate 7
    refine TakeoverConfig.bind (TakeoverConfig.info _ _) (fun _ => ?_)
  apply TakeoverConfig.ite (0 < count)
  · intro _
    refine TakeoverConfig.bind (takeover_trail_config _ _ _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.instruction _ _ _ _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.seeds _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.syscall _ _ _ _ _) (fun _ => ?_)
    exact TakeoverConfig.pureM SvmPeel.PureOp.pureM
  · intro _
    refine TakeoverConfig.bind (TakeoverConfig.instruction _ _ _ _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.seeds _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.syscall _ _ _ _ _) (fun _ => ?_)
    exact TakeoverConfig.pureM SvmPeel.PureOp.pureM

end Percolator.Verify.TypedSameSlotPoolVaultWdCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolVaultWdCpi."

#print axioms Percolator.Verify.TypedSameSlotPoolVaultWdCpi.wd_mid_pool
#print axioms Percolator.Verify.TypedSameSlotPoolVaultWdCpi.wd_entry_lengths
#print axioms Percolator.Verify.TypedSameSlotPoolVaultWdCpi.wd_mid_to_post
