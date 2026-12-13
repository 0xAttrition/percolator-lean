import Percolator.Verify.TypedSameSlotPoolVaultDepRights

/-!
Same-slot timing and withdrawal-rights preservation for `PercolatorVault`
Op 2 (`DepositVault`) in Issue #138.
-/

namespace Percolator.Verify.TypedSameSlotPoolVaultDeposit

open LeanSVM LeanSVM.Verify LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto Percolator
open Percolator.PercolatorVault Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps Percolator.Verify.TypedShareLedgerVault
open Percolator.Verify.TypedShareLedgerVaultOps Percolator.Verify.TypedShareLedgerVaultDeposit
open Percolator.Verify.TypedShareLedgerVaultTakeover
open Percolator.Verify.TypedShareLedgerVaultTakeoverCommit Percolator.Verify.TypedSameSlotPoolTypes
open Percolator.Verify.TypedSameSlotPoolTrace Percolator.Verify.TypedSameSlotPoolVaultPres
open Percolator.Verify.TypedSameSlotPoolVaultDepCfg Percolator.Verify.TypedSameSlotPoolVaultDepHelper
open Percolator.Verify.TypedSameSlotPoolVaultDepBundle Percolator.Verify.TypedSameSlotPoolVaultDepBook
open Percolator.Verify.TypedSameSlotPoolVaultDepRights

private theorem dep_cpi_same_slot {p : Pool} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : DepositAccounts} {amount accs : UInt64} {staged t : SvmState}
    {b : TxSlotBundle c metas signers ix p.program 10}
    (hk : p.kind = .vault) (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict p.program
      (txSlotLayout c metas signers ix p.program hCpi bounds) hCpi)
    (inv : PoolLedger p c)
    (st : DepStaged p c metas signers ix hCpi a accs staged b)
    (cpi : cpiVaultTransfer7 a.percProg accs IxOp.depositCollateral amount 0 0 0 0 0 staged =
      .ok () t) :
    timing p (commitTx c metas signers t) = timing p (commitTx c metas signers staged) ∧
      ∀ r, rights p (commitTx c metas signers t) r ≤
        rights p (commitTx c metas signers staged) r := by
  let L := txSlotLayout c metas signers ix p.program hCpi bounds
  let idx (j : Fin 10) : OriginalSlotIndex (txAccSpecs c metas signers) :=
    ⟨⟨j.val, by rw [txAccSpecs_length]
                exact Nat.lt_of_lt_of_le j.isLt b.hLen⟩, b.hNonDup j (st.pre.nd j)⟩
  have hmap : ∀ v ∈ [a.dex, a.vaultPfl, a.depositor, a.depositorTok, a.mint, a.dexVault, a.tokProg],
      ∃ j : Fin 10, v = b.slotPtr j.val := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨4, st.pre.edex⟩
    · exact ⟨5, st.pre.epfl⟩
    · exact ⟨2, st.pre.eowner⟩
    · exact ⟨3, st.pre.etoken⟩
    · exact ⟨6, st.pre.emint⟩
    · exact ⟨7, st.pre.evault⟩
    · exact ⟨8, st.pre.etokProg⟩
  have hmems : ∀ v ∈ [a.dex, a.vaultPfl, a.depositor, a.depositorTok, a.mint, a.dexVault, a.tokProg],
      WireAuto.CpiBufAuto.inAccMem v 88 := fun v hv => by
    obtain ⟨j, rfl⟩ := hmap v hv
    exact (WireAuto.CpiBufAuto.inAccMem_slot (st.pre.nd j)).mono (by omega)
  have hnz : (1208 : UInt64) < staged.stackSp := UInt64.lt_iff_toNat_lt.mpr (by
    have := st.room.1
    change 1208 < staged.stackSp.toNat
    omega)
  obtain ⟨u, wire, signed, scratch, wireCfg, op, _⟩ :=
    deposit_cpi_decode (st.room.mono (by decide)) hnz hmems st.table cpi
  let call := (⟨staged.stackSp - 1208, staged.stackSp - 1208 + 40, staged.stackSp - 1208 + 280,
    Percolator.Verify.TypedVaultWithdrawCpi.vtEntries a.dex a.vaultPfl a.depositor a.depositorTok
      a.mint a.dexVault a.tokProg,
    [a.dex, a.vaultPfl, a.depositor, a.depositorTok, a.mint, a.dexVault, a.tokProg], 0, 0⟩ :
      CpiInvokeAuto.CpiBufLayout).call
  have hdirect : cpiModeOf u (call.inv u) = .direct := by
    have hlink : u.linkedCalleeProgs = [] := wireCfg.2.2.trans st.cfg.2
    simp only [cpiModeOf, hlink, List.contains_nil, Bool.false_eq_true, ite_false]
  have henvU : CpiAgaveTxStrict p.program L u.cpiHandler := wire.handler ▸ st.cfg.1 ▸ env
  have hstep : OriginalSlotCall L call u t := originalSlot_call_of_wire wire (fun v hv => by
    obtain ⟨j, rfl⟩ := hmap v hv
    exact ⟨idx j, rfl⟩) signed hdirect henvU.2
  have hrej : defaultCpiHandler u.mem (call.inv u) = (1, u.mem) :=
    vault_deposit_cpi_default_rejects wire.dataLen op
  have hdirty := dep_frame_dirty st.pre.nd st.pre.poolSize st.pre.recSize st.frame
  have hcapPre : L.Capacity b.sPre := fun i => by
    have hm := txSlotLayout_capacity c metas signers ix p.program hCpi bounds i
    rwa [serializeTxWithCpi_readU64] at hm
  have hcapSt : L.Capacity staged := by
    intro i
    have hfits := L.fits i
    have hhdr : ∀ x, (L.slotPtr i).toNat ≤ x.toNat → x.toNat < (L.slotPtr i).toNat + 88 →
        staged.mem x = b.sPre.mem x := by
      intro x hlo hhi
      have hwi : L.inWindow i x := ⟨hlo, by
        unfold OriginalSlotLayout.capacity
        omega⟩
      apply st.frame x
      rintro (hstk | h0 | h1)
      · exact Nat.not_lt_of_ge (Nat.le_trans (L.above i) hlo) hstk
      · have hdp : (b.dataPtr 0).toNat = (L.slotPtr (idx 0)).toNat + 88 := L.dataPtr_toNat (idx 0)
        by_cases hi : i = idx 0
        · subst i
          unfold inSpan at h0
          change (b.dataPtr 0).toNat ≤ x.toNat ∧ _ at h0
          omega
        · have hwin0 : L.inWindow (idx 0) x := by
            unfold OriginalSlotLayout.inWindow OriginalSlotLayout.capacity
            unfold inSpan at h0
            change (b.dataPtr 0).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr 0).toNat + 304 at h0
            have : 304 ≤ ABI.maxPermittedDataIncrease.toNat := by decide
            omega
          exact L.window_disjoint (Ne.symm hi) hwin0 hwi
      · have hdp : (b.dataPtr 1).toNat = (L.slotPtr (idx 1)).toNat + 88 := L.dataPtr_toNat (idx 1)
        by_cases hi : i = idx 1
        · subst i
          unfold inSpan at h1
          change (b.dataPtr 1).toNat ≤ x.toNat ∧ _ at h1
          omega
        · have hwin1 : L.inWindow (idx 1) x := by
            unfold OriginalSlotLayout.inWindow OriginalSlotLayout.capacity
            unfold inSpan at h1
            change (b.dataPtr 1).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr 1).toNat + 152 at h1
            have : 152 ≤ ABI.maxPermittedDataIncrease.toNat := by decide
            omega
          exact L.window_disjoint (Ne.symm hi) hwin1 hwi
    have hlen : staged.readU64 (L.lamportsPtr i + 8) = b.sPre.readU64 (L.lamportsPtr i + 8) :=
      readU64_eq_of_memEqRange (by rw [L.lengthPtr_toNat]
                                   omega) (fun x hx => by
        unfold inSpan at hx
        rw [L.lengthPtr_toNat] at hx
        change _ ≤ _ ∧ _ < _ + (8 : Nat) at hx
        exact hhdr x (by omega) (by omega))
    exact (congrArg UInt64.toNat hlen).symm ▸ hcapPre i
  have hprep : MemStackOr staged u (fun _ => False) := by
    intro x hx
    exact scratch.agreeAccMem st.room.2 x (Nat.le_of_not_gt (fun h => hx (Or.inl h)))
  have hcapU : L.Capacity u := originalSlot_capacity_of_stack_frame hprep hcapSt
  have hOwned (i : OriginalSlotIndex (txAccSpecs c metas signers)) (key : Pubkey) (exec : Bool)
      (ho : readPubkey staged (L.ownerPtr i) = p.program) :
      (readChainAcctFromSlot t key (L.slotPtr i) exec).owner =
        (readChainAcctFromSlot staged key (L.slotPtr i) exec).owner ∧
      (readChainAcctFromSlot t key (L.slotPtr i) exec).data =
        (readChainAcctFromSlot staged key (L.slotPtr i) exec).data := by
    have hU := takeover_stack_readback i key exec hcapSt hprep
    have hT := takeover_one_cpi_owned_readback i key exec henvU.1 hstep hcapU (hU.1.trans ho)
    exact ⟨hT.1.trans hU.1, hT.2.trans hU.2⟩
  have hAssigned (i : OriginalSlotIndex (txAccSpecs c metas signers)) (key : Pubkey) (exec : Bool)
      (hno : readPubkey staged (L.ownerPtr i) ≠ p.program)
      (hyes : readPubkey t (L.ownerPtr i) = p.program) :
      byteArrayReadU32 (readChainAcctFromSlot t key (L.slotPtr i) exec).data 0 = 0 := by
    have hU := takeover_stack_readback i key exec hcapSt hprep
    exact takeover_one_cpi_assigned_zero i key exec henvU.1 hstep hcapU hrej
      (fun h => hno (hU.1.symm.trans h)) hyes
  let mid := commitTx c metas signers staged
  let post := commitTx c metas signers t
  have hMidPool : ∃ v, mid.accts p.key = some v ∧ v.owner = p.program := by
    by_cases hk0 : p.key = b.key 0
    · rw [hk0]
      have rb0 := (TxCommitFrame.readback_of_header st.pre.wrPool
        (b.hdr_unchanged_of_inDirtyDataSlots hdirty (st.pre.nd 0))).1
      have hlu := commitTx_writable_at_slot c metas signers staged st.pre.wrPool.2
        (Nat.lt_of_lt_of_le (by decide) b.hLen) rfl (b.hNonDup 0 (st.pre.nd 0))
      refine ⟨_, hlu, ?_⟩
      have ho := rb0.owner_eq.trans st.pre.poolOwned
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
        have h152 := st.pre.recSize
        change (b.acct 1).data.size = 304 at hsz
        change (b.acct 1).data.size = 152 at h152
        omega
      obtain ⟨vm, hvm, hown, _, _⟩ := st.outFrame.present p.key v0 (fun hc => hc.elim hk0 hk1) hv0
      exact ⟨vm, hvm, hown.trans (by simpa only [Chain.acctOrEmpty, hv0] using hInv.vaultOwned)⟩
  have hTim : timing p post = timing p mid := by
    obtain ⟨am, ham, hown⟩ := hMidPool
    have hdata : (post.acctOrEmpty p.key).data = (mid.acctOrEmpty p.key).data := by
      by_cases wr : metaIsWritable metas p.key = true
      · obtain ⟨j, hj, keyEq, ndj, lookup⟩ := commitTx_writable_slot c metas signers staged wr
        let i : OriginalSlotIndex (txAccSpecs c metas signers) :=
          ⟨⟨j, by simpa only [txAccSpecs_length] using hj⟩, ndj⟩
        have same : readChainAcctFromSlot staged p.key (L.slotPtr i)
            (c.acctOrEmpty p.key).executable = am := Option.some.inj (lookup.symm.trans ham)
        have hOwnS : readPubkey staged (L.ownerPtr i) = p.program := by
          change (readChainAcctFromSlot staged p.key (L.slotPtr i)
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
            (commitTx_readOnly_eq c metas signers staged ro).symm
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
          by_cases hOwnS : readPubkey staged (L.ownerPtr i) = p.program
          · have hEq := hOwned i r (c.acctOrEmpty r).executable hOwnS
            have hMid : mid.accts r = some (readChainAcctFromSlot staged r (L.slotPtr i)
                (c.acctOrEmpty r).executable) :=
              commitTx_writable_at_slot c metas signers staged wr hj keyEq ndj
            have hdat : (post.acctOrEmpty r).data = (mid.acctOrEmpty r).data := by
              change (match post.accts r with | some a => a | none => _).data =
                (match mid.accts r with | some a => a | none => _).data
              rw [hp, hMid, ← same]
              exact hEq.2
            have hRecEq : receipt p post r = receipt p mid r := by
              unfold receipt liveReceiptB
              rw [hk, hp, hMid, hdat, ← same]
              dsimp only
              simp only [hEq.1, hEq.2]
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
          (commitTx_readOnly_eq c metas signers staged ro).symm
      rw [receipt_eq_of_acct_eq hEq]
      exact Nat.le_refl _
  · have hzero : rights p post r = 0 :=
      vault_rights_zero_of_cond_false hk (Bool.eq_false_iff.mpr hcond)
    unfold rights at hzero
    rw [hTim] at hzero
    change eligible (timing p mid) c.slot.toNat (receipt p post r) = 0 at hzero
    rw [hzero]
    exact Nat.zero_le _

theorem vault_deposit_step {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hk : p.kind = .vault) (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict p.program
      (txSlotLayout c metas signers ix p.program hCpi bounds) hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 2)
    (prot : (timing p c).protectedPool) (inv : PoolLedger p c) :
    let post := executeChainTxnWithCpi c p.program PercolatorVault.dispatch metas signers ix hCpi
    timing p post = timing p c ∧ (∀ r, rights p post r ≤ rights p c r) := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases hdisp : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix p.program hCpi) with
  | err _ _ => exact ⟨rfl, fun _ => Nat.le_refl _⟩
  | ok r t =>
      cases r
      have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix p.program hCpi bounds
      have hread := ChainLiveness.serializeTx_ix_readU8 c metas signers ix p.program bounds
        0 nonempty
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at hread
      have hrun := vault_dispatch_deposit_run valid.parseIxOnly_valid
        (by simpa only [serializeTxWithCpi_readU8] using hread) hdisp
      obtain ⟨a, adm, body⟩ := deposit_handler_split hrun
      obtain ⟨initialized, preState, priced, written, staged, minOut, slot, nav, minted, total,
        accs, init, pre, price, write, table, cpi⟩ := dep_body_split body
      obtain ⟨b, st⟩ := dep_bookkeeping_same_slot hk bounds inv adm init pre price write table
      have hStRts := dep_staged_rights hk prot st
      have hCpi := dep_cpi_same_slot hk bounds env inv st cpi
      exact ⟨hCpi.1.trans st.tim, fun r => Nat.le_trans (hCpi.2 r) (hStRts r)⟩

end Percolator.Verify.TypedSameSlotPoolVaultDeposit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolVaultDeposit."

#print axioms Percolator.Verify.TypedSameSlotPoolVaultDeposit.vault_deposit_step
