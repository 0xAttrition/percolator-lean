import Percolator.Verify.TypedSameSlotPoolVaultDepBook

/-!
Pre-CPI withdrawal-rights monotonicity (`rights p mid r ≤ rights p c r`) for
`PercolatorVault` Op 2 (`DepositVault`) in Issue #138.
-/

namespace Percolator.Verify.TypedSameSlotPoolVaultDepRights

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault Percolator.Verify.TypedShareLedgerVaultOps
open Percolator.Verify.TypedShareLedgerVaultDeposit Percolator.Verify.TypedSameSlotPoolTypes
open Percolator.Verify.TypedSameSlotPoolTrace Percolator.Verify.TypedSameSlotPoolVaultPres
open Percolator.Verify.TypedSameSlotPoolVaultDepBundle
open Percolator.Verify.TypedSameSlotPoolVaultDepBook

theorem dep_staged_rights {p : Pool} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : DepositAccounts} {accs : Ptr} {staged : SvmState}
    {b : TxSlotBundle c metas signers ix p.program 10}
    (hk : p.kind = .vault) (prot : (timing p c).protectedPool)
    (st : DepStaged p c metas signers ix hCpi a accs staged b) :
    ∀ r, rights p (commitTx c metas signers staged) r ≤ rights p c r := by
  let mid := commitTx c metas signers staged
  have hdirty := dep_frame_dirty st.pre.nd st.pre.poolSize st.pre.recSize st.frame
  intro r
  by_cases hr0 : r = b.key 0
  · subst hr0
    have rb0 := (TxCommitFrame.readback_of_header st.pre.wrPool
      (b.hdr_unchanged_of_inDirtyDataSlots hdirty (st.pre.nd 0))).1
    have hsz : (mid.acctOrEmpty (b.key 0)).data.size = PvOff.size.toNat := by
      rw [rb0.data_eq, readByteArray_size, st.pre.poolSize]
    have hlive : liveReceiptB vaultReceiptLayout p.program p.key mid (b.key 0) = false := by
      unfold liveReceiptB
      cases hl : mid.accts (b.key 0) with
      | none => rfl
      | some acct =>
          have ha : acct.data.size = PvOff.size.toNat := by
            have := hsz
            simp only [Chain.acctOrEmpty, hl] at this
            exact this
          have hne : (acct.data.size == vaultReceiptLayout.size) = false := by
            rw [ha]
            decide
          simp only [hne, Bool.and_false, Bool.false_and]
    have hzero : rights p mid (b.key 0) = 0 :=
      vault_rights_zero_of_cond_false hk (by simp only [hlive, Bool.false_and])
    rw [hzero]
    exact Nat.zero_le _
  · by_cases hr1 : r = b.key 1
    · subst hr1
      by_cases hcond : (liveReceiptB vaultReceiptLayout p.program p.key mid (b.key 1) &&
          (byteArrayReadPubkey (mid.acctOrEmpty (b.key 1)).data PvRecOff.owner.toNat == p.owner)) =
          true
      · have rb1 := (TxCommitFrame.readback_of_header st.pre.wrRec
          (b.hdr_unchanged_of_inDirtyDataSlots hdirty (st.pre.nd 1))).1
        have hlim : (b.dataPtr 1).toNat + (b.acct 1).data.size < 2 ^ 64 := rb1.span_valid.2
        have hsz1 : (b.acct 1).data.size = 152 := st.pre.recSize
        have hPost64 : ∀ (off : UInt64), off.toNat + 8 ≤ 152 →
            byteArrayReadU64 (mid.acctOrEmpty (b.key 1)).data off.toNat =
              staged.readU64 (b.dataPtr 1 + off) := by
          intro off hfit
          rw [rb1.data_eq, byteArrayReadU64_readByteArray _ _ _ _ (by omega)
            (by change (b.dataPtr 1).toNat + off.toNat + 8 ≤ 2 ^ 64
                omega)]
          simp only [UInt64.ofNat_toNat]
          rfl
        have hPre64 : ∀ (off : UInt64), off.toNat + 8 ≤ 152 →
            (serializeTxWithCpi c metas signers ix p.program hCpi).readU64 (b.dataPtr 1 + off) =
              byteArrayReadU64 (c.acctOrEmpty (b.key 1)).data off.toNat := by
          intro off hfit
          rw [serializeTxWithCpi_readU64]
          simpa only [UInt64.ofNat_toNat, TxSlotBundle.dataPtr, TxSlotBundle.slotPtr,
            TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta,
            show ((1 : Fin 10) : Nat) = 1 from rfl] using
            serializeTx_slot_readU64 c metas signers ix p.program b.hB
              (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 1 (st.pre.nd 1)) off.toNat
              (by change off.toNat + 8 ≤ (b.acct 1).data.size
                  omega)
        have hRecM : receipt p mid (b.key 1) =
            ⟨(staged.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat,
             (staged.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat,
             (staged.readU64 (b.dataPtr 1 + PvRecOff.lastDepositSlot)).toNat,
             (staged.readU64 (b.dataPtr 1 + PvRecOff.withdrawUnlockSlot)).toNat⟩ := by
          unfold receipt
          simp only [hk, hcond, ↓reduceIte,
            hPost64 PvRecOff.shares (by decide),
            hPost64 PvRecOff.pendingWithdrawShares (by decide),
            hPost64 PvRecOff.lastDepositSlot (by decide),
            hPost64 PvRecOff.withdrawUnlockSlot (by decide)]
        have hLast : (receipt p mid (b.key 1)).last = c.slot.toNat := by
          rw [hRecM]
          exact congrArg UInt64.toNat st.recLast
        unfold rights
        rw [st.tim]
        change eligible (timing p c) c.slot.toNat (receipt p mid (b.key 1)) ≤
          eligible (timing p c) c.slot.toNat (receipt p c (b.key 1))
        by_cases hmag : (serializeTxWithCpi c metas signers ix p.program hCpi).readU32
            (b.dataPtr 1 + PvRecOff.magic) = 0
        · have hPend0 : (receipt p mid (b.key 1)).pending = 0 := by
            rw [hRecM]
            have hp := st.recPend
            simp only [beq_iff_eq.mpr hmag, ↓reduceIte] at hp
            exact congrArg UInt64.toNat hp
          exact eligible_after_deposit_protected (timing p c) c.slot.toNat
            (receipt p c (b.key 1)) (receipt p mid (b.key 1)) prot hLast (Or.inl hPend0)
        · obtain ⟨hm, hv, ho⟩ := st.recExist hmag
          have hM0 : PvRecOff.magic.toNat = 0 := rfl
          have hV8 : PvRecOff.vault.toNat = 8 := rfl
          have hO40 : PvRecOff.owner.toNat = 40 := rfl
          have hPost32 : byteArrayReadU32 (mid.acctOrEmpty (b.key 1)).data PvRecOff.magic.toNat =
              staged.readU32 (b.dataPtr 1 + PvRecOff.magic) := by
            rw [rb1.data_eq, byteArrayReadU32_readByteArray _ _ _ _ (by omega) rb1.span_valid.2]
            rfl
          have hPostV : byteArrayReadPubkey (mid.acctOrEmpty (b.key 1)).data PvRecOff.vault.toNat =
              readPubkey staged (b.dataPtr 1 + PvRecOff.vault) := by
            rw [rb1.data_eq, byteArrayReadPubkey_readByteArray _ _ _ _ (by omega) rb1.span_valid.2]
            rfl
          have hPostO : byteArrayReadPubkey (mid.acctOrEmpty (b.key 1)).data PvRecOff.owner.toNat =
              readPubkey staged (b.dataPtr 1 + PvRecOff.owner) := by
            rw [rb1.data_eq, byteArrayReadPubkey_readByteArray _ _ _ _ (by omega) rb1.span_valid.2]
            rfl
          have hPre32 : (serializeTxWithCpi c metas signers ix p.program hCpi).readU32
              (b.dataPtr 1 + PvRecOff.magic) =
              byteArrayReadU32 (c.acctOrEmpty (b.key 1)).data PvRecOff.magic.toNat := by
            rw [serializeTxWithCpi_readU32]
            simpa only [UInt64.ofNat_toNat, TxSlotBundle.dataPtr, TxSlotBundle.slotPtr,
              TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta,
              show ((1 : Fin 10) : Nat) = 1 from rfl] using
              serializeTx_slot_readU32 c metas signers ix p.program b.hB
                (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 1 (st.pre.nd 1))
                PvRecOff.magic.toNat (by change PvRecOff.magic.toNat + 4 ≤ (b.acct 1).data.size
                                         omega)
          have hPreV : readPubkey (serializeTxWithCpi c metas signers ix p.program hCpi)
              (b.dataPtr 1 + PvRecOff.vault) =
              byteArrayReadPubkey (c.acctOrEmpty (b.key 1)).data PvRecOff.vault.toNat := by
            rw [serializeTxWithCpi_readPubkey]
            simpa only [UInt64.ofNat_toNat, TxSlotBundle.dataPtr, TxSlotBundle.slotPtr,
              TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta,
              show ((1 : Fin 10) : Nat) = 1 from rfl] using
              serializeTx_slot_readPubkey c metas signers ix p.program b.hB
                (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 1 (st.pre.nd 1))
                PvRecOff.vault.toNat (by change PvRecOff.vault.toNat + 32 ≤ (b.acct 1).data.size
                                         omega)
          have hPreO : readPubkey (serializeTxWithCpi c metas signers ix p.program hCpi)
              (b.dataPtr 1 + PvRecOff.owner) =
              byteArrayReadPubkey (c.acctOrEmpty (b.key 1)).data PvRecOff.owner.toNat := by
            rw [serializeTxWithCpi_readPubkey]
            simpa only [UInt64.ofNat_toNat, TxSlotBundle.dataPtr, TxSlotBundle.slotPtr,
              TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta,
              show ((1 : Fin 10) : Nat) = 1 from rfl] using
              serializeTx_slot_readPubkey c metas signers ix p.program b.hB
                (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 1 (st.pre.nd 1))
                PvRecOff.owner.toNat (by change PvRecOff.owner.toNat + 32 ≤ (b.acct 1).data.size
                                         omega)
          have hCondC : (liveReceiptB vaultReceiptLayout p.program p.key c (b.key 1) &&
              (byteArrayReadPubkey (c.acctOrEmpty (b.key 1)).data PvRecOff.owner.toNat == p.owner)) =
              true := by
            have hpres : ∃ old, c.accts (b.key 1) = some old := by
              cases hc : c.accts (b.key 1) with
              | some old => exact ⟨old, rfl⟩
              | none =>
                  have h0 : (c.acctOrEmpty (b.key 1)).data.size = 0 := by
                    simp only [Chain.acctOrEmpty, hc]
                    rfl
                  have h152 : (c.acctOrEmpty (b.key 1)).data.size = 152 := hsz1
                  omega
            obtain ⟨old, hold⟩ := hpres
            have hdataC : (c.acctOrEmpty (b.key 1)).data = old.data := by
              simp only [Chain.acctOrEmpty, hold]
            have hownC : old.owner = p.program := by
              have := st.pre.recOwned
              change (c.acctOrEmpty (b.key 1)).owner = p.program at this
              simpa only [Chain.acctOrEmpty, hold] using this
            have hszC : old.data.size = 152 := by
              have := st.pre.recSize
              change (c.acctOrEmpty (b.key 1)).data.size = 152 at this
              simpa only [Chain.acctOrEmpty, hold] using this
            simp only [Bool.and_eq_true] at hcond
            obtain ⟨hlm, hom⟩ := hcond
            unfold liveReceiptB at hlm
            cases hmAc : mid.accts (b.key 1) with
            | none =>
                simp only [hmAc] at hlm
                cases hlm
            | some am =>
                have hdataM : (mid.acctOrEmpty (b.key 1)).data = am.data := by
                  simp only [Chain.acctOrEmpty, hmAc]
                simp only [hmAc, Bool.and_eq_true, beq_iff_eq] at hlm
                simp only [beq_iff_eq] at hom
                have hmagEq : byteArrayReadU32 old.data 0 = MAGIC_PVREC := by
                  change byteArrayReadU32 old.data PvRecOff.magic.toNat = MAGIC_PVREC
                  rw [← hdataC, ← hPre32, ← hm, ← hPost32, hdataM]
                  exact hlm.1.2
                have hvEq : byteArrayReadPubkey old.data 8 = p.key := by
                  change byteArrayReadPubkey old.data PvRecOff.vault.toNat = p.key
                  rw [← hdataC, ← hPreV, ← hv, ← hPostV, hdataM]
                  exact hlm.2
                have hoEq : byteArrayReadPubkey old.data PvRecOff.owner.toNat = p.owner := by
                  rw [← hdataC, ← hPreO, ← ho, ← hPostO]
                  exact hom
                simp only [Bool.and_eq_true, beq_iff_eq]
                refine ⟨?_, by rw [hdataC]
                               exact hoEq⟩
                unfold liveReceiptB
                simp only [hold, hownC, hszC, hmagEq, vaultReceiptLayout,
                  Bool.and_eq_true, beq_iff_eq]
                exact ⟨⟨⟨trivial, rfl⟩, trivial⟩, hvEq⟩
          have hRecC : receipt p c (b.key 1) =
              ⟨(byteArrayReadU64 (c.acctOrEmpty (b.key 1)).data PvRecOff.shares.toNat).toNat,
               (byteArrayReadU64 (c.acctOrEmpty (b.key 1)).data
                  PvRecOff.pendingWithdrawShares.toNat).toNat,
               (byteArrayReadU64 (c.acctOrEmpty (b.key 1)).data
                  PvRecOff.lastDepositSlot.toNat).toNat,
               (byteArrayReadU64 (c.acctOrEmpty (b.key 1)).data
                  PvRecOff.withdrawUnlockSlot.toNat).toNat⟩ := by
            unfold receipt
            simp only [hk, hCondC, ↓reduceIte]
          have hPendEq : (receipt p mid (b.key 1)).pending = (receipt p c (b.key 1)).pending := by
            rw [hRecM, hRecC]
            have hp := st.recPend
            simp only [beq_false_of_ne hmag, Bool.false_eq_true, ↓reduceIte] at hp
            rw [hp, hPre64 PvRecOff.pendingWithdrawShares (by decide)]
          have hUnlEq : (receipt p mid (b.key 1)).unlock = (receipt p c (b.key 1)).unlock := by
            rw [hRecM, hRecC]
            have hu := st.recUnl
            simp only [beq_false_of_ne hmag, Bool.false_eq_true, ↓reduceIte] at hu
            rw [hu, hPre64 PvRecOff.withdrawUnlockSlot (by decide)]
          exact eligible_after_deposit_protected (timing p c) c.slot.toNat
            (receipt p c (b.key 1)) (receipt p mid (b.key 1)) prot hLast
            (Or.inr ⟨hPendEq, hUnlEq⟩)
      · have hzero : rights p mid (b.key 1) = 0 :=
          vault_rights_zero_of_cond_false hk (Bool.eq_false_iff.mpr hcond)
        rw [hzero]
        exact Nat.zero_le _
    · unfold rights
      rw [st.tim, receipt_eq_of_frame st.outFrame (fun hc => hc.elim hr0 hr1)]
      exact Nat.le_refl _

end Percolator.Verify.TypedSameSlotPoolVaultDepRights

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolVaultDepRights."

#print axioms Percolator.Verify.TypedSameSlotPoolVaultDepRights.dep_staged_rights
