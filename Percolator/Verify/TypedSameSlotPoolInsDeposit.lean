import Percolator.Verify.TypedSameSlotPoolInsDepSetup

/-!
Same-slot timing, ledger, and withdrawal-rights preservation for
`InsuranceModule` Op 1 (`Deposit`) for Issue #138.
-/

namespace Percolator.Verify.TypedSameSlotPoolInsDeposit

open LeanSVM LeanSVM.Verify Percolator
open Percolator.InsuranceModule
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerIns
open Percolator.Verify.TypedShareLedgerInsDeposit
open Percolator.Verify.TypedSameSlotPoolTypes
open Percolator.Verify.TypedSameSlotPoolTrace
open Percolator.Verify.TypedSameSlotPoolInsRequest
open Percolator.Verify.TypedSameSlotPoolInsDepSetup

private theorem rights_zero_of_not_live {p : Pool} {c : Chain} {r : Pubkey}
    (hk : p.kind = .insurance ∨ p.kind = .buffer)
    (hnl : liveReceiptB insReceiptLayout p.program p.key c r = false) :
    rights p c r = 0 := by
  have hrc : receipt p c r = ⟨0, 0, 0, 0⟩ := by
    unfold receipt
    rcases hk with h | h
    · simp only [h, hnl, Bool.false_and, Bool.false_eq_true, ite_false]
    · simp only [h, hnl, Bool.false_and, Bool.false_eq_true, ite_false]
  simp only [rights, hrc, eligible_zero_clock]

private theorem rights_zero_of_not_owner {p : Pool} {c : Chain} {r : Pubkey}
    (hk : p.kind = .insurance ∨ p.kind = .buffer)
    (hno : (byteArrayReadPubkey (c.acctOrEmpty r).data InsRecOff.owner.toNat == p.owner) = false) :
    rights p c r = 0 := by
  have hrc : receipt p c r = ⟨0, 0, 0, 0⟩ := by
    unfold receipt
    rcases hk with h | h
    · simp only [h, hno, Bool.and_false, Bool.false_eq_true, ite_false]
    · simp only [h, hno, Bool.and_false, Bool.false_eq_true, ite_false]
  simp only [rights, hrc, eligible_zero_clock]

private theorem ins_deposit_of_readback {p : Pool} {c post : Chain}
    (hk : p.kind = .insurance ∨ p.kind = .buffer) (hprot : (timing p c).protectedPool)
    (inv : PoolLedger p c) (hslot : post.slot = c.slot) (rb : InsDepReadback p c post) :
    timing p post = timing p c ∧
      (∀ r, rights p post r ≤ rights p c r) ∧
      byteArrayRead (post.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat =
        byteArrayRead (c.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat := by
  have hpool : timing p post = timing p c ∧
      byteArrayRead (post.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat =
        byteArrayRead (c.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat := by
    by_cases hp0 : p.key = rb.poolKey
    · refine ⟨?_, ?_⟩
      · unfold timing
        rw [hp0]
        rcases hk with h | h
        · simp only [h, rb.poolCool, rb.poolDelay]
        · simp only [h, rb.poolCool, rb.poolDelay]
      · rw [hp0]
        exact rb.poolKind
    · obtain ⟨keys, dead, invLed⟩ := ins_live_of_ledger hk inv
      obtain ⟨pa, hpa, hpaOwn, hpaSz, _⟩ := invLed.poolLive
      have hpaE : c.acctOrEmpty p.key = pa := AgaveAuto.acctOrEmpty_eq_of_lookup hpa
      have hne1 : p.key ≠ rb.recKey := by
        intro h
        have h1 := rb.recSize
        rw [← h, hpaE, hpaSz] at h1
        exact (by decide : InsPoolOff.size.toNat ≠ InsRecOff.size.toNat) h1
      exact rb.otherPool hp0 hne1 (hpaE ▸ hpaOwn)
  refine ⟨hpool.1, ?_, hpool.2⟩
  intro r
  by_cases hr0 : r = rb.poolKey
  · rw [hr0]
    have hnl : liveReceiptB insReceiptLayout p.program p.key post rb.poolKey = false := by
      cases hl : liveReceiptB insReceiptLayout p.program p.key post rb.poolKey
      · rfl
      · obtain ⟨a, ha, _, _, hmag, _⟩ := liveReceiptB_iff.mp hl
        have h1 := rb.poolMagic
        rw [AgaveAuto.acctOrEmpty_eq_of_lookup ha] at h1
        change byteArrayReadU32 a.data 0 = MAGIC_INS_POOL at h1
        rw [hmag] at h1
        exact False.elim ((by decide : MAGIC_INS_RECPT ≠ MAGIC_INS_POOL) h1)
    rw [rights_zero_of_not_live hk hnl]
    exact Nat.zero_le _
  · by_cases hr1 : r = rb.recKey
    · rw [hr1]
      by_cases hlive : liveReceiptB insReceiptLayout p.program p.key post rb.recKey = true
      · by_cases hown : (byteArrayReadPubkey (post.acctOrEmpty rb.recKey).data
            InsRecOff.owner.toNat == p.owner) = true
        · by_cases hp0 : rb.poolKey = p.key
          · have hrcPost : receipt p post rb.recKey =
                ⟨(byteArrayReadU64 (post.acctOrEmpty rb.recKey).data InsRecOff.shares.toNat).toNat,
                 (byteArrayReadU64 (post.acctOrEmpty rb.recKey).data
                   InsRecOff.pendingWithdrawShares.toNat).toNat,
                 (byteArrayReadU64 (post.acctOrEmpty rb.recKey).data
                   InsRecOff.lastDepositSlot.toNat).toNat,
                 (byteArrayReadU64 (post.acctOrEmpty rb.recKey).data
                   InsRecOff.withdrawUnlockSlot.toNat).toNat⟩ := by
              unfold receipt
              rcases hk with h | h
              · simp only [h, hlive, hown, Bool.and_self, ite_true]
              · simp only [h, hlive, hown, Bool.and_self, ite_true]
            unfold rights
            rw [hpool.1, hslot]
            apply eligible_after_deposit_protected (timing p c) c.slot.toNat _ _ hprot
            · rw [hrcPost, rb.recPostLast]
            · rcases rb.recPre with h0 | ⟨hmag, hbp⟩
              · left
                rw [hrcPost]
                dsimp only
                rw [rb.recPostPending, h0]
                rfl
              · have hne : byteArrayReadU32 (c.acctOrEmpty rb.recKey).data
                    InsRecOff.magic.toNat ≠ 0 := by
                  rw [hmag]
                  decide
                have hne0 : (byteArrayReadU32 (c.acctOrEmpty rb.recKey).data
                    InsRecOff.magic.toNat == 0) = false := beq_false_of_ne hne
                have hpreLive : liveReceiptB insReceiptLayout p.program p.key c rb.recKey = true := by
                  cases hc : c.accts rb.recKey with
                  | none =>
                      have hsz0 : (c.acctOrEmpty rb.recKey).data.size = 0 := by
                        simp only [Chain.acctOrEmpty, hc]
                        rfl
                      rw [rb.recSize] at hsz0
                      exact False.elim ((by decide : InsRecOff.size.toNat ≠ 0) hsz0)
                  | some a =>
                      have hae : c.acctOrEmpty rb.recKey = a := AgaveAuto.acctOrEmpty_eq_of_lookup hc
                      exact liveReceiptB_iff.mpr ⟨a, hc, hae ▸ rb.recOwner, hae ▸ rb.recSize,
                        hae ▸ hmag, hae ▸ (hbp.trans hp0)⟩
                have hpreOwn : (byteArrayReadPubkey (c.acctOrEmpty rb.recKey).data
                    InsRecOff.owner.toNat == p.owner) = true := by
                  rw [← rb.recOwnerEq hne]
                  exact hown
                have hrcPre : receipt p c rb.recKey =
                    ⟨(byteArrayReadU64 (c.acctOrEmpty rb.recKey).data InsRecOff.shares.toNat).toNat,
                     (byteArrayReadU64 (c.acctOrEmpty rb.recKey).data
                       InsRecOff.pendingWithdrawShares.toNat).toNat,
                     (byteArrayReadU64 (c.acctOrEmpty rb.recKey).data
                       InsRecOff.lastDepositSlot.toNat).toNat,
                     (byteArrayReadU64 (c.acctOrEmpty rb.recKey).data
                       InsRecOff.withdrawUnlockSlot.toNat).toNat⟩ := by
                  unfold receipt
                  rcases hk with h | h
                  · simp only [h, hpreLive, hpreOwn, Bool.and_self, ite_true]
                  · simp only [h, hpreLive, hpreOwn, Bool.and_self, ite_true]
                right
                refine ⟨?_, ?_⟩
                · rw [hrcPost, hrcPre]
                  dsimp only
                  rw [rb.recPostPending, hne0]
                  rfl
                · rw [hrcPost, hrcPre]
                  dsimp only
                  rw [rb.recPostUnlock, hne0]
                  rfl
          · obtain ⟨a, ha, _, _, _, hbp⟩ := liveReceiptB_iff.mp hlive
            have h1 := rb.recPostPool
            change byteArrayReadPubkey a.data InsRecOff.pool.toNat = p.key at hbp
            rw [AgaveAuto.acctOrEmpty_eq_of_lookup ha, hbp] at h1
            exact False.elim (hp0 h1.symm)
        · rw [rights_zero_of_not_owner hk (Bool.eq_false_iff.mpr hown)]
          exact Nat.zero_le _
      · rw [rights_zero_of_not_live hk (Bool.eq_false_iff.mpr hlive)]
        exact Nat.zero_le _
    · unfold rights
      rw [hpool.1, hslot, rb.otherRec r hr0 hr1]
      exact Nat.le_refl _

/-- Compiled `InsuranceModule` Op 1 (`Deposit`) preserves pool timing, pool ledger,
and never increases same-slot withdrawal `rights` on any protected pool. -/
theorem ins_deposit_step {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hk : p.kind = .insurance ∨ p.kind = .buffer) (hprot : (timing p c).protectedPool)
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict p.program hCpi)
    (inv : PoolLedger p c) (hpos : 0 < ix.size) (hop1 : byteArrayRead ix 0 = 1) :
    let post := executeChainTxnWithCpi c p.program InsuranceModule.dispatch metas signers ix hCpi
    let f := insStepFlow p c metas signers ix hCpi
    timing p post = timing p c ∧ PoolLedger p post ∧
      (∀ r, rights p post r + (if f.receipt = r then f.burn else 0) ≤ rights p c r) := by
  have hflow0 : (insStepFlow p c metas signers ix hCpi).burn = 0 := by
    unfold insStepFlow
    split
    · rfl
    · split
      · dsimp only
        rw [hop1]
        rfl
      · rfl
  obtain ⟨keys, dead, invLed⟩ := ins_live_of_ledger hk inv
  obtain ⟨keys', dead', led', _, _, _⟩ :=
    ins_compiled_deposit_preserves bounds env hpos hop1 invLed
  have parsed :=
    (serializeTxWithCpi_valid_input_of_bounds c metas signers ix p.program hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix p.program bounds 0 hpos
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at read
  cases hrun : InsuranceModule.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix p.program hCpi) with
  | err _ _ =>
      have hpost : executeChainTxnWithCpi c p.program InsuranceModule.dispatch metas signers ix hCpi = c := by
        unfold executeChainTxnWithCpi
        dsimp only
        rw [hrun]
      refine ⟨by rw [hpost], ?_, fun r => by
        rw [hpost, hflow0, ite_self, Nat.add_zero]
        exact Nat.le_refl _⟩
      rw [hpost]
      exact inv
  | ok res t =>
      cases res
      have hpost : executeChainTxnWithCpi c p.program InsuranceModule.dispatch metas signers ix hCpi =
          commitTx c metas signers t := by
        unfold executeChainTxnWithCpi
        dsimp only
        rw [hrun]
      have hdep := ins_dispatch_deposit_run parsed (read.trans hop1) hrun
      obtain ⟨rb⟩ := ins_dep_post_readback hk bounds env hdep
      obtain ⟨htime, hrights, hpk⟩ :=
        ins_deposit_of_readback (post := commitTx c metas signers t) hk hprot inv rfl rb
      refine ⟨hpost ▸ htime, ?_, fun r => by
        rw [hflow0, ite_self, Nat.add_zero, hpost]
        exact hrights r⟩
      rcases hk with h | h
      · simp only [PoolLedger, h] at inv ⊢
        exact ⟨(hpost ▸ hpk).trans inv.1, keys', dead', led'⟩
      · simp only [PoolLedger, h] at inv ⊢
        exact ⟨(hpost ▸ hpk).trans inv.1, keys', dead', led'⟩

end Percolator.Verify.TypedSameSlotPoolInsDeposit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolInsDeposit."

#print axioms Percolator.Verify.TypedSameSlotPoolInsDeposit.ins_deposit_step
