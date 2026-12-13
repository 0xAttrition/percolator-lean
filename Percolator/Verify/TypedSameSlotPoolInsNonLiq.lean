import Percolator.Verify.TypedSameSlotPoolInsCancel

/-!
Unified non-liquidity step theorem for `InsuranceModule.dispatch` (Op 0 InitPool,
Op 3 CloseReceipt, Op 4 RequestWithdraw, Op 5 CancelWithdraw, and short/unsupported
opcodes) for Issue #138.
-/

namespace Percolator.Verify.TypedSameSlotPoolInsNonLiq

open LeanSVM LeanSVM.Verify Percolator
open Percolator.InsuranceModule
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerIns
open Percolator.Verify.TypedSameSlotPoolTypes
open Percolator.Verify.TypedSameSlotPoolTrace
open Percolator.Verify.TypedSameSlotPoolInsInit
open Percolator.Verify.TypedSameSlotPoolInsRequest
open Percolator.Verify.TypedSameSlotPoolInsCancel

private theorem ins_init_step {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (hk : p.kind = .insurance ∨ p.kind = .buffer)
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict p.program hCpi)
    (inv : PoolLedger p c)
    (run : InsuranceModule.handleInitPool ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix p.program hCpi) = .ok () t) :
    let post := commitTx c metas signers t
    timing p post = timing p c ∧
      (∀ r, rights p post r ≤ rights p c r) ∧
      byteArrayRead (post.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat =
        byteArrayRead (c.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat := by
  obtain ⟨keys, dead, led⟩ := ins_live_of_ledger hk inv
  obtain ⟨fresh, empty, noRec, frame⟩ := ins_init_commit_frame bounds env.policy run
  have nePool : p.key ≠ fresh := by
    intro eq
    subst eq
    obtain ⟨a, ha, _, hsz, _⟩ := led.poolLive
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup ha] at empty
    change a.data.size = 168 at hsz
    omega
  have htime := timing_eq_of_frame frame nePool
  refine ⟨htime, ?_, poolKind_eq_of_frame frame nePool⟩
  intro r
  unfold rights
  rw [htime]
  by_cases hr : r = fresh
  · subst r
    have notAfter : liveReceiptB insReceiptLayout p.program p.key
        (commitTx c metas signers t) fresh = false := by
      cases h : liveReceiptB insReceiptLayout p.program p.key (commitTx c metas signers t) fresh
      · rfl
      · exact False.elim (noRec p.key (liveReceiptB_iff.mp h))
    have hrec0 : receipt p (commitTx c metas signers t) fresh = ⟨0, 0, 0, 0⟩ := by
      rcases hk with h | h
      · simp only [receipt, h, notAfter, Bool.false_and, Bool.false_eq_true, ite_false]
      · simp only [receipt, h, notAfter, Bool.false_and, Bool.false_eq_true, ite_false]
    rw [hrec0, eligible_zero_clock]
    exact Nat.zero_le _
  · rw [receipt_eq_of_frame frame hr]
    exact Nat.le_refl _

private theorem ins_close_step {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (hk : p.kind = .insurance ∨ p.kind = .buffer)
    (bounds : AgaveTxBounds c metas signers ix) (inv : PoolLedger p c)
    (run : InsuranceModule.handleCloseReceipt ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix p.program hCpi) = .ok () t) :
    let post := commitTx c metas signers t
    timing p post = timing p c ∧
      (∀ r, rights p post r ≤ rights p c r) ∧
      byteArrayRead (post.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat =
        byteArrayRead (c.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat := by
  obtain ⟨keys, dead, led⟩ := ins_live_of_ledger hk inv
  obtain ⟨recKey, a, a', ha, ha', _, hsz, _, _, hclosed, frame⟩ := ins_close_commit_effect bounds run
  have nePool : p.key ≠ recKey := by
    intro eq
    subst eq
    obtain ⟨pa, hpa, _, hpsz, _⟩ := led.poolLive
    have same := Option.some.inj (hpa.symm.trans ha)
    subst same
    change pa.data.size = 168 at hpsz
    change pa.data.size = 136 at hsz
    omega
  have htime := timing_eq_of_frame frame nePool
  refine ⟨htime, ?_, poolKind_eq_of_frame frame nePool⟩
  intro r
  by_cases hr : r = recKey
  · subst r
    have notLive : liveReceiptB insReceiptLayout p.program p.key
        (commitTx c metas signers t) recKey = false := by
      cases h : liveReceiptB insReceiptLayout p.program p.key (commitTx c metas signers t) recKey
      · rfl
      · obtain ⟨b, hb, _, _, hmag, _⟩ := liveReceiptB_iff.mp h
        have same := Option.some.inj (hb.symm.trans ha')
        subst same
        rw [hclosed] at hmag
        exact False.elim ((by decide : MAGIC_CLOSED ≠ MAGIC_INS_RECPT) hmag)
    have hrec0 : receipt p (commitTx c metas signers t) recKey = ⟨0, 0, 0, 0⟩ := by
      rcases hk with h | h
      · simp only [receipt, h, notLive, Bool.false_and, Bool.false_eq_true, ite_false]
      · simp only [receipt, h, notLive, Bool.false_and, Bool.false_eq_true, ite_false]
    unfold rights
    rw [hrec0, eligible_zero_clock]
    exact Nat.zero_le _
  · unfold rights
    rw [htime, receipt_eq_of_frame frame hr]
    exact Nat.le_refl _

theorem ins_nonliq_step {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hk : p.kind = .insurance ∨ p.kind = .buffer)
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict p.program hCpi)
    (nonLiq : ix.size = 0 ∨ (byteArrayRead ix 0 ≠ 1 ∧ byteArrayRead ix 0 ≠ 2))
    (inv : PoolLedger p c) :
    let post := executeChainTxnWithCpi c p.program InsuranceModule.dispatch metas signers ix hCpi
    let f := insStepFlow p c metas signers ix hCpi
    timing p post = timing p c ∧
      PoolLedger p post ∧
      (∀ r, rights p post r + (if f.receipt = r then f.burn else 0) ≤ rights p c r) := by
  have hflow0 : (insStepFlow p c metas signers ix hCpi).burn = 0 := by
    unfold insStepFlow
    cases InsuranceModule.dispatch ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix p.program hCpi) with
    | err _ _ => rfl
    | ok _ _ =>
        dsimp only
        rcases nonLiq with hz | ⟨hn1, hn2⟩
        · have hng : ¬ (0 < ix.size) := by omega
          simp only [hng, false_and, ite_false]
        · by_cases hcond : 0 < ix.size ∧ (metas[0]?).map TxAccMeta.key = some p.key ∧
              (metas[2]?).map TxAccMeta.key = some p.owner
          · simp only [hcond, and_self, ite_true, hn1, hn2, ite_false]
          · simp only [hcond, ite_false]
  obtain ⟨keys, dead, led⟩ := ins_live_of_ledger hk inv
  obtain ⟨keys', led'⟩ := ins_compiled_nonliquidity_preserves bounds env nonLiq led
  have finish : ∀ (post : Chain),
      post = executeChainTxnWithCpi c p.program InsuranceModule.dispatch metas signers ix hCpi →
      timing p post = timing p c →
      (∀ r, rights p post r ≤ rights p c r) →
      byteArrayRead (post.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat =
        byteArrayRead (c.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat →
      timing p post = timing p c ∧ PoolLedger p post ∧
        (∀ r, rights p post r +
          (if (insStepFlow p c metas signers ix hCpi).receipt = r then
            (insStepFlow p c metas signers ix hCpi).burn else 0) ≤ rights p c r) := by
    intro post hpeq htime hrights hpk
    refine ⟨htime, ?_, fun r => by
      rw [hflow0, ite_self, Nat.add_zero]
      exact hrights r⟩
    subst post
    rcases hk with h | h
    · simp only [PoolLedger, h] at inv ⊢
      exact ⟨hpk.trans inv.1, keys', dead, led'⟩
    · simp only [PoolLedger, h] at inv ⊢
      exact ⟨hpk.trans inv.1, keys', dead, led'⟩
  rcases nonLiq with hsz0 | ⟨hn1, hn2⟩
  · have heq := ins_compiled_invalid_eq (progId := p.program) (hCpi := hCpi) bounds (Or.inl hsz0)
    exact finish _ rfl (by rw [heq])
      (fun r => by
        rw [heq]
        exact Nat.le_refl _)
      (by rw [heq])
  · by_cases hsz0 : ix.size = 0
    · have heq := ins_compiled_invalid_eq (progId := p.program) (hCpi := hCpi) bounds (Or.inl hsz0)
      exact finish _ rfl (by rw [heq])
        (fun r => by
          rw [heq]
          exact Nat.le_refl _)
        (by rw [heq])
    · have hpos : 0 < ix.size := by omega
      have parsed :=
        (serializeTxWithCpi_valid_input_of_bounds c metas signers ix p.program hCpi bounds).parseIxOnly_valid
      have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix p.program bounds 0 hpos
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at read
      cases hrun : InsuranceModule.dispatch ACC_MEM_LO
          (serializeTxWithCpi c metas signers ix p.program hCpi) with
      | err _ _ =>
          have heq : executeChainTxnWithCpi c p.program InsuranceModule.dispatch metas signers ix hCpi = c := by
            unfold executeChainTxnWithCpi
            dsimp only
            rw [hrun]
          exact finish _ rfl (by rw [heq])
            (fun r => by
              rw [heq]
              exact Nat.le_refl _)
            (by rw [heq])
      | ok res t =>
          cases res
          have hpost : executeChainTxnWithCpi c p.program InsuranceModule.dispatch metas signers ix hCpi =
              commitTx c metas signers t := by
            unfold executeChainTxnWithCpi
            dsimp only
            rw [hrun]
          by_cases hop0 : byteArrayRead ix 0 = 0
          · have h0 := ins_dispatch_init_run parsed (read.trans hop0) hrun
            obtain ⟨ht, hr, hpk⟩ := ins_init_step hk bounds env inv h0
            exact finish _ rfl (hpost ▸ ht) (fun r => hpost ▸ hr r) (hpost ▸ hpk)
          · by_cases hop3 : byteArrayRead ix 0 = 3
            · have h3 := ins_dispatch_close_run parsed (read.trans hop3) hrun
              obtain ⟨ht, hr, hpk⟩ := ins_close_step hk bounds inv h3
              exact finish _ rfl (hpost ▸ ht) (fun r => hpost ▸ hr r) (hpost ▸ hpk)
            · by_cases hop4 : byteArrayRead ix 0 = 4
              · have h4w := ins_dispatch_request_run parsed (read.trans hop4) hrun
                unfold InsuranceModule.handleRequestWithdraw at h4w
                obtain ⟨kind, u, hpeek, h4⟩ := (bind_ok_iff ..).mp h4w
                have hu : u = serializeTxWithCpi c metas signers ix p.program hCpi := by
                  unfold InsuranceModule.peekPoolKind at hpeek
                  svm_symexec +split hpeek
                  all_goals exact hpost_1
                subst u
                obtain ⟨ht, hr, hpk⟩ := ins_request_step hk bounds inv h4
                exact finish _ rfl (hpost ▸ ht) (fun r => hpost ▸ hr r) (hpost ▸ hpk)
              · by_cases hop5 : byteArrayRead ix 0 = 5
                · have h5 := ins_dispatch_cancel_run parsed (read.trans hop5) hrun
                  obtain ⟨ht, hr, hpk⟩ := ins_cancel_step hk bounds inv h5
                  exact finish _ rfl (hpost ▸ ht) (fun r => hpost ▸ hr r) (hpost ▸ hpk)
                · have hgt : 5 < (byteArrayRead ix 0).toNat := by
                    have hne0 : (byteArrayRead ix 0).toNat ≠ 0 := fun h => hop0 (UInt8.toNat_inj.mp h)
                    have hne1 : (byteArrayRead ix 0).toNat ≠ 1 := fun h => hn1 (UInt8.toNat_inj.mp h)
                    have hne2 : (byteArrayRead ix 0).toNat ≠ 2 := fun h => hn2 (UInt8.toNat_inj.mp h)
                    have hne3 : (byteArrayRead ix 0).toNat ≠ 3 := fun h => hop3 (UInt8.toNat_inj.mp h)
                    have hne4 : (byteArrayRead ix 0).toNat ≠ 4 := fun h => hop4 (UInt8.toNat_inj.mp h)
                    have hne5 : (byteArrayRead ix 0).toNat ≠ 5 := fun h => hop5 (UInt8.toNat_inj.mp h)
                    omega
                  have heq := ins_compiled_invalid_eq (progId := p.program) (hCpi := hCpi) bounds
                    (Or.inr hgt)
                  exact finish _ rfl (by rw [heq])
                    (fun r => by
                      rw [heq]
                      exact Nat.le_refl _)
                    (by rw [heq])

end Percolator.Verify.TypedSameSlotPoolInsNonLiq

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolInsNonLiq."

#print axioms Percolator.Verify.TypedSameSlotPoolInsNonLiq.ins_nonliq_step
