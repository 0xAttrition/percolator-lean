import Percolator.Verify.TypedSameSlotPoolInsRequest

/-!
Same-slot preservation of pool timing, pool kind, and non-increasing `rights`
across `InsuranceModule` Op 5 (`CancelWithdraw`) for Issue #138.
-/

namespace Percolator.Verify.TypedSameSlotPoolInsCancel

open LeanSVM LeanSVM.Verify Percolator
open Percolator.InsuranceModule
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedSameSlotPoolTypes
open Percolator.Verify.TypedSameSlotPoolInsRequest

private theorem handler_readPubkey (s : SvmState) (h : VerifyCpiHandler) (p : Ptr) :
    readPubkey { s with cpiHandler := h } p = readPubkey s p := rfl

private theorem handler_readU64 (s : SvmState) (h : VerifyCpiHandler) (p : Ptr) :
    SvmState.readU64 { s with cpiHandler := h } p = s.readU64 p := rfl

theorem ins_cancel_step {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (hk : p.kind = .insurance ∨ p.kind = .buffer)
    (bounds : AgaveTxBounds c metas signers ix) (inv : PoolLedger p c)
    (run : InsuranceModule.handleCancelWithdraw ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix p.program hCpi) = .ok () t) :
    let post := commitTx c metas signers t
    timing p post = timing p c ∧
      (∀ r, rights p post r ≤ rights p c r) ∧
      byteArrayRead (post.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat =
        byteArrayRead (c.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat := by
  obtain ⟨keys, dead, led⟩ := ins_live_of_ledger hk inv
  obtain ⟨recKey, a, a', ha, ha', _, hsz, _, a'o, a'sz, a'm, a'pool, a'sh, a'pend, frame, hm0⟩ :=
    ins_cancel_commit_effect bounds run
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
    have room41 : 41 ≤ (serializeTxWithCpi c metas signers ix p.program hCpi).stackSp.toNat := by
      change 41 ≤ STACK_MEM_HI.toNat
      decide
    obtain ⟨receipt0, owner0, slice0, pid0, parsed, hw0, _, _, _, heff⟩ :=
      ins_cancel_effect room41 (Nat.le_refl _) run
    have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix p.program hCpi bounds
    obtain ⟨_, count, rfl, rfl, _, rfl, nd0, nd1⟩ := valid.parseStrict2_ok parsed
    let b : TxSlotBundle c metas signers ix p.program 2 := {
      hB := bounds
      hLen := by simpa only [txAccSpecs_length] using count
      hNonDup := by
        intro i _
        have cases : i.val = 0 ∨ i.val = 1 := by omega
        rcases cases with eq | eq
        · simpa only [eq] using nd0
        · simpa only [eq] using nd1 }
    have hrecKey : b.key 0 = recKey := by
      have hm : (metas[0]?).map TxAccMeta.key = some (b.key 0) := by
        simp only [TxSlotBundle.key, TxSlotBundle.accMeta]
        rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (by decide : 0 < 2) b.hLen)]
        rfl
      rw [hm] at hm0
      exact Option.some.inj hm0
    have span0 : SpanValid (b.dataPtr 0) InsRecOff.size :=
      FrameAuto.slot_spanValid (FrameAuto.slot_data_span (b := b) (i := 0) rfl (by
        change InsRecOff.size.toNat ≤ (b.acct 0).data.size + 10240
        rw [show b.acct 0 = a from AgaveAuto.acctOrEmpty_eq_of_lookup (hrecKey ▸ ha), hsz]
        decide)) rfl
    obtain ⟨mfr, _⟩ := heff span0
    have hWr0 : metaIsWritable metas (b.key 0) = true := by
      apply (b.slot_info (i := 0) rfl).2.2.2.2.2.2.2.2.1.mp
      exact hw0
    have hAt0 := commitTx_writable_at_slot c metas signers t hWr0
      (Nat.lt_of_lt_of_le (by decide : 0 < 2) b.hLen) rfl nd0
    have hSame0 : readChainAcctFromSlot t (b.key 0) (b.slotPtr 0)
        (c.acctOrEmpty (b.key 0)).executable = a' :=
      Option.some.inj (hAt0.symm.trans (hrecKey ▸ ha'))
    have hDataEq : a'.data = readByteArray t (b.dataPtr 0) a'.data.size := by
      rw [← hSame0, readChainAcctFromSlot_size]
      rfl
    have hOwnEq : byteArrayReadPubkey a'.data InsRecOff.owner.toNat =
        byteArrayReadPubkey a.data InsRecOff.owner.toNat := by
      have hfit : InsRecOff.owner.toNat + 32 ≤ a'.data.size := by
        rw [a'sz, hsz]
        decide
      have hlt : (b.dataPtr 0).toNat + a'.data.size < 2 ^ 64 := by
        rw [a'sz, hsz]
        exact span0.2
      rw [hDataEq, byteArrayReadPubkey_readByteArray t (b.dataPtr 0) a'.data.size
        InsRecOff.owner.toNat hfit hlt]
      have hfr := mfr.readPubkey_outside span0 (off := InsRecOff.owner) (by decide) (fun x hx =>
        not_inSpan_of_spansDisjoint (FrameAuto.fields_disjoint (o₁ := 48) (w₁ := 32)
          (o₂ := 88) (w₂ := 40) span0 (by decide) (by decide) (by decide)).symm hx)
      rw [show UInt64.ofNat InsRecOff.owner.toNat = InsRecOff.owner from rfl, hfr]
      simp only [serializeTxWithCpi, handler_readPubkey]
      exact ChainLiveness.serializeTx_slot_readPubkey_at c metas signers ix p.program bounds
        (j := 0) (Nat.lt_of_lt_of_le (by decide : 0 < 2) b.hLen) nd0 (hrecKey ▸ ha)
        InsRecOff.owner (by
          rw [hsz]
          decide)
    have hLastEq : byteArrayReadU64 a'.data InsRecOff.lastDepositSlot.toNat =
        byteArrayReadU64 a.data InsRecOff.lastDepositSlot.toNat := by
      have hfit : InsRecOff.lastDepositSlot.toNat + 8 ≤ a'.data.size := by
        rw [a'sz, hsz]
        decide
      have hlt : (b.dataPtr 0).toNat + InsRecOff.lastDepositSlot.toNat + 8 ≤ 2 ^ 64 := by
        have := span0.2
        change (b.dataPtr 0).toNat + 136 < 2 ^ 64 at this
        change (b.dataPtr 0).toNat + 80 + 8 ≤ 2 ^ 64
        omega
      rw [hDataEq, byteArrayReadU64_readByteArray t (b.dataPtr 0) a'.data.size
        InsRecOff.lastDepositSlot.toNat hfit hlt]
      have hfr := mfr.readU64_outside span0 (off := InsRecOff.lastDepositSlot) (by decide) (fun x hx =>
        not_inSpan_of_spansDisjoint (FrameAuto.fields_disjoint (o₁ := 80) (w₁ := 8)
          (o₂ := 88) (w₂ := 40) span0 (by decide) (by decide) (by decide)).symm hx)
      rw [show UInt64.ofNat InsRecOff.lastDepositSlot.toNat = InsRecOff.lastDepositSlot from rfl, hfr]
      simp only [serializeTxWithCpi, handler_readU64]
      exact ChainLiveness.serializeTx_slot_readU64_at c metas signers ix p.program bounds
        (j := 0) (Nat.lt_of_lt_of_le (by decide : 0 < 2) b.hLen) nd0 (hrecKey ▸ ha)
        InsRecOff.lastDepositSlot (by
          rw [hsz]
          decide)
    have hae : (c.acctOrEmpty recKey).data = a.data :=
      congrArg ChainAcct.data (AgaveAuto.acctOrEmpty_eq_of_lookup ha)
    have ha'e : ((commitTx c metas signers t).acctOrEmpty recKey).data = a'.data :=
      congrArg ChainAcct.data (AgaveAuto.acctOrEmpty_eq_of_lookup ha')
    have hLiveEq : (liveReceiptB insReceiptLayout p.program p.key (commitTx c metas signers t) recKey &&
        (byteArrayReadPubkey ((commitTx c metas signers t).acctOrEmpty recKey).data
          InsRecOff.owner.toNat == p.owner)) =
        (liveReceiptB insReceiptLayout p.program p.key c recKey &&
          (byteArrayReadPubkey (c.acctOrEmpty recKey).data InsRecOff.owner.toNat == p.owner)) := by
      simp only [liveReceiptB, ha, ha', a'o, a'sz, a'm, a'pool, hae, ha'e, hOwnEq,
        insReceiptLayout]
    unfold rights
    have hPostSlot : (commitTx c metas signers t).slot = c.slot := rfl
    rw [htime, hPostSlot]
    by_cases hL : (liveReceiptB insReceiptLayout p.program p.key c recKey &&
        (byteArrayReadPubkey (c.acctOrEmpty recKey).data InsRecOff.owner.toNat == p.owner)) = true
    · have hL' : (liveReceiptB insReceiptLayout p.program p.key (commitTx c metas signers t) recKey &&
          (byteArrayReadPubkey ((commitTx c metas signers t).acctOrEmpty recKey).data
            InsRecOff.owner.toNat == p.owner)) = true := hLiveEq.trans hL
      have hRecPre : receipt p c recKey =
          ⟨(byteArrayReadU64 a.data InsRecOff.shares.toNat).toNat,
           (byteArrayReadU64 a.data InsRecOff.pendingWithdrawShares.toNat).toNat,
           (byteArrayReadU64 a.data InsRecOff.lastDepositSlot.toNat).toNat,
           (byteArrayReadU64 a.data InsRecOff.withdrawUnlockSlot.toNat).toNat⟩ := by
        unfold receipt
        rcases hk with h | h
        · simp only [h]
          rw [ite_eq_left hL, hae]
        · simp only [h]
          rw [ite_eq_left hL, hae]
      have hRecPost : receipt p (commitTx c metas signers t) recKey =
          ⟨(byteArrayReadU64 a'.data InsRecOff.shares.toNat).toNat,
           (byteArrayReadU64 a'.data InsRecOff.pendingWithdrawShares.toNat).toNat,
           (byteArrayReadU64 a'.data InsRecOff.lastDepositSlot.toNat).toNat,
           (byteArrayReadU64 a'.data InsRecOff.withdrawUnlockSlot.toNat).toNat⟩ := by
        unfold receipt
        rcases hk with h | h
        · simp only [h]
          rw [ite_eq_left hL', ha'e]
        · simp only [h]
          rw [ite_eq_left hL', ha'e]
      rw [hRecPre, hRecPost]
      apply eligible_after_cancel (timing p c) c.slot.toNat
      · simp only [a'sh]
      · simp only [hLastEq]
      · simp only [a'pend, UInt64.toNat_zero]
    · have hL' : (liveReceiptB insReceiptLayout p.program p.key (commitTx c metas signers t) recKey &&
          (byteArrayReadPubkey ((commitTx c metas signers t).acctOrEmpty recKey).data
            InsRecOff.owner.toNat == p.owner)) ≠ true := fun eq => hL (hLiveEq.symm.trans eq)
      have hEq : receipt p (commitTx c metas signers t) recKey = receipt p c recKey := by
        unfold receipt
        rcases hk with h | h
        · simp only [h]
          rw [ite_eq_right hL, ite_eq_right hL']
        · simp only [h]
          rw [ite_eq_right hL, ite_eq_right hL']
      rw [hEq]
      exact Nat.le_refl _
  · unfold rights
    rw [htime, receipt_eq_of_frame frame hr]
    exact Nat.le_refl _

end Percolator.Verify.TypedSameSlotPoolInsCancel

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolInsCancel."

#print axioms Percolator.Verify.TypedSameSlotPoolInsCancel.ins_cancel_step
