import Percolator.Verify.TypedSameSlotPoolInsInit

/-!
Same-slot preservation of pool timing, pool kind, and non-increasing `rights`
across `InsuranceModule` Op 4 (`RequestWithdraw`) for Issue #138.
-/

namespace Percolator.Verify.TypedSameSlotPoolInsRequest

open LeanSVM LeanSVM.Verify Percolator
open Percolator.InsuranceModule
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedSameSlotPoolTypes

theorem poolKind_eq_of_frame {p : Pool} {c d : Chain} {P : Pubkey → Prop}
    (frame : AgaveAuto.AccountFrame c d P) (clean : ¬ P p.key) :
    byteArrayRead (d.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat =
      byteArrayRead (c.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat := by
  cases hc : c.accts p.key with
  | none =>
      cases hd : d.accts p.key with
      | none => simp only [Chain.acctOrEmpty, hc, hd]
      | some a' =>
          have hsz := (frame.absent p.key clean hc a' hd).2
          have hempty : a'.data = ByteArray.empty := ByteArray.size_eq_zero_iff.mp hsz
          simp only [Chain.acctOrEmpty, hc, hd, hempty]
  | some a =>
      obtain ⟨b, hb, _, hdata, _⟩ := frame.present p.key a clean hc
      simp only [Chain.acctOrEmpty, hc, hb, hdata]

theorem ins_live_of_ledger {p : Pool} {c : Chain}
    (hk : p.kind = .insurance ∨ p.kind = .buffer) (inv : PoolLedger p c) :
    ∃ keys dead, InsShareLedgerInv p.program p.key keys dead c := by
  rcases hk with h | h
  · simp only [PoolLedger, h] at inv
    exact inv.2
  · simp only [PoolLedger, h] at inv
    exact inv.2

private theorem ins_clock {β : Type} {f : UInt64 → SolanaM β} {r : β} {u v : SvmState}
    (hr : (InsuranceModule.getClockSlot >>= f) u = .ok r v) (hrm : 41 ≤ u.stackSp.toNat) :
    ∃ w, LeanSVM.getClockSlot u = .ok u.slot w ∧ SymExec.SymFrame (fun _ => False) u w ∧
      MathSpecs.StackStep u w 40 ∧ f u.slot w = .ok r v := by
  apply AgaveAuto.step_getClockSlot hrm
  obtain ⟨v0, w, hc, ht⟩ := (bind_ok_iff ..).mp hr
  refine (bind_ok_iff ..).mpr ⟨v0, w, ?_, ht⟩
  unfold InsuranceModule.getClockSlot at hc
  unfold LeanSVM.getClockSlot LeanSVM.getClock
  simpa only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] using hc

private theorem ins_request_unlock {input : Ptr} {kind : UInt8} {s t : SvmState}
    (room : 49 ≤ s.stackSp.toNat) (stackHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : InsuranceModule.handleRequestWithdrawK kind input s = .ok () t) :
    ∃ (pool receipt owner market : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      Input.parseStrict4 input PErr.aliasedAccounts s = .ok (pool, receipt, owner, market, ix, pid) s ∧
      0 < (s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat ∧
      (SpanValid receipt.dataPtr InsRecOff.size →
        (t.readU64 (receipt.dataPtr + InsRecOff.withdrawUnlockSlot)).toNat =
          s.slot.toNat + (s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat) := by
  unfold InsuranceModule.handleRequestWithdrawK at run
  svm_symexec run using [InsuranceModule.checkInsPool]
  have navBranch : ∀ {β : Type} {cond : Bool} {k : UInt8} {base : Ptr}
      {f : UInt64 → SolanaM β} {r : β} {u v : SvmState},
      (if cond then InsuranceModule.requestNav k base >>= f else pure 0 >>= f) u = .ok r v →
      ∃ x, f x u = .ok r v := by
    intro _ cond k base _ _ _ _ hr
    cases cond
    · exact ⟨0, hr⟩
    · obtain ⟨x, w, hnav, htail⟩ := (bind_ok_iff ..).mp hr
      unfold InsuranceModule.requestNav at hnav
      split at hnav
      · svm_symexec hnav
        exact ⟨x, hpost ▸ htail⟩
      · svm_symexec hnav
        exact ⟨x, hpost ▸ htail⟩
  obtain ⟨nav, run⟩ := navBranch run
  have stackRoom : MathSpecs.StackRoom s 8 := ⟨by omega, stackHi⟩
  svm_symexec run using [ins_clock]
  have hslot : s₁.slot = s.slot := (MathSpecs.mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv).1
  refine ⟨pool, receipt, owner, mkt, ix, progId, hparse, UInt64.lt_iff_toNat_lt.mp hreq_12, ?_⟩
  intro valid
  have hread : t.readU64 (receipt.dataPtr + InsRecOff.withdrawUnlockSlot) =
      s₁.slot + s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots) := by svm_pres_close
  rw [hread, u64_add_toNat_noWrap hadd, hslot]

theorem ins_request_step {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {kind : UInt8} {t : SvmState} (hk : p.kind = .insurance ∨ p.kind = .buffer)
    (bounds : AgaveTxBounds c metas signers ix) (inv : PoolLedger p c)
    (run : InsuranceModule.handleRequestWithdrawK kind ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix p.program hCpi) = .ok () t) :
    let post := commitTx c metas signers t
    timing p post = timing p c ∧
      (∀ r, rights p post r ≤ rights p c r) ∧
      byteArrayRead (post.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat =
        byteArrayRead (c.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat := by
  obtain ⟨keys, dead, led⟩ := ins_live_of_ledger hk inv
  obtain ⟨recKey, a, a', ha, ha', _, hsz, _, _, a'sz, _, a'pool, _, _, hdelay, frame, hm1, _⟩ :=
    ins_request_commit_effect bounds run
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
    by_cases hbound : byteArrayReadPubkey a.data InsRecOff.pool.toNat = p.key
    · have hdl : 0 < (timing p c).delay := by
        have hdl0 : 0 < insDelayOf c p.key := hbound ▸ hdelay
        rcases hk with h | h
        · simpa only [timing, insDelayOf, h] using hdl0
        · simpa only [timing, insDelayOf, h] using hdl0
      have room49 : 49 ≤ (serializeTxWithCpi c metas signers ix p.program hCpi).stackSp.toNat := by
        change 49 ≤ STACK_MEM_HI.toNat
        decide
      obtain ⟨pool, receipt, owner, market, slice, pid, parsed, hdpos, hunlock⟩ :=
        ins_request_unlock room49 (Nat.le_refl _) run
      have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix p.program hCpi bounds
      obtain ⟨_, count, rfl, rfl, _, _, _, rfl, nd0, nd1, nd2, nd3⟩ := valid.parseStrict4_ok parsed
      let b : TxSlotBundle c metas signers ix p.program 4 := {
        hB := bounds
        hLen := by simpa only [txAccSpecs_length] using count
        hNonDup := by
          intro i _
          have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
          rcases cases with eq | eq | eq | eq
          · simpa only [eq] using nd0
          · simpa only [eq] using nd1
          · simpa only [eq] using nd2
          · simpa only [eq] using nd3 }
      have hrecKey : b.key 1 = recKey := by
        have hm : (metas[1]?).map TxAccMeta.key = some (b.key 1) := by
          simp only [TxSlotBundle.key, TxSlotBundle.accMeta]
          rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (by decide : 1 < 4) b.hLen)]
          rfl
        rw [hm] at hm1
        exact Option.some.inj hm1
      have span1 : SpanValid (b.dataPtr 1) InsRecOff.size :=
        FrameAuto.slot_spanValid (FrameAuto.slot_data_span (b := b) (i := 1) rfl (by
          change InsRecOff.size.toNat ≤ (b.acct 1).data.size + 10240
          rw [show b.acct 1 = a from AgaveAuto.acctOrEmpty_eq_of_lookup (hrecKey ▸ ha), hsz]
          decide)) rfl
      have hUnl := hunlock span1
      have hWr1 : metaIsWritable metas (b.key 1) = true := by
        obtain ⟨_, _, _, _, _, _, p2eq, hw1, _⟩ := ins_request_effect room49 (Nat.le_refl _) run
        rw [parsed] at p2eq
        cases p2eq
        apply (b.slot_info (i := 1) rfl).2.2.2.2.2.2.2.2.1.mp
        exact hw1
      have hAt1 := commitTx_writable_at_slot c metas signers t hWr1
        (Nat.lt_of_lt_of_le (by decide : 1 < 4) b.hLen) rfl nd1
      have hSame1 : readChainAcctFromSlot t (b.key 1) (b.slotPtr 1)
          (c.acctOrEmpty (b.key 1)).executable = a' :=
        Option.some.inj (hAt1.symm.trans (hrecKey ▸ ha'))
      have hUnlByte : (byteArrayReadU64 a'.data InsRecOff.withdrawUnlockSlot.toNat).toNat =
          (t.readU64 (b.dataPtr 1 + InsRecOff.withdrawUnlockSlot)).toNat := by
        have hdata : a'.data = readByteArray t (b.dataPtr 1) a'.data.size := by
          rw [← hSame1, readChainAcctFromSlot_size]
          rfl
        have hfit : InsRecOff.withdrawUnlockSlot.toNat + 8 ≤ a'.data.size := by
          rw [a'sz, hsz]
          decide
        have hlt : (b.dataPtr 1).toNat + InsRecOff.withdrawUnlockSlot.toNat + 8 ≤ 2 ^ 64 := by
          have := span1.2
          change (b.dataPtr 1).toNat + 136 < 2 ^ 64 at this
          change (b.dataPtr 1).toNat + 96 + 8 ≤ 2 ^ 64
          omega
        rw [hdata, byteArrayReadU64_readByteArray t (b.dataPtr 1) a'.data.size
          InsRecOff.withdrawUnlockSlot.toNat hfit hlt]
        rfl
      have hSlotEq : (serializeTxWithCpi c metas signers ix p.program hCpi).slot = c.slot := rfl
      have hUnlGt : c.slot.toNat < (byteArrayReadU64 a'.data InsRecOff.withdrawUnlockSlot.toNat).toNat := by
        rw [hUnlByte]
        change c.slot.toNat < (t.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c metas signers) 1) + InsRecOff.withdrawUnlockSlot)).toNat
        rw [hUnl, hSlotEq]
        omega
      by_cases hLive : (liveReceiptB insReceiptLayout p.program p.key
          (commitTx c metas signers t) recKey &&
          (byteArrayReadPubkey ((commitTx c metas signers t).acctOrEmpty recKey).data
            InsRecOff.owner.toNat == p.owner)) = true
      · have hRecUnl : (receipt p (commitTx c metas signers t) recKey).unlock =
            (byteArrayReadU64 a'.data InsRecOff.withdrawUnlockSlot.toNat).toNat := by
          have ha'e : ((commitTx c metas signers t).acctOrEmpty recKey).data = a'.data :=
            congrArg ChainAcct.data (AgaveAuto.acctOrEmpty_eq_of_lookup ha')
          unfold receipt
          rcases hk with h | h
          · simp only [h]
            rw [ite_eq_left hLive, ha'e]
          · simp only [h]
            rw [ite_eq_left hLive, ha'e]
        unfold rights
        have hPostSlot : (commitTx c metas signers t).slot = c.slot := rfl
        rw [htime, hPostSlot, eligible_after_request (timing p c) c.slot.toNat
          (receipt p (commitTx c metas signers t) recKey) hdl (hRecUnl.symm ▸ hUnlGt)]
        exact Nat.zero_le _
      · have hRec0 : receipt p (commitTx c metas signers t) recKey = ⟨0, 0, 0, 0⟩ := by
          unfold receipt
          rcases hk with h | h
          · simp only [h]
            rw [ite_eq_right hLive]
          · simp only [h]
            rw [ite_eq_right hLive]
        unfold rights
        rw [hRec0, eligible_zero_clock]
        exact Nat.zero_le _
    · have notLive : liveReceiptB insReceiptLayout p.program p.key
          (commitTx c metas signers t) recKey = false := by
        cases h : liveReceiptB insReceiptLayout p.program p.key (commitTx c metas signers t) recKey
        · rfl
        · obtain ⟨b, hb, _, _, _, hbpool⟩ := liveReceiptB_iff.mp h
          have same := Option.some.inj (hb.symm.trans ha')
          subst same
          exact False.elim (hbound (a'pool.symm.trans hbpool))
      have hRec0 : receipt p (commitTx c metas signers t) recKey = ⟨0, 0, 0, 0⟩ := by
        rcases hk with h | h
        · simp only [receipt, h, notLive, Bool.false_and, Bool.false_eq_true, ite_false]
        · simp only [receipt, h, notLive, Bool.false_and, Bool.false_eq_true, ite_false]
      unfold rights
      rw [hRec0, eligible_zero_clock]
      exact Nat.zero_le _
  · unfold rights
    rw [htime, receipt_eq_of_frame frame hr]
    exact Nat.le_refl _

end Percolator.Verify.TypedSameSlotPoolInsRequest

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolInsRequest."

#print axioms Percolator.Verify.TypedSameSlotPoolInsRequest.ins_request_step
