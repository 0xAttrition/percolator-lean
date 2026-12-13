import Percolator.Verify.TypedShareLedgerInsDeposit

/-! Withdrawal queue accounting and the compiled insurance share ledger.

Before bootstrap dead = 0. The successful first deposit sets dead = nav + DEAD_INS_SHARES,
exactly 1000 at zero NAV. DeadPhase is only an admissibility condition. The transition
proofs fix that exact bootstrap contribution and keep it immutable on every later operation,
including withdrawals, queue operations, administrative operations, rollback and external steps.
-/

namespace Percolator.Verify.TypedShareLedgerInsWithdraw

open LeanSVM LeanSVM.Verify Percolator
open Percolator.InsuranceModule
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerIns
open Percolator.Verify.TypedModuleMathAndIns


private theorem pending_sum_zero {c : Chain} {keys : List Pubkey}
    (zero : ∀ k ∈ keys, insPendingOf c k = 0) : insPendingSum c keys = 0 := by
  apply List.sum_eq_zero_iff_forall_eq_nat.mpr
  intro n member
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp member
  exact zero k hk

/-- Exact queue accounting for the authenticated withdrawal target and decoded burn. -/
structure InsWithdrawPending (c post : Chain) (keys : List Pubkey) (pool target rec : Pubkey)
    (burn : Nat) : Prop where
  pending : insPendingOf post rec = if insDelayOf c target = 0 then insPendingOf c rec
    else insPendingOf c rec - burn
  others : ∀ k ∈ keys, k ≠ rec → insPendingOf post k = insPendingOf c k
  delayed : target = pool → 0 < insDelayOf c pool →
    insPendingSum post keys + burn = insPendingSum c keys
  instant : target = pool → insDelayOf c pool = 0 →
    insPendingSum post keys = 0 ∧ insPendingSum c keys = 0
  otherPool : target ≠ pool → insPendingSum post keys = insPendingSum c keys

/-- Queue consumption changes only its four queue fields and preserves the exact pending subtraction. -/
theorem ins_commitExitQueue_effect {s t : SvmState} {receipt : Ptr} {delay burn cap : UInt64}
    (valid : SpanValid receipt InsRecOff.size)
    (run : commitExitQueue receipt delay burn cap s = .ok () t) :
    MemStackOr s t (inSpan (receipt + InsRecOff.pendingWithdrawShares) 40) ∧
      t.readU64 (receipt + InsRecOff.pendingWithdrawShares) =
        (if delay > 0 then s.readU64 (receipt + InsRecOff.pendingWithdrawShares) - burn
          else s.readU64 (receipt + InsRecOff.pendingWithdrawShares)) ∧
      t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler ∧
      t.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold commitExitQueue at run
  split at run
  · rename_i enabled
    svm_symexec run
    split at run
    · svm_symexec run
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · svm_pres_close
      · rw [ite_eq_left enabled]
        svm_pres_close
      · svm_pres_close
      · svm_pres_close
      · svm_pres_close
    · svm_symexec run
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · svm_pres_close
      · rw [ite_eq_left enabled]
        svm_pres_close
      · svm_pres_close
      · svm_pres_close
      · svm_pres_close
  · rename_i disabled
    cases run
    exact ⟨fun _ _ => rfl, by rw [ite_eq_right disabled], rfl, rfl, rfl⟩



private theorem commitExitQueue_step {β : Type} {receipt : Ptr} {delay burn cap : UInt64}
    {f : Unit → SolanaM β} {r : β} {s t : SvmState}
    (run : (commitExitQueue receipt delay burn cap >>= f) s = .ok r t) :
    ∃ u, SymExec.SymFrame (SymExec.WSpan (receipt + InsRecOff.pendingWithdrawShares) 40) s u ∧
      MathSpecs.StackStep s u 0 ∧ u.cpiHandler = s.cpiHandler ∧
      u.linkedCalleeProgs = s.linkedCalleeProgs ∧
      (SpanValid receipt InsRecOff.size →
        u.readU64 (receipt + InsRecOff.pendingWithdrawShares) =
          if delay > 0 then s.readU64 (receipt + InsRecOff.pendingWithdrawShares) - burn
          else s.readU64 (receipt + InsRecOff.pendingWithdrawShares)) ∧ f () u = .ok r t := by
  obtain ⟨result, u, queue, tail⟩ := (bind_ok_iff ..).mp run
  cases result
  refine ⟨u, ?_, ?_, ?_, ?_, ?_, tail⟩
  · unfold commitExitQueue at queue
    svm_symexec +split queue
    all_goals svm_pres_close
  · have eq : u.stackSp = s.stackSp := by
      unfold commitExitQueue at queue
      svm_symexec +split queue
      all_goals svm_pres_close
    unfold MathSpecs.StackStep
    rw [eq]
    exact ⟨by omega, Nat.le_refl _⟩
  · unfold commitExitQueue at queue
    svm_symexec +split queue
    all_goals svm_pres_close
  · unfold commitExitQueue at queue
    svm_symexec +split queue
    all_goals svm_pres_close
  · intro valid
    exact (ins_commitExitQueue_effect valid queue).2.1

private theorem writeU64_linked (s : SvmState) (p v : UInt64) :
    (s.writeU64 p v).linkedCalleeProgs = s.linkedCalleeProgs := rfl

/-- The withdrawal's effects before its optional CPI establish exact ledger field readbacks. -/
theorem ins_withdraw_writes_effect {a : InsLiquidityAccounts} {s t : SvmState}
    {burn cap : UInt64}
    (stackHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (poolSpan : SpanValid a.pool.dataPtr InsPoolOff.size)
    (receiptSpan : SpanValid a.receipt.dataPtr InsRecOff.size)
    (separate : spansDisjoint a.pool.dataPtr InsPoolOff.size a.receipt.dataPtr InsRecOff.size)
    (run : (do
      let current ← loadU64 a.receipt.dataPtr InsRecOff.shares
      let total ← loadU64 a.pool.dataPtr InsPoolOff.totalShares
      let delay ← loadU64 a.pool.dataPtr InsPoolOff.withdrawDelaySlots
      storeU64 a.receipt.dataPtr InsRecOff.shares (current - burn)
      let oldMin ← loadU64 a.receipt.dataPtr InsRecOff.minShares
      storeU64 a.receipt.dataPtr InsRecOff.minShares
        (if current - burn == 0 then 0 else if oldMin ≤ current - burn then oldMin else current - burn)
      storeU64 a.pool.dataPtr InsPoolOff.totalShares (total - burn)
      commitExitQueue a.receipt.dataPtr delay burn cap
      pure ()) s = .ok () t) :
    MemStackOr s t (fun x => inSpan a.pool.dataPtr InsPoolOff.size x ∨
      inSpan a.receipt.dataPtr InsRecOff.size x) ∧
      t.readU64 (a.pool.dataPtr + InsPoolOff.totalShares) =
        s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares) - burn ∧
      t.readU64 (a.receipt.dataPtr + InsRecOff.shares) =
        s.readU64 (a.receipt.dataPtr + InsRecOff.shares) - burn ∧
      t.readU64 (a.receipt.dataPtr + InsRecOff.pendingWithdrawShares) =
        (if s.readU64 (a.pool.dataPtr + InsPoolOff.withdrawDelaySlots) > 0 then
          s.readU64 (a.receipt.dataPtr + InsRecOff.pendingWithdrawShares) - burn
        else s.readU64 (a.receipt.dataPtr + InsRecOff.pendingWithdrawShares)) ∧
      t.readU32 (a.receipt.dataPtr + InsRecOff.magic) = s.readU32 (a.receipt.dataPtr + InsRecOff.magic) ∧
      readPubkey t (a.receipt.dataPtr + InsRecOff.pool) = readPubkey s (a.receipt.dataPtr + InsRecOff.pool) ∧
      t.readU32 (a.pool.dataPtr + InsPoolOff.magic) = s.readU32 (a.pool.dataPtr + InsPoolOff.magic) ∧
      t.readU64 (a.pool.dataPtr + InsPoolOff.withdrawDelaySlots) =
        s.readU64 (a.pool.dataPtr + InsPoolOff.withdrawDelaySlots) ∧
      t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler ∧
      t.linkedCalleeProgs = s.linkedCalleeProgs := by
  svm_symexec run using [commitExitQueue_step]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · svm_pres_close
  · svm_pres_close
  · svm_pres_close
  · have before : s₃.readU64 (a.receipt.dataPtr + InsRecOff.pendingWithdrawShares) =
        s.readU64 (a.receipt.dataPtr + InsRecOff.pendingWithdrawShares) := by svm_pres_close
    rw [hcommitExitQueue_2 receiptSpan, before]
  · svm_pres_close
  · svm_pres_close
  · svm_pres_close
  · svm_pres_close
  · svm_pres_close
  · simpa only [hs₃, hs₂, hs₁, writeU64_cpiHandler] using hcommitExitQueue
  · simpa only [hs₃, hs₂, hs₁, writeU64_linked] using hcommitExitQueue_1

/-- Queue consumption frames the receipt's identity and its share balance. -/
theorem ins_commitExitQueue_receipt_frame {s t : SvmState} {receipt : Ptr} {delay burn cap : UInt64}
    (valid : SpanValid receipt InsRecOff.size)
    (run : commitExitQueue receipt delay burn cap s = .ok () t) :
    t.readU32 (receipt + InsRecOff.magic) = s.readU32 (receipt + InsRecOff.magic) ∧
      readPubkey t (receipt + InsRecOff.pool) = readPubkey s (receipt + InsRecOff.pool) ∧
      t.readU64 (receipt + InsRecOff.shares) = s.readU64 (receipt + InsRecOff.shares) := by
  unfold commitExitQueue at run
  svm_symexec +split run
  all_goals
    refine ⟨?_, ?_, ?_⟩
    · svm_pres_close
    · svm_pres_close
    · svm_pres_close

/-- The compiled queue update has exactly the natural-number subtraction used by the ledger invariant. -/
theorem ins_commitExitQueue_pending {s t : SvmState} {receipt : Ptr} {delay burn cap : UInt64}
    (valid : SpanValid receipt InsRecOff.size)
    (covered : delay ≠ 0 → burn.toNat ≤ (s.readU64 (receipt + InsRecOff.pendingWithdrawShares)).toNat)
    (run : commitExitQueue receipt delay burn cap s = .ok () t) :
    (t.readU64 (receipt + InsRecOff.pendingWithdrawShares)).toNat =
      if delay.toNat = 0 then (s.readU64 (receipt + InsRecOff.pendingWithdrawShares)).toNat
      else (s.readU64 (receipt + InsRecOff.pendingWithdrawShares)).toNat - burn.toNat := by
  rw [(ins_commitExitQueue_effect valid run).2.1]
  by_cases zero : delay.toNat = 0
  · have eq : delay = 0 := UInt64.toNat_inj.mp zero
    rw [eq]
    rfl
  · have positive : delay > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero zero)
    rw [ite_eq_left positive, ite_eq_right zero]
    exact u64_sub_toNat_noWrap (covered (fun eq => zero (eq ▸ rfl)))

/-- Burns covered by a live receipt leave the reserved dead shares completely untouched. -/
theorem ins_withdraw_exact_dead {progId pool rec : Pubkey} {c : Chain} {keys : List Pubkey}
    {dead burn : Nat} (inv : InsShareLedgerInv progId pool keys dead c)
    (receipt : InsRecBound progId pool c rec) (covered : burn ≤ insSharesOf c rec) :
    insTotalShares c pool - burn = (insSharesSum c keys - burn) + dead ∧
      dead ≤ insTotalShares c pool - burn := by
  have member := inv.receipts.complete rec receipt
  have receiptBound : insSharesOf c rec ≤ insSharesSum c keys :=
    le_sumMap_of_mem member
  have equation := inv.totalShares_eq
  omega

/-- Withdrawal readbacks preserve any tracked pool, including a pool other than the withdrawal target. -/
theorem ins_withdraw_ledger_cases {progId pool target rec : Pubkey} {c c' : Chain}
    {keys : List Pubkey} {dead burn : Nat}
    (inv : InsShareLedgerInv progId pool keys dead c)
    (oldPoolSize : InsPoolOff.size.toNat ≤ (c.acctOrEmpty target).data.size)
    (poolSize : InsPoolOff.size.toNat ≤ (c'.acctOrEmpty target).data.size)
    (live : target = pool → isLiveInsPool progId c' target)
    (receiptSize : (c.acctOrEmpty rec).data.size = InsRecOff.size.toNat)
    (oldReceipt : InsRecBound progId target c rec)
    (created : InsRecBound progId target c' rec)
    (identity : ∀ k, k ≠ target → k ≠ rec →
      (InsRecBound progId pool c' k ↔ InsRecBound progId pool c k))
    (owned : ∀ k a, k ≠ target → k ≠ rec → c.accts k = some a → a.owner = progId →
      ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (covered : burn ≤ insSharesOf c rec)
    (total : insTotalShares c' target = insTotalShares c target - burn)
    (changed : insSharesOf c' rec = insSharesOf c rec - burn)
    (pending : insPendingOf c' rec = if insDelayOf c target = 0 then insPendingOf c rec
      else insPendingOf c rec - burn)
    (queueCovered : insDelayOf c target ≠ 0 → burn ≤ insPendingOf c rec)
    (delay : insDelayOf c' target = insDelayOf c target) :
    InsShareLedgerInv progId pool keys dead c' ∧ InsWithdrawPending c c' keys pool target rec burn := by
  have oldNotReceipt {bound : Pubkey} : ¬ InsRecBound progId bound c target := by
    rintro ⟨a, old, _, size, _, _⟩
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup old, size] at oldPoolSize
    exact (by decide : ¬ InsPoolOff.size.toNat ≤ insReceiptLayout.size) oldPoolSize
  have newNotReceipt {bound : Pubkey} : ¬ InsRecBound progId bound c' target := by
    rintro ⟨a, post, _, size, _, _⟩
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup post, size] at poolSize
    exact (by decide : ¬ InsPoolOff.size.toNat ≤ insReceiptLayout.size) poolSize
  have oldBinding {bound : Pubkey} (receipt : InsRecBound progId bound c rec) : bound = target := by
    obtain ⟨a, old, _, _, magic, binding⟩ := receipt
    obtain ⟨b, before, _, _, _, targetBinding⟩ := oldReceipt
    have eq := Option.some.inj (old.symm.trans before)
    subst b
    exact binding.symm.trans targetBinding
  have newBinding {bound : Pubkey} (receipt : InsRecBound progId bound c' rec) : bound = target := by
    obtain ⟨a, post, _, _, _, binding⟩ := receipt
    obtain ⟨b, after, _, _, _, targetBinding⟩ := created
    have eq := Option.some.inj (post.symm.trans after)
    subst b
    exact binding.symm.trans targetBinding
  have dataSame {k : Pubkey} (notTarget : k ≠ target) (notRec : k ≠ rec)
      (account : ∃ a, c.accts k = some a ∧ a.owner = progId) :
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    obtain ⟨a, old, owner⟩ := account
    obtain ⟨a', post, _, data⟩ := owned k a notTarget notRec old owner
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup old, AgaveAuto.acctOrEmpty_eq_of_lookup post]
    exact data
  have receiptData {k : Pubkey} (member : k ∈ keys) (notRec : k ≠ rec) :
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    have receipt := inv.receipts.sound k member
    have notTarget : k ≠ target := by
      intro eq
      exact oldNotReceipt (eq ▸ receipt)
    obtain ⟨a, old, owner, _⟩ := receipt
    exact dataSame notTarget notRec ⟨a, old, owner⟩
  have shares (k : Pubkey) (member : k ∈ keys) (notRec : k ≠ rec) :
      insSharesOf c' k = insSharesOf c k := congrArg
    (fun data => (byteArrayReadU64 data InsRecOff.shares.toNat).toNat) (receiptData member notRec)
  have queues (k : Pubkey) (member : k ∈ keys) (notRec : k ≠ rec) :
      insPendingOf c' k = insPendingOf c k := congrArg
    (fun data => (byteArrayReadU64 data InsRecOff.pendingWithdrawShares.toNat).toNat)
    (receiptData member notRec)
  have receipts (k : Pubkey) (notRec : k ≠ rec) :
      InsRecBound progId pool c' k ↔ InsRecBound progId pool c k := by
    by_cases eq : k = target
    · subst k
      exact iff_of_false newNotReceipt oldNotReceipt
    · exact identity k eq notRec
  have accounting : InsWithdrawPending c c' keys pool target rec burn := by
    refine ⟨pending, queues, ?_, ?_, ?_⟩
    · intro tracked positive
      have member := inv.receipts.complete rec (tracked ▸ oldReceipt)
      have delta := insPendingSum_delta inv.receipts.nodup queues
      have nonzero : insDelayOf c target ≠ 0 := by
        rw [tracked]
        omega
      have exactPending := pending
      rw [ite_eq_right nonzero] at exactPending
      simp only [ite_eq_left member] at delta
      have bound := queueCovered nonzero
      omega
    · intro tracked disabled
      have oldZero : ∀ k ∈ keys, insPendingOf c k = 0 := by
        intro k member
        by_cases zero : insPendingOf c k = 0
        · exact zero
        · exact False.elim (inv.pending_delay k member zero disabled)
      have newZero : ∀ k ∈ keys, insPendingOf c' k = 0 := by
        intro k member
        by_cases eq : k = rec
        · subst k
          rw [pending, tracked, ite_eq_left disabled, oldZero rec member]
        · rw [queues k member eq, oldZero k member]
      exact ⟨pending_sum_zero newZero, pending_sum_zero oldZero⟩
    · intro different
      apply sumMap_congr
      intro k member
      apply queues k member
      intro eq
      subst k
      exact different (oldBinding (inv.receipts.sound rec member)).symm
  refine ⟨?_, accounting⟩
  by_cases tracked : target = pool
  · subst target
    have allReceipts (k : Pubkey) : InsRecBound progId pool c' k ↔ InsRecBound progId pool c k := by
      by_cases eq : k = rec
      · subst k
        exact iff_of_true created oldReceipt
      · exact receipts k eq
    exact ins_withdraw_ledger inv (live rfl) oldReceipt allReceipts covered total changed shares
      pending queues delay
  · have notRec : pool ≠ rec := by
      intro eq
      obtain ⟨a, old, _, size, _⟩ := inv.poolLive
      rw [← eq, AgaveAuto.acctOrEmpty_eq_of_lookup old] at receiptSize
      change a.data.size = 168 at size
      change a.data.size = 136 at receiptSize
      omega
    obtain ⟨a, old, owner, size, magic⟩ := inv.poolLive
    obtain ⟨a', post, ownerEq, dataEq⟩ := owned pool a (Ne.symm tracked) notRec old owner
    have poolLive : isLiveInsPool progId c' pool :=
      ⟨a', post, ownerEq.trans owner, dataEq ▸ size, dataEq ▸ magic⟩
    have poolData := dataSame (Ne.symm tracked) notRec ⟨a, old, owner⟩
    have allReceipts (k : Pubkey) : InsRecBound progId pool c' k ↔ InsRecBound progId pool c k := by
      by_cases eq : k = rec
      · subst k
        exact iff_of_false (fun receipt => tracked (newBinding receipt).symm)
          (fun receipt => tracked (oldBinding receipt).symm)
      · exact receipts k eq
    have listedNotRec (k : Pubkey) (member : k ∈ keys) : k ≠ rec := by
      intro eq
      subst k
      exact tracked (oldBinding (inv.receipts.sound rec member)).symm
    refine ins_other_pool_ledger inv poolLive allReceipts ?_
      (fun k member => shares k member (listedNotRec k member))
      (fun k member => queues k member (listedNotRec k member)) ?_
    · exact congrArg (fun data => (byteArrayReadU64 data InsPoolOff.totalShares.toNat).toNat) poolData
    · exact congrArg (fun data => (byteArrayReadU64 data InsPoolOff.withdrawDelaySlots.toNat).toNat) poolData

/-- A failed withdrawal handler rolls the complete compiled transaction back. -/
theorem ins_compiled_withdraw_revert {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {error : UInt64} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 2)
    (failed : InsuranceModule.handleWithdraw ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .err error post) :
    executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi = c := by
  have parsed :=
    (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : InsuranceModule.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err error state => rfl
  | ok result state =>
    cases result
    have selected := ins_dispatch_withdraw_run parsed read run
    rw [failed] at selected
    contradiction

/-- Rollback preserves receipt enumeration, exact supply slack, and every pending-share bound. -/
theorem ins_compiled_withdraw_revert_preserves {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {error : UInt64} {post : SvmState} {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 2)
    (failed : InsuranceModule.handleWithdraw ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .err error post)
    (inv : InsShareLedgerInv progId pool keys dead c) :
    InsShareLedgerInv progId pool keys dead
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) := by
  rw [ins_compiled_withdraw_revert bounds nonempty opcode failed]
  exact inv


open CpiInvokeAuto
open Percolator.Verify.TypedInsCpiForward
open WireAuto.CpiBufAuto (inAccMem inAccMem_sub)

private theorem withdraw_cpi_external {progId : Pubkey} {h : VerifyCpiHandler}
    {mem proposed : UInt64 → UInt8} {call : CpiInvocation}
    (env : CpiAgaveStrict progId h) (run : h mem call = (0, proposed))
    (length : call.dataLen = 9) (opcode : mem call.dataPtr = 9 ∨ mem call.dataPtr = 25) :
    ¬ isSplTokenV1Inv mem call ∧ ¬ isSystemProgInv mem call := by
  constructor
  · intro token
    obtain ⟨w0, w1, w2, w3⟩ := token
    have rejects : defaultCpiHandler mem call = (1, mem) := by
      rcases opcode with opcode | opcode
      all_goals
        simp [defaultCpiHandler, w0, w1, w2, w3, length, opcode,
          CPI.TOKEN_PROG_W0, CPI.TOKEN_PROG_W1, CPI.TOKEN_PROG_W2, CPI.TOKEN_PROG_W3]
    rw [env.policy.1 mem call (Or.inl ⟨w0, w1, w2, w3⟩), rejects] at run
    exact (by decide : (1 : UInt64) ≠ 0) (Prod.mk.inj run).1
  · intro system
    have rejects := ins_liquidity_system_rejects system length
      (opcode.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h))))
    rw [env.policy.1 mem call (Or.inr system), rejects] at run
    exact (by decide : (1 : UInt64) ≠ 0) (Prod.mk.inj run).1

private structure WithdrawLayout (a : InsLiquidityAccounts) : Prop where
  poolSpan : SpanValid a.pool.dataPtr InsPoolOff.size
  receiptSpan : SpanValid a.receipt.dataPtr InsRecOff.size
  separate : spansDisjoint a.pool.dataPtr InsPoolOff.size a.receipt.dataPtr InsRecOff.size
  poolKey : SpanValid a.pool.keyPtr 32
  ownerKey : SpanValid a.owner.keyPtr 32
  poolKeySeparate : spansDisjoint a.receipt.dataPtr InsRecOff.size a.pool.keyPtr 32
  ownerKeySeparate : spansDisjoint a.receipt.dataPtr InsRecOff.size a.owner.keyPtr 32

private theorem withdraw_bundle_layout {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) (nd : ∀ i, b.nonDup i = true)
    {a : InsLiquidityAccounts} (pool : a.pool = b.slotPtr 0) (rec : a.receipt = b.slotPtr 1)
    (owner : a.owner = b.slotPtr 2)
    (poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size)
    (recSize : InsRecOff.size.toNat ≤ (b.acct 1).data.size) : WithdrawLayout a := by
  have p := FrameAuto.slot_data_span (b := b) (i := 0) (w := InsPoolOff.size) (nd 0)
    (Nat.le_trans poolSize (Nat.le_add_right _ _))
  have r := FrameAuto.slot_data_span (b := b) (i := 1) (w := InsRecOff.size) (nd 1)
    (Nat.le_trans recSize (Nat.le_add_right _ _))
  have key (i : Fin 10) :
      FrameAuto.WithinSlot b i (AccountView.keyPtr (b.slotPtr i.val)) 32 :=
    FrameAuto.slot_subspan (off := ABI.accKeyOffset) (nd i) (by
      change 8 + 32 ≤ 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat
      omega)
  constructor
  · rw [pool]
    exact FrameAuto.slot_spanValid p (nd 0)
  · rw [rec]
    exact FrameAuto.slot_spanValid r (nd 1)
  · rw [pool, rec]
    exact FrameAuto.slots_disjoint p r (by decide) (nd 0) (nd 1)
  · rw [pool]
    exact FrameAuto.slot_spanValid (key 0) (nd 0)
  · rw [owner]
    exact FrameAuto.slot_spanValid (key 2) (nd 2)
  · rw [rec, pool]
    exact FrameAuto.slots_disjoint r (key 0) (by decide) (nd 1) (nd 0)
  · rw [rec, owner]
    exact FrameAuto.slots_disjoint r (key 2) (by decide) (nd 1) (nd 2)

private def WithdrawReadback {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) (s t : SvmState) : Prop :=
  let post := commitTx c metas signers t
  insTotalShares post (b.key 0) = (s.readU64 (b.dataPtr 0 + InsPoolOff.totalShares)).toNat ∧
    insSharesOf post (b.key 1) = (s.readU64 (b.dataPtr 1 + InsRecOff.shares)).toNat ∧
    insPendingOf post (b.key 1) = (s.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares)).toNat ∧
    byteArrayReadU32 (post.acctOrEmpty (b.key 1)).data InsRecOff.magic.toNat =
      s.readU32 (b.dataPtr 1 + InsRecOff.magic) ∧
    byteArrayReadPubkey (post.acctOrEmpty (b.key 1)).data InsRecOff.pool.toNat =
      readPubkey s (b.dataPtr 1 + InsRecOff.pool) ∧
    insDelayOf post (b.key 0) = (s.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots)).toNat

private def WithdrawCpiFrame {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) (pool : Pubkey)
    (call : CpiCallArgs) (s u t : SvmState) : Prop :=
  (∀ j, TxCommitFrame.WritableSlot b j → (b.acct j).owner = progId →
    TxCommitFrame.SlotReadback b t j ∧
      AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size)) ∧
  (∀ j (info : CpiAccountInfo), b.nonDup j = true → info ∈ (call.inv u).infos →
    cpiMetaAllowsWrite u.mem (call.inv u) info = true →
    memEq32 u.mem info.ownerPtr (call.inv u).progKeyPtr = true →
    info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val) →
    info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset →
    info.dataPtr = b.dataPtr j.val → info.dataLen = UInt64.ofNat (b.acct j).data.size →
    (b.acct j).owner ≠ progId →
    ¬ InsRecBound progId pool (commitTx c metas signers t) (b.key j))

private theorem ins_withdraw_cpi_commit_assigned_not_receipt {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {call : CpiCallArgs} {s t : SvmState} {info : CpiAccountInfo}
    {dex market owner token mint vault tokenProgram : CpiAccountInfo}
    (nd : b.nonDup j = true)
    (header : AccMemUnchanged b.sPre s (b.slotPtr j.val) 88)
    (env : CpiAgaveStrict progId s.cpiHandler) (run : CpiStep call 0 s t)
    (length : (call.inv s).dataLen = 9)
    (opcode : s.mem (call.inv s).dataPtr = 9 ∨ s.mem (call.inv s).dataPtr = 25)
    (_infos : (call.inv s).infos = [dex, market, owner, token, mint, vault, tokenProgram])
    (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true)
    (ownerPtr : info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val))
    (lamportsPtr : info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset)
    (dataPtr : info.dataPtr = b.dataPtr j.val)
    (dataLen : info.dataLen = UInt64.ofNat (b.acct j).data.size)
    (foreign : (b.acct j).owner ≠ progId) :
    ¬ InsRecBound progId pool (commitTx c metas signers t) (b.key j) := by
  have ok := CpiInvokeAuto.signedCall_of_run run
  have external := withdraw_cpi_external env ok.success length opcode
  apply ins_external_cpi_commit_not_receipt
  intro a lookup assigned
  exact ins_external_cpi_commit_zero b j nd header env run external.1 external.2
    member writable owned ownerPtr lamportsPtr dataPtr dataLen foreign lookup assigned

private theorem ins_withdraw_cpi_commit_frame {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List CpiInvokeAuto.MetaEntry} {views : List AccountView} {k : Nat}
    {dex market owner token mint vault tokenProgram : CpiAccountInfo}
    (wire : CpiInvokeAuto.CpiInvokeSpec s u call program data entries views)
    (frame : AccountFrameAuto.StepFrame (CpiInvokeAuto.writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin n, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (programWindow : CpiInvokeAuto.AccWindow program)
    (direct : cpiModeOf u (call.inv u) = .direct)
    (env : CpiAgaveStrict progId u.cpiHandler)
    (ok : CpiInvokeAuto.SignedCpiCallSpec call u t)
    (length : (call.inv u).dataLen = 9)
    (opcode : u.mem (call.inv u).dataPtr = 9 ∨ u.mem (call.inv u).dataPtr = 25)
    (infos : (call.inv u).infos = [dex, market, owner, token, mint, vault, tokenProgram])
    :
    (∀ j, TxCommitFrame.WritableSlot b j → (b.acct j).owner = progId →
      TxCommitFrame.SlotReadback b t j ∧
        AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size)) ∧
    (∀ j (info : CpiAccountInfo), b.nonDup j = true → info ∈ (call.inv u).infos →
      cpiMetaAllowsWrite u.mem (call.inv u) info = true →
      memEq32 u.mem info.ownerPtr (call.inv u).progKeyPtr = true →
      info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val) →
      info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset →
      info.dataPtr = b.dataPtr j.val → info.dataLen = UInt64.ofNat (b.acct j).data.size →
      (b.acct j).owner ≠ progId →
      ¬ InsRecBound progId pool (commitTx c metas signers t) (b.key j)) := by
  have foreign : accKey s program ≠ progId := by
    have noSelf := env.noSelf u.mem (call.inv u) (CpiInvokeAuto.proposal call u) ok.success
    have key := wire.programKey_window programWindow hi
    change readPubkey { mem := u.mem } (call.inv u).progKeyPtr = accKey s program at key
    change readPubkey { mem := u.mem } (call.inv u).progKeyPtr ≠ progId at noSelf
    rwa [key] at noSelf
  constructor
  · intro j writable owned
    exact ins_cpi_caller_owned_readback b j wire frame hi writable headers mapped
      programWindow foreign direct owned
  · intro j info nd member writable owned ownerPtr lamportsPtr dataPtr dataLen before
    have header : AccMemUnchanged b.sPre u (b.slotPtr j.val) 88 := by
      intro x hx
      have lower := (b.slot_info nd).1
      exact (headers j nd x hx).trans (wire.above x (Nat.le_trans hi (by
        have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        exact Nat.le_trans this (Nat.le_trans lower hx.1)))).symm
    exact ins_withdraw_cpi_commit_assigned_not_receipt b j nd header env ok.run length opcode infos
      member writable owned ownerPtr lamportsPtr dataPtr dataLen before


private theorem withdraw_post_cpi_commit {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List CpiInvokeAuto.MetaEntry} {views : List AccountView} {k : Nat}
    {dex market owner token mint vault tokenProgram : CpiAccountInfo}
    (wire : CpiInvokeAuto.CpiInvokeSpec s u call program data entries views)
    (frame : AccountFrameAuto.StepFrame (CpiInvokeAuto.writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin 10, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (programWindow : CpiInvokeAuto.AccWindow program)
    (direct : cpiModeOf u (call.inv u) = .direct)
    (env : CpiAgaveStrict progId u.cpiHandler)
    (ok : CpiInvokeAuto.SignedCpiCallSpec call u t)
    (length : (call.inv u).dataLen = 9)
    (opcode : u.mem (call.inv u).dataPtr = 9 ∨ u.mem (call.inv u).dataPtr = 25)
    (infos : (call.inv u).infos = [dex, market, owner, token, mint, vault, tokenProgram])
    (poolWritable : TxCommitFrame.WritableSlot b 0) (recWritable : TxCommitFrame.WritableSlot b 1)
    (poolOwner : (b.acct 0).owner = progId) (recOwner : (b.acct 1).owner = progId)
    (poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size)
    (recSize : InsRecOff.size.toNat ≤ (b.acct 1).data.size) :
    WithdrawReadback b s t ∧ WithdrawCpiFrame b pool call s u t := by
  have facts := ins_withdraw_cpi_commit_frame (pool := pool) b wire frame hi headers mapped
    programWindow direct env ok length opcode infos
  have owned := facts.1
  obtain ⟨poolRead, poolFrame⟩ := owned 0 poolWritable poolOwner
  obtain ⟨recRead, recFrame⟩ := owned 1 recWritable recOwner
  have narrow (j : Fin 10) (nd : b.nonDup j = true) {size : UInt64}
      (fit : size.toNat ≤ (b.acct j).data.size)
      (same : AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size)) :
      AccMemUnchanged s t (b.dataPtr j.val) size := by
    have bound := (b.slot_info nd).2.1
    have sizeEq : (UInt64.ofNat (b.acct j).data.size).toNat = (b.acct j).data.size :=
      UInt64.toNat_ofNat_of_lt' (by
        change (b.acct j).data.size < 2 ^ 64
        omega)
    have fit' : size.toNat ≤ (UInt64.ofNat (b.acct j).data.size).toNat := by
      rw [sizeEq]
      exact fit
    intro x hit
    apply same x
    exact ⟨hit.1, Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left fit' _)⟩
  exact ⟨ins_liquidity_commit_readback poolRead recRead poolSize recSize
    (narrow 0 poolWritable.1 poolSize poolFrame) (narrow 1 recWritable.1 recSize recFrame), facts⟩

open CpiInvokeAuto
open Percolator.Verify.TypedInsCpiForward
open WireAuto.CpiBufAuto (inAccMem inAccMem_sub)

private theorem withdraw_noncallee_span {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List CpiInvokeAuto.MetaEntry} {views : List AccountView} {k : Nat} {p len : Ptr}
    (wire : CpiInvokeAuto.CpiInvokeSpec s u call program data entries views)
    (frame : AccountFrameAuto.StepFrame (CpiInvokeAuto.writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (nd : b.nonDup j = true)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin n, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (programWindow : CpiInvokeAuto.AccWindow program)
    (notOwned : accOwner s (b.slotPtr j.val) ≠ accKey s program)
    (direct : cpiModeOf u (call.inv u) = .direct)
    (valid : SpanValid p len)
    (inside : ∀ x, inSpan p len x →
      inSlotHeaderOrData (b.slotPtr j.val) (b.acct j).data.size x) :
    AccMemUnchanged s t p len := by
  have slotJ := b.slot_info nd
  have mems (a : AccountView) (ha : a ∈ views) : WireAuto.CpiBufAuto.inAccMem a 88 := by
    obtain ⟨i, ndi, rfl⟩ := mapped a ha
    exact (WireAuto.CpiBufAuto.inAccMem_slot ndi).mono (by
      change 88 ≤ 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat
      omega)
  apply wire.preserve_window frame hi (Nat.le_trans hi valid.1) valid.1
    (fun a ha => CpiInvokeAuto.AccWindow.of_inAccMem (mems a ha))
  intro a ha x hx
  obtain ⟨i, ndi, rfl⟩ := mapped a ha
  have slotI := b.slot_info ndi
  have hdrI := b.slot_hdr_info_of_unchanged ndi (headers i ndi)
  have mi := mems (b.slotPtr i.val) ha
  have ai := CpiInvokeAuto.AccWindow.field_addrs mi
  have point := inside x hx
  have j40 : (b.slotPtr j.val + 40).toNat = (b.slotPtr j.val).toNat + 40 := by
    apply u64_add_toNat_noWrap
    change (b.slotPtr j.val).toNat + 40 < 2 ^ 64
    have := slotJ.2.1
    omega
  have j80 : (b.slotPtr j.val + 80).toNat = (b.slotPtr j.val).toNat + 80 := by
    apply u64_add_toNat_noWrap
    change (b.slotPtr j.val).toNat + 80 < 2 ^ 64
    have := slotJ.2.1
    omega
  have jData : (AccountView.dataPtr (b.slotPtr j.val)).toNat = (b.slotPtr j.val).toNat + 88 := by
    apply dataPtr_toNat_of_lt
    have := slotJ.2.1
    omega
  have loc : (b.slotPtr j.val).toNat ≤ x.toNat ∧
      x.toNat < (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size := by
    simp only [inSlotHeaderOrData, inSpanNat, j40, j80, jData] at point
    rcases point with h | h | h
    all_goals omega
  have dataBound : (AccountView.dataPtr (b.slotPtr i.val)).toNat +
      (s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by
    rw [hdrI.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
      have := slotI.2.1
      omega), ai.2.2.2]
    exact slotI.2.1
  right
  by_cases eq : i = j
  · subst i
    have notOwned := wire.not_owned_of_accOwner hi (CpiInvokeAuto.AccWindow.of_inAccMem mi)
      programWindow notOwned
    refine ⟨?_, Or.inl ⟨notOwned, direct⟩⟩
    rw [ai.1]
    simp only [inSlotHeaderOrData, inSpanNat, j40, j80, jData] at point
    rcases point with h | h | h
    all_goals omega
  · have separate := TxCommitFrame.slotDisjoint (b := b) eq ndi nd
    rcases separate with before | after
    · exact CpiInvokeAuto.AccWindow.disjoint_above mi dataBound (by
        rw [ai.2.2.2]
        change (b.slotPtr i.val).toNat + 88 +
          (s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat +
            MAX_PERMITTED_DATA_INCREASE.toNat ≤ x.toNat
        rw [hdrI.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
          have := slotI.2.1
          omega)]
        exact Nat.le_trans before loc.1) (cpiModeOf u (call.inv u))
    · exact CpiInvokeAuto.AccWindow.disjoint_below mi (by
        change x.toNat < (b.slotPtr i.val).toNat
        have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        omega) dataBound (cpiModeOf u (call.inv u))

/-- Commit reads back the original owner and size for any caller-owned writable CPI slot. -/
private theorem withdraw_noncallee_readback {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List CpiInvokeAuto.MetaEntry} {views : List AccountView} {k : Nat}
    (wire : CpiInvokeAuto.CpiInvokeSpec s u call program data entries views)
    (frame : AccountFrameAuto.StepFrame (CpiInvokeAuto.writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (writable : TxCommitFrame.WritableSlot b j)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin n, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (programWindow : CpiInvokeAuto.AccWindow program)
    (notOwned : accOwner s (b.slotPtr j.val) ≠ accKey s program)
    (direct : cpiModeOf u (call.inv u) = .direct)
    :
    TxCommitFrame.SlotReadback b t j ∧
      AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size) := by
  have nd := writable.1
  have slot := b.slot_info nd
  have hdr := b.slot_hdr_info_of_unchanged nd (headers j nd)
  have mem : WireAuto.CpiBufAuto.inAccMem (b.slotPtr j.val) 88 :=
    (WireAuto.CpiBufAuto.inAccMem_slot nd).mono (by omega)
  have addrs := CpiInvokeAuto.AccWindow.field_addrs mem
  have sizeNat : (UInt64.ofNat (b.acct j).data.size).toNat = (b.acct j).data.size :=
    UInt64.toNat_ofNat_of_lt' (by
      change (b.acct j).data.size < 2 ^ 64
      have := slot.2.1
      omega)
  have ownedFrame {p len : Ptr} (valid : SpanValid p len)
      (inside : ∀ x, inSpan p len x →
        inSlotHeaderOrData (b.slotPtr j.val) (b.acct j).data.size x) :
      AccMemUnchanged s t p len := withdraw_noncallee_span b j wire frame hi nd headers mapped
    programWindow notOwned direct valid inside
  have ownerNat : (b.slotPtr j.val + 40).toNat = (b.slotPtr j.val).toNat + 40 := addrs.2.1
  have lengthNat : (b.slotPtr j.val + 80).toNat = (b.slotPtr j.val).toNat + 80 := by
    simpa only [u64_add_assoc, show ABI.accLamportsOffset + 8 = 80 from rfl] using addrs.2.2.1
  have ownerSpan : SpanValid (b.slotPtr j.val + 40) 32 := by
    unfold SpanValid
    rw [ownerNat]
    constructor
    · exact Nat.le_trans mem.1 (Nat.le_add_right _ _)
    · change (b.slotPtr j.val).toNat + 40 + 32 < 2 ^ 64
      have := slot.2.1
      omega
  have lengthSpan : SpanValid (b.slotPtr j.val + 80) 8 := by
    unfold SpanValid
    rw [lengthNat]
    constructor
    · exact Nat.le_trans mem.1 (Nat.le_add_right _ _)
    · change (b.slotPtr j.val).toNat + 80 + 8 < 2 ^ 64
      have := slot.2.1
      omega
  have ownerFrame := ownedFrame ownerSpan (fun _ hx => Or.inl hx)
  have lengthFrame := ownedFrame lengthSpan (fun _ hx => Or.inr (Or.inl hx))
  have dataFrame := ownedFrame (b.slot_spanValid nd).1 (by
    intro x hx
    right
    right
    change (b.dataPtr j.val).toNat ≤ x.toNat ∧
      x.toNat < (b.dataPtr j.val).toNat + (b.acct j).data.size
    simpa only [inSpan, sizeNat] using hx)
  refine ⟨TxCommitFrame.readback_of_fields writable ?_ ?_, dataFrame⟩
  · have eq := (ownerFrame.readPubkey ownerSpan (off := 0) (by decide)).symm
    simp only [u64_add_0] at eq
    exact eq.trans hdr.2.1
  · have length := (lengthFrame.readU64 lengthSpan (off := 0) (by decide)).symm
    simp only [u64_add_0] at length
    change t.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) =
      s.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) at length
    rw [length, hdr.2.2.1, sizeNat]


private theorem withdraw_info_member (s : SvmState) (p : Ptr) (views : List AccountView)
    {a : AccountView} (member : a ∈ views) :
    ∃ q, expectedCpiInfo s q a ∈ expectedCpiInfosList s p views := by
  induction views generalizing p with
  | nil => exact (List.not_mem_nil member).elim
  | cons v vs ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨p, List.mem_cons_self⟩
    · obtain ⟨q, found⟩ := ih (p + 56) tail
      exact ⟨q, List.mem_cons_of_mem _ found⟩

private theorem withdraw_readonly_readback {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) (j : Fin 10)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program data entries views)
    (signed : SignedCpiCallSpec call u t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (writable : TxCommitFrame.WritableSlot b j)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin 10, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (readonly : ∀ p, expectedCpiInfo s p (b.slotPtr j.val) ∈ (call.inv u).infos →
      cpiMetaAllowsWrite u.mem (call.inv u) (expectedCpiInfo s p (b.slotPtr j.val)) ≠ true) :
    TxCommitFrame.SlotReadback b t j ∧
      AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size) := by
  let dirty := ((List.finRange 10).filter (fun i => decide (i ≠ j))).map Fin.val
  have frame := wire.frameSlots signed b (dirty := dirty) hi (by
    intro a ha p wr
    obtain ⟨i, nd, eq⟩ := mapped a ha
    have ne : i ≠ j := by
      intro same
      subst i
      obtain ⟨q, found⟩ := withdraw_info_member s call.infosPtr views ha
      rw [← wire.infos] at found
      rw [eq] at found wr
      exact readonly q found wr
    refine ⟨i, ?_, nd, eq, ?_⟩
    · exact List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ne⟩, rfl⟩
    · rw [eq]
      exact (b.slot_hdr_info_of_unchanged nd (headers i nd)).2.2.1)
  have clean : j.val ∉ dirty := by
    intro member
    obtain ⟨i, member, eq⟩ := List.mem_map.mp member
    exact (of_decide_eq_true (List.mem_filter.mp member).2) (Fin.ext eq)
  obtain ⟨full, bytes⟩ := b.slot_unchanged_of_memStackOr frame writable.1 clean
  have slot := b.slot_info writable.1
  have len : (UInt64.ofNat (88 + (b.acct j).data.size)).toNat = 88 + (b.acct j).data.size :=
    UInt64.toNat_ofNat_of_lt' (by
      change 88 + (b.acct j).data.size < 2 ^ 64
      have := slot.2.1
      omega)
  have header : AccMemUnchanged b.sPre t (b.slotPtr j.val) 88 := by
    apply (headers j writable.1).trans
    intro x hit
    apply full x
    simp only [inSpan, len]
    exact ⟨hit.1, Nat.lt_of_lt_of_le hit.2 (by
      change (b.slotPtr j.val).toNat + 88 ≤ (b.slotPtr j.val).toNat + (88 + (b.acct j).data.size)
      omega)⟩
  exact ⟨(TxCommitFrame.readback_of_header writable header).1, bytes⟩

private theorem withdraw_slot_effects {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) (j : Fin 10)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List MetaEntry} {views : List AccountView} {k : Nat}
    (wire : CpiInvokeSpec s u call program data entries views)
    (signed : SignedCpiCallSpec call u t)
    (frame : AccountFrameAuto.StepFrame (writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (writable : TxCommitFrame.WritableSlot b j)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin 10, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (programWindow : AccWindow program)
    (direct : cpiModeOf u (call.inv u) = .direct)
    (facts : WithdrawCpiFrame b pool call s u t) :
    (TxCommitFrame.SlotReadback b t j ∧
      AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size)) ∨
      ((b.acct j).owner ≠ progId ∧ ¬ InsRecBound progId pool (commitTx c metas signers t) (b.key j)) := by
  by_cases owned : (b.acct j).owner = progId
  · exact Or.inl (facts.1 j writable owned)
  by_cases foreign : accOwner s (b.slotPtr j.val) ≠ accKey s program
  · exact Or.inl (withdraw_noncallee_readback b j wire frame hi writable headers mapped
      programWindow foreign direct)
  by_cases allowed : ∃ p, expectedCpiInfo s p (b.slotPtr j.val) ∈ (call.inv u).infos ∧
      cpiMetaAllowsWrite u.mem (call.inv u) (expectedCpiInfo s p (b.slotPtr j.val)) = true
  · obtain ⟨p, member, wr⟩ := allowed
    have mem : inAccMem (b.slotPtr j.val) 88 :=
      (WireAuto.CpiBufAuto.inAccMem_slot writable.1).mono (by omega)
    have calleeOwned := wire.owned_of_accOwner hi (AccWindow.of_inAccMem mem)
      programWindow (Classical.not_not.mp foreign)
    exact Or.inr ⟨owned, facts.2 j _ writable.1 member wr calleeOwned rfl rfl rfl
      (b.slot_hdr_info_of_unchanged writable.1 (headers j writable.1)).2.2.1 owned⟩
  · exact Or.inl (withdraw_readonly_readback b j wire signed hi writable headers mapped
      (fun p member wr => allowed ⟨p, member, wr⟩))

private theorem withdraw_receipt_frame {progId pool k : Pubkey} {c post : Chain}
    (present : ∀ a, c.accts k = some a →
      ∃ b, post.accts k = some b ∧ b.owner = a.owner ∧ b.data = a.data)
    (absent : c.accts k = none → ∀ b, post.accts k = some b → b.data.size = 0) :
    InsRecBound progId pool post k ↔ InsRecBound progId pool c k := by
  constructor
  · rintro ⟨b, hb, bo, bs, bm, bv⟩
    cases old : c.accts k with
    | none =>
      have zero := absent old b hb
      change b.data.size = 136 at bs
      omega
    | some a =>
      obtain ⟨d, hd, owner, data⟩ := present a old
      have eq := Option.some.inj (hb.symm.trans hd)
      subst d
      exact ⟨a, old, owner ▸ bo, data ▸ bs, data ▸ bm, data ▸ bv⟩
  · rintro ⟨a, ha, ao, az, am, av⟩
    obtain ⟨b, hb, bo, bd⟩ := present a ha
    exact ⟨b, hb, bo.trans ao, bd ▸ az, bd ▸ am, bd ▸ av⟩

private theorem withdraw_other_accounts {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) {s t : SvmState}
    (nd : ∀ i, b.nonDup i = true)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (before : AgaveAuto.AccountFrame c (commitTx c metas signers s)
      (fun k => k = b.key 0 ∨ k = b.key 1))
    (outside : AgaveAuto.AccountFrame c (commitTx c metas signers t)
      (fun k => ∃ i : Fin 10, k = b.key i))
    (slots : ∀ j, TxCommitFrame.WritableSlot b j →
      (TxCommitFrame.SlotReadback b t j ∧
        AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size)) ∨
        ((b.acct j).owner ≠ progId ∧
          ¬ InsRecBound progId pool (commitTx c metas signers t) (b.key j))) :
    (∀ k, k ≠ b.key 0 → k ≠ b.key 1 →
      (InsRecBound progId pool (commitTx c metas signers t) k ↔ InsRecBound progId pool c k)) ∧
    (∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → c.accts k = some a → a.owner = progId →
      ∃ a', (commitTx c metas signers t).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) := by
  have perKey (k : Pubkey) (notPool : k ≠ b.key 0) (notRec : k ≠ b.key 1) :
      (InsRecBound progId pool (commitTx c metas signers t) k ↔ InsRecBound progId pool c k) ∧
      (∀ a, c.accts k = some a → a.owner = progId →
        ∃ a', (commitTx c metas signers t).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) := by
    by_cases writable : metaIsWritable metas k = true
    · by_cases parsed : ∃ j : Fin 10, k = b.key j
      · obtain ⟨j, rfl⟩ := parsed
        rcases slots j ⟨nd j, writable⟩ with ⟨post, bytes⟩ | ⟨foreign, noReceipt⟩
        · have pre := (TxCommitFrame.readback_of_header ⟨nd j, writable⟩ (headers j (nd j))).1
          have sizeNat : (UInt64.ofNat (b.acct j).data.size).toNat = (b.acct j).data.size :=
            UInt64.toNat_ofNat_of_lt' (by
              change (b.acct j).data.size < 2 ^ 64
              have := (b.slot_info (nd j)).2.1
              omega)
          have sameData : ((commitTx c metas signers t).acctOrEmpty (b.key j)).data =
              ((commitTx c metas signers s).acctOrEmpty (b.key j)).data := by
            rw [post.data_eq, pre.data_eq]
            apply byteArray_ext_of_read_eq (by rw [readByteArray_size, readByteArray_size])
            intro off fit
            rw [readByteArray_size] at fit
            rw [byteArrayRead_readByteArray _ _ _ _ fit, byteArrayRead_readByteArray _ _ _ _ fit]
            apply (bytes _ ?_).symm
            have off64 := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans fit (by
              change (b.acct j).data.size < 2 ^ 64
              have := (b.slot_info (nd j)).2.1
              omega))
            rw [inSpan, sizeNat, u64_add_toNat_noWrap (by
              rw [off64]
              have := post.span_valid.2
              omega), off64]
            omega
          have present (a : ChainAcct) (old : c.accts (b.key j) = some a) :
              ∃ a', (commitTx c metas signers t).accts (b.key j) = some a' ∧
                a'.owner = a.owner ∧ a'.data = a.data := by
            obtain ⟨mid, lookup, owner, data, _⟩ := before.present _ a
              (fun hit => hit.elim notPool notRec) old
            have eq := Option.some.inj (pre.lookup.symm.trans lookup)
            exact ⟨_, post.lookup, post.owner_eq.trans (pre.owner_eq.symm.trans (eq ▸ owner)),
              sameData.trans (eq ▸ data)⟩
          have absent (old : c.accts (b.key j) = none) (a' : ChainAcct)
              (lookup : (commitTx c metas signers t).accts (b.key j) = some a') : a'.data.size = 0 := by
            have eq := Option.some.inj (post.lookup.symm.trans lookup)
            have zero := (before.absent _ (fun hit => hit.elim notPool notRec) old _ pre.lookup).2
            rw [← eq, sameData]
            exact zero
          exact ⟨withdraw_receipt_frame present absent, fun a old _ => present a old⟩
        · have noOld : ¬ InsRecBound progId pool c (b.key j) := by
            rintro ⟨a, old, owner, _⟩
            have eq : (b.acct j).owner = a.owner := by
              change (c.acctOrEmpty (b.key j)).owner = a.owner
              rw [AgaveAuto.acctOrEmpty_eq_of_lookup old]
            exact foreign (eq.trans owner)
          refine ⟨iff_of_false noReceipt noOld, ?_⟩
          intro a old owner
          have eq : (b.acct j).owner = a.owner := by
            change (c.acctOrEmpty (b.key j)).owner = a.owner
            rw [AgaveAuto.acctOrEmpty_eq_of_lookup old]
          exact (foreign (eq.trans owner)).elim
      · have present (a : ChainAcct) (old : c.accts k = some a) := outside.present k a parsed old
        exact ⟨withdraw_receipt_frame
          (fun a old => by
            obtain ⟨a', lookup, owner, data, _⟩ := present a old
            exact ⟨a', lookup, owner, data⟩)
          (fun old a' lookup => (outside.absent k parsed old a' lookup).2),
          fun a old _ => by
            obtain ⟨a', lookup, owner, data, _⟩ := present a old
            exact ⟨a', lookup, owner, data⟩⟩
    · have same := commitTx_readOnly_eq c metas signers t (Bool.eq_false_iff.mpr writable)
      refine ⟨?_, fun a old _ => ⟨a, same.trans old, rfl, rfl⟩⟩
      change (∃ a, (commitTx c metas signers t).accts k = some a ∧ _) ↔ _
      simp only [same]
      rfl
  exact ⟨fun k hp hr => (perKey k hp hr).1, fun k a hp hr old owner => (perKey k hp hr).2 a old owner⟩

private theorem withdraw_commit_mem (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    {s t : SvmState} (mem : s.mem = t.mem) : commitTx c metas signers s = commitTx c metas signers t := by
  have read (key : Pubkey) (p : Ptr) (exec : Bool) :
      readChainAcctFromSlot s key p exec = readChainAcctFromSlot t key p exec := by
    cases s
    cases t
    dsimp only at mem
    cases mem
    rfl
  have go (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec) (acc : Pubkey → Option ChainAcct) :
      commitAcctsGo metas (txAccSpecs c metas signers) s idx ms ss acc =
        commitAcctsGo metas (txAccSpecs c metas signers) t idx ms ss acc := by
    induction ms generalizing idx ss acc with
    | nil => rfl
    | cons m ms ih =>
      cases ss with
      | nil => rfl
      | cons spec ss =>
        simp only [commitAcctsGo, read]
        exact ih _ _ _
  simp only [commitTx, go]


private theorem withdraw_cpi_decode {s t : SvmState}
    {program dex market owner token mint vault tokenProgram : AccountView}
    {accs amount mk cd dl : UInt64} {bump op : UInt8} {tag : UInt64}
    (room : MathSpecs.StackRoom s 736) (nz : (736 : UInt64) < s.stackSp)
    (mems : ∀ a ∈ [dex, market, owner, token, mint, vault, tokenProgram], inAccMem a 88)
    (mkMem : inAccMem mk 32) (cdMem : inAccMem cd 8) (dlMem : inAccMem dl 8)
    (table : s.readU64 (accs + 0) = dex ∧ s.readU64 (accs + 8) = market ∧
      s.readU64 (accs + 16) = owner ∧ s.readU64 (accs + 24) = token ∧
      s.readU64 (accs + 32) = mint ∧ s.readU64 (accs + 40) = vault ∧
      s.readU64 (accs + 48) = tokenProgram)
    (run : cpiWithdrawInsurance program accs amount mk cd dl bump op tag s = .ok () t) :
    let buf := s.stackSp - 736
    let entries := withdrawEntries dex market owner token mint vault tokenProgram
    let views := [dex, market, owner, token, mint, vault, tokenProgram]
    let L := metasFirstLayout buf entries views (buf + 560 + 80) 1
    ∃ u, CpiInvokeSpec s u L.call program ⟨buf + 544, 9⟩ entries views ∧
      SignedCpiCallSpec L.call u t ∧
      CpiScratchFrame buf s.stackSp s u ∧ CpiStaging.CfgKept s u ∧
      u.mem (L.call.inv u).dataPtr = op ∧
      AccountFrameAuto.StepFrame (writableByte L.call u) s.stackSp.toNat s t := by
  intro buf entries views L
  have bg : CpiScratchBudget s 736 buf := CpiScratchBudget.of_room room nz
  have fit : L.Fits buf s.stackSp := bg.fits_metasFirst
    (by decide : 40 + 16 * 7 + 56 * 7 ≤ (736 : UInt64).toNat)
    (by
      change 7 ≤ 255
      decide) (by
      change 7 ≤ 255
      decide)
  obtain ⟨s2, sM, sI, sX, hOp, hM, hI, hX, _, scX, cfgX, metasR, infosR, hdrR, bytesR, _⟩ :=
    marshal_stage (percProg := program) (op := op) (amount := amount) bg mems
  obtain ⟨u, hS⟩ := seeds_ok (buf + 560) mk cd dl bump tag sX
  have bn : buf.toNat + 736 = s.stackSp.toNat := by
    have h := bg.bNat
    change buf.toNat = s.stackSp.toNat - 736 at h
    have := room.1
    omega
  have hB : (buf + 560).toNat + 176 ≤ STACK_MEM_HI.toNat := by svm_frame_arith
  obtain ⟨scT, cfgS, fr, _⟩ := poolSeedGroup (bg.off_ne_zero (k := 560) (by decide)) hB mkMem cdMem
    ⟨by have := dlMem.1
        omega, dlMem.2⟩ hS
  have scratch : CpiScratchFrame buf s.stackSp s u :=
    scT (by svm_frame_arith) (by svm_frame_arith) scX
  have cfg := cfgS.trans cfgX
  have metasS : MetasReady u (buf + 40) L.entries := metasR.preserve (W := inSpanNat (buf + 560) 176) fr
    fun x (hx : inSpanNat (buf + 40) (16 * 7) x) => by
      unfold inSpanNat at hx ⊢
      svm_frame_arith
  have infosS : InfosReady s u (buf + 152) L.views := infosR.preserve (W := inSpanNat (buf + 560) 176) fr
    fun x (hx : inSpanNat (buf + 152) (56 * 7) x) => by
      unfold inSpanNat at hx ⊢
      svm_frame_arith
  have hdrS := hdrR.preserve (W := inSpanNat (buf + 560) 176) fr fun x hx => by
    unfold inSpanNat at hx ⊢
    svm_frame_arith
  have hlen : ([op] ++ u64ToLeBytes amount).length = 9 := by simp [u64ToLeBytes]
  have bytes := bytesR.preserve (W := inSpanNat (buf + 560) 176) fr fun x hx => by
    unfold inSpanNat at hx ⊢
    rw [hlen] at hx
    svm_frame_arith
  have wire : CpiInvokeSpec s u L.call program ⟨buf + 544, 9⟩ L.entries L.views :=
    CpiInvokeSpec.of_slices scratch metasS infosS hdrS
  unfold cpiWithdrawInsurance at run
  rw [bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq,
    bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq,
    table.1, table.2.1, table.2.2.1, table.2.2.2.1, table.2.2.2.2.1,
    table.2.2.2.2.2.1, table.2.2.2.2.2.2] at run
  have alloc : stackAlloc 736 s = .ok buf { s with stackSp := buf } := rfl
  obtain ⟨_, _, allocRun, run⟩ := (bind_ok_iff ..).mp run
  rw [alloc] at allocRun
  cases allocRun
  have grouped : (do
      (storeU8 (buf + 544) 0 op >>= fun _ => storeU64 (buf + 544) 1 amount)
      writeMetasList L.metasPtr L.entries
      writeInfosList L.infosPtr L.views
      CPI.writeInstruction buf program.keyPtr L.metasPtr (UInt64.ofNat L.entries.length) (buf + 544) 9
      writeInsPoolPdaSeedsD (buf + 560) mk cd dl bump tag
      let rc ← sysInvokeSignedC buf (buf + 152) 7 (buf + 560 + 80) 1
      SolanaM.require (rc == 0) rc) { s with stackSp := buf } = .ok () t := by
    simpa only [L, entries, views, metasFirstLayout, withdrawEntries, writeMetasList,
      writeInfosList, bind_assoc, pure_bind, u64_add_assoc, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceMul, UInt64.reduceOfNat, UInt64.reduceAdd] using run
  obtain ⟨_, _, before, grouped⟩ := (bind_ok_iff ..).mp grouped
  rw [hOp] at before
  cases before
  obtain ⟨_, _, before, grouped⟩ := (bind_ok_iff ..).mp grouped
  change writeMetasList L.metasPtr L.entries s2 = .ok () sM at hM
  rw [hM] at before
  cases before
  obtain ⟨_, _, before, grouped⟩ := (bind_ok_iff ..).mp grouped
  change writeInfosList L.infosPtr L.views sM = .ok () sI at hI
  rw [hI] at before
  cases before
  obtain ⟨_, _, before, checked⟩ := (bind_ok_iff ..).mp grouped
  change CPI.writeInstruction buf program.keyPtr L.metasPtr
    (UInt64.ofNat L.entries.length) (buf + 544) 9 sI = .ok () sX at hX
  rw [hX] at before
  cases before
  obtain ⟨_, _, before, checked⟩ := (bind_ok_iff ..).mp checked
  rw [hS] at before
  cases before
  have signed : SignedCpiCallSpec L.call u t := signedCall_of_checked (err := id) checked
  have payload := wire.bytes_of_ready_len (n := 9) bytes (by simp [u64ToLeBytes])
  change u.mem (L.call.inv u).dataPtr :: _ = op :: _ at payload
  have byte := (List.cons.inj payload).1
  have low : buf.toNat ≤ s.stackSp.toNat := by
    have := bg.bNat
    omega
  have frame : AccountFrameAuto.StepFrame (writableByte L.call u) s.stackSp.toNat s t :=
    ⟨fun x out => (signed.frame.mem x fun h => out (h.imp
      (fun h => Nat.lt_of_lt_of_le (scratch.sp ▸ h) low) id)).trans
        (wire.above x (Nat.le_of_not_gt fun h => out (.inl h))),
      ⟨by omega, Nat.le_trans signed.frame.stack.2 (scratch.sp ▸ low)⟩,
      signed.frame.slotEq.trans scratch.slot⟩
  exact ⟨u, wire, signed, scratch, cfg, byte, frame⟩


private def WithdrawSuffix (a : InsLiquidityAccounts) (kind : UInt8) (payout : UInt64) : SolanaM Unit := do
  if payout > 0 then
    SolanaM.require (← AccountView.isWritable a.dex) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable a.market) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable a.token) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable a.vault) Err.invalidAccountData
    LeanSVM.Token2022.checkTokenOr2022ProgWithErr a.tokenProgram PErr.invalidTokenProg
    let accs ← stackAlloc 56
    storeU64 accs 0 a.dex
    storeU64 accs 8 a.market
    storeU64 accs 16 a.pool
    storeU64 accs 24 a.token
    storeU64 accs 32 a.mint
    storeU64 accs 40 a.vault
    storeU64 accs 48 a.tokenProgram
    let bump ← loadU8 a.pool.dataPtr InsPoolOff.bump
    cpiWithdrawInsurance a.core accs payout a.market.keyPtr (a.pool.dataPtr + InsPoolOff.cooldownSlots)
      (a.pool.dataPtr + InsPoolOff.withdrawDelaySlots) bump (poolWithdrawOp kind) (poolTag kind)

private theorem withdraw_suffix_effect {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10)
    {a : InsLiquidityAccounts} {s t : SvmState} {kind : UInt8} {payout : UInt64}
    (nd : ∀ i, b.nonDup i = true)
    (epool : a.pool = b.slotPtr 0) (_erec : a.receipt = b.slotPtr 1)
    (edex : a.dex = b.slotPtr 3) (emarket : a.market = b.slotPtr 4)
    (etoken : a.token = b.slotPtr 5) (emint : a.mint = b.slotPtr 6)
    (evault : a.vault = b.slotPtr 7) (etokProg : a.tokenProgram = b.slotPtr 8)
    (ecore : a.core = b.slotPtr 9)
    (room : MathSpecs.StackRoom s 849) (env : CpiAgaveStrict progId s.cpiHandler)
    (unlinked : s.linkedCalleeProgs = [])
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (before : AgaveAuto.AccountFrame c (commitTx c metas signers s)
      (fun k => k = b.key 0 ∨ k = b.key 1))
    (outside : MemStackOr b.sPre s (b.inDirtyDataSlots [0, 1]))
    (wp : TxCommitFrame.WritableSlot b 0) (wr : TxCommitFrame.WritableSlot b 1)
    (poolOwner : (b.acct 0).owner = progId) (recOwner : (b.acct 1).owner = progId)
    (poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size)
    (recSize : InsRecOff.size.toNat ≤ (b.acct 1).data.size)
    (run : WithdrawSuffix a kind payout s = .ok () t) :
    WithdrawReadback b s t ∧ TxCommitFrame.SlotReadback b t 0 ∧ TxCommitFrame.SlotReadback b t 1 ∧
      AccMemUnchanged s t (b.dataPtr 0) (UInt64.ofNat (b.acct 0).data.size) ∧
      (∀ k, k ≠ b.key 0 → k ≠ b.key 1 →
        (InsRecBound progId pool (commitTx c metas signers t) k ↔ InsRecBound progId pool c k)) ∧
      (∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → c.accts k = some a → a.owner = progId →
        ∃ a', (commitTx c metas signers t).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) := by
  unfold WithdrawSuffix at run
  split at run
  · svm_symexec run using [@LeanSVM.Token2022.checkTokenOr2022ProgWithErr]
    have writtenRoom : MathSpecs.StackRoom s₈ 737 := by
      have := room.1
      exact ⟨by have := hstack.1
                omega, Nat.le_trans hstack.2 room.2⟩
    have tableFrame : MemStackOr s s₈ (fun _ => False) := by svm_pres_close
    have tableClean {p len : Ptr} (span : SpanValid p len) : AccMemUnchanged s s₈ p len :=
      tableFrame.accMemUnchanged span (fun _ _ hit => hit)
    have header8 (i : Fin 10) (canon : b.nonDup i = true) :
        AccMemUnchanged b.sPre s₈ (b.slotPtr i.val) 88 := by
      apply (headers i canon).trans
      apply tableClean
      have := b.slot_info canon
      exact ⟨by have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
                omega, by change (b.slotPtr i.val).toNat + 88 < 2 ^ 64
                          omega⟩
    have mapped : ∀ v ∈ [a.dex, a.market, a.pool, a.token, a.mint, a.vault, a.tokenProgram],
        ∃ i : Fin 10, b.nonDup i = true ∧ v = b.slotPtr i.val := by
      intro v member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨3, nd 3, edex⟩
      · exact ⟨4, nd 4, emarket⟩
      · exact ⟨0, nd 0, epool⟩
      · exact ⟨5, nd 5, etoken⟩
      · exact ⟨6, nd 6, emint⟩
      · exact ⟨7, nd 7, evault⟩
      · exact ⟨8, nd 8, etokProg⟩
    have mems v (member : v ∈ [a.dex, a.market, a.pool, a.token, a.mint, a.vault, a.tokenProgram]) :
        inAccMem v 88 := by
      obtain ⟨i, canon, rfl⟩ := mapped v member
      exact (WireAuto.CpiBufAuto.inAccMem_slot canon).mono (by omega)
    have poolMem : SpanValid a.pool.dataPtr InsPoolOff.size := by
      rw [epool]
      have slot := FrameAuto.slot_data_span (b := b) (i := 0) (w := InsPoolOff.size) (nd 0)
        (Nat.le_trans poolSize (Nat.le_add_right _ _))
      exact FrameAuto.slot_spanValid slot (nd 0)
    have mkMem : inAccMem a.market.keyPtr 32 :=
      inAccMem_sub (off := ABI.accKeyOffset) (mems a.market (by simp)) (by decide)
    have cdMem : inAccMem (a.pool.dataPtr + InsPoolOff.cooldownSlots) 8 :=
      inAccMem_sub poolMem (by decide)
    have dlMem : inAccMem (a.pool.dataPtr + InsPoolOff.withdrawDelaySlots) 8 :=
      inAccMem_sub poolMem (by decide)
    have table : s₈.readU64 (accs + 0) = a.dex ∧ s₈.readU64 (accs + 8) = a.market ∧
        s₈.readU64 (accs + 16) = a.pool ∧ s₈.readU64 (accs + 24) = a.token ∧
        s₈.readU64 (accs + 32) = a.mint ∧ s₈.readU64 (accs + 40) = a.vault ∧
        s₈.readU64 (accs + 48) = a.tokenProgram := by
      exact ⟨by svm_pres_close, by svm_pres_close, by svm_pres_close, by svm_pres_close,
        by svm_pres_close, by svm_pres_close, by svm_pres_close⟩
    obtain ⟨u, wire, signed, _, cfg, op, frame⟩ := withdraw_cpi_decode
      (writtenRoom.mono (by decide)) (UInt64.lt_iff_toNat_lt.mpr (by
        have := writtenRoom.1
        change 736 < s₈.stackSp.toNat
        omega)) mems mkMem cdMem dlMem table run
    let L := metasFirstLayout (s₈.stackSp - 736)
      (withdrawEntries a.dex a.market a.pool a.token a.mint a.vault a.tokenProgram)
      [a.dex, a.market, a.pool, a.token, a.mint, a.vault, a.tokenProgram]
      (s₈.stackSp - 736 + 560 + 80) 1
    have linked : s₈.linkedCalleeProgs = [] := by
      rw [hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
      exact unlinked
    have handler : s₈.cpiHandler = s.cpiHandler := by svm_pres_close
    have opcode : u.mem (L.call.inv u).dataPtr = 9 ∨ u.mem (L.call.inv u).dataPtr = 25 := by
      rw [op]
      unfold poolWithdrawOp
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    have direct : cpiModeOf u (L.call.inv u) = .direct := by
      simp only [cpiModeOf, cfg.2.2, linked, List.contains_nil, Bool.false_eq_true, ite_false]
    have programWindow : AccWindow a.core := by
      rw [ecore]
      exact AccWindow.of_inAccMem ((WireAuto.CpiBufAuto.inAccMem_slot (nd 9)).mono (by
        change 88 ≤ 88 + (b.acct 9).data.size + ABI.maxPermittedDataIncrease.toNat
        omega))
    obtain ⟨_, facts⟩ := withdraw_post_cpi_commit (pool := pool) b wire frame writtenRoom.2
      header8 mapped programWindow direct (wire.handler ▸ handler ▸ env) signed wire.dataLen
      opcode wire.infos wp wr poolOwner recOwner poolSize recSize
    obtain ⟨p, pf⟩ := facts.1 0 wp poolOwner
    obtain ⟨r, rf⟩ := facts.1 1 wr recOwner
    have slotClean (j : Fin 10) :
        AccMemUnchanged s s₈ (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size) :=
      tableClean (b.slot_spanValid (nd j)).1
    have totalFrame : MemStackOr b.sPre t
        (fun x => b.inDirtyDataSlots [0, 1] x ∨ b.inDirtySlots (List.range 10) x) := by
      exact outside.trans (tableFrame.stack_then (wire.frameSlots signed b writtenRoom.2 (by
        intro v member _ _
        obtain ⟨i, canon, eq⟩ := mapped v member
        exact ⟨i, List.mem_range.mpr i.isLt, canon, eq, by
          rw [eq]
          exact (b.slot_hdr_info_of_unchanged canon (header8 i canon)).2.2.1⟩)))
    have outsideCommit : AgaveAuto.AccountFrame c (commitTx c metas signers t)
        (fun k => ∃ i : Fin 10, k = b.key i) :=
      AgaveAuto.accountFrame_of_avoid b.hB (pid := progId) rfl totalFrame
      (AgaveAuto.SlotsAvoid.union
        (AgaveAuto.SlotsAvoid.of_dirtyDataSlots (fun i _ => ⟨i, rfl⟩))
        (AgaveAuto.SlotsAvoid.of_dirtySlots (fun i _ => ⟨i, rfl⟩)))
    have slots (j : Fin 10) (writable : TxCommitFrame.WritableSlot b j) :=
      withdraw_slot_effects b j wire signed frame writtenRoom.2 writable
        header8 mapped programWindow direct facts
    have others := withdraw_other_accounts b nd headers before outsideCommit (by
      intro j writable
      rcases slots j writable with ⟨read, bytes⟩ | foreign
      · exact Or.inl ⟨read, (slotClean j).trans bytes⟩
      · exact Or.inr foreign)
    have narrow (j : Fin 10) (len : UInt64) (fit : len.toNat ≤ (b.acct j).data.size) (which : j = 0 ∨ j = 1) :
        AccMemUnchanged s t (b.dataPtr j.val) len := by
      have bytes := if h : j = 0 then h ▸ (slotClean 0).trans pf else
        (show AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size) from by
          have eq : j = 1 := which.resolve_left h
          subst j
          exact (slotClean 1).trans rf)
      intro x hit
      apply bytes x
      have natSize : (UInt64.ofNat (b.acct j).data.size).toNat = (b.acct j).data.size :=
        UInt64.toNat_ofNat_of_lt' (by
          change (b.acct j).data.size < 2 ^ 64
          have := (b.slot_info (nd j)).2.1
          omega)
      exact ⟨hit.1, by
        rw [natSize]
        exact Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left fit _)⟩
    exact ⟨ins_liquidity_commit_readback p r poolSize recSize
        (narrow 0 InsPoolOff.size poolSize (Or.inl rfl))
        (narrow 1 InsRecOff.size recSize (Or.inr rfl)),
      p, r, (slotClean 0).trans pf, others⟩
  · cases run
    have p := (TxCommitFrame.readback_of_header wp (headers 0 (nd 0))).1
    have r := (TxCommitFrame.readback_of_header wr (headers 1 (nd 1))).1
    have facts := withdraw_other_accounts (pool := pool) b nd headers before
      (AgaveAuto.accountFrame_of_avoid b.hB (pid := progId) rfl outside
        (AgaveAuto.SlotsAvoid.of_dirtyDataSlots (fun i _ => ⟨i, rfl⟩)))
      (fun j writable => Or.inl ⟨(TxCommitFrame.readback_of_header writable (headers j (nd j))).1,
        fun _ _ => rfl⟩)
    exact ⟨ins_liquidity_commit_readback p r poolSize recSize (fun _ _ => rfl) (fun _ _ => rfl),
      p, r, (fun _ _ => rfl), facts⟩

open MathSpecs
open LeanSVM.Input
open WireAuto.CpiBufAuto (inAccMem_sub)

private def CfgEq (s t : SvmState) : Prop :=
  t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs

private theorem withdraw_mulDiv_linked (a b d q : UInt64) (s t : SvmState)
    (run : Math.mulDiv64 a b d s = .ok q t) : t.linkedCalleeProgs = s.linkedCalleeProgs := by
  rcases MathSpecs.mulDiv64_state_eq a b d q s t run with rfl | rfl
  all_goals rfl

private theorem withdraw_getClock_linked {s t : SvmState} {slot : UInt64}
    (room : 41 ≤ s.stackSp.toNat) (run : LeanSVM.getClockSlot s = .ok slot t) :
    t.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold LeanSVM.getClockSlot LeanSVM.getClock at run
  svm_symexec run using [sysGetClock]
  all_goals try exact Nat.le_trans (by decide) room
  unfold sysGetClock at hclock
  split at hclock
  · cases hclock
    rw [hs₁]
    rfl
  · split at hclock
    · cases hclock
    · cases hclock
      rw [hs₁]
      rfl

private theorem ins_getClockSlot_eq (r : UInt64) (s s' : SvmState)
    (h : InsuranceModule.getClockSlot s = .ok r s') : LeanSVM.getClockSlot s = .ok r s' := by
  unfold InsuranceModule.getClockSlot at h
  unfold LeanSVM.getClockSlot LeanSVM.getClock
  simpa only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] using h
private theorem ins_clock {β : Type} {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (room : 41 ≤ s.stackSp.toNat) (run : (InsuranceModule.getClockSlot >>= f) s = .ok r t) :
    ∃ u, CfgEq s u ∧ SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 40 ∧
      f s.slot u = .ok r t :=
  let ⟨v, u, hc, hf⟩ := (bind_ok_iff ..).mp run
  let ⟨w, hw, hF, hS, hn⟩ := AgaveAuto.step_getClockSlot room
    ((bind_ok_iff ..).mpr ⟨v, u, ins_getClockSlot_eq v s u hc, hf⟩)
  ⟨w, ⟨SvmMetaPres.getClockSlot.cpiHandler hw, withdraw_getClock_linked room hw⟩, hF, hS, hn⟩
private theorem exitCapOfRun {β : Type} {rData : Ptr} {delay burn : UInt64} {f : UInt64 → SolanaM β} {r : β}
    {s t : SvmState} (room : StackRoom s 49) (run : (exitCapLimit rData delay burn >>= f) s = .ok r t) :
    ∃ c u, SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 48 ∧ CfgEq s u ∧
      (delay = 0 → c = 0xFFFFFFFFFFFFFFFF) ∧ (inAccMem rData InsRecOff.size.toNat → 0 < delay.toNat →
        0 < (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat ∧
        burn.toNat ≤ (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat ∧
        (s.readU64 (rData + InsRecOff.withdrawUnlockSlot)).toNat ≤ s.slot.toNat ∧
        c.toNat = MathSpecs.floorMulDiv burn.toNat (s.readU64 (rData + InsRecOff.exitCapPayout)).toNat
          (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat) ∧ f c u = .ok r t := by
  unfold exitCapLimit at run
  svm_symexec +split run using [ins_clock]
  · refine ⟨_, _, hframe, hstack,
    ⟨(mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv).2.2.2.2.2.2.2.trans hgetClockSlot.1,
      (withdraw_mulDiv_linked _ _ _ _ _ _ hmulDiv).trans hgetClockSlot.2⟩,
      fun h0 => absurd (h0 ▸ hc) (by decide), fun (hv : SpanValid rData InsRecOff.size) _ =>
      ⟨hmulDiv_1, UInt64.le_iff_toNat_le.mp hreq_1, UInt64.le_iff_toNat_le.mp hreq_2, ?_⟩, run⟩
    rwa [show s₁.readU64 (rData + InsRecOff.exitCapPayout) = s.readU64 _ by svm_frame_close] at hmulDiv_2
  · exact ⟨_, _, .refl _ _, .refl _ _, ⟨rfl, rfl⟩, fun _ => rfl,
      fun _ hGt => absurd ((UInt64.lt_iff_toNat_lt (a := 0)).mpr hGt) hc, run⟩
private theorem readLiveCash {β : Type} {c : Bool} {m off : Ptr} {f : UInt64 → SolanaM β}
    {r : β} {s s' : SvmState}
    (h : (if c = true then loadU64 m off >>= f else pure 0 >>= f) s = .ok r s') :
    f (if c = true then s.readU64 (m + off) else 0) s = .ok r s' := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at h ⊢
    exact h
  · simp only [↓reduceIte] at h ⊢
    exact SvmPeel.bind_loadU64_ok h
private theorem withdrawCooldown {s s' : SvmState} {rData : Ptr} {cd : UInt64} {f : SolanaM Unit}
    (room : 41 ≤ s.stackSp.toNat) (h : (do
      if cd > 0 then
        let curSlot ← InsuranceModule.getClockSlot
        let depSlot ← loadU64 rData InsRecOff.lastDepositSlot
        let unlockSlot ← checkedAdd64 depSlot cd
        SolanaM.require (curSlot >= unlockSlot) IErr.cooldownActive
      f) s = .ok () s') :
    ∃ u, SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 40 ∧ CfgEq s u ∧
      (0 < cd.toNat → (u.readU64 (rData + InsRecOff.lastDepositSlot)).toNat + cd.toNat ≤ s.slot.toNat) ∧
      f u = .ok () s' := by
  svm_symexec +split h using [ins_clock]
  · exact ⟨s₁, hframe, hstack, hgetClockSlot, fun _ => u64_add_toNat_noWrap hadd ▸ UInt64.le_iff_toNat_le.mp hreq, h⟩
  · exact ⟨s, .refl _ _, .refl _ _, ⟨rfl, rfl⟩, fun hp => absurd ((UInt64.lt_iff_toNat_lt (a := 0)).mpr hp) hc, h⟩

private theorem ins_peek_readonly {input : Ptr} {s t : SvmState} {kind : UInt8}
    (run : InsuranceModule.peekPoolKind input s = .ok kind t) : t = s := by
  unfold InsuranceModule.peekPoolKind at run
  svm_symexec run
  split at run
  · svm_symexec run
    exact hpost
  · cases run
    rfl

private theorem withdraw_ledger_commit {pid tracked : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {instruction : ByteArray}
    (b : TxSlotBundle c metas signers instruction pid 10)
    {initial written final : SvmState} {keys : List Pubkey} {dead : Nat} {burn : UInt64}
    (nd : ∀ i, b.nonDup i = true)
    (initialMem : initial.mem = (serializeTx c metas signers instruction pid).mem)
    (poolOwner : (b.acct 0).owner = pid) (recOwner : (b.acct 1).owner = pid)
    (poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size)
    (recSize : (b.acct 1).data.size = InsRecOff.size.toNat)
    (receiptMagic : initial.readU32 (b.dataPtr 1 + InsRecOff.magic) = MAGIC_INS_RECPT)
    (receiptBinding : readPubkey initial (b.dataPtr 1 + InsRecOff.pool) = b.key 0)
    (burnCovered : burn ≤ initial.readU64 (b.dataPtr 1 + InsRecOff.shares))
    (receiptCovered : initial.readU64 (b.dataPtr 1 + InsRecOff.shares) ≤
      initial.readU64 (b.dataPtr 0 + InsPoolOff.totalShares))
    (totalField : written.readU64 (b.dataPtr 0 + InsPoolOff.totalShares) =
      initial.readU64 (b.dataPtr 0 + InsPoolOff.totalShares) - burn)
    (sharesField : written.readU64 (b.dataPtr 1 + InsRecOff.shares) =
      initial.readU64 (b.dataPtr 1 + InsRecOff.shares) - burn)
    (queueField : written.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares) =
      if initial.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots) > 0 then
        initial.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares) - burn
      else initial.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares))
    (queueCovered : initial.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots) ≠ 0 →
      burn.toNat ≤ (initial.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares)).toNat)
    (delayField : written.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots) =
      initial.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots))
    (magicField : written.readU32 (b.dataPtr 1 + InsRecOff.magic) = MAGIC_INS_RECPT)
    (bindingField : readPubkey written (b.dataPtr 1 + InsRecOff.pool) = b.key 0)
    (poolMagicField : written.readU32 (b.dataPtr 0 + InsPoolOff.magic) = MAGIC_INS_POOL)
    (readback : WithdrawReadback b written final)
    (poolRead : TxCommitFrame.SlotReadback b final 0) (recRead : TxCommitFrame.SlotReadback b final 1)
    (poolFrame : AccMemUnchanged written final (b.dataPtr 0) (UInt64.ofNat (b.acct 0).data.size))
    (identity : ∀ k, k ≠ b.key 0 → k ≠ b.key 1 →
      (InsRecBound pid tracked (commitTx c metas signers final) k ↔ InsRecBound pid tracked c k))
    (owned : ∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → c.accts k = some a → a.owner = pid →
      ∃ a', (commitTx c metas signers final).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (inv : InsShareLedgerInv pid tracked keys dead c) :
    InsShareLedgerInv pid tracked keys dead (commitTx c metas signers final) ∧
      InsWithdrawPending c (commitTx c metas signers final) keys tracked (b.key 0) (b.key 1) burn.toNat := by
  have recFits := Nat.le_of_eq recSize.symm
  have sizeNat (i : Fin 10) : (UInt64.ofNat (b.acct i).data.size).toNat = (b.acct i).data.size :=
    UInt64.toNat_ofNat_of_lt' (by
      change (b.acct i).data.size < 2 ^ 64
      have := (b.slot_info (nd i)).2.1
      omega)
  have read32 (i : Fin 10) (off : UInt64) (fit : off.toNat + 4 ≤ (b.acct i).data.size) :
      initial.readU32 (b.dataPtr i.val + off) = byteArrayReadU32 (b.acct i).data off.toNat := by
    have same : AccMemUnchanged b.sPre initial (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size) :=
      fun x _ => congrFun initialMem.symm x
    have value := same.readU32 (b.slot_spanValid (nd i)).1 (off := off) (by rwa [sizeNat])
    apply value.symm.trans
    simpa only [UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
      TxSlotBundle.slotPtr, TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta]
      using serializeTx_slot_readU32 c metas signers instruction pid b.hB
      (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (nd i)) off.toNat fit
  have read64 (i : Fin 10) (off : UInt64) (fit : off.toNat + 8 ≤ (b.acct i).data.size) :
      initial.readU64 (b.dataPtr i.val + off) = byteArrayReadU64 (b.acct i).data off.toNat := by
    have same : AccMemUnchanged b.sPre initial (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size) :=
      fun x _ => congrFun initialMem.symm x
    have value := same.readU64 (b.slot_spanValid (nd i)).1 (off := off) (by rwa [sizeNat])
    apply value.symm.trans
    simpa only [UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
      TxSlotBundle.slotPtr, TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta]
      using serializeTx_slot_readU64 c metas signers instruction pid b.hB
      (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (nd i)) off.toNat fit
  have readKey (i : Fin 10) (off : UInt64) (fit : off.toNat + 32 ≤ (b.acct i).data.size) :
      readPubkey initial (b.dataPtr i.val + off) = byteArrayReadPubkey (b.acct i).data off.toNat := by
    have same : AccMemUnchanged b.sPre initial (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size) :=
      fun x _ => congrFun initialMem.symm x
    have value := same.readPubkey (b.slot_spanValid (nd i)).1 (off := off) (by rwa [sizeNat])
    apply value.symm.trans
    simpa only [UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
      TxSlotBundle.slotPtr, TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta]
      using serializeTx_slot_readPubkey c metas signers instruction pid b.hB
      (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (nd i)) off.toNat fit
  have magicRead := read32 1 InsRecOff.magic (Nat.le_trans (by decide) recFits)
  have bindingRead := readKey 1 InsRecOff.pool (Nat.le_trans (by decide) recFits)
  have sharesRead := read64 1 InsRecOff.shares (Nat.le_trans (by decide) recFits)
  have pendingRead := read64 1 InsRecOff.pendingWithdrawShares (Nat.le_trans (by decide) recFits)
  have totalRead := read64 0 InsPoolOff.totalShares (Nat.le_trans (by decide) poolSize)
  have delayRead := read64 0 InsPoolOff.withdrawDelaySlots (Nat.le_trans (by decide) poolSize)
  change initial.readU64 (b.dataPtr 1 + InsRecOff.shares) =
    byteArrayReadU64 (b.acct 1).data InsRecOff.shares.toNat at sharesRead
  change initial.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares) =
    byteArrayReadU64 (b.acct 1).data InsRecOff.pendingWithdrawShares.toNat at pendingRead
  change initial.readU64 (b.dataPtr 0 + InsPoolOff.totalShares) =
    byteArrayReadU64 (b.acct 0).data InsPoolOff.totalShares.toNat at totalRead
  change initial.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots) =
    byteArrayReadU64 (b.acct 0).data InsPoolOff.withdrawDelaySlots.toNat at delayRead
  have receiptPresent : ∃ old, c.accts (b.key 1) = some old := by
    cases lookup : c.accts (b.key 1) with
    | some old => exact ⟨old, rfl⟩
    | none =>
      have zero : (b.acct 1).data.size = 0 := by
        change (c.acctOrEmpty (b.key 1)).data.size = 0
        simp [Chain.acctOrEmpty, lookup]
      change (b.acct 1).data.size = 136 at recSize
      omega
  obtain ⟨old, oldLookup⟩ := receiptPresent
  have oldAccount : b.acct 1 = old := AgaveAuto.acctOrEmpty_eq_of_lookup oldLookup
  have oldReceipt : InsRecBound pid (b.key 0) c (b.key 1) :=
    ⟨old, oldLookup, oldAccount ▸ recOwner, oldAccount ▸ recSize,
      oldAccount ▸ (magicRead.symm.trans receiptMagic),
      oldAccount ▸ (bindingRead.symm.trans receiptBinding)⟩
  have covered : burn.toNat ≤ insSharesOf c (b.key 1) := by
    have bound := UInt64.le_iff_toNat_le.mp burnCovered
    rw [sharesRead] at bound
    exact bound
  have totalWritten : (written.readU64 (b.dataPtr 0 + InsPoolOff.totalShares)).toNat =
      insTotalShares c (b.key 0) - burn.toNat := by
    rw [totalField, u64_sub_toNat_noWrap
      (Nat.le_trans (UInt64.le_iff_toNat_le.mp burnCovered) (UInt64.le_iff_toNat_le.mp receiptCovered)),
      totalRead]
    rfl
  have sharesWritten : (written.readU64 (b.dataPtr 1 + InsRecOff.shares)).toNat =
      insSharesOf c (b.key 1) - burn.toNat := by
    rw [sharesField, u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp burnCovered), sharesRead]
    rfl
  have pendingWritten : (written.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares)).toNat =
      if insDelayOf c (b.key 0) = 0 then insPendingOf c (b.key 1)
      else insPendingOf c (b.key 1) - burn.toNat := by
    have delayEq : insDelayOf c (b.key 0) =
        (initial.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots)).toNat := by
      rw [delayRead]
      rfl
    rw [queueField, delayEq]
    by_cases zero : (initial.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots)).toNat = 0
    · have eq : initial.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots) = 0 :=
        UInt64.toNat_inj.mp zero
      simp only [eq, UInt64.lt_irrefl, ite_false, UInt64.reduceToNat, ite_true]
      rw [pendingRead]
      rfl
    · have positive : initial.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots) > 0 :=
        UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero zero)
      rw [ite_eq_left positive, ite_eq_right zero,
        u64_sub_toNat_noWrap (queueCovered (fun eq => zero (eq ▸ rfl))), pendingRead]
      rfl
  have delayWritten : (written.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots)).toNat =
      insDelayOf c (b.key 0) := by
    rw [delayField, delayRead]
    rfl
  have poolPostMagic : byteArrayReadU32 ((commitTx c metas signers final).acctOrEmpty (b.key 0)).data 0 =
      MAGIC_INS_POOL := by
    rw [poolRead.data_eq]
    rw [byteArrayReadU32_readByteArray _ _ _ _
      (Nat.le_trans (by decide : 4 ≤ InsPoolOff.size.toNat) poolSize) (by
      have := poolRead.span_valid.2
      omega)]
    have unchanged := poolFrame.readU32 (b.slot_spanValid (nd 0)).1 (off := InsPoolOff.magic) (by
      rw [sizeNat]
      exact Nat.le_trans (by decide) poolSize)
    exact unchanged.symm.trans poolMagicField
  obtain ⟨totalPost, sharesPost, pendingPost, magicPost, bindingPost, delayPost⟩ := readback
  apply ins_withdraw_ledger_cases (target := b.key 0) (rec := b.key 1)
    (burn := burn.toNat) inv
  · exact poolSize
  · rw [poolRead.data_size_eq]
    exact poolSize
  · intro trackedEq
    obtain ⟨oldPool, lookup, _, size, _⟩ := inv.poolLive
    have account : b.acct 0 = oldPool := by
      change c.acctOrEmpty (b.key 0) = oldPool
      rw [trackedEq, AgaveAuto.acctOrEmpty_eq_of_lookup lookup]
    exact ⟨_, poolRead.lookup, poolRead.owner_eq.trans poolOwner,
      poolRead.data_size_eq.trans (congrArg (fun a => a.data.size) account |>.trans size), poolPostMagic⟩
  · exact recSize
  · exact oldReceipt
  · exact ⟨_, recRead.lookup, recRead.owner_eq.trans recOwner, recRead.data_size_eq.trans recSize,
      magicPost.trans magicField, bindingPost.trans bindingField⟩
  · exact identity
  · exact owned
  · exact covered
  · exact totalPost.trans totalWritten
  · exact sharesPost.trans sharesWritten
  · exact pendingPost.trans pendingWritten
  · intro nonzero
    have delayEq : insDelayOf c (b.key 0) =
        (initial.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots)).toNat := by
      rw [delayRead]
      rfl
    have bound := queueCovered (fun eq => nonzero (by
      rw [delayEq, eq]
      rfl))
    rw [pendingRead] at bound
    exact bound
  · exact delayPost.trans delayWritten


private theorem withdraw_field_readbacks {s cool priced s₃ s₄ s₅ written : SvmState}
    {p r : Ptr} {burn minimum : UInt64}
    (poolSpan : SpanValid p InsPoolOff.size) (recSpan : SpanValid r InsRecOff.size)
    (separate : spansDisjoint p InsPoolOff.size r InsRecOff.size)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (preCool : SymExec.SymFrame (fun _ => False) s cool)
    (prePrice : SymExec.SymFrame (fun _ => False) s priced)
    (storeShares : s₃ = priced.writeU64 (r + InsRecOff.shares)
      (s.readU64 (r + InsRecOff.shares) - burn))
    (storeMinimum : s₄ = s₃.writeU64 (r + InsRecOff.minShares) minimum)
    (storeTotal : s₅ = s₄.writeU64 (p + InsPoolOff.totalShares)
      (s.readU64 (p + InsPoolOff.totalShares) - burn))
    (queueFrame : SymExec.SymFrame (SymExec.WSpan (r + InsRecOff.pendingWithdrawShares) 40) s₅ written)
    (pending : written.readU64 (r + InsRecOff.pendingWithdrawShares) =
      if cool.readU64 (p + InsPoolOff.withdrawDelaySlots) > 0 then
        s₅.readU64 (r + InsRecOff.pendingWithdrawShares) - burn
      else s₅.readU64 (r + InsRecOff.pendingWithdrawShares)) :
    cool.readU64 (p + InsPoolOff.withdrawDelaySlots) = s.readU64 (p + InsPoolOff.withdrawDelaySlots) ∧
      cool.readU64 (r + InsRecOff.pendingWithdrawShares) = s.readU64 (r + InsRecOff.pendingWithdrawShares) ∧
      written.readU64 (p + InsPoolOff.totalShares) = s.readU64 (p + InsPoolOff.totalShares) - burn ∧
      written.readU64 (r + InsRecOff.shares) = s.readU64 (r + InsRecOff.shares) - burn ∧
      written.readU64 (p + InsPoolOff.withdrawDelaySlots) = s.readU64 (p + InsPoolOff.withdrawDelaySlots) ∧
      written.readU32 (r + InsRecOff.magic) = s.readU32 (r + InsRecOff.magic) ∧
      readPubkey written (r + InsRecOff.pool) = readPubkey s (r + InsRecOff.pool) ∧
      written.readU32 (p + InsPoolOff.magic) = s.readU32 (p + InsPoolOff.magic) ∧
      written.readU64 (r + InsRecOff.pendingWithdrawShares) =
        if s.readU64 (p + InsPoolOff.withdrawDelaySlots) > 0 then
          s.readU64 (r + InsRecOff.pendingWithdrawShares) - burn
        else s.readU64 (r + InsRecOff.pendingWithdrawShares) := by
  have oldDelay : cool.readU64 (p + InsPoolOff.withdrawDelaySlots) =
      s.readU64 (p + InsPoolOff.withdrawDelaySlots) := by svm_pres_close
  have oldPending : cool.readU64 (r + InsRecOff.pendingWithdrawShares) =
      s.readU64 (r + InsRecOff.pendingWithdrawShares) := by svm_pres_close
  have beforePending : s₅.readU64 (r + InsRecOff.pendingWithdrawShares) =
      s.readU64 (r + InsRecOff.pendingWithdrawShares) := by svm_pres_close
  refine ⟨oldDelay, oldPending, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · svm_pres_close
  · svm_pres_close
  · svm_pres_close
  · svm_pres_close
  · svm_pres_close
  · svm_pres_close
  · simpa only [oldDelay, beforePending] using pending

private theorem withdraw_instruction_amount {pid : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {instruction : ByteArray}
    {hCpi : VerifyCpiHandler} {initial : SvmState} {a : InsLiquidityAccounts}
    (bounds : AgaveTxBounds c metas signers instruction)
    (initialEq : serializeTxWithCpi c metas signers instruction pid hCpi = initial)
    (admission : InsLiquidityAdmission a ACC_MEM_LO initial) :
    initial.readU64 (a.ix.ptr + 1) = byteArrayReadU64 instruction 1 := by
  subst initial
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers instruction pid hCpi bounds
  have parsedEq := (SvmStep.ok.inj (valid.parseIxOnly_valid.symm.trans admission.parsed.1)).1
  have sliceEq := congrArg (fun r => r.2.2.1) parsedEq
  change _ = a.ix at sliceEq
  have fits := admission.parsed.2.2.1
  rw [← sliceEq] at fits ⊢
  have length : 9 ≤ instruction.size := by
    change 9 ≤ (UInt64.ofNat instruction.size).toNat at fits
    rw [UInt64.toNat_ofNat'] at fits
    exact Nat.le_trans fits (Nat.mod_le _ _)
  change (serializeTx c metas signers instruction pid).readU64
    (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat 1) = _
  exact serializeTx_ix_readU64 bounds (AccMemUnchanged.refl _ _ _) length

private theorem withdraw_bind_accounting {pid tracked : Pubkey} {c post : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {instruction : ByteArray}
    {hCpi : VerifyCpiHandler} {initial : SvmState} {a : InsLiquidityAccounts}
    {keys : List Pubkey} {dead : Nat} (b : TxSlotBundle c metas signers instruction pid 10)
    (bounds : AgaveTxBounds c metas signers instruction)
    (initialEq : serializeTxWithCpi c metas signers instruction pid hCpi = initial)
    (admission : InsLiquidityAdmission a ACC_MEM_LO initial)
    (ledger : InsShareLedgerInv pid tracked keys dead post ∧
      InsWithdrawPending c post keys tracked (b.key 0) (b.key 1)
        (initial.readU64 (a.ix.ptr + 1)).toNat) :
    InsShareLedgerInv pid tracked keys dead post ∧
      let target := ((metas[0]?).map TxAccMeta.key).getD Pubkey.zero
      let receiptKey := ((metas[1]?).map TxAccMeta.key).getD Pubkey.zero
      (metas[0]?).map TxAccMeta.key = some target ∧
        (metas[1]?).map TxAccMeta.key = some receiptKey ∧
        InsWithdrawPending c post keys tracked target receiptKey (byteArrayReadU64 instruction 1).toNat := by
  have targetMeta : (metas[0]?).map TxAccMeta.key = some (b.key 0) := by
    simp only [TxSlotBundle.key, TxSlotBundle.accMeta]
    rw [List.getElem?_eq_getElem (by
      have := b.hLen
      omega)]
    rfl
  have recMeta : (metas[1]?).map TxAccMeta.key = some (b.key 1) := by
    simp only [TxSlotBundle.key, TxSlotBundle.accMeta]
    rw [List.getElem?_eq_getElem (by
      have := b.hLen
      omega)]
    rfl
  refine ⟨ledger.1, ?_⟩
  dsimp only
  rw [targetMeta, recMeta]
  dsimp only [Option.getD]
  have decoded := withdraw_instruction_amount bounds initialEq admission
  exact ⟨rfl, rfl, by simpa only [decoded] using ledger.2⟩

private theorem withdraw_success_preserves {pid tracked : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {instruction : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {t : SvmState}
    (bounds : AgaveTxBounds c metas signers instruction) (env : CpiAgaveStrict pid hCpi)
    (run : InsuranceModule.handleWithdraw ACC_MEM_LO
      (serializeTxWithCpi c metas signers instruction pid hCpi) = .ok () t)
    (inv : InsShareLedgerInv pid tracked keys dead c) :
    InsShareLedgerInv pid tracked keys dead (commitTx c metas signers t) ∧
      let target := ((metas[0]?).map TxAccMeta.key).getD Pubkey.zero
      let receiptKey := ((metas[1]?).map TxAccMeta.key).getD Pubkey.zero
      (metas[0]?).map TxAccMeta.key = some target ∧
        (metas[1]?).map TxAccMeta.key = some receiptKey ∧
        InsWithdrawPending c (commitTx c metas signers t) keys tracked target receiptKey
          (byteArrayReadU64 instruction 1).toNat := by
  generalize initialEq : serializeTxWithCpi c metas signers instruction pid hCpi = initial at run
  have initialMem : initial.mem = (serializeTx c metas signers instruction pid).mem := by
    rw [← initialEq]
    rfl
  have room : MathSpecs.StackRoom initial 1000 := by
    rw [← initialEq]
    exact ⟨by
      change 1000 ≤ STACK_MEM_HI.toNat
      decide, Nat.le_refl _⟩
  have initialEnv : CpiAgaveStrict pid initial.cpiHandler := by
    rw [← initialEq]
    exact env
  have initialLinked : initial.linkedCalleeProgs = [] := by
    rw [← initialEq]
    rfl
  unfold InsuranceModule.handleWithdraw at run
  obtain ⟨kind, u, peek, run⟩ := (bind_ok_iff ..).mp run
  have same := ins_peek_readonly peek
  subst u
  unfold InsuranceModule.handleWithdrawK at run
  svm_symexec run using [InsuranceModule.requireNonDup, checkInsPool]
  replace run := TypedInsuranceSpecs.withdrawMinRead run
  svm_symexec run
  let a : InsLiquidityAccounts :=
    ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId⟩
  have admission : InsLiquidityAdmission a ACC_MEM_LO initial := by
    refine ⟨?_, ?_, hreq_1, hreq_2, hreq_3, hreq_4, hreq_5, hreq_6⟩
    · exact ⟨hparse, UInt64.le_iff_toNat_le.mp hreq.1, UInt64.le_iff_toNat_le.mp hreq.2,
        hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8⟩
    · simp only [a, List.forall_mem_cons]
      exact ⟨hrequireNonDup, hrequireNonDup_1, hrequireNonDup_2, hrequireNonDup_3,
        hrequireNonDup_4, hrequireNonDup_5, hrequireNonDup_6, hrequireNonDup_7,
        hrequireNonDup_8, hrequireNonDup_9, fun _ member => False.elim (List.not_mem_nil member)⟩
  have admissionTx := admission
  rw [← initialEq] at admissionTx
  obtain ⟨b, nd, epool, erec, eowner, edex, emarket, etoken, emint, evault, etokProg, ecore, eprogram⟩ :=
    deposit_bundle bounds admissionTx
  have initialHeader (i : Fin 10) : AccMemUnchanged b.sPre initial (b.slotPtr i.val) 88 :=
    fun x _ => congrFun initialMem.symm x
  have hdr (i : Fin 10) := b.slot_hdr_info_of_unchanged (nd i) (initialHeader i)
  have sizeNat (i : Fin 10) : (UInt64.ofNat (b.acct i).data.size).toNat = (b.acct i).data.size :=
    UInt64.toNat_ofNat_of_lt' (by
      change (b.acct i).data.size < 2 ^ 64
      have := (b.slot_info (nd i)).2.1
      omega)
  have programInitial : readPubkey initial a.program = pid := by
    rw [eprogram, ← initialEq]
    change readPubkey b.sPre b.progIdPtr = pid
    exact serializeTx_progId_eq c metas signers instruction pid bounds
  have poolOwner : (b.acct 0).owner = pid := by
    have owner : accOwner initial a.pool = readPubkey initial a.program := admission.poolOwner
    have head : accOwner initial (b.slotPtr 0) = (b.acct 0).owner := (hdr 0).2.1
    rw [epool, head, programInitial] at owner
    exact owner
  have recOwner : (b.acct 1).owner = pid := by
    have owner : accOwner initial a.receipt = readPubkey initial a.program := hreq_11
    have head : accOwner initial (b.slotPtr 1) = (b.acct 1).owner := (hdr 1).2.1
    rw [erec, head, programInitial] at owner
    exact owner
  have poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size := by
    have bound := UInt64.le_iff_toNat_le.mp admission.poolSize
    have head : initial.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) =
        UInt64.ofNat (b.acct 0).data.size := (hdr 0).2.2.1
    rw [epool, head, sizeNat] at bound
    exact bound
  have recSize : (b.acct 1).data.size = InsRecOff.size.toNat := by
    have length : initial.readU64 (a.receipt + ABI.accDataLenOffset) = InsRecOff.size := hreq_12
    have head : initial.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) =
        UInt64.ofNat (b.acct 1).data.size := (hdr 1).2.2.1
    rw [erec, head] at length
    exact (sizeNat 1).symm.trans (congrArg UInt64.toNat length)
  have recFits := Nat.le_of_eq recSize.symm
  have layout := withdraw_bundle_layout b nd epool erec eowner poolSize recFits
  have epoolData : a.pool.dataPtr = b.dataPtr 0 := congrArg AccountView.dataPtr epool
  have erecData : a.receipt.dataPtr = b.dataPtr 1 := congrArg AccountView.dataPtr erec
  have keyPool : accKey initial a.pool = b.key 0 := by
    rw [epool]
    exact (hdr 0).1
  have writable (i : Fin 10) (flag : initial.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0) :
      TxCommitFrame.WritableSlot b i :=
    ⟨nd i, (b.slot_info (nd i)).2.2.2.2.2.2.2.2.1.mp (by
      change initial.mem _ ≠ 0 at flag
      simpa only [initialMem, TxSlotBundle.sPre] using flag)⟩
  have wp : TxCommitFrame.WritableSlot b 0 := writable 0 (epool ▸ admission.poolWritable)
  have wr : TxCommitFrame.WritableSlot b 1 := writable 1 (erec ▸ admission.receiptWritable)
  obtain ⟨cool, coolFrame, coolStep, coolCfg, _, run⟩ := withdrawCooldown (by
    have := room.1
    omega) run
  svm_symexec run using [exitCapOfRun]
  replace run := readLiveCash run
  svm_symexec run using [commitExitQueue_step]
  have poolSpan : SpanValid pool.dataPtr InsPoolOff.size := layout.poolSpan
  have receiptSpan : SpanValid (AccountView.dataPtr receipt) InsRecOff.size := layout.receiptSpan
  have separate : spansDisjoint pool.dataPtr InsPoolOff.size
      (AccountView.dataPtr receipt) InsRecOff.size := layout.separate
  have effectFrame : MemStackOr initial cool₆ (fun x => inSpan (b.dataPtr 0) InsPoolOff.size x ∨
      inSpan (b.dataPtr 1) InsRecOff.size x) := by
    have frame : MemStackOr initial cool₆ (fun x => inSpan pool.dataPtr InsPoolOff.size x ∨
        inSpan (AccountView.dataPtr receipt) InsRecOff.size x) := by svm_pres_close
    simpa only [← epoolData, ← erecData, a] using frame
  have dirty : MemStackOr b.sPre cool₆ (b.inDirtyDataSlots [0, 1]) := by
    intro x out
    have same := effectFrame x (by
      intro hit
      apply out
      rcases hit with stack | hit
      · exact Or.inl stack
      · right
        rcases hit with hit | hit
        · exact ⟨0, by simp, nd 0, hit.1, Nat.lt_of_lt_of_le hit.2
            (Nat.add_le_add_left (Nat.le_trans poolSize (Nat.le_add_right _ _)) _)⟩
        · exact ⟨1, by simp, nd 1, hit.1, Nat.lt_of_lt_of_le hit.2
            (Nat.add_le_add_left (Nat.le_trans recFits (Nat.le_add_right _ _)) _)⟩)
    exact same.trans (congrFun initialMem x)
  have headers (i : Fin 10) (canon : b.nonDup i = true) :=
    b.hdr_unchanged_of_inDirtyDataSlots dirty canon
  have beforeFrame := ins_deposit_pre_commit_frame (nd 0) (nd 1) poolSize recFits initialMem effectFrame
  have suffixRoom : MathSpecs.StackRoom cool₆ 849 := by
    have enough := room.1
    have lower := coolStep.1
    have next := hstack.1
    exact ⟨by omega, Nat.le_trans hstack.2 (Nat.le_trans coolStep.2 room.2)⟩
  have cfg : CfgEq initial cool₆ := by
    have md := withdraw_mulDiv_linked _ _ _ _ _ _ hmulDiv
    have mh := (mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv).2.2.2.2.2.2.2
    constructor
    · rw [hcommitExitQueue, hcool₅, hcool₄, hcool₃]
      exact mh.trans (hexitCapLimit.1.trans coolCfg.1)
    · rw [hcommitExitQueue_1, hcool₅, hcool₄, hcool₃]
      exact md.trans (hexitCapLimit.2.trans coolCfg.2)
  let payout := if livePayout ≤ capLimit then livePayout else capLimit
  let cash := if
      (decide (readPubkey cool₁ (AccountView.ownerPtr mkt) = readPubkey cool₁ (AccountView.keyPtr percProg)) &&
        decide (cool₁.readU64 (mkt + ABI.accDataLenOffset) ≥ MktOff.size) &&
        cool₁.readU32 (AccountView.dataPtr mkt + MktOff.magic) == MAGIC_MARKET &&
        cool₁.readU64 (AccountView.dataPtr mkt + MktOff.marketId) ==
          cool₁.readU64 (pool.dataPtr + InsPoolOff.marketId)) then
      cool₁.readU64 (AccountView.dataPtr mkt + poolCashOff kind) else 0
  have grouped : (WithdrawSuffix a kind payout >>= fun _ =>
      log64 EVT_INS_WITHDRAW (initial.readU64 (ix.ptr + 1)) payout
        (initial.readU64 (pool.dataPtr + InsPoolOff.totalShares) - initial.readU64 (ix.ptr + 1)) cash)
      cool₆ = .ok () t := by
    unfold WithdrawSuffix
    by_cases hp : payout > 0
    · simpa only [a, payout, cash, hp, ite_true, bind_assoc] using run
    · simpa only [a, payout, cash, hp, ite_false, pure_bind] using run
  obtain ⟨result, final, suffix, logged⟩ := (bind_ok_iff ..).mp grouped
  cases result
  have loggedMem : t.mem = final.mem := by
    cases logged
    rfl
  rw [withdraw_commit_mem c metas signers loggedMem]
  obtain ⟨readback, poolRead, recRead, poolFrame, identity, owned⟩ :=
    withdraw_suffix_effect (pool := tracked) b nd epool erec edex emarket etoken emint evault etokProg ecore
      suffixRoom (cfg.1 ▸ initialEnv) (cfg.2.trans initialLinked) headers beforeFrame dirty
      wp wr poolOwner recOwner poolSize recFits suffix
  have poolData : pool.dataPtr = b.dataPtr 0 := epoolData
  have recData : AccountView.dataPtr receipt = b.dataPtr 1 := erecData
  obtain ⟨oldDelay, oldPending, totalField, sharesField, delayField, magicEq, bindingEq,
    poolMagicEq, queueField⟩ := withdraw_field_readbacks poolSpan receiptSpan separate room.2 coolFrame
      (coolFrame.trans_false_left (hF₁.trans_false_left hF₂)) hcool₃ hcool₄ hcool₅ hF₆ (hcommitExitQueue_2 receiptSpan)
  have magicField := magicEq.trans hreq_13
  have bindingField := bindingEq.trans (hreq_14.trans keyPool)
  have poolMagicField := poolMagicEq.trans hreq_6
  have queueCovered : initial.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots) ≠ 0 →
      (initial.readU64 (ix.ptr + 1)).toNat ≤
        (initial.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)).toNat := by
    intro nonzero
    have positive : 0 < (cool.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat := by
      rw [oldDelay]
      exact Nat.pos_of_ne_zero (fun eq => nonzero (UInt64.toNat_inj.mp eq))
    have bound := (hexitCapLimit_2 receiptSpan positive).2.1
    rwa [oldPending] at bound
  have receiptMagic : initial.readU32 (b.dataPtr 1 + InsRecOff.magic) = MAGIC_INS_RECPT := by
    rw [← recData]
    exact hreq_13
  have receiptBinding : readPubkey initial (b.dataPtr 1 + InsRecOff.pool) = b.key 0 := by
    rw [← recData]
    exact hreq_14.trans keyPool
  apply withdraw_bind_accounting (a := a) b bounds initialEq admission
  apply withdraw_ledger_commit b nd initialMem poolOwner recOwner poolSize recSize receiptMagic receiptBinding
    (burn := initial.readU64 (ix.ptr + 1))
  · simpa only [recData] using hreq_18
  · simpa only [recData, poolData] using hreq_17
  · simpa only [poolData] using totalField
  · simpa only [recData] using sharesField
  · simpa only [recData, poolData] using queueField
  · simpa only [recData, poolData] using queueCovered
  · simpa only [poolData] using delayField
  · simpa only [recData] using magicField
  · simpa only [recData] using bindingField
  · simpa only [poolData] using poolMagicField
  · exact readback
  · exact poolRead
  · exact recRead
  · exact poolFrame
  · exact identity
  · exact owned
  · exact inv

/-- Compiled opcode 2 preserves exact dead shares for both pool kinds, with or without a Core CPI.
The queue delay selects instant or queued burns, and failed handlers roll the transaction back. -/
theorem ins_compiled_withdraw_accounting {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 2)
    (inv : InsShareLedgerInv progId pool keys dead c) :
    InsShareLedgerInv progId pool keys dead
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) ∧
      (match InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
      | .err _ _ => insPendingSum
          (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) keys =
            insPendingSum c keys
      | .ok _ _ =>
        let target := ((metas[0]?).map TxAccMeta.key).getD Pubkey.zero
        let receiptKey := ((metas[1]?).map TxAccMeta.key).getD Pubkey.zero
        (metas[0]?).map TxAccMeta.key = some target ∧
          (metas[1]?).map TxAccMeta.key = some receiptKey ∧
          InsWithdrawPending c
            (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi)
            keys pool target receiptKey (byteArrayReadU64 ix 1).toNat) := by
  have parsed :=
    (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  unfold executeChainTxnWithCpi
  dsimp only
  cases dispatched : InsuranceModule.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err error state => exact ⟨inv, rfl⟩
  | ok result state =>
    cases result
    exact withdraw_success_preserves bounds env (ins_dispatch_withdraw_run parsed read dispatched) inv

/-- Withdrawal preserves the exact dead amount and complete ledger. -/
theorem ins_compiled_withdraw_preserves {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 2)
    (inv : InsShareLedgerInv progId pool keys dead c) :
    InsShareLedgerInv progId pool keys dead
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) :=
  (ins_compiled_withdraw_accounting bounds env nonempty opcode inv).1

/-- Every compiled dispatch preserves complete receipt enumeration, exact supply and queue coverage.
Only the first deposit can change the reserved dead-share amount. -/
theorem ins_compiled_dispatch_preserves {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (inv : InsShareLedgerInv progId pool keys dead c) :
    ∃ keys' dead', InsShareLedgerInv progId pool keys' dead'
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) ∧
      (dead = 0 ∨ dead' = dead) := by
  by_cases short : ix.size = 0
  · rw [ins_compiled_invalid_eq bounds (Or.inl short)]
    exact ⟨keys, dead, inv, Or.inr rfl⟩
  have nonempty : 0 < ix.size := by omega
  by_cases deposit : byteArrayRead ix 0 = 1
  · obtain ⟨ks, d, ledger, fixed, _⟩ :=
      Percolator.Verify.TypedShareLedgerInsDeposit.ins_compiled_deposit_preserves
        bounds env nonempty deposit inv
    exact ⟨ks, d, ledger, fixed⟩
  by_cases withdraw : byteArrayRead ix 0 = 2
  · exact ⟨keys, dead, ins_compiled_withdraw_preserves bounds env nonempty withdraw inv, Or.inr rfl⟩
  obtain ⟨keys', ledger⟩ :=
    ins_compiled_nonliquidity_preserves bounds env (Or.inr ⟨deposit, withdraw⟩) inv
  exact ⟨keys', dead, ledger, Or.inr rfl⟩

/-- Inductive preservation across compiled dispatch, slot ticks and external non-module transactions.
`ins_compiled_trace_state_changing_witness` below exhibits a compiled trace that changes supply. -/
theorem ins_compiled_trace_preserves_shareLedgerInv {progId pool : Pubkey} {c c' : Chain}
    {keys : List Pubkey} {dead : Nat}
    (trace : InsCompiledTraceNoSelf progId c c') (inv : InsShareLedgerInv progId pool keys dead c) :
    ∃ keys' dead', InsShareLedgerInv progId pool keys' dead' c' ∧ (dead = 0 ∨ dead' = dead) := by
  induction trace with
  | refl => exact ⟨keys, dead, inv, Or.inr rfl⟩
  | snoc _ step ih =>
    rename_i middleChain finalChain prior
    obtain ⟨middleKeys, middleDead, middle, fixed⟩ := ih
    have next : ∃ keys' dead', InsShareLedgerInv progId pool keys' dead' finalChain ∧
        (middleDead = 0 ∨ dead' = middleDead) := by
      cases step with
      | execute metas signers ix hCpi bounds env _ =>
        exact ins_compiled_dispatch_preserves bounds env middle
      | external ext different isOffCurve isProgPda allowedSigners run =>
        exact ⟨middleKeys, middleDead, ins_external_preserves different run middle, Or.inr rfl⟩
      | frame accounts =>
        exact ⟨middleKeys, middleDead, ins_frame_preserves accounts middle, Or.inr rfl⟩
    obtain ⟨finalKeys, finalDead, final, nextFixed⟩ := next
    refine ⟨finalKeys, finalDead, final, ?_⟩
    rcases fixed with virgin | fixed
    · exact Or.inl virgin
    · rw [fixed] at nextFixed
      exact nextFixed

/-- Every post-bootstrap compiled transaction preserves the exact reserved dead amount. -/
theorem ins_compiled_dispatch_dead_immutable {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (inv : InsShareLedgerInv progId pool keys dead c)
    (bootstrapped : dead ≠ 0 ∨ insTotalShares c pool ≠ 0) :
    ∃ keys', InsShareLedgerInv progId pool keys' dead
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) := by
  have nonzero : dead ≠ 0 := by
    rcases bootstrapped with hd | ht
    · exact hd
    · rcases inv.phase with virgin | reserved
      · exact False.elim (ht virgin.2)
      · have minimum : DEAD_INS_SHARES.toNat = 1000 := by decide
        omega
  obtain ⟨ks, d, ledger, fixed⟩ := ins_compiled_dispatch_preserves bounds env inv
  rcases fixed with zero | equal
  · exact False.elim (nonzero zero)
  · exact ⟨ks, equal ▸ ledger⟩

/-- Any post-ledger of a post-bootstrap dispatch has precisely the same dead amount. -/
theorem ins_compiled_dispatch_exact_dead {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys keys' : List Pubkey} {dead dead' : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (inv : InsShareLedgerInv progId pool keys dead c)
    (bootstrapped : dead ≠ 0 ∨ insTotalShares c pool ≠ 0)
    (after : InsShareLedgerInv progId pool keys' dead'
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi)) : dead' = dead := by
  obtain ⟨ks, ledger⟩ := ins_compiled_dispatch_dead_immutable bounds env inv bootstrapped
  exact ledger.dead_unique_keys after

/-- Across any strict trace starting after bootstrap, dead shares are strictly immutable.
The equality applies to every valid post-ledger, independently of its enumeration order. -/
theorem ins_compiled_trace_dead_immutable {progId pool : Pubkey} {c c' : Chain}
    {keys keys' : List Pubkey} {dead dead' : Nat}
    (trace : InsCompiledTraceNoSelf progId c c') (inv : InsShareLedgerInv progId pool keys dead c)
    (nonzero : dead ≠ 0) (after : InsShareLedgerInv progId pool keys' dead' c') : dead' = dead := by
  obtain ⟨ks, d, ledger, fixed⟩ := ins_compiled_trace_preserves_shareLedgerInv trace inv
  rcases fixed with zero | equal
  · exact False.elim (nonzero zero)
  · have unique := ledger.dead_unique_keys after
    omega

private theorem supply_positive_of_dead {total live dead : Nat}
    (equation : total = live + dead) (positive : 0 < dead) : 0 < total := by
  omega

private theorem chain_ne_of_supply {before after : Chain} {pool : Pubkey}
    (zero : insTotalShares before pool = 0) (positive : 0 < insTotalShares after pool) : before ≠ after := by
  intro equal
  rw [equal] at zero
  omega

private theorem sumMap_le {keys : List Pubkey} {f g : Pubkey → Nat}
    (bound : ∀ k ∈ keys, g k ≤ f k) : (keys.map g).sum ≤ (keys.map f).sum := by
  induction keys with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    have head := bound k List.mem_cons_self
    have tail := ih (fun x hx => bound x (List.mem_cons_of_mem k hx))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- A receipt containing the entire live share mass and no pending shares leaves the aggregate queue empty. -/
theorem ins_pendingSum_eq_zero_of_full_receipt {progId pool rec : Pubkey}
    {c : Chain} {keys : List Pubkey} {dead : Nat} (inv : InsShareLedgerInv progId pool keys dead c)
    (member : rec ∈ keys) (full : insSharesSum c keys = insSharesOf c rec)
    (zero : insPendingOf c rec = 0) : insPendingSum c keys = 0 := by
  let rest := fun k => if k = rec then 0 else insSharesOf c k
  have removed := sumMap_replace (f := insSharesOf c) (g := rest) inv.receipts.nodup member
    (fun k _ different => by simp only [rest, different, ite_false])
  have atRec : rest rec = 0 := by simp only [rest, ite_true]
  have empty : (keys.map rest).sum = 0 := by
    change (keys.map (insSharesOf c)).sum = insSharesOf c rec at full
    omega
  have bound : ∀ k ∈ keys, insPendingOf c k ≤ rest k := by
    intro k hk
    by_cases equal : k = rec
    · subst k
      rw [zero, atRec]
      exact Nat.le_refl _
    · simpa only [rest, equal, ite_false] using inv.pending_le k hk
  have aggregate := sumMap_le bound
  change insPendingSum c keys ≤ (keys.map rest).sum at aggregate
  omega

private theorem bootstrap_dead_of_readbacks {total live receipt dead minimum : Nat}
    (equation : total = live + dead) (covered : receipt ≤ live) (phase : DeadPhase minimum total dead)
    (totalRead : total = 100000) (sharesRead : receipt = 99000) (reserved : minimum = 1000) :
    dead = minimum ∧ live = receipt := by
  rcases phase with virgin | fixed
  · omega
  · omega

private theorem ins_bootstrap_readback_ledger {progId pool rec : Pubkey} {post : Chain}
    {keys : List Pubkey} {dead : Nat} (ledger : InsShareLedgerInv progId pool keys dead post)
    (live : InsRecBound progId pool post rec) (total : insTotalShares post pool = 100000)
    (shares : insSharesOf post rec = 99000) (pending : insPendingOf post rec = 0) :
    dead = DEAD_INS_SHARES.toNat ∧ insPendingSum post keys = 0 := by
  have member := ledger.receipts.complete rec live
  have covered := le_sumMap_of_mem (f := insSharesOf post) member
  change insSharesOf post rec ≤ insSharesSum post keys at covered
  have minimum : DEAD_INS_SHARES.toNat = 1000 := by decide +kernel
  obtain ⟨exactDead, full⟩ :=
    bootstrap_dead_of_readbacks ledger.totalShares_eq covered ledger.phase total shares minimum
  exact ⟨exactDead, ins_pendingSum_eq_zero_of_full_receipt ledger member full pending⟩

private def insuranceStrictAfter : Chain :=
  executeChainTxnWithCpi insuranceInitial (wk 203) InsuranceModule.dispatch insuranceMetas
    [wk 202, wk 207] depositIx (rejectSelfCpi (wk 203) externalIdentityCpi)

private theorem insurance_strict_trace : InsCompiledTraceNoSelf (wk 203) insuranceInitial insuranceStrictAfter :=
  .snoc (.refl _) (.execute insuranceInitial insuranceMetas [wk 202, wk 207] depositIx
    (rejectSelfCpi (wk 203) externalIdentityCpi) insurance_bounds
    (externalIdentityCpi_cpiAgaveStrict (by decide +kernel) (by decide +kernel)) (by decide +kernel))

private theorem insurance_strict_receipt_live :
    liveReceiptB insReceiptLayout (wk 203) (wk 201) insuranceStrictAfter (wk 202) = true := by
  decide +kernel

private theorem insurance_strict_total : insTotalShares insuranceStrictAfter (wk 201) = 100000 := by
  decide +kernel

private theorem insurance_strict_shares : insSharesOf insuranceStrictAfter (wk 202) = 99000 := by
  decide +kernel

private theorem insurance_strict_pending : insPendingOf insuranceStrictAfter (wk 202) = 0 := by
  decide +kernel

private theorem insurance_strict_readbacks :
    liveReceiptB insReceiptLayout (wk 203) (wk 201) insuranceStrictAfter (wk 202) = true ∧
      insTotalShares insuranceStrictAfter (wk 201) = 100000 ∧
      insSharesOf insuranceStrictAfter (wk 202) = 99000 ∧ insPendingOf insuranceStrictAfter (wk 202) = 0 :=
  ⟨insurance_strict_receipt_live, insurance_strict_total, insurance_strict_shares, insurance_strict_pending⟩

/-- A strict compiled trace starts from a valid virgin ledger and changes supply.
The post-ledger is obtained by applying the full trace preservation theorem to that initial ledger. -/
theorem ins_compiled_trace_state_changing_witness :
    ∃ (progId pool : Pubkey) (before after : Chain) (keys' : List Pubkey),
      InsCompiledTraceNoSelf progId before after ∧ InsShareLedgerInv progId pool [] 0 before ∧
      before ≠ after ∧ insTotalShares before pool = 0 ∧
      InsShareLedgerInv progId pool keys' DEAD_INS_SHARES.toNat after ∧
      insTotalShares after pool = insSharesSum after keys' + DEAD_INS_SHARES.toNat ∧
      DEAD_INS_SHARES.toNat = 1000 ∧ insPendingSum after keys' = 0 := by
  have trace := insurance_strict_trace
  have initial := insurance_initial_ledger
  obtain ⟨ks, d, ledger, _⟩ := ins_compiled_trace_preserves_shareLedgerInv trace initial
  obtain ⟨live, total, shares, pending⟩ := insurance_strict_readbacks
  obtain ⟨exactDead, pendingSum⟩ := ins_bootstrap_readback_ledger ledger (liveReceiptB_iff.mp live)
    total shares pending
  have minimum : DEAD_INS_SHARES.toNat = 1000 := by decide +kernel
  rw [exactDead] at ledger
  have zero : insTotalShares insuranceInitial (wk 201) = 0 := by decide +kernel
  refine ⟨_, _, _, _, ks, trace, initial, chain_ne_of_supply zero
    (supply_positive_of_dead ledger.totalShares_eq (by decide +kernel)), zero, ledger,
    ledger.totalShares_eq, minimum, pendingSum⟩

/-- Positive reserved dead shares preclude equality with the sum of live receipt shares alone. -/
theorem ins_positive_dead_excludes_receipt_only_equality {progId pool : Pubkey} {c : Chain}
    {keys : List Pubkey} {dead : Nat} (inv : InsShareLedgerInv progId pool keys dead c)
    (positive : 0 < dead) : insTotalShares c pool ≠ insSharesSum c keys := by
  have equation := inv.totalShares_eq
  omega

/-- The existing concrete compiled deposit has a nonzero reserved-share gap.
Its underlying execution readbacks were checked by `decide +kernel` in the imported trace module. -/
theorem ins_compiled_receipt_only_counterexample :
    ∃ (progId : Pubkey) (before after : Chain) (pool : Pubkey) (keys : List Pubkey),
      InsCompiledStep progId before after ∧
      insTotalShares after pool = insSharesSum after keys + DEAD_INS_SHARES.toNat ∧
      insTotalShares after pool ≠ insSharesSum after keys := by
  have reserved : DEAD_INS_SHARES.toNat = 1000 := by decide +kernel
  refine ⟨_, _, _, _, _, ins_compiled_deposit_witness, ins_share_ledger_witness.1, ?_⟩
  have equation := ins_share_ledger_witness.1
  rw [reserved] at equation
  omega

end Percolator.Verify.TypedShareLedgerInsWithdraw

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedShareLedgerInsWithdraw."
