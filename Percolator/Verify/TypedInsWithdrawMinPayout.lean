import Percolator.Verify.TypedCoreCpiDischarge

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.DoStep
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
open Percolator Percolator.InsuranceModule Percolator.Verify.TypedInsCpiForward
open Percolator.Verify.TypedInsWithdrawExists Percolator.Verify.TypedInsWithdrawPayment
open Percolator.Verify.TypedCoreCpiDischarge

namespace Percolator.Verify.TypedInsWithdrawMinPayout

/-- Extract the common tail after an optional action from either successful branch. -/
theorem optional_tail {α : Type} {c : Prop} [Decidable c] {before : SolanaM Unit}
    {tail : SolanaM α} {s t : SvmState} {value : α}
    (run : (if c then before >>= fun _ => tail else tail) s = .ok value t) :
    ∃ u, tail u = .ok value t := by
  split at run
  · obtain ⟨_, u, _, run⟩ := (bind_ok_iff ..).mp run
    exact ⟨u, run⟩
  · exact ⟨s, run⟩

/-- The realized withdrawal payout is recorded by the handler's final event. -/
def PaidAtLeast (minimum : UInt64) (t : SvmState) : Prop :=
  ∃ (burn payout total cash : UInt64) (previous : List String), minimum ≤ payout ∧
    t.logs = previous ++ [s!"{EVT_INS_WITHDRAW} {burn} {payout} {total} {cash}"]

/-- The payment stage records the exact payout after either token-program CPI or a zero payout. -/
theorem wdPay_paid {kind : UInt8} {pool dex mkt destTok mint vault tokProg percProg : AccountView}
    {pData : Ptr} {burn payout total cash minimum : UInt64} {s t : SvmState}
    (bound : minimum ≤ payout)
    (run : wdPay kind pool dex mkt destTok mint vault tokProg percProg pData burn payout total cash s = .ok () t) :
    PaidAtLeast minimum t := by
  unfold wdPay at run
  simp only [← bind_assoc] at run
  obtain ⟨u, log⟩ := optional_tail run
  change SvmStep.ok () { u with logs := u.logs ++ [s!"{EVT_INS_WITHDRAW} {burn} {payout} {total} {cash}"] } =
    SvmStep.ok () t at log
  cases log
  exact ⟨burn, payout, total, cash, u.logs, bound, rfl⟩

/-- Successful execution necessarily passed the final capped-payout guard. -/
theorem wdPost_paid {kind : UInt8} {pool receipt dex mkt destTok mint vault tokProg percProg : AccountView}
    {pData rData : Ptr} {burn cur total delay cap minimum : UInt64} {s t : SvmState}
    (run : wdPost kind pool receipt dex mkt destTok mint vault tokProg percProg pData rData
      burn cur total delay cap minimum s = .ok () t) : PaidAtLeast minimum t := by
  unfold wdPost at run
  obtain ⟨cash, _, _, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨live, _, _, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨bound, run⟩ := (do_require_bind_ok ..).mp run
  obtain ⟨_, _, _, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, _, _, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, _, _, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, _, _, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, _, _, run⟩ := (bind_ok_iff ..).mp run
  exact wdPay_paid (of_decide_eq_true bound) run

/-- Exit-cap computation precedes the same final minimum guard. -/
theorem wdCap_paid {kind : UInt8} {pool receipt dex mkt destTok mint vault tokProg percProg : AccountView}
    {pData rData : Ptr} {burn cur total minimum : UInt64} {s t : SvmState}
    (run : wdCap kind pool receipt dex mkt destTok mint vault tokProg percProg pData rData
      burn cur total minimum s = .ok () t) : PaidAtLeast minimum t := by
  unfold wdCap at run
  obtain ⟨_, _, _, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, _, _, run⟩ := (bind_ok_iff ..).mp run
  exact wdPost_paid run

/-- Cooldown checks cannot bypass the final minimum guard. -/
theorem wdGate_paid {kind : UInt8} {pool receipt dex mkt destTok mint vault tokProg percProg : AccountView}
    {pData rData : Ptr} {burn cur total minimum : UInt64} {s t : SvmState}
    (run : wdGate kind pool receipt dex mkt destTok mint vault tokProg percProg pData rData
      burn cur total minimum s = .ok () t) : PaidAtLeast minimum t := by
  unfold wdGate at run
  obtain ⟨_, _, _, run⟩ := (bind_ok_iff ..).mp run
  simp only [← bind_assoc] at run
  obtain ⟨_, run⟩ := optional_tail run
  exact wdCap_paid run

/-- Receipt checks decode the minimum before any stateful pricing operation. -/
theorem wdGuard_paid {kind : UInt8} {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {s t : SvmState}
    (run : wdGuard kind pool receipt owner dex mkt destTok mint vault tokProg percProg ix progId s = .ok () t) :
    PaidAtLeast (if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0) t := by
  unfold wdGuard at run
  svm_symexec run using [InsuranceModule.requireNonDup, checkInsPool, checkInsReceipt]
  replace run := Percolator.Verify.TypedInsuranceSpecs.withdrawMinRead run
  svm_symexec run
  exact wdGate_paid run

/-- Unconditional compiled safety: a successful 17-byte exit records a payout at least its entry minimum.
    No pricing, market-liveness, pool-kind, cooldown, queue, or CPI-success assumptions are needed. -/
theorem handleWithdrawK_minPayout_enforced {kind : UInt8} {s t : SvmState} {input : Ptr} {n : UInt64}
    {pool : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (parsed : parseIxOnly input s = .ok (n, pool, ix, progId) s) (length : ix.len = 17)
    (run : handleWithdrawK kind input s = .ok () t) : PaidAtLeast (s.readU64 (ix.ptr + 9)) t := by
  rw [handler_eq, bind_same parsed] at run
  svm_symexec run
  have paid := wdGuard_paid run
  simpa only [beq_iff_eq, length, ↓reduceIte] using paid

/-- Unconditional safety for the insurance pool's compiled handler. -/
theorem handleWithdrawInsurance_minPayout_enforced {s t : SvmState} {input : Ptr} {n : UInt64}
    {pool : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (parsed : parseIxOnly input s = .ok (n, pool, ix, progId) s) (length : ix.len = 17)
    (run : handleWithdrawK 0 input s = .ok () t) : PaidAtLeast (s.readU64 (ix.ptr + 9)) t :=
  handleWithdrawK_minPayout_enforced parsed length run

/-- Unconditional safety for the buffer pool's compiled handler. -/
theorem handleWithdrawBuffer_minPayout_enforced {s t : SvmState} {input : Ptr} {n : UInt64}
    {pool : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (parsed : parseIxOnly input s = .ok (n, pool, ix, progId) s) (length : ix.len = 17)
    (run : handleWithdrawK 1 input s = .ok () t) : PaidAtLeast (s.readU64 (ix.ptr + 9)) t :=
  handleWithdrawK_minPayout_enforced parsed length run

/-- The public dispatcher also enforces the minimum solely from successful execution. -/
theorem handleWithdraw_minPayout_enforced {kind : UInt8} {s t : SvmState} {input : Ptr} {n : UInt64}
    {pool : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (parsed : parseIxOnly input s = .ok (n, pool, ix, progId) s) (length : ix.len = 17)
    (peek : peekPoolKind input s = .ok kind s) (run : handleWithdraw input s = .ok () t) :
    PaidAtLeast (s.readU64 (ix.ptr + 9)) t :=
  handleWithdrawK_minPayout_enforced parsed length
    (Percolator.Verify.TypedInsuranceSpecs.runOfPoolKind peek run)

/-- Entry guards and stack-only pricing prerequisites, without a minimum or a CPI success assumption. -/
structure WithdrawPreconditions (kind : UInt8) (s : SvmState) (input : Ptr) (n : UInt64)
    (pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView) (progId : Ptr)
    (ix : LeanSVM.ByteSlice) (ins : UInt64) : Prop where
  parsed : Parsed10 s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix
  guards : WdGuards s pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix
  room : StackRoom s 96
  align : s.stackSp.toNat % 8 = 0
  receiptMem : inAccMem (AccountView.dataPtr receipt) 136
  poolMem : inAccMem (AccountView.dataPtr pool) 168
  disjoint : (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8 ≤ (AccountView.dataPtr receipt).toNat ∨
    (AccountView.dataPtr receipt).toNat + 136 ≤ (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat
  cooled : s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) > 0 →
    (s.readU64 (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot)).toNat +
      (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)).toNat < 2 ^ 64 ∧
    s.readU64 (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot) +
      s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) ≤ s.slot
  delayed : s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) > 0 →
    0 < s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) ∧
    s.readU64 (ix.ptr + 1) ≤ s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) ∧
    s.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot) ≤ s.slot
  market : ∀ t, MemStackOr s t (fun _ => False) → wdIns kind percProg mkt (AccountView.dataPtr pool) t = .ok ins t
/-- Compiled pricing reaches the minimum guard without writing any account memory. -/
theorem withdraw_pricing {kind : UInt8} {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : WithdrawPreconditions kind s input n pool receipt owner dex mkt destTok mint vault tokProg
      percProg progId ix ins) :
    ∃ payout : UInt64,
      payout.toNat = wdPayNat s ix pool.dataPtr receipt.dataPtr ins ∧
      (payout < (if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0) →
        ∃ tCheck, handleWithdrawK kind input s = .err IErr.minPayoutNotMet tCheck ∧
          MemStackOr s tCheck (fun _ => False)) := by
  obtain ⟨P, G, room, al, hr, hp, hd, cool, delayed, hIns⟩ := H
  have hp' : inAccMem (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 := inAcc_sub hp _ 8 (by decide)
  obtain ⟨t, hGate, k1, al1, room1⟩ := wdGate_run (m := 7) (kind := kind) (pool := pool) (receipt := receipt)
    (dex := dex) (mkt := mkt) (destTok := destTok) (mint := mint) (vault := vault) (tokProg := tokProg)
    (percProg := percProg) (burn := s.readU64 (ix.ptr + 1))
    (curSh := s.readU64 (receipt.dataPtr + InsRecOff.shares))
    (totSh := s.readU64 (pool.dataPtr + InsPoolOff.totalShares))
    (minPayout := if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0) (room.mono (by omega)) al
    (fun hc => ⟨inAcc_sub hr _ 8 (by decide), (cool hc).1, (cool hc).2⟩)
  have rs : ∀ p, inAccMem p 8 → t.readU64 p = s.readU64 p := fun p h => rd64 k1.2.1 ⟨h, fun _ _ h => h⟩
  have iR : ∀ o : UInt64, o.toNat + 8 ≤ 136 → inAccMem (AccountView.dataPtr receipt + o) 8 := fun o ho =>
    inAcc_sub hr o 8 ho
  have iP : ∀ o : UInt64, o.toNat + 8 ≤ 168 → inAccMem (AccountView.dataPtr pool + o) 8 := fun o ho =>
    inAcc_sub hp o 8 ho
  obtain ⟨capL, tC, hCap, k2, roomC, capPos, capNeg⟩ := wdCap_run (m := 7) (kind := kind) (pool := pool)
    (receipt := receipt) (dex := dex) (mkt := mkt) (destTok := destTok) (mint := mint) (vault := vault)
    (tokProg := tokProg) (percProg := percProg) (burn := s.readU64 (ix.ptr + 1))
    (curSh := s.readU64 (receipt.dataPtr + InsRecOff.shares))
    (totSh := s.readU64 (pool.dataPtr + InsPoolOff.totalShares))
    (minPayout := if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0) room1 al1 (by
      intro hdel
      rw [rs _ (iP _ (by decide))] at hdel
      obtain ⟨a, b, c⟩ := delayed hdel
      rw [rs _ (iR _ (by decide)), rs _ (iR _ (by decide)), rs _ (iR _ (by decide)), k1.1.slot]
      exact ⟨a, b, c, iR _ (by decide), mulDiv_bound b⟩)
  have m12 : MemStackOr s tC (fun _ => False) :=
    (k1.2.1.trans_union k2.2.1).weaken fun _ h => h.elim id id
  have totNe : s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) ≠ 0 :=
    UInt64.pos_iff_ne_zero.mp G.totPos
  obtain ⟨q, tM, run, qv, hPost, kE, memM⟩ := wdPost_run (kind := kind) (pool := pool) (receipt := receipt) (dex := dex)
    (mkt := mkt) (destTok := destTok) (mint := mint) (vault := vault) (tokProg := tokProg) (percProg := percProg)
    (curSh := s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares))
    (minPayout := if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0)
    (burn := s.readU64 (ix.ptr + 1)) (totSh := s.readU64 (pool.dataPtr + InsPoolOff.totalShares))
    (delay := t.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots)) (capLimit := capL) (hIns tC m12)
    (roomC.mono (by omega)) hr hp' totNe
    (UInt64.le_iff_toNat_le.mpr (Nat.le_trans (UInt64.le_iff_toNat_le.mp G.burnLeCur)
      (UInt64.le_iff_toNat_le.mp G.curLeTot)))
  have hcap : capL.toNat = capNat (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots))
      (s.readU64 (ix.ptr + 1)) (s.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout))
      (s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)) := by
    unfold capNat
    rw [rs _ (iP _ (by decide)), rs _ (iR _ (by decide)), rs _ (iR _ (by decide))] at capPos
    rw [rs _ (iP _ (by decide))] at capNeg
    split
    next h => exact capPos h
    next h =>
      rw [capNeg h]
      rfl
  have hpay : (if q ≤ capL then q else capL).toNat =
      wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins := by
    unfold wdPayNat
    rw [← qv, ← hcap]
    split
    next h => exact (Nat.min_eq_left (UInt64.le_iff_toNat_le.mp h)).symm
    next h => exact (Nat.min_eq_right (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (Std.not_le.mp h)))).symm
  refine ⟨(if q ≤ capL then q else capL), hpay, ?_⟩
  intro below
  refine ⟨tM, ?_, (m12.trans_union memM).weaken (fun _ h => h.elim id id)⟩
  rw [handler_eq, bind_run P.parse]
  dsimp only
  rw [bind_same (guard P.ok), bind_same P.c1, bind_same P.c2, bind_same P.c3, bind_same P.c4, bind_same P.c5,
    bind_same P.c6, bind_same P.c7, bind_same P.c8, bind_same P.c9, wdGuard_run G]
  rw [hGate, hCap, hPost, ite_eq_right (Std.not_le.mpr below)]

/-- Below-minimum exits reject before any account write, for either pool kind and any queue/cash mode. -/
theorem handleWithdrawK_rejects_below_minPayout {kind : UInt8} {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : WithdrawPreconditions kind s input n pool receipt owner dex mkt destTok mint vault tokProg
      percProg progId ix ins)
    (length : ix.len = 17)
    (below : wdPayNat s ix pool.dataPtr receipt.dataPtr ins < (s.readU64 (ix.ptr + 9)).toNat) :
    ∃ tCheck, handleWithdrawK kind input s = .err IErr.minPayoutNotMet tCheck ∧
      MemStackOr s tCheck (fun _ => False) ∧
      (∀ p, inAccMem p 8 → tCheck.readU64 p = s.readU64 p) ∧
      (∀ p, STACK_MEM_HI.toNat ≤ p.toNat → tCheck.mem p = s.mem p) := by
  obtain ⟨payout, value, reject⟩ := withdraw_pricing H
  have lt : payout < (if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0) := by
    simpa only [beq_iff_eq, length, UInt64.lt_iff_toNat_lt, ↓reduceIte, value] using below
  obtain ⟨tCheck, fail, frame⟩ := reject lt
  refine ⟨tCheck, fail, frame, (fun p hp => rd64 frame ⟨hp, fun _ _ h => h⟩), ?_⟩
  intro p hp
  exact frame p (by
    intro h
    rcases h with h | h
    · omega
    · exact h)

/-- Every successful compiled withdrawal pays at least the decoded minimum. -/
theorem handleWithdrawK_minPayout_priced {kind : UInt8} {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : WithdrawPreconditions kind s input n pool receipt owner dex mkt destTok mint vault tokProg
      percProg progId ix ins)
    {t : SvmState} (length : ix.len = 17) (run : handleWithdrawK kind input s = .ok () t) :
    (s.readU64 (ix.ptr + 9)).toNat ≤ wdPayNat s ix pool.dataPtr receipt.dataPtr ins := by
  by_cases good : (s.readU64 (ix.ptr + 9)).toNat ≤ wdPayNat s ix pool.dataPtr receipt.dataPtr ins
  · exact good
  · obtain ⟨tCheck, fail, _, _, _⟩ := handleWithdrawK_rejects_below_minPayout H length (Nat.lt_of_not_ge good)
    rw [run] at fail
    cases fail

/-- Every non-17-byte caller, including exact legacy length 9, has an unconditional zero minimum. -/
theorem decoded_minPayout_legacy_zero (s : SvmState) (ix : LeanSVM.ByteSlice)
    (payout : UInt64) (legacy : ix.len ≠ 17) :
    (if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0) = 0 ∧
    (if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0) ≤ payout := by
  simp only [beq_iff_eq, legacy, ↓reduceIte]
  exact ⟨True.intro, UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)⟩

/-- The pre-#123 compiled body, retained only as a specification of legacy behavior. -/
def legacyWithdrawK (kind : UInt8) (input : Ptr) : SolanaM Unit := do
  let (n, pool, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 10 && ix.len >= 9) Err.invalidInstructionData
  let receipt  ← AccountView.nextCursor pool
  let owner    ← AccountView.nextCursor receipt
  let dex      ← AccountView.nextCursor owner
  let mkt      ← AccountView.nextCursor dex
  let destTok  ← AccountView.nextCursor mkt
  let mint     ← AccountView.nextCursor destTok
  let vaultPda ← AccountView.nextCursor mint
  let tokProg  ← AccountView.nextCursor vaultPda
  let percProg ← AccountView.nextCursor tokProg

  requireNonDup pool
  requireNonDup receipt
  requireNonDup owner
  requireNonDup dex
  requireNonDup mkt
  requireNonDup destTok
  requireNonDup mint
  requireNonDup vaultPda
  requireNonDup tokProg
  requireNonDup percProg
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable receipt) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  checkInsPool pool progId

  let pData := AccountView.dataPtr pool
  SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (pData + InsPoolOff.percolatorProg)) IErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr dex)      (pData + InsPoolOff.dex))            IErr.dexMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mkt)      (pData + InsPoolOff.market))         IErr.mktMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mint)     (pData + InsPoolOff.quoteMint))      IErr.mintMismatch

  -- Validate `InsReceipt` ownership & pool binding
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen receipt) == InsRecOff.size) Err.invalidAccountData
  let rData := AccountView.dataPtr receipt
  SolanaM.require ((← loadU32 rData InsRecOff.magic) == MAGIC_INS_RECPT) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (rData + InsRecOff.pool)  (AccountView.keyPtr pool))  IErr.poolMismatch
  SolanaM.require (← pubkeyEq (rData + InsRecOff.owner) (AccountView.keyPtr owner)) PErr.ownerMismatch

  let burnShares ← loadU64 ix.ptr 1
  SolanaM.require (burnShares > 0) PErr.invalidParams
  let curSh ← loadU64 rData InsRecOff.shares
  let totSh ← loadU64 pData InsPoolOff.totalShares
  SolanaM.require (curSh <= totSh) PErr.nonzeroState
  SolanaM.require (burnShares <= curSh) PErr.insufficientFunds
  SolanaM.require (totSh > 0) PErr.nonzeroState

  -- Enforce optional anti-JIT withdraw cooldown (exact full-precision UInt64 slot!)
  let cd ← loadU64 pData InsPoolOff.cooldownSlots
  if cd > 0 then
    let curSlot ← getClockSlot
    let depSlot ← loadU64 rData InsRecOff.lastDepositSlot
    let unlockSlot ← checkedAdd64 depSlot cd
    SolanaM.require (curSlot >= unlockSlot) IErr.cooldownActive

  -- Enforce the queued-withdrawal timer (bank-run resistance): burn ≤ pending and `curSlot ≥ unlock`.
  -- Also derives `capLimit = floor(burn * exitCapPayout / pending)`: rewards accrued after the request
  -- are capped (`UInt64.max` = no cap when the timer is disabled)
  -- Losses stay fully absorbed.
  let delay ← loadU64 pData InsPoolOff.withdrawDelaySlots
  let capLimit ← exitCapLimit rData delay burnShares

  -- Read live unencumbered `I = mkt.insurance` BEFORE CPI!
  -- If `mkt` was tombstoned & closed OR its pubkey was reused by a new live market with a
  -- different `marketId` (Issue #98 #4), treat `I = 0` so LPs can ALWAYS burn worthless shares
  -- (`payout = 0`, zero Core CPI) and reclaim `InsReceipt` rent!
  let ins ←
    if (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) &&
       (← AccountView.dataLen mkt) >= MktOff.size &&
       (← loadU32 (AccountView.dataPtr mkt) MktOff.magic) == MAGIC_MARKET &&
       (← loadU64 (AccountView.dataPtr mkt) MktOff.marketId) ==
         (← loadU64 pData InsPoolOff.marketId) then
      loadU64 (AccountView.dataPtr mkt) (poolCashOff kind)
    else pure 0

  -- Cash-only pro-rata payout (`payout <= ins` ALWAYS!)
  let livePayout ← mulDiv64 burnShares ins totSh
  let payout := if livePayout <= capLimit then livePayout else capLimit

  -- Checks-Effects-Interactions: burn shares BEFORE PDA-signed CPI!
  let newRecSh := curSh - burnShares
  let newTotSh := totSh - burnShares
  storeU64 rData InsRecOff.shares newRecSh
  let oldMin ← loadU64 rData InsRecOff.minShares
  let newMin := if newRecSh == 0 then 0 else if oldMin <= newRecSh then oldMin else newRecSh
  storeU64 rData InsRecOff.minShares newMin
  storeU64 pData InsPoolOff.totalShares newTotSh
  commitExitQueue rData delay burnShares capLimit

  if payout > 0 then
    SolanaM.require (← AccountView.isWritable dex) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable mkt) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable destTok) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable vaultPda) Err.invalidAccountData
    LeanSVM.Token2022.checkTokenOr2022ProgWithErr tokProg PErr.invalidTokenProg
    let accs7 ← stackAlloc 56
    storeU64 accs7 0  dex
    storeU64 accs7 8  mkt
    storeU64 accs7 16 pool
    storeU64 accs7 24 destTok
    storeU64 accs7 32 mint
    storeU64 accs7 40 vaultPda
    storeU64 accs7 48 tokProg
    let bump ← loadU8 pData InsPoolOff.bump
    cpiWithdrawInsurance percProg accs7 payout (AccountView.keyPtr mkt) (pData + InsPoolOff.cooldownSlots)
      (pData + InsPoolOff.withdrawDelaySlots) bump
      (poolWithdrawOp kind) (poolTag kind)
  log64 EVT_INS_WITHDRAW burnShares payout newTotSh ins


theorem zero_min_guard {α : Type} (payout : UInt64) (k : Unit → SolanaM α) :
    (SolanaM.require (payout >= 0) IErr.minPayoutNotMet >>= k) = k () := by
  funext t
  rw [bind_same (guard (decide_eq_true (UInt64.zero_le (a := payout))))]

/-- Exact legacy equivalence, including successes, errors, events, memory and CPI behavior. -/
theorem handleWithdrawK_legacy9_minPayout_zero (kind : UInt8) (input : Ptr) (s : SvmState)
    (n : UInt64) (pool : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (parsed : parseIxOnly input s = .ok (n, pool, ix, progId) s) (legacy : ix.len ≠ 17) :
    handleWithdrawK kind input s = legacyWithdrawK kind input s := by
  unfold handleWithdrawK legacyWithdrawK
  simp only [bind_same parsed]
  simp only [beq_iff_eq, legacy, ↓reduceIte, pure_bind, zero_min_guard]

/-- Constructive 17-byte execution through compiled Core and SPL/Token-2022, with exact burns and payment. -/
theorem handleWithdrawK_17byte_constructive {kind : UInt8} {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : EndToEndPoolHyps kind s input n pool receipt owner dex mkt destTok mint vault tokProg
      percProg progId ix ins) (length : ix.len = 17) :
    ix.len = 17 ∧ WdPayConcl kind s input pool receipt mkt destTok vault ix ins :=
  ⟨length, handleWithdrawK_end_to_end H⟩

/-- The insurance specialization uses the same compiled final-payout guard. -/
theorem handleWithdrawInsurance_minPayout_priced {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : WithdrawPreconditions 0 s input n pool receipt owner dex mkt destTok mint vault tokProg
      percProg progId ix ins) {t : SvmState} (length : ix.len = 17)
    (run : handleWithdrawK 0 input s = .ok () t) :
    (s.readU64 (ix.ptr + 9)).toNat ≤ wdPayNat s ix pool.dataPtr receipt.dataPtr ins :=
  handleWithdrawK_minPayout_priced H length run

/-- The insurance pool succeeds with exact share burns and SPL/Token-2022 payment. -/
theorem handleWithdrawInsurance_17byte_constructive {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : EndToEndPoolHyps 0 s input n pool receipt owner dex mkt destTok mint vault tokProg
      percProg progId ix ins) (length : ix.len = 17) :
    ix.len = 17 ∧ WdPayConcl 0 s input pool receipt mkt destTok vault ix ins :=
  handleWithdrawK_17byte_constructive H length

/-- The buffer specialization uses the same compiled final-payout guard. -/
theorem handleWithdrawBuffer_minPayout_priced {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : WithdrawPreconditions 1 s input n pool receipt owner dex mkt destTok mint vault tokProg
      percProg progId ix ins) {t : SvmState} (length : ix.len = 17)
    (run : handleWithdrawK 1 input s = .ok () t) :
    (s.readU64 (ix.ptr + 9)).toNat ≤ wdPayNat s ix pool.dataPtr receipt.dataPtr ins :=
  handleWithdrawK_minPayout_priced H length run

/-- The buffer pool succeeds with exact share burns and SPL/Token-2022 payment. -/
theorem handleWithdrawBuffer_17byte_constructive {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : EndToEndPoolHyps 1 s input n pool receipt owner dex mkt destTok mint vault tokProg
      percProg progId ix ins) (length : ix.len = 17) :
    ix.len = 17 ∧ WdPayConcl 1 s input pool receipt mkt destTok vault ix ins :=
  handleWithdrawK_17byte_constructive H length

/-- The public pool-kind-dispatching withdrawal enforces the same minimum. -/
theorem handleWithdraw_minPayout_priced {kind : UInt8} {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : WithdrawPreconditions kind s input n pool receipt owner dex mkt destTok mint vault tokProg
      percProg progId ix ins) {t : SvmState} (length : ix.len = 17)
    (peek : peekPoolKind input s = .ok kind s) (run : handleWithdraw input s = .ok () t) :
    (s.readU64 (ix.ptr + 9)).toNat ≤ wdPayNat s ix pool.dataPtr receipt.dataPtr ins := by
  exact handleWithdrawK_minPayout_priced H length
    (Percolator.Verify.TypedInsuranceSpecs.runOfPoolKind peek run)

/-- The public dispatcher propagates error 515 and preserves every account byte. -/
theorem handleWithdraw_rejects_below_minPayout {kind : UInt8} {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : WithdrawPreconditions kind s input n pool receipt owner dex mkt destTok mint vault tokProg
      percProg progId ix ins) (length : ix.len = 17)
    (peek : peekPoolKind input s = .ok kind s)
    (below : wdPayNat s ix pool.dataPtr receipt.dataPtr ins < (s.readU64 (ix.ptr + 9)).toNat) :
    ∃ tCheck, handleWithdraw input s = .err IErr.minPayoutNotMet tCheck ∧
      MemStackOr s tCheck (fun _ => False) := by
  obtain ⟨tCheck, fail, frame, _, _⟩ := handleWithdrawK_rejects_below_minPayout H length below
  refine ⟨tCheck, ?_, frame⟩
  unfold handleWithdraw
  rw [bind_same peek]
  exact fail

/-- Constructive 17-byte execution also reaches the public pool-kind dispatcher. -/
theorem handleWithdraw_17byte_constructive {kind : UInt8} {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : EndToEndPoolHyps kind s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins)
    (length : ix.len = 17)
    (kindByte : s.readU8 (pool.dataPtr + InsPoolOff.poolKind) = kind) :
  ix.len = 17 ∧ ∃ sPost, handleWithdraw input s = .ok () sPost ∧
    sPost.readU64 (pool.dataPtr + InsPoolOff.totalShares) =
      s.readU64 (pool.dataPtr + InsPoolOff.totalShares) - s.readU64 (ix.ptr + 1) ∧
    sPost.readU64 (receipt.dataPtr + InsRecOff.shares) =
      s.readU64 (receipt.dataPtr + InsRecOff.shares) - s.readU64 (ix.ptr + 1) ∧
    (0 < wdPayNat s ix pool.dataPtr receipt.dataPtr ins → ∃ payout : UInt64,
      payout.toNat = wdPayNat s ix pool.dataPtr receipt.dataPtr ins ∧
      splBalance sPost destTok = splBalance s destTok + payout ∧
      splBalance sPost vault = splBalance s vault - payout ∧
      sPost.readU64 (mkt.dataPtr + poolCashOff kind) = s.readU64 (mkt.dataPtr + poolCashOff kind) - payout) :=
  ⟨length, handleWithdraw_end_to_end H kindByte⟩

#print axioms handleWithdrawK_minPayout_enforced
#print axioms handleWithdrawK_minPayout_priced
#print axioms handleWithdrawK_rejects_below_minPayout
#print axioms handleWithdrawK_legacy9_minPayout_zero
#print axioms handleWithdrawK_17byte_constructive
#print axioms handleWithdraw_minPayout_enforced
#print axioms handleWithdrawInsurance_minPayout_enforced
#print axioms handleWithdrawBuffer_minPayout_enforced
#print axioms handleWithdraw_minPayout_priced
#print axioms handleWithdraw_rejects_below_minPayout
#print axioms handleWithdrawInsurance_17byte_constructive
#print axioms handleWithdrawBuffer_17byte_constructive
#print axioms handleWithdraw_17byte_constructive

end Percolator.Verify.TypedInsWithdrawMinPayout

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsWithdrawMinPayout."
