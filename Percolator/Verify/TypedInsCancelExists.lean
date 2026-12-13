import Percolator.Verify.TypedInsRequestCloseExists
import Percolator.Verify.TypedInsuranceSpecs
import Percolator.Verify.TypedShareLedgerOps

/-!
Constructive forward execution of `InsuranceModule.handleCancelWithdraw` (Op 5)
and its `InsuranceModule.dispatch` entry point. Cancellation is kind-independent
and requires neither a pool account nor positive pending shares.
-/

namespace Percolator.Verify.TypedInsCancelExists

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner
  requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxForward
  LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open Percolator Percolator.InsuranceModule
open Percolator.Verify.TypedInsWithdrawExists
open Percolator.Verify.TypedReduceOnlyForwardStep (seq)
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)

/-- Hypotheses for `handleCancelWithdraw_exists`: parsed two-account input,
    handler guards, receipt memory bounds, and clock stack room/alignment. -/
structure InsCancelHyps (s : SvmState) (input : Ptr) (receipt owner : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) : Prop where
  parsed : Input.parseStrict2 input PErr.aliasedAccounts s =
    .ok (receipt, owner, ix, progId) s
  wRec : (s.readU8 (receipt + ABI.accIsWritableOffset) != 0) = true
  signer : (s.readU8 (owner + ABI.accIsSignerOffset) != 0) = true
  ownRec : decide (readPubkey s receipt.ownerPtr = readPubkey s progId) = true
  lenRec : (s.readU64 (receipt + ABI.accDataLenOffset) == InsRecOff.size) = true
  magic : (s.readU32 (receipt.dataPtr + InsRecOff.magic) == MAGIC_INS_RECPT) = true
  ownKey : decide (readPubkey s (receipt.dataPtr + InsRecOff.owner) =
    readPubkey s owner.keyPtr) = true
  layRec : inAccMem receipt.dataPtr 136
  room : StackRoom s 41
  align : s.stackSp.toNat % 8 = 0

/-- Post-state of `handleCancelWithdraw`: all four exit-queue words cleared,
    `startSlot` reset to `s.slot`, `shares` preserved, and tight receipt footprint. -/
structure InsCancelPost (s t : SvmState) (rData : Ptr) : Prop where
  pend0 : t.readU64 (rData + InsRecOff.pendingWithdrawShares) = 0
  req0 : t.readU64 (rData + InsRecOff.withdrawRequestSlot) = 0
  unl0 : t.readU64 (rData + InsRecOff.withdrawUnlockSlot) = 0
  cap0 : t.readU64 (rData + InsRecOff.exitCapPayout) = 0
  start : t.readU64 (rData + InsRecOff.startSlot) = s.slot
  shares : t.readU64 (rData + InsRecOff.shares) = s.readU64 (rData + InsRecOff.shares)
  frame : MemStackOr s t (inSpan (rData + InsRecOff.pendingWithdrawShares) 40)

/-- The five queue/timer stores followed by the cancellation log tail always succeed. -/
theorem ins_cancel_writes (rData curSlot : Ptr) (w : SvmState) :
    ∃ t, (do
      storeU64 rData InsRecOff.pendingWithdrawShares 0
      storeU64 rData InsRecOff.withdrawRequestSlot 0
      storeU64 rData InsRecOff.withdrawUnlockSlot 0
      storeU64 rData InsRecOff.exitCapPayout 0
      storeU64 rData InsRecOff.startSlot curSlot
      log64 EVT_INS_CANCEL_WITHDRAW curSlot 0 0 0) w = .ok () t := by
  let w1 := w.writeU64 (rData + InsRecOff.pendingWithdrawShares) 0
  let w2 := w1.writeU64 (rData + InsRecOff.withdrawRequestSlot) 0
  let w3 := w2.writeU64 (rData + InsRecOff.withdrawUnlockSlot) 0
  let w4 := w3.writeU64 (rData + InsRecOff.exitCapPayout) 0
  let w5 := w4.writeU64 (rData + InsRecOff.startSlot) curSlot
  have h1 : storeU64 rData InsRecOff.pendingWithdrawShares 0 w = .ok () w1 :=
    TypedInsWithdrawExists.store_run
  have h2 : storeU64 rData InsRecOff.withdrawRequestSlot 0 w1 = .ok () w2 :=
    TypedInsWithdrawExists.store_run
  have h3 : storeU64 rData InsRecOff.withdrawUnlockSlot 0 w2 = .ok () w3 :=
    TypedInsWithdrawExists.store_run
  have h4 : storeU64 rData InsRecOff.exitCapPayout 0 w3 = .ok () w4 :=
    TypedInsWithdrawExists.store_run
  have h5 : storeU64 rData InsRecOff.startSlot curSlot w4 = .ok () w5 :=
    TypedInsWithdrawExists.store_run
  have hlog := (fwd_log64 EVT_INS_CANCEL_WITHDRAW curSlot 0 0 0 w5).run
  exact ⟨_, bind_step h1 (bind_step h2 (bind_step h3 (bind_step h4 (bind_step h5 hlog))))⟩

/-- Extract `InsCancelPost` from any successful `handleCancelWithdraw` run satisfying `H`. -/
theorem ins_cancel_post {s t : SvmState} {input : Ptr} {receipt owner : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (H : InsCancelHyps s input receipt owner ix progId)
    (hrun : InsuranceModule.handleCancelWithdraw input s = .ok () t) :
    InsCancelPost s t receipt.dataPtr := by
  have lo : 40 < s.stackSp.toNat := by
    have h := H.room.1
    omega
  have hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat := H.room.2
  obtain ⟨r1, o1, ix1, pid1, hp1, _, _, hres⟩ :=
    TypedInsuranceSpecs.compiled_cancelWithdraw_resets_start_slot lo hi hrun
  rw [H.parsed] at hp1
  cases hp1
  obtain ⟨r2, o2, ix2, pid2, hp2, _, _, _, _, heff⟩ :=
    TypedShareLedgerOps.ins_cancel_effect H.room.1 hi hrun
  rw [H.parsed] at hp2
  cases hp2
  have hsz : InsRecOff.size.toNat = 136 := rfl
  have hlay : inAccMem receipt.dataPtr InsRecOff.size.toNat := by
    rw [hsz]
    exact H.layRec
  obtain ⟨hp, hr, hu, hc, hs, hsh⟩ := hres hlay
  obtain ⟨hfr, _⟩ := heff hlay
  exact ⟨hp, hr, hu, hc, hs, hsh, hfr⟩

/-- Constructive forward execution of `InsuranceModule.handleCancelWithdraw` (Op 5). -/
theorem handleCancelWithdraw_exists {s : SvmState} {input : Ptr}
    {receipt owner : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (H : InsCancelHyps s input receipt owner ix progId) :
    ∃ t, InsuranceModule.handleCancelWithdraw input s = .ok () t ∧
      InsCancelPost s t receipt.dataPtr := by
  have hrun : ∃ t, InsuranceModule.handleCancelWithdraw input s = .ok () t ∧ True := by
    obtain ⟨hp, hwR, hsO, hoR, hlen, hmag, hown, _, hroom, halign⟩ := H
    unfold InsuranceModule.handleCancelWithdraw
    repeat svm_fwd_step using [fwd_of_eq hp]
    obtain ⟨curSlot, w, hclk, _, _, _, ⟨rfl, _⟩⟩ :=
      TypedInsWithdrawExists.Run.clock hroom halign
    obtain ⟨t, hw⟩ := ins_cancel_writes receipt.dataPtr s.slot w
    exact ⟨t, bind_step hclk hw, trivial⟩
  obtain ⟨t, ht, _⟩ := hrun
  exact ⟨t, ht, ins_cancel_post H ht⟩

/-- Constructive forward execution of `InsuranceModule.dispatch` on opcode `5`. -/
theorem ins_cancel_dispatch_exists {s : SvmState} {input : Ptr}
    {receipt owner : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} {n : UInt64}
    (H : InsCancelHyps s input receipt owner ix progId)
    (hIx : Input.parseIxOnly input s = .ok (n, receipt, ix, progId) s)
    (hLen : decide (ix.len ≥ 1) = true)
    (hop : s.readU8 (ix.ptr + 0) = 5) :
    ∃ t, InsuranceModule.dispatch input s = .ok () t ∧
      InsCancelPost s t receipt.dataPtr := by
  unfold InsuranceModule.dispatch
  refine seq (Q := fun r t => r = (n, receipt, ix, progId) ∧ s = t)
    ⟨(n, receipt, ix, progId), s, hIx, rfl, rfl⟩ ?_
  intro r t q
  obtain ⟨rfl, rfl⟩ := q
  refine seq (Q := fun _ t => s = t)
    ⟨(), s, TypedInsWithdrawExists.guard hLen, rfl⟩ ?_
  intro _ t ht
  obtain rfl := ht
  refine seq (Q := fun op t => op = s.readU8 (ix.ptr + 0) ∧ t = s)
    ⟨s.readU8 (ix.ptr + 0), s, (fwd_loadU8 ix.ptr 0 s).run, rfl, rfl⟩ ?_
  intro op t q2
  obtain ⟨rfl, rfl⟩ := q2
  rw [hop]
  simp only [show ((5 : UInt8) == 0) = false from rfl,
    show ((5 : UInt8) == 1) = false from rfl,
    show ((5 : UInt8) == 2) = false from rfl,
    show ((5 : UInt8) == 3) = false from rfl,
    show ((5 : UInt8) == 4) = false from rfl,
    show ((5 : UInt8) == 5) = true from rfl, ↓reduceIte]
  exact handleCancelWithdraw_exists H

end Percolator.Verify.TypedInsCancelExists

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsCancelExists."
#print axioms Percolator.Verify.TypedInsCancelExists.handleCancelWithdraw_exists
#print axioms Percolator.Verify.TypedInsCancelExists.ins_cancel_dispatch_exists
