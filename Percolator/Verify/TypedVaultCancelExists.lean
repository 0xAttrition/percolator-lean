import Percolator.Verify.TypedVaultWithdrawExists
import Percolator.Verify.TypedShareLedgerVault
import Percolator.Verify.TypedVaultAmmRewards

/-!
Constructive forward execution of `PercolatorVault.handleCancelWithdrawVault` (Op 6)
and its `PercolatorVault.dispatch` entry point.
-/

namespace Percolator.Verify.TypedVaultCancelExists

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner
  requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxForward
  LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open Percolator Percolator.PercolatorVault
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem inAccMem_sub)

private theorem bind_step {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {b : β} {s t u : SvmState}
    (h1 : m s = .ok a t) (h2 : f a t = .ok b u) : (m >>= f) s = .ok b u :=
  (bind_ok_iff ..).mpr ⟨a, t, h1, h2⟩

/-- Hypotheses for `handleCancelWithdrawVault_exists`: strict-3 parse, writable
    vault/receipt, owner signature, `checkPvVault` and receipt identity guards,
    account memory separation, clock stack room/alignment, and pending bound. -/
structure VaultCancelHyps (s : SvmState) (input : Ptr) (vault receipt owner : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) : Prop where
  parsed : Input.parseStrict3 input PErr.aliasedAccounts s =
    .ok (vault, receipt, owner, ix, progId) s
  wRec : (s.readU8 (receipt + ABI.accIsWritableOffset) != 0) = true
  wVault : (s.readU8 (vault + ABI.accIsWritableOffset) != 0) = true
  signer : (s.readU8 (owner + ABI.accIsSignerOffset) != 0) = true
  ownVault : decide (readPubkey s vault.ownerPtr = readPubkey s progId) = true
  lenVault : (s.readU64 (vault + ABI.accDataLenOffset) == PvOff.size) = true
  magVault : (s.readU32 (vault.dataPtr + PvOff.magic) == MAGIC_PVAULT) = true
  ownRec : decide (readPubkey s receipt.ownerPtr = readPubkey s progId) = true
  lenRec : (s.readU64 (receipt + ABI.accDataLenOffset) == PvRecOff.size) = true
  magRec : (s.readU32 (receipt.dataPtr + PvRecOff.magic) == MAGIC_PVREC) = true
  vaultKey : decide (readPubkey s (receipt.dataPtr + PvRecOff.vault) =
    readPubkey s vault.keyPtr) = true
  ownKey : decide (readPubkey s (receipt.dataPtr + PvRecOff.owner) =
    readPubkey s owner.keyPtr) = true
  layVaultHdr : inAccMem vault 88
  layVault : inAccMem vault.dataPtr 304
  layRec : inAccMem receipt.dataPtr 152
  disjVR : spansDisjoint vault.dataPtr PvOff.size receipt.dataPtr PvRecOff.size
  room : StackRoom s 41
  align : s.stackSp.toNat % 8 = 0
  pendLe : (s.readU64 (receipt.dataPtr + PvRecOff.pendingWithdrawShares)).toNat ≤
    (s.readU64 (vault.dataPtr + PvOff.totalPendingShares)).toNat

/-- Write footprint of `handleCancelWithdrawVault`: aggregate pending counter plus
    the receipt queue, timer, and accrual region (`bytes 88..152`). -/
def VaultCancelWall (vault receipt : AccountView) (x : Ptr) : Prop :=
  inSpan (vault.dataPtr + PvOff.totalPendingShares) 8 x ∨
  inSpan (receipt.dataPtr + PvRecOff.pendingWithdrawShares) 64 x

/-- Post-state of `handleCancelWithdrawVault`: all four exit-queue words cleared,
    `startSlot` reset to `s.slot`, receipt `shares` preserved, exact aggregate
    pending subtraction, and tight write footprint. -/
structure VaultCancelPost (s t : SvmState) (vault receipt : AccountView) : Prop where
  pend0 : t.readU64 (receipt.dataPtr + PvRecOff.pendingWithdrawShares) = 0
  req0 : t.readU64 (receipt.dataPtr + PvRecOff.withdrawRequestSlot) = 0
  unl0 : t.readU64 (receipt.dataPtr + PvRecOff.withdrawUnlockSlot) = 0
  cap0 : t.readU64 (receipt.dataPtr + PvRecOff.exitCapPayout) = 0
  start : t.readU64 (receipt.dataPtr + PvRecOff.startSlot) = s.slot
  shares : t.readU64 (receipt.dataPtr + PvRecOff.shares) =
    s.readU64 (receipt.dataPtr + PvRecOff.shares)
  totalPending : t.readU64 (vault.dataPtr + PvOff.totalPendingShares) =
    s.readU64 (vault.dataPtr + PvOff.totalPendingShares) -
      s.readU64 (receipt.dataPtr + PvRecOff.pendingWithdrawShares)
  totalPendingNat : (t.readU64 (vault.dataPtr + PvOff.totalPendingShares)).toNat +
    (s.readU64 (receipt.dataPtr + PvRecOff.pendingWithdrawShares)).toNat =
      (s.readU64 (vault.dataPtr + PvOff.totalPendingShares)).toNat
  frame : MemStackOr s t (VaultCancelWall vault receipt)

private theorem pvClock_iff (r : UInt64) (s t : SvmState) :
    PercolatorVault.getClockSlot s = .ok r t ↔ LeanSVM.getClockSlot s = .ok r t := by
  unfold PercolatorVault.getClockSlot LeanSVM.getClockSlot LeanSVM.getClock loadU64
  simp only [bind_ok_iff, stackAlloc_ok_iff, require_ok_iff, rawLoadU64_ok_iff,
    UInt64.add_zero]

/-- Forward execution of `PercolatorVault.getClockSlot` with stack-only frame. -/
theorem vault_cancel_clock (s : SvmState) (room : StackRoom s 41)
    (align : s.stackSp.toNat % 8 = 0) :
    ∃ w, PercolatorVault.getClockSlot s = .ok s.slot w ∧
      MemStackOr s w (fun _ => False) ∧ w.stackSp = s.stackSp - 40 := by
  obtain ⟨r, w, cert, rfl, hsp⟩ := fwd_getClockSlot s room align
  exact ⟨w, (pvClock_iff s.slot s w).mpr cert.run, cert.mem, hsp⟩

/-- Transport the writable flag and pending words across the clock step, execute
    `checkedSub64`, and store the decremented aggregate pending share count. -/
theorem vault_cancel_pending {s w : SvmState} {vault receipt : AccountView}
    (hFrame : MemStackOr s w (fun _ => False))
    (hVHdr : inAccMem vault 88)
    (hVData : inAccMem vault.dataPtr 304)
    (hRData : inAccMem receipt.dataPtr 152)
    (hwV : (s.readU8 (vault + ABI.accIsWritableOffset) != 0) = true)
    (hLe : (s.readU64 (receipt.dataPtr + PvRecOff.pendingWithdrawShares)).toNat ≤
      (s.readU64 (vault.dataPtr + PvOff.totalPendingShares)).toNat) :
    ∃ u, (do
      SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
      let vData := AccountView.dataPtr vault
      let oldPend ← loadU64 receipt.dataPtr PvRecOff.pendingWithdrawShares
      let curPend ← loadU64 vData PvOff.totalPendingShares
      let newPend ← checkedSub64 curPend oldPend
      storeU64 vData PvOff.totalPendingShares newPend) w = .ok () u := by
  have hWMem : inAccMem (vault + ABI.accIsWritableOffset) 1 :=
    inAccMem_sub hVHdr (off := ABI.accIsWritableOffset) (w := 1) (by decide)
  have hRMem : inAccMem (receipt.dataPtr + PvRecOff.pendingWithdrawShares) 8 :=
    inAccMem_sub hRData (off := PvRecOff.pendingWithdrawShares) (w := 8) (by decide)
  have hVMem : inAccMem (vault.dataPtr + PvOff.totalPendingShares) 8 :=
    inAccMem_sub hVData (off := PvOff.totalPendingShares) (w := 8) (by decide)
  have hwEq : w.readU8 (vault + ABI.accIsWritableOffset) =
      s.readU8 (vault + ABI.accIsWritableOffset) :=
    WireAuto.CpiBufAuto.readU8_outside_writes hFrame hWMem (fun _ _ h => h)
  have hrEq : w.readU64 (receipt.dataPtr + PvRecOff.pendingWithdrawShares) =
      s.readU64 (receipt.dataPtr + PvRecOff.pendingWithdrawShares) :=
    WireAuto.CpiBufAuto.readU64_outside_writes hFrame hRMem (fun _ _ h => h)
  have hvEq : w.readU64 (vault.dataPtr + PvOff.totalPendingShares) =
      s.readU64 (vault.dataPtr + PvOff.totalPendingShares) :=
    WireAuto.CpiBufAuto.readU64_outside_writes hFrame hVMem (fun _ _ h => h)
  have hIsW : AccountView.isWritable vault w = .ok true w := by
    unfold AccountView.isWritable
    rw [bind_ok_iff]
    refine ⟨w.readU8 (vault + ABI.accIsWritableOffset), w, (fwd_loadU8 ..).run, ?_⟩
    rw [pure_ok_iff, hwEq]
    exact ⟨hwV.symm, rfl⟩
  have hReq : SolanaM.require true Err.invalidAccountData w = .ok () w := rfl
  have hLeW : (w.readU64 (receipt.dataPtr + PvRecOff.pendingWithdrawShares)).toNat ≤
      (w.readU64 (vault.dataPtr + PvOff.totalPendingShares)).toNat := by
    rw [hrEq, hvEq]
    exact hLe
  have hSub := checkedSub64_succeeds (w.readU64 (vault.dataPtr + PvOff.totalPendingShares))
    (w.readU64 (receipt.dataPtr + PvRecOff.pendingWithdrawShares)) Err.arithmeticOverflow w hLeW
  let newP := w.readU64 (vault.dataPtr + PvOff.totalPendingShares) -
    w.readU64 (receipt.dataPtr + PvRecOff.pendingWithdrawShares)
  have hSt : storeU64 vault.dataPtr PvOff.totalPendingShares newP w =
      .ok () (w.writeU64 (vault.dataPtr + PvOff.totalPendingShares) newP) := rfl
  refine ⟨_, bind_step hIsW (bind_step hReq (bind_step (fwd_loadU64 ..).run
    (bind_step (fwd_loadU64 ..).run (bind_step hSub hSt))))⟩

/-- Execute `accruePvReceipt` followed by clearing the four queue words and
    resetting `startSlot` to `curSlot`. -/
theorem vault_cancel_accrue (rData curSlot : Ptr) (u : SvmState)
    (hRData : inAccMem rData 152) :
    ∃ t, (do
      accruePvReceipt rData curSlot
      storeU64 rData PvRecOff.pendingWithdrawShares 0
      storeU64 rData PvRecOff.withdrawRequestSlot 0
      storeU64 rData PvRecOff.withdrawUnlockSlot 0
      storeU64 rData PvRecOff.exitCapPayout 0
      storeU64 rData PvRecOff.startSlot curSlot) u = .ok () t := by
  obtain ⟨u1, hAcc, _, _⟩ := TypedVaultWithdrawExists.accrue_ex rData curSlot u hRData
  let u2 := u1.writeU64 (rData + PvRecOff.pendingWithdrawShares) 0
  let u3 := u2.writeU64 (rData + PvRecOff.withdrawRequestSlot) 0
  let u4 := u3.writeU64 (rData + PvRecOff.withdrawUnlockSlot) 0
  let u5 := u4.writeU64 (rData + PvRecOff.exitCapPayout) 0
  let u6 := u5.writeU64 (rData + PvRecOff.startSlot) curSlot
  have s1 : storeU64 rData PvRecOff.pendingWithdrawShares 0 u1 = .ok () u2 := rfl
  have s2 : storeU64 rData PvRecOff.withdrawRequestSlot 0 u2 = .ok () u3 := rfl
  have s3 : storeU64 rData PvRecOff.withdrawUnlockSlot 0 u3 = .ok () u4 := rfl
  have s4 : storeU64 rData PvRecOff.exitCapPayout 0 u4 = .ok () u5 := rfl
  have s5 : storeU64 rData PvRecOff.startSlot curSlot u5 = .ok () u6 := rfl
  exact ⟨u6, bind_step hAcc (bind_step s1 (bind_step s2 (bind_step s3 (bind_step s4 s5))))⟩

/-- Extract `VaultCancelPost` from any successful `handleCancelWithdrawVault` run. -/
theorem vault_cancel_post {s t : SvmState} {input : Ptr} {vault receipt owner : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (H : VaultCancelHyps s input vault receipt owner ix progId)
    (hrun : PercolatorVault.handleCancelWithdrawVault input s = .ok () t) :
    VaultCancelPost s t vault receipt := by
  have lo : 40 < s.stackSp.toNat := by
    have h := H.room.1
    omega
  have hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat := H.room.2
  obtain ⟨v1, r1, o1, ix1, pid1, hp1, _, _, _, hres⟩ :=
    TypedVaultAmmRewards.compiled_pv_cancelWithdraw_resets_start_slot lo hi hrun
  rw [H.parsed] at hp1
  cases hp1
  obtain ⟨v2, r2, o2, ix2, pid2, hp2, _, _, _, _, _, _, _, _, heff⟩ :=
    TypedShareLedgerVault.vault_cancel_effect H.room.1 hi hrun
  rw [H.parsed] at hp2
  cases hp2
  have hvSpan : SpanValid vault.dataPtr PvOff.size := by
    show inAccMem vault.dataPtr PvOff.size.toNat
    rw [show PvOff.size.toNat = 304 from rfl]
    exact H.layVault
  have hrSpan : SpanValid receipt.dataPtr PvRecOff.size := by
    show inAccMem receipt.dataPtr PvRecOff.size.toNat
    rw [show PvRecOff.size.toNat = 152 from rfl]
    exact H.layRec
  have hHdrHi : STACK_MEM_HI.toNat ≤ (vault + ABI.accIsWritableOffset).toNat := by
    have hSub := inAccMem_sub H.layVaultHdr (off := ABI.accIsWritableOffset) (w := 1) (by decide)
    have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hLo := hSub.1
    omega
  obtain ⟨hp, hr, hu, hc, hs⟩ := hres hrSpan
  obtain ⟨_, hfr, _, hTotNat⟩ := heff hvSpan hrSpan H.disjVR hHdrHi
  have hShMem : inAccMem (receipt.dataPtr + PvRecOff.shares) 8 :=
    inAccMem_sub H.layRec (off := PvRecOff.shares) (w := 8) (by decide)
  have hShares : t.readU64 (receipt.dataPtr + PvRecOff.shares) =
      s.readU64 (receipt.dataPtr + PvRecOff.shares) := by
    refine WireAuto.CpiBufAuto.readU64_outside_writes hfr hShMem ?_
    intro x hx hw
    have hD := H.disjVR
    have eV := H.layVault.add_toNat (off := PvOff.totalPendingShares) (by decide)
    have eR1 := H.layRec.add_toNat (off := PvRecOff.shares) (by decide)
    have eR2 := H.layRec.add_toNat (off := PvRecOff.pendingWithdrawShares) (by decide)
    simp only [inSpan, spansDisjoint, PvOff.size, PvRecOff.size, PvOff.totalPendingShares,
      PvRecOff.shares, PvRecOff.pendingWithdrawShares, UInt64.reduceToNat] at hx hw hD eV eR1 eR2
    omega
  have hTotU64 : t.readU64 (vault.dataPtr + PvOff.totalPendingShares) =
      s.readU64 (vault.dataPtr + PvOff.totalPendingShares) -
        s.readU64 (receipt.dataPtr + PvRecOff.pendingWithdrawShares) := by
    apply UInt64.toNat_inj.mp
    rw [u64_sub_toNat_noWrap H.pendLe]
    omega
  exact ⟨hp, hr, hu, hc, hs, hShares, hTotU64, hTotNat, hfr⟩

/-- Constructive forward execution of `PercolatorVault.handleCancelWithdrawVault` (Op 6). -/
theorem handleCancelWithdrawVault_exists {s : SvmState} {input : Ptr}
    {vault receipt owner : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (H : VaultCancelHyps s input vault receipt owner ix progId) :
    ∃ t, PercolatorVault.handleCancelWithdrawVault input s = .ok () t ∧
      VaultCancelPost s t vault receipt := by
  have hrun : ∃ t, PercolatorVault.handleCancelWithdrawVault input s = .ok () t ∧ True := by
    obtain ⟨hp, hwR, hwV, hsO, hoV, hlV, hmV, hoR, hlR, hmR, hvK, hoK, hVH, hVD, hRD,
      _, hroom, halign, hLe⟩ := H
    unfold PercolatorVault.handleCancelWithdrawVault checkPvVault
    repeat svm_fwd_step using [fwd_of_eq hp]
    obtain ⟨w, hclk, hFr, _⟩ := vault_cancel_clock s hroom halign
    obtain ⟨u, hPend⟩ := vault_cancel_pending hFr hVH hVD hRD hwV hLe
    obtain ⟨t, hAcc⟩ := vault_cancel_accrue receipt.dataPtr s.slot u hRD
    have hTail : (do
      SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
      let vData := AccountView.dataPtr vault
      let oldPend ← loadU64 receipt.dataPtr PvRecOff.pendingWithdrawShares
      let curPend ← loadU64 vData PvOff.totalPendingShares
      let newPend ← checkedSub64 curPend oldPend
      storeU64 vData PvOff.totalPendingShares newPend
      accruePvReceipt receipt.dataPtr s.slot
      storeU64 receipt.dataPtr PvRecOff.pendingWithdrawShares 0
      storeU64 receipt.dataPtr PvRecOff.withdrawRequestSlot 0
      storeU64 receipt.dataPtr PvRecOff.withdrawUnlockSlot 0
      storeU64 receipt.dataPtr PvRecOff.exitCapPayout 0
      storeU64 receipt.dataPtr PvRecOff.startSlot s.slot) w = .ok () t := by
      have hAssoc := bind_step (f := fun _ => do
        accruePvReceipt receipt.dataPtr s.slot
        storeU64 receipt.dataPtr PvRecOff.pendingWithdrawShares 0
        storeU64 receipt.dataPtr PvRecOff.withdrawRequestSlot 0
        storeU64 receipt.dataPtr PvRecOff.withdrawUnlockSlot 0
        storeU64 receipt.dataPtr PvRecOff.exitCapPayout 0
        storeU64 receipt.dataPtr PvRecOff.startSlot s.slot) hPend hAcc
      simpa only [bind_assoc] using hAssoc
    exact ⟨t, bind_step hclk hTail, trivial⟩
  obtain ⟨t, ht, _⟩ := hrun
  exact ⟨t, ht, vault_cancel_post H ht⟩

/-- Constructive forward execution of `PercolatorVault.dispatch` on opcode `6`. -/
theorem vault_cancel_dispatch_exists {s : SvmState} {input : Ptr}
    {vault receipt owner : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} {n : UInt64}
    (H : VaultCancelHyps s input vault receipt owner ix progId)
    (hIx : Input.parseIxOnly input s = .ok (n, vault, ix, progId) s)
    (hLen : decide (ix.len ≥ 1) = true)
    (hop : s.readU8 (ix.ptr + 0) = 6) :
    ∃ t, PercolatorVault.dispatch input s = .ok () t ∧
      VaultCancelPost s t vault receipt := by
  obtain ⟨t, hrun, hpost⟩ := handleCancelWithdrawVault_exists H
  refine ⟨t, ?_, hpost⟩
  unfold PercolatorVault.dispatch
  simp only [bind_ok_iff, require_ok_iff, loadU8_ok_iff, beq_iff_eq]
  refine ⟨(n, vault, ix, progId), s, hIx, (), s, ⟨hLen, rfl⟩, 6, s, ⟨hop.symm, rfl⟩, ?_⟩
  simp only [show ((6 : UInt8) = 0) ↔ False from by decide,
    show ((6 : UInt8) = 1) ↔ False from by decide,
    show ((6 : UInt8) = 2) ↔ False from by decide,
    show ((6 : UInt8) = 3) ↔ False from by decide,
    show ((6 : UInt8) = 4) ↔ False from by decide,
    show ((6 : UInt8) = 5) ↔ False from by decide, ↓reduceIte]
  exact hrun

end Percolator.Verify.TypedVaultCancelExists

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultCancelExists."
#print axioms Percolator.Verify.TypedVaultCancelExists.handleCancelWithdrawVault_exists
#print axioms Percolator.Verify.TypedVaultCancelExists.vault_cancel_dispatch_exists
