import Percolator.Verify.TypedWithdrawQueueNi
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.TypedWithdrawQueueNiAgave
open LeanSVM LeanSVM.Verify Percolator

/-- The protected receipt account `rKey` stores owner key `pOwner` at data offset `off`. -/
def OwnedReceipt (c : Chain) (rKey pOwner : Pubkey) (off : UInt64) : Prop :=
  ∃ a, c.accts rKey = some a ∧ off.toNat + 32 ≤ a.data.size ∧ byteArrayReadPubkey a.data off.toNat = pOwner

/-- The receipt account `rKey` is initialized: its magic word (at `mOff`) is nonzero. -/
def InitReceipt (c : Chain) (rKey : Pubkey) (mOff : UInt64) : Prop :=
  ∃ a, c.accts rKey = some a ∧ mOff.toNat + 4 ≤ a.data.size ∧ byteArrayReadU32 a.data mOff.toNat ≠ 0

/-- Generic bridge: a handler that found the signer slot `o` equal to the owner stored in receipt slot `r`
forces that owner into the transaction's signer list. -/
theorem owner_signed {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {p : Pubkey}
    {k : Nat} (b : TxSlotBundle c metas sg ix p k) {r o : Fin k} (hr : b.nonDup r = true) (ho : b.nonDup o = true)
    {rKey pOwner : Pubkey} {off : UInt64} (hK : b.key r = rKey) (hO : OwnedReceipt c rKey pOwner off)
    (hSig : b.sPre.readU8 (b.slotPtr o.val + ABI.accIsSignerOffset) ≠ 0)
    (hEq : readPubkey b.sPre (b.dataPtr r.val + off) = readPubkey b.sPre (AccountView.keyPtr (b.slotPtr o.val))) :
    pOwner ∈ sg := by
  obtain ⟨a, ha, hfit, hrd⟩ := hO
  have hj := Nat.lt_of_lt_of_le r.isLt b.hLen
  have hA : c.accts (metas[r.val]'hj).key = some a := by
    rw [show (metas[r.val]'hj).key = rKey from hK]
    exact ha
  have h1 := ChainLiveness.serializeTx_slot_readPubkey_at c metas sg ix p b.hB hj (b.hNonDup r hr) hA off hfit
  have h2 := (b.slot_info ho).2.2.2.1
  have h3 := (b.slot_info ho).2.2.2.2.2.2.2.1
  have h4 := h3.mp hSig
  rw [← hrd, ← h1]
  change _ = _ at hEq
  exact (hEq.trans h2) ▸ h4


/-- `rKey` is the key of account meta number `n`. -/
abbrev KeyAt (metas : List TxAccMeta) (n : Nat) (rKey : Pubkey) : Prop := (metas[n]?).map TxAccMeta.key = some rKey

theorem key_of {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {p : Pubkey} {k n : Nat}
    (b : TxSlotBundle c metas sg ix p k) (h : n < k) {rKey : Pubkey} (hr : KeyAt metas n rKey) :
    b.key ⟨n, h⟩ = rKey := by
  simpa [KeyAt, TxSlotBundle.key, TxSlotBundle.accMeta, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le h b.hLen)] using hr

/-- Serialization resets the stack pointer, so the handlers' stack-pointer side conditions hold. -/
theorem spHi (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (p : Pubkey) :
    (serializeTx c metas sg ix p).stackSp.toNat ≤ STACK_MEM_HI.toNat :=
  Nat.le_of_eq (congrArg UInt64.toNat (serializeTx_resets_runtime c metas sg ix p).1)

theorem spLo (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (p : Pubkey) {n : Nat}
    (h : n < STACK_MEM_HI.toNat) : n < (serializeTx c metas sg ix p).stackSp.toNat :=
  (congrArg UInt64.toNat (serializeTx_resets_runtime c metas sg ix p).1).symm ▸ h

/-- Cursor-walking handlers (`parseIxOnly` + `nextCursor`) reading receipt = slot 1, owner = slot 2. -/
theorem owner_signed_cursor {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {p : Pubkey}
    (hCpi : VerifyCpiHandler) (bounds : AgaveTxBounds c metas sg ix) {n : UInt64}
    {vault receipt owner : AccountView} {ixs : LeanSVM.ByteSlice}
    {pid : Ptr} (hp : Input.parseIxOnly ACC_MEM_LO (serializeTxWithCpi c metas sg ix p hCpi) =
      .ok (n, vault, ixs, pid) (serializeTxWithCpi c metas sg ix p hCpi)) (hn : (3 : UInt64) ≤ n)
    (c1 : vault.nextCursor (serializeTxWithCpi c metas sg ix p hCpi) =
      .ok receipt (serializeTxWithCpi c metas sg ix p hCpi))
    (c2 : AccountView.nextCursor receipt (serializeTxWithCpi c metas sg ix p hCpi) =
      .ok owner (serializeTxWithCpi c metas sg ix p hCpi))
    (m1 : (serializeTxWithCpi c metas sg ix p hCpi).readU8 receipt = ABI.nonDupMarker)
    (m2 : (serializeTxWithCpi c metas sg ix p hCpi).readU8 owner = ABI.nonDupMarker)
    {rKey pOwner : Pubkey} {off : UInt64} (hr : KeyAt metas 1 rKey) (hO : OwnedReceipt c rKey pOwner off)
    :
    ((serializeTxWithCpi c metas sg ix p hCpi).readU8 (owner + ABI.accIsSignerOffset) ≠ 0 →
      readPubkey (serializeTxWithCpi c metas sg ix p hCpi) (receipt.dataPtr + off) =
        readPubkey (serializeTxWithCpi c metas sg ix p hCpi) owner.keyPtr → pOwner ∈ sg) ∧
      ∀ mOff, InitReceipt c rKey mOff →
        (serializeTxWithCpi c metas sg ix p hCpi).readU32 (receipt.dataPtr + mOff) ≠ 0 := by
  have V := serializeTxWithCpi_valid_input_of_bounds c metas sg ix p hCpi bounds
  have chain := DispatchAuto.AccountCursorChain.of_valid V
  rw [chain.parse] at hp
  simp only [SvmStep.ok.injEq, Prod.mk.injEq, and_true] at hp
  obtain ⟨hn', rfl, -, -⟩ := hp
  have hL : 3 ≤ metas.length := by
    have h3 := UInt64.le_iff_toNat_le.mp hn
    have h255 := bounds.1
    rw [← hn', UInt64.toNat_ofNat', txAccSpecs_length, Nat.mod_eq_of_lt (by omega)] at h3
    exact h3
  have l : ∀ i, i < 3 → i < (txAccSpecs c metas sg).length := fun i hi => by
    rw [txAccSpecs_length]
    omega
  have r1 := (SvmStep.ok.inj (c1.symm.trans (chain.next 0 (l 0 (by omega))))).1
  have r2 := (SvmStep.ok.inj (c2.symm.trans (r1 ▸ chain.next 1 (l 1 (by omega))))).1
  subst r1 r2
  have nd (i : Fin 3) (h : (serializeTxWithCpi c metas sg ix p hCpi).readU8
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i.val) = ABI.nonDupMarker) :
      (mkCanonBundle (progId := p) (k := 3) bounds hL).nonDup i = true := by
    rw [serializeTxWithCpi_readU8] at h
    have := nonDup_of_marker_on_validInput (mkCanonBundle (progId := p) (k := 3) bounds hL).validInput
      (by rw [TxSlotBundle.specs, txAccSpecs_length]
          omega) h
    simpa [mkCanonBundle, TxSlotBundle.specs] using this
  refine ⟨fun hs he => ?_, fun mOff ⟨a, ha, hfit, hne⟩ => ?_⟩
  · rw [serializeTxWithCpi_readU8] at hs
    simp only [serializeTxWithCpi_readPubkey] at he
    exact owner_signed (mkCanonBundle (progId := p) (k := 3) bounds hL) (r := 1) (o := 2) (nd 1 m1)
      (nd 2 m2) (key_of _ (by decide) hr) hO hs he
  have hj : 1 < metas.length := by omega
  have hA : c.accts (metas[1]'hj).key = some a := by
    rw [show (metas[1]'hj).key = rKey from key_of (mkCanonBundle (progId := p) (k := 3) bounds hL) (by decide) hr]
    exact ha
  rw [serializeTxWithCpi_readU32, ChainLiveness.serializeTx_slot_readU32_at c metas sg ix p bounds hj
    ((mkCanonBundle (progId := p) (k := 3) bounds hL).hNonDup 1 (nd 1 m1)) hA mOff hfit]
  exact hne

section Reject
open InsuranceModule TypedWithdrawQueueNi

/-- Insurance Op 3 (`CloseReceipt`): no transaction lacking the receipt owner's signature can close `rKey`. -/
theorem insClose_requires_owner_signer {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {p : Pubkey} {post : SvmState} {rKey pOwner : Pubkey} (bounds : AgaveTxBounds c metas sg ix)
    (hr : KeyAt metas 0 rKey) (hO : OwnedReceipt c rKey pOwner InsRecOff.owner)
    (run : handleCloseReceipt ACC_MEM_LO (serializeTx c metas sg ix p) = .ok () post) : pOwner ∈ sg := by
  obtain ⟨receipt, owner, _, _, hp, hs, he, -⟩ := insClose_receipt_ni (spHi c metas sg ix p) run
  obtain ⟨-, b, hnd, rfl, rfl, -⟩ := unpack2_bundle bounds hp
  exact owner_signed b (r := 0) (o := 1) (hnd _) (hnd _) (key_of b (by decide) hr) hO hs he

/-- Insurance Op 5 (`CancelWithdraw`). -/
theorem insCancel_requires_owner_signer {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {p : Pubkey} {post : SvmState} {rKey pOwner : Pubkey} (bounds : AgaveTxBounds c metas sg ix)
    (hr : KeyAt metas 0 rKey) (hO : OwnedReceipt c rKey pOwner InsRecOff.owner)
    (run : handleCancelWithdraw ACC_MEM_LO (serializeTx c metas sg ix p) = .ok () post) : pOwner ∈ sg := by
  obtain ⟨receipt, owner, _, _, hp, hs, he, -⟩ :=
    insCancel_receipt_ni (spLo c metas sg ix p (by decide)) (spHi c metas sg ix p) run
  obtain ⟨-, b, hnd, rfl, rfl, -⟩ := unpack2_bundle bounds hp
  exact owner_signed b (r := 0) (o := 1) (hnd _) (hnd _) (key_of b (by decide) hr) hO hs he

/-- Insurance Op 4 (`RequestWithdraw`), either pool kind. -/
theorem insRequest_requires_owner_signer {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {p : Pubkey} {post : SvmState} {rKey pOwner : Pubkey} {k : UInt8} (bounds : AgaveTxBounds c metas sg ix)
    (hr : KeyAt metas 1 rKey) (hO : OwnedReceipt c rKey pOwner InsRecOff.owner)
    (run : handleRequestWithdrawK k ACC_MEM_LO (serializeTx c metas sg ix p) = .ok () post) : pOwner ∈ sg := by
  obtain ⟨pool, receipt, owner, mkt, _, _, hp, hs, he, -⟩ :=
    insRequest_receipt_ni (spLo c metas sg ix p (by decide)) (spHi c metas sg ix p) run
  obtain ⟨-, b, hnd, rfl, rfl, rfl, rfl, -⟩ := unpack4_bundle bounds hp
  exact owner_signed b (r := 1) (o := 2) (hnd _) (hnd _) (key_of b (by decide) hr) hO hs he

/-- Vault Op 6 (`CancelWithdrawVault`). -/
theorem pvCancel_requires_owner_signer {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {p : Pubkey} {post : SvmState} {rKey pOwner : Pubkey} (bounds : AgaveTxBounds c metas sg ix)
    (hr : KeyAt metas 1 rKey) (hO : OwnedReceipt c rKey pOwner PercolatorVault.PvRecOff.owner)
    (run : PercolatorVault.handleCancelWithdrawVault ACC_MEM_LO (serializeTx c metas sg ix p) = .ok () post) :
    pOwner ∈ sg := by
  obtain ⟨vault, receipt, owner, _, _, hp, hs, he, -⟩ :=
    pvCancel_receipt_ni (spLo c metas sg ix p (by decide)) (spHi c metas sg ix p) run
  obtain ⟨-, b, hnd, rfl, rfl, rfl, -⟩ := unpack3_bundle bounds hp
  exact owner_signed b (r := 1) (o := 2) (hnd _) (hnd _) (key_of b (by decide) hr) hO hs he

open LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep PercolatorVault in
/-- Vault Op 5 (`RequestWithdrawVault`), under any CPI handler.
Both owner checks precede `loadFreshPvNav`, so the symbolic prefix suffices. -/
theorem pvRequest_requires_owner_signer {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {p : Pubkey} (hCpi : VerifyCpiHandler) {post : SvmState} {rKey pOwner : Pubkey}
    (bounds : AgaveTxBounds c metas sg ix)
    (hr : KeyAt metas 1 rKey) (hO : OwnedReceipt c rKey pOwner PvRecOff.owner)
    (run : handleRequestWithdrawVault ACC_MEM_LO (serializeTxWithCpi c metas sg ix p hCpi) = .ok () post) :
    pOwner ∈ sg := by
  unfold handleRequestWithdrawVault at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup]
  exact (owner_signed_cursor hCpi bounds hparse (UInt64.le_trans (by decide) hreq.1) hcursor hcursor_1
    hreq_2 hreq_3 hr hO).1
    hreq_6 hreq_16

open LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep in
/-- Vault Op 3 (`WithdrawVault`), under any CPI handler. -/
theorem pvWithdraw_requires_owner_signer {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {p : Pubkey} (hCpi : VerifyCpiHandler) {post : SvmState} {rKey pOwner : Pubkey}
    (bounds : AgaveTxBounds c metas sg ix)
    (hr : KeyAt metas 1 rKey) (hO : OwnedReceipt c rKey pOwner PercolatorVault.PvRecOff.owner)
    (run : PercolatorVault.handleWithdrawVault ACC_MEM_LO (serializeTxWithCpi c metas sg ix p hCpi) = .ok () post) :
    pOwner ∈ sg := by
  unfold PercolatorVault.handleWithdrawVault at run
  svm_symexec run using [PercolatorVault.checkPvVault, PercolatorVault.requireNonDup, PercolatorVault.checkSplTokenProg]
  exact (owner_signed_cursor hCpi bounds hparse (UInt64.le_trans (by decide) hreq.1) hcursor hcursor_1
    hreq_2 hreq_3 hr hO).1
    hreq_12 (by with_reducible assumption)

open LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep in
/-- Insurance Op 2 (`Withdraw`), either pool kind, under any CPI handler. -/
theorem insWithdraw_requires_owner_signer {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {p : Pubkey} (hCpi : VerifyCpiHandler) {post : SvmState} {rKey pOwner : Pubkey} {k : UInt8}
    (bounds : AgaveTxBounds c metas sg ix)
    (hr : KeyAt metas 1 rKey) (hO : OwnedReceipt c rKey pOwner InsRecOff.owner)
    (run : handleWithdrawK k ACC_MEM_LO (serializeTxWithCpi c metas sg ix p hCpi) = .ok () post) : pOwner ∈ sg := by
  unfold handleWithdrawK at run
  svm_symexec run using [checkInsPool, InsuranceModule.requireNonDup]
  exact (owner_signed_cursor hCpi bounds hparse (UInt64.le_trans (by decide) hreq.1) hcursor hcursor_1
    ((requireNonDup_ok_iff _ _ _ _).mp hrequireNonDup_1).1
    ((requireNonDup_ok_iff _ _ _ _).mp hrequireNonDup_2).1 hr hO).1
    hreq_3 hreq_15

open LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep PercolatorVault in
/-- Vault Op 2 (`DepositVault`), under any CPI handler, into an already initialized receipt. -/
theorem pvDeposit_requires_owner_signer {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {p : Pubkey} (hCpi : VerifyCpiHandler) {post : SvmState} {rKey pOwner : Pubkey}
    (bounds : AgaveTxBounds c metas sg ix)
    (hr : KeyAt metas 1 rKey) (hO : OwnedReceipt c rKey pOwner PvRecOff.owner)
    (hI : InitReceipt c rKey PvRecOff.magic)
    (run : handleDepositVault ACC_MEM_LO (serializeTxWithCpi c metas sg ix p hCpi) = .ok () post) : pOwner ∈ sg := by
  unfold handleDepositVault at run
  svm_symexec +split run using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg]
  all_goals
    obtain ⟨hs, hm⟩ := owner_signed_cursor hCpi bounds hparse (UInt64.le_trans (by decide) hreq.1) hcursor hcursor_1
      hreq_2 hreq_3 hr hO
  · exact absurd hc (hm _ hI)
  · exact hs hreq_11 (by with_reducible assumption)

end Reject

section Frame
open TypedWithdrawQueueNi InsuranceModule

/-- A receipt account that is writable in no account meta is untouched by `commitTx`, whatever any of the 15 handlers
(Insurance Ops 0..5 for both pool kinds, Vault Ops 0..8) wrote to its serialized copy. -/
theorem receipt_readOnly_frame (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (post : SvmState) {rKey : Pubkey}
    (hRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ rKey) : (commitTx c metas sg post).accts rKey = c.accts rKey :=
  commitTx_readOnly_eq c metas sg post (by
    unfold metaIsWritable
    rw [Bool.eq_false_iff]
    intro h
    obtain ⟨m, hm, hk⟩ := List.any_eq_true.mp h
    obtain ⟨hk, hw⟩ := Bool.and_eq_true_iff.mp hk |>.imp beq_iff_eq.mp id
    exact hRO m hm hw hk)

/-- Value of the `u64` field at offset `off` of the account data, as a natural number. -/
def fieldNat (a : ChainAcct) (off : UInt64) : Nat := (byteArrayReadU64 a.data off.toNat).toNat

/-- **Agave commit frame for a protected receipt, plus a separate pure-model layer.** The two conjunct groups are
independent facts, joined only by the same numbers `(b, p, unlock, xCap, lastDep)`:

* *Commit frame (Agave level).* If `rKey` is writable in no account meta, then `commitTx` leaves the account at `rKey`
  exactly as it was, so the receipt's `shares`, `pendingWithdrawShares`, `withdrawUnlockSlot`, `exitCapPayout` and
  `lastDepositSlot` fields (read at the `InsRecOff` offsets) are unchanged after any handler.
* *Pure model (not tied to a handler run).* For any abstract `OtherTrace b p x y` of other users' actions, the payout
  `min(floor(b * I / S), xCap)` never shrinks and maturity is permanent in the clock. -/
theorem protected_matured_receipt_ni {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {post : SvmState}
    {rKey : Pubkey} (hRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ rKey) {a : ChainAcct}
    (hA : c.accts rKey = some a) {b p unlock xCap lastDep : Nat}
    (hb' : fieldNat a InsRecOff.shares = b)
    (hp' : fieldNat a InsRecOff.pendingWithdrawShares = p)
    (hu : fieldNat a InsRecOff.withdrawUnlockSlot = unlock)
    (hx : fieldNat a InsRecOff.exitCapPayout = xCap)
    (hl : fieldNat a InsRecOff.lastDepositSlot = lastDep) :
    ∃ a', (commitTx c metas sg post).accts rKey = some a' ∧ fieldNat a' InsRecOff.shares = b ∧
      fieldNat a' InsRecOff.pendingWithdrawShares = p ∧
      fieldNat a' InsRecOff.withdrawUnlockSlot = unlock ∧ fieldNat a' InsRecOff.exitCapPayout = xCap ∧
      fieldNat a' InsRecOff.lastDepositSlot = lastDep ∧
      (commitTx c metas sg post).accts rKey = some a ∧
      ∀ {x y : Nat × Nat × Nat}, 0 < b → OtherTrace b p x y → b ≤ x.2.1 → p ≤ x.2.2 → x.2.2 ≤ x.2.1 →
        payout b x.1 x.2.1 xCap ≤ payout b y.1 y.2.1 xCap ∧
          ∀ cd t t', Matured unlock lastDep cd t → t ≤ t' → Matured unlock lastDep cd t' := by
  have h := (receipt_readOnly_frame c metas sg post hRO).trans hA
  exact ⟨a, h, hb', hp', hu, hx, hl, h, fun hb tr hbS hpP hPS =>
    ⟨protected_payout_never_shrinks hb tr hbS hpP hPS, fun _ _ _ hm ht => matured_mono hm ht⟩⟩

end Frame

end Percolator.Verify.TypedWithdrawQueueNiAgave

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWithdrawQueueNiAgave."
