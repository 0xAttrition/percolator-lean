import Percolator.Verify.TypedSameSlotPoolVaultQueueHelper
import Percolator.Verify.TypedVaultAmmRewards

/-!
Same-slot timing and withdrawal-rights preservation for `PercolatorVault`
Op 5 (`RequestWithdrawVault`) and Op 6 (`CancelWithdrawVault`) for Issue #138.
-/

namespace Percolator.Verify.TypedSameSlotPoolVaultQueue

open LeanSVM LeanSVM.Verify Percolator
open Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault
open Percolator.Verify.TypedShareLedgerVaultOps
open Percolator.Verify.TypedVaultAmmRewards
open Percolator.Verify.TypedSameSlotPoolTypes
open Percolator.Verify.TypedSameSlotPoolTrace
open Percolator.Verify.TypedSameSlotPoolVaultPres
open Percolator.Verify.TypedSameSlotPoolVaultQueueHelper

private theorem vault_hdr_above {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (hn : 0 < n) (nd0 : b.nonDup ⟨0, hn⟩ = true) :
    STACK_MEM_HI.toNat ≤ (b.slotPtr 0 + ABI.accIsWritableOffset).toNat := by
  have info := b.slot_info nd0
  have h0 : ACC_MEM_LO.toNat ≤ (b.slotPtr 0).toNat := info.1
  have h1 : (b.slotPtr 0).toNat + 88 + (b.acct ⟨0, hn⟩).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := info.2.1
  have fit : ABI.accIsWritableOffset.toNat ≤ 88 := by decide
  have add : (b.slotPtr 0 + ABI.accIsWritableOffset).toNat =
      (b.slotPtr 0).toNat + ABI.accIsWritableOffset.toNat := u64_add_toNat_noWrap (by omega)
  have lower : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  omega

private theorem vault_size_and_span {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n) (sz : UInt64)
    (ndj : b.nonDup j = true) (hsz : b.sPre.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) = sz) :
    (b.acct j).data.size = sz.toNat ∧ SpanValid (b.dataPtr j.val) sz := by
  have info := b.slot_info ndj
  have h1 : b.sPre.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) =
      UInt64.ofNat (b.acct j).data.size := info.2.2.2.2.2.2.1
  rw [hsz] at h1
  have hnat := congrArg UInt64.toNat h1
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hnat
  refine ⟨hnat.symm, FrameAuto.slot_spanValid (FrameAuto.slot_data_span (b := b) (i := j) ndj (by
    rw [← hnat]
    omega)) ndj⟩

private theorem rec_queue_rights {p : Pool} {c post : Chain} {rk : Pubkey}
    (hk : p.kind = .vault) (htim : timing p post = timing p c) (hslot : post.slot = c.slot)
    (hlive : liveReceiptB vaultReceiptLayout p.program p.key post rk =
      liveReceiptB vaultReceiptLayout p.program p.key c rk)
    (hown : byteArrayReadPubkey (post.acctOrEmpty rk).data PvRecOff.owner.toNat =
      byteArrayReadPubkey (c.acctOrEmpty rk).data PvRecOff.owner.toNat)
    (hsh : byteArrayReadU64 (post.acctOrEmpty rk).data PvRecOff.shares.toNat =
      byteArrayReadU64 (c.acctOrEmpty rk).data PvRecOff.shares.toNat)
    (hlast : byteArrayReadU64 (post.acctOrEmpty rk).data PvRecOff.lastDepositSlot.toNat =
      byteArrayReadU64 (c.acctOrEmpty rk).data PvRecOff.lastDepositSlot.toNat)
    (hstep : liveReceiptB vaultReceiptLayout p.program p.key c rk = true →
      byteArrayReadU64 (post.acctOrEmpty rk).data PvRecOff.pendingWithdrawShares.toNat = 0 ∨
      (0 < (timing p c).delay →
        c.slot.toNat <
          (byteArrayReadU64 (post.acctOrEmpty rk).data PvRecOff.withdrawUnlockSlot.toNat).toNat)) :
    rights p post rk ≤ rights p c rk := by
  unfold rights
  rw [htim, hslot]
  cases hc : (liveReceiptB vaultReceiptLayout p.program p.key c rk &&
      (byteArrayReadPubkey (c.acctOrEmpty rk).data PvRecOff.owner.toNat == p.owner))
  · have hrec : receipt p post rk = ⟨0, 0, 0, 0⟩ := by
      unfold receipt
      simp only [hk, hlive, hown, hc, Bool.false_eq_true, ite_false]
    rw [hrec, eligible_zero_clock]
    exact Nat.zero_le _
  · have hlivePre : liveReceiptB vaultReceiptLayout p.program p.key c rk = true :=
      (Bool.and_eq_true ..).mp hc |>.1
    have hrcPre : receipt p c rk =
        ⟨(byteArrayReadU64 (c.acctOrEmpty rk).data PvRecOff.shares.toNat).toNat,
         (byteArrayReadU64 (c.acctOrEmpty rk).data PvRecOff.pendingWithdrawShares.toNat).toNat,
         (byteArrayReadU64 (c.acctOrEmpty rk).data PvRecOff.lastDepositSlot.toNat).toNat,
         (byteArrayReadU64 (c.acctOrEmpty rk).data PvRecOff.withdrawUnlockSlot.toNat).toNat⟩ := by
      unfold receipt
      simp only [hk, hc, ite_true]
    have hrcPost : receipt p post rk =
        ⟨(byteArrayReadU64 (post.acctOrEmpty rk).data PvRecOff.shares.toNat).toNat,
         (byteArrayReadU64 (post.acctOrEmpty rk).data PvRecOff.pendingWithdrawShares.toNat).toNat,
         (byteArrayReadU64 (post.acctOrEmpty rk).data PvRecOff.lastDepositSlot.toNat).toNat,
         (byteArrayReadU64 (post.acctOrEmpty rk).data PvRecOff.withdrawUnlockSlot.toNat).toNat⟩ := by
      unfold receipt
      simp only [hk, hlive, hown, hc, ite_true]
    rcases hstep hlivePre with hpend | hunl
    · rw [hrcPre, hrcPost]
      exact eligible_after_cancel (timing p c) c.slot.toNat _ _
        (congrArg UInt64.toNat hsh) (congrArg UInt64.toNat hlast) (by rw [hpend]
                                                                      rfl)
    · by_cases hdel : 0 < (timing p c).delay
      · rw [hrcPost, eligible_after_request (timing p c) c.slot.toNat _ hdel (hunl hdel)]
        exact Nat.zero_le _
      · rw [hrcPre, hrcPost]
        unfold eligible
        simp only [hsh, hlast, hdel, ite_false]
        exact Nat.le_refl _

private theorem queue_frame_from_cpi {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {n : Nat} {t : SvmState} (b : TxSlotBundle c metas signers ix p.program n)
    (frame : MemStackOr (serializeTxWithCpi c metas signers ix p.program hCpi) t
      (fun x => inSpan (b.dataPtr 0 + PvOff.totalPendingShares) 8 x ∨
        inSpan (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) 64 x)) :
    MemStackOr b.sPre t (fun x => inSpan (b.dataPtr 0 + PvOff.totalPendingShares) 8 x ∨
      inSpan (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) 64 x) :=
  fun x hx => (frame x hx).trans (congrFun (serializeTxWithCpi_mem c metas signers ix p.program hCpi) x)

theorem vault_cancel_step {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (hk : p.kind = .vault) (bounds : AgaveTxBounds c metas signers ix)
    (inv : PoolLedger p c)
    (run : handleCancelWithdrawVault ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix p.program hCpi) = .ok () t) :
    timing p (commitTx c metas signers t) = timing p c ∧
      (∀ r, rights p (commitTx c metas signers t) r ≤ rights p c r) := by
  have room : 41 ≤ (serializeTxWithCpi c metas signers ix p.program hCpi).stackSp.toNat := by
    change 41 ≤ STACK_MEM_HI.toNat
    decide
  obtain ⟨vault, rec, owner, slice, pid, parsed, rw1, _, vlen, _, _, rlen, _, _, eff⟩ :=
    vault_cancel_effect room (Nat.le_refl _) run
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix p.program hCpi bounds
  obtain ⟨_, count, rfl, rfl, _, _, rfl, nd0, nd1, nd2⟩ := valid.parseStrict3_ok parsed
  let b : TxSlotBundle c metas signers ix p.program 3 := {
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using count
    hNonDup := by
      intro i _
      have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases cases with eq | eq | eq
      · simpa only [eq] using nd0
      · simpa only [eq] using nd1
      · simpa only [eq] using nd2 }
  have nd : ∀ i : Fin 3, b.nonDup i = true := fun _ => rfl
  let i0 : Fin 3 := ⟨0, by decide⟩
  let i1 : Fin 3 := ⟨1, by decide⟩
  have vl : b.sPre.readU64 (b.slotPtr i0.val + ABI.accDataLenOffset) = PvOff.size := by
    simpa only [serializeTxWithCpi_readU64, TxSlotBundle.sPre, TxSlotBundle.slotPtr,
      TxSlotBundle.specs, i0] using vlen
  have rl : b.sPre.readU64 (b.slotPtr i1.val + ABI.accDataLenOffset) = PvRecOff.size := by
    simpa only [serializeTxWithCpi_readU64, TxSlotBundle.sPre, TxSlotBundle.slotPtr,
      TxSlotBundle.specs, i1] using rlen
  obtain ⟨vsz, vs⟩ := vault_size_and_span b i0 PvOff.size (nd i0) vl
  obtain ⟨rsz, rs⟩ := vault_size_and_span b i1 PvRecOff.size (nd i1) rl
  have disj : spansDisjoint (b.dataPtr 0) PvOff.size (b.dataPtr 1) PvRecOff.size :=
    b.lift_disj_data (by decide) (nd i0) (nd i1) (Nat.le_of_eq vsz.symm) (Nat.le_of_eq rsz.symm)
  obtain ⟨vw, frame, hpend0, _⟩ := eff vs rs disj (vault_hdr_above b (by decide) (nd i0))
  have vw' : b.sPre.readU8 (b.slotPtr 0 + ABI.accIsWritableOffset) ≠ 0 := by
    simpa only [serializeTxWithCpi_readU8, TxSlotBundle.sPre, TxSlotBundle.slotPtr,
      TxSlotBundle.specs] using vw
  have rw1' : b.sPre.readU8 (b.slotPtr 1 + ABI.accIsWritableOffset) ≠ 0 := by
    simpa only [serializeTxWithCpi_readU8, TxSlotBundle.sPre, TxSlotBundle.slotPtr,
      TxSlotBundle.specs] using rw1
  obtain ⟨htim, hoth, hlive, hown, hsh, hlast, hpost64⟩ :=
    vault_queue_commit_common b (by decide) hk inv nd vsz rsz vw' rw1' vs rs disj
      (queue_frame_from_cpi b frame)
  refine ⟨htim, fun r => ?_⟩
  by_cases hr : r = b.key i1
  · subst r
    exact rec_queue_rights hk htim rfl hlive hown hsh hlast (fun _ => Or.inl
      ((hpost64 PvRecOff.pendingWithdrawShares (by decide)).trans hpend0))
  · exact hoth r hr

theorem vault_request_step {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (hk : p.kind = .vault) (bounds : AgaveTxBounds c metas signers ix)
    (inv : PoolLedger p c)
    (run : handleRequestWithdrawVault ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix p.program hCpi) = .ok () t) :
    timing p (commitTx c metas signers t) = timing p c ∧
      (∀ r, rights p (commitTx c metas signers t) r ≤ rights p c r) := by
  have room : 272 ≤ (serializeTxWithCpi c metas signers ix p.program hCpi).stackSp.toNat := by
    change 272 ≤ STACK_MEM_HI.toNat
    decide
  obtain ⟨n, vault, rec, owner, pfl, perc, slice, pid, parsed, c1, c2, c3, c4, count, markers,
    rw1, _, vlen, _, _, rlen, _, binding, eff⟩ := vault_request_effect room (Nat.le_refl _) run
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix p.program hCpi bounds
  rw [valid.parseIxOnly_valid] at parsed
  cases parsed
  have length : 5 ≤ (txAccSpecs c metas signers).length := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64] at count
    exact count
  rw [valid.nextCursor_at (by omega : 0 < (txAccSpecs c metas signers).length)] at c1
  cases c1
  rw [valid.nextCursor_at (by omega : 1 < (txAccSpecs c metas signers).length)] at c2
  cases c2
  rw [valid.nextCursor_at (by omega : 2 < (txAccSpecs c metas signers).length)] at c3
  cases c3
  rw [valid.nextCursor_at (by omega : 3 < (txAccSpecs c metas signers).length)] at c4
  cases c4
  let b : TxSlotBundle c metas signers ix p.program 5 := {
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using length
    hNonDup := by
      intro i _
      apply nonDup_of_marker_on_validInput valid
      apply markers
      have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
      rcases cases with eq | eq | eq | eq | eq
      all_goals simp only [eq, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true] }
  have nd : ∀ i : Fin 5, b.nonDup i = true := fun _ => rfl
  let i0 : Fin 5 := ⟨0, by decide⟩
  let i1 : Fin 5 := ⟨1, by decide⟩
  have vl : b.sPre.readU64 (b.slotPtr i0.val + ABI.accDataLenOffset) = PvOff.size := by
    simpa only [serializeTxWithCpi_readU64, TxSlotBundle.sPre, TxSlotBundle.slotPtr,
      TxSlotBundle.specs, i0] using vlen
  have rl : b.sPre.readU64 (b.slotPtr i1.val + ABI.accDataLenOffset) = PvRecOff.size := by
    simpa only [serializeTxWithCpi_readU64, TxSlotBundle.sPre, TxSlotBundle.slotPtr,
      TxSlotBundle.specs, i1] using rlen
  obtain ⟨vsz, vs⟩ := vault_size_and_span b i0 PvOff.size (nd i0) vl
  obtain ⟨rsz, rs⟩ := vault_size_and_span b i1 PvRecOff.size (nd i1) rl
  have disj : spansDisjoint (b.dataPtr 0) PvOff.size (b.dataPtr 1) PvRecOff.size :=
    b.lift_disj_data (by decide) (nd i0) (nd i1) (Nat.le_of_eq vsz.symm) (Nat.le_of_eq rsz.symm)
  obtain ⟨vw, frame, _, _⟩ := eff vs rs disj (vault_hdr_above b (by decide) (nd i0))
  have vw' : b.sPre.readU8 (b.slotPtr 0 + ABI.accIsWritableOffset) ≠ 0 := by
    simpa only [serializeTxWithCpi_readU8, TxSlotBundle.sPre, TxSlotBundle.slotPtr,
      TxSlotBundle.specs] using vw
  have rw1' : b.sPre.readU8 (b.slotPtr 1 + ABI.accIsWritableOffset) ≠ 0 := by
    simpa only [serializeTxWithCpi_readU8, TxSlotBundle.sPre, TxSlotBundle.slotPtr,
      TxSlotBundle.specs] using rw1
  obtain ⟨htim, hoth, hlive, hown, hsh, hlast, hpost64⟩ :=
    vault_queue_commit_common b (by decide) hk inv nd vsz rsz vw' rw1' vs rs disj
      (queue_frame_from_cpi b frame)
  refine ⟨htim, fun r => ?_⟩
  by_cases hr : r = b.key i1
  · subst r
    apply rec_queue_rights hk htim rfl hlive hown hsh hlast
    intro hlivePre
    right
    intro hdel
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hp2, hc1', _, _, _, _, _, _, _, _,
      _, _, hres⟩ := compiled_pv_requestWithdraw_locks_timer_and_cap (by omega) (Nat.le_refl _) run
    rw [valid.parseIxOnly_valid] at hp2
    cases hp2
    rw [valid.nextCursor_at (by omega : 0 < (txAccSpecs c metas signers).length)] at hc1'
    cases hc1'
    have hslotEq : (serializeTxWithCpi c metas signers ix p.program hCpi).slot = c.slot := rfl
    have hunl0 := (hres rs vs).2.2.1
    have hunl : (t.readU64 (b.dataPtr 1 + PvRecOff.withdrawUnlockSlot)).toNat =
        c.slot.toNat + (b.sPre.readU64 (b.dataPtr 0 + PvOff.withdrawDelaySlots)).toNat := by
      simpa only [serializeTxWithCpi_readU64, hslotEq, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
        TxSlotBundle.slotPtr, TxSlotBundle.specs] using hunl0
    obtain ⟨ra, hra, _, _, _, hrBind⟩ := liveReceiptB_iff.mp hlivePre
    have hfitV : PvRecOff.vault.toNat + 32 ≤ (b.acct i1).data.size := by
      rw [rsz]
      decide
    have hb1 : readPubkey b.sPre (b.dataPtr 1 + PvRecOff.vault) =
        byteArrayReadPubkey (b.acct i1).data PvRecOff.vault.toNat :=
      serializeTx_slot_readPubkey c metas signers ix p.program b.hB
        (Nat.lt_of_lt_of_le i1.isLt b.hLen) (b.hNonDup i1 (nd i1)) PvRecOff.vault.toNat hfitV
    have hb2 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) = b.key i0 :=
      (b.slot_info (nd i0)).2.2.2.1
    have hb3 : byteArrayReadPubkey (b.acct i1).data PvRecOff.vault.toNat = p.key := by
      change byteArrayReadPubkey (c.acctOrEmpty (b.key i1)).data PvRecOff.vault.toNat = p.key
      rw [AgaveAuto.acctOrEmpty_eq_of_lookup hra]
      exact hrBind
    have hbind' : readPubkey b.sPre (b.dataPtr 1 + PvRecOff.vault) =
        readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) := by
      simpa only [serializeTxWithCpi_readPubkey, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
        TxSlotBundle.slotPtr, TxSlotBundle.specs] using binding
    have hkey0 : b.key i0 = p.key := hb2.symm.trans (hbind'.symm.trans (hb1.trans hb3))
    have hfitD : PvOff.withdrawDelaySlots.toNat + 8 ≤ (b.acct i0).data.size := by
      rw [vsz]
      decide
    have hd0 : b.sPre.readU64 (b.dataPtr 0 + PvOff.withdrawDelaySlots) =
        byteArrayReadU64 (b.acct i0).data PvOff.withdrawDelaySlots.toNat :=
      serializeTx_slot_readU64 c metas signers ix p.program b.hB
        (Nat.lt_of_lt_of_le i0.isLt b.hLen) (b.hNonDup i0 (nd i0))
        PvOff.withdrawDelaySlots.toNat hfitD
    have hdelEq : (b.sPre.readU64 (b.dataPtr 0 + PvOff.withdrawDelaySlots)).toNat =
        (timing p c).delay := by
      rw [hd0]
      unfold timing
      have hdEq : (b.acct i0).data = (c.acctOrEmpty p.key).data :=
        congrArg (fun k => (c.acctOrEmpty k).data) hkey0
      simp only [hk, hdEq]
    have huPost := hpost64 PvRecOff.withdrawUnlockSlot (by decide)
    rw [huPost, hunl, hdelEq]
    exact request_not_mature _ _ hdel
  · exact hoth r hr

end Percolator.Verify.TypedSameSlotPoolVaultQueue

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolVaultQueue."

#print axioms Percolator.Verify.TypedSameSlotPoolVaultQueue.vault_cancel_step
#print axioms Percolator.Verify.TypedSameSlotPoolVaultQueue.vault_request_step
