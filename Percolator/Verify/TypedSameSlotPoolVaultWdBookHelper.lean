import Percolator.Verify.TypedSameSlotPoolVaultWdPre

/-!
Bookkeeping readback helpers for `PercolatorVault` Op 3 (`WithdrawVault`)
in Issue #138: burn-share decode, pool timing invariance, trailing cursor
identity, and PFL account size exclusion.
-/

namespace Percolator.Verify.TypedSameSlotPoolVaultWdBookHelper

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault Percolator.Verify.TypedShareLedgerVaultOps
open Percolator.Verify.TypedShareLedgerVaultWithdraw
open Percolator.Verify.TypedShareLedgerVaultWithdrawCommit
open Percolator.Verify.TypedSameSlotPoolTypes Percolator.Verify.TypedSameSlotPoolVaultPres
open Percolator.Verify.TypedSameSlotPoolVaultWdPre

theorem wd_u64_out {s t : SvmState} {W : Ptr → Prop} {p off : Ptr} {sz : UInt64}
    (hfr : MemStackOr s t W) (hsp : SpanValid p sz) (hfit : off.toNat + 8 ≤ sz.toNat)
    (hdisj : ∀ x, inSpan (p + off) 8 x → ¬ W x) : t.readU64 (p + off) = s.readU64 (p + off) :=
  hfr.readU64_outside hsp hfit hdisj

theorem wd_burn_read {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {b : TxSlotBundle c metas signers ix progId 11} {slice : LeanSVM.ByteSlice}
    {aligned : SvmState}
    (bounds : AgaveTxBounds c metas signers ix) (nd : ∀ i, b.nonDup i = true)
    (hixEq : slice = ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8,
      UInt64.ofNat ix.size⟩)
    (hIxLen : 9 ≤ ix.size) (hPreAl : MemStackOr b.sPre aligned (withdrawFootprint b)) :
    aligned.readU64 (slice.ptr + 1) = byteArrayReadU64 ix 1 := by
  have hvalid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  have hSufPre := Percolator.Verify.TypedShareLedgerVaultTrace.withdraw_suffix_frame b nd hPreAl
  have hBnd := bounds.2.2
  have haa : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) := by
    have h8n : (8 : UInt64).toNat = 8 := rfl
    have h0 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := u64_add_toNat_noWrap (by omega)
    unfold afterAccsPtr accPtr
    have hlenEq : accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length =
        totalAccsBytes (txAccSpecs c metas signers) := rfl
    rw [hlenEq, u64_add_toNat_noWrap, h0, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [h0, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega
  have h8 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat =
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat + 8 := by
    have : (8 : UInt64).toNat = 8 := rfl
    exact u64_add_toNat_noWrap (by omega)
  have h3le : (b.slotPtr 3).toNat ≤ (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat := by
    have h3 := hvalid.accPtr_toNat (by have := b.hLen
                                       rw [txAccSpecs_length]
                                       omega : 3 ≤ (txAccSpecs c metas signers).length)
    have hle := accOffsetNat_le_total (accs := txAccSpecs c metas signers) (by
      have := b.hLen
      rw [txAccSpecs_length]
      omega : 3 ≤ (txAccSpecs c metas signers).length)
    change (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat ≤ _
    rw [h3, h8, haa]
    omega
  have hAgree : AccMemUnchanged (serializeTx c metas signers ix progId) aligned
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) (UInt64.ofNat ix.size) := by
    intro x hx
    exact (hSufPre x (Nat.le_trans h3le hx.1)).symm
  rw [hixEq]
  simpa only [show (1 : UInt64) = UInt64.ofNat 1 from rfl] using
    serializeTx_ix_readU64 bounds hAgree (off := 1) (by omega)

theorem wd_timing_eq {p : Pool} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {u : SvmState}
    {b : TxSlotBundle c metas signers ix p.program 11}
    (hk : p.kind = .vault) (bounds : AgaveTxBounds c metas signers ix) (inv : PoolLedger p c)
    (nd : ∀ i, b.nonDup i = true) (poolWr : TxCommitFrame.WritableSlot b 0)
    (poolSz : (b.acct 0).data.size = PvOff.size.toNat)
    (recSz : (b.acct 1).data.size = PvRecOff.size.toNat)
    (hFrame : MemStackOr b.sPre u (withdrawFootprint b))
    (hLock : u.readU64 (b.dataPtr 0 + PvOff.lockupSlots) =
      b.sPre.readU64 (b.dataPtr 0 + PvOff.lockupSlots))
    (hDelay : u.readU64 (b.dataPtr 0 + PvOff.withdrawDelaySlots) =
      b.sPre.readU64 (b.dataPtr 0 + PvOff.withdrawDelaySlots)) :
    timing p (commitTx c metas signers u) = timing p c := by
  have hFacts := withdraw_pre_cpi_facts b nd hFrame
  by_cases hk0 : p.key = b.key 0
  · have hrb := TxCommitFrame.readback_of_fields poolWr (hFacts.1 0).1 (hFacts.1 0).2
    have hpost : ∀ (off : UInt64), off.toNat + 8 ≤ 304 →
        byteArrayReadU64 ((commitTx c metas signers u).acctOrEmpty (b.key 0)).data off.toNat =
          u.readU64 (b.dataPtr 0 + off) := by
      intro off hf
      have hfit : off.toNat + 8 ≤ (b.acct 0).data.size := by
        rw [poolSz]
        exact hf
      rw [hrb.data_eq, byteArrayReadU64_readByteArray _ _ _ _ hfit
        (by have := hrb.span_valid.2
            omega)]
      simp only [UInt64.ofNat_toNat]
      rfl
    have hpre64 : ∀ (off : UInt64), off.toNat + 8 ≤ 304 →
        b.sPre.readU64 (b.dataPtr 0 + off) = byteArrayReadU64 (b.acct 0).data off.toNat := by
      intro off hf
      simpa only [UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
        TxSlotBundle.slotPtr, TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key,
        TxSlotBundle.accMeta, show ((0 : Fin 11) : Nat) = 0 from rfl] using
        serializeTx_slot_readU64 c metas signers ix p.program bounds
          (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 0 (nd 0)) off.toNat
          (by change off.toNat + 8 ≤ (b.acct 0).data.size
              rw [poolSz]
              exact hf)
    unfold timing
    simp only [hk, hk0]
    rw [hpost PvOff.lockupSlots (by decide), hpost PvOff.withdrawDelaySlots (by decide),
      hLock, hDelay, hpre64 PvOff.lockupSlots (by decide),
      hpre64 PvOff.withdrawDelaySlots (by decide)]
    rfl
  · by_cases hk1 : p.key = b.key 1
    · obtain ⟨_, _, hInv⟩ := vault_live_of_ledger hk inv
      obtain ⟨v, hv, _, hvsz, _⟩ := hInv.vaultLive
      have hsz : (b.acct 1).data.size = PvOff.size.toNat := by
        change (c.acctOrEmpty (b.key 1)).data.size = PvOff.size.toNat
        rw [← hk1, Chain.acctOrEmpty, hv]
        exact hvsz
      change (b.acct 1).data.size = 304 at hsz
      change (b.acct 1).data.size = 152 at recSz
      omega
    · exact timing_eq_of_frame hFacts.2 (fun hc => hc.elim hk0 hk1)

theorem wd_trail_eq {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {b : TxSlotBundle c metas signers ix progId 11} {w : SvmState} {mk : AccountView}
    (bounds : AgaveTxBounds c metas signers ix) (nd : ∀ i, b.nonDup i = true)
    (hwWide : MemStackOr b.sPre w (withdrawFootprint b))
    (hCur : AccountView.nextCursor (b.slotPtr 10) w = .ok mk w) :
    mk = b.slotPtr 11 := by
  have hvalid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  have hSufW := Percolator.Verify.TypedShareLedgerVaultTrace.withdraw_suffix_frame b nd hwWide
  have hNext := hvalid.nextCursor_at (by rw [txAccSpecs_length]
                                         have := b.hLen
                                         omega : 10 < (txAccSpecs c metas signers).length)
  have hge : (b.slotPtr 3).toNat ≤ (b.slotPtr 10).toNat := by
    change (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat ≤
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 10).toNat
    rw [hvalid.accPtr_toNat (by rw [txAccSpecs_length]
                                have := b.hLen
                                omega),
        hvalid.accPtr_toNat (by rw [txAccSpecs_length]
                                have := b.hLen
                                omega)]
    have := accOffsetNat_mono (accs := txAccSpecs c metas signers) (by decide : 3 ≤ 10)
      (by rw [txAccSpecs_length]
          have := b.hLen
          omega)
    omega
  have h10 := (b.slot_info (nd 10)).2.1
  change (b.slotPtr 10).toNat + 88 + (b.acct 10).data.size + ABI.maxPermittedDataIncrease.toNat <
    2 ^ 64 at h10
  have h80 : (b.slotPtr 10 + ABI.accDataLenOffset).toNat = (b.slotPtr 10).toNat + 80 :=
    u64_add_toNat_noWrap (by change (b.slotPtr 10).toNat + 80 < 2 ^ 64
                             omega)
  have h8 := hSufW (b.slotPtr 10) hge
  have h64 : w.readU64 (b.slotPtr 10 + ABI.accDataLenOffset) =
      b.sPre.readU64 (b.slotPtr 10 + ABI.accDataLenOffset) :=
    readU64_eq_of_memEqRange (by omega) (fun x hx => hSufW x (by unfold inSpan at hx
                                                                 omega))
  simp only [AccountView.nextCursor, bind, SolanaM.bind, pure, rawLoadU8, SvmState.readU8] at hCur hNext
  rw [h8] at hCur
  rw [serializeTxWithCpi_mem] at hNext
  have h10 : b.sPre.mem (b.slotPtr 10) =
      (serializeTx c metas signers ix progId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 10) := rfl
  by_cases hm : (b.sPre.mem (b.slotPtr 10) == ABI.nonDupMarker) = true
  · have hm' : ((serializeTx c metas signers ix progId).mem
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 10) == ABI.nonDupMarker) = true := h10 ▸ hm
    simp only [hm, hm', ite_true, SolanaM.bind, rawLoadU64, SolanaM.pure, h64,
      serializeTxWithCpi_readU64] at hCur hNext
    exact (SvmStep.ok.inj hCur).1.symm.trans (SvmStep.ok.inj hNext).1
  · have hm' : ¬((serializeTx c metas signers ix progId).mem
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 10) == ABI.nonDupMarker) = true := h10 ▸ hm
    simp only [hm, hm'] at hCur hNext
    exact (SvmStep.ok.inj hCur).1.symm.trans (SvmStep.ok.inj hNext).1

theorem wd_pfl_size {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray}
    {b : TxSlotBundle c metas signers ix progId 11} {w : SvmState}
    (nd : ∀ i, b.nonDup i = true) (hwWide : MemStackOr b.sPre w (withdrawFootprint b))
    (hSz : w.readU64 (b.slotPtr 5 + ABI.accDataLenOffset) = PflOff.size) :
    (b.acct 5).data.size ≠ 165 := by
  have h5 := ((withdraw_pre_cpi_facts b nd hwWide).1 5).2
  change (w.readU64 (b.slotPtr 5 + ABI.accDataLenOffset)).toNat = (b.acct 5).data.size at h5
  rw [hSz] at h5
  intro hbad
  rw [hbad] at h5
  exact (by decide : PflOff.size.toNat ≠ 165) h5

theorem wd_vault_u64_pres {pre clocked qSt vSt aligned booked u : SvmState}
    {p0 p1 p2 : Ptr}
    (vspan : SpanValid (p0 + 88) PvOff.size) (rspan : SpanValid (p1 + 88) PvRecOff.size)
    (rFull : SpanValid p1 240) (oSpan : SpanValid p2 88)
    (disjVR : spansDisjoint (p0 + 88) PvOff.size (p1 + 88) PvRecOff.size)
    (disjV1 : spansDisjoint (p0 + 88) PvOff.size p1 240)
    (disjV2 : spansDisjoint (p0 + 88) PvOff.size p2 88)
    (hPreClk : MemStackOr pre clocked (fun _ => False))
    (hQFr : MemStackOr clocked qSt (inSpan (p0 + 88 + PvOff.totalPendingShares) 8))
    (hNavFr : SymExec.SymFrame (fun _ => False) qSt vSt) (hQHi : qSt.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSpotFr : SymExec.SymFrame (fun _ => False) vSt aligned)
    (hVHi : vSt.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hB1Fr : MemStackOr aligned booked (fun x => inSpan (p0 + 88 + PvOff.totalShares) 8 x ∨
      inSpan (p1 + 88 + PvRecOff.cumShareSlots) 16 x))
    (hB2Fr : MemStackOr booked u (fun x => inSpan (p1 + 88) PvRecOff.size x ∨
      inSpan (p1 + ABI.accLamportsOffset) 8 x ∨ inSpan (p2 + ABI.accLamportsOffset) 8 x))
    {off : UInt64} (hf : off.toNat + 8 ≤ PvOff.size.toNat)
    (hd1 : off.toNat + 8 ≤ PvOff.totalShares.toNat ∨ PvOff.totalShares.toNat + 8 ≤ off.toNat)
    (hd2 : off.toNat + 8 ≤ PvOff.totalPendingShares.toNat) :
    clocked.readU64 (p0 + 88 + off) = pre.readU64 (p0 + 88 + off) ∧
    aligned.readU64 (p0 + 88 + off) = pre.readU64 (p0 + 88 + off) ∧
    u.readU64 (p0 + 88 + off) = pre.readU64 (p0 + 88 + off) := by
  have h1 : clocked.readU64 (p0 + 88 + off) = pre.readU64 (p0 + 88 + off) :=
    wd_u64_out hPreClk vspan hf (fun _ _ h => h)
  have h2 : aligned.readU64 (p0 + 88 + off) = pre.readU64 (p0 + 88 + off) :=
    (hSpotFr.accMemUnchanged (Nat.le_trans hVHi vspan.1) (fun _ _ h => h) |>.readU64 vspan hf).symm.trans
    ((hNavFr.accMemUnchanged (Nat.le_trans hQHi vspan.1) (fun _ _ h => h) |>.readU64 vspan hf).symm.trans
    ((wd_u64_out hQFr vspan hf (fun x hx hw => by
      have ha := vspan.field_noWrap hf
      have hb := vspan.field_noWrap (by decide :
        PvOff.totalPendingShares.toNat + (8 : UInt64).toNat ≤ PvOff.size.toNat)
      unfold inSpan at hx hw
      rw [ha.1] at hx
      rw [hb.1] at hw
      change _ + off.toNat ≤ _ ∧ _ < _ + off.toNat + 8 at hx
      change _ + PvOff.totalPendingShares.toNat ≤ _ ∧ _ at hw
      omega)).trans h1))
  have h3 : u.readU64 (p0 + 88 + off) = pre.readU64 (p0 + 88 + off) :=
    (wd_u64_out hB2Fr vspan hf (fun x hx hw => by
      rcases hw with hw1 | hw2 | hw3
      · exact not_inSpan_of_spansDisjoint disjVR hw1 (vspan.inSpan_sub hf hx)
      · exact not_inSpan_of_spansDisjoint disjV1 (rFull.inSpan_sub (by decide) hw2)
          (vspan.inSpan_sub hf hx)
      · exact not_inSpan_of_spansDisjoint disjV2 (oSpan.inSpan_sub (by decide) hw3)
          (vspan.inSpan_sub hf hx))).trans
    ((wd_u64_out hB1Fr vspan hf (fun x hx hw => by
      rcases hw with hw0 | hw1
      · have ha := vspan.field_noWrap hf
        have hb := vspan.field_noWrap (by decide :
          PvOff.totalShares.toNat + (8 : UInt64).toNat ≤ PvOff.size.toNat)
        unfold inSpan at hx hw0
        rw [ha.1] at hx
        rw [hb.1] at hw0
        change _ + off.toNat ≤ _ ∧ _ < _ + off.toNat + 8 at hx
        change _ + PvOff.totalShares.toNat ≤ _ ∧ _ < _ + PvOff.totalShares.toNat + 8 at hw0
        omega
      · exact not_inSpan_of_spansDisjoint disjVR (rspan.inSpan_sub (by decide) hw1)
          (vspan.inSpan_sub hf hx))).trans h2)
  exact ⟨h1, h2, h3⟩

theorem stc_fields (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) :
    (serializeTxWithCpi c metas signers ix progId hCpi).stackSp = STACK_MEM_HI ∧
    (serializeTxWithCpi c metas signers ix progId hCpi).slot = c.slot ∧
    (serializeTxWithCpi c metas signers ix progId hCpi).cpiHandler = hCpi ∧
    (serializeTxWithCpi c metas signers ix progId hCpi).linkedCalleeProgs = [] := by
  unfold serializeTxWithCpi
  exact ⟨rfl, rfl, rfl, rfl⟩

end Percolator.Verify.TypedSameSlotPoolVaultWdBookHelper

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolVaultWdBookHelper."

#print axioms Percolator.Verify.TypedSameSlotPoolVaultWdBookHelper.wd_burn_read
#print axioms Percolator.Verify.TypedSameSlotPoolVaultWdBookHelper.wd_timing_eq
#print axioms Percolator.Verify.TypedSameSlotPoolVaultWdBookHelper.wd_trail_eq
#print axioms Percolator.Verify.TypedSameSlotPoolVaultWdBookHelper.wd_pfl_size
