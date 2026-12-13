import Percolator.Verify.TypedSameSlotPoolVaultPres

/-!
Shared committed-field readback for `PercolatorVault` queue operations
(Op 5 `RequestWithdrawVault` and Op 6 `CancelWithdrawVault`) for Issue #138.
-/

namespace Percolator.Verify.TypedSameSlotPoolVaultQueueHelper

open LeanSVM LeanSVM.Verify Percolator
open Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault
open Percolator.Verify.TypedShareLedgerVaultOps
open Percolator.Verify.TypedSameSlotPoolTypes
open Percolator.Verify.TypedSameSlotPoolTrace
open Percolator.Verify.TypedSameSlotPoolVaultPres

private theorem queue_clean_vault {vault receipt off width : Ptr} {s t : SvmState}
    (vs : SpanValid vault PvOff.size) (rs : SpanValid receipt PvRecOff.size)
    (disj : spansDisjoint vault PvOff.size receipt PvRecOff.size)
    (frame : MemStackOr s t (fun x => inSpan (vault + PvOff.totalPendingShares) 8 x ∨
      inSpan (receipt + PvRecOff.pendingWithdrawShares) 64 x))
    (fit : off.toNat + width.toNat ≤ 296) :
    AccMemUnchanged s t (vault + off) width := by
  intro x hx
  have sub : inSpan vault PvOff.size x :=
    vs.inSpan_sub (by change off.toNat + width.toNat ≤ 304
                      omega) hx
  apply (frame x _).symm
  rintro (hstk | h0 | h1)
  · exact Nat.not_lt_of_ge (Nat.le_trans vs.1 sub.1) hstk
  · have hlim : vault.toNat + 304 < 2 ^ 64 := vs.2
    have h1a : (vault + off).toNat = vault.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    have h2a : (vault + PvOff.totalPendingShares).toNat = vault.toNat + 296 :=
      u64_add_toNat_noWrap (by change vault.toNat + 296 < 2 ^ 64
                               omega)
    unfold inSpan at hx h0
    rw [h1a] at hx
    rw [h2a] at h0
    omega
  · have sub1 : inSpan receipt PvRecOff.size x := rs.inSpan_sub (by decide) h1
    unfold spansDisjoint at disj
    unfold inSpan at sub sub1
    omega

private theorem queue_clean_rec {vault receipt off width : Ptr} {s t : SvmState}
    (vs : SpanValid vault PvOff.size) (rs : SpanValid receipt PvRecOff.size)
    (disj : spansDisjoint vault PvOff.size receipt PvRecOff.size)
    (frame : MemStackOr s t (fun x => inSpan (vault + PvOff.totalPendingShares) 8 x ∨
      inSpan (receipt + PvRecOff.pendingWithdrawShares) 64 x))
    (fit : off.toNat + width.toNat ≤ 88) :
    AccMemUnchanged s t (receipt + off) width := by
  intro x hx
  have sub : inSpan receipt PvRecOff.size x :=
    rs.inSpan_sub (by change off.toNat + width.toNat ≤ 152
                      omega) hx
  apply (frame x _).symm
  rintro (hstk | h0 | h1)
  · exact Nat.not_lt_of_ge (Nat.le_trans rs.1 sub.1) hstk
  · have sub0 : inSpan vault PvOff.size x := vs.inSpan_sub (by decide) h0
    unfold spansDisjoint at disj
    unfold inSpan at sub sub0
    omega
  · have hlim : receipt.toNat + 152 < 2 ^ 64 := rs.2
    have h1a : (receipt + off).toNat = receipt.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    have h2a : (receipt + PvRecOff.pendingWithdrawShares).toNat = receipt.toNat + 88 :=
      u64_add_toNat_noWrap (by change receipt.toNat + 88 < 2 ^ 64
                               omega)
    unfold inSpan at hx h1
    rw [h1a] at hx
    rw [h2a] at h1
    omega

private theorem queue_dirty_slots {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat} {t : SvmState}
    (b : TxSlotBundle c metas signers ix progId n) (hn : 2 ≤ n) (nd : ∀ i, b.nonDup i = true)
    (vsz : (b.acct ⟨0, by omega⟩).data.size = PvOff.size.toNat)
    (rsz : (b.acct ⟨1, by omega⟩).data.size = PvRecOff.size.toNat)
    (vs : SpanValid (b.dataPtr 0) PvOff.size) (rs : SpanValid (b.dataPtr 1) PvRecOff.size)
    (frame : MemStackOr b.sPre t (fun x => inSpan (b.dataPtr 0 + PvOff.totalPendingShares) 8 x ∨
      inSpan (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) 64 x)) :
    MemStackOr b.sPre t (b.inDirtyDataSlots [0, 1]) := by
  apply frame.weaken
  intro x hx
  rcases hx with h0 | h1
  · refine ⟨⟨0, by omega⟩, by simp, nd ⟨0, by omega⟩, ?_⟩
    have hsub := vs.inSpan_sub (by decide) h0
    change inSpanNat (b.dataPtr 0) ((b.acct ⟨0, by omega⟩).data.size + 10240) x
    rw [vsz]
    exact ⟨hsub.1, Nat.lt_of_lt_of_le hsub.2 (Nat.add_le_add_left (by decide) _)⟩
  · refine ⟨⟨1, by omega⟩, by simp, nd ⟨1, by omega⟩, ?_⟩
    have hsub := rs.inSpan_sub (by decide) h1
    change inSpanNat (b.dataPtr 1) ((b.acct ⟨1, by omega⟩).data.size + 10240) x
    rw [rsz]
    exact ⟨hsub.1, Nat.lt_of_lt_of_le hsub.2 (Nat.add_le_add_left (by decide) _)⟩

private theorem slot_post_eq_pre_u64 {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat} {t : SvmState}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n) (ndj : b.nonDup j = true)
    (rb : TxCommitFrame.SlotReadback b t j) (off : Ptr)
    (hfit : off.toNat + 8 ≤ (b.acct j).data.size)
    (hclean : AccMemUnchanged b.sPre t (b.dataPtr j.val + off) 8) :
    byteArrayReadU64 ((commitTx c metas signers t).acctOrEmpty (b.key j)).data off.toNat =
      byteArrayReadU64 (c.acctOrEmpty (b.key j)).data off.toNat := by
  have hlim := rb.span_valid.2
  have hpost : byteArrayReadU64 ((commitTx c metas signers t).acctOrEmpty (b.key j)).data
      off.toNat = t.readU64 (b.dataPtr j.val + off) := by
    rw [rb.data_eq, byteArrayReadU64_readByteArray t (b.dataPtr j.val) _ _ hfit (by omega),
      UInt64.ofNat_toNat]
  have hpre : b.sPre.readU64 (b.dataPtr j.val + off) =
      byteArrayReadU64 (c.acctOrEmpty (b.key j)).data off.toNat := by
    simpa only [UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr, TxSlotBundle.slotPtr,
      TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta] using
      serializeTx_slot_readU64 c metas signers ix progId b.hB (Nat.lt_of_lt_of_le j.isLt b.hLen)
        (b.hNonDup j ndj) off.toNat hfit
  have hadd := u64_add_toNat_noWrap (a := b.dataPtr j.val) (b := off) (by omega)
  exact hpost.trans ((readU64_eq_of_memEqRange (by omega) (fun x hx => (hclean x hx).symm)).trans
    hpre)

theorem vault_queue_commit_common {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat} {t : SvmState}
    (b : TxSlotBundle c metas signers ix p.program n) (hn : 2 ≤ n)
    (hk : p.kind = .vault) (inv : PoolLedger p c) (nd : ∀ i, b.nonDup i = true)
    (vsz : (b.acct ⟨0, by omega⟩).data.size = PvOff.size.toNat)
    (rsz : (b.acct ⟨1, by omega⟩).data.size = PvRecOff.size.toNat)
    (vw : b.sPre.readU8 (b.slotPtr 0 + ABI.accIsWritableOffset) ≠ 0)
    (rw1 : b.sPre.readU8 (b.slotPtr 1 + ABI.accIsWritableOffset) ≠ 0)
    (vs : SpanValid (b.dataPtr 0) PvOff.size) (rs : SpanValid (b.dataPtr 1) PvRecOff.size)
    (disj : spansDisjoint (b.dataPtr 0) PvOff.size (b.dataPtr 1) PvRecOff.size)
    (frame : MemStackOr b.sPre t (fun x => inSpan (b.dataPtr 0 + PvOff.totalPendingShares) 8 x ∨
      inSpan (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) 64 x)) :
    let post := commitTx c metas signers t
    let i1 : Fin n := ⟨1, by omega⟩
    timing p post = timing p c ∧
      (∀ r, r ≠ b.key i1 → rights p post r ≤ rights p c r) ∧
      liveReceiptB vaultReceiptLayout p.program p.key post (b.key i1) =
        liveReceiptB vaultReceiptLayout p.program p.key c (b.key i1) ∧
      byteArrayReadPubkey (post.acctOrEmpty (b.key i1)).data PvRecOff.owner.toNat =
        byteArrayReadPubkey (c.acctOrEmpty (b.key i1)).data PvRecOff.owner.toNat ∧
      byteArrayReadU64 (post.acctOrEmpty (b.key i1)).data PvRecOff.shares.toNat =
        byteArrayReadU64 (c.acctOrEmpty (b.key i1)).data PvRecOff.shares.toNat ∧
      byteArrayReadU64 (post.acctOrEmpty (b.key i1)).data PvRecOff.lastDepositSlot.toNat =
        byteArrayReadU64 (c.acctOrEmpty (b.key i1)).data PvRecOff.lastDepositSlot.toNat ∧
      (∀ off : Ptr, off.toNat + 8 ≤ PvRecOff.size.toNat →
        byteArrayReadU64 (post.acctOrEmpty (b.key i1)).data off.toNat =
          t.readU64 (b.dataPtr 1 + off)) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have dframe := queue_dirty_slots b hn nd vsz rsz vs rs frame
  have aframe : AgaveAuto.AccountFrame c (commitTx c metas signers t)
      (fun k => k = b.key i0 ∨ k = b.key i1) := by
    apply AgaveAuto.accountFrame_of_avoid b.hB rfl dframe
    apply AgaveAuto.SlotsAvoid.of_dirtyDataSlots
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    exact hi.elim (fun h => Or.inl (congrArg b.key (Fin.ext h)))
      (fun h => Or.inr (congrArg b.key (Fin.ext h)))
  have rb0 : TxCommitFrame.SlotReadback b t i0 :=
    (TxCommitFrame.readback_of_header ⟨nd i0, (b.slot_info (nd i0)).2.2.2.2.2.2.2.2.1.mp vw⟩
      (b.hdr_unchanged_of_inDirtyDataSlots dframe (nd i0))).1
  have rb1 : TxCommitFrame.SlotReadback b t i1 :=
    (TxCommitFrame.readback_of_header ⟨nd i1, (b.slot_info (nd i1)).2.2.2.2.2.2.2.2.1.mp rw1⟩
      (b.hdr_unchanged_of_inDirtyDataSlots dframe (nd i1))).1
  have hV64 (off : Ptr) (hfit : off.toNat + 8 ≤ 296) :=
    slot_post_eq_pre_u64 b i0 (nd i0) rb0 off (by rw [vsz]
                                                  change off.toNat + 8 ≤ 304
                                                  omega)
      (queue_clean_vault vs rs disj frame hfit)
  have hR64 (off : Ptr) (hfit : off.toNat + 8 ≤ 88) :=
    slot_post_eq_pre_u64 b i1 (nd i1) rb1 off (by rw [rsz]
                                                  change off.toNat + 8 ≤ 152
                                                  omega)
      (queue_clean_rec vs rs disj frame hfit)
  have hRPk (off : Ptr) (hfit : off.toNat + 32 ≤ 88) :
      byteArrayReadPubkey ((commitTx c metas signers t).acctOrEmpty (b.key i1)).data off.toNat =
        byteArrayReadPubkey (c.acctOrEmpty (b.key i1)).data off.toNat := by
    have hfit' : off.toNat + 32 ≤ (b.acct i1).data.size := by
      rw [rsz]
      change off.toNat + 32 ≤ 152
      omega
    have hlim : (b.dataPtr 1).toNat + (b.acct i1).data.size < 2 ^ 64 := rb1.span_valid.2
    have h1 : byteArrayReadPubkey ((commitTx c metas signers t).acctOrEmpty (b.key i1)).data
        off.toNat = readPubkey t (b.dataPtr 1 + off) := by
      rw [rb1.data_eq, byteArrayReadPubkey_readByteArray t (b.dataPtr 1) _ _ hfit' (by omega),
        UInt64.ofNat_toNat]
    have h2 : readPubkey b.sPre (b.dataPtr 1 + off) =
        byteArrayReadPubkey (c.acctOrEmpty (b.key i1)).data off.toNat := by
      simpa only [UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr, TxSlotBundle.slotPtr,
        TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta] using
        serializeTx_slot_readPubkey c metas signers ix p.program b.hB
          (Nat.lt_of_lt_of_le i1.isLt b.hLen) (b.hNonDup i1 (nd i1)) off.toNat hfit'
    have hadd := u64_add_toNat_noWrap (a := b.dataPtr 1) (b := off) (by omega)
    have hsub := queue_clean_rec vs rs disj frame (off := off) (width := 32) hfit
    exact h1.trans ((readPubkey_eq_of_memEqRange (by omega) (fun x hx => (hsub x hx).symm)).trans
      h2)
  have hRMag : byteArrayReadU32 ((commitTx c metas signers t).acctOrEmpty (b.key i1)).data 0 =
      byteArrayReadU32 (c.acctOrEmpty (b.key i1)).data 0 := by
    have hfit0 : 0 + 4 ≤ (b.acct i1).data.size := by
      rw [rsz]
      decide
    have h1 : byteArrayReadU32 ((commitTx c metas signers t).acctOrEmpty (b.key i1)).data 0 =
        t.readU32 (b.dataPtr 1 + 0) := by
      rw [rb1.data_eq, byteArrayReadU32_readByteArray t (b.dataPtr 1) _ 0 hfit0
        (by have : (b.dataPtr 1).toNat + (b.acct i1).data.size < 2 ^ 64 := rb1.span_valid.2
            omega)]
      rfl
    have h2 : b.sPre.readU32 (b.dataPtr 1 + 0) =
        byteArrayReadU32 (c.acctOrEmpty (b.key i1)).data 0 := by
      have h0 := serializeTx_slot_readU32 c metas signers ix p.program b.hB
        (Nat.lt_of_lt_of_le i1.isLt b.hLen) (b.hNonDup i1 (nd i1)) 0 hfit0
      exact h0
    have hsub := queue_clean_rec vs rs disj frame (off := 0) (width := 4) (by decide)
    exact h1.trans ((readU32_eq_of_memEqRange (by rw [u64_add_0]
                                                  have := rs.2
                                                  change (b.dataPtr 1).toNat + 152 < 2 ^ 64 at this
                                                  omega) (fun x hx => (hsub x hx).symm)).trans h2)
  have hpNe1 : p.key ≠ b.key i1 := by
    intro eq
    obtain ⟨_, _, invLed⟩ := vault_live_of_ledger hk inv
    obtain ⟨va, hva, _, hvaSz, _⟩ := invLed.vaultLive
    have hsz : (b.acct i1).data.size = PvOff.size.toNat := by
      change (c.acctOrEmpty (b.key i1)).data.size = PvOff.size.toNat
      rw [← eq, AgaveAuto.acctOrEmpty_eq_of_lookup hva, hvaSz]
    rw [rsz] at hsz
    exact (by decide : PvRecOff.size.toNat ≠ PvOff.size.toNat) hsz
  have htim : timing p (commitTx c metas signers t) = timing p c := by
    by_cases hp0 : p.key = b.key i0
    · unfold timing
      rw [hp0]
      simp only [hk, hV64 PvOff.lockupSlots (by decide), hV64 PvOff.withdrawDelaySlots (by decide)]
    · exact timing_eq_of_frame aframe (fun h => h.elim hp0 hpNe1)
  have hlive1 : liveReceiptB vaultReceiptLayout p.program p.key (commitTx c metas signers t)
      (b.key i1) = liveReceiptB vaultReceiptLayout p.program p.key c (b.key i1) := by
    have hpreEx : ∃ a, c.accts (b.key i1) = some a := by
      cases h : c.accts (b.key i1) with
      | some a => exact ⟨a, rfl⟩
      | none =>
          have hz : (b.acct i1).data.size = 0 := by
            change (c.acctOrEmpty (b.key i1)).data.size = 0
            simp only [Chain.acctOrEmpty, h]
            rfl
          rw [rsz] at hz
          exact False.elim ((by decide : PvRecOff.size.toNat ≠ 0) hz)
    obtain ⟨a, ha⟩ := hpreEx
    have haE : c.acctOrEmpty (b.key i1) = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
    have haB : b.acct i1 = a := haE
    apply Bool.eq_iff_iff.mpr
    rw [liveReceiptB_iff, liveReceiptB_iff]
    constructor
    · rintro ⟨a', ha', ho', hs', hm', hv'⟩
      have heq := Option.some.inj (rb1.lookup.symm.trans ha')
      subst a'
      exact ⟨a, ha, haB ▸ rb1.owner_eq.symm.trans ho', haB ▸ rb1.data_size_eq.symm.trans hs',
        haE ▸ hRMag.symm.trans hm', haE ▸ (hRPk PvRecOff.vault (by decide)).symm.trans hv'⟩
    · rintro ⟨a0, ha0, ho0, hs0, hm0, hv0⟩
      have heq := Option.some.inj (ha.symm.trans ha0)
      subst a0
      exact ⟨_, rb1.lookup, rb1.owner_eq.trans (haB.symm ▸ ho0),
        rb1.data_size_eq.trans (haB.symm ▸ hs0), hRMag.trans (haE.symm ▸ hm0),
        (hRPk PvRecOff.vault (by decide)).trans (haE.symm ▸ hv0)⟩
  refine ⟨htim, ?_, hlive1, hRPk PvRecOff.owner (by decide), hR64 PvRecOff.shares (by decide),
    hR64 PvRecOff.lastDepositSlot (by decide), ?_⟩
  · intro r hr
    by_cases hr0 : r = b.key i0
    · subst r
      have hnl : liveReceiptB vaultReceiptLayout p.program p.key (commitTx c metas signers t)
          (b.key i0) = false := by
        cases hl : liveReceiptB vaultReceiptLayout p.program p.key (commitTx c metas signers t)
            (b.key i0)
        · rfl
        · obtain ⟨a, ha, _, hsz, _, _⟩ := liveReceiptB_iff.mp hl
          have heq := Option.some.inj (rb0.lookup.symm.trans ha)
          subst a
          rw [rb0.data_size_eq, vsz] at hsz
          exact False.elim ((by decide : PvOff.size.toNat ≠ PvRecOff.size.toNat) hsz)
      rw [vault_rights_zero_of_cond_false hk (by simp only [hnl, Bool.false_and])]
      exact Nat.zero_le _
    · have hrec := receipt_eq_of_frame (p := p) (r := r) aframe (fun h => h.elim hr0 hr)
      unfold rights
      rw [htim, hrec]
      exact Nat.le_refl _
  · intro off hfit
    have hlim : (b.dataPtr 1).toNat + (b.acct i1).data.size < 2 ^ 64 := rb1.span_valid.2
    rw [rsz] at hlim
    rw [rb1.data_eq, byteArrayReadU64_readByteArray t (b.dataPtr 1) _ _ (rsz ▸ hfit)
      (by omega), UInt64.ofNat_toNat]

end Percolator.Verify.TypedSameSlotPoolVaultQueueHelper

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolVaultQueueHelper."

#print axioms Percolator.Verify.TypedSameSlotPoolVaultQueueHelper.vault_queue_commit_common
