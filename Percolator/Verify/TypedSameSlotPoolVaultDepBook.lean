import Percolator.Verify.TypedSameSlotPoolVaultDepBundle

/-!
Bookkeeping stage (`initial → staged`) for `PercolatorVault` Op 2 (`DepositVault`)
in Issue #138: proves the pre-CPI frame, pool timing preservation, and receipt clock
field readbacks on `staged`.
-/

namespace Percolator.Verify.TypedSameSlotPoolVaultDepBook

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault Percolator.Verify.TypedShareLedgerVaultOps
open Percolator.Verify.TypedShareLedgerVaultDeposit Percolator.Verify.TypedSameSlotPoolTypes
open Percolator.Verify.TypedSameSlotPoolTrace Percolator.Verify.TypedSameSlotPoolVaultPres
open Percolator.Verify.TypedSameSlotPoolVaultDepCfg Percolator.Verify.TypedSameSlotPoolVaultDepHelper
open Percolator.Verify.TypedSameSlotPoolVaultDepBundle
structure DepStaged (p : Pool) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) (a : DepositAccounts) (accs : Ptr)
    (staged : SvmState) (b : TxSlotBundle c metas signers ix p.program 10) : Prop where
  pre : DepPreBundle a b
  frame : MemStackOr b.sPre staged
    (fun x => inSpan (b.dataPtr 0) PvOff.size x ∨ inSpan (b.dataPtr 1) PvRecOff.size x)
  room : MathSpecs.StackRoom staged 1209
  cfg : DepCfg (serializeTxWithCpi c metas signers ix p.program hCpi) staged
  table : staged.readU64 (accs + 0) = a.dex ∧ staged.readU64 (accs + 8) = a.vaultPfl ∧
    staged.readU64 (accs + 16) = a.depositor ∧ staged.readU64 (accs + 24) = a.depositorTok ∧
    staged.readU64 (accs + 32) = a.mint ∧ staged.readU64 (accs + 40) = a.dexVault ∧
    staged.readU64 (accs + 48) = a.tokProg
  outFrame : AgaveAuto.AccountFrame c (commitTx c metas signers staged)
    (fun k => k = b.key 0 ∨ k = b.key 1)
  tim : timing p (commitTx c metas signers staged) = timing p c
  recLast : staged.readU64 (b.dataPtr 1 + PvRecOff.lastDepositSlot) = c.slot
  recPend : staged.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) =
    (if (serializeTxWithCpi c metas signers ix p.program hCpi).readU32
        (b.dataPtr 1 + PvRecOff.magic) == 0 then 0
      else (serializeTxWithCpi c metas signers ix p.program hCpi).readU64
        (b.dataPtr 1 + PvRecOff.pendingWithdrawShares))
  recUnl : staged.readU64 (b.dataPtr 1 + PvRecOff.withdrawUnlockSlot) =
    (if (serializeTxWithCpi c metas signers ix p.program hCpi).readU32
        (b.dataPtr 1 + PvRecOff.magic) == 0 then 0
      else (serializeTxWithCpi c metas signers ix p.program hCpi).readU64
        (b.dataPtr 1 + PvRecOff.withdrawUnlockSlot))
  recExist : (serializeTxWithCpi c metas signers ix p.program hCpi).readU32
      (b.dataPtr 1 + PvRecOff.magic) ≠ 0 →
    staged.readU32 (b.dataPtr 1 + PvRecOff.magic) =
      (serializeTxWithCpi c metas signers ix p.program hCpi).readU32
        (b.dataPtr 1 + PvRecOff.magic) ∧
    readPubkey staged (b.dataPtr 1 + PvRecOff.vault) =
      readPubkey (serializeTxWithCpi c metas signers ix p.program hCpi)
        (b.dataPtr 1 + PvRecOff.vault) ∧
    readPubkey staged (b.dataPtr 1 + PvRecOff.owner) =
      readPubkey (serializeTxWithCpi c metas signers ix p.program hCpi)
        (b.dataPtr 1 + PvRecOff.owner)

theorem dep_bookkeeping_same_slot {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : DepositAccounts} {amount minOut slot nav minted total accs : UInt64}
    {initialized preState priced written staged : SvmState}
    (hk : p.kind = .vault) (bounds : AgaveTxBounds c metas signers ix) (inv : PoolLedger p c)
    (adm : DepositAdmission a ACC_MEM_LO (serializeTxWithCpi c metas signers ix p.program hCpi))
    (init : depositInit a
      ((serializeTxWithCpi c metas signers ix p.program hCpi).readU32
        (a.receipt.dataPtr + PvRecOff.magic))
      (serializeTxWithCpi c metas signers ix p.program hCpi) = .ok () initialized)
    (pre : depositPrefix a amount initialized = .ok (minOut, slot, nav) preState)
    (price : depositPricing a.vault.dataPtr amount
      (preState.readU64 (a.vault.dataPtr + PvOff.totalShares)) nav preState =
      .ok (minted, total) priced)
    (write : pvApplyDepositReceipt a.receipt.dataPtr a.vault.dataPtr
      ((serializeTxWithCpi c metas signers ix p.program hCpi).readU32
        (a.receipt.dataPtr + PvRecOff.magic) != 0)
      slot amount minted total priced = .ok () written)
    (table : depTable a written = .ok accs staged) :
    ∃ b : TxSlotBundle c metas signers ix p.program 10,
      DepStaged p c metas signers ix hCpi a accs staged b := by
  obtain ⟨b, pb⟩ := dep_pre_bundle bounds adm
  generalize hInitEq : serializeTxWithCpi c metas signers ix p.program hCpi = initial at *
  have hmem : initial.mem = b.sPre.mem :=
    hInitEq ▸ serializeTxWithCpi_mem c metas signers ix p.program hCpi
  have hsp : initial.stackSp = STACK_MEM_HI := hInitEq ▸ rfl
  have hslot : initial.slot = c.slot := hInitEq ▸ rfl
  have hInit := dep_init_extra pb.poolSpan pb.recSpan pb.sep pb.pKey pb.oKey pb.pkSep pb.okSep init
  have hRoomI : MathSpecs.StackRoom initialized 2400 := by
    rw [MathSpecs.StackRoom, hInit.2.1, hsp]
    exact ⟨by decide, Nat.le_refl _⟩
  have hPre := dep_prefix_spec hRoomI (by rw [pb.nNat, txAccSpecs_length]
                                          exact bounds.1) adm.count pre
  have hRoomP : MathSpecs.StackRoom preState 8 :=
    ⟨by have := hPre.2.2.1.1
        have : 2408 ≤ initialized.stackSp.toNat := by
          rw [hInit.2.1, hsp]
          decide
        omega,
     Nat.le_trans hPre.2.2.1.2 hRoomI.2⟩
  have hPrice := deposit_pricing_spec hRoomP price
  have hPriceL := dep_pricing_linked hRoomP price
  have hApply := dep_apply_extra pb.recSpan pb.poolSpan (spansDisjoint_symm pb.sep) write
  have hApplyF := deposit_apply_fields pb.recSpan pb.poolSpan (spansDisjoint_symm pb.sep) write
  have hRoomW : MathSpecs.StackRoom written 56 := by
    rw [MathSpecs.StackRoom, hApply.2.1]
    have h1 := hPrice.1.1
    have h2 := hPre.2.2.1.1
    have : 2464 ≤ initialized.stackSp.toNat := by
      rw [hInit.2.1, hsp]
      decide
    exact ⟨by omega, Nat.le_trans hPrice.1.2 hRoomP.2⟩
  have hTab := dep_table_spec hRoomW table
  have hRoomS : MathSpecs.StackRoom staged 1209 := by
    have h1 := hTab.2.1.1
    have h2 := hPrice.1.1
    have h3 := hPre.2.2.1.1
    have h4 : written.stackSp.toNat = priced.stackSp.toNat := congrArg UInt64.toNat hApply.2.1
    have : 3673 ≤ initialized.stackSp.toNat := by
      rw [hInit.2.1, hsp]
      decide
    exact ⟨by omega, Nat.le_trans hTab.2.1.2 hRoomW.2⟩
  have hFrInit : MemStackOr initial staged
      (fun x => inSpan (b.dataPtr 0) PvOff.size x ∨ inSpan (b.dataPtr 1) PvRecOff.size x) := by
    have f1 : MemStackOr initial initialized
        (fun x => inSpan (b.dataPtr 0) PvOff.size x ∨ inSpan (b.dataPtr 1) PvRecOff.size x) :=
      hInit.1.weaken (fun _ hx => Or.inr (by simpa only [pb.erec, TxSlotBundle.dataPtr] using hx))
    have f2 : MemStackOr initialized preState (fun _ => False) := hPre.2.1.to_memStackOr hRoomI.2
    have f3 : MemStackOr preState priced (fun _ => False) := hPrice.2.1.to_memStackOr hRoomP.2
    have f4 : MemStackOr priced written
        (fun x => inSpan (b.dataPtr 0) PvOff.size x ∨ inSpan (b.dataPtr 1) PvRecOff.size x) :=
      hApply.1.weaken (fun _ hx => by
        rw [pb.epool, pb.erec] at hx
        exact hx.symm)
    have f5 : MemStackOr written staged (fun _ => False) := hTab.1.to_memStackOr hRoomW.2
    exact ((((f1.then_stack f2).then_stack f3).trans f4).then_stack f5).weaken
      (fun _ h => h.elim id id)
  have hFr : MemStackOr b.sPre staged
      (fun x => inSpan (b.dataPtr 0) PvOff.size x ∨ inSpan (b.dataPtr 1) PvRecOff.size x) :=
    fun x hx => (hFrInit x hx).trans (congrFun hmem x)
  have hCfg : DepCfg initial staged :=
    ⟨hTab.2.2.1.1.trans (hApply.2.2.1.1.trans (hPrice.2.2.1.trans
      (hPre.2.2.2.1.trans hInit.2.2.2.1.1))),
     hTab.2.2.1.2.trans (hApply.2.2.1.2.trans (hPriceL.trans
      (hPre.2.2.2.2.trans hInit.2.2.2.1.2)))⟩
  have hSlotEq : slot = c.slot := hPre.1.trans (hInit.2.2.1.trans hslot)
  have hClTab : ∀ {q n : Ptr}, SpanValid q n → AccMemUnchanged written staged q n :=
    fun hsp => hTab.1.accMemUnchanged (Nat.le_trans hRoomW.2 hsp.1) (fun _ _ h => h)
  have hClPrice : ∀ {q n : Ptr}, SpanValid q n → AccMemUnchanged preState priced q n :=
    fun hsp => hPrice.2.1.accMemUnchanged (Nat.le_trans hRoomP.2 hsp.1) (fun _ _ h => h)
  have hClPre : ∀ {q n : Ptr}, SpanValid q n → AccMemUnchanged initialized preState q n :=
    fun hsp => hPre.2.1.accMemUnchanged (Nat.le_trans hRoomI.2 hsp.1) (fun _ _ h => h)
  have hClPoolI : AccMemUnchanged initial initialized a.vault.dataPtr PvOff.size :=
    hInit.1.accMemUnchanged pb.poolSpan
      (fun _ hx => not_inSpan_of_spansDisjoint (spansDisjoint_symm pb.sep) hx)
  have hFrDirty := dep_frame_dirty pb.nd pb.poolSize pb.recSize hFr
  have hOut : AgaveAuto.AccountFrame c (commitTx c metas signers staged)
      (fun k => k = b.key 0 ∨ k = b.key 1) :=
    AgaveAuto.accountFrame_of_avoid bounds (pid := p.program) (s := b.sPre) rfl hFrDirty
      (AgaveAuto.SlotsAvoid.of_dirtyDataSlots (fun i hi => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with h | h
        · exact Or.inl (congrArg b.key (Fin.ext h))
        · exact Or.inr (congrArg b.key (Fin.ext h))))
  have hTim : timing p (commitTx c metas signers staged) = timing p c := by
    by_cases hk0 : p.key = b.key 0
    · have hrb := (TxCommitFrame.readback_of_header pb.wrPool
        (b.hdr_unchanged_of_inDirtyDataSlots hFrDirty (pb.nd 0))).1
      have hl : staged.readU64 (a.vault.dataPtr + PvOff.lockupSlots) =
          initial.readU64 (a.vault.dataPtr + PvOff.lockupSlots) :=
        ((hClTab pb.poolSpan).readU64 pb.poolSpan (off := PvOff.lockupSlots) (by decide)).symm.trans
        (hApply.2.2.2.1.trans
        (((hClPrice pb.poolSpan).readU64 pb.poolSpan (off := PvOff.lockupSlots)
          (by decide)).symm.trans
        (((hClPre pb.poolSpan).readU64 pb.poolSpan (off := PvOff.lockupSlots)
          (by decide)).symm.trans
        (hClPoolI.readU64 pb.poolSpan (off := PvOff.lockupSlots) (by decide)).symm)))
      have hd : staged.readU64 (a.vault.dataPtr + PvOff.withdrawDelaySlots) =
          initial.readU64 (a.vault.dataPtr + PvOff.withdrawDelaySlots) :=
        ((hClTab pb.poolSpan).readU64 pb.poolSpan (off := PvOff.withdrawDelaySlots)
          (by decide)).symm.trans
        (hApply.2.2.2.2.1.trans
        (((hClPrice pb.poolSpan).readU64 pb.poolSpan (off := PvOff.withdrawDelaySlots)
          (by decide)).symm.trans
        (((hClPre pb.poolSpan).readU64 pb.poolSpan (off := PvOff.withdrawDelaySlots)
          (by decide)).symm.trans
        (hClPoolI.readU64 pb.poolSpan (off := PvOff.withdrawDelaySlots) (by decide)).symm)))
      have hpostL : byteArrayReadU64 ((commitTx c metas signers staged).acctOrEmpty (b.key 0)).data
          PvOff.lockupSlots.toNat = staged.readU64 (b.dataPtr 0 + PvOff.lockupSlots) := by
        have hfit : PvOff.lockupSlots.toNat + 8 ≤ (b.acct 0).data.size := by
          rw [pb.poolSize]
          decide
        rw [hrb.data_eq, byteArrayReadU64_readByteArray _ _ _ _ hfit
          (by have := hrb.span_valid.2
              omega)]
        rfl
      have hpostD : byteArrayReadU64 ((commitTx c metas signers staged).acctOrEmpty (b.key 0)).data
          PvOff.withdrawDelaySlots.toNat =
          staged.readU64 (b.dataPtr 0 + PvOff.withdrawDelaySlots) := by
        have hfit : PvOff.withdrawDelaySlots.toNat + 8 ≤ (b.acct 0).data.size := by
          rw [pb.poolSize]
          decide
        rw [hrb.data_eq, byteArrayReadU64_readByteArray _ _ _ _ hfit
          (by have := hrb.span_valid.2
              omega)]
        rfl
      have hpre64 : ∀ (off : UInt64), off.toNat + 8 ≤ 304 →
          initial.readU64 (b.dataPtr 0 + off) = byteArrayReadU64 (b.acct 0).data off.toNat := by
        intro off hf
        rw [← hInitEq, serializeTxWithCpi_readU64]
        simpa only [UInt64.ofNat_toNat, TxSlotBundle.dataPtr, TxSlotBundle.slotPtr,
          TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta,
          show ((0 : Fin 10) : Nat) = 0 from rfl] using
          serializeTx_slot_readU64 c metas signers ix p.program bounds
            (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 0 (pb.nd 0)) off.toNat
            (by change off.toNat + 8 ≤ (b.acct 0).data.size
                rw [pb.poolSize]
                exact hf)
      unfold timing
      simp only [hk, hk0]
      rw [pb.epool] at hl hd
      change staged.readU64 (b.dataPtr 0 + PvOff.lockupSlots) =
        initial.readU64 (b.dataPtr 0 + PvOff.lockupSlots) at hl
      change staged.readU64 (b.dataPtr 0 + PvOff.withdrawDelaySlots) =
        initial.readU64 (b.dataPtr 0 + PvOff.withdrawDelaySlots) at hd
      rw [hpostL, hpostD, hl, hd, hpre64 PvOff.lockupSlots (by decide),
        hpre64 PvOff.withdrawDelaySlots (by decide)]
      rfl
    · by_cases hk1 : p.key = b.key 1
      · obtain ⟨_, _, hInv⟩ := vault_live_of_ledger hk inv
        obtain ⟨v, hv, _, hvsz, _⟩ := hInv.vaultLive
        have hsz : (b.acct 1).data.size = PvOff.size.toNat := by
          change (c.acctOrEmpty (b.key 1)).data.size = PvOff.size.toNat
          rw [← hk1, Chain.acctOrEmpty, hv]
          exact hvsz
        have h152 := pb.recSize
        change (b.acct 1).data.size = 304 at hsz
        change (b.acct 1).data.size = 152 at h152
        omega
      · exact timing_eq_of_frame hOut (fun hc => hc.elim hk0 hk1)
  have hRecLast : staged.readU64 (b.dataPtr 1 + PvRecOff.lastDepositSlot) = c.slot := by
    have h := ((hClTab pb.recSpan).readU64 pb.recSpan (off := PvRecOff.lastDepositSlot)
      (by decide)).symm.trans (hApply.2.2.2.2.2.2.2.1.trans hSlotEq)
    rwa [pb.erec] at h
  have hRecPend : staged.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) =
      (if initial.readU32 (b.dataPtr 1 + PvRecOff.magic) == 0 then 0
        else initial.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)) := by
    have h := ((hClTab pb.recSpan).readU64 pb.recSpan (off := PvRecOff.pendingWithdrawShares)
      (by decide)).symm.trans (hApply.2.2.2.2.2.1.trans
      (((hClPrice pb.recSpan).readU64 pb.recSpan (off := PvRecOff.pendingWithdrawShares)
        (by decide)).symm.trans
      (((hClPre pb.recSpan).readU64 pb.recSpan (off := PvRecOff.pendingWithdrawShares)
        (by decide)).symm.trans hInit.2.2.2.2.1)))
    rwa [pb.erec] at h
  have hRecUnl : staged.readU64 (b.dataPtr 1 + PvRecOff.withdrawUnlockSlot) =
      (if initial.readU32 (b.dataPtr 1 + PvRecOff.magic) == 0 then 0
        else initial.readU64 (b.dataPtr 1 + PvRecOff.withdrawUnlockSlot)) := by
    have h := ((hClTab pb.recSpan).readU64 pb.recSpan (off := PvRecOff.withdrawUnlockSlot)
      (by decide)).symm.trans (hApply.2.2.2.2.2.2.1.trans
      (((hClPrice pb.recSpan).readU64 pb.recSpan (off := PvRecOff.withdrawUnlockSlot)
        (by decide)).symm.trans
      (((hClPre pb.recSpan).readU64 pb.recSpan (off := PvRecOff.withdrawUnlockSlot)
        (by decide)).symm.trans hInit.2.2.2.2.2.1)))
    rwa [pb.erec] at h
  have hRecExist : initial.readU32 (b.dataPtr 1 + PvRecOff.magic) ≠ 0 →
      staged.readU32 (b.dataPtr 1 + PvRecOff.magic) =
        initial.readU32 (b.dataPtr 1 + PvRecOff.magic) ∧
      readPubkey staged (b.dataPtr 1 + PvRecOff.vault) =
        readPubkey initial (b.dataPtr 1 + PvRecOff.vault) ∧
      readPubkey staged (b.dataPtr 1 + PvRecOff.owner) =
        readPubkey initial (b.dataPtr 1 + PvRecOff.owner) := by
    intro hne
    have hEq := hInit.2.2.2.2.2.2 (by rwa [pb.erec])
    have hm := ((hClTab pb.recSpan).readU32 pb.recSpan (off := PvRecOff.magic)
      (by decide)).symm.trans
      (hApplyF.2.2.2.2.2.1.trans
      (((hClPrice pb.recSpan).readU32 pb.recSpan (off := PvRecOff.magic) (by decide)).symm.trans
      (((hClPre pb.recSpan).readU32 pb.recSpan (off := PvRecOff.magic) (by decide)).symm.trans
      (congrArg (fun s => s.readU32 (a.receipt.dataPtr + PvRecOff.magic)) hEq))))
    have hv := ((hClTab pb.recSpan).readPubkey pb.recSpan (off := PvRecOff.vault)
      (by decide)).symm.trans
      (hApplyF.2.2.2.2.2.2.trans
      (((hClPrice pb.recSpan).readPubkey pb.recSpan (off := PvRecOff.vault) (by decide)).symm.trans
      (((hClPre pb.recSpan).readPubkey pb.recSpan (off := PvRecOff.vault) (by decide)).symm.trans
      (congrArg (fun s => readPubkey s (a.receipt.dataPtr + PvRecOff.vault)) hEq))))
    have ho := ((hClTab pb.recSpan).readPubkey pb.recSpan (off := PvRecOff.owner)
      (by decide)).symm.trans
      (hApply.2.2.2.2.2.2.2.2.trans
      (((hClPrice pb.recSpan).readPubkey pb.recSpan (off := PvRecOff.owner) (by decide)).symm.trans
      (((hClPre pb.recSpan).readPubkey pb.recSpan (off := PvRecOff.owner) (by decide)).symm.trans
      (congrArg (fun s => readPubkey s (a.receipt.dataPtr + PvRecOff.owner)) hEq))))
    rw [pb.erec] at hm hv ho
    exact ⟨hm, hv, ho⟩
  rw [← hInitEq] at hCfg hRecPend hRecUnl hRecExist
  exact ⟨b, pb, hFr, hRoomS, hCfg, hTab.2.2.2, hOut, hTim, hRecLast, hRecPend, hRecUnl, hRecExist⟩

end Percolator.Verify.TypedSameSlotPoolVaultDepBook

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolVaultDepBook."

#print axioms Percolator.Verify.TypedSameSlotPoolVaultDepBook.dep_bookkeeping_same_slot
