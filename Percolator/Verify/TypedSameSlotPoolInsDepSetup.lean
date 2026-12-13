import Percolator.Verify.TypedSameSlotPoolInsDepBundle

/-!
Post-commit readback translation for `InsuranceModule` Op 1 (`Deposit`),
converting `InsDepCpiBundle` into `InsDepReadback` on `commitTx`.
-/

namespace Percolator.Verify.TypedSameSlotPoolInsDepSetup

open LeanSVM LeanSVM.Verify Percolator
open Percolator.InsuranceModule
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedSameSlotPoolTypes
open Percolator.Verify.TypedSameSlotPoolInsDepBundle

/-- Post-commit field readbacks for a successful `InsuranceModule.handleDeposit`. -/
structure InsDepReadback (p : Pool) (c post : Chain) where
  poolKey : Pubkey
  recKey : Pubkey
  recSize : (c.acctOrEmpty recKey).data.size = InsRecOff.size.toNat
  recOwner : (c.acctOrEmpty recKey).owner = p.program
  poolCool : byteArrayReadU64 (post.acctOrEmpty poolKey).data InsPoolOff.cooldownSlots.toNat =
    byteArrayReadU64 (c.acctOrEmpty poolKey).data InsPoolOff.cooldownSlots.toNat
  poolDelay : byteArrayReadU64 (post.acctOrEmpty poolKey).data InsPoolOff.withdrawDelaySlots.toNat =
    byteArrayReadU64 (c.acctOrEmpty poolKey).data InsPoolOff.withdrawDelaySlots.toNat
  poolKind : byteArrayRead (post.acctOrEmpty poolKey).data InsPoolOff.poolKind.toNat =
    byteArrayRead (c.acctOrEmpty poolKey).data InsPoolOff.poolKind.toNat
  poolMagic : byteArrayReadU32 (post.acctOrEmpty poolKey).data InsPoolOff.magic.toNat = MAGIC_INS_POOL
  recPostMagic : byteArrayReadU32 (post.acctOrEmpty recKey).data InsRecOff.magic.toNat = MAGIC_INS_RECPT
  recPostPool : byteArrayReadPubkey (post.acctOrEmpty recKey).data InsRecOff.pool.toNat = poolKey
  recPostLast : byteArrayReadU64 (post.acctOrEmpty recKey).data InsRecOff.lastDepositSlot.toNat = c.slot
  recPostPending : byteArrayReadU64 (post.acctOrEmpty recKey).data InsRecOff.pendingWithdrawShares.toNat =
    if byteArrayReadU32 (c.acctOrEmpty recKey).data InsRecOff.magic.toNat == 0 then 0
    else byteArrayReadU64 (c.acctOrEmpty recKey).data InsRecOff.pendingWithdrawShares.toNat
  recPostUnlock : byteArrayReadU64 (post.acctOrEmpty recKey).data InsRecOff.withdrawUnlockSlot.toNat =
    if byteArrayReadU32 (c.acctOrEmpty recKey).data InsRecOff.magic.toNat == 0 then 0
    else byteArrayReadU64 (c.acctOrEmpty recKey).data InsRecOff.withdrawUnlockSlot.toNat
  recOwnerEq : byteArrayReadU32 (c.acctOrEmpty recKey).data InsRecOff.magic.toNat ≠ 0 →
    byteArrayReadPubkey (post.acctOrEmpty recKey).data InsRecOff.owner.toNat =
      byteArrayReadPubkey (c.acctOrEmpty recKey).data InsRecOff.owner.toNat
  recPre : byteArrayReadU32 (c.acctOrEmpty recKey).data InsRecOff.magic.toNat = 0 ∨
    (byteArrayReadU32 (c.acctOrEmpty recKey).data InsRecOff.magic.toNat = MAGIC_INS_RECPT ∧
      byteArrayReadPubkey (c.acctOrEmpty recKey).data InsRecOff.pool.toNat = poolKey)
  otherRec : ∀ r, r ≠ poolKey → r ≠ recKey → receipt p post r = receipt p c r
  otherPool : p.key ≠ poolKey → p.key ≠ recKey → (c.acctOrEmpty p.key).owner = p.program →
    timing p post = timing p c ∧
      byteArrayRead (post.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat =
        byteArrayRead (c.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat

private theorem commitTx_mem_eq (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    {s t : SvmState} (mem : s.mem = t.mem) :
    commitTx c metas signers s = commitTx c metas signers t := by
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

theorem ins_dep_post_readback {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (hk : p.kind = .insurance ∨ p.kind = .buffer)
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict p.program hCpi)
    (run : InsuranceModule.handleDeposit ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix p.program hCpi) = .ok () t) :
    Nonempty (InsDepReadback p c (commitTx c metas signers t)) := by
  obtain ⟨B⟩ := ins_dep_cpi_bundle (p := p) hk bounds env run
  rw [commitTx_mem_eq c metas signers B.loggedMem]
  have sizeNat (i : Fin 10) : (UInt64.ofNat (B.b.acct i).data.size).toNat = (B.b.acct i).data.size :=
    UInt64.toNat_ofNat_of_lt' (by
      have := (B.b.slot_info (B.nd i)).2.1
      change (B.b.acct i).data.size < 2 ^ 64
      omega)
  have recFits : InsRecOff.size.toNat ≤ (B.b.acct 1).data.size := Nat.le_of_eq B.recSize.symm
  have poolSpan : SpanValid (B.b.dataPtr 0) InsPoolOff.size :=
    FrameAuto.slot_spanValid (FrameAuto.slot_data_span (b := B.b) (i := 0) (w := InsPoolOff.size)
      (B.nd 0) (Nat.le_trans B.poolSize (Nat.le_add_right _ _))) (B.nd 0)
  have recSpan : SpanValid (B.b.dataPtr 1) InsRecOff.size :=
    FrameAuto.slot_spanValid (FrameAuto.slot_data_span (b := B.b) (i := 1) (w := InsRecOff.size)
      (B.nd 1) (Nat.le_trans recFits (Nat.le_add_right _ _))) (B.nd 1)
  have pre64 (i : Fin 10) (off : UInt64) (fit : off.toNat + 8 ≤ (B.b.acct i).data.size) :
      B.initial.readU64 (B.b.dataPtr i.val + off) = byteArrayReadU64 (B.b.acct i).data off.toNat := by
    have sm : AccMemUnchanged B.b.sPre B.initial (B.b.dataPtr i.val) (UInt64.ofNat (B.b.acct i).data.size) :=
      fun x _ => congrFun B.initialMem.symm x
    exact (sm.readU64 (B.b.slot_spanValid (B.nd i)).1 (off := off) (by rwa [sizeNat])).symm.trans (by
      simpa only [UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr, TxSlotBundle.slotPtr,
        TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta] using
        serializeTx_slot_readU64 c metas signers ix p.program bounds
          (Nat.lt_of_lt_of_le i.isLt B.b.hLen) (B.b.hNonDup i (B.nd i)) off.toNat fit)
  have pre32 (i : Fin 10) (off : UInt64) (fit : off.toNat + 4 ≤ (B.b.acct i).data.size) :
      B.initial.readU32 (B.b.dataPtr i.val + off) = byteArrayReadU32 (B.b.acct i).data off.toNat := by
    have sm : AccMemUnchanged B.b.sPre B.initial (B.b.dataPtr i.val) (UInt64.ofNat (B.b.acct i).data.size) :=
      fun x _ => congrFun B.initialMem.symm x
    exact (sm.readU32 (B.b.slot_spanValid (B.nd i)).1 (off := off) (by rwa [sizeNat])).symm.trans (by
      simpa only [UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr, TxSlotBundle.slotPtr,
        TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta] using
        serializeTx_slot_readU32 c metas signers ix p.program bounds
          (Nat.lt_of_lt_of_le i.isLt B.b.hLen) (B.b.hNonDup i (B.nd i)) off.toNat fit)
  have pre8 (i : Fin 10) (off : UInt64) (fit : off.toNat < (B.b.acct i).data.size) :
      B.initial.readU8 (B.b.dataPtr i.val + off) = byteArrayRead (B.b.acct i).data off.toNat := by
    have sm : AccMemUnchanged B.b.sPre B.initial (B.b.dataPtr i.val) (UInt64.ofNat (B.b.acct i).data.size) :=
      fun x _ => congrFun B.initialMem.symm x
    exact (sm.readU8 (B.b.slot_spanValid (B.nd i)).1 (off := off) (by rwa [sizeNat])).symm.trans (by
      simpa only [UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr, TxSlotBundle.slotPtr,
        TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta] using
        serializeTx_slot_readU8 c metas signers ix p.program bounds
          (Nat.lt_of_lt_of_le i.isLt B.b.hLen) (B.b.hNonDup i (B.nd i)) off.toNat fit)
  have preKey (i : Fin 10) (off : UInt64) (fit : off.toNat + 32 ≤ (B.b.acct i).data.size) :
      readPubkey B.initial (B.b.dataPtr i.val + off) = byteArrayReadPubkey (B.b.acct i).data off.toNat := by
    have sm : AccMemUnchanged B.b.sPre B.initial (B.b.dataPtr i.val) (UInt64.ofNat (B.b.acct i).data.size) :=
      fun x _ => congrFun B.initialMem.symm x
    exact (sm.readPubkey (B.b.slot_spanValid (B.nd i)).1 (off := off) (by rwa [sizeNat])).symm.trans (by
      simpa only [UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr, TxSlotBundle.slotPtr,
        TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta] using
        serializeTx_slot_readPubkey c metas signers ix p.program bounds
          (Nat.lt_of_lt_of_le i.isLt B.b.hLen) (B.b.hNonDup i (B.nd i)) off.toNat fit)
  have postPool64 (off : UInt64) (fit : off.toNat + 8 ≤ InsPoolOff.size.toNat) :
      byteArrayReadU64 ((commitTx c metas signers B.final).acctOrEmpty (B.b.key 0)).data off.toNat =
        B.written.readU64 (B.b.dataPtr 0 + off) := by
    rw [B.poolRb.data_eq, byteArrayReadU64_readByteArray _ _ _ _ (Nat.le_trans fit B.poolSize) (by
      have := B.poolRb.span_valid.2
      have := B.poolSize
      omega)]
    simp only [UInt64.ofNat_toNat]
    exact (B.poolUnch.readU64 (B.b.slot_spanValid (B.nd 0)).1 (off := off) (by
      rw [sizeNat]
      exact Nat.le_trans fit B.poolSize)).symm
  have postRec64 (off : UInt64) (fit : off.toNat + 8 ≤ InsRecOff.size.toNat) :
      byteArrayReadU64 ((commitTx c metas signers B.final).acctOrEmpty (B.b.key 1)).data off.toNat =
        B.written.readU64 (B.b.dataPtr 1 + off) := by
    rw [B.recRb.data_eq, byteArrayReadU64_readByteArray _ _ _ _ (Nat.le_trans fit recFits) (by
      have := B.recRb.span_valid.2
      omega)]
    simp only [UInt64.ofNat_toNat]
    exact (B.recUnch.readU64 (B.b.slot_spanValid (B.nd 1)).1 (off := off) (by
      rw [sizeNat]
      exact Nat.le_trans fit recFits)).symm
  have oldMagicEq : B.priced.readU32 (B.b.dataPtr 1 + InsRecOff.magic) =
      byteArrayReadU32 (B.b.acct 1).data InsRecOff.magic.toNat := by
    rw [← (B.cleanBefore recSpan).readU32 recSpan (off := InsRecOff.magic) (by decide)]
    exact pre32 1 InsRecOff.magic (Nat.le_trans (by decide) recFits)
  refine ⟨⟨B.b.key 0, B.b.key 1, B.recSize, B.recOwner, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    B.otherRec, B.otherPool⟩⟩
  · rw [postPool64 InsPoolOff.cooldownSlots (by decide), B.poolCoolW,
      ← B.initPoolUnch.readU64 poolSpan (off := InsPoolOff.cooldownSlots) (by decide),
      ← (B.cleanBefore poolSpan).readU64 poolSpan (off := InsPoolOff.cooldownSlots) (by decide)]
    exact pre64 0 InsPoolOff.cooldownSlots (Nat.le_trans (by decide) B.poolSize)
  · rw [postPool64 InsPoolOff.withdrawDelaySlots (by decide), B.poolDelayW,
      ← (B.cleanBefore poolSpan).readU64 poolSpan (off := InsPoolOff.withdrawDelaySlots) (by decide)]
    exact pre64 0 InsPoolOff.withdrawDelaySlots (Nat.le_trans (by decide) B.poolSize)
  · rw [B.poolRb.data_eq, byteArrayRead_readByteArray _ _ _ _
      (Nat.lt_of_lt_of_le (by decide) B.poolSize)]
    have hu := (B.poolUnch.readU8 (B.b.slot_spanValid (B.nd 0)).1 (off := InsPoolOff.poolKind) (by
      rw [sizeNat]
      exact Nat.lt_of_lt_of_le (by decide) B.poolSize)).symm
    change B.final.readU8 (B.b.dataPtr 0 + InsPoolOff.poolKind) = _
    rw [hu, B.poolKindW,
      ← B.initPoolUnch.readU8 poolSpan (off := InsPoolOff.poolKind) (by decide),
      ← (B.cleanBefore poolSpan).readU8 poolSpan (off := InsPoolOff.poolKind) (by decide)]
    exact pre8 0 InsPoolOff.poolKind (Nat.lt_of_lt_of_le (by decide) B.poolSize)
  · rw [B.poolRb.data_eq, byteArrayReadU32_readByteArray _ _ _ _
      (Nat.le_trans (by decide) B.poolSize) (by
        have := B.poolRb.span_valid.2
        omega)]
    have hu := (B.poolUnch.readU32 (B.b.slot_spanValid (B.nd 0)).1 (off := InsPoolOff.magic) (by
      rw [sizeNat]
      exact Nat.le_trans (by decide) B.poolSize)).symm
    change B.final.readU32 (B.b.dataPtr 0 + InsPoolOff.magic) = _
    rw [hu, B.poolMagicW,
      ← B.initPoolUnch.readU32 poolSpan (off := InsPoolOff.magic) (by decide),
      ← (B.cleanBefore poolSpan).readU32 poolSpan (off := InsPoolOff.magic) (by decide)]
    exact B.poolMagicPre
  · rw [B.recRb.data_eq, byteArrayReadU32_readByteArray _ _ _ _
      (Nat.le_trans (by decide) recFits) (by
        have := B.recRb.span_valid.2
        omega)]
    have hu := (B.recUnch.readU32 (B.b.slot_spanValid (B.nd 1)).1 (off := InsRecOff.magic) (by
      rw [sizeNat]
      exact Nat.le_trans (by decide) recFits)).symm
    change B.final.readU32 (B.b.dataPtr 1 + InsRecOff.magic) = _
    exact hu.trans B.recMagicW
  · rw [B.recRb.data_eq, byteArrayReadPubkey_readByteArray _ _ _ _
      (Nat.le_trans (by decide) recFits) (by
        have := B.recRb.span_valid.2
        omega)]
    have hu := (B.recUnch.readPubkey (B.b.slot_spanValid (B.nd 1)).1 (off := InsRecOff.pool) (by
      rw [sizeNat]
      exact Nat.le_trans (by decide) recFits)).symm
    change readPubkey B.final (B.b.dataPtr 1 + InsRecOff.pool) = _
    exact hu.trans B.recPoolW
  · rw [postRec64 InsRecOff.lastDepositSlot (by decide), B.recLastW, B.initSlotEq]
  · rw [postRec64 InsRecOff.pendingWithdrawShares (by decide), B.recPendW, oldMagicEq,
      ← (B.cleanBefore recSpan).readU64 recSpan (off := InsRecOff.pendingWithdrawShares) (by decide)]
    have hp1 : B.initial.readU64 (B.b.dataPtr 1 + InsRecOff.pendingWithdrawShares) =
        byteArrayReadU64 (B.b.acct 1).data InsRecOff.pendingWithdrawShares.toNat :=
      pre64 1 InsRecOff.pendingWithdrawShares (Nat.le_trans (by decide) recFits)
    rw [hp1]
    rfl
  · rw [postRec64 InsRecOff.withdrawUnlockSlot (by decide), B.recUnlW, oldMagicEq,
      ← (B.cleanBefore recSpan).readU64 recSpan (off := InsRecOff.withdrawUnlockSlot) (by decide)]
    have hu1 : B.initial.readU64 (B.b.dataPtr 1 + InsRecOff.withdrawUnlockSlot) =
        byteArrayReadU64 (B.b.acct 1).data InsRecOff.withdrawUnlockSlot.toNat :=
      pre64 1 InsRecOff.withdrawUnlockSlot (Nat.le_trans (by decide) recFits)
    rw [hu1]
    rfl
  · intro hne
    rw [B.recRb.data_eq, byteArrayReadPubkey_readByteArray _ _ _ _
      (Nat.le_trans (by decide) recFits) (by
        have := B.recRb.span_valid.2
        omega)]
    have hu := (B.recUnch.readPubkey (B.b.slot_spanValid (B.nd 1)).1 (off := InsRecOff.owner) (by
      rw [sizeNat]
      exact Nat.le_trans (by decide) recFits)).symm
    change readPubkey B.final (B.b.dataPtr 1 + InsRecOff.owner) = _
    have h1 := hu.trans (B.recOwnW (oldMagicEq.symm ▸ hne))
    have h2 := (B.cleanBefore recSpan).readPubkey recSpan (off := InsRecOff.owner) (by decide)
    have h3 : readPubkey B.initial (B.b.dataPtr 1 + InsRecOff.owner) =
        byteArrayReadPubkey (B.b.acct 1).data InsRecOff.owner.toNat :=
      preKey 1 InsRecOff.owner (Nat.le_trans (by decide) recFits)
    exact h1.trans (h2.symm.trans h3)
  · rcases B.recPre with h0 | ⟨hmag, hbp⟩
    · exact Or.inl (oldMagicEq ▸ h0)
    · refine Or.inr ⟨oldMagicEq ▸ hmag, ?_⟩
      have hb := (B.cleanBefore recSpan).readPubkey recSpan (off := InsRecOff.pool) (by decide)
      have hk1 : readPubkey B.initial (B.b.dataPtr 1 + InsRecOff.pool) =
          byteArrayReadPubkey (B.b.acct 1).data InsRecOff.pool.toNat :=
        preKey 1 InsRecOff.pool (Nat.le_trans (by decide) recFits)
      change byteArrayReadPubkey (B.b.acct 1).data InsRecOff.pool.toNat = B.b.key 0
      rw [← hk1, hb]
      exact hbp

end Percolator.Verify.TypedSameSlotPoolInsDepSetup

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolInsDepSetup."

#print axioms Percolator.Verify.TypedSameSlotPoolInsDepSetup.ins_dep_post_readback
