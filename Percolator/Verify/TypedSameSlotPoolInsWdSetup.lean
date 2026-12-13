import Percolator.Verify.TypedSameSlotPoolInsWdPre

/-!
Post-commit readback translation for `InsuranceModule` Op 2 (`Withdraw`),
converting `InsWdCpiBundle` into `InsWdReadback` on `commitTx`.
-/

namespace Percolator.Verify.TypedSameSlotPoolInsWdSetup

open LeanSVM LeanSVM.Verify Percolator
open Percolator.InsuranceModule
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedSameSlotPoolTypes
open Percolator.Verify.TypedSameSlotPoolInsWdPre

/-- Post-commit field readbacks for a successful `InsuranceModule.handleWithdraw`. -/
structure InsWdReadback (p : Pool) (c post : Chain) (metas : List TxAccMeta) (ix : ByteArray) where
  poolKey : Pubkey
  recKey : Pubkey
  ownKey : Pubkey
  meta0 : (metas[0]?).map TxAccMeta.key = some poolKey
  meta1 : (metas[1]?).map TxAccMeta.key = some recKey
  meta2 : (metas[2]?).map TxAccMeta.key = some ownKey
  recSize : (c.acctOrEmpty recKey).data.size = InsRecOff.size.toNat
  recOwner : (c.acctOrEmpty recKey).owner = p.program
  poolCool : byteArrayReadU64 (post.acctOrEmpty poolKey).data InsPoolOff.cooldownSlots.toNat =
    byteArrayReadU64 (c.acctOrEmpty poolKey).data InsPoolOff.cooldownSlots.toNat
  poolDelay : byteArrayReadU64 (post.acctOrEmpty poolKey).data InsPoolOff.withdrawDelaySlots.toNat =
    byteArrayReadU64 (c.acctOrEmpty poolKey).data InsPoolOff.withdrawDelaySlots.toNat
  poolKind : byteArrayRead (post.acctOrEmpty poolKey).data InsPoolOff.poolKind.toNat =
    byteArrayRead (c.acctOrEmpty poolKey).data InsPoolOff.poolKind.toNat
  poolMagic : byteArrayReadU32 (post.acctOrEmpty poolKey).data InsPoolOff.magic.toNat = MAGIC_INS_POOL
  recPreMagic : byteArrayReadU32 (c.acctOrEmpty recKey).data InsRecOff.magic.toNat = MAGIC_INS_RECPT
  recPrePool : byteArrayReadPubkey (c.acctOrEmpty recKey).data InsRecOff.pool.toNat = poolKey
  recPreOwn : byteArrayReadPubkey (c.acctOrEmpty recKey).data InsRecOff.owner.toNat = ownKey
  recPostMagic : byteArrayReadU32 (post.acctOrEmpty recKey).data InsRecOff.magic.toNat = MAGIC_INS_RECPT
  recPostPool : byteArrayReadPubkey (post.acctOrEmpty recKey).data InsRecOff.pool.toNat = poolKey
  recPostOwn : byteArrayReadPubkey (post.acctOrEmpty recKey).data InsRecOff.owner.toNat = ownKey
  hcool : 0 < (byteArrayReadU64 (c.acctOrEmpty poolKey).data InsPoolOff.cooldownSlots.toNat).toNat →
    (byteArrayReadU64 (c.acctOrEmpty recKey).data InsRecOff.lastDepositSlot.toNat).toNat +
      (byteArrayReadU64 (c.acctOrEmpty poolKey).data InsPoolOff.cooldownSlots.toNat).toNat ≤ c.slot.toNat
  hdelay : 0 < (byteArrayReadU64 (c.acctOrEmpty poolKey).data InsPoolOff.withdrawDelaySlots.toNat).toNat →
    (byteArrayReadU64 ix 1).toNat ≤
      (byteArrayReadU64 (c.acctOrEmpty recKey).data InsRecOff.pendingWithdrawShares.toNat).toNat ∧
    (byteArrayReadU64 (c.acctOrEmpty recKey).data InsRecOff.withdrawUnlockSlot.toNat).toNat ≤ c.slot.toNat ∧
    (byteArrayReadU64 (post.acctOrEmpty recKey).data InsRecOff.pendingWithdrawShares.toNat).toNat ≤
      (byteArrayReadU64 (c.acctOrEmpty recKey).data InsRecOff.pendingWithdrawShares.toNat).toNat -
        (byteArrayReadU64 ix 1).toNat
  hshares : (byteArrayReadU64 ix 1).toNat ≤
      (byteArrayReadU64 (c.acctOrEmpty recKey).data InsRecOff.shares.toNat).toNat ∧
    (byteArrayReadU64 (post.acctOrEmpty recKey).data InsRecOff.shares.toNat).toNat ≤
      (byteArrayReadU64 (c.acctOrEmpty recKey).data InsRecOff.shares.toNat).toNat -
        (byteArrayReadU64 ix 1).toNat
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

theorem ins_wd_post_readback {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (hk : p.kind = .insurance ∨ p.kind = .buffer)
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict p.program hCpi)
    (run : InsuranceModule.handleWithdraw ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix p.program hCpi) = .ok () t) :
    Nonempty (InsWdReadback p c (commitTx c metas signers t) metas ix) := by
  obtain ⟨B⟩ := ins_wd_cpi_bundle (p := p) hk bounds env run
  rw [commitTx_mem_eq c metas signers B.loggedMem]
  have sizeNat (i : Fin 10) : (UInt64.ofNat (B.b.acct i).data.size).toNat = (B.b.acct i).data.size :=
    UInt64.toNat_ofNat_of_lt' (by
      have := (B.b.slot_info (B.nd i)).2.1
      change (B.b.acct i).data.size < 2 ^ 64
      omega)
  have recFits : InsRecOff.size.toNat ≤ (B.b.acct 1).data.size := Nat.le_of_eq B.recSize.symm
  have metaAt (i : Fin 10) : (metas[i.val]?).map TxAccMeta.key = some (B.b.key i) := by
    simp only [TxSlotBundle.key, TxSlotBundle.accMeta]
    rw [List.getElem?_eq_getElem (by
      have := B.b.hLen
      have := i.isLt
      omega)]
    rfl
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
  have hCoolPre : B.initial.readU64 (B.b.dataPtr 0 + InsPoolOff.cooldownSlots) =
      byteArrayReadU64 (B.b.acct 0).data InsPoolOff.cooldownSlots.toNat :=
    pre64 0 InsPoolOff.cooldownSlots (Nat.le_trans (by decide) B.poolSize)
  have hDelPre : B.initial.readU64 (B.b.dataPtr 0 + InsPoolOff.withdrawDelaySlots) =
      byteArrayReadU64 (B.b.acct 0).data InsPoolOff.withdrawDelaySlots.toNat :=
    pre64 0 InsPoolOff.withdrawDelaySlots (Nat.le_trans (by decide) B.poolSize)
  have hShPre : B.initial.readU64 (B.b.dataPtr 1 + InsRecOff.shares) =
      byteArrayReadU64 (B.b.acct 1).data InsRecOff.shares.toNat :=
    pre64 1 InsRecOff.shares (Nat.le_trans (by decide) recFits)
  have hLastPre : B.initial.readU64 (B.b.dataPtr 1 + InsRecOff.lastDepositSlot) =
      byteArrayReadU64 (B.b.acct 1).data InsRecOff.lastDepositSlot.toNat :=
    pre64 1 InsRecOff.lastDepositSlot (Nat.le_trans (by decide) recFits)
  have hPendPre : B.initial.readU64 (B.b.dataPtr 1 + InsRecOff.pendingWithdrawShares) =
      byteArrayReadU64 (B.b.acct 1).data InsRecOff.pendingWithdrawShares.toNat :=
    pre64 1 InsRecOff.pendingWithdrawShares (Nat.le_trans (by decide) recFits)
  have hUnlPre : B.initial.readU64 (B.b.dataPtr 1 + InsRecOff.withdrawUnlockSlot) =
      byteArrayReadU64 (B.b.acct 1).data InsRecOff.withdrawUnlockSlot.toNat :=
    pre64 1 InsRecOff.withdrawUnlockSlot (Nat.le_trans (by decide) recFits)
  have hRecMagPre : B.initial.readU32 (B.b.dataPtr 1 + InsRecOff.magic) =
      byteArrayReadU32 (B.b.acct 1).data InsRecOff.magic.toNat :=
    pre32 1 InsRecOff.magic (Nat.le_trans (by decide) recFits)
  have hRecPoolPre : readPubkey B.initial (B.b.dataPtr 1 + InsRecOff.pool) =
      byteArrayReadPubkey (B.b.acct 1).data InsRecOff.pool.toNat :=
    preKey 1 InsRecOff.pool (Nat.le_trans (by decide) recFits)
  have hRecOwnPre : readPubkey B.initial (B.b.dataPtr 1 + InsRecOff.owner) =
      byteArrayReadPubkey (B.b.acct 1).data InsRecOff.owner.toNat :=
    preKey 1 InsRecOff.owner (Nat.le_trans (by decide) recFits)
  refine ⟨⟨B.b.key 0, B.b.key 1, B.b.key 2, metaAt 0, metaAt 1, metaAt 2, B.recSize, B.recOwner,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, B.otherRec, B.otherPool⟩⟩
  · rw [postPool64 InsPoolOff.cooldownSlots (by decide), B.poolCoolW, hCoolPre]
    rfl
  · rw [postPool64 InsPoolOff.withdrawDelaySlots (by decide), B.poolDelayW, hDelPre]
    rfl
  · rw [B.poolRb.data_eq, byteArrayRead_readByteArray _ _ _ _
      (Nat.lt_of_lt_of_le (by decide) B.poolSize)]
    have hu := (B.poolUnch.readU8 (B.b.slot_spanValid (B.nd 0)).1 (off := InsPoolOff.poolKind) (by
      rw [sizeNat]
      exact Nat.lt_of_lt_of_le (by decide) B.poolSize)).symm
    change B.final.readU8 (B.b.dataPtr 0 + InsPoolOff.poolKind) = _
    rw [hu, B.poolKindW]
    exact pre8 0 InsPoolOff.poolKind (Nat.lt_of_lt_of_le (by decide) B.poolSize)
  · rw [B.poolRb.data_eq, byteArrayReadU32_readByteArray _ _ _ _
      (Nat.le_trans (by decide) B.poolSize) (by
        have := B.poolRb.span_valid.2
        omega)]
    have hu := (B.poolUnch.readU32 (B.b.slot_spanValid (B.nd 0)).1 (off := InsPoolOff.magic) (by
      rw [sizeNat]
      exact Nat.le_trans (by decide) B.poolSize)).symm
    change B.final.readU32 (B.b.dataPtr 0 + InsPoolOff.magic) = _
    exact hu.trans (B.poolMagicW.trans B.poolMagicPre)
  · exact hRecMagPre.symm.trans B.recMagicPre
  · exact hRecPoolPre.symm.trans B.recPoolPre
  · exact hRecOwnPre.symm.trans B.recOwnPre
  · rw [B.recRb.data_eq, byteArrayReadU32_readByteArray _ _ _ _
      (Nat.le_trans (by decide) recFits) (by
        have := B.recRb.span_valid.2
        omega)]
    have hu := (B.recUnch.readU32 (B.b.slot_spanValid (B.nd 1)).1 (off := InsRecOff.magic) (by
      rw [sizeNat]
      exact Nat.le_trans (by decide) recFits)).symm
    change B.final.readU32 (B.b.dataPtr 1 + InsRecOff.magic) = _
    exact hu.trans (B.recMagicW.trans B.recMagicPre)
  · rw [B.recRb.data_eq, byteArrayReadPubkey_readByteArray _ _ _ _
      (Nat.le_trans (by decide) recFits) (by
        have := B.recRb.span_valid.2
        omega)]
    have hu := (B.recUnch.readPubkey (B.b.slot_spanValid (B.nd 1)).1 (off := InsRecOff.pool) (by
      rw [sizeNat]
      exact Nat.le_trans (by decide) recFits)).symm
    change readPubkey B.final (B.b.dataPtr 1 + InsRecOff.pool) = _
    exact hu.trans (B.recPoolW.trans B.recPoolPre)
  · rw [B.recRb.data_eq, byteArrayReadPubkey_readByteArray _ _ _ _
      (Nat.le_trans (by decide) recFits) (by
        have := B.recRb.span_valid.2
        omega)]
    have hu := (B.recUnch.readPubkey (B.b.slot_spanValid (B.nd 1)).1 (off := InsRecOff.owner) (by
      rw [sizeNat]
      exact Nat.le_trans (by decide) recFits)).symm
    change readPubkey B.final (B.b.dataPtr 1 + InsRecOff.owner) = _
    exact hu.trans (B.recOwnW.trans B.recOwnPre)
  · intro hgt
    have hc := B.hcool (by
      rw [hCoolPre]
      exact hgt)
    rw [hLastPre, hCoolPre] at hc
    exact hc
  · intro hgt
    have hgt' : 0 < (B.initial.readU64 (B.b.dataPtr 0 + InsPoolOff.withdrawDelaySlots)).toNat := by
      rw [hDelPre]
      exact hgt
    obtain ⟨hbp, hun⟩ := B.hdelay hgt'
    have hpos : B.initial.readU64 (B.b.dataPtr 0 + InsPoolOff.withdrawDelaySlots) > 0 :=
      (UInt64.lt_iff_toNat_lt (a := 0)).mpr hgt'
    rw [B.burnEq, hPendPre] at hbp
    rw [hUnlPre] at hun
    refine ⟨hbp, hun, ?_⟩
    rw [postRec64 InsRecOff.pendingWithdrawShares (by decide), B.recPendW]
    simp only [hpos, ite_true]
    rw [hPendPre, B.burnEq, u64_sub_toNat_noWrap hbp]
    exact Nat.le_refl _
  · have hbs : (byteArrayReadU64 ix 1).toNat ≤
        (byteArrayReadU64 (B.b.acct 1).data InsRecOff.shares.toNat).toNat := by
      have h := B.burnLeShares
      rwa [B.burnEq, hShPre] at h
    refine ⟨hbs, ?_⟩
    rw [postRec64 InsRecOff.shares (by decide), B.sharesW, hShPre, B.burnEq,
      u64_sub_toNat_noWrap hbs]
    exact Nat.le_refl _

end Percolator.Verify.TypedSameSlotPoolInsWdSetup

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolInsWdSetup."

#print axioms Percolator.Verify.TypedSameSlotPoolInsWdSetup.ins_wd_post_readback
