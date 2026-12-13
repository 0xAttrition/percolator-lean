import Percolator.Verify.TypedSameSlotPoolInsWdSplit

/-!
Post-CPI bundle for `InsuranceModule` Op 2 (`Withdraw`), combining
`ins_wd_raw_split` with `deposit_bundle`, `ins_wd_suffix_frame`, and
`wd_field_readbacks` for Issue #138.
-/

namespace Percolator.Verify.TypedSameSlotPoolInsWdPre

open LeanSVM LeanSVM.Verify Percolator
open Percolator.InsuranceModule
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerIns
open Percolator.Verify.TypedSameSlotPoolTypes
open Percolator.Verify.TypedSameSlotPoolInsWdCpi
open Percolator.Verify.TypedSameSlotPoolInsWdHelper
open Percolator.Verify.TypedSameSlotPoolInsWdSplit

/-- Intermediate pre/post-CPI bundle for a successful `InsuranceModule.handleWithdraw`. -/
structure InsWdCpiBundle (p : Pool) (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (instruction : ByteArray) (t : SvmState) where
  b : TxSlotBundle c metas signers instruction p.program 10
  nd : ∀ i, b.nonDup i = true
  initial : SvmState
  written : SvmState
  final : SvmState
  burn : UInt64
  burnEq : burn = byteArrayReadU64 instruction 1
  initialMem : initial.mem = (serializeTx c metas signers instruction p.program).mem
  loggedMem : t.mem = final.mem
  poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size
  recSize : (b.acct 1).data.size = InsRecOff.size.toNat
  recOwner : (b.acct 1).owner = p.program
  poolMagicPre : initial.readU32 (b.dataPtr 0 + InsPoolOff.magic) = MAGIC_INS_POOL
  recMagicPre : initial.readU32 (b.dataPtr 1 + InsRecOff.magic) = MAGIC_INS_RECPT
  recPoolPre : readPubkey initial (b.dataPtr 1 + InsRecOff.pool) = b.key 0
  recOwnPre : readPubkey initial (b.dataPtr 1 + InsRecOff.owner) = b.key 2
  burnLeShares : burn.toNat ≤ (initial.readU64 (b.dataPtr 1 + InsRecOff.shares)).toNat
  hcool : 0 < (initial.readU64 (b.dataPtr 0 + InsPoolOff.cooldownSlots)).toNat →
    (initial.readU64 (b.dataPtr 1 + InsRecOff.lastDepositSlot)).toNat +
      (initial.readU64 (b.dataPtr 0 + InsPoolOff.cooldownSlots)).toNat ≤ c.slot.toNat
  hdelay : 0 < (initial.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots)).toNat →
    burn.toNat ≤ (initial.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares)).toNat ∧
      (initial.readU64 (b.dataPtr 1 + InsRecOff.withdrawUnlockSlot)).toNat ≤ c.slot.toNat
  sharesW : written.readU64 (b.dataPtr 1 + InsRecOff.shares) =
    initial.readU64 (b.dataPtr 1 + InsRecOff.shares) - burn
  poolCoolW : written.readU64 (b.dataPtr 0 + InsPoolOff.cooldownSlots) =
    initial.readU64 (b.dataPtr 0 + InsPoolOff.cooldownSlots)
  poolDelayW : written.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots) =
    initial.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots)
  poolKindW : written.readU8 (b.dataPtr 0 + InsPoolOff.poolKind) =
    initial.readU8 (b.dataPtr 0 + InsPoolOff.poolKind)
  poolMagicW : written.readU32 (b.dataPtr 0 + InsPoolOff.magic) =
    initial.readU32 (b.dataPtr 0 + InsPoolOff.magic)
  recMagicW : written.readU32 (b.dataPtr 1 + InsRecOff.magic) =
    initial.readU32 (b.dataPtr 1 + InsRecOff.magic)
  recPoolW : readPubkey written (b.dataPtr 1 + InsRecOff.pool) =
    readPubkey initial (b.dataPtr 1 + InsRecOff.pool)
  recOwnW : readPubkey written (b.dataPtr 1 + InsRecOff.owner) =
    readPubkey initial (b.dataPtr 1 + InsRecOff.owner)
  recPendW : written.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares) =
    if initial.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots) > 0 then
      initial.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares) - burn
    else initial.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares)
  poolRb : TxCommitFrame.SlotReadback b final 0
  poolUnch : AccMemUnchanged written final (b.dataPtr 0) (UInt64.ofNat (b.acct 0).data.size)
  recRb : TxCommitFrame.SlotReadback b final 1
  recUnch : AccMemUnchanged written final (b.dataPtr 1) (UInt64.ofNat (b.acct 1).data.size)
  otherRec : ∀ r, r ≠ b.key 0 → r ≠ b.key 1 →
    receipt p (commitTx c metas signers final) r = receipt p c r
  otherPool : p.key ≠ b.key 0 → p.key ≠ b.key 1 → (c.acctOrEmpty p.key).owner = p.program →
    timing p (commitTx c metas signers final) = timing p c ∧
      byteArrayRead ((commitTx c metas signers final).acctOrEmpty p.key).data
        InsPoolOff.poolKind.toNat =
      byteArrayRead (c.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat

theorem ins_wd_cpi_bundle {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {instruction : ByteArray}
    {hCpi : VerifyCpiHandler} {t : SvmState} (hk : p.kind = .insurance ∨ p.kind = .buffer)
    (bounds : AgaveTxBounds c metas signers instruction) (env : CpiAgaveStrict p.program hCpi)
    (run : InsuranceModule.handleWithdraw ACC_MEM_LO
      (serializeTxWithCpi c metas signers instruction p.program hCpi) = .ok () t) :
    Nonempty (InsWdCpiBundle p c metas signers instruction t) := by
  generalize initialEq : serializeTxWithCpi c metas signers instruction p.program hCpi = initial at run
  have initialMem : initial.mem = (serializeTx c metas signers instruction p.program).mem := by
    rw [← initialEq]
    rfl
  have initialSlot : initial.slot = c.slot := by
    rw [← initialEq]
    rfl
  have room : MathSpecs.StackRoom initial 1000 := by
    rw [← initialEq]
    exact ⟨show 1000 ≤ STACK_MEM_HI.toNat from by decide, Nat.le_refl _⟩
  have initialEnv : CpiAgaveStrict p.program initial.cpiHandler := by
    rw [← initialEq]
    exact env
  have initialLinked : initial.linkedCalleeProgs = [] := by
    rw [← initialEq]
    rfl
  obtain ⟨R⟩ := ins_wd_raw_split room run
  have admTx : InsLiquidityAdmission R.a ACC_MEM_LO
      (serializeTxWithCpi c metas signers instruction p.program hCpi) := by
    have h := R.admission
    generalize ha : R.a = a at h ⊢
    rwa [← initialEq] at h
  obtain ⟨b, nd, epool, erec, eowner, edex, emarket, etoken, emint, evault, etokProg, ecore, eprogram⟩ :=
    deposit_bundle bounds admTx
  have initHdr (i : Fin 10) : AccMemUnchanged b.sPre initial (b.slotPtr i.val) 88 :=
    fun x _ => congrFun initialMem.symm x
  have hdr (i : Fin 10) := b.slot_hdr_info_of_unchanged (nd i) (initHdr i)
  have sizeNat (i : Fin 10) : (UInt64.ofNat (b.acct i).data.size).toNat = (b.acct i).data.size :=
    UInt64.toNat_ofNat_of_lt' (by
      have := (b.slot_info (nd i)).2.1
      change (b.acct i).data.size < 2 ^ 64
      omega)
  have progSpan : SpanValid b.progIdPtr 32 := by
    have hb := b.disj_progId (nd 0)
    have hl := (b.slot_info (nd 0)).1
    have hs : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    exact ⟨by omega, hb.2⟩
  have progInit : readPubkey initial R.a.program = p.program := by
    have hUnch : AccMemUnchanged initial b.sPre b.progIdPtr 32 := fun x _ => congrFun initialMem x
    have hEq := hUnch.readPubkey progSpan (off := 0) (by decide)
    simp only [u64_add_0] at hEq
    rw [eprogram]
    exact hEq.trans (serializeTx_progId_eq c metas signers instruction p.program bounds)
  have poolOwner : (b.acct 0).owner = p.program := by
    have h1 := R.admission.poolOwner
    have h0 : accOwner initial (b.slotPtr 0) = (b.acct 0).owner := (hdr 0).2.1
    rw [epool, h0, progInit] at h1
    exact h1
  have recOwner : (b.acct 1).owner = p.program := by
    have h1 := R.recOwnerEq
    have h0 : accOwner initial (b.slotPtr 1) = (b.acct 1).owner := (hdr 1).2.1
    rw [erec, h0, progInit] at h1
    exact h1
  have poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size := by
    have h1 := UInt64.le_iff_toNat_le.mp R.admission.poolSize
    have h0 : initial.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = UInt64.ofNat (b.acct 0).data.size :=
      (hdr 0).2.2.1
    rw [epool, h0, sizeNat] at h1
    exact h1
  have recSize : (b.acct 1).data.size = InsRecOff.size.toNat := by
    have h1 := R.recLenEq
    have h0 : initial.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = UInt64.ofNat (b.acct 1).data.size :=
      (hdr 1).2.2.1
    rw [erec, h0] at h1
    exact (sizeNat 1).symm.trans (congrArg UInt64.toNat h1)
  have recFits : InsRecOff.size.toNat ≤ (b.acct 1).data.size := Nat.le_of_eq recSize.symm
  have epoolData : R.a.pool.dataPtr = b.dataPtr 0 := congrArg AccountView.dataPtr epool
  have erecData : R.a.receipt.dataPtr = b.dataPtr 1 := congrArg AccountView.dataPtr erec
  have wp0 := FrameAuto.slot_data_span (b := b) (i := 0) (w := InsPoolOff.size) (nd 0)
    (Nat.le_trans poolSize (Nat.le_add_right _ _))
  have wr1 := FrameAuto.slot_data_span (b := b) (i := 1) (w := InsRecOff.size) (nd 1)
    (Nat.le_trans recFits (Nat.le_add_right _ _))
  have poolSpan : SpanValid (b.dataPtr 0) InsPoolOff.size := FrameAuto.slot_spanValid wp0 (nd 0)
  have recSpan : SpanValid (b.dataPtr 1) InsRecOff.size := FrameAuto.slot_spanValid wr1 (nd 1)
  have sep : spansDisjoint (b.dataPtr 0) InsPoolOff.size (b.dataPtr 1) InsRecOff.size :=
    FrameAuto.slots_disjoint wp0 wr1 (by decide) (nd 0) (nd 1)
  have cool1Frame : SymExec.SymFrame (fun _ => False) initial R.cool1 :=
    R.coolFrame.trans_false_left R.cool1Step
  have cool2Frame : SymExec.SymFrame (fun _ => False) initial R.cool2 :=
    cool1Frame.trans_false_left R.cool2Step
  obtain ⟨minV, hstoreMin⟩ := R.storeMin
  have effectFrame : MemStackOr initial R.written (fun x => inSpan (b.dataPtr 0) InsPoolOff.size x ∨
      inSpan (b.dataPtr 1) InsRecOff.size x) :=
    wd_effect_frame poolSpan recSpan room.2 cool2Frame (erecData ▸ R.storeShares)
      (erecData ▸ hstoreMin) (epoolData ▸ R.storeTotal) (erecData ▸ R.queueFrame)
  have dirty : MemStackOr b.sPre R.written (b.inDirtyDataSlots [0, 1]) := fun x out =>
    (effectFrame x (fun hit => out (hit.imp id (fun hit => by
      rcases hit with h | h
      · exact ⟨0, by simp, nd 0, h.1, Nat.lt_of_lt_of_le h.2
          (Nat.add_le_add_left (Nat.le_trans poolSize (Nat.le_add_right _ _)) _)⟩
      · exact ⟨1, by simp, nd 1, h.1, Nat.lt_of_lt_of_le h.2
          (Nat.add_le_add_left (Nat.le_trans recFits (Nat.le_add_right _ _)) _)⟩)))).trans
      (congrFun initialMem x)
  have headers (i : Fin 10) (canon : b.nonDup i = true) :=
    b.hdr_unchanged_of_inDirtyDataSlots dirty canon
  have writable (i : Fin 10) (fl : initial.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0) :
      TxCommitFrame.WritableSlot b i :=
    ⟨nd i, (b.slot_info (nd i)).2.2.2.2.2.2.2.2.1.mp (by
      change initial.mem _ ≠ 0 at fl
      simpa only [initialMem, TxSlotBundle.sPre] using fl)⟩
  have hMktSize : R.payout > 0 → MktOff.size ≤ R.written.readU64 (R.a.market + ABI.accDataLenOffset) := by
    intro hpos
    have hge1 := R.mktPos hpos
    have hsp : SpanValid (b.slotPtr (4 : Fin 10).val) 88 :=
      ⟨Nat.le_trans (by decide) (b.slot_info (nd 4)).1, by
        have := (b.slot_info (nd 4)).2.1
        change (b.slotPtr (4 : Fin 10).val).toNat + 88 < 2 ^ 64
        omega⟩
    have h1 := (((cool1Frame.to_memStackOr room.2).accMemUnchanged hsp
      (fun _ _ hit => hit)).readU64 hsp (off := ABI.accDataLenOffset) (by decide)).symm
    have h0 : initial.readU64 (b.slotPtr 4 + ABI.accDataLenOffset) = UInt64.ofNat (b.acct 4).data.size :=
      (hdr 4).2.2.1
    have h6 : R.written.readU64 (b.slotPtr 4 + ABI.accDataLenOffset) = UInt64.ofNat (b.acct 4).data.size :=
      (b.slot_hdr_info_of_unchanged (nd 4) (headers 4 (nd 4))).2.2.1
    rw [emarket, h6]
    change R.cool1.readU64 (b.slotPtr 4 + ABI.accDataLenOffset) =
      initial.readU64 (b.slotPtr 4 + ABI.accDataLenOffset) at h1
    rwa [emarket, h1, h0] at hge1
  obtain ⟨poolRb, poolUnch, recRb, recUnch, otherRec, otherPool⟩ :=
    ins_wd_suffix_frame (p := p) b nd epool edex emarket etoken emint evault etokProg ecore
      R.suffixRoom (R.cfgEq.1.symm ▸ initialEnv) (R.cfgEq.2.trans initialLinked) headers
      (ins_deposit_pre_commit_frame (nd 0) (nd 1) poolSize recFits initialMem effectFrame)
      dirty hMktSize (writable 0 (epool ▸ R.admission.poolWritable))
      (writable 1 (erec ▸ R.admission.receiptWritable)) poolOwner recOwner poolSize hk R.suffix
  have rbF := wd_field_readbacks poolSpan recSpan sep room.2 R.coolFrame cool2Frame
    (erecData ▸ R.storeShares) (erecData ▸ hstoreMin) (epoolData ▸ R.storeTotal)
    (erecData ▸ R.queueFrame) (epoolData ▸ erecData ▸ R.pendingEq (erecData.symm ▸ recSpan))
  have hkey0 : accKey initial R.a.pool = b.key 0 := epool ▸ (hdr 0).1
  have hkey2 : accKey initial R.a.owner = b.key 2 := eowner ▸ (hdr 2).1
  have hcd : 0 < (initial.readU64 (b.dataPtr 0 + InsPoolOff.cooldownSlots)).toNat →
      (initial.readU64 (b.dataPtr 1 + InsRecOff.lastDepositSlot)).toNat +
        (initial.readU64 (b.dataPtr 0 + InsPoolOff.cooldownSlots)).toNat ≤ c.slot.toNat := by
    intro hgt
    have hc := R.coolCheck (epoolData ▸ hgt)
    rw [epoolData, erecData, rbF.2.1, initialSlot] at hc
    exact hc
  have hdl : 0 < (initial.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots)).toNat →
      (initial.readU64 (R.a.ix.ptr + 1)).toNat ≤
        (initial.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares)).toNat ∧
      (initial.readU64 (b.dataPtr 1 + InsRecOff.withdrawUnlockSlot)).toNat ≤ c.slot.toNat := by
    intro hgt
    have hd := R.exitCheck (erecData.symm ▸ recSpan) (by
      rw [epoolData, rbF.1]
      exact hgt)
    have hcoolUnch : AccMemUnchanged initial R.cool (b.dataPtr 1) InsRecOff.size :=
      (R.coolFrame.to_memStackOr room.2).accMemUnchanged recSpan (fun _ _ hit => hit)
    have hpE := (hcoolUnch.readU64 recSpan (off := InsRecOff.pendingWithdrawShares) (by decide)).symm
    have huE := (hcoolUnch.readU64 recSpan (off := InsRecOff.withdrawUnlockSlot) (by decide)).symm
    rw [erecData, hpE, huE, R.coolFrame.slotEq.trans initialSlot] at hd
    exact hd
  exact ⟨⟨b, nd, initial, R.written, R.final, initial.readU64 (R.a.ix.ptr + 1),
    wd_ix_amount bounds initialEq R.admission, initialMem, R.loggedMem, poolSize, recSize, recOwner,
    epoolData ▸ R.admission.poolMagic, erecData ▸ R.recMagicPre,
    erecData ▸ (R.recPoolPre.trans hkey0), erecData ▸ (R.recOwnPre.trans hkey2),
    erecData ▸ R.burnLeShares, hcd, hdl, rbF.2.2.1, rbF.2.2.2.1, rbF.2.2.2.2.1, rbF.2.2.2.2.2.1,
    rbF.2.2.2.2.2.2.1, rbF.2.2.2.2.2.2.2.1, rbF.2.2.2.2.2.2.2.2.1, rbF.2.2.2.2.2.2.2.2.2.1,
    rbF.2.2.2.2.2.2.2.2.2.2, poolRb, poolUnch, recRb, recUnch, otherRec, otherPool⟩⟩

end Percolator.Verify.TypedSameSlotPoolInsWdPre

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolInsWdPre."

#print axioms Percolator.Verify.TypedSameSlotPoolInsWdPre.ins_wd_cpi_bundle
