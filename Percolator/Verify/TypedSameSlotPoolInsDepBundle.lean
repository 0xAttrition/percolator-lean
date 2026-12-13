import Percolator.Verify.TypedSameSlotPoolInsDepPre

/-!
Post-CPI commit-frame bundle for `InsuranceModule` Op 1 (`Deposit`), chaining
`ins_dep_pre_bundle` with `ins_dep_cpi_decode` and `ins_liq_cpi_same_slot_frame`.
-/

namespace Percolator.Verify.TypedSameSlotPoolInsDepBundle

open LeanSVM LeanSVM.Verify Percolator
open LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open Percolator.InsuranceModule
open Percolator.Verify.TypedInsCpiForward
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerIns
open Percolator.Verify.TypedSameSlotPoolTypes
open Percolator.Verify.TypedSameSlotPoolInsCpi
open Percolator.Verify.TypedSameSlotPoolInsDepPre
open WireAuto.CpiBufAuto (inAccMem)

/-- Complete pre/post-CPI bundle for a successful `InsuranceModule.handleDeposit`. -/
structure InsDepCpiBundle (p : Pool) (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (t : SvmState) where
  b : TxSlotBundle c metas signers ix p.program 10
  nd : ∀ i, b.nonDup i = true
  initial : SvmState
  priced : SvmState
  initialized : SvmState
  written : SvmState
  final : SvmState
  initialMem : initial.mem = (serializeTx c metas signers ix p.program).mem
  loggedMem : t.mem = final.mem
  initSlotEq : initialized.slot = c.slot
  poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size
  recSize : (b.acct 1).data.size = InsRecOff.size.toNat
  recOwner : (b.acct 1).owner = p.program
  poolMagicPre : initial.readU32 (b.dataPtr 0 + InsPoolOff.magic) = MAGIC_INS_POOL
  cleanBefore : ∀ {q n : Ptr}, SpanValid q n → AccMemUnchanged initial priced q n
  initPoolUnch : AccMemUnchanged priced initialized (b.dataPtr 0) InsPoolOff.size
  poolCoolW : written.readU64 (b.dataPtr 0 + InsPoolOff.cooldownSlots) =
    initialized.readU64 (b.dataPtr 0 + InsPoolOff.cooldownSlots)
  poolDelayW : written.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots) =
    priced.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots)
  poolKindW : written.readU8 (b.dataPtr 0 + InsPoolOff.poolKind) =
    initialized.readU8 (b.dataPtr 0 + InsPoolOff.poolKind)
  poolMagicW : written.readU32 (b.dataPtr 0 + InsPoolOff.magic) =
    initialized.readU32 (b.dataPtr 0 + InsPoolOff.magic)
  recMagicW : written.readU32 (b.dataPtr 1 + InsRecOff.magic) = MAGIC_INS_RECPT
  recPoolW : readPubkey written (b.dataPtr 1 + InsRecOff.pool) = b.key 0
  recLastW : written.readU64 (b.dataPtr 1 + InsRecOff.lastDepositSlot) = initialized.slot
  recPendW : written.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares) =
    if priced.readU32 (b.dataPtr 1 + InsRecOff.magic) == 0 then 0
    else priced.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares)
  recUnlW : written.readU64 (b.dataPtr 1 + InsRecOff.withdrawUnlockSlot) =
    if priced.readU32 (b.dataPtr 1 + InsRecOff.magic) == 0 then 0
    else priced.readU64 (b.dataPtr 1 + InsRecOff.withdrawUnlockSlot)
  recOwnW : priced.readU32 (b.dataPtr 1 + InsRecOff.magic) ≠ 0 →
    readPubkey written (b.dataPtr 1 + InsRecOff.owner) =
      readPubkey priced (b.dataPtr 1 + InsRecOff.owner)
  recPre : priced.readU32 (b.dataPtr 1 + InsRecOff.magic) = 0 ∨
    (priced.readU32 (b.dataPtr 1 + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      readPubkey priced (b.dataPtr 1 + InsRecOff.pool) = b.key 0)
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

theorem ins_dep_cpi_bundle {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (hk : p.kind = .insurance ∨ p.kind = .buffer)
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict p.program hCpi)
    (run : InsuranceModule.handleDeposit ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix p.program hCpi) = .ok () t) :
    Nonempty (InsDepCpiBundle p c metas signers ix t) := by
  obtain ⟨P⟩ := ins_dep_pre_bundle (p := p) bounds env run
  have recFits : InsRecOff.size.toNat ≤ (P.b.acct 1).data.size := Nat.le_of_eq P.recSize.symm
  have initHdr (i : Fin 10) : AccMemUnchanged P.b.sPre P.initial (P.b.slotPtr i.val) 88 :=
    fun x _ => congrFun P.initialMem.symm x
  have headers (i : Fin 10) (_ : P.b.nonDup i = true) :
      AccMemUnchanged P.b.sPre P.written (P.b.slotPtr i.val) 88 :=
    P.b.hdr_unchanged_of_inDirtyDataSlots (dirty := [0, 1]) (fun x out =>
      (P.totalFrame x (fun h => out (h.imp id (fun h => by
        rcases h with h | h
        · exact ⟨0, by simp, P.nd 0, h.1, Nat.lt_of_lt_of_le h.2
            (Nat.add_le_add_left (Nat.le_trans P.poolSize (Nat.le_add_right _ _)) _)⟩
        · exact ⟨1, by simp, P.nd 1, h.1, Nat.lt_of_lt_of_le h.2
            (Nat.add_le_add_left (Nat.le_trans recFits (Nat.le_add_right _ _)) _)⟩)))).trans
        (congrFun P.initialMem x)) (P.nd i)
  have mapped : ∀ v ∈ [P.a.dex, P.a.market, P.a.owner, P.a.token, P.a.mint, P.a.vault, P.a.tokenProgram],
      ∃ i : Fin 10, P.b.nonDup i = true ∧ v = P.b.slotPtr i.val := by
    intro v hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨3, P.nd 3, P.edex⟩
    · exact ⟨4, P.nd 4, P.emarket⟩
    · exact ⟨2, P.nd 2, P.eowner⟩
    · exact ⟨5, P.nd 5, P.etoken⟩
    · exact ⟨6, P.nd 6, P.emint⟩
    · exact ⟨7, P.nd 7, P.evault⟩
    · exact ⟨8, P.nd 8, P.etokProg⟩
  have mems v (hm : v ∈ [P.a.dex, P.a.market, P.a.owner, P.a.token, P.a.mint, P.a.vault,
      P.a.tokenProgram]) : inAccMem v 88 := by
    obtain ⟨i, canon, rfl⟩ := mapped v hm
    exact (WireAuto.CpiBufAuto.inAccMem_slot canon).mono (by omega)
  obtain ⟨u, wire, signed, cfg, opByte, cpiFrame⟩ :=
    ins_dep_cpi_decode (P.wrRoom.mono (by decide)) (UInt64.lt_iff_toNat_lt.mpr (by
      have := P.wrRoom.1
      change 560 < P.written.stackSp.toNat
      omega)) mems P.wrTable P.cpi
  let L := metasFirstLayout (P.written.stackSp - 560)
    (withdrawEntries P.a.dex P.a.market P.a.owner P.a.token P.a.mint P.a.vault P.a.tokenProgram)
    [P.a.dex, P.a.market, P.a.owner, P.a.token, P.a.mint, P.a.vault, P.a.tokenProgram] 0 0
  have opOr : u.mem (L.call.inv u).dataPtr = 8 ∨ u.mem (L.call.inv u).dataPtr = 9 ∨
      u.mem (L.call.inv u).dataPtr = 24 ∨ u.mem (L.call.inv u).dataPtr = 25 := by
    rw [opByte]
    unfold poolDepositOp
    split
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
  have direct : cpiModeOf u (L.call.inv u) = .direct := by
    simp only [cpiModeOf, cfg.2.2, P.unlinked, List.contains_nil, Bool.false_eq_true, ite_false]
  have progWin : AccWindow P.a.core := P.ecore ▸ AccWindow.of_inAccMem
    ((WireAuto.CpiBufAuto.inAccMem_slot (P.nd 9)).mono (by
      change 88 ≤ 88 + (P.b.acct 9).data.size + ABI.maxPermittedDataIncrease.toNat
      omega))
  have mktSize : MktOff.size ≤ P.written.readU64 (P.a.market + ABI.accDataLenOffset) := by
    have hc := P.mktSizePre
    have h1 : P.initial.readU64 (P.b.slotPtr 4 + ABI.accDataLenOffset) =
        UInt64.ofNat (P.b.acct 4).data.size :=
      (P.b.slot_hdr_info_of_unchanged (P.nd 4) (initHdr 4)).2.2.1
    have h2 : P.written.readU64 (P.b.slotPtr 4 + ABI.accDataLenOffset) =
        UInt64.ofNat (P.b.acct 4).data.size :=
      (P.b.slot_hdr_info_of_unchanged (P.nd 4) (headers 4 (P.nd 4))).2.2.1
    rw [P.emarket, h1] at hc
    rwa [P.emarket, h2]
  have writable (i : Fin 10)
      (fl : P.initial.readU8 (P.b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0) :
      TxCommitFrame.WritableSlot P.b i :=
    ⟨P.nd i, (P.b.slot_info (P.nd i)).2.2.2.2.2.2.2.2.1.mp (by
      change P.initial.mem _ ≠ 0 at fl
      simpa only [P.initialMem, TxSlotBundle.sPre] using fl)⟩
  have outside : AgaveAuto.AccountFrame c (commitTx c metas signers P.final)
      (fun key => ∃ i : Fin 10, key = P.b.key i) := by
    apply AgaveAuto.accountFrame_of_avoid bounds (pid := p.program) (s := P.initial) P.initialMem
      (P.totalFrame.trans (wire.frameSlots signed P.b P.wrRoom.2 (dirty := List.range 10) (by
        intro v hm _ _
        obtain ⟨i, canon, eq⟩ := mapped v hm
        exact ⟨i, List.mem_range.mpr i.isLt, canon, eq, by
          rw [eq]
          exact (P.b.slot_hdr_info_of_unchanged canon (headers i canon)).2.2.1⟩)))
    apply AgaveAuto.SlotsAvoid.union
    · have av := ins_deposit_pre_slots_avoid P.b (P.nd 0) (P.nd 1) P.poolSize recFits
      intro j hj canon clean x hit dirty
      exact av j hj canon (fun eq => clean (eq.elim (fun eq => ⟨0, eq⟩) (fun eq => ⟨1, eq⟩))) x hit dirty
    · exact AgaveAuto.SlotsAvoid.of_dirtySlots (fun i _ => ⟨i, rfl⟩)
  have uEnv : CpiAgaveStrict p.program u.cpiHandler := by
    rw [wire.handler]
    exact P.wrEnv
  obtain ⟨poolRb, poolUnch, recRb, recUnch, otherRec, otherPool⟩ :=
    ins_liq_cpi_same_slot_frame (p := p) P.b P.nd wire signed cpiFrame P.wrRoom.2 headers mapped
      progWin direct uEnv wire.dataLen opOr wire.infos mktSize
      (ins_deposit_pre_commit_frame (P.nd 0) (P.nd 1) P.poolSize recFits P.initialMem P.totalFrame)
      outside (writable 0 P.poolWritable) (writable 1 P.recWritable) P.poolOwner P.recOwner hk
  exact ⟨⟨P.b, P.nd, P.initial, P.priced, P.initialized, P.written, P.final, P.initialMem,
    P.loggedMem, P.initSlotEq, P.poolSize, P.recSize, P.recOwner, P.poolMagicPre, P.cleanBefore,
    P.initPoolUnch, P.poolCoolW, P.poolDelayW, P.poolKindW, P.poolMagicW, P.recMagicW, P.recPoolW,
    P.recLastW, P.recPendW, P.recUnlW, P.recOwnW, P.recPre, poolRb, poolUnch, recRb, recUnch,
    otherRec, otherPool⟩⟩

end Percolator.Verify.TypedSameSlotPoolInsDepBundle

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolInsDepBundle."

#print axioms Percolator.Verify.TypedSameSlotPoolInsDepBundle.ins_dep_cpi_bundle
