import Percolator.Verify.TypedSameSlotPoolInsDepHelper

/-!
Pre-CPI execution bundle for `InsuranceModule` Op 1 (`Deposit`), factoring the
pre-CPI handler steps from the post-CPI commit-frame proof for Issue #138.
-/

namespace Percolator.Verify.TypedSameSlotPoolInsDepPre

open LeanSVM LeanSVM.Verify Percolator
open Percolator.InsuranceModule
open Percolator.Verify.TypedModuleMathAndIns
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerIns
open Percolator.Verify.TypedSameSlotPoolTypes
open Percolator.Verify.TypedSameSlotPoolInsDepHelper

/-- Pre-CPI state, fields, and CPI call witness for `InsuranceModule.handleDeposit`. -/
structure InsDepPreBundle (p : Pool) (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (t : SvmState) where
  b : TxSlotBundle c metas signers ix p.program 10
  nd : ∀ i, b.nonDup i = true
  a : InsLiquidityAccounts
  kind : UInt8
  accs : Ptr
  initial : SvmState
  priced : SvmState
  initialized : SvmState
  written : SvmState
  final : SvmState
  epool : a.pool = b.slotPtr 0
  erec : a.receipt = b.slotPtr 1
  eowner : a.owner = b.slotPtr 2
  edex : a.dex = b.slotPtr 3
  emarket : a.market = b.slotPtr 4
  etoken : a.token = b.slotPtr 5
  emint : a.mint = b.slotPtr 6
  evault : a.vault = b.slotPtr 7
  etokProg : a.tokenProgram = b.slotPtr 8
  ecore : a.core = b.slotPtr 9
  initialMem : initial.mem = (serializeTx c metas signers ix p.program).mem
  loggedMem : t.mem = final.mem
  initSlotEq : initialized.slot = c.slot
  poolOwner : (b.acct 0).owner = p.program
  recOwner : (b.acct 1).owner = p.program
  poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size
  recSize : (b.acct 1).data.size = InsRecOff.size.toNat
  poolWritable : initial.readU8 (b.slotPtr 0 + ABI.accIsWritableOffset) ≠ 0
  recWritable : initial.readU8 (b.slotPtr 1 + ABI.accIsWritableOffset) ≠ 0
  mktSizePre : MktOff.size ≤ initial.readU64 (a.market + ABI.accDataLenOffset)
  poolMagicPre : initial.readU32 (b.dataPtr 0 + InsPoolOff.magic) = MAGIC_INS_POOL
  wrRoom : MathSpecs.StackRoom written 561
  wrEnv : CpiAgaveStrict p.program written.cpiHandler
  unlinked : written.linkedCalleeProgs = []
  wrTable : written.readU64 (accs + 0) = a.dex ∧ written.readU64 (accs + 8) = a.market ∧
    written.readU64 (accs + 16) = a.owner ∧ written.readU64 (accs + 24) = a.token ∧
    written.readU64 (accs + 32) = a.mint ∧ written.readU64 (accs + 40) = a.vault ∧
    written.readU64 (accs + 48) = a.tokenProgram
  totalFrame : MemStackOr initial written (fun x => inSpan (b.dataPtr 0) InsPoolOff.size x ∨
    inSpan (b.dataPtr 1) InsRecOff.size x)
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
  cpi : cpiDepositInsurance a.core accs (initial.readU64 (a.ix.ptr + 1)) (poolDepositOp kind)
    written = .ok () final

private theorem dep_old_fields {a : InsLiquidityAccounts} {s t : SvmState}
    (init : (if s.readU32 (a.receipt.dataPtr + InsRecOff.magic) == 0 then do
        SolanaM.require (← AccountView.isSigner a.receipt) Err.missingRequiredSignature
        CPI.zeroWords a.receipt.dataPtr 0 (InsRecOff.size >>> 3)
        storeU32 a.receipt.dataPtr InsRecOff.magic MAGIC_INS_RECPT
        pubkeyCopy (a.receipt.dataPtr + InsRecOff.pool) a.pool.keyPtr
        pubkeyCopy (a.receipt.dataPtr + InsRecOff.owner) a.owner.keyPtr
      else do
        SolanaM.require (s.readU32 (a.receipt.dataPtr + InsRecOff.magic) == MAGIC_INS_RECPT)
          PErr.invalidMagic
        SolanaM.require (← pubkeyEq (a.receipt.dataPtr + InsRecOff.pool) a.pool.keyPtr) IErr.poolMismatch
        SolanaM.require (← pubkeyEq (a.receipt.dataPtr + InsRecOff.owner) a.owner.keyPtr) PErr.ownerMismatch)
        s = .ok () t) :
    s.readU32 (a.receipt.dataPtr + InsRecOff.magic) = 0 ∨
      (s.readU32 (a.receipt.dataPtr + InsRecOff.magic) = MAGIC_INS_RECPT ∧
        readPubkey s (a.receipt.dataPtr + InsRecOff.pool) = accKey s a.pool) := by
  split at init
  · rename_i hf
    exact Or.inl (beq_iff_eq.mp hf)
  · svm_symexec init
    exact Or.inr ⟨hreq, hreq_1⟩

theorem ins_dep_pre_bundle {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveStrict p.program hCpi)
    (run : InsuranceModule.handleDeposit ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix p.program hCpi) = .ok () t) :
    Nonempty (InsDepPreBundle p c metas signers ix t) := by
  generalize initialEq : serializeTxWithCpi c metas signers ix p.program hCpi = initial at run
  have initialMem : initial.mem = (serializeTx c metas signers ix p.program).mem := by
    rw [← initialEq]
    rfl
  have initialSlot : initial.slot = c.slot := by
    rw [← initialEq]
    rfl
  have room : MathSpecs.StackRoom initial 674 := by
    rw [← initialEq]
    exact ⟨show 674 ≤ STACK_MEM_HI.toNat from by decide, Nat.le_refl _⟩
  have initialEnv : CpiAgaveStrict p.program initial.cpiHandler := initialEq ▸ env
  have initialLinked : initial.linkedCalleeProgs = [] := initialEq ▸ rfl
  obtain ⟨a, admission, kind, _, nav, navState, minted, newTotal, priced, initialized,
    accs, written, final, peek, _, _, navRun, receiptOwner, receiptLength, pricing, _, init, writes,
    cpi, logged⟩ := ins_deposit_split run
  have admTx := admission
  rw [← initialEq] at admTx
  obtain ⟨b, nd, epool, erec, eowner, edex, emarket, etoken, emint, evault, etokProg, ecore, eprogram⟩ :=
    deposit_bundle bounds admTx
  have navSpec := ins_deposit_nav_frame (room.mono (by decide)) navRun
  have navMem := navSpec.2.1.to_memStackOr room.2
  have initHdr (i : Fin 10) : AccMemUnchanged b.sPre initial (b.slotPtr i.val) 88 :=
    fun x _ => congrFun initialMem.symm x
  have navHdr (i : Fin 10) : AccMemUnchanged b.sPre navState (b.slotPtr i.val) 88 :=
    (initHdr i).trans (navMem.accMemUnchanged ⟨Nat.le_trans (by decide) (b.slot_info (nd i)).1, by
      have := (b.slot_info (nd i)).2.1
      change (b.slotPtr i.val).toNat + 88 < 2 ^ 64
      omega⟩ (fun _ _ hit => hit))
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
  have progInit : readPubkey initial a.program = p.program := by
    have hUnch : AccMemUnchanged initial b.sPre b.progIdPtr 32 := fun x _ => congrFun initialMem x
    have hEq := hUnch.readPubkey progSpan (off := 0) (by decide)
    simp only [u64_add_0] at hEq
    rw [eprogram]
    exact hEq.trans (serializeTx_progId_eq c metas signers ix p.program bounds)
  have progNav : readPubkey navState a.program = p.program := by
    rw [eprogram]
    have hs := (navMem.accMemUnchanged progSpan (fun _ _ hit => hit)).readPubkey
      (off := 0) progSpan (by decide)
    simp only [u64_add_0] at hs
    exact hs.symm.trans (eprogram ▸ progInit)
  have poolOwner : (b.acct 0).owner = p.program := by
    have h1 := admission.poolOwner
    have h0 : accOwner initial (b.slotPtr 0) = (b.acct 0).owner :=
      (b.slot_hdr_info_of_unchanged (nd 0) (initHdr 0)).2.1
    rw [epool, h0, progInit] at h1
    exact h1
  have recOwner : (b.acct 1).owner = p.program := by
    have h1 : accOwner navState (b.slotPtr 1) = (b.acct 1).owner :=
      (b.slot_hdr_info_of_unchanged (nd 1) (navHdr 1)).2.1
    rw [erec, h1, progNav] at receiptOwner
    exact receiptOwner
  have poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size := by
    have h1 := UInt64.le_iff_toNat_le.mp admission.poolSize
    have h0 : initial.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = UInt64.ofNat (b.acct 0).data.size :=
      (b.slot_hdr_info_of_unchanged (nd 0) (initHdr 0)).2.2.1
    rw [epool, h0, sizeNat] at h1
    exact h1
  have recSize : (b.acct 1).data.size = InsRecOff.size.toNat := by
    have h1 : navState.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = UInt64.ofNat (b.acct 1).data.size :=
      (b.slot_hdr_info_of_unchanged (nd 1) (navHdr 1)).2.2.1
    rw [erec, h1] at receiptLength
    exact (sizeNat 1).symm.trans (congrArg UInt64.toNat receiptLength)
  have recFits : InsRecOff.size.toNat ≤ (b.acct 1).data.size := Nat.le_of_eq recSize.symm
  have epoolData : a.pool.dataPtr = b.dataPtr 0 := congrArg AccountView.dataPtr epool
  have erecData : a.receipt.dataPtr = b.dataPtr 1 := congrArg AccountView.dataPtr erec
  have wp0 := FrameAuto.slot_data_span (b := b) (i := 0) (w := InsPoolOff.size) (nd 0)
    (Nat.le_trans poolSize (Nat.le_add_right _ _))
  have wr1 := FrameAuto.slot_data_span (b := b) (i := 1) (w := InsRecOff.size) (nd 1)
    (Nat.le_trans recFits (Nat.le_add_right _ _))
  have wkey (i : Fin 10) : FrameAuto.WithinSlot b i (AccountView.keyPtr (b.slotPtr i.val)) 32 :=
    FrameAuto.slot_subspan (off := ABI.accKeyOffset) (nd i) (by
      change 8 + 32 ≤ 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat
      omega)
  have poolSpan : SpanValid a.pool.dataPtr InsPoolOff.size := epool ▸ FrameAuto.slot_spanValid wp0 (nd 0)
  have recSpan : SpanValid a.receipt.dataPtr InsRecOff.size := erec ▸ FrameAuto.slot_spanValid wr1 (nd 1)
  have pkSpan : SpanValid a.pool.keyPtr 32 := epool ▸ FrameAuto.slot_spanValid (wkey 0) (nd 0)
  have okSpan : SpanValid a.owner.keyPtr 32 := eowner ▸ FrameAuto.slot_spanValid (wkey 2) (nd 2)
  have sep : spansDisjoint a.pool.dataPtr InsPoolOff.size a.receipt.dataPtr InsRecOff.size := by
    rw [epool, erec]
    exact FrameAuto.slots_disjoint wp0 wr1 (by decide) (nd 0) (nd 1)
  have pkSep : spansDisjoint a.receipt.dataPtr InsRecOff.size a.pool.keyPtr 32 := by
    rw [erec, epool]
    exact FrameAuto.slots_disjoint wr1 (wkey 0) (by decide) (nd 1) (nd 0)
  have okSep : spansDisjoint a.receipt.dataPtr InsRecOff.size a.owner.keyPtr 32 := by
    rw [erec, eowner]
    exact FrameAuto.slots_disjoint wr1 (wkey 2) (by decide) (nd 1) (nd 2)
  have priceRoom : MathSpecs.StackRoom navState 8 :=
    ⟨by have := navSpec.1.1
        have := room.1
        omega, Nat.le_trans navSpec.1.2 room.2⟩
  have priceSpec := ins_deposit_pricing priceRoom pricing
  have before := navSpec.2.1.trans_false_left priceSpec.2.1
  have pricedRoom : MathSpecs.StackRoom priced 97 :=
    ⟨by have := navSpec.1.1
        have := priceSpec.1.1
        have := room.1
        omega, Nat.le_trans priceSpec.1.2 (Nat.le_trans navSpec.1.2 room.2)⟩
  have initSpec := ins_deposit_initialize_frame poolSpan recSpan sep pkSpan okSpan pkSep okSep init
  have initExtra := ins_dep_init_extra recSpan init
  have iwSpec := ins_deposit_init_writes_frame pricedRoom.1 pricedRoom.2 poolSpan recSpan sep
    pkSpan okSpan pkSep okSep init writes
  have initRoom : MathSpecs.StackRoom initialized 97 := by
    change 97 ≤ initialized.stackSp.toNat ∧ initialized.stackSp.toNat ≤ STACK_MEM_HI.toNat
    rw [initSpec.2.1]
    exact pricedRoom
  have wrFields := ins_dep_writes_fields initRoom poolSpan recSpan sep writes
  have wrTable := ins_dep_writes_table initRoom sep writes
  have navSL := ins_dep_nav_slot_linked (by have := room.1
                                            omega) navRun
  have priceSL := ins_dep_price_slot_linked priceRoom.1 pricing
  have wrEnv : CpiAgaveStrict p.program written.cpiHandler := by
    rw [iwSpec.2.2.2.2.2.2.2.2.2.2, priceSpec.2.2.1, navSpec.2.2]
    exact initialEnv
  have wrRoom : MathSpecs.StackRoom written 561 :=
    ⟨by have := iwSpec.2.1.1
        have := navSpec.1.1
        have := priceSpec.1.1
        have := room.1
        omega, Nat.le_trans iwSpec.2.1.2 pricedRoom.2⟩
  have oldPoolKey : accKey priced a.pool = b.key 0 := by
    have hk0 := ((before.to_memStackOr room.2).accMemUnchanged pkSpan
      (fun _ _ hit => hit)).readPubkey pkSpan (off := 0) (by decide)
    simp only [u64_add_0] at hk0
    change readPubkey priced a.pool.keyPtr = b.key 0
    rw [← hk0, epool]
    exact (b.slot_hdr_info_of_unchanged (nd 0) (initHdr 0)).1
  have hrecPre : priced.readU32 (b.dataPtr 1 + InsRecOff.magic) = 0 ∨
      (priced.readU32 (b.dataPtr 1 + InsRecOff.magic) = MAGIC_INS_RECPT ∧
        readPubkey priced (b.dataPtr 1 + InsRecOff.pool) = b.key 0) := by
    rcases dep_old_fields init with h0 | ⟨hm, hp⟩
    · exact Or.inl (erecData ▸ h0)
    · exact Or.inr ⟨erecData ▸ hm, erecData ▸ (hp.trans oldPoolKey)⟩
  have loggedMem : t.mem = final.mem := by
    cases logged
    rfl
  have totalFrame : MemStackOr initial written (fun x => inSpan (b.dataPtr 0) InsPoolOff.size x ∨
      inSpan (b.dataPtr 1) InsRecOff.size x) := by
    have tf := (before.to_memStackOr room.2).weaken (fun _ h => False.elim h) |>.trans_same iwSpec.1
    simpa only [epoolData, erecData] using tf
  exact ⟨⟨b, nd, a, kind, accs, initial, priced, initialized, written, final,
    epool, erec, eowner, edex, emarket, etoken, emint, evault, etokProg, ecore,
    initialMem, loggedMem, initExtra.1.trans (priceSL.1.trans (navSL.1.trans initialSlot)),
    poolOwner, recOwner, poolSize, recSize, epool ▸ admission.poolWritable,
    erec ▸ admission.receiptWritable, ins_dep_market_checked admission.parsed peek run,
    epoolData ▸ admission.poolMagic, wrRoom, wrEnv,
    wrTable.1.trans (initExtra.2.1.trans (priceSL.2.trans (navSL.2.trans initialLinked))),
    wrTable.2, totalFrame,
    fun hsp => (before.to_memStackOr room.2).accMemUnchanged hsp (fun _ _ hit => hit),
    epoolData ▸ initSpec.1.accMemUnchanged poolSpan
      (fun _ hit => not_inSpan_of_spansDisjoint (spansDisjoint_symm sep) hit),
    epoolData ▸ wrFields.2.2.1, epoolData ▸ iwSpec.2.2.2.2.2.2.2.1,
    epoolData ▸ wrFields.2.2.2.1, epoolData ▸ wrFields.2.2.2.2.1,
    erecData ▸ iwSpec.2.2.2.2.2.1, erecData ▸ (iwSpec.2.2.2.2.2.2.1.trans oldPoolKey),
    erecData ▸ wrFields.1, erecData ▸ iwSpec.2.2.2.2.1,
    erecData ▸ (wrFields.2.1.trans initExtra.2.2.1),
    fun hne => erecData ▸ (wrFields.2.2.2.2.2.trans
      (congrArg (fun st => readPubkey st (a.receipt.dataPtr + InsRecOff.owner))
        (initExtra.2.2.2 (erecData.symm ▸ hne)))), hrecPre, cpi⟩⟩

end Percolator.Verify.TypedSameSlotPoolInsDepPre

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolInsDepPre."

#print axioms Percolator.Verify.TypedSameSlotPoolInsDepPre.ins_dep_pre_bundle
