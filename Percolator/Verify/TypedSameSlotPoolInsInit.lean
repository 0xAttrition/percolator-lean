import Percolator.Verify.TypedSameSlotPoolInsSys

/-!
Chain-level frame for `InsuranceModule.handleInitPool` (Op 0), proving that
initializing a fresh pool preserves pool timing, pool kind, and all existing
receipt clocks for Issue #138.
-/

namespace Percolator.Verify.TypedSameSlotPoolInsInit

open LeanSVM LeanSVM.Verify Percolator
open LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open Percolator.InsuranceModule
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedSameSlotPoolTypes
open Percolator.Verify.TypedSameSlotPoolInsSys

private def insFill (pool market dex mint core : AccountView) (bump kind : UInt8)
    (cooldown delay marketId : UInt64) : SolanaM Unit := do
  let data := pool.dataPtr
  CPI.zeroWords data 0 (InsPoolOff.size >>> 3)
  storeU32 data InsPoolOff.magic MAGIC_INS_POOL
  storeU8 data InsPoolOff.bump bump
  storeU8 data InsPoolOff.poolKind kind
  storeU64 data InsPoolOff.cooldownSlots cooldown
  storeU64 data InsPoolOff.totalShares 0
  storeU64 data InsPoolOff.withdrawDelaySlots delay
  storeU64 data InsPoolOff.marketId marketId
  pubkeyCopy (data + InsPoolOff.percolatorProg) core.keyPtr
  pubkeyCopy (data + InsPoolOff.dex) dex.keyPtr
  pubkeyCopy (data + InsPoolOff.market) market.keyPtr
  pubkeyCopy (data + InsPoolOff.quoteMint) mint.keyPtr
  log64 EVT_INS_INIT cooldown bump.toUInt64 delay 0

private theorem insFill_frame {pool market dex mint core : AccountView} {bump kind : UInt8}
    {cooldown delay marketId : UInt64} {s t : SvmState} (valid : SpanValid pool.dataPtr InsPoolOff.size)
    (run : insFill pool market dex mint core bump kind cooldown delay marketId s = .ok () t) :
    MemStackOr s t (inSpan pool.dataPtr InsPoolOff.size) ∧
      t.readU32 (pool.dataPtr + InsPoolOff.magic) = MAGIC_INS_POOL := by
  unfold insFill at run
  svm_symexec run
  exact ⟨by svm_pres_close, by svm_pres_close⟩

private theorem ins_init_split {input : Ptr} {s t : SvmState}
    (run : InsuranceModule.handleInitPool input s = .ok () t) :
    ∃ (pool payer market dex mint core system : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      Input.parseStrict7 input PErr.aliasedAccounts s = .ok (pool, payer, market, dex, mint, core, system, ix, pid) s ∧
      s.readU8 (pool + ABI.accIsWritableOffset) ≠ 0 ∧ accKey s system = systemProgId ∧
      s.readU64 (pool + ABI.accDataLenOffset) = 0 ∧
      ∃ (delay : UInt64) (kind : UInt8) (top allocated assigned : SvmState),
        (if s.readU64 (pool + ABI.accLamportsOffset) < s.readU64 (ix.ptr + 10) then
          CPI.systemTransfer system payer pool
            (s.readU64 (ix.ptr + 10) - s.readU64 (pool + ABI.accLamportsOffset)) s = .ok () top
        else top = s) ∧
        InsuranceModule.systemAllocateInsPoolSigned system pool InsPoolOff.size market.keyPtr (ix.ptr + 2)
          delay (s.readU8 (ix.ptr + 1)) (poolTag kind) top = .ok () allocated ∧
        InsuranceModule.systemAssignInsPoolSigned system pool pid market.keyPtr (ix.ptr + 2)
          delay (s.readU8 (ix.ptr + 1)) (poolTag kind) allocated = .ok () assigned ∧
        insFill pool market dex mint core (s.readU8 (ix.ptr + 1)) kind
          (s.readU64 (ix.ptr + 2)) delay (s.readU64 (market.dataPtr + MktOff.marketId)) assigned = .ok () t := by
  unfold InsuranceModule.handleInitPool at run
  svm_symexec run
  have opt64 : ∀ {β : Type} {p : Ptr} {off : UInt64} {cond : Prop} [Decidable cond]
      {f : UInt64 → SolanaM β} {r : β} {u v : SvmState},
      (if cond then loadU64 p off >>= f else pure 0 >>= f) u = .ok r v → ∃ x, f x u = .ok r v := by
    intro _ _ _ cond _ _ _ _ _ hr
    by_cases hc : cond
    · simp only [hc, ite_true] at hr
      exact ⟨_, SvmPeel.bind_loadU64_ok hr⟩
    · exact ⟨0, by simpa only [hc, ite_false, pure_bind] using hr⟩
  have opt8 : ∀ {β : Type} {p : Ptr} {off : UInt64} {cond : Prop} [Decidable cond]
      {f : UInt8 → SolanaM β} {r : β} {u v : SvmState},
      (if cond then loadU8 p off >>= f else pure 0 >>= f) u = .ok r v → ∃ x, f x u = .ok r v := by
    intro _ _ _ cond _ _ _ _ _ hr
    by_cases hc : cond
    · simp only [hc, ite_true] at hr
      exact ⟨_, SvmPeel.bind_loadU8_ok hr⟩
    · exact ⟨0, by simpa only [hc, ite_false, pure_bind] using hr⟩
  obtain ⟨delay, run⟩ := opt64 run
  obtain ⟨kind, run⟩ := opt8 run
  svm_symexec run
  refine ⟨pool, payer, mkt, dex, quoteMint, percProg, sysProg, ix, progId, hparse, hreq_2, hsysProg,
    hreq_10, delay, kind, ?_⟩
  split at run
  · rename_i hc
    obtain ⟨⟨⟩, top, transfer, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨⟨⟩, allocated, allocate, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨⟨⟩, assigned, assign, fill⟩ := (bind_ok_iff ..).mp run
    exact ⟨top, allocated, assigned, by simpa only [hc, ite_true] using transfer, allocate, assign, fill⟩
  · rename_i hc
    obtain ⟨⟨⟩, allocated, allocate, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨⟨⟩, assigned, assign, fill⟩ := (bind_ok_iff ..).mp run
    exact ⟨s, allocated, assigned, by simp only [hc, ite_false], allocate, assign, fill⟩

/-- `handleInitPool` only touches one fresh 0-byte slot (stamping it `MAGIC_INS_POOL`) and frames all others. -/
theorem ins_init_commit_frame {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave progId hCpi)
    (run : InsuranceModule.handleInitPool ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t) :
    ∃ fresh, (c.acctOrEmpty fresh).data.size = 0 ∧
      (∀ pool, ¬ InsRecBound progId pool (commitTx c metas signers t) fresh) ∧
      AgaveAuto.AccountFrame c (commitTx c metas signers t) (fun k => k = fresh) := by
  obtain ⟨pool, payer, market, dex, mint, core, system, slice, pid, parsed, writableGuard, sysId, empty,
    delay, kind, top, allocated, assigned, topup, allocate, assign, fill⟩ := ins_init_split run
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  obtain ⟨_, count, rfl, rfl, _, _, _, _, rfl, _, _, nd0, nd1, nd2, nd3, nd4, nd5, nd6⟩ :=
    valid.parseStrict7_ok parsed
  let b : TxSlotBundle c metas signers ix progId 7 := {
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using count
    hNonDup := by
      intro i _
      have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
          i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
      rcases cases with eq | eq | eq | eq | eq | eq | eq
      · simpa only [eq] using nd0
      · simpa only [eq] using nd1
      · simpa only [eq] using nd2
      · simpa only [eq] using nd3
      · simpa only [eq] using nd4
      · simpa only [eq] using nd5
      · simpa only [eq] using nd6 }
  have nd : ∀ i : Fin 7, b.nonDup i = true := fun _ => rfl
  let s := serializeTxWithCpi c metas signers ix progId hCpi
  have room : MathSpecs.StackRoom s 848 := ⟨by
    change 848 ≤ STACK_MEM_HI.toNat
    decide, Nat.le_refl _⟩
  have header (i : Fin 7) : SpanValid (b.slotPtr i.val) 88 := FrameAuto.slot_spanValid
    (FrameAuto.slot_base_span (b := b) (i := i) (by
      change 88 ≤ 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat
      omega)) (nd i)
  have poolMem : SpanValid (b.slotPtr 0) 256 := FrameAuto.slot_spanValid
    (FrameAuto.slot_base_span (b := b) (i := 0) (by
      change 256 ≤ 88 + (b.acct 0).data.size + 10240
      omega)) (nd 0)
  have poolData : SpanValid (b.dataPtr 0) InsPoolOff.size := FrameAuto.slot_spanValid
    (FrameAuto.slot_data_span (b := b) (i := 0) (nd 0) (by
      change 168 ≤ (b.acct 0).data.size + 10240
      omega)) (nd 0)
  have topEffect : MemStackOr s top (fun x => inSpan (b.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
      inSpan (b.slotPtr 0 + ABI.accLamportsOffset) 8 x) ∧ MathSpecs.StackRoom top 648 ∧
      top.cpiHandler = hCpi := by
    split at topup
    · obtain ⟨stackEq, hc, _, _, _, _, _, _, _, _, _, fr⟩ := systemTransfer_ok policy rfl
        (Nat.le_trans (by decide) room.1) room.2 (b.slot_info (nd 6)).1 (Nat.le_of_lt (header 6).2)
        sysId (b.slot_info (nd 1)).1 (Nat.le_of_lt (header 1).2) (b.slot_info (nd 0)).1
        (Nat.le_of_lt (header 0).2) (FrameAuto.slots_disjoint
          (FrameAuto.slot_subspan (nd 1) (by
            change 72 + 8 ≤ 88 + (b.acct 1).data.size + 10240
            omega))
          (FrameAuto.slot_subspan (nd 0) (by
            change 72 + 8 ≤ 88 + (b.acct 0).data.size + 10240
            omega))
          (by decide) (nd 1) (nd 0)) topup
      have sub := u64_sub_toNat_noWrap (a := s.stackSp) (b := 200) (by
        change 200 ≤ s.stackSp.toNat
        exact Nat.le_trans (by decide) room.1)
      refine ⟨fr, ⟨?_, ?_⟩, hc⟩
      · rw [stackEq, sub]
        change 648 ≤ STACK_MEM_HI.toNat - 200
        decide
      · rw [stackEq, sub]
        exact Nat.le_trans (Nat.sub_le _ _) room.2
    · subst top
      exact ⟨MemStackOr.refl _ _, ⟨Nat.le_trans (by decide) room.1, room.2⟩, rfl⟩
  obtain ⟨topFrame, topRoom, topHc⟩ := topEffect
  have lamDirty (i : Fin 7) (hi : i.val ∈ [0, 1]) {x : Ptr}
      (hx : inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x) : b.inDirtySlots [0, 1] x := by
    refine ⟨i, hi, nd i, ?_⟩
    have w := FrameAuto.slot_subspan (b := b) (i := i) (w := 8) (off := ABI.accLamportsOffset) (nd i)
      (by
        change 72 + 8 ≤ 88 + (b.acct i).data.size + 10240
        omega)
    exact ⟨Nat.le_trans w.1 hx.1, Nat.lt_of_lt_of_le hx.2 w.2⟩
  have topDirty : MemStackOr s top (b.inDirtySlots [0, 1]) :=
    topFrame.weaken fun _ h => h.elim (lamDirty 1 (by decide)) (lamDirty 0 (by decide))
  have sysKeyOf {u : SvmState} (fr : MemStackOr s u (b.inDirtySlots [0, 1])) :
      accKey u (b.slotPtr 6) = systemProgId := by
    have kept := (b.slot_unchanged_of_memStackOr fr (nd 6) (by decide)).1
    have sz := (b.slot_info (nd 6)).2.1
    have rd := kept.readPubkey (b.slot_spanValid (nd 6)).2 (off := ABI.accKeyOffset) (by
      change 8 + 32 ≤ (UInt64.ofNat (88 + (b.acct 6).data.size)).toNat
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega)
    exact rd.symm.trans sysId
  obtain ⟨allocFr, allocSp, allocHc⟩ := alloc_frame (topHc ▸ policy)
    ⟨Nat.le_trans (by decide) topRoom.1, topRoom.2⟩ poolMem (header 6) (sysKeyOf topDirty) allocate
  have slot0Sub {x : Ptr} (hx : inSpan (b.slotPtr 0) 256 x) : b.inDirtySlots [0] x :=
    ⟨0, by decide, nd 0, hx.1, Nat.lt_of_lt_of_le hx.2
      (Nat.add_le_add_left (by
        change 256 ≤ 88 + (b.acct 0).data.size + 10240
        omega) _)⟩
  have allocDirty : MemStackOr top allocated (b.inDirtySlots [0]) := by
    apply allocFr.weaken
    intro x h
    apply slot0Sub
    rcases h with hl | hd
    · exact poolMem.inSpan_sub (by decide : ABI.accDataLenOffset.toNat + (8 : UInt64).toNat ≤ 256) hl
    · have pd := dataPtr_toNat_of_lt (a := b.slotPtr 0) (FrameAuto.header_end_lt (b := b) (i := 0) (nd 0))
      change (b.slotPtr 0).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr 0).toNat + 256
      change (b.dataPtr 0).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr 0).toNat + 168 at hd
      change (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 at pd
      omega
  have beforeAssign := topDirty.trans_same (allocDirty.weaken fun _ h => by
    rcases h with ⟨i, hi, ndi, hit⟩
    have hi0 : i.val = 0 := List.mem_singleton.mp hi
    exact ⟨i, by
      rw [hi0]
      decide, ndi, hit⟩)
  have sub312 := u64_sub_toNat_noWrap (a := top.stackSp) (b := 312) (by
    change 312 ≤ top.stackSp.toNat
    exact Nat.le_trans (by decide) topRoom.1)
  have allocRoom : MathSpecs.StackRoom allocated 336 := by
    refine ⟨?_, ?_⟩
    · rw [allocSp, sub312]
      change 336 ≤ top.stackSp.toNat - 312
      have := topRoom.1
      omega
    · rw [allocSp, sub312]
      exact Nat.le_trans (Nat.sub_le _ _) topRoom.2
  obtain ⟨assgnFr, _, _⟩ := assign_frame (allocHc.trans topHc ▸ policy) allocRoom (header 0)
    (header 6) (sysKeyOf beforeAssign) assign
  have assgnDirty : MemStackOr allocated assigned (b.inDirtySlots [0]) :=
    assgnFr.weaken fun _ h => slot0Sub (poolMem.inSpan_sub
      (by decide : ABI.accOwnerOffset.toNat + (32 : UInt64).toNat ≤ 256) h)
  obtain ⟨fillFr, fillMagic⟩ := insFill_frame poolData fill
  have fillDirty : MemStackOr assigned t (b.inDirtySlots [0]) := by
    apply fillFr.weaken
    intro x h
    apply slot0Sub
    have pd := dataPtr_toNat_of_lt (a := b.slotPtr 0) (FrameAuto.header_end_lt (b := b) (i := 0) (nd 0))
    change (b.slotPtr 0).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr 0).toNat + 256
    change (b.dataPtr 0).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr 0).toNat + 168 at h
    change (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 at pd
    omega
  let W := fun x => b.inDirtySlots [0] x ∨ inSpan (b.slotPtr 1 + ABI.accLamportsOffset) 8 x
  have step1 : MemStackOr s top W := topFrame.weaken (fun _ h => h.elim Or.inr
    (fun hit => Or.inl (slot0Sub (poolMem.inSpan_sub
      (by decide : ABI.accLamportsOffset.toNat + (8 : UInt64).toNat ≤ 256) hit))))
  have wholeFrame : MemStackOr s t W :=
    ((step1.trans_same (allocDirty.weaken fun _ => Or.inl)).trans_same
      (assgnDirty.weaken fun _ => Or.inl)).trans_same (fillDirty.weaken fun _ => Or.inl)
  have avoid : AgaveAuto.SlotsAvoid c metas signers (fun k => k = b.key 0) W :=
    (AgaveAuto.SlotsAvoid.of_dirtySlots (b := b) (slots := [0]) (by
      intro i hi
      exact congrArg b.key (Fin.ext (List.mem_singleton.mp hi)))).union
      (TypedSimpleWire.lamports_avoid b (nd 1))
  have emptySize : (c.acctOrEmpty (b.key 0)).data.size = 0 := by
    have lenEq := (b.slot_info (nd 0)).2.2.2.2.2.2.1
    simp only [Fin.val_zero] at lenEq
    have sizeBound := bounds.2.1 (b.accMeta 0)
      (List.getElem_mem (Nat.lt_of_lt_of_le (by decide : 0 < 7) b.hLen))
    change (b.acct 0).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 at sizeBound
    have natLen : (b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset)).toNat = 0 :=
      congrArg UInt64.toNat empty
    rw [lenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at natLen
    exact natLen
  refine ⟨b.key 0, emptySize, ?_, AgaveAuto.accountFrame_of_avoid bounds rfl wholeFrame avoid⟩
  intro trackedPool live
  obtain ⟨a, post, _, size, receiptMagic, _⟩ := live
  have writable : metaIsWritable metas (b.key 0) = true := by
    apply (b.slot_info (nd 0)).2.2.2.2.2.2.2.2.1.mp
    exact writableGuard
  have read := commitTx_slot_readU32 c metas signers t
    (j := 0) (Nat.lt_of_lt_of_le (by decide : 0 < 7) b.hLen) rfl (b.hNonDup 0 (nd 0)) writable post
    0 (by
      rw [size]
      decide) (by
      change (b.dataPtr 0).toNat + a.data.size < 2 ^ 64
      rw [size]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : insReceiptLayout.size ≤
        InsPoolOff.size.toNat) _) poolData.2)
  have poolMagic : byteArrayReadU32 a.data 0 = MAGIC_INS_POOL := by
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, InsPoolOff.magic] using read.trans fillMagic
  rw [poolMagic] at receiptMagic
  exact (by decide : MAGIC_INS_POOL ≠ MAGIC_INS_RECPT) receiptMagic

end Percolator.Verify.TypedSameSlotPoolInsInit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolInsInit."

#print axioms Percolator.Verify.TypedSameSlotPoolInsInit.ins_init_commit_frame
