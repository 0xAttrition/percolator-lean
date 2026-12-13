import Percolator.Verify.TypedSameSlotPoolInsCpiHelper

/-!
Shared post-CPI same-slot commit frame for `InsuranceModule` Op 1 (`Deposit`)
and Op 2 (`Withdraw`), proving that slots 0 and 1 read back their pre-CPI writes,
every other receipt clock is unchanged, and another tracked pool's timing and
`poolKind` are unchanged.
-/

namespace Percolator.Verify.TypedSameSlotPoolInsCpi

open LeanSVM LeanSVM.Verify Percolator
open LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open Percolator.InsuranceModule
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerIns
open Percolator.Verify.TypedSameSlotPoolTypes
open Percolator.Verify.TypedSameSlotPoolInsRequest
open Percolator.Verify.TypedSameSlotPoolInsCpiHelper
open Percolator.Verify.TypedInsCpiForward
open WireAuto.CpiBufAuto (inAccMem)

/-- Shared post-CPI same-slot readback for Insurance/Buffer Deposit and Withdraw. -/
theorem ins_liq_cpi_same_slot_frame {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix p.program 10) (nd : ∀ i, b.nonDup i = true)
    {written u final : SvmState} {call : CpiCallArgs} {program : AccountView}
    {data : LeanSVM.ByteSlice} {entries : List MetaEntry}
    {views : List AccountView} {k : Nat}
    {dex market auth token mint vault tokenProgram : CpiAccountInfo}
    (wire : CpiInvokeSpec written u call program data entries views)
    (signed : SignedCpiCallSpec call u final)
    (frame : AccountFrameAuto.StepFrame (writableByte call u) k written final)
    (hi : written.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre written (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin 10, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (programWindow : AccWindow program)
    (direct : cpiModeOf u (call.inv u) = .direct)
    (env : CpiAgaveStrict p.program u.cpiHandler)
    (length : (call.inv u).dataLen = 9)
    (opcode : u.mem (call.inv u).dataPtr = 8 ∨ u.mem (call.inv u).dataPtr = 9 ∨
      u.mem (call.inv u).dataPtr = 24 ∨ u.mem (call.inv u).dataPtr = 25)
    (infos : (call.inv u).infos = [dex, market, auth, token, mint, vault, tokenProgram])
    (marketSize : MktOff.size ≤ market.dataLen)
    (preFrame : AgaveAuto.AccountFrame c (commitTx c metas signers written)
      (fun key => key = b.key 0 ∨ key = b.key 1))
    (outside : AgaveAuto.AccountFrame c (commitTx c metas signers final)
      (fun key => ∃ i : Fin 10, key = b.key i))
    (wp : TxCommitFrame.WritableSlot b 0) (wr : TxCommitFrame.WritableSlot b 1)
    (poolOwner : (b.acct 0).owner = p.program) (recOwner : (b.acct 1).owner = p.program)
    (hk : p.kind = .insurance ∨ p.kind = .buffer) :
    let post := commitTx c metas signers final
    TxCommitFrame.SlotReadback b final 0 ∧
      AccMemUnchanged written final (b.dataPtr 0) (UInt64.ofNat (b.acct 0).data.size) ∧
      TxCommitFrame.SlotReadback b final 1 ∧
      AccMemUnchanged written final (b.dataPtr 1) (UInt64.ofNat (b.acct 1).data.size) ∧
      (∀ r, r ≠ b.key 0 → r ≠ b.key 1 → receipt p post r = receipt p c r) ∧
      (p.key ≠ b.key 0 → p.key ≠ b.key 1 → (c.acctOrEmpty p.key).owner = p.program →
        timing p post = timing p c ∧
        byteArrayRead (post.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat =
          byteArrayRead (c.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat) := by
  have foreign : accKey written program ≠ p.program := by
    have noSelf := env.noSelf u.mem (call.inv u) (proposal call u) signed.success
    have key := wire.programKey_window programWindow hi
    change readPubkey { mem := u.mem } (call.inv u).progKeyPtr = accKey written program at key
    change readPubkey { mem := u.mem } (call.inv u).progKeyPtr ≠ p.program at noSelf
    rwa [key] at noSelf
  have ownedSlot (j : Fin 10) (wj : TxCommitFrame.WritableSlot b j) (oj : (b.acct j).owner = p.program) :=
    ins_cpi_caller_owned_readback b j wire frame hi wj headers mapped programWindow foreign direct oj
  have rb0 := ownedSlot 0 wp poolOwner
  have rb1 := ownedSlot 1 wr recOwner
  have external := ins_liquidity_cpi_external env signed.success length opcode infos marketSize
  have slotEffect (j : Fin 10) (wj : TxCommitFrame.WritableSlot b j) :
      (TxCommitFrame.SlotReadback b final j ∧
        AccMemUnchanged written final (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size)) ∨
        ((b.acct j).owner ≠ p.program ∧
          ¬ InsRecBound p.program p.key (commitTx c metas signers final) (b.key j)) := by
    by_cases owned : (b.acct j).owner = p.program
    · exact Or.inl (ownedSlot j wj owned)
    by_cases notCallee : accOwner written (b.slotPtr j.val) ≠ accKey written program
    · exact Or.inl (ins_noncallee_readback b j wire frame hi wj headers mapped programWindow notCallee direct)
    by_cases allowed : ∃ q, expectedCpiInfo written q (b.slotPtr j.val) ∈ (call.inv u).infos ∧
        cpiMetaAllowsWrite u.mem (call.inv u) (expectedCpiInfo written q (b.slotPtr j.val)) = true
    · obtain ⟨q, member, hwr⟩ := allowed
      have mem : WireAuto.CpiBufAuto.inAccMem (b.slotPtr j.val) 88 :=
        (WireAuto.CpiBufAuto.inAccMem_slot wj.1).mono (by omega)
      have calleeOwned := wire.owned_of_accOwner hi (AccWindow.of_inAccMem mem)
        programWindow (Classical.not_not.mp notCallee)
      have hdrU : AccMemUnchanged b.sPre u (b.slotPtr j.val) 88 := by
        intro x hx
        have lower := (b.slot_info wj.1).1
        exact (headers j wj.1 x hx).trans (wire.above x (Nat.le_trans hi (by
          have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
          exact Nat.le_trans this (Nat.le_trans lower hx.1)))).symm
      refine Or.inr ⟨owned, ins_external_cpi_commit_not_receipt ?_⟩
      intro a ha ao
      exact ins_external_cpi_commit_zero b j wj.1 hdrU env signed.run external.1 external.2
        member hwr calleeOwned rfl rfl rfl
        (b.slot_hdr_info_of_unchanged wj.1 (headers j wj.1)).2.2.1 owned ha ao
    · exact Or.inl (ins_readonly_readback b j wire signed hi wj headers mapped
        (fun q member hwr => allowed ⟨q, member, hwr⟩))
  have slotSameData (j : Fin 10) (wj : TxCommitFrame.WritableSlot b j)
      (ne0 : b.key j ≠ b.key 0) (ne1 : b.key j ≠ b.key 1)
      (rbj : TxCommitFrame.SlotReadback b final j)
      (unchj : AccMemUnchanged written final (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size)) :
      ((commitTx c metas signers final).acctOrEmpty (b.key j)).data = (b.acct j).data := by
    have preRb := (TxCommitFrame.readback_of_header wj (headers j wj.1)).1
    have hpreData : ((commitTx c metas signers written).acctOrEmpty (b.key j)).data = (b.acct j).data := by
      cases hc : c.accts (b.key j) with
      | none =>
          have h0 := (preFrame.absent (b.key j) (fun h => h.elim ne0 ne1) hc _ preRb.lookup).2
          have hsz0 : (b.acct j).data.size = 0 := by
            change (c.acctOrEmpty (b.key j)).data.size = 0
            simp only [Chain.acctOrEmpty, hc]
            rfl
          rw [AgaveAuto.acctOrEmpty_eq_of_lookup preRb.lookup, ByteArray.size_eq_zero_iff.mp h0,
            ByteArray.size_eq_zero_iff.mp hsz0]
      | some a =>
          obtain ⟨preA, hpre, _, preData, _⟩ := preFrame.present (b.key j) a (fun h => h.elim ne0 ne1) hc
          rw [AgaveAuto.acctOrEmpty_eq_of_lookup hpre, preData]
          exact congrArg ChainAcct.data (AgaveAuto.acctOrEmpty_eq_of_lookup hc).symm
    rw [← hpreData, rbj.data_eq, preRb.data_eq]
    apply byteArray_ext_of_read_eq (by rw [readByteArray_size, readByteArray_size])
    intro i hi_lt
    rw [readByteArray_size] at hi_lt
    rw [byteArrayRead_readByteArray _ _ _ _ hi_lt, byteArrayRead_readByteArray _ _ _ _ hi_lt]
    have hsz : (UInt64.ofNat (b.acct j).data.size).toNat = (b.acct j).data.size :=
      UInt64.toNat_ofNat_of_lt' (by
        have hinfo := (b.slot_info wj.1).2.1
        change (b.acct j).data.size < 2 ^ 64
        omega)
    have hdp : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
      dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by
        have hinfo := (b.slot_info wj.1).2.1
        omega)
    exact (unchj (b.dataPtr j.val + UInt64.ofNat i) (by
      unfold inSpan
      rw [hsz, u64_add_ofNat_toNat_noWrap (by
        have hinfo := (b.slot_info wj.1).2.1
        rw [hdp]
        omega)]
      omega)).symm
  refine ⟨rb0.1, rb0.2, rb1.1, rb1.2, ?_, ?_⟩
  · intro r ne0 ne1
    by_cases hwr : metaIsWritable metas r = true
    · by_cases hslot : ∃ j : Fin 10, r = b.key j
      · obtain ⟨j, rfl⟩ := hslot
        rcases slotEffect j ⟨nd j, hwr⟩ with ⟨rbj, unchj⟩ | ⟨foreignJ, noRecJ⟩
        · have hdataE : ((commitTx c metas signers final).acctOrEmpty (b.key j)).data =
              (c.acctOrEmpty (b.key j)).data := slotSameData j ⟨nd j, hwr⟩ ne0 ne1 rbj unchj
          have hliveEq : liveReceiptB insReceiptLayout p.program p.key
              (commitTx c metas signers final) (b.key j) =
              liveReceiptB insReceiptLayout p.program p.key c (b.key j) := by
            cases hc : c.accts (b.key j) with
            | none =>
                have hsz0 : (b.acct j).data.size = 0 := by
                  change (c.acctOrEmpty (b.key j)).data.size = 0
                  simp only [Chain.acctOrEmpty, hc]
                  rfl
                have hf : (0 == insReceiptLayout.size) = false := by decide
                simp only [liveReceiptB, rbj.lookup, hc, rbj.data_size_eq, hsz0, hf,
                  Bool.and_false, Bool.false_and]
            | some a =>
                have hae : (b.acct j) = a := AgaveAuto.acctOrEmpty_eq_of_lookup hc
                have hown : ((commitTx c metas signers final).acctOrEmpty (b.key j)).owner = a.owner :=
                  rbj.owner_eq.trans (hae ▸ rfl)
                have hdat : ((commitTx c metas signers final).acctOrEmpty (b.key j)).data = a.data :=
                  hdataE.trans (hae ▸ rfl)
                simp only [liveReceiptB, rbj.lookup, hc, hown, hdat]
          unfold receipt
          rcases hk with h | h
          · simp only [h, hliveEq, hdataE]
          · simp only [h, hliveEq, hdataE]
        · have hnotPre : liveReceiptB insReceiptLayout p.program p.key c (b.key j) = false := by
            cases hl : liveReceiptB insReceiptLayout p.program p.key c (b.key j)
            · rfl
            · obtain ⟨a, ha, ao, _, _, _⟩ := liveReceiptB_iff.mp hl
              have hae : (b.acct j) = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
              exact False.elim (foreignJ (hae ▸ ao))
          have hnotPost : liveReceiptB insReceiptLayout p.program p.key
              (commitTx c metas signers final) (b.key j) = false := by
            cases hl : liveReceiptB insReceiptLayout p.program p.key (commitTx c metas signers final) (b.key j)
            · rfl
            · exact False.elim (noRecJ (liveReceiptB_iff.mp hl))
          rcases hk with h | h
          · simp only [receipt, h, hnotPre, hnotPost, Bool.false_and, Bool.false_eq_true, ite_false]
          · simp only [receipt, h, hnotPre, hnotPost, Bool.false_and, Bool.false_eq_true, ite_false]
      · exact receipt_eq_of_frame outside hslot
    · exact receipt_eq_of_acct_eq (commitTx_readOnly_eq c metas signers final (Bool.eq_false_iff.mpr hwr))
  · intro ne0 ne1 ownP
    by_cases hwr : metaIsWritable metas p.key = true
    · by_cases hslot : ∃ j : Fin 10, p.key = b.key j
      · obtain ⟨j, hj⟩ := hslot
        have hwrj : metaIsWritable metas (b.key j) = true := hj ▸ hwr
        have oj : (b.acct j).owner = p.program := by
          change (c.acctOrEmpty (b.key j)).owner = p.program
          rw [← hj]
          exact ownP
        obtain ⟨rbj, unchj⟩ := ownedSlot j ⟨nd j, hwrj⟩ oj
        have hData := slotSameData j ⟨nd j, hwrj⟩ (hj ▸ ne0) (hj ▸ ne1) rbj unchj
        have hdataE : ((commitTx c metas signers final).acctOrEmpty p.key).data =
            (c.acctOrEmpty p.key).data := by
          rw [hj]
          exact hData
        refine ⟨?_, by rw [hdataE]⟩
        unfold timing
        rcases hk with h | h
        · simp only [h, hdataE]
        · simp only [h, hdataE]
      · exact ⟨timing_eq_of_frame outside hslot, poolKind_eq_of_frame outside hslot⟩
    · have hro := commitTx_readOnly_eq c metas signers final (Bool.eq_false_iff.mpr hwr)
      exact ⟨timing_eq_of_acct_eq hro, by simp only [Chain.acctOrEmpty, hro]⟩

theorem ins_dep_cpi_decode {s t : SvmState}
    {program dex market owner token mint vault tokenProgram : AccountView}
    {accs amount : UInt64} {op : UInt8}
    (room : MathSpecs.StackRoom s 560) (nz : (560 : UInt64) < s.stackSp)
    (mems : ∀ a ∈ [dex, market, owner, token, mint, vault, tokenProgram], inAccMem a 88)
    (table : s.readU64 (accs + 0) = dex ∧ s.readU64 (accs + 8) = market ∧
      s.readU64 (accs + 16) = owner ∧ s.readU64 (accs + 24) = token ∧
      s.readU64 (accs + 32) = mint ∧ s.readU64 (accs + 40) = vault ∧
      s.readU64 (accs + 48) = tokenProgram)
    (run : cpiDepositInsurance program accs amount op s = .ok () t) :
    let buf := s.stackSp - 560
    let entries := withdrawEntries dex market owner token mint vault tokenProgram
    let views := [dex, market, owner, token, mint, vault, tokenProgram]
    let L := metasFirstLayout buf entries views 0 0
    ∃ u, CpiInvokeSpec s u L.call program ⟨buf + 544, 9⟩ entries views ∧
      SignedCpiCallSpec L.call u t ∧ CpiStaging.CfgKept s u ∧
      u.mem (L.call.inv u).dataPtr = op ∧
      AccountFrameAuto.StepFrame (writableByte L.call u) s.stackSp.toNat s t := by
  intro buf entries views L
  have bg : CpiScratchBudget s 560 buf := CpiScratchBudget.of_room room nz
  have fit : L.Fits buf s.stackSp := bg.fits_metasFirst
    (by decide : 40 + 16 * 7 + 56 * 7 ≤ (560 : UInt64).toNat)
    (show 7 ≤ 255 from by decide) (show 7 ≤ 255 from by decide)
  obtain ⟨s2, sM, sI, u, hOp, hM, hI, hX, wire, scratch, cfg, _, _, _, bytes, _⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 152) (kd := 544)
      program op amount bg fit mems rfl rfl rfl (by decide)
      (show 40 + 16 * 7 ≤ 544 from by decide)
      (show 152 + 56 * 7 ≤ 544 from by decide) (by decide)
  unfold cpiDepositInsurance at run
  rw [bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq,
    bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq, table.1, table.2.1,
    table.2.2.1, table.2.2.2.1, table.2.2.2.2.1, table.2.2.2.2.2.1, table.2.2.2.2.2.2] at run
  have alloc : stackAlloc 560 s = .ok buf { s with stackSp := buf } := rfl
  obtain ⟨_, _, allocRun, run⟩ := (bind_ok_iff ..).mp run
  rw [alloc] at allocRun
  cases allocRun
  have grouped : (do
      (storeU8 (buf + 544) 0 op >>= fun _ => storeU64 (buf + 544) 1 amount)
      writeMetasList L.metasPtr L.entries
      writeInfosList L.infosPtr L.views
      CPI.writeInstruction buf program.keyPtr L.metasPtr (UInt64.ofNat L.entries.length) (buf + 544) 9
      let rc ← sysInvokeSignedC buf (buf + 152) 7 0 0
      SolanaM.require (rc == 0) rc) { s with stackSp := buf } = .ok () t := by
    simpa only [L, entries, views, metasFirstLayout, withdrawEntries, writeMetasList,
      writeInfosList, bind_assoc, pure_bind, u64_add_assoc, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceMul, UInt64.reduceOfNat, UInt64.reduceAdd] using run
  obtain ⟨_, _, before, grouped⟩ := (bind_ok_iff ..).mp grouped
  rw [hOp] at before
  cases before
  obtain ⟨_, _, before, grouped⟩ := (bind_ok_iff ..).mp grouped
  rw [hM] at before
  cases before
  obtain ⟨_, _, before, grouped⟩ := (bind_ok_iff ..).mp grouped
  rw [hI] at before
  cases before
  obtain ⟨_, _, before, checked⟩ := (bind_ok_iff ..).mp grouped
  rw [hX] at before
  cases before
  have signed : SignedCpiCallSpec L.call u t := signedCall_of_checked (err := id) checked
  have payload := wire.bytes_of_ready_len (n := 9) bytes (by simp [u64ToLeBytes])
  change u.mem (L.call.inv u).dataPtr :: _ = op :: _ at payload
  have low : buf.toNat ≤ s.stackSp.toNat := by
    have := bg.bNat
    omega
  exact ⟨u, wire, signed, cfg, (List.cons.inj payload).1,
    ⟨fun x out => (signed.frame.mem x fun h => out (h.imp
      (fun h => Nat.lt_of_lt_of_le (scratch.sp ▸ h) low) id)).trans
        (wire.above x (Nat.le_of_not_gt fun h => out (.inl h))),
      ⟨by omega, Nat.le_trans signed.frame.stack.2 (scratch.sp ▸ low)⟩,
      signed.frame.slotEq.trans scratch.slot⟩⟩

end Percolator.Verify.TypedSameSlotPoolInsCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolInsCpi."

#print axioms Percolator.Verify.TypedSameSlotPoolInsCpi.ins_liq_cpi_same_slot_frame
#print axioms Percolator.Verify.TypedSameSlotPoolInsCpi.ins_dep_cpi_decode
