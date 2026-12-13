import Percolator.Verify.TypedSameSlotPoolInsCpi
import Percolator.Verify.TypedShareLedgerInsWithdraw

/-!
CPI decode and post-CPI suffix frame for `InsuranceModule` Op 2 (`Withdraw`),
reusing `ins_liq_cpi_same_slot_frame` for Issue #138.
-/

namespace Percolator.Verify.TypedSameSlotPoolInsWdCpi

open LeanSVM LeanSVM.Verify Percolator
open LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open Percolator.InsuranceModule
open Percolator.Verify.TypedModuleMathAndIns
open Percolator.Verify.TypedInsCpiForward
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerIns
open Percolator.Verify.TypedSameSlotPoolTypes
open Percolator.Verify.TypedSameSlotPoolInsRequest
open Percolator.Verify.TypedSameSlotPoolInsCpi
open WireAuto.CpiBufAuto (inAccMem inAccMem_sub)

theorem ins_wd_cpi_decode {s t : SvmState}
    {program dex market owner token mint vault tokenProgram : AccountView}
    {accs amount mk cd dl : UInt64} {bump op : UInt8} {tag : UInt64}
    (room : MathSpecs.StackRoom s 736) (nz : (736 : UInt64) < s.stackSp)
    (mems : ∀ a ∈ [dex, market, owner, token, mint, vault, tokenProgram], inAccMem a 88)
    (mkMem : inAccMem mk 32) (cdMem : inAccMem cd 8) (dlMem : inAccMem dl 8)
    (table : s.readU64 (accs + 0) = dex ∧ s.readU64 (accs + 8) = market ∧
      s.readU64 (accs + 16) = owner ∧ s.readU64 (accs + 24) = token ∧
      s.readU64 (accs + 32) = mint ∧ s.readU64 (accs + 40) = vault ∧
      s.readU64 (accs + 48) = tokenProgram)
    (run : cpiWithdrawInsurance program accs amount mk cd dl bump op tag s = .ok () t) :
    let buf := s.stackSp - 736
    let entries := withdrawEntries dex market owner token mint vault tokenProgram
    let views := [dex, market, owner, token, mint, vault, tokenProgram]
    let L := metasFirstLayout buf entries views (buf + 560 + 80) 1
    ∃ u, CpiInvokeSpec s u L.call program ⟨buf + 544, 9⟩ entries views ∧
      SignedCpiCallSpec L.call u t ∧ CpiStaging.CfgKept s u ∧
      u.mem (L.call.inv u).dataPtr = op ∧
      AccountFrameAuto.StepFrame (writableByte L.call u) s.stackSp.toNat s t := by
  intro buf entries views L
  have bg : CpiScratchBudget s 736 buf := CpiScratchBudget.of_room room nz
  obtain ⟨s2, sM, sI, sX, hOp, hM, hI, hX, _, scX, cfgX, metasR, infosR, hdrR, bytesR, _⟩ :=
    marshal_stage (percProg := program) (op := op) (amount := amount) bg mems
  obtain ⟨u, hS⟩ := seeds_ok (buf + 560) mk cd dl bump tag sX
  have bn : buf.toNat + 736 = s.stackSp.toNat := by
    have h := bg.bNat
    change buf.toNat = s.stackSp.toNat - 736 at h
    have := room.1
    omega
  have hB : (buf + 560).toNat + 176 ≤ STACK_MEM_HI.toNat := by svm_frame_arith
  obtain ⟨scT, cfgS, fr, _⟩ := poolSeedGroup (bg.off_ne_zero (k := 560) (by decide)) hB mkMem cdMem
    ⟨by have := dlMem.1
        omega, dlMem.2⟩ hS
  have scratch : CpiScratchFrame buf s.stackSp s u :=
    scT (by svm_frame_arith) (by svm_frame_arith) scX
  have cfg := cfgS.trans cfgX
  have metasS : MetasReady u (buf + 40) L.entries := metasR.preserve (W := inSpanNat (buf + 560) 176) fr
    fun x (hx : inSpanNat (buf + 40) (16 * 7) x) => by
      unfold inSpanNat at hx ⊢
      svm_frame_arith
  have infosS : InfosReady s u (buf + 152) L.views := infosR.preserve (W := inSpanNat (buf + 560) 176) fr
    fun x (hx : inSpanNat (buf + 152) (56 * 7) x) => by
      unfold inSpanNat at hx ⊢
      svm_frame_arith
  have hdrS := hdrR.preserve (W := inSpanNat (buf + 560) 176) fr fun x hx => by
    unfold inSpanNat at hx ⊢
    svm_frame_arith
  have hlen : ([op] ++ u64ToLeBytes amount).length = 9 := by simp [u64ToLeBytes]
  have bytes := bytesR.preserve (W := inSpanNat (buf + 560) 176) fr fun x hx => by
    unfold inSpanNat at hx ⊢
    rw [hlen] at hx
    svm_frame_arith
  have wire : CpiInvokeSpec s u L.call program ⟨buf + 544, 9⟩ L.entries L.views :=
    CpiInvokeSpec.of_slices scratch metasS infosS hdrS
  unfold cpiWithdrawInsurance at run
  rw [bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq,
    bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq, table.1, table.2.1,
    table.2.2.1, table.2.2.2.1, table.2.2.2.2.1, table.2.2.2.2.2.1, table.2.2.2.2.2.2] at run
  have alloc : stackAlloc 736 s = .ok buf { s with stackSp := buf } := rfl
  obtain ⟨_, _, allocRun, run⟩ := (bind_ok_iff ..).mp run
  rw [alloc] at allocRun
  cases allocRun
  have grouped : (do
      (storeU8 (buf + 544) 0 op >>= fun _ => storeU64 (buf + 544) 1 amount)
      writeMetasList L.metasPtr L.entries
      writeInfosList L.infosPtr L.views
      CPI.writeInstruction buf program.keyPtr L.metasPtr (UInt64.ofNat L.entries.length) (buf + 544) 9
      writeInsPoolPdaSeedsD (buf + 560) mk cd dl bump tag
      let rc ← sysInvokeSignedC buf (buf + 152) 7 (buf + 560 + 80) 1
      SolanaM.require (rc == 0) rc) { s with stackSp := buf } = .ok () t := by
    simpa only [L, entries, views, metasFirstLayout, withdrawEntries, writeMetasList,
      writeInfosList, bind_assoc, pure_bind, u64_add_assoc, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceMul, UInt64.reduceOfNat, UInt64.reduceAdd] using run
  obtain ⟨_, _, before, grouped⟩ := (bind_ok_iff ..).mp grouped
  rw [hOp] at before
  cases before
  obtain ⟨_, _, before, grouped⟩ := (bind_ok_iff ..).mp grouped
  change writeMetasList L.metasPtr L.entries s2 = .ok () sM at hM
  rw [hM] at before
  cases before
  obtain ⟨_, _, before, grouped⟩ := (bind_ok_iff ..).mp grouped
  change writeInfosList L.infosPtr L.views sM = .ok () sI at hI
  rw [hI] at before
  cases before
  obtain ⟨_, _, before, checked⟩ := (bind_ok_iff ..).mp grouped
  change CPI.writeInstruction buf program.keyPtr L.metasPtr
    (UInt64.ofNat L.entries.length) (buf + 544) 9 sI = .ok () sX at hX
  rw [hX] at before
  cases before
  obtain ⟨_, _, before, checked⟩ := (bind_ok_iff ..).mp checked
  rw [hS] at before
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

/-- Conditional CPI suffix of `InsuranceModule.handleWithdrawK`. -/
def WdSuffix (a : InsLiquidityAccounts) (kind : UInt8) (payout : UInt64) : SolanaM Unit := do
  if payout > 0 then
    SolanaM.require (← AccountView.isWritable a.dex) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable a.market) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable a.token) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable a.vault) Err.invalidAccountData
    LeanSVM.Token2022.checkTokenOr2022ProgWithErr a.tokenProgram PErr.invalidTokenProg
    let accs ← stackAlloc 56
    storeU64 accs 0 a.dex
    storeU64 accs 8 a.market
    storeU64 accs 16 a.pool
    storeU64 accs 24 a.token
    storeU64 accs 32 a.mint
    storeU64 accs 40 a.vault
    storeU64 accs 48 a.tokenProgram
    let bump ← loadU8 a.pool.dataPtr InsPoolOff.bump
    cpiWithdrawInsurance a.core accs payout a.market.keyPtr (a.pool.dataPtr + InsPoolOff.cooldownSlots)
      (a.pool.dataPtr + InsPoolOff.withdrawDelaySlots) bump (poolWithdrawOp kind) (poolTag kind)

theorem ins_wd_suffix_frame {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix p.program 10)
    {a : InsLiquidityAccounts} {s t : SvmState} {kind : UInt8} {payout : UInt64}
    (nd : ∀ i, b.nonDup i = true)
    (epool : a.pool = b.slotPtr 0) (edex : a.dex = b.slotPtr 3) (emarket : a.market = b.slotPtr 4)
    (etoken : a.token = b.slotPtr 5) (emint : a.mint = b.slotPtr 6) (evault : a.vault = b.slotPtr 7)
    (etokProg : a.tokenProgram = b.slotPtr 8) (ecore : a.core = b.slotPtr 9)
    (room : MathSpecs.StackRoom s 849) (env : CpiAgaveStrict p.program s.cpiHandler)
    (unlinked : s.linkedCalleeProgs = [])
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (preFrame : AgaveAuto.AccountFrame c (commitTx c metas signers s)
      (fun k => k = b.key 0 ∨ k = b.key 1))
    (outsidePre : MemStackOr b.sPre s (b.inDirtyDataSlots [0, 1]))
    (mktSize : payout > 0 → MktOff.size ≤ s.readU64 (a.market + ABI.accDataLenOffset))
    (wp : TxCommitFrame.WritableSlot b 0) (wr : TxCommitFrame.WritableSlot b 1)
    (poolOwner : (b.acct 0).owner = p.program) (recOwner : (b.acct 1).owner = p.program)
    (poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size)
    (hk : p.kind = .insurance ∨ p.kind = .buffer)
    (run : WdSuffix a kind payout s = .ok () t) :
    let post := commitTx c metas signers t
    TxCommitFrame.SlotReadback b t 0 ∧
      AccMemUnchanged s t (b.dataPtr 0) (UInt64.ofNat (b.acct 0).data.size) ∧
      TxCommitFrame.SlotReadback b t 1 ∧
      AccMemUnchanged s t (b.dataPtr 1) (UInt64.ofNat (b.acct 1).data.size) ∧
      (∀ r, r ≠ b.key 0 → r ≠ b.key 1 → receipt p post r = receipt p c r) ∧
      (p.key ≠ b.key 0 → p.key ≠ b.key 1 → (c.acctOrEmpty p.key).owner = p.program →
        timing p post = timing p c ∧
        byteArrayRead (post.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat =
          byteArrayRead (c.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat) := by
  unfold WdSuffix at run
  split at run
  · rename_i hpos
    svm_symexec run using [@LeanSVM.Token2022.checkTokenOr2022ProgWithErr]
    have wrRoom : MathSpecs.StackRoom s₈ 737 :=
      ⟨by have := room.1
          have := hstack.1
          omega, Nat.le_trans hstack.2 room.2⟩
    have tblFrame : MemStackOr s s₈ (fun _ => False) := by svm_pres_close
    have tblClean {q len : Ptr} (hsp : SpanValid q len) : AccMemUnchanged s s₈ q len :=
      tblFrame.accMemUnchanged hsp (fun _ _ hit => hit)
    have hdr8 (i : Fin 10) (canon : b.nonDup i = true) :
        AccMemUnchanged b.sPre s₈ (b.slotPtr i.val) 88 :=
      (headers i canon).trans (tblClean ⟨Nat.le_trans (by decide) (b.slot_info canon).1, by
        have := (b.slot_info canon).2.1
        change (b.slotPtr i.val).toNat + 88 < 2 ^ 64
        omega⟩)
    have mapped : ∀ v ∈ [a.dex, a.market, a.pool, a.token, a.mint, a.vault, a.tokenProgram],
        ∃ i : Fin 10, b.nonDup i = true ∧ v = b.slotPtr i.val := by
      intro v hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨3, nd 3, edex⟩
      · exact ⟨4, nd 4, emarket⟩
      · exact ⟨0, nd 0, epool⟩
      · exact ⟨5, nd 5, etoken⟩
      · exact ⟨6, nd 6, emint⟩
      · exact ⟨7, nd 7, evault⟩
      · exact ⟨8, nd 8, etokProg⟩
    have mems v (hm : v ∈ [a.dex, a.market, a.pool, a.token, a.mint, a.vault, a.tokenProgram]) :
        inAccMem v 88 := by
      obtain ⟨i, canon, rfl⟩ := mapped v hm
      exact (WireAuto.CpiBufAuto.inAccMem_slot canon).mono (by omega)
    have poolMem : SpanValid a.pool.dataPtr InsPoolOff.size := epool ▸
      FrameAuto.slot_spanValid (FrameAuto.slot_data_span (b := b) (i := 0) (w := InsPoolOff.size)
        (nd 0) (Nat.le_trans poolSize (Nat.le_add_right _ _))) (nd 0)
    have tbl : s₈.readU64 (accs + 0) = a.dex ∧ s₈.readU64 (accs + 8) = a.market ∧
        s₈.readU64 (accs + 16) = a.pool ∧ s₈.readU64 (accs + 24) = a.token ∧
        s₈.readU64 (accs + 32) = a.mint ∧ s₈.readU64 (accs + 40) = a.vault ∧
        s₈.readU64 (accs + 48) = a.tokenProgram :=
      ⟨by svm_pres_close, by svm_pres_close, by svm_pres_close, by svm_pres_close,
       by svm_pres_close, by svm_pres_close, by svm_pres_close⟩
    obtain ⟨u, wire, signed, cfg, opByte, frame⟩ := ins_wd_cpi_decode (wrRoom.mono (by decide))
      (UInt64.lt_iff_toNat_lt.mpr (by
        have := wrRoom.1
        change 736 < s₈.stackSp.toNat
        omega)) mems (inAccMem_sub (off := ABI.accKeyOffset) (mems a.market (by simp)) (by decide))
      (inAccMem_sub poolMem (by decide)) (inAccMem_sub poolMem (by decide)) tbl run
    have linked : s₈.linkedCalleeProgs = [] := by
      rw [hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
      exact unlinked
    have handler : s₈.cpiHandler = s.cpiHandler := by svm_pres_close
    let L := metasFirstLayout (s₈.stackSp - 736)
      (withdrawEntries a.dex a.market a.pool a.token a.mint a.vault a.tokenProgram)
      [a.dex, a.market, a.pool, a.token, a.mint, a.vault, a.tokenProgram]
      (s₈.stackSp - 736 + 560 + 80) 1
    have opOr : u.mem (L.call.inv u).dataPtr = 8 ∨ u.mem (L.call.inv u).dataPtr = 9 ∨
        u.mem (L.call.inv u).dataPtr = 24 ∨ u.mem (L.call.inv u).dataPtr = 25 := by
      rw [opByte]
      unfold poolWithdrawOp
      split
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))
    have direct : cpiModeOf u (L.call.inv u) = .direct := by
      simp only [cpiModeOf, cfg.2.2, linked, List.contains_nil, Bool.false_eq_true, ite_false]
    have progWin : AccWindow a.core := ecore ▸ AccWindow.of_inAccMem
      ((WireAuto.CpiBufAuto.inAccMem_slot (nd 9)).mono (by
        change 88 ≤ 88 + (b.acct 9).data.size + ABI.maxPermittedDataIncrease.toNat
        omega))
    have hMkt8 : MktOff.size ≤ s₈.readU64 (a.market + ABI.accDataLenOffset) := by
      have h1 : s.readU64 (b.slotPtr 4 + ABI.accDataLenOffset) = UInt64.ofNat (b.acct 4).data.size :=
        (b.slot_hdr_info_of_unchanged (nd 4) (headers 4 (nd 4))).2.2.1
      have h2 : s₈.readU64 (b.slotPtr 4 + ABI.accDataLenOffset) = UInt64.ofNat (b.acct 4).data.size :=
        (b.slot_hdr_info_of_unchanged (nd 4) (hdr8 4 (nd 4))).2.2.1
      have hm := mktSize hpos
      rw [emarket, h1] at hm
      rwa [emarket, h2]
    have pre8 : AgaveAuto.AccountFrame c (commitTx c metas signers s₈)
        (fun k => k = b.key 0 ∨ k = b.key 1) :=
      AgaveAuto.accountFrame_of_avoid b.hB (pid := p.program) rfl
        (outsidePre.trans_same (tblFrame.weaken (fun _ h => False.elim h)))
        (AgaveAuto.SlotsAvoid.of_dirtyDataSlots (fun i hi => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with hi | hi
          · exact Or.inl (congrArg b.key (Fin.ext hi))
          · exact Or.inr (congrArg b.key (Fin.ext hi))))
    have outFrame : AgaveAuto.AccountFrame c (commitTx c metas signers t)
        (fun k => ∃ i : Fin 10, k = b.key i) :=
      AgaveAuto.accountFrame_of_avoid b.hB (pid := p.program) rfl
        (outsidePre.trans (tblFrame.stack_then (wire.frameSlots signed b wrRoom.2 (by
          intro v hm _ _
          obtain ⟨i, canon, eq⟩ := mapped v hm
          exact ⟨i, List.mem_range.mpr i.isLt, canon, eq, by
            rw [eq]
            exact (b.slot_hdr_info_of_unchanged canon (hdr8 i canon)).2.2.1⟩))))
        (AgaveAuto.SlotsAvoid.union
          (AgaveAuto.SlotsAvoid.of_dirtyDataSlots (fun i _ => ⟨i, rfl⟩))
          (AgaveAuto.SlotsAvoid.of_dirtySlots (fun i _ => ⟨i, rfl⟩)))
    obtain ⟨rb0, u0, rb1, u1, oRec, oPool⟩ :=
      ins_liq_cpi_same_slot_frame (p := p) b nd wire signed frame wrRoom.2 hdr8 mapped progWin
        direct (wire.handler ▸ handler ▸ env) wire.dataLen opOr wire.infos hMkt8 pre8 outFrame
        wp wr poolOwner recOwner hk
    exact ⟨rb0, (tblClean (b.slot_spanValid (nd 0)).1).trans u0,
      rb1, (tblClean (b.slot_spanValid (nd 1)).1).trans u1, oRec, oPool⟩
  · cases run
    refine ⟨(TxCommitFrame.readback_of_header wp (headers 0 (nd 0))).1, fun _ _ => rfl,
      (TxCommitFrame.readback_of_header wr (headers 1 (nd 1))).1, fun _ _ => rfl, ?_, ?_⟩
    · intro r ne0 ne1
      exact receipt_eq_of_frame preFrame (fun h => h.elim ne0 ne1)
    · intro ne0 ne1 _
      exact ⟨timing_eq_of_frame preFrame (fun h => h.elim ne0 ne1),
        poolKind_eq_of_frame preFrame (fun h => h.elim ne0 ne1)⟩

end Percolator.Verify.TypedSameSlotPoolInsWdCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolInsWdCpi."

#print axioms Percolator.Verify.TypedSameSlotPoolInsWdCpi.ins_wd_cpi_decode
#print axioms Percolator.Verify.TypedSameSlotPoolInsWdCpi.ins_wd_suffix_frame
