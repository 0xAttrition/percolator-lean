import Percolator.Verify.TypedVaultQueueNiWithdrawAux
import LeanSVM.Verify.Hygiene

/-!
# Compiled `PercolatorVault.dispatch` Op 3 (`WithdrawVault`) ratio non-interference
-/

namespace Percolator.Verify.TypedVaultQueueNiWithdraw

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.TxCommitFrame
open Percolator PercolatorVault Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerVaultWithdraw Percolator.Verify.TypedShareLedgerVaultWithdrawCommit
open Percolator.Verify.TypedVaultDepositNoDilution Percolator.Verify.TypedQueueNiMath
open Percolator.Verify.TypedVaultQueueNiSteps Percolator.Verify.TypedVaultQueueNiWithdrawAux

private theorem withdrawBundle {vaultProgId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : Percolator.Verify.TypedVaultWithdrawExists.Accs}
    (bounds : AgaveTxBounds c metas sg ix)
    (entry : WithdrawEntry ACC_MEM_LO (serializeTxWithCpi c metas sg ix vaultProgId hCpi) a) :
    ∃ b : TxSlotBundle c metas sg ix vaultProgId 11, (∀ i, b.nonDup i = true) ∧
      a.vault = b.slotPtr 0 ∧ a.receipt = b.slotPtr 1 ∧ a.owner = b.slotPtr 2 ∧
      a.vaultPfl = b.slotPtr 5 := by
  obtain ⟨b0, ev, er, eo, ed, edx, epfl, eauth, em, edv, etp, eperc⟩ :=
    withdraw_entry_bundle bounds entry
  refine ⟨⟨b0.hB, b0.hLen, fun _ => true, fun ⟨k, hk⟩ _ => ?_⟩, fun _ => rfl, ev, er, eo, epfl⟩
  have hMk : (serializeTxWithCpi c metas sg ix vaultProgId hCpi).readU8 (b0.slotPtr k) =
      ABI.nonDupMarker := by
    apply entry.markers
    rw [ev, er, eo, ed, edx, epfl, eauth, em, edv, etp, eperc]
    have hCas : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
        k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
    rcases hCas with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp
  rw [serializeTxWithCpi_readU8] at hMk
  exact nonDup_of_marker_on_validInput b0.validInput
    (by rw [TxSlotBundle.specs, txAccSpecs_length]
        exact Nat.lt_of_lt_of_le hk b0.hLen) hMk

private theorem withdraw_nav_stack_facts
    {a : Percolator.Verify.TypedVaultWithdrawExists.Accs} {n slot : UInt64}
    {ix : LeanSVM.ByteSlice} {s t : SvmState}
    (enough : 11 ≤ n.toNat) (bound : n.toNat ≤ 255)
    (room : 2296 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : Percolator.Verify.TypedVaultWithdrawExists.hwNav a n ix slot s = .ok () t) :
    ∃ (mkt ctx cap nav nm : UInt64) (u v aligned : SvmState),
      MemStackOr s u (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8) ∧
      MemStackOr s aligned (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8) ∧
      192 ≤ u.stackSp.toNat ∧ u.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      loadFreshPvNav a.vault.dataPtr a.vaultPfl a.percProg ctx slot 0 u = .ok (cap, nav) v ∧
      MathSpecs.StackStep s aligned 2296 ∧ aligned.cpiHandler = s.cpiHandler ∧
      Percolator.Verify.TypedVaultWithdrawExists.hwB1 a ix slot cap mkt nm aligned = .ok () t := by
  unfold Percolator.Verify.TypedVaultWithdrawExists.hwNav
    Percolator.Verify.TypedVaultWithdrawExists.hwN2 at run
  svm_symexec +split run
  all_goals
    obtain ⟨⟨cap, nav⟩, v, navRun, tail⟩ := (bind_ok_iff ..).mp run
    obtain ⟨⟨⟩, aligned, spotRun, tail⟩ := (bind_ok_iff ..).mp tail
    have hLo := hstack.1
    have hHi := hstack.2
    have navEff := Percolator.Verify.TypedShareLedgerVault.vault_nav_stack (by omega) (by omega) navRun
    have navFrame := navEff.1
    have count : (v.readU64 (mCtx + 16)).toNat ≤ 255 := by
      have stored : v.readU64 (mCtx + 16) = nMkts := by svm_pres_close
      rw [stored]
      have hSub := u64_sub_toNat_noWrap (a := n) (b := 1) (by change 1 ≤ n.toNat
                                                              omega)
      exact Percolator.Verify.TypedShareLedgerVaultDeposit.deposit_count_bound
        (by rw [hSub]
            change n.toNat - 1 ≤ 255
            omega)
        (by rw [hSub]
            change 10 ≤ n.toNat - 1
            omega) hpvDepositMktCount
    have spotEff := Percolator.Verify.TypedShareLedgerVaultDeposit.deposit_spot_stack
      (by have := navEff.2.1
          omega) (by have := navEff.2.2
                     omega) count spotRun
    have hAlSt : MathSpecs.StackStep s aligned 2296 :=
      ⟨by have h1 := Nat.le_trans (Nat.sub_le_sub_right hLo 192) navEff.2.1
          have h2 := Nat.le_trans (Nat.sub_le_sub_right h1 2080) spotEff.2.1
          rwa [Nat.sub_sub, Nat.sub_sub] at h2,
       Nat.le_trans spotEff.2.2 (Nat.le_trans navEff.2.2 hHi)⟩
    have hAlCpi : aligned.cpiHandler = s.cpiHandler :=
      (Percolator.Verify.TypedVaultQueueNiWithdrawCfg.spotAligned_cpi
        (by have := navEff.2.1
            omega) spotRun).trans
        ((Percolator.Verify.TypedVaultQueueNiWithdrawCfg.loadFreshPvNav_cpi navRun).trans
          (by simp_all only [SymExec.withStackSp, writeU64_cpiHandler]))
    refine ⟨_, _, cap, nav, _, _, v, aligned, ?_, ?_, by omega, by omega, navRun, hAlSt, hAlCpi, tail⟩
    · svm_frame_close
    · have hNAl : MemStackOr _ aligned (fun _ => False) :=
        ((navEff.1.trans spotEff.1).to_memStackOr (by omega)).weaken (fun _ h => h.elim id id)
      exact ((show MemStackOr s _ (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8) by
        svm_frame_close).trans_union hNAl).weaken (fun _ h => h.elim id False.elim)

/-- Compiled `PercolatorVault.dispatch` Op 3 (`WithdrawVault`) on a serialized
chain transaction: extracts the exact canonical 11-slot bundle, share burn
(`≥ DEAD_PV_SHARES` remaining), bounded payout (`≤ floor(burn * nav / totalShares)`),
and pre-CPI state `uB2` feeding `hwCpi a payout mk nm uB2 = .ok () post`. -/
theorem vault_withdraw_dispatch_ratio_mono {vaultProgId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {post : SvmState} (bounds : AgaveTxBounds c metas sg ix)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 3)
    (run : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix vaultProgId hCpi) = .ok () post) :
    ∃ (b : TxSlotBundle c metas sg ix vaultProgId 11)
      (a : Percolator.Verify.TypedVaultWithdrawExists.Accs)
      (burn payout mk nm : UInt64) (uB2 : SvmState),
      let s0 := serializeTxWithCpi c metas sg ix vaultProgId hCpi
      (∀ i, b.nonDup i = true) ∧ WritableSlot b 0 ∧
      a.vault = b.slotPtr 0 ∧ a.vaultPfl = b.slotPtr 5 ∧
      burn = byteArrayReadU64 ix 1 ∧ 0 < burn.toNat ∧
      burn.toNat ≤ (s0.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat ∧
      DEAD_PV_SHARES.toNat ≤ (s0.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat - burn.toNat ∧
      payout.toNat ≤ burn.toNat * vaultNavNat s0 (b.slotPtr 5) /
        (s0.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat ∧
      Percolator.Verify.TypedVaultWithdrawExists.hwCpi a payout mk nm uB2 = .ok () post ∧
      uB2.readU64 (b.dataPtr 0 + PvOff.totalShares) =
        s0.readU64 (b.dataPtr 0 + PvOff.totalShares) - burn ∧
      vaultNavNat uB2 (b.slotPtr 5) = vaultNavNat s0 (b.slotPtr 5) ∧
      MemStackOr b.sPre uB2 (BelowSlot3 b) ∧
      AccMemUnchanged b.sPre uB2 (b.slotPtr 0) 92 ∧
      uB2.cpiHandler = hCpi := by
  let s0 := serializeTxWithCpi c metas sg ix vaultProgId hCpi
  have hV := serializeTxWithCpi_valid_input_of_bounds c metas sg ix vaultProgId hCpi bounds
  have parsed := hV.parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas sg ix vaultProgId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  obtain ⟨a, entry, slot, uClk, hClk, hNavRun⟩ :=
    vault_withdraw_entry (vault_dispatch_withdraw_run parsed read run)
  obtain ⟨b, hNd, ev, er, eo, epfl⟩ := withdrawBundle bounds entry
  have evD : a.vault.dataPtr = b.dataPtr 0 := congrArg AccountView.dataPtr ev
  have hClkFr := withdraw_clk_frame (s0 := s0) rfl hClk
  have hSz0 := slot_len_eq b hNd 0 (ev ▸ entry.vaultSize)
  have hSz1 := slot_len_eq b hNd 1 (er ▸ entry.receiptSize)
  have hVSpan : SpanValid (b.dataPtr 0) PvOff.size := slot_data_spanValid b hNd 0 (Nat.le_of_eq hSz0.symm)
  have hRSpan : SpanValid (b.dataPtr 1) PvRecOff.size :=
    slot_data_spanValid b hNd 1 (Nat.le_of_eq hSz1.symm)
  have hParsedEq := (SvmStep.ok.inj (parsed.symm.trans entry.parsed)).1
  have hCountLe : entry.count.toNat ≤ 255 := by
    have hEq := congrArg Prod.fst hParsedEq
    dsimp only at hEq
    rw [← hEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hV.lenLt64, txAccSpecs_length]
    exact bounds.1
  have hSpLo : 2296 ≤ uClk.stackSp.toNat := by
    have h1 := hClkFr.1
    have h2 : 2296 ≤ STACK_MEM_HI.toNat - 40 := by decide
    omega
  obtain ⟨mkt, ctx, cap, nav, nm, uPend, vNav, aligned, hPendFr, hAlFr, hUpLo, hUpHi,
      hNavOk, hAlSt, hAlCpi, hB1Run⟩ :=
    withdraw_nav_stack_facts (UInt64.le_iff_toNat_le.mp entry.enough.1)
      hCountLe hSpLo hClkFr.2.1 hNavRun
  have hInitFr : MemStackOr b.sPre s0 (fun _ => False) := fun _ _ => rfl
  have hFrPend : MemStackOr s0 uPend (inSpan (b.dataPtr 0 + PvOff.totalPendingShares) 8) := by
    rw [ev] at hPendFr
    exact (hClkFr.2.2.trans_union hPendFr).weaken (fun _ h => h.elim False.elim id)
  have hFrAl : MemStackOr s0 aligned (inSpan (b.dataPtr 0 + PvOff.totalPendingShares) 8) := by
    rw [ev] at hAlFr
    exact (hClkFr.2.2.trans_union hAlFr).weaken (fun _ h => h.elim False.elim id)
  have hPendB3 : MemStackOr b.sPre uPend (BelowSlot3 b) :=
    (hInitFr.trans_union hFrPend).weaken (fun _ h =>
      h.elim False.elim (data_belowSlot3 b hNd (j := 0) (by decide) (by rw [hSz0]
                                                                        decide)))
  have hAlB3 : MemStackOr b.sPre aligned (BelowSlot3 b) :=
    (hInitFr.trans_union hFrAl).weaken (fun _ h =>
      h.elim False.elim (data_belowSlot3 b hNd (j := 0) (by decide) (by rw [hSz0]
                                                                        decide)))
  have hGe35 : (b.slotPtr 3).toNat ≤ (b.slotPtr 5).toNat := slot_ge_three b (j := 5) (by decide)
  have hHi5 : (b.slotPtr 5).toNat + 88 + (b.acct 5).data.size + 10240 < 2 ^ 64 :=
    (b.slot_info (hNd 5)).2.1
  have hSz5 : (b.acct 5).data.size = PflOff.size.toNat := by
    have hLen : uPend.readU64 (b.slotPtr (5 : Fin 11).val + ABI.accDataLenOffset) = PflOff.size := by
      unfold loadFreshPvNav at hNavOk
      svm_symexec hNavOk 10
      exact epfl ▸ hreq_2
    have hAdd : (b.slotPtr (5 : Fin 11).val + ABI.accDataLenOffset).toNat =
        (b.slotPtr 5).toNat + 80 :=
      u64_add_toNat_noWrap (by change (b.slotPtr 5).toNat + 80 < 2 ^ 64
                               omega)
    have hHdr := belowSlot3_readU64 b hNd hPendB3
      (p := b.slotPtr (5 : Fin 11).val + ABI.accDataLenOffset) (by omega) (by omega)
    exact slot_len_eq_pre b hNd 5 (hHdr.symm.trans hLen)
  have hPflSpan : SpanValid (b.dataPtr 5) PflOff.size :=
    slot_data_spanValid b hNd 5 (Nat.le_of_eq hSz5.symm)
  have hPflNavOf {u : SvmState} (hB3 : MemStackOr b.sPre u (BelowSlot3 b)) :
      vaultNavNat u (b.slotPtr 5) = vaultNavNat s0 (b.slotPtr 5) := by
    have hDP5 : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 :=
      dataPtr_toNat_of_lt (a := b.slotPtr 5) (by omega)
    have hRd : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat →
        u.readU64 (AccountView.dataPtr (b.slotPtr 5) + off) =
          s0.readU64 (AccountView.dataPtr (b.slotPtr 5) + off) :=
      fun off hFit => by
        have hSub := hPflSpan.field_noWrap hFit
        have hEq := belowSlot3_readU64 b hNd hB3 (p := b.dataPtr 5 + off) (by omega) (by omega)
        exact hEq.trans (serializeTxWithCpi_readU64 ..).symm
    unfold vaultNavNat
    rw [hRd PflOff.capital (by decide), hRd PflOff.totalLockedMm (by decide)]
  have hCapEq := loadFreshPvNav_totCap hUpLo hUpHi (epfl ▸ hPflSpan) hNavOk
  have hAlSp : 32 ≤ aligned.stackSp.toNat ∧ aligned.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have hLo : 2368 ≤ STACK_MEM_HI.toNat := by decide
    have := hAlSt.1
    have := hAlSt.2
    have := hClkFr.1
    have := hClkFr.2.1
    exact ⟨by omega, by omega⟩
  obtain ⟨payout, uB1, hB1Fr, hB1St, hBurnPos, hBurnCur, hCurTot, hDead, hPayLe, hTot1,
      hB1Cpi, hB2Run⟩ :=
    withdraw_b1_payout_bound (ev ▸ hVSpan) (er ▸ hRSpan) hAlSp.1 hAlSp.2 hB1Run
  have hNavPend := hPflNavOf hPendB3
  have hPtrEq : entry.slice.ptr = afterAccsPtr ACC_MEM_LO b.specs + 8 :=
    (congrArg (fun r => r.2.2.1.ptr) hParsedEq).symm
  have hLenEq : entry.slice.len = UInt64.ofNat ix.size :=
    (congrArg (fun r => r.2.2.1.len) hParsedEq).symm
  have hNW : ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 + ix.size + 32 < 2 ^ 64 := b.hB.2.2
  have hEndNat : (afterAccsPtr ACC_MEM_LO b.specs).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs :=
    (b.validInputWithCpi hCpi).accPtr_toNat (Nat.le_refl b.specs.length)
  have hPtrNat : entry.slice.ptr.toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 := by
    rw [hPtrEq, u64_add_toNat_noWrap (by change _ + 8 < 2 ^ 64
                                         rw [hEndNat]
                                         omega)]
    change _ + 8 = _
    rw [hEndNat]
  have hIx9 : 9 ≤ ix.size := by
    have h9 := UInt64.le_iff_toNat_le.mp entry.enough.2
    rw [hLenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h9
    exact h9
  have hBurnS0 : s0.readU64 (entry.slice.ptr + 1) = byteArrayReadU64 ix 1 := by
    rw [hPtrEq]
    exact (serializeTxWithCpi_readU64 ..).trans
      (serializeTx_ix_readU64 bounds (AccMemUnchanged.refl _ _ _) (off := 1) hIx9)
  have hBurnEq : aligned.readU64 (entry.slice.ptr + 1) = s0.readU64 (entry.slice.ptr + 1) := by
    have hSlot3 : (b.slotPtr 3).toNat ≤ (afterAccsPtr ACC_MEM_LO b.specs).toNat := by
      have hL : 11 ≤ b.specs.length := by
        simpa only [TxSlotBundle.specs, txAccSpecs_length] using b.hLen
      change (accPtr ACC_MEM_LO b.specs 3).toNat ≤ (accPtr ACC_MEM_LO b.specs b.specs.length).toNat
      rw [(b.validInputWithCpi hCpi).accPtr_toNat (by omega),
        (b.validInputWithCpi hCpi).accPtr_toNat (Nat.le_refl _)]
      have := accOffsetNat_mono (accs := b.specs) (by omega : 3 ≤ b.specs.length) (Nat.le_refl _)
      omega
    have hAdd : (entry.slice.ptr + 1).toNat = entry.slice.ptr.toNat + 1 :=
      u64_add_ofNat_toNat_noWrap (by change _ + 1 < 2 ^ 64
                                     omega)
    exact (belowSlot3_readU64 b hNd hAlB3 (p := entry.slice.ptr + 1) (by omega) (by omega)).trans
      (serializeTxWithCpi_readU64 ..).symm
  have hTotEq : aligned.readU64 (b.dataPtr 0 + PvOff.totalShares) =
      s0.readU64 (b.dataPtr 0 + PvOff.totalShares) :=
    hFrAl.readU64_outside hVSpan (by decide) (fun x hx hw => by
      have h1 := hVSpan.field_noWrap (by decide : PvOff.totalShares.toNat + 8 ≤ PvOff.size.toNat)
      have h2 := hVSpan.field_noWrap
        (by decide : PvOff.totalPendingShares.toNat + 8 ≤ PvOff.size.toNat)
      unfold inSpan at hx hw
      rw [h1.1] at hx
      rw [h2.1] at hw
      change _ + 152 ≤ _ ∧ _ < _ + 152 + 8 at hx
      change _ + 296 ≤ _ ∧ _ < _ + 296 + 8 at hw
      omega)
  have hBurnLe : (s0.readU64 (entry.slice.ptr + 1)).toNat ≤
      (s0.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat := by
    rw [← hBurnEq, ← hTotEq, ← evD]
    exact Nat.le_trans hBurnCur hCurTot
  have hDead' : DEAD_PV_SHARES.toNat ≤ (s0.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat -
      (s0.readU64 (entry.slice.ptr + 1)).toNat := by
    rw [← hBurnEq, ← hTotEq, ← evD]
    exact hDead
  have hPayLe' : payout.toNat ≤ (s0.readU64 (entry.slice.ptr + 1)).toNat *
      vaultNavNat s0 (b.slotPtr 5) / (s0.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat := by
    rw [← hBurnEq, ← hTotEq, ← evD, ← hNavPend, ← epfl, ← hCapEq]
    exact hPayLe
  have hWrt0 : WritableSlot b 0 := ⟨hNd 0, metaIsWritable_of_slot_writable c metas sg ix
    vaultProgId b.hB (Nat.lt_of_lt_of_le (0 : Fin 11).isLt b.hLen) (b.hNonDup 0 (hNd 0)) (by
      have hw := entry.vaultWritable
      rw [ev] at hw
      exact hw)⟩
  have hFrAlPre : MemStackOr b.sPre aligned (inSpan (b.dataPtr 0 + PvOff.totalPendingShares) 8) :=
    (hInitFr.trans_union hFrAl).weaken (fun _ h => h.elim False.elim id)
  obtain ⟨uB2, hCpiRun, hSh2, hB2B3, hHdr0, hB2Cpi⟩ :=
    withdraw_pre_cpi_post hNd ev er eo hSz0 hSz1 hVSpan hFrAlPre hB1Fr
      (by have := hB1St.1
          omega) (by have := hB1St.2
                     omega) (hBurnEq ▸ hB2Run) (by rw [hTot1, evD, hTotEq, hBurnEq])
  have hU2Cpi : uB2.cpiHandler = hCpi :=
    hB2Cpi.trans (hB1Cpi.trans (hAlCpi.trans
      (Percolator.Verify.TypedVaultQueueNiWithdrawCfg.getClockSlot_cpi
        (by change 40 ≤ STACK_MEM_HI.toNat
            decide) hClk)))
  exact ⟨b, a, s0.readU64 (entry.slice.ptr + 1), payout, mkt, nm, uB2, hNd, hWrt0, ev, epfl,
    hBurnS0, by simpa only [hBurnEq] using hBurnPos, hBurnLe, hDead', hPayLe',
    hCpiRun, hSh2, hPflNavOf hB2B3, hB2B3, hHdr0, hU2Cpi⟩

#print axioms vault_withdraw_dispatch_ratio_mono

end Percolator.Verify.TypedVaultQueueNiWithdraw

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueNiWithdraw."
