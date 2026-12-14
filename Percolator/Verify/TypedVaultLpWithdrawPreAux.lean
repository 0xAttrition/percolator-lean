import Percolator.Verify.TypedVaultLpWithdrawPre

/-!
Helper lemmas for `pvWithdrawPreCpi_bounds`: full 11-slot bundle extraction,
`pvApplyWithdrawReceipt` stack step, and `pvWB1Pre` pro-rata payout bound.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpWithdrawPreAux

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerVaultWithdraw
open Percolator.Verify.TypedShareLedgerVaultWithdrawCommit
open Percolator.Verify.TypedVaultDepositNoDilution
open Percolator.Verify.TypedVaultQueueNiSteps
open Percolator.Verify.TypedVaultQueueNiWithdrawAux
open Percolator.Verify.TypedVaultLpWithdrawPre

theorem withdrawBundleAll {vaultProgId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : TypedVaultWithdrawExists.Accs} (bounds : AgaveTxBounds c metas sg ix)
    (entry : WithdrawEntry ACC_MEM_LO (serializeTxWithCpi c metas sg ix vaultProgId hCpi) a) :
    ∃ b : TxSlotBundle c metas sg ix vaultProgId 11, (∀ i, b.nonDup i = true) ∧
      a.vault = b.slotPtr 0 ∧ a.receipt = b.slotPtr 1 ∧ a.owner = b.slotPtr 2 ∧
      a.destTok = b.slotPtr 3 ∧ a.dex = b.slotPtr 4 ∧ a.vaultPfl = b.slotPtr 5 ∧
      a.vaultAuthPda = b.slotPtr 6 ∧ a.mint = b.slotPtr 7 ∧ a.dexVault = b.slotPtr 8 ∧
      a.tokProg = b.slotPtr 9 ∧ a.percProg = b.slotPtr 10 := by
  obtain ⟨b0, ev, er, eo, ed, edx, epfl, eauth, em, edv, etp, eperc⟩ :=
    withdraw_entry_bundle bounds entry
  refine ⟨⟨b0.hB, b0.hLen, fun _ => true, fun ⟨k, hk⟩ _ => ?_⟩, fun _ => rfl,
    ev, er, eo, ed, edx, epfl, eauth, em, edv, etp, eperc⟩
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

theorem applyWithdraw_stackStep {receipt owner : AccountView} {rem burn : UInt64}
    {s t : SvmState} (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvApplyWithdrawReceipt receipt owner rem burn s = .ok () t) :
    MathSpecs.StackStep s t 8 := by
  unfold pvApplyWithdrawReceipt pvCommitExitQueue at run
  have hRm : MathSpecs.StackRoom s 8 := ⟨room, hi⟩
  svm_symexec +split run
  all_goals exact hstack.mono (by decide)

theorem pvWB1Pre_bounds {a a' : TypedVaultWithdrawExists.Accs} {ix : LeanSVM.ByteSlice}
    {slot cap mk nm payout mk' nm' : UInt64} {s uB2 : SvmState}
    (vspan : SpanValid a.vault.dataPtr PvOff.size)
    (rspan : SpanValid a.receipt.dataPtr PvRecOff.size)
    (room : 32 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvWB1Pre a ix slot cap mk nm s = .ok (a', payout, mk', nm') uB2) :
    a' = a ∧ mk' = mk ∧ nm' = nm ∧
    ∃ (u : SvmState),
      let burn := s.readU64 (ix.ptr + 1)
      let cur := s.readU64 (a.receipt.dataPtr + PvRecOff.shares)
      let tot := s.readU64 (a.vault.dataPtr + PvOff.totalShares)
      MemStackOr s u (fun x => inSpan (a.vault.dataPtr + PvOff.totalShares) 8 x ∨
        inSpan (a.receipt.dataPtr + PvRecOff.cumShareSlots) 16 x) ∧
      MathSpecs.StackStep s u 24 ∧
      0 < burn.toNat ∧ burn.toNat ≤ cur.toNat ∧ cur.toNat ≤ tot.toNat ∧
      DEAD_PV_SHARES.toNat ≤ tot.toNat - burn.toNat ∧
      payout.toNat ≤ burn.toNat * cap.toNat / tot.toNat ∧
      u.readU64 (a.vault.dataPtr + PvOff.totalShares) = tot - burn ∧
      u.cpiHandler = s.cpiHandler ∧
      pvApplyWithdrawReceipt a.receipt a.owner (cur - burn) burn u = .ok () uB2 := by
  unfold pvWB1Pre at run
  svm_symexec run 4
  have hBurnPos : 0 < (s.readU64 (ix.ptr + 1)).toNat := UInt64.lt_iff_toNat_lt.mp hreq.1.1.1
  have hBurnCur : (s.readU64 (ix.ptr + 1)).toNat ≤
      (s.readU64 (a.receipt.dataPtr + PvRecOff.shares)).toNat :=
    UInt64.le_iff_toNat_le.mp hreq.1.1.2
  have hCurTot : (s.readU64 (a.receipt.dataPtr + PvRecOff.shares)).toNat ≤
      (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat :=
    UInt64.le_iff_toNat_le.mp hreq.1.2
  have hBurnTot : s.readU64 (ix.ptr + 1) ≤ s.readU64 (a.vault.dataPtr + PvOff.totalShares) :=
    UInt64.le_trans hreq.1.1.2 hreq.1.2
  have hDead : DEAD_PV_SHARES.toNat ≤
      (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat -
        (s.readU64 (ix.ptr + 1)).toNat := by
    have hD := UInt64.le_iff_toNat_le.mp hreq.2
    rw [u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp hBurnTot)] at hD
    exact hD
  have ⟨live, sL, hLFr, hLSt, hLCpi, hLiveLe, hTail⟩ : ∃ (live : UInt64) (sL : SvmState),
      SymFrame (fun _ => False) s sL ∧ MathSpecs.StackStep s sL 8 ∧
      sL.cpiHandler = s.cpiHandler ∧
      live.toNat ≤ (s.readU64 (ix.ptr + 1)).toNat * cap.toNat /
        (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat ∧
      (do
        let delay ← loadU64 a.vault.dataPtr PvOff.withdrawDelaySlots
        let p ← pvQueuedPayout a.receipt.dataPtr delay (s.readU64 (ix.ptr + 1)) live slot
        accruePvReceipt a.receipt.dataPtr slot
        storeU64 a.vault.dataPtr PvOff.totalShares
          (s.readU64 (a.vault.dataPtr + PvOff.totalShares) - s.readU64 (ix.ptr + 1))
        pvApplyWithdrawReceipt a.receipt a.owner
          (s.readU64 (a.receipt.dataPtr + PvRecOff.shares) - s.readU64 (ix.ptr + 1))
          (s.readU64 (ix.ptr + 1))
        pure (a, p, mk, nm)) sL = .ok (a', payout, mk', nm') uB2 := by
    by_cases hCap0 : cap = 0
    · simp only [hCap0, beq_self_eq_true, ↓reduceIte] at run
      obtain ⟨lv, sL, hPure, hT⟩ := (bind_ok_iff ..).mp run
      obtain ⟨hLv, hEqS⟩ := (pure_ok_iff ..).mp hPure
      rw [hLv, hEqS] at hT
      exact ⟨0, s, .refl _ _, .refl _ _, rfl, Nat.zero_le _, hT⟩
    · have hBeq : (cap == 0) = false := beq_false_of_ne hCap0
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at run
      have hRm : MathSpecs.StackRoom s 8 := ⟨by omega, hi⟩
      svm_symexec run
      exact ⟨_, _, hframe, hstack.mono (by decide), by
        rcases MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ hmulDiv with hE | hE
        · rw [hE]
        · rw [hE]
          rfl, Nat.le_of_eq hmulDiv_2, run⟩
  obtain ⟨delay, sD, hDel, hTail⟩ := (bind_ok_iff ..).mp hTail
  obtain ⟨hDelEq, hSDEq⟩ := (loadU64_ok_iff ..).mp hDel
  rw [hSDEq] at hTail
  obtain ⟨p0, sP, hQ, hTail⟩ := (bind_ok_iff ..).mp hTail
  have hPayLe : p0.toNat ≤ (s.readU64 (ix.ptr + 1)).toNat * cap.toNat /
      (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat :=
    Nat.le_trans (UInt64.le_iff_toNat_le.mp
      (Percolator.Verify.TypedVaultWithdrawSpotSafety.queued_payout_le_live hQ)) hLiveLe
  have hRmL : MathSpecs.StackRoom sL 16 := by
    have := hLSt.1
    exact ⟨by omega, Nat.le_trans hLSt.2 hi⟩
  have hQFrame : SymFrame (fun _ => False) sL sP ∧ MathSpecs.StackStep sL sP 16 ∧
      sP.cpiHandler = sL.cpiHandler := by
    unfold pvQueuedPayout pvExitCapLimit at hQ
    svm_symexec +split hQ
    all_goals
      refine ⟨by svm_frame_close,
        by first | exact hstack.mono (by decide) | exact hpost ▸ MathSpecs.StackStep.refl _ _, ?_⟩
      first
      | exact hpost ▸ rfl
      | rcases MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ hmulDiv with hE | hE
        · exact hE ▸ rfl
        · exact hE ▸ rfl
  have hHiP : sP.stackSp.toNat ≤ STACK_MEM_HI.toNat :=
    Nat.le_trans hQFrame.2.1.2 (Nat.le_trans hLSt.2 hi)
  unfold accruePvReceipt at hTail
  svm_symexec +split hTail
  all_goals
    obtain ⟨_, sApp, hApp, hPure⟩ := (bind_ok_iff ..).mp hTail
    obtain ⟨hRes, hEqU⟩ := (pure_ok_iff ..).mp hPure
    cases hRes
    subst hEqU
    refine ⟨rfl, rfl, rfl, _, ?_, ?_, hBurnPos, hBurnCur, hCurTot, hDead, hPayLe, ?_, ?_, hApp⟩
    · have h1 : MemStackOr s sP (fun _ => False) :=
        ((hLFr.trans hQFrame.1).to_memStackOr hi).weaken (fun _ h => h.elim id id)
      refine (h1.trans_union ?_).weaken (fun _ h => h.elim False.elim id)
      svm_frame_close
    · exact ((hLSt.trans hQFrame.2.1).trans hstack).mono (by decide)
    · svm_pres_close
    · simp_all only [writeU64_cpiHandler]

theorem apply_post_frame {vaultProgId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : TypedVaultWithdrawExists.Accs} {b : TxSlotBundle c metas sg ix vaultProgId 11}
    {aligned uB1 uB2 : SvmState} {burn cur : UInt64}
    (hNd : ∀ i, b.nonDup i = true) (ev : a.vault = b.slotPtr 0)
    (er : a.receipt = b.slotPtr 1) (eo : a.owner = b.slotPtr 2)
    (hSz0 : (b.acct 0).data.size = PvOff.size.toNat)
    (hSz1 : (b.acct 1).data.size = PvRecOff.size.toNat)
    (hVSpan : SpanValid (b.dataPtr 0) PvOff.size)
    (hFrAl : MemStackOr b.sPre aligned (inSpan (b.dataPtr 0 + PvOff.totalPendingShares) 8))
    (hB1Fr : MemStackOr aligned uB1 (fun x =>
      inSpan (a.vault.dataPtr + PvOff.totalShares) 8 x ∨
      inSpan (a.receipt.dataPtr + PvRecOff.cumShareSlots) 16 x))
    (hRoom : 8 ≤ uB1.stackSp.toNat) (hHi : uB1.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hApp : pvApplyWithdrawReceipt a.receipt a.owner (cur - burn) burn uB1 = .ok () uB2)
    (hTot1 : uB1.readU64 (a.vault.dataPtr + PvOff.totalShares) =
      (serializeTxWithCpi c metas sg ix vaultProgId hCpi).readU64 (b.dataPtr 0 + PvOff.totalShares) -
        burn) :
    uB2.readU64 (b.dataPtr 0 + PvOff.totalShares) =
      (serializeTxWithCpi c metas sg ix vaultProgId hCpi).readU64
        (b.dataPtr 0 + PvOff.totalShares) - burn ∧
    MemStackOr b.sPre uB2 (BelowSlot3 b) ∧
    AccMemUnchanged b.sPre uB2 (b.slotPtr 0) 92 ∧
    uB2.cpiHandler = uB1.cpiHandler := by
  have hLo0 := (b.slot_info (hNd 0)).1
  have hHi0 := (b.slot_info (hNd 0)).2.1
  have hLo1 := (b.slot_info (hNd 1)).1
  have hHi1 := (b.slot_info (hNd 1)).2.1
  have hLo2 := (b.slot_info (hNd 2)).1
  have hHi2 := (b.slot_info (hNd 2)).2.1
  have hS0 : (b.acct 0).data.size = 304 := hSz0
  have hS1 : (b.acct 1).data.size = 152 := hSz1
  have hStkHi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hDisj (i j : Fin 11) (hij : i ≠ j) :
      (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size ≤ (b.slotPtr j.val).toNat ∨
      (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size ≤ (b.slotPtr i.val).toNat := by
    have h : (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + 10240 ≤ (b.slotPtr j.val).toNat ∨
        (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + 10240 ≤ (b.slotPtr i.val).toNat :=
      slotDisjoint (b := b) (i := i) (j := j) hij (hNd i) (hNd j)
    omega
  have hD12 := hDisj 1 2 (by decide)
  have hD01 := hDisj 0 1 (by decide)
  have hD02 := hDisj 0 2 (by decide)
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hLo0 hHi0 hLo1 hHi1 hLo2 hHi2 hD12 hD01 hD02
  have hAppFr := applyWithdraw_frame
    (by rw [er]
        exact ⟨by omega, by change (b.slotPtr 1).toNat + 240 < 2 ^ 64
                            omega⟩)
    (by rw [eo]
        exact ⟨by omega, by change (b.slotPtr 2).toNat + 88 < 2 ^ 64
                            omega⟩)
    (by rw [er, eo]
        change (b.slotPtr 1).toNat + 240 ≤ _ ∨ (b.slotPtr 2).toNat + 88 ≤ _
        omega) hRoom hHi hApp
  have hB2B3 : MemStackOr b.sPre uB2 (BelowSlot3 b) := by
    have h0 := hFrAl.weaken (fun _ h => data_belowSlot3 b hNd (j := 0) (by decide)
      (by change 304 ≤ _
          omega) h)
    have h1 := hB1Fr.weaken (fun _ h => h.elim
      (fun hW => data_belowSlot3 b hNd (j := 0) (by decide) (by change 160 ≤ _
                                                                omega) (ev ▸ hW))
      (fun hW => data_belowSlot3 b hNd (j := 1) (by decide) (by change 152 ≤ _
                                                                omega) (er ▸ hW)))
    have h2 := hAppFr.weaken (fun _ h => h.elim
      (fun hR => slot_prefix_belowSlot3 b hNd (j := 1) (by decide) (by change 240 ≤ 88 + _
                                                                       omega) (er ▸ hR))
      (fun hO => slot_prefix_belowSlot3 b hNd (j := 2) (by decide) (by change 88 ≤ 88 + _
                                                                       omega) (eo ▸ hO)))
    exact ((h0.trans_union h1).weaken (fun _ h => h.elim id id) |>.trans_union h2).weaken
      (fun _ h => h.elim id id)
  have hDP0 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
  have hDP1 : (b.dataPtr 1).toNat = (b.slotPtr 1).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr 1) (by omega)
  have hF0 := hVSpan.field_noWrap (by decide : PvOff.totalShares.toNat + 8 ≤ PvOff.size.toNat)
  have hFP := hVSpan.field_noWrap
    (by decide : PvOff.totalPendingShares.toNat + 8 ≤ PvOff.size.toNat)
  have hRSpan : SpanValid (b.dataPtr 1) PvRecOff.size :=
    slot_data_spanValid b hNd 1 (Nat.le_of_eq hSz1.symm)
  have hFC := hRSpan.field_noWrap
    (by decide : PvRecOff.cumShareSlots.toNat + 16 ≤ PvRecOff.size.toNat)
  have hNot12 (x : Ptr) (hx : (b.slotPtr 0).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr 0).toNat + 392)
      (hw : inSpan a.receipt 240 x ∨ inSpan a.owner 88 x) : False := by
    rw [er, eo] at hw
    rcases hw with hW | hW
    · change (b.slotPtr 1).toNat ≤ _ ∧ _ < (b.slotPtr 1).toNat + 240 at hW
      omega
    · change (b.slotPtr 2).toNat ≤ _ ∧ _ < (b.slotPtr 2).toNat + 88 at hW
      omega
  have hShEq := hAppFr.readU64_outside hVSpan (off := PvOff.totalShares) (by decide)
    (fun x hx hw => by
      unfold inSpan at hx
      rw [hF0.1, hDP0] at hx
      change (b.slotPtr 0).toNat + 88 + 152 ≤ _ ∧ _ < (b.slotPtr 0).toNat + 88 + 152 + 8 at hx
      exact hNot12 x (by omega) hw)
  have evD : a.vault.dataPtr = b.dataPtr 0 := congrArg AccountView.dataPtr ev
  have erD : a.receipt.dataPtr = b.dataPtr 1 := congrArg AccountView.dataPtr er
  have hHdr0 : AccMemUnchanged b.sPre uB2 (b.slotPtr 0) 92 := fun x hx => by
    change (b.slotPtr 0).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr 0).toNat + 92 at hx
    have hE1 : aligned.mem x = b.sPre.mem x := hFrAl x (fun h => h.elim (by omega) fun hW => by
      unfold inSpan at hW
      rw [hFP.1, hDP0] at hW
      change _ + 88 + 296 ≤ _ ∧ _ at hW
      omega)
    have hE2 : uB1.mem x = aligned.mem x := hB1Fr x (fun h => h.elim (by omega) fun hW => hW.elim
      (fun h0 => by
        rw [evD] at h0
        unfold inSpan at h0
        rw [hF0.1, hDP0] at h0
        change _ + 88 + 152 ≤ _ ∧ _ at h0
        omega)
      (fun h1 => by
        rw [erD] at h1
        unfold inSpan at h1
        rw [hFC.1, hDP1] at h1
        change _ + 88 + 136 ≤ _ ∧ _ < _ + 88 + 136 + 16 at h1
        omega))
    have hE3 : uB2.mem x = uB1.mem x := hAppFr x (fun h => h.elim (by omega) (hNot12 x (by omega)))
    exact (hE3.trans (hE2.trans hE1)).symm
  rw [ev] at hTot1
  exact ⟨hShEq.trans hTot1, hB2B3, hHdr0,
    Percolator.Verify.TypedVaultQueueNiWithdrawCfg.applyWithdraw_cpi hApp⟩

#print axioms withdrawBundleAll
#print axioms applyWithdraw_stackStep
#print axioms pvWB1Pre_bounds
#print axioms apply_post_frame

end Percolator.Verify.TypedVaultLpWithdrawPreAux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpWithdrawPreAux."
