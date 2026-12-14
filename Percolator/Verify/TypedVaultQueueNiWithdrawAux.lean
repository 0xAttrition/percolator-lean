import Percolator.Verify.TypedVaultQueueNiWithdrawCfg
import LeanSVM.Verify.Hygiene

/-!
# Slot geometry and pre-CPI frame helpers for `PercolatorVault.dispatch` Op 3
-/

namespace Percolator.Verify.TypedVaultQueueNiWithdrawAux

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.TxCommitFrame
open Percolator PercolatorVault
open Percolator.Verify.TypedShareLedgerVaultWithdraw
open Percolator.Verify.TypedVaultDepositNoDilution

/-- Address strictly below slot 3 (covers stack and slots 0, 1, 2). -/
def BelowSlot3 {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (b : TxSlotBundle c metas sg ix progId 11)
    (x : Ptr) : Prop :=
  x.toNat < (b.slotPtr 3).toNat

/-- Every slot `j < 3` ends strictly before `b.slotPtr 3`. -/
theorem slot_lt_three_end {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (b : TxSlotBundle c metas sg ix progId 11)
    (hNd : ∀ i, b.nonDup i = true) {j : Fin 11} (hj : j.val < 3) :
    (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + 10240 ≤ (b.slotPtr 3).toNat := by
  have valid := b.validInputWithCpi defaultCpiHandler
  have hLen : 11 ≤ b.specs.length := by
    simpa only [TxSlotBundle.specs, txAccSpecs_length] using b.hLen
  have hOrd : (b.slotPtr j.val).toNat ≤ (b.slotPtr 3).toNat := by
    change (accPtr ACC_MEM_LO b.specs j.val).toNat ≤ (accPtr ACC_MEM_LO b.specs 3).toNat
    rw [valid.accPtr_toNat (by omega), valid.accPtr_toNat (by omega)]
    have := accOffsetNat_mono (accs := b.specs) (by omega : j.val ≤ 3) (by omega)
    omega
  have hD : (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + 10240 ≤ (b.slotPtr 3).toNat ∨
      (b.slotPtr 3).toNat + 88 + (b.acct 3).data.size + 10240 ≤ (b.slotPtr j.val).toNat :=
    slotDisjoint (b := b) (i := j) (j := 3) (fun eq => by
      have := congrArg Fin.val eq
      omega) (hNd j) (hNd 3)
  omega

/-- Every slot `j ≥ 3` starts at or above `b.slotPtr 3`. -/
theorem slot_ge_three {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (b : TxSlotBundle c metas sg ix progId 11)
    {j : Fin 11} (hj : 3 ≤ j.val) : (b.slotPtr 3).toNat ≤ (b.slotPtr j.val).toNat := by
  have valid := b.validInputWithCpi defaultCpiHandler
  have hLen : 11 ≤ b.specs.length := by
    simpa only [TxSlotBundle.specs, txAccSpecs_length] using b.hLen
  change (accPtr ACC_MEM_LO b.specs 3).toNat ≤ (accPtr ACC_MEM_LO b.specs j.val).toNat
  rw [valid.accPtr_toNat (by omega), valid.accPtr_toNat (by omega)]
  have := accOffsetNat_mono (accs := b.specs) hj (by omega)
  omega

/-- A `MemStackOr b.sPre u (BelowSlot3 b)` frame preserves bytes at/above `b.slotPtr 3`. -/
theorem belowSlot3_mem_ge {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (b : TxSlotBundle c metas sg ix progId 11)
    (hNd : ∀ i, b.nonDup i = true) {u : SvmState}
    (hFr : MemStackOr b.sPre u (BelowSlot3 b)) {x : Ptr}
    (hGe : (b.slotPtr 3).toNat ≤ x.toNat) : u.mem x = b.sPre.mem x := by
  have hLo3 : ACC_MEM_LO.toNat ≤ (b.slotPtr 3).toNat := (b.slot_info (hNd 3)).1
  have hStk : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact hFr x fun h => h.elim (by omega) (fun hB => by
    unfold BelowSlot3 at hB
    omega)

/-- Read a `u64` at/above `b.slotPtr 3` across a `BelowSlot3` frame. -/
theorem belowSlot3_readU64 {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (b : TxSlotBundle c metas sg ix progId 11)
    (hNd : ∀ i, b.nonDup i = true) {u : SvmState}
    (hFr : MemStackOr b.sPre u (BelowSlot3 b)) {p : Ptr}
    (hGe : (b.slotPtr 3).toNat ≤ p.toNat) (hNW : p.toNat + 8 ≤ 2 ^ 64) :
    u.readU64 p = b.sPre.readU64 p :=
  readU64_eq_of_memEqRange hNW (fun x hx => belowSlot3_mem_ge b hNd hFr (by
    unfold inSpan at hx
    omega))

/-- Any subspan of slot `j < 3`'s data lies in `BelowSlot3 b`. -/
theorem data_belowSlot3 {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (b : TxSlotBundle c metas sg ix progId 11)
    (hNd : ∀ i, b.nonDup i = true) {j : Fin 11} (hj : j.val < 3)
    {off len : UInt64} {x : Ptr} (hFit : off.toNat + len.toNat ≤ (b.acct j).data.size)
    (hx : inSpan (b.dataPtr j.val + off) len x) : BelowSlot3 b x := by
  have hEnd := slot_lt_three_end b hNd hj
  have hHi := (b.slot_info (hNd j)).2.1
  have hDP : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
  have hAdd := u64_add_toNat_noWrap (a := b.dataPtr j.val) (b := off) (by omega)
  unfold inSpan at hx
  rw [hAdd, hDP] at hx
  unfold BelowSlot3
  omega

/-- Any slot `j < 3` prefix span `[slotPtr j, slotPtr j + w)` lies in `BelowSlot3 b`. -/
theorem slot_prefix_belowSlot3 {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (b : TxSlotBundle c metas sg ix progId 11)
    (hNd : ∀ i, b.nonDup i = true) {j : Fin 11} (hj : j.val < 3)
    {w : UInt64} {x : Ptr} (hFit : w.toNat ≤ 88 + (b.acct j).data.size)
    (hx : inSpan (b.slotPtr j.val) w x) : BelowSlot3 b x := by
  have hEnd := slot_lt_three_end b hNd hj
  unfold inSpan at hx
  unfold BelowSlot3
  omega

/-- Fast `SpanValid` constructor for a non-dup slot's data region. -/
theorem slot_data_spanValid {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (b : TxSlotBundle c metas sg ix progId 11)
    (hNd : ∀ i, b.nonDup i = true) (i : Fin 11) {sz : UInt64}
    (hFit : sz.toNat ≤ (b.acct i).data.size) : SpanValid (b.dataPtr i.val) sz := by
  have hLo := (b.slot_info (hNd i)).1
  have hHi := (b.slot_info (hNd i)).2.1
  have hStk : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hDP : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  exact ⟨by omega, by omega⟩

/-- Fast readback of `(b.acct i).data.size` from a serialized header length guard. -/
theorem slot_len_eq {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (b : TxSlotBundle c metas sg ix progId 11) (hNd : ∀ i, b.nonDup i = true)
    (i : Fin 11) {sz : UInt64}
    (hLen : (serializeTxWithCpi c metas sg ix progId hCpi).readU64
      (b.slotPtr i.val + ABI.accDataLenOffset) = sz) :
    (b.acct i).data.size = sz.toNat := by
  have hPre := ((TypedShareLedgerVaultWithdrawCommit.withdraw_pre_cpi_facts b hNd
    (fun _ _ => rfl)).1 i).2
  rw [serializeTxWithCpi_readU64] at hLen
  exact hPre.symm.trans (congrArg UInt64.toNat hLen)

/-- Fast readback of `(b.acct i).data.size` directly from `b.sPre`. -/
theorem slot_len_eq_pre {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas sg ix progId 11) (hNd : ∀ i, b.nonDup i = true)
    (i : Fin 11) {sz : UInt64}
    (hLen : b.sPre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = sz) :
    (b.acct i).data.size = sz.toNat :=
  (((TypedShareLedgerVaultWithdrawCommit.withdraw_pre_cpi_facts b hNd
    (fun _ _ => rfl)).1 i).2).symm.trans (congrArg UInt64.toNat hLen)

/-- Fast `pvApplyWithdrawReceipt` footprint covering both full-close and partial
branches via `vault_apply_full_effect` and `vault_apply_partial_effect`. -/
theorem applyWithdraw_frame {receipt owner : AccountView} {rem burn : UInt64}
    {s t : SvmState} (rSpan : SpanValid receipt 240) (oSpan : SpanValid owner 88)
    (disj : spansDisjoint receipt 240 owner 88)
    (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvApplyWithdrawReceipt receipt owner rem burn s = .ok () t) :
    MemStackOr s t (fun x => inSpan receipt 240 x ∨ inSpan owner 88 x) := by
  by_cases hRem : rem = 0
  · subst hRem
    exact (vault_apply_full_effect rSpan oSpan disj run).1
  · have hData : SpanValid receipt.dataPtr PvRecOff.size := by
      change SpanValid (receipt + 88) 152
      exact rSpan.subspan (by decide)
    refine (vault_apply_partial_effect hData room hi hRem run).1.weaken (fun x hx => Or.inl ?_)
    have hR2 : receipt.toNat + 240 < 2 ^ 64 := rSpan.2
    have hDP : receipt.dataPtr.toNat = receipt.toNat + 88 :=
      dataPtr_toNat_of_lt (a := receipt) (by omega)
    have hF := hData.field_noWrap (by decide : PvRecOff.shares.toNat + 64 ≤ PvRecOff.size.toNat)
    unfold inSpan at hx ⊢
    rw [hF.1, hDP] at hx
    change _ + 88 + 72 ≤ x.toNat ∧ x.toNat < _ + 88 + 72 + 64 at hx
    change receipt.toNat ≤ x.toNat ∧ x.toNat < receipt.toNat + 240
    omega

/-- Any `hwB2` branch (zero or positive `payout`) reaches a pre-CPI state `uB2`
with `hwCpi a payout mk nm uB2 = .ok () post`, updated `vault.totalShares`,
all writes strictly inside `BelowSlot3 b`, and slot 0 header + magic untouched. -/
theorem withdraw_pre_cpi_post {vaultProgId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : Percolator.Verify.TypedVaultWithdrawExists.Accs}
    {b : TxSlotBundle c metas sg ix vaultProgId 11}
    {aligned uB1 post : SvmState} {burn cur payout mk nm : UInt64}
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
    (hB2Run : Percolator.Verify.TypedVaultWithdrawExists.hwB2 a burn cur payout mk nm uB1 = .ok () post)
    (hTot1 : uB1.readU64 (a.vault.dataPtr + PvOff.totalShares) =
      (serializeTxWithCpi c metas sg ix vaultProgId hCpi).readU64 (b.dataPtr 0 + PvOff.totalShares) -
        burn) :
    ∃ uB2 : SvmState,
      Percolator.Verify.TypedVaultWithdrawExists.hwCpi a payout mk nm uB2 = .ok () post ∧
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
  unfold Percolator.Verify.TypedVaultWithdrawExists.hwB2 at hB2Run
  obtain ⟨_, uB2, hApply, hCpiRun⟩ := (bind_ok_iff ..).mp hB2Run
  have hAppFr := applyWithdraw_frame
    (by rw [er]
        exact ⟨by omega, by change (b.slotPtr 1).toNat + 240 < 2 ^ 64
                            omega⟩)
    (by rw [eo]
        exact ⟨by omega, by change (b.slotPtr 2).toNat + 88 < 2 ^ 64
                            omega⟩)
    (by rw [er, eo]
        change (b.slotPtr 1).toNat + 240 ≤ _ ∨ (b.slotPtr 2).toNat + 88 ≤ _
        omega) hRoom hHi hApply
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
  have hFP := hVSpan.field_noWrap (by decide : PvOff.totalPendingShares.toNat + 8 ≤ PvOff.size.toNat)
  have hRSpan : SpanValid (b.dataPtr 1) PvRecOff.size :=
    slot_data_spanValid b hNd 1 (Nat.le_of_eq hSz1.symm)
  have hFC := hRSpan.field_noWrap (by decide : PvRecOff.cumShareSlots.toNat + 16 ≤ PvRecOff.size.toNat)
  have hNot12 (x : Ptr) (hx : (b.slotPtr 0).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr 0).toNat + 392)
      (hw : inSpan a.receipt 240 x ∨ inSpan a.owner 88 x) : False := by
    rw [er, eo] at hw
    rcases hw with hW | hW
    · change (b.slotPtr 1).toNat ≤ _ ∧ _ < (b.slotPtr 1).toNat + 240 at hW
      omega
    · change (b.slotPtr 2).toNat ≤ _ ∧ _ < (b.slotPtr 2).toNat + 88 at hW
      omega
  have hShEq := hAppFr.readU64_outside hVSpan (off := PvOff.totalShares) (by decide) (fun x hx hw => by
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
  exact ⟨uB2, hCpiRun, hShEq.trans hTot1, hB2B3, hHdr0,
    Percolator.Verify.TypedVaultQueueNiWithdrawCfg.applyWithdraw_cpi hApply⟩

#print axioms belowSlot3_readU64
#print axioms applyWithdraw_frame
#print axioms withdraw_pre_cpi_post

end Percolator.Verify.TypedVaultQueueNiWithdrawAux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueNiWithdrawAux."
