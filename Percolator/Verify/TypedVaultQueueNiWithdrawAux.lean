import Percolator.Verify.TypedVaultQueueNiSteps
import LeanSVM.Verify.Hygiene

/-!
# Slot geometry and pre-CPI frame helpers for `PercolatorVault.dispatch` Op 3

Provides fast, non-unfolding `TxSlotBundle` geometry lemmas for 11-slot
`WithdrawVault` executions: every pre-CPI write (stack, slot 0 vault, slot 1
receipt, slot 2 owner) lies strictly below `b.slotPtr 3`, leaving `vaultPfl`
(slot 5) and `ix` byte-for-byte identical to serialized input.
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
    have hM := accOffsetNat_mono (accs := b.specs) (by omega : j.val ≤ 3) (by omega)
    omega
  have hD := slotDisjoint (b := b) (i := j) (j := 3) (fun eq => by
    have := congrArg Fin.val eq
    omega) (hNd j) (hNd 3)
  change (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + 10240 ≤ (b.slotPtr 3).toNat ∨
    (b.slotPtr 3).toNat + 88 + (b.acct 3).data.size + 10240 ≤ (b.slotPtr j.val).toNat at hD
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
  have hM := accOffsetNat_mono (accs := b.specs) hj (by omega)
  omega

/-- A `MemStackOr b.sPre u (BelowSlot3 b)` frame preserves every byte at or
above `b.slotPtr 3`. -/
theorem belowSlot3_mem_ge {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (b : TxSlotBundle c metas sg ix progId 11)
    (hNd : ∀ i, b.nonDup i = true) {u : SvmState}
    (hFr : MemStackOr b.sPre u (BelowSlot3 b)) {x : Ptr}
    (hGe : (b.slotPtr 3).toNat ≤ x.toNat) : u.mem x = b.sPre.mem x := by
  have hLo3 : ACC_MEM_LO.toNat ≤ (b.slotPtr 3).toNat := (b.slot_info (hNd 3)).1
  have hStk : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  apply hFr x
  rintro (hS | hB)
  · omega
  · unfold BelowSlot3 at hB
    omega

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
  have hHi : (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + 10240 < 2 ^ 64 :=
    (b.slot_info (hNd j)).2.1
  have hDP : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
  have hAdd : (b.dataPtr j.val + off).toNat = (b.dataPtr j.val).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  unfold inSpan at hx
  rw [hAdd, hDP] at hx
  unfold BelowSlot3
  omega

/-- Any slot `j < 3` prefix span `[slotPtr j, slotPtr j + w)` with
`w ≤ 88 + data.size` lies in `BelowSlot3 b`. -/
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
  have hLo : ACC_MEM_LO.toNat ≤ (b.slotPtr i.val).toNat := (b.slot_info (hNd i)).1
  have hHi : (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + 10240 < 2 ^ 64 :=
    (b.slot_info (hNd i)).2.1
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

/-- Zero-payout `hwB2` branch preserves `vault.totalShares` and stays in `BelowSlot3`. -/
theorem withdraw_zero_payout_post {vaultProgId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : Percolator.Verify.TypedVaultWithdrawExists.Accs}
    {b : TxSlotBundle c metas sg ix vaultProgId 11}
    {aligned uB1 post : SvmState} {burn cur mk nm : UInt64}
    (hNd : ∀ i, b.nonDup i = true) (ev : a.vault = b.slotPtr 0)
    (er : a.receipt = b.slotPtr 1) (eo : a.owner = b.slotPtr 2)
    (hSz0 : (b.acct 0).data.size = PvOff.size.toNat)
    (hSz1 : (b.acct 1).data.size = PvRecOff.size.toNat)
    (hVSpan : SpanValid (b.dataPtr 0) PvOff.size)
    (hAlB3 : MemStackOr b.sPre aligned (BelowSlot3 b))
    (hB1Fr : MemStackOr aligned uB1 (fun x =>
      inSpan (a.vault.dataPtr + PvOff.totalShares) 8 x ∨
      inSpan (a.receipt.dataPtr + PvRecOff.cumShareSlots) 16 x))
    (hRoom : 8 ≤ uB1.stackSp.toNat) (hHi : uB1.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hB2Run : Percolator.Verify.TypedVaultWithdrawExists.hwB2 a burn cur 0 mk nm uB1 = .ok () post)
    (hTot1 : uB1.readU64 (a.vault.dataPtr + PvOff.totalShares) =
      (serializeTxWithCpi c metas sg ix vaultProgId hCpi).readU64 (b.dataPtr 0 + PvOff.totalShares) -
        burn) :
    post.readU64 (b.dataPtr 0 + PvOff.totalShares) =
      (serializeTxWithCpi c metas sg ix vaultProgId hCpi).readU64 (b.dataPtr 0 + PvOff.totalShares) -
        burn ∧ MemStackOr b.sPre post (BelowSlot3 b) := by
  have hLo1 : ACC_MEM_LO.toNat ≤ (b.slotPtr 1).toNat := (b.slot_info (hNd 1)).1
  have hHi1 : (b.slotPtr 1).toNat + 88 + (b.acct 1).data.size + 10240 < 2 ^ 64 :=
    (b.slot_info (hNd 1)).2.1
  have hLo2 : ACC_MEM_LO.toNat ≤ (b.slotPtr 2).toNat := (b.slot_info (hNd 2)).1
  have hHi2 : (b.slotPtr 2).toNat + 88 + (b.acct 2).data.size + 10240 < 2 ^ 64 :=
    (b.slot_info (hNd 2)).2.1
  have hStkHi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hD12 := slotDisjoint (b := b) (i := 1) (j := 2) (by decide) (hNd 1) (hNd 2)
  change (b.slotPtr 1).toNat + 88 + (b.acct 1).data.size + 10240 ≤ (b.slotPtr 2).toNat ∨
    (b.slotPtr 2).toNat + 88 + (b.acct 2).data.size + 10240 ≤ (b.slotPtr 1).toNat at hD12
  rw [hSz1] at hD12 hHi1
  change (b.slotPtr 1).toNat + 88 + 152 + 10240 ≤ (b.slotPtr 2).toNat ∨
    (b.slotPtr 2).toNat + 88 + (b.acct 2).data.size + 10240 ≤ (b.slotPtr 1).toNat at hD12
  change (b.slotPtr 1).toNat + 88 + 152 + 10240 < 2 ^ 64 at hHi1
  have hRODisj : spansDisjoint a.receipt 240 a.owner 88 := by
    rw [er, eo]
    unfold spansDisjoint
    change (b.slotPtr 1).toNat + 240 ≤ (b.slotPtr 2).toNat ∨
      (b.slotPtr 2).toNat + 88 ≤ (b.slotPtr 1).toNat
    omega
  unfold Percolator.Verify.TypedVaultWithdrawExists.hwB2 at hB2Run
  obtain ⟨_, uB2, hApply, hCpiRun⟩ := (bind_ok_iff ..).mp hB2Run
  obtain rfl := vault_withdraw_zero_cpi_state hCpiRun
  have hRSp : SpanValid a.receipt 240 := by
    rw [er]
    exact ⟨by omega, by change (b.slotPtr 1).toNat + 240 < 2 ^ 64
                        omega⟩
  have hOSp : SpanValid a.owner 88 := by
    rw [eo]
    exact ⟨by omega, by change (b.slotPtr 2).toNat + 88 < 2 ^ 64
                        omega⟩
  have hAppFr := applyWithdraw_frame hRSp hOSp hRODisj hRoom hHi hApply
  have hB2B3 : MemStackOr b.sPre post (BelowSlot3 b) := by
    have hB1' : MemStackOr aligned uB1 (BelowSlot3 b) :=
      hB1Fr.weaken (fun x h => by
        rcases h with hW0 | hW1
        · rw [ev] at hW0
          exact data_belowSlot3 b hNd (j := 0) (by decide) (by rw [hSz0]
                                                               decide) hW0
        · rw [er] at hW1
          exact data_belowSlot3 b hNd (j := 1) (by decide) (by rw [hSz1]
                                                               decide) hW1)
    have hApp' : MemStackOr uB1 post (BelowSlot3 b) :=
      hAppFr.weaken (fun x h => by
        rcases h with hR | hO
        · rw [er] at hR
          exact slot_prefix_belowSlot3 b hNd (j := 1) (by decide) (by rw [hSz1]
                                                                      decide) hR
        · rw [eo] at hO
          exact slot_prefix_belowSlot3 b hNd (j := 2) (by decide) (by change 88 ≤ 88 + _
                                                                      omega) hO)
    exact ((hAlB3.trans_union hB1').weaken (fun _ h => h.elim id id) |>.trans_union hApp').weaken
      (fun _ h => h.elim id id)
  have hD01 := slotDisjoint (b := b) (i := 0) (j := 1) (by decide) (hNd 0) (hNd 1)
  have hD02 := slotDisjoint (b := b) (i := 0) (j := 2) (by decide) (hNd 0) (hNd 2)
  change (b.slotPtr 0).toNat + 88 + (b.acct 0).data.size + 10240 ≤ (b.slotPtr 1).toNat ∨
    (b.slotPtr 1).toNat + 88 + (b.acct 1).data.size + 10240 ≤ (b.slotPtr 0).toNat at hD01
  change (b.slotPtr 0).toNat + 88 + (b.acct 0).data.size + 10240 ≤ (b.slotPtr 2).toNat ∨
    (b.slotPtr 2).toNat + 88 + (b.acct 2).data.size + 10240 ≤ (b.slotPtr 0).toNat at hD02
  rw [hSz0, hSz1] at hD01
  rw [hSz0] at hD02
  change (b.slotPtr 0).toNat + 88 + 304 + 10240 ≤ (b.slotPtr 1).toNat ∨
    (b.slotPtr 1).toNat + 88 + 152 + 10240 ≤ (b.slotPtr 0).toNat at hD01
  change (b.slotPtr 0).toNat + 88 + 304 + 10240 ≤ (b.slotPtr 2).toNat ∨
    (b.slotPtr 2).toNat + 88 + (b.acct 2).data.size + 10240 ≤ (b.slotPtr 0).toNat at hD02
  have hHi0 : (b.slotPtr 0).toNat + 88 + (b.acct 0).data.size + 10240 < 2 ^ 64 :=
    (b.slot_info (hNd 0)).2.1
  have hDP0 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
  have hF0 := hVSpan.field_noWrap (by decide : PvOff.totalShares.toNat + 8 ≤ PvOff.size.toNat)
  have hShEq := hAppFr.readU64_outside hVSpan (off := PvOff.totalShares) (by decide) (fun x hx hw => by
    rw [er, eo] at hw
    unfold inSpan at hx
    rw [hF0.1, hDP0] at hx
    change (b.slotPtr 0).toNat + 88 + 152 ≤ x.toNat ∧
      x.toNat < (b.slotPtr 0).toNat + 88 + 152 + 8 at hx
    rcases hw with hW1 | hW2
    · unfold inSpan at hW1
      change (b.slotPtr 1).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr 1).toNat + 240 at hW1
      omega
    · unfold inSpan at hW2
      change (b.slotPtr 2).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr 2).toNat + 88 at hW2
      omega)
  rw [ev] at hTot1
  exact ⟨hShEq.trans hTot1, hB2B3⟩

#print axioms belowSlot3_readU64
#print axioms applyWithdraw_frame
#print axioms withdraw_zero_payout_post

end Percolator.Verify.TypedVaultQueueNiWithdrawAux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueNiWithdrawAux."
