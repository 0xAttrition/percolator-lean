import Percolator.Verify.TypedRewardDbOp2Obs

/-!
Account-level frame corollaries and receipt-binding preservation (`receipt2`) for `op2`
(`submitBid`).
-/
namespace Percolator.Verify.TypedRewardDbOp2Frame

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbOp2Obs

theorem op2_r_ne_magic {L : RewardDbLayout} {c d : AccountDb} {e r k : Pubkey}
    (obs : D2 L c d e r) (hm : magic c k ≠ 0) (hb : magic c k ≠ MAGIC_BID) : r ≠ k := by
  rintro rfl
  rcases obs.1 with h0 | hB
  · exact hm h0
  · exact hb hB.2.1

theorem op2_cfg_same {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits L c 2 e r)) (obs : D2 L c d e r)
    (act : L.activeEpoch? = some e) :
    dbData d L.cfgKey = dbData c L.cfgKey := by
  have hOwn := inv.accounting.binding.cfgOwner
  have hNeV := inv.accounting.binding.not_vault hOwn
  have hAct := inv.epochs.active e act
  have hNeE : L.cfgKey ≠ e := by
    rintro rfl
    have h1 := inv.epochs.cfgMagic
    have h2 := hAct.2.1
    rw [show RewOff.magic = EpochOff.magic from rfl] at h1
    rw [h1] at h2
    exact (by decide : MAGIC_REWARD ≠ MAGIC_EPOCH) h2
  have hNeR : r ≠ L.cfgKey :=
    op2_r_ne_magic obs (by
      change (dbWord c L.cfgKey RewOff.magic).toUInt32 ≠ 0
      rw [inv.epochs.cfgMagic]
      decide) (by
      change (dbWord c L.cfgKey RewOff.magic).toUInt32 ≠ MAGIC_BID
      rw [inv.epochs.cfgMagic]
      decide)
  apply fr.same
  intro i hw
  rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, hC⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact h1 hOwn
  · exact (by decide : ¬ ((2 : UInt8) = 3 ∨ (2 : UInt8) = 4)) h1
  · exact hNeV.2 h1
  · rcases hC with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (by decide : (2 : UInt8) ≠ 1) h1
    · exact (by decide : (2 : UInt8) ≠ 3) h1
    · exact (by decide : (2 : UInt8) ≠ 4) h1
  · exact hNeE h1
  · exact hNeR h1.symm

theorem op2_quote_same {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits L c 2 e r)) (obs : D2 L c d e r)
    (act : L.activeEpoch? = some e) :
    dbData d L.quoteVaultKey = dbData c L.quoteVaultKey := by
  have hNeC := (inv.accounting.binding.not_vault inv.accounting.binding.cfgOwner).1
  have hNeE := (inv.accounting.binding.not_vault (inv.epochs.active e act).1).1
  have hOwnR : dbOwner c r = L.progId := (fr.owner r).symm.trans obs.2.1.1
  have hNeR := (inv.accounting.binding.not_vault hOwnR).1
  apply fr.same
  intro i hw
  rcases hw with ⟨_, h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact h1 rfl
  · exact (by decide : ¬ ((2 : UInt8) = 3 ∨ (2 : UInt8) = 4)) h1
  · exact inv.custody.distinct h1
  · exact hNeC h1.symm
  · exact hNeE h1.symm
  · exact hNeR h1.symm

theorem op2_target_frozen {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits L c 2 e r)) (obs : D2 L c d e r)
    (act : L.activeEpoch? = some e) (i : Nat) (hi : i < 64 ∨ 72 ≤ i) :
    byteArrayRead (dbData d L.targetEscrowKey) i = byteArrayRead (dbData c L.targetEscrowKey) i := by
  have hNeC := (inv.accounting.binding.not_vault inv.accounting.binding.cfgOwner).2
  have hNeE := (inv.accounting.binding.not_vault (inv.epochs.active e act).1).2
  have hOwnR : dbOwner c r = L.progId := (fr.owner r).symm.trans obs.2.1.1
  have hNeR := (inv.accounting.binding.not_vault hOwnR).2
  apply fr.byte
  intro hw
  rcases hw with ⟨_, _, h1⟩ | ⟨h1, _⟩ | ⟨_, _, a1, a2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact h1 rfl
  · exact (by decide : ¬ ((2 : UInt8) = 3 ∨ (2 : UInt8) = 4)) h1
  · omega
  · exact hNeC h1.symm
  · exact hNeE h1.symm
  · exact hNeR h1.symm

theorem op2_ep_frozen {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits L c 2 e r)) (obs : D2 L c d e r)
    (act : L.activeEpoch? = some e) (i : Nat) (hi : i < 64 ∨ 72 ≤ i) :
    byteArrayRead (dbData d e) i = byteArrayRead (dbData c e) i := by
  have hAct := inv.epochs.active e act
  have hNeV := inv.accounting.binding.not_vault hAct.1
  have hNeR : r ≠ e :=
    op2_r_ne_magic obs (by
      change (dbWord c e EpochOff.magic).toUInt32 ≠ 0
      rw [hAct.2.1]
      decide) (by
      change (dbWord c e EpochOff.magic).toUInt32 ≠ MAGIC_BID
      rw [hAct.2.1]
      decide)
  apply fr.byte
  intro hw
  rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, hC⟩ | ⟨_, hE⟩ | ⟨h1, _⟩
  · exact h1 hAct.1
  · exact (by decide : ¬ ((2 : UInt8) = 3 ∨ (2 : UInt8) = 4)) h1
  · exact hNeV.2 h1
  · rcases hC with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (by decide : (2 : UInt8) ≠ 1) h1
    · exact (by decide : (2 : UInt8) ≠ 3) h1
    · exact (by decide : (2 : UInt8) ≠ 4) h1
  · rcases hE with h1 | ⟨_, a1, a2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (by decide : (2 : UInt8) ≠ 1) h1
    · omega
    · exact (by decide : (2 : UInt8) ≠ 3) h1
    · exact (by decide : (2 : UInt8) ≠ 4) h1
  · exact hNeR h1.symm

theorem op2_other_same {a e r k : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits L c 2 e r))
    (hOwn : dbOwner c k = L.progId) (hNeE : k ≠ e) (hNeR : k ≠ r) :
    dbData d k = dbData c k := by
  have hNeV := inv.accounting.binding.not_vault hOwn
  apply fr.same
  intro i hw
  rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, hC⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact h1 hOwn
  · exact (by decide : ¬ ((2 : UInt8) = 3 ∨ (2 : UInt8) = 4)) h1
  · exact hNeV.2 h1
  · rcases hC with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (by decide : (2 : UInt8) ≠ 1) h1
    · exact (by decide : (2 : UInt8) ≠ 3) h1
    · exact (by decide : (2 : UInt8) ≠ 4) h1
  · exact hNeE h1
  · exact hNeR h1

/-- Pure receipt preservation for `op2` on every account other than `r`. -/
theorem receipt2 {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits L c 2 e r)) (obs : D2 L c d e r)
    (act : L.activeEpoch? = some e) :
    ∀ k x j, k ≠ r → (RewardReceiptBound (L.bid r) d k x j ↔ RewardReceiptBound L c k x j) := by
  intro k x j hkr
  by_cases hke : k = e
  · subst k
    have hAct := inv.epochs.active e act
    have hMg : dbWord d e 0 = dbWord c e 0 :=
      byteArrayReadU64_eq_of_bytes fun i hi => op2_ep_frozen inv fr obs act (0 + i)
        (Or.inl (by omega))
    have hC1 : (dbWord c e BidOff.magic).toUInt32 ≠ MAGIC_BID := by
      rw [show BidOff.magic = EpochOff.magic from rfl, hAct.2.1]
      decide
    have hD1 : (dbWord d e BidOff.magic).toUInt32 ≠ MAGIC_BID := by
      rw [show BidOff.magic = 0 from rfl, hMg, show (0 : UInt64) = EpochOff.magic from rfl, hAct.2.1]
      decide
    exact ⟨fun h => False.elim (hD1 h.2.1), fun h => False.elim (hC1 h.2.1)⟩
  · unfold RewardReceiptBound
    rw [fr.owner]
    by_cases ho : dbOwner c k = L.progId
    · have hEq := op2_other_same inv fr ho hke hkr
      simp only [RewardDbLayout.bid, dbPubkey, dbWord, hEq]
    · simp [ho, RewardDbLayout.bid]

theorem op2_r_not_settled {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (obs : D2 L c d e r) (act : L.activeEpoch? = some e) :
    ∀ p ∈ L.settledEpochs, r ≠ p.1 ∧ r ∉ p.2 := by
  intro p hp
  have hSp := inv.epochs.settled p hp
  have hNe1 : r ≠ p.1 := op2_r_ne_magic obs (by
    change (dbWord c p.1 EpochOff.magic).toUInt32 ≠ 0
    rw [hSp.2.1]
    decide) (by
    change (dbWord c p.1 EpochOff.magic).toUInt32 ≠ MAGIC_BID
    rw [hSp.2.1]
    decide)
  refine ⟨hNe1, fun hrm => ?_⟩
  have hBs := ((inv.receipts.settled p hp).2 r).mp hrm
  have hNe0 : magic c r ≠ 0 := by
    change (dbWord c r BidOff.magic).toUInt32 ≠ 0
    rw [hBs.2.1]
    decide
  rcases obs.1 with h0 | hBa
  · exact hNe0 h0
  · have hEqE : p.1 = e := ((recUniq hBa).mp hBs).1
    exact (inv.epochs.active e act).2.2.2.2.1 (hEqE ▸ List.mem_map_of_mem hp)

theorem op2_settled_same {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits L c 2 e r)) (obs : D2 L c d e r)
    (act : L.activeEpoch? = some e) :
    ∀ p ∈ L.settledEpochs, dbData d p.1 = dbData c p.1 ∧ ∀ k ∈ p.2, dbData d k = dbData c k := by
  intro p hp
  have hNeE : p.1 ≠ e := fun hEq =>
    (inv.epochs.active e act).2.2.2.2.1 (hEq ▸ List.mem_map_of_mem hp)
  have hRNS := op2_r_not_settled inv obs act p hp
  refine ⟨op2_other_same inv fr (inv.epochs.settled p hp).1 hNeE hRNS.1.symm, ?_⟩
  intro k hk
  have hOwnK := ((inv.receipts.settled p hp).2 k).mp hk |>.1
  have hke : k ≠ e := by
    intro hEq
    subst hEq
    have h1 := (inv.epochs.active k act).2.1
    have h2 := ((inv.receipts.settled p hp).2 k).mp hk |>.2.1
    rw [show BidOff.magic = EpochOff.magic from rfl, h1] at h2
    exact (by decide : MAGIC_EPOCH ≠ MAGIC_BID) h2
  exact op2_other_same inv fr hOwnK hke (fun hEq => hRNS.2 (hEq ▸ hk))

theorem op2_tgt_pk {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits L c 2 e r)) (obs : D2 L c d e r)
    (act : L.activeEpoch? = some e) (off : UInt64) (hf : off.toNat + 32 ≤ 64) :
    dbPubkey d L.targetEscrowKey off = dbPubkey c L.targetEscrowKey off := by
  have w (m : UInt64) (hm : m.toNat + 8 ≤ 64) :
      dbWord d L.targetEscrowKey m = dbWord c L.targetEscrowKey m :=
    byteArrayReadU64_eq_of_bytes fun i hi =>
      op2_target_frozen inv fr obs act (m.toNat + i) (Or.inl (by omega))
  have h8 : (off + 8).toNat = off.toNat + 8 :=
    u64_add_toNat_noWrap (show off.toNat + 8 < 2 ^ 64 from by omega)
  have h16 : (off + 16).toNat = off.toNat + 16 :=
    u64_add_toNat_noWrap (show off.toNat + 16 < 2 ^ 64 from by omega)
  have h24 : (off + 24).toNat = off.toNat + 24 :=
    u64_add_toNat_noWrap (show off.toNat + 24 < 2 ^ 64 from by omega)
  unfold dbPubkey
  rw [w off (by omega), w (off + 8) (by omega), w (off + 16) (by omega), w (off + 24) (by omega)]

theorem op2_tgt_u32 {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits L c 2 e r)) (obs : D2 L c d e r)
    (act : L.activeEpoch? = some e) (off : Nat) (hf : 72 ≤ off) :
    byteArrayReadU32 (dbData d L.targetEscrowKey) off =
      byteArrayReadU32 (dbData c L.targetEscrowKey) off :=
  byteArrayReadU32_eq_of_bytes fun i hi =>
    op2_target_frozen inv fr obs act (off + i) (Or.inr (by omega))

end Percolator.Verify.TypedRewardDbOp2Frame

#print axioms Percolator.Verify.TypedRewardDbOp2Frame.receipt2
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbOp2Frame."
