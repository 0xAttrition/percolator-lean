import Percolator.Verify.TypedRewardDbOp3Exec

/-!
Account-level frame corollaries and receipt-binding preservation (`receipt3`) for `op3`
(`settleEpoch`).
-/
namespace Percolator.Verify.TypedRewardDbOp3Frame

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbOp3Exec

theorem op3_cfg_frozen {a e : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits L c 3 e e))
    (act : L.activeEpoch? = some e) (i : Nat) (hi : i < 344) :
    byteArrayRead (dbData d L.cfgKey) i = byteArrayRead (dbData c L.cfgKey) i := by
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
  apply fr.byte
  intro hw
  rcases hw with ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, hC⟩ | ⟨h1, _⟩ | ⟨_, h1⟩
  · exact h1 hOwn
  · exact hNeV.1 h1
  · exact hNeV.2 h1
  · rcases hC with ⟨h1, _⟩ | ⟨_, a1⟩ | ⟨h1, _⟩
    · exact (by decide : (3 : UInt8) ≠ 1) h1
    · omega
    · exact (by decide : (3 : UInt8) ≠ 4) h1
  · exact hNeE h1
  · exact (by decide : ¬ ((3 : UInt8) = 2 ∨ (3 : UInt8) = 4)) h1

theorem op3_ep_frozen {a e : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits L c 3 e e))
    (act : L.activeEpoch? = some e) (i : Nat) (hi : i ≠ 4 ∧ (i < 72 ∨ 80 ≤ i)) :
    byteArrayRead (dbData d e) i = byteArrayRead (dbData c e) i := by
  have hAct := inv.epochs.active e act
  have hNeV := inv.accounting.binding.not_vault hAct.1
  have hNeC : e ≠ L.cfgKey := by
    rintro rfl
    have h1 := inv.epochs.cfgMagic
    have h2 := hAct.2.1
    rw [show RewOff.magic = EpochOff.magic from rfl] at h1
    rw [h1] at h2
    exact (by decide : MAGIC_REWARD ≠ MAGIC_EPOCH) h2
  apply fr.byte
  intro hw
  rcases hw with ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩ | ⟨_, hE⟩ | ⟨_, h1⟩
  · exact h1 hAct.1
  · exact hNeV.1 h1
  · exact hNeV.2 h1
  · exact hNeC h1
  · rcases hE with h1 | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
    · exact (by decide : (3 : UInt8) ≠ 1) h1
    · exact (by decide : (3 : UInt8) ≠ 2) h1
    · rcases h2 with h4 | ⟨a1, a2⟩
      · exact hi.1 h4
      · omega
    · exact (by decide : (3 : UInt8) ≠ 4) h1
  · exact (by decide : ¬ ((3 : UInt8) = 2 ∨ (3 : UInt8) = 4)) h1

theorem op3_vault_frozen {a e : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits L c 3 e e))
    (act : L.activeEpoch? = some e) {k : Pubkey} (hk : k = L.quoteVaultKey ∨ k = L.targetEscrowKey)
    (i : Nat) (hi : i < 64 ∨ 72 ≤ i) :
    byteArrayRead (dbData d k) i = byteArrayRead (dbData c k) i := by
  have hNeC := inv.accounting.binding.not_vault inv.accounting.binding.cfgOwner
  have hNeE := inv.accounting.binding.not_vault (inv.epochs.active e act).1
  apply fr.byte
  intro hw
  rcases hw with ⟨_, h1, h2⟩ | ⟨_, _, a1, a2⟩ | ⟨_, _, a1, a2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1⟩
  · rcases hk with rfl | rfl
    · exact h1 rfl
    · exact h2 rfl
  · omega
  · omega
  · rcases hk with rfl | rfl
    · exact hNeC.1 h1.symm
    · exact hNeC.2 h1.symm
  · rcases hk with rfl | rfl
    · exact hNeE.1 h1.symm
    · exact hNeE.2 h1.symm
  · exact (by decide : ¬ ((3 : UInt8) = 2 ∨ (3 : UInt8) = 4)) h1

theorem op3_other_same {a e k : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits L c 3 e e))
    (hOwn : dbOwner c k = L.progId) (hNeC : k ≠ L.cfgKey) (hNeE : k ≠ e) :
    dbData d k = dbData c k := by
  have hNeV := inv.accounting.binding.not_vault hOwn
  apply fr.same
  intro i hw
  rcases hw with ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1⟩
  · exact h1 hOwn
  · exact hNeV.1 h1
  · exact hNeV.2 h1
  · exact hNeC h1
  · exact hNeE h1
  · exact (by decide : ¬ ((3 : UInt8) = 2 ∨ (3 : UInt8) = 4)) h1

/-- Pure receipt preservation for `op3`. -/
theorem receipt3 {a e : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits L c 3 e e))
    (act : L.activeEpoch? = some e) :
    ∀ k x j, RewardReceiptBound (L.settle e) d k x j ↔ RewardReceiptBound L c k x j := by
  intro k x j
  by_cases hkc : k = L.cfgKey
  · subst k
    have hMg : dbWord d L.cfgKey 0 = dbWord c L.cfgKey 0 :=
      byteArrayReadU64_eq_of_bytes fun i hi => op3_cfg_frozen inv fr act (0 + i) (by omega)
    have hC1 : (dbWord c L.cfgKey BidOff.magic).toUInt32 ≠ MAGIC_BID := by
      rw [show BidOff.magic = RewOff.magic from rfl, inv.epochs.cfgMagic]
      decide
    have hD1 : (dbWord d L.cfgKey BidOff.magic).toUInt32 ≠ MAGIC_BID := by
      rw [show BidOff.magic = 0 from rfl, hMg, show (0 : UInt64) = RewOff.magic from rfl,
        inv.epochs.cfgMagic]
      decide
    exact ⟨fun h => False.elim (hD1 h.2.1), fun h => False.elim (hC1 h.2.1)⟩
  · by_cases hke : k = e
    · subst k
      have hAct := inv.epochs.active e act
      have hC1 : (dbWord c e BidOff.magic).toUInt32 ≠ MAGIC_BID := by
        rw [show BidOff.magic = EpochOff.magic from rfl, hAct.2.1]
        decide
      have hD1 : (dbWord d e BidOff.magic).toUInt32 ≠ MAGIC_BID := by
        have hEq4 : byteArrayReadU32 (dbData d e) 0 = byteArrayReadU32 (dbData c e) 0 :=
          byteArrayReadU32_eq_of_bytes fun i hi => op3_ep_frozen inv fr act (0 + i)
            ⟨by omega, Or.inl (by omega)⟩
        have h32 (db : AccountDb) : (dbWord db e BidOff.magic).toUInt32 =
            byteArrayReadU32 (dbData db e) 0 := by
          unfold dbWord byteArrayReadU64
          have shift (v : UInt64) : (v <<< 32).toUInt32 = 0 := by
            apply UInt32.toBitVec_inj.mp
            simp [UInt64.toBitVec_toUInt32]
          rw [UInt64.toUInt32_or, UInt32.toUInt32_toUInt64, shift, UInt32.or_zero]
          rfl
        rw [h32 d, hEq4, ← h32 c, show BidOff.magic = EpochOff.magic from rfl, hAct.2.1]
        decide
      exact ⟨fun h => False.elim (hD1 h.2.1), fun h => False.elim (hC1 h.2.1)⟩
    · unfold RewardReceiptBound
      rw [fr.owner]
      by_cases ho : dbOwner c k = L.progId
      · have hEq := op3_other_same inv fr ho hkc hke
        simp only [RewardDbLayout.settle, dbPubkey, dbWord, hEq]
      · simp [ho, RewardDbLayout.settle]

end Percolator.Verify.TypedRewardDbOp3Frame

#print axioms Percolator.Verify.TypedRewardDbOp3Frame.receipt3
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbOp3Frame."
