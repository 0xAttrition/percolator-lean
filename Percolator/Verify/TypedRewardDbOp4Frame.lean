import Percolator.Verify.TypedRewardDbOp4Exec

/-!
Account-level frame corollaries and receipt-binding characterization (`receipt4`) for `op4`
(`claimQuote`).
-/
namespace Percolator.Verify.TypedRewardDbOp4Frame

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbOp4Exec

theorem op4_row_mem {L : RewardDbLayout} {e r : Pubkey} {b f : Rows} {p q : List Pubkey}
    (sp : Split L e r b f p q) : (e, p ++ r :: q) ∈ L.settledEpochs := by
  rw [sp]
  exact List.mem_append_right _ (List.mem_cons_self ..)

theorem op4_rc_bound {a e r : Pubkey} {L : RewardDbLayout} {c : AccountDb}
    {b f : Rows} {p q : List Pubkey}
    (inv : CompleteRewardDbInv a L c) (sp : Split L e r b f p q) :
    RewardReceiptBound L c r e (dbWord c e EpochOff.epochId) :=
  ((inv.receipts.settled _ (op4_row_mem sp)).2 r).mp (List.mem_append_right _ (List.mem_cons_self ..))

theorem cut_fst_eq (L : RewardDbLayout) (e r : Pubkey) (b f : Rows) (p q : List Pubkey)
    (sp : Split L e r b f p q) :
    (cut L e b f p q).settledEpochs.map Prod.fst = L.settledEpochs.map Prod.fst := by
  simp [cut, sp]

theorem cut_receipts_sublist (L : RewardDbLayout) (e r : Pubkey) (b f : Rows)
    (p q : List Pubkey) (sp : Split L e r b f p q) :
    (cut L e b f p q).receipts.Sublist L.receipts := by
  unfold RewardDbLayout.receipts cut
  rw [sp]
  simp only [List.flatMap_append, List.flatMap_cons]
  refine List.Sublist.append_left (List.Sublist.append_left ?_ _) _
  exact List.Sublist.append_right
    (List.Sublist.append_left (List.sublist_cons_self r q) p) _

theorem mem_split_ne_r {r k : Pubkey} {p q : List Pubkey} (nd : (p ++ r :: q).Nodup)
    (hk : k ∈ p ++ q) : k ≠ r := by
  intro hEq
  subst hEq
  rw [List.nodup_append] at nd
  rcases List.mem_append.mp hk with h1 | h2
  · exact nd.2.2 k h1 k (List.mem_cons_self ..) rfl
  · exact (List.nodup_cons.mp nd.2.1).1 h2

theorem nodup_drop_mid {r : Pubkey} {p q : List Pubkey} (nd : (p ++ r :: q).Nodup) :
    (p ++ q).Nodup :=
  nd.sublist (List.Sublist.append_left (List.sublist_cons_self r q) p)

theorem op4_cfg_frozen {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    {b f : Rows} {p q : List Pubkey}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits L c 4 e r))
    (sp : Split L e r b f p q) (i : Nat) (hi : i < 368 ∨ 384 ≤ i) :
    byteArrayRead (dbData d L.cfgKey) i = byteArrayRead (dbData c L.cfgKey) i := by
  have hOwn := inv.accounting.binding.cfgOwner
  have hNeV := inv.accounting.binding.not_vault hOwn
  have hSet := inv.epochs.settled _ (op4_row_mem sp)
  have hRec := op4_rc_bound inv sp
  have hNeE : L.cfgKey ≠ e := by
    intro hEq
    have h1 := inv.epochs.cfgMagic
    have h2 := hSet.2.1
    rw [← hEq, show EpochOff.magic = RewOff.magic from rfl, h1] at h2
    exact (by decide : MAGIC_REWARD ≠ MAGIC_EPOCH) h2
  have hNeR : L.cfgKey ≠ r := by
    intro hEq
    have h1 := inv.epochs.cfgMagic
    have h2 := hRec.2.1
    rw [← hEq, show BidOff.magic = RewOff.magic from rfl, h1] at h2
    exact (by decide : MAGIC_REWARD ≠ MAGIC_BID) h2
  apply fr.byte
  intro hw
  rcases hw with ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, hC⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact h1 hOwn
  · exact hNeV.1 h1
  · exact hNeV.2 h1
  · rcases hC with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, a1, a2⟩
    · exact (by decide : (4 : UInt8) ≠ 1) h1
    · exact (by decide : (4 : UInt8) ≠ 3) h1
    · omega
  · exact hNeE h1
  · exact hNeR h1

theorem op4_ep_frozen {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    {b f : Rows} {p q : List Pubkey}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits L c 4 e r))
    (sp : Split L e r b f p q) (i : Nat) (hi : i < 96) :
    byteArrayRead (dbData d e) i = byteArrayRead (dbData c e) i := by
  have hSet := inv.epochs.settled _ (op4_row_mem sp)
  have hRec := op4_rc_bound inv sp
  have hNeV := inv.accounting.binding.not_vault hSet.1
  have hNeC : e ≠ L.cfgKey := by
    intro hEq
    have h1 := inv.epochs.cfgMagic
    have h2 := hSet.2.1
    rw [hEq, show EpochOff.magic = RewOff.magic from rfl, h1] at h2
    exact (by decide : MAGIC_REWARD ≠ MAGIC_EPOCH) h2
  have hNeR : e ≠ r := by
    intro hEq
    have h1 := hSet.2.1
    have h2 := hRec.2.1
    rw [← hEq, show BidOff.magic = EpochOff.magic from rfl, h1] at h2
    exact (by decide : MAGIC_EPOCH ≠ MAGIC_BID) h2
  apply fr.byte
  intro hw
  rcases hw with ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩ | ⟨_, hE⟩ | ⟨h1, _⟩
  · exact h1 hSet.1
  · exact hNeV.1 h1
  · exact hNeV.2 h1
  · exact hNeC h1
  · rcases hE with h1 | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, a1⟩
    · exact (by decide : (4 : UInt8) ≠ 1) h1
    · exact (by decide : (4 : UInt8) ≠ 2) h1
    · exact (by decide : (4 : UInt8) ≠ 3) h1
    · omega
  · exact hNeR h1

theorem op4_vault_frozen {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    {b f : Rows} {p q : List Pubkey}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits L c 4 e r))
    (sp : Split L e r b f p q) {k : Pubkey} (hk : k = L.quoteVaultKey ∨ k = L.targetEscrowKey)
    (i : Nat) (hi : i < 64 ∨ 72 ≤ i) :
    byteArrayRead (dbData d k) i = byteArrayRead (dbData c k) i := by
  have hNeC := inv.accounting.binding.not_vault inv.accounting.binding.cfgOwner
  have hNeE := inv.accounting.binding.not_vault (inv.epochs.settled _ (op4_row_mem sp)).1
  have hNeR := inv.accounting.binding.not_vault (op4_rc_bound inv sp).1
  apply fr.byte
  intro hw
  rcases hw with ⟨_, h1, h2⟩ | ⟨_, _, a1, a2⟩ | ⟨_, _, a1, a2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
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
  · rcases hk with rfl | rfl
    · exact hNeR.1 h1.symm
    · exact hNeR.2 h1.symm

theorem op4_other_same {a e r k : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits L c 4 e r))
    (hOwn : dbOwner c k = L.progId) (hNeC : k ≠ L.cfgKey) (hNeE : k ≠ e) (hNeR : k ≠ r) :
    dbData d k = dbData c k := by
  have hNeV := inv.accounting.binding.not_vault hOwn
  apply fr.same
  intro i hw
  rcases hw with ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact h1 hOwn
  · exact hNeV.1 h1
  · exact hNeV.2 h1
  · exact hNeC h1
  · exact hNeE h1
  · exact hNeR h1

theorem op4_cfg_pk {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    {b f : Rows} {p q : List Pubkey}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits L c 4 e r))
    (sp : Split L e r b f p q) (off : UInt64) (hf : off.toNat + 32 ≤ 368) :
    dbPubkey d L.cfgKey off = dbPubkey c L.cfgKey off :=
  frozenPubkey fr (fun i hi hw => by
    have hEq := op4_cfg_frozen inv fr sp (off.toNat + i) (Or.inl (by omega))
    have _ := hEq
    have hOwn := inv.accounting.binding.cfgOwner
    have hNeV := inv.accounting.binding.not_vault hOwn
    have hSet := inv.epochs.settled _ (op4_row_mem sp)
    have hRec := op4_rc_bound inv sp
    rcases hw with ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, hC⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1 hOwn
    · exact hNeV.1 h1
    · exact hNeV.2 h1
    · rcases hC with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, a1, _⟩
      · exact (by decide : (4 : UInt8) ≠ 1) h1
      · exact (by decide : (4 : UInt8) ≠ 3) h1
      · omega
    · have h1m := inv.epochs.cfgMagic
      have h2m := hSet.2.1
      rw [← h1, show EpochOff.magic = RewOff.magic from rfl, h1m] at h2m
      exact (by decide : MAGIC_REWARD ≠ MAGIC_EPOCH) h2m
    · have h1m := inv.epochs.cfgMagic
      have h2m := hRec.2.1
      rw [← h1, show BidOff.magic = RewOff.magic from rfl, h1m] at h2m
      exact (by decide : MAGIC_REWARD ≠ MAGIC_BID) h2m) (by omega)

/-- Pure receipt characterization for `op4`: `r` is closed, every other key is unchanged. -/
theorem receipt4 {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    {b f : Rows} {p q : List Pubkey}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits L c 4 e r))
    (sp : Split L e r b f p q) (hMgR : magic d r = MAGIC_CLOSED) :
    ∀ k x j, RewardReceiptBound (cut L e b f p q) d k x j ↔
      k ≠ r ∧ RewardReceiptBound L c k x j := by
  intro k x j
  by_cases hkr : k = r
  · subst hkr
    have hNot : (dbWord d k BidOff.magic).toUInt32 ≠ MAGIC_BID := by
      change magic d k ≠ MAGIC_BID
      rw [hMgR]
      decide
    exact ⟨fun h => False.elim (hNot h.2.1), fun h => False.elim (h.1 rfl)⟩
  · by_cases hkc : k = L.cfgKey
    · subst hkc
      have hMg : dbWord d L.cfgKey 0 = dbWord c L.cfgKey 0 :=
        byteArrayReadU64_eq_of_bytes fun i hi =>
          op4_cfg_frozen inv fr sp (0 + i) (Or.inl (by omega))
      have hC1 : (dbWord c L.cfgKey BidOff.magic).toUInt32 ≠ MAGIC_BID := by
        rw [show BidOff.magic = RewOff.magic from rfl, inv.epochs.cfgMagic]
        decide
      have hD1 : (dbWord d L.cfgKey BidOff.magic).toUInt32 ≠ MAGIC_BID := by
        rw [show BidOff.magic = 0 from rfl, hMg, show (0 : UInt64) = RewOff.magic from rfl,
          inv.epochs.cfgMagic]
        decide
      exact ⟨fun h => False.elim (hD1 h.2.1), fun h => False.elim (hC1 h.2.2.1)⟩
    · by_cases hke : k = e
      · subst k
        have hSet := inv.epochs.settled _ (op4_row_mem sp)
        have hMg : dbWord d e 0 = dbWord c e 0 :=
          byteArrayReadU64_eq_of_bytes fun i hi => op4_ep_frozen inv fr sp (0 + i) (by omega)
        have hC1 : (dbWord c e BidOff.magic).toUInt32 ≠ MAGIC_BID := by
          rw [show BidOff.magic = EpochOff.magic from rfl, hSet.2.1]
          decide
        have hD1 : (dbWord d e BidOff.magic).toUInt32 ≠ MAGIC_BID := by
          rw [show BidOff.magic = 0 from rfl, hMg, show (0 : UInt64) = EpochOff.magic from rfl,
            hSet.2.1]
          decide
        exact ⟨fun h => False.elim (hD1 h.2.1), fun h => False.elim (hC1 h.2.2.1)⟩
      · unfold RewardReceiptBound
        rw [fr.owner]
        by_cases ho : dbOwner c k = L.progId
        · have hEq := op4_other_same inv fr ho hkc hke hkr
          simp only [cut, dbPubkey, dbWord, hEq, hkr, ne_eq, not_false_eq_true, true_and]
        · simp [ho, cut]

end Percolator.Verify.TypedRewardDbOp4Frame

#print axioms Percolator.Verify.TypedRewardDbOp4Frame.receipt4
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbOp4Frame."
