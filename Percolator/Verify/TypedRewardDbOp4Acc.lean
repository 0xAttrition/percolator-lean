import Percolator.Verify.TypedRewardDbOp4Frame

/-!
Account-sameness lemmas and `RewardDbInv` reconstruction (`op4_accounting`) for `op4`
(`claimQuote`).
-/
namespace Percolator.Verify.TypedRewardDbOp4Acc

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbOp4Frame

theorem op4_no_e_bf {a e r : Pubkey} {L : RewardDbLayout} {c : AccountDb}
    {b f : Rows} {p q : List Pubkey}
    (inv : CompleteRewardDbInv a L c) (sp : Split L e r b f p q) :
    ∀ row ∈ b ++ f, row.1 ≠ e := by
  have hDist := inv.epochs.settledDistinct
  rw [sp, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hDist
  intro row hrow hEq
  rcases List.mem_append.mp hrow with hb | hf
  · exact hDist.2.2 row.1 (List.mem_map_of_mem hb) e (List.mem_cons_self ..) hEq
  · have hm : row.1 ∈ f.map Prod.fst := List.mem_map_of_mem hf
    rw [hEq] at hm
    exact hDist.2.1.1 hm

theorem op4_row_in_old {L : RewardDbLayout} {e r : Pubkey} {b f : Rows} {p q : List Pubkey}
    (sp : Split L e r b f p q) (row : Pubkey × List Pubkey) (hm : row ∈ b ++ f) :
    row ∈ L.settledEpochs := by
  rw [sp]
  rcases List.mem_append.mp hm with h1 | h2
  · exact List.mem_append_left _ h1
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)

theorem op4_rc_same {a e r k : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    {b f : Rows} {p q : List Pubkey}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits L c 4 e r))
    (sp : Split L e r b f p q) (hNeR : k ≠ r) (hB : ∃ x j, RewardReceiptBound L c k x j) :
    dbData d k = dbData c k := by
  obtain ⟨x, j, hBk⟩ := hB
  have hNeC : k ≠ L.cfgKey := by
    intro hEq
    have h1 := inv.epochs.cfgMagic
    have h2 := hBk.2.1
    rw [hEq, show BidOff.magic = RewOff.magic from rfl, h1] at h2
    exact (by decide : MAGIC_REWARD ≠ MAGIC_BID) h2
  have hNeE : k ≠ e := by
    intro hEq
    have h1 := (inv.epochs.settled _ (op4_row_mem sp)).2.1
    have h2 := hBk.2.1
    rw [hEq, show BidOff.magic = EpochOff.magic from rfl, h1] at h2
    exact (by decide : MAGIC_EPOCH ≠ MAGIC_BID) h2
  exact op4_other_same inv fr hBk.1 hNeC hNeE hNeR

theorem op4_act_ep_same {a e r aEp : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    {b f : Rows} {p q : List Pubkey}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits L c 4 e r))
    (sp : Split L e r b f p q) (hAct : L.activeEpoch? = some aEp) :
    dbData d aEp = dbData c aEp ∧ ∀ k ∈ L.activeReceipts, dbData d k = dbData c k := by
  have hA := inv.epochs.active aEp hAct
  have hRecR := op4_rc_bound inv sp
  have hNeE : aEp ≠ e := fun hEq => hA.2.2.2.2.1 (hEq ▸ List.mem_map_of_mem (op4_row_mem sp))
  have hNeC : aEp ≠ L.cfgKey := by
    intro hEq
    have h1 := inv.epochs.cfgMagic
    have h2 := hA.2.1
    rw [hEq, show EpochOff.magic = RewOff.magic from rfl, h1] at h2
    exact (by decide : MAGIC_REWARD ≠ MAGIC_EPOCH) h2
  have hNeR : aEp ≠ r := by
    intro hEq
    have h1 := hA.2.1
    have h2 := hRecR.2.1
    rw [← hEq, show BidOff.magic = EpochOff.magic from rfl, h1] at h2
    exact (by decide : MAGIC_EPOCH ≠ MAGIC_BID) h2
  refine ⟨op4_other_same inv fr hA.1 hNeC hNeE hNeR, fun k hk => ?_⟩
  have hBk := (inv.receipts.active aEp hAct k).mp hk
  have hNeKR : k ≠ r := fun hEq => hNeE ((recUniq hRecR).mp (hEq ▸ hBk)).1
  exact op4_rc_same inv fr sp hNeKR ⟨aEp, _, hBk⟩

theorem op4_other_row_same {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    {b f : Rows} {p q : List Pubkey}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits L c 4 e r))
    (sp : Split L e r b f p q) (row : Pubkey × List Pubkey) (hm : row ∈ b ++ f) :
    dbData d row.1 = dbData c row.1 ∧ ∀ k ∈ row.2, dbData d k = dbData c k := by
  have hMem := op4_row_in_old sp row hm
  have hSp := inv.epochs.settled row hMem
  have hRecR := op4_rc_bound inv sp
  have hNeE := op4_no_e_bf inv sp row hm
  have hNeC : row.1 ≠ L.cfgKey := by
    intro hEq
    have h1 := inv.epochs.cfgMagic
    have h2 := hSp.2.1
    rw [hEq, show EpochOff.magic = RewOff.magic from rfl, h1] at h2
    exact (by decide : MAGIC_REWARD ≠ MAGIC_EPOCH) h2
  have hNeR : row.1 ≠ r := by
    intro hEq
    have h1 := hSp.2.1
    have h2 := hRecR.2.1
    rw [← hEq, show BidOff.magic = EpochOff.magic from rfl, h1] at h2
    exact (by decide : MAGIC_EPOCH ≠ MAGIC_BID) h2
  refine ⟨op4_other_same inv fr hSp.1 hNeC hNeE hNeR, fun k hk => ?_⟩
  have hBk := ((inv.receipts.settled row hMem).2 k).mp hk
  have hNeKR : k ≠ r := fun hEq => hNeE ((recUniq hRecR).mp (hEq ▸ hBk)).1
  exact op4_rc_same inv fr sp hNeKR ⟨row.1, _, hBk⟩

theorem op4_accounting {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    {b f : Rows} {p q : List Pubkey}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits L c 4 e r))
    (sp : Split L e r b f p q) (obs : D4 L c d e r) :
    RewardDbInv (cut L e b f p q) d := by
  have ⟨_, hCbD, hCqD, hPendD, hRollD, hQvD, hEscD⟩ := obs
  have hRowMem := op4_row_mem sp
  have hFstEq := cut_fst_eq L e r b f p q sp
  have hEpWord (off : UInt64) (hf : off.toNat + 8 ≤ 96) : dbWord d e off = dbWord c e off :=
    byteArrayReadU64_eq_of_bytes fun i hi => op4_ep_frozen inv fr sp (off.toNat + i) (by omega)
  have hActQEq : A L d = A L c := congrArg UInt64.toNat
    (byteArrayReadU64_eq_of_bytes fun i hi =>
      op4_cfg_frozen inv fr sp (RewOff.activeQuote.toNat + i)
        (Or.inl (by
          change 360 + i < 368
          omega)))
  have hOtherEpEq (row : Pubkey × List Pubkey) (hm : row ∈ b ++ f) :
      dbEpoch d row.1 row.2 = dbEpoch c row.1 row.2 := by
    obtain ⟨h1, h2⟩ := op4_other_row_same inv fr sp row hm
    unfold dbEpoch
    simp only [dbWord, h1]
    congr 1
    exact List.map_congr_left fun k hk => by rw [h2 k hk]
  have hOldRowInv := (inv.accounting.epochs _ hRowMem).1
  have hRowNd := (inv.receipts.settled _ hRowMem).1
  have hSplitU : (dbEpoch c e (p ++ r :: q)).unclaimed =
      p.map (amt c) ++ amt c r :: q.map (amt c) := by
    simp [dbEpoch]
  have hChg := charge hOldRowInv (p.map (amt c)) (q.map (amt c)) (amt c r) hSplitU
  have hMidEq : dbEpoch d e (p ++ q) =
      (dbEpoch c e (p ++ r :: q)).close (amt c r) (p.map (amt c) ++ q.map (amt c)) := by
    have hMap : (p ++ q).map (amt d) = p.map (amt c) ++ q.map (amt c) := by
      rw [← List.map_append]
      exact List.map_congr_left fun k hk => by
        have hNeKR := mem_split_ne_r hRowNd hk
        have hInOld : k ∈ p ++ r :: q := by
          rcases List.mem_append.mp hk with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
        have hBk := ((inv.receipts.settled _ hRowMem).2 k).mp hInOld
        unfold amt N dbWord
        rw [op4_rc_same inv fr sp hNeKR ⟨e, _, hBk⟩]
    have hCqEq : (dbEpoch d e (p ++ q)).claimedQuote =
        ((dbEpoch c e (p ++ r :: q)).close (amt c r) (p.map (amt c) ++ q.map (amt c))).claimedQuote := by
      rw [hChg.2]
      exact hCqD
    have hCbEq : (dbEpoch d e (p ++ q)).claimedBids =
        (dbEpoch c e (p ++ r :: q)).claimedBids + amt c r := hCbD
    cases hd : dbEpoch d e (p ++ q)
    have hQp : (dbEpoch d e (p ++ q)).quotePot = (dbEpoch c e (p ++ r :: q)).quotePot :=
      congrArg UInt64.toNat (hEpWord EpochOff.quotePot (by decide))
    have hTb : (dbEpoch d e (p ++ q)).totalBids = (dbEpoch c e (p ++ r :: q)).totalBids :=
      congrArg UInt64.toNat (hEpWord EpochOff.totalBids (by decide))
    have hVb : (dbEpoch d e (p ++ q)).virtBids = (dbEpoch c e (p ++ r :: q)).virtBids :=
      congrArg UInt64.toNat (hEpWord EpochOff.virtBids (by decide))
    have hPd : (dbEpoch d e (p ++ q)).quotePaid = (dbEpoch c e (p ++ r :: q)).quotePaid :=
      congrArg UInt64.toNat (hEpWord EpochOff.quotePaid (by decide))
    have hUn : (dbEpoch d e (p ++ q)).unclaimed = p.map (amt c) ++ q.map (amt c) := hMap
    rw [hd] at hQp hTb hVb hPd hCbEq hCqEq hUn
    unfold Epoch.close at hCqEq ⊢
    dsimp only at hCqEq ⊢
    congr
  have hMidInv : (dbEpoch d e (p ++ q)).Inv := by
    rw [hMidEq]
    exact Epoch.close_inv hOldRowInv (p.map (amt c)) (q.map (amt c)) (amt c r) hSplitU
  have hBind : RewardDbBinding (cut L e b f p q) d := by
    refine ⟨inv.accounting.binding.notToken, inv.accounting.binding.notToken2022,
      (fr.owner _).trans inv.accounting.binding.cfgOwner,
      (fr.owner _).trans inv.accounting.binding.quoteOwner, ?_, ?_, ?_, ?_,
      (op4_cfg_pk inv fr sp RewOff.quoteVault (by decide)).trans inv.accounting.binding.quoteKey,
      (op4_cfg_pk inv fr sp RewOff.targetEscrow (by decide)).trans inv.accounting.binding.targetKey⟩
    · rw [fr.owner]
      exact inv.accounting.binding.targetOwner
    · intro aEp hAct
      exact (fr.owner _).trans (inv.accounting.binding.activeOwner aEp hAct)
    · intro row hrow
      rcases List.mem_append.mp hrow with h1 | h2
      · exact (fr.owner _).trans
          (inv.accounting.binding.settledOwner row (op4_row_in_old sp row (List.mem_append_left _ h1)))
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact (fr.owner _).trans (inv.accounting.binding.settledOwner (e, p ++ r :: q) hRowMem)
        · exact (fr.owner _).trans
            (inv.accounting.binding.settledOwner row (op4_row_in_old sp row (List.mem_append_right _ h3)))
    · intro k hk
      exact (fr.owner _).trans
        (inv.accounting.binding.receiptOwner k ((cut_receipts_sublist L e r b f p q sp).subset hk))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun hN => inv.accounting.inactiveReceipts hN, hBind⟩
  · change A L d + R L d + P L d ≤ bal d L.quoteVaultKey
    have hOldQ : A L c + R L c + P L c ≤ bal c L.quoteVaultKey := inv.accounting.quoteBacking
    omega
  · intro aEp hAct
    obtain ⟨hE1, _⟩ := op4_act_ep_same inv fr sp hAct
    have hTb : (dbWord d aEp EpochOff.totalBids).toNat = (dbWord c aEp EpochOff.totalBids).toNat := by
      unfold dbWord
      rw [hE1]
    have hOldT := inv.accounting.targetBacking aEp hAct
    change (dbWord d aEp EpochOff.totalBids).toNat ≤ bal d L.targetEscrowKey
    change (dbWord c aEp EpochOff.totalBids).toNat ≤ bal c L.targetEscrowKey at hOldT
    omega
  · intro aEp hAct
    have hFl : dbByte d aEp EpochOff.settled = dbByte c aEp EpochOff.settled := by
      unfold dbByte
      rw [(op4_act_ep_same inv fr sp hAct).1]
    rw [hFl]
    exact inv.accounting.activeOpen aEp hAct
  · intro aEp hAct
    obtain ⟨hE1, hE2⟩ := op4_act_ep_same inv fr sp hAct
    have hEq : dbEpoch d aEp L.activeReceipts = dbEpoch c aEp L.activeReceipts := by
      unfold dbEpoch
      simp only [dbWord, hE1]
      congr 1
      exact List.map_congr_left fun k hk => by rw [hE2 k hk]
    have hOld := inv.accounting.activeAccounting aEp hAct
    dsimp only [cut]
    rw [hEq]
    exact ⟨hOld.1.trans hActQEq.symm, hOld.2⟩
  · intro hN
    exact UInt64.toNat_inj.mp (hActQEq.trans (congrArg UInt64.toNat (inv.accounting.inactive hN)))
  · intro row hrow
    rcases List.mem_append.mp hrow with h1 | h2
    · have hm := List.mem_append_left f h1
      rw [hOtherEpEq row hm]
      have hFl : dbByte d row.1 EpochOff.settled = dbByte c row.1 EpochOff.settled := by
        unfold dbByte
        rw [(op4_other_row_same inv fr sp row hm).1]
      rw [hFl]
      exact inv.accounting.epochs row (op4_row_in_old sp row hm)
    · rcases List.mem_cons.mp h2 with rfl | h3
      · refine ⟨hMidInv, ?_⟩
        have hFl : dbByte d e EpochOff.settled = dbByte c e EpochOff.settled :=
          op4_ep_frozen inv fr sp EpochOff.settled.toNat (by decide)
        rw [hFl]
        exact (inv.accounting.epochs _ hRowMem).2
      · have hm := List.mem_append_right b h3
        rw [hOtherEpEq row hm]
        have hFl : dbByte d row.1 EpochOff.settled = dbByte c row.1 EpochOff.settled := by
          unfold dbByte
          rw [(op4_other_row_same inv fr sp row hm).1]
        rw [hFl]
        exact inv.accounting.epochs row (op4_row_in_old sp row hm)
  · change (cut L e b f p q).liability d ≤ P L d
    have hMapEq (xs : Rows) (hSub : ∀ row ∈ xs, row ∈ b ++ f) :
        (xs.map (Epoch.remaining ∘ fun row => dbEpoch d row.1 row.2)).sum =
        (xs.map (Epoch.remaining ∘ fun row => dbEpoch c row.1 row.2)).sum := by
      apply congrArg List.sum
      exact List.map_congr_left fun row hrow => by
        dsimp only [Function.comp_apply]
        rw [hOtherEpEq row (hSub row hrow)]
    have hLiabD : (cut L e b f p q).liability d + (E c e).payout (amt c r) + dust (E c e) (amt c r) =
        L.liability c := by
      unfold RewardDbLayout.liability RewardDbLayout.epochs cut
      rw [sp]
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.map_map]
      rw [hMapEq b (fun _ hm => List.mem_append_left _ hm),
        hMapEq f (fun _ hm => List.mem_append_right _ hm), hMidEq]
      have hC : ((dbEpoch c e (p ++ r :: q)).close (amt c r)
            (List.map (amt c) p ++ List.map (amt c) q)).remaining +
          (E c e).payout (amt c r) + dust (E c e) (amt c r) =
          (dbEpoch c e (p ++ r :: q)).remaining := hChg.1
      change (List.map (Epoch.remaining ∘ fun row => dbEpoch c row.1 row.2) b).sum +
        (((dbEpoch c e (p ++ r :: q)).close (amt c r)
            (List.map (amt c) p ++ List.map (amt c) q)).remaining +
          (List.map (Epoch.remaining ∘ fun row => dbEpoch c row.1 row.2) f).sum) +
        (E c e).payout (amt c r) + dust (E c e) (amt c r) =
        (List.map (Epoch.remaining ∘ fun row => dbEpoch c row.1 row.2) b).sum +
        ((dbEpoch c e (p ++ r :: q)).remaining +
          (List.map (Epoch.remaining ∘ fun row => dbEpoch c row.1 row.2) f).sum)
      omega
    have hOldP : L.liability c ≤ P L c := inv.accounting.pendingBacking
    omega
  · change (L.activeEpoch?.toList ++ (cut L e b f p q).settledEpochs.map Prod.fst).Nodup
    rw [hFstEq]
    exact inv.accounting.epochDistinct
  · exact inv.accounting.receiptDistinct.sublist (cut_receipts_sublist L e r b f p q sp)

end Percolator.Verify.TypedRewardDbOp4Acc

#print axioms Percolator.Verify.TypedRewardDbOp4Acc.op4_accounting
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbOp4Acc."
