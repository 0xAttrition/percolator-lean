import Percolator.Verify.TypedRewardDbOp4Acc

/-!
Pure invariant reconstruction for `op4` (`claimQuote`), closing
`CompleteRewardDbInv a (cut L e b f p q) d` with zero assumed premises.
-/
namespace Percolator.Verify.TypedRewardDbOp4Pres

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbOp4Exec
open Percolator.Verify.TypedRewardDbOp4Frame
open Percolator.Verify.TypedRewardDbOp4Acc

/-- `op4` (`claimQuote`) preserves `CompleteRewardDbInv` with zero assumed premises. -/
theorem op4 {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb} {t : RewardDbTxn}
    {b f : Rows} {p q : List Pubkey}
    (h : Run a L c d t 4) (sp : Split L e r b f p q) (ep : AtKey t 1 e) (rc : AtKey t 2 r) :
    CompleteRewardDbInv a (cut L e b f p q) d := by
  have inv := h.1
  obtain ⟨u, ok, eq⟩ := h.2.2.2.2.2
  obtain ⟨fr, obs⟩ := mask4_and_obs4 h sp ep rc ok eq
  have hMgR := obs.1
  have hRowMem := op4_row_mem sp
  have hRecR := op4_rc_bound inv sp
  have hFstEq := cut_fst_eq L e r b f p q sp
  have hRowNd := (inv.receipts.settled _ hRowMem).1
  have hVPk {k : Pubkey} (hk : k = L.quoteVaultKey ∨ k = L.targetEscrowKey) (off : UInt64)
      (hf : off.toNat + 32 ≤ 64) : dbPubkey d k off = dbPubkey c k off := by
    have w (m : UInt64) (hm : m.toNat + 8 ≤ 64) : dbWord d k m = dbWord c k m :=
      byteArrayReadU64_eq_of_bytes fun i hi =>
        op4_vault_frozen inv fr sp hk (m.toNat + i) (Or.inl (by omega))
    have h8 : (off + 8).toNat = off.toNat + 8 := by
      have : (8 : UInt64).toNat = 8 := rfl
      rw [u64_add_toNat_noWrap (by omega), this]
    have h16 : (off + 16).toNat = off.toNat + 16 := by
      have : (16 : UInt64).toNat = 16 := rfl
      rw [u64_add_toNat_noWrap (by omega), this]
    have h24 : (off + 24).toNat = off.toNat + 24 := by
      have : (24 : UInt64).toNat = 24 := rfl
      rw [u64_add_toNat_noWrap (by omega), this]
    unfold dbPubkey
    rw [w off (by omega), w (off + 8) (by omega), w (off + 16) (by omega), w (off + 24) (by omega)]
  have hVU32 {k : Pubkey} (hk : k = L.quoteVaultKey ∨ k = L.targetEscrowKey) (off : Nat)
      (hf : 72 ≤ off) : byteArrayReadU32 (dbData d k) off = byteArrayReadU32 (dbData c k) off :=
    byteArrayReadU32_eq_of_bytes fun i hi =>
      op4_vault_frozen inv fr sp hk (off + i) (Or.inr (by omega))
  have hEpWord (off : UInt64) (hf : off.toNat + 8 ≤ 96) : dbWord d e off = dbWord c e off :=
    byteArrayReadU64_eq_of_bytes fun i hi => op4_ep_frozen inv fr sp (off.toNat + i) (by omega)
  have hAcc : RewardDbInv (cut L e b f p q) d := op4_accounting inv fr sp obs
  have hRec : RewardReceiptExact (cut L e b f p q) d := by
    have hR := receipt4 inv fr sp hMgR
    have hRowSett (row : Pubkey × List Pubkey) (hm : row ∈ b ++ f) :
        row.2.Nodup ∧ ∀ k, k ∈ row.2 ↔
          RewardReceiptBound (cut L e b f p q) d k row.1 (dbWord d row.1 EpochOff.epochId) := by
      have hMem := op4_row_in_old sp row hm
      have hId : dbWord d row.1 EpochOff.epochId = dbWord c row.1 EpochOff.epochId := by
        unfold dbWord
        rw [(op4_other_row_same inv fr sp row hm).1]
      refine ⟨(inv.receipts.settled row hMem).1, fun k => ?_⟩
      rw [hR, hId, ← (inv.receipts.settled row hMem).2 k]
      exact ⟨fun hk => ⟨fun hEq => op4_no_e_bf inv sp row hm
        ((recUniq hRecR).mp (hEq ▸ ((inv.receipts.settled row hMem).2 k).mp hk)).1, hk⟩,
        fun hk => hk.2⟩
    refine ⟨?_, ?_, inv.receipts.inactive, ?_, ?_, ?_⟩
    · intro aEp hAct k
      have hId : dbWord d aEp EpochOff.epochId = dbWord c aEp EpochOff.epochId := by
        unfold dbWord
        rw [(op4_act_ep_same inv fr sp hAct).1]
      rw [hR, hId, ← inv.receipts.active aEp hAct k]
      have hNeE : aEp ≠ e := fun hEq =>
        (inv.epochs.active aEp hAct).2.2.2.2.1 (hEq ▸ List.mem_map_of_mem hRowMem)
      exact ⟨fun hk => ⟨fun hEq => hNeE
        ((recUniq hRecR).mp (hEq ▸ (inv.receipts.active aEp hAct k).mp hk)).1, hk⟩,
        fun hk => hk.2⟩
    · intro aEp hAct k j hB
      exact inv.receipts.activeComplete aEp hAct k j ((hR k aEp j).mp hB).2
    · intro row hrow
      rcases List.mem_append.mp hrow with h1 | h2
      · exact hRowSett row (List.mem_append_left f h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · refine ⟨nodup_drop_mid hRowNd, fun k => ?_⟩
          rw [hR, hEpWord EpochOff.epochId (by decide), ← (inv.receipts.settled _ hRowMem).2 k]
          constructor
          · intro hk
            refine ⟨mem_split_ne_r hRowNd hk, ?_⟩
            rcases List.mem_append.mp hk with h1 | h2
            · exact List.mem_append_left _ h1
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
          · rintro ⟨hNe, hk⟩
            rcases List.mem_append.mp hk with h1 | h2
            · exact List.mem_append_left _ h1
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact False.elim (hNe rfl)
              · exact List.mem_append_right _ h3
        · exact hRowSett row (List.mem_append_right b h3)
    · intro row hrow k j hB
      obtain ⟨hNe, hBOld⟩ := (hR k row.1 j).mp hB
      rcases List.mem_append.mp hrow with h1 | h2
      · exact inv.receipts.settledComplete row (op4_row_in_old sp row (List.mem_append_left _ h1)) k j hBOld
      · rcases List.mem_cons.mp h2 with rfl | h3
        · have hk := inv.receipts.settledComplete _ hRowMem k j hBOld
          rcases List.mem_append.mp hk with h1 | h2
          · exact List.mem_append_left _ h1
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact False.elim (hNe rfl)
            · exact List.mem_append_right _ h3
        · exact inv.receipts.settledComplete row (op4_row_in_old sp row (List.mem_append_right _ h3)) k j hBOld
    · intro ep' hNotA hNotS k j hB
      rw [hFstEq] at hNotS
      exact inv.receipts.untracked ep' hNotA hNotS k j ((hR k ep' j).mp hB).2
  have hEps : RewardEpochBinding (cut L e b f p q) d := by
    have hRowEp (row : Pubkey × List Pubkey) (hm : row ∈ b ++ f) :
        dbOwner d row.1 = L.progId ∧ (dbWord d row.1 EpochOff.magic).toUInt32 = MAGIC_EPOCH ∧
        dbPubkey d row.1 EpochOff.cfg = L.cfgKey ∧ dbByte d row.1 EpochOff.settled ≠ 0 := by
      have hSp := inv.epochs.settled row (op4_row_in_old sp row hm)
      have hEq := (op4_other_row_same inv fr sp row hm).1
      refine ⟨(fr.owner _).trans hSp.1, ?_, ?_, ?_⟩
      · unfold dbWord
        rw [hEq]
        exact hSp.2.1
      · unfold dbPubkey dbWord
        rw [hEq]
        exact hSp.2.2.1
      · unfold dbByte
        rw [hEq]
        exact hSp.2.2.2
    refine ⟨?_, ?_, ?_, hFstEq.symm ▸ inv.epochs.settledDistinct⟩
    · change (dbWord d L.cfgKey RewOff.magic).toUInt32 = MAGIC_REWARD
      have hMg : dbWord d L.cfgKey RewOff.magic = dbWord c L.cfgKey RewOff.magic :=
        byteArrayReadU64_eq_of_bytes fun i hi => op4_cfg_frozen inv fr sp (0 + i) (Or.inl (by omega))
      rw [hMg]
      exact inv.epochs.cfgMagic
    · intro aEp hAct
      have hA := inv.epochs.active aEp hAct
      have hEq := (op4_act_ep_same inv fr sp hAct).1
      refine ⟨(fr.owner _).trans hA.1, ?_, ?_, ?_, hFstEq.symm ▸ hA.2.2.2.2.1,
        (op4_cfg_pk inv fr sp RewOff.activeEpochAcc (by decide)).trans hA.2.2.2.2.2⟩
      · unfold dbWord
        rw [hEq]
        exact hA.2.1
      · unfold dbPubkey dbWord
        rw [hEq]
        exact hA.2.2.1
      · unfold dbByte
        rw [hEq]
        exact hA.2.2.2.1
    · intro row hrow
      rcases List.mem_append.mp hrow with h1 | h2
      · exact hRowEp row (List.mem_append_left f h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · have hSp := inv.epochs.settled _ hRowMem
          refine ⟨(fr.owner _).trans hSp.1, ?_, ?_, ?_⟩
          · rw [hEpWord EpochOff.magic (by decide)]
            exact hSp.2.1
          · unfold dbPubkey
            rw [hEpWord EpochOff.cfg (by decide), hEpWord (EpochOff.cfg + 8) (by decide),
              hEpWord (EpochOff.cfg + 16) (by decide), hEpWord (EpochOff.cfg + 24) (by decide)]
            exact hSp.2.2.1
          · change byteArrayRead (dbData d e) EpochOff.settled.toNat ≠ 0
            rw [op4_ep_frozen inv fr sp EpochOff.settled.toNat (by decide)]
            exact hSp.2.2.2
        · exact hRowEp row (List.mem_append_right b h3)
  refine ⟨hAcc, hRec, hEps, ?_, inv.custody.offCurve,
    (hVPk (Or.inl rfl) 32 (by decide)).trans inv.custody.quoteAuthority,
    (hVPk (Or.inr rfl) 32 (by decide)).trans inv.custody.targetAuthority,
    (hVU32 (Or.inl rfl) 72 (by decide)).trans inv.custody.quoteDelegate,
    (hVU32 (Or.inr rfl) 72 (by decide)).trans inv.custody.targetDelegate,
    (hVU32 (Or.inl rfl) 129 (by decide)).trans inv.custody.quoteCloseAuthority,
    (hVU32 (Or.inr rfl) 129 (by decide)).trans inv.custody.targetCloseAuthority,
    ?_, ?_, inv.custody.distinct,
    (hVPk (Or.inl rfl) 0 (by decide)).trans
      (inv.custody.quoteMint.trans (op4_cfg_pk inv fr sp RewOff.quoteMint (by decide)).symm),
    (hVPk (Or.inr rfl) 0 (by decide)).trans
      (inv.custody.targetMint.trans (op4_cfg_pk inv fr sp RewOff.targetMint (by decide)).symm),
    (fr.owner _).trans
      (inv.custody.targetProgram.trans (op4_cfg_pk inv fr sp RewOff.targetTokProg (by decide)).symm)⟩
  · have hB : dbByte d L.cfgKey RewOff.pdaBump = dbByte c L.cfgKey RewOff.pdaBump :=
      op4_cfg_frozen inv fr sp RewOff.pdaBump.toNat (Or.inl (by decide))
    exact (congrArg (fun b => pdaDerive (pda3SeedsBytes TAG_REW_AUTH L.cfgKey b)
      (pubkeyToBytes L.progId)) hB).trans inv.custody.derived
  · change byteArrayRead (dbData d L.quoteVaultKey) 108 = 1
    rw [op4_vault_frozen inv fr sp (Or.inl rfl) 108 (Or.inr (by decide))]
    exact inv.custody.quoteInitialized
  · change byteArrayRead (dbData d L.targetEscrowKey) 108 = 1
    rw [op4_vault_frozen inv fr sp (Or.inr rfl) 108 (Or.inr (by decide))]
    exact inv.custody.targetInitialized

end Percolator.Verify.TypedRewardDbOp4Pres

#print axioms Percolator.Verify.TypedRewardDbOp4Pres.op4
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbOp4Pres."
