import Percolator.Verify.TypedRewardDbOp3Frame

/-!
Pure invariant reconstruction for `op3` (`settleEpoch`), closing
`CompleteRewardDbInv a (L.settle e) d` with zero assumed premises.
-/
namespace Percolator.Verify.TypedRewardDbOp3Pres

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbOp3Exec
open Percolator.Verify.TypedRewardDbOp3Frame

/-- `op3` (`settleEpoch`) preserves `CompleteRewardDbInv` with zero assumed premises. -/
theorem op3 {a e : Pubkey} {L : RewardDbLayout} {c d : AccountDb} {t : RewardDbTxn}
    (h : Run a L c d t 3) (act : L.activeEpoch? = some e) (ep : AtKey t 1 e) :
    CompleteRewardDbInv a (L.settle e) d := by
  have inv := h.1
  obtain ⟨u, ok, eq⟩ := h.2.2.2.2.2
  obtain ⟨fr, obs⟩ := mask3_and_obs3 h act ep ok eq
  have ⟨hSettD, hQpD, hActD, hRollD, hPendD, hQMono⟩ := obs
  have hCfgPk (off : UInt64) (hf : off.toNat + 32 ≤ 344) :
      dbPubkey d L.cfgKey off = dbPubkey c L.cfgKey off := by
    have w (m : UInt64) (hm : m.toNat + 8 ≤ 344) : dbWord d L.cfgKey m = dbWord c L.cfgKey m :=
      byteArrayReadU64_eq_of_bytes fun i hi => op3_cfg_frozen inv fr act (m.toNat + i) (by omega)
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
  have hVPk {k : Pubkey} (hk : k = L.quoteVaultKey ∨ k = L.targetEscrowKey) (off : UInt64)
      (hf : off.toNat + 32 ≤ 64) : dbPubkey d k off = dbPubkey c k off := by
    have w (m : UInt64) (hm : m.toNat + 8 ≤ 64) : dbWord d k m = dbWord c k m :=
      byteArrayReadU64_eq_of_bytes fun i hi =>
        op3_vault_frozen inv fr act hk (m.toNat + i) (Or.inl (by omega))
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
      op3_vault_frozen inv fr act hk (off + i) (Or.inr (by omega))
  have hEpWord (off : UInt64) (hf : (8 ≤ off.toNat ∧ off.toNat + 8 ≤ 72) ∨ 80 ≤ off.toNat) :
      dbWord d e off = dbWord c e off :=
    byteArrayReadU64_eq_of_bytes fun i hi =>
      op3_ep_frozen inv fr act (off.toNat + i) (by
        rcases hf with ⟨a1, a2⟩ | a1
        · exact ⟨by omega, Or.inl (by omega)⟩
        · exact ⟨by omega, Or.inr (by omega)⟩)
  have hRcSame (k : Pubkey) (hB : ∃ x j, RewardReceiptBound L c k x j) : dbData d k = dbData c k := by
    obtain ⟨x, j, hBk⟩ := hB
    have hNeC : k ≠ L.cfgKey := by
      rintro rfl
      have h1 := inv.epochs.cfgMagic
      have h2 := hBk.2.1
      rw [show BidOff.magic = RewOff.magic from rfl, h1] at h2
      exact (by decide : MAGIC_REWARD ≠ MAGIC_BID) h2
    have hNeE : k ≠ e := by
      intro hEq
      subst hEq
      have h1 := (inv.epochs.active k act).2.1
      have h2 := hBk.2.1
      rw [show BidOff.magic = EpochOff.magic from rfl, h1] at h2
      exact (by decide : MAGIC_EPOCH ≠ MAGIC_BID) h2
    exact op3_other_same inv fr hBk.1 hNeC hNeE
  have hActRcSame : ∀ k ∈ L.activeReceipts, dbData d k = dbData c k := fun k hk =>
    hRcSame k ⟨e, _, (inv.receipts.active e act k).mp hk⟩
  have hHeadEq : dbEpoch d e L.activeReceipts =
      { dbEpoch c e L.activeReceipts with
        quotePaid := epochQuotePaidNat (E c e).quotePot (E c e).totalBids (E c e).virtBids } := by
    unfold dbEpoch
    have hQp : (dbWord d e EpochOff.quotePaid).toNat =
        epochQuotePaidNat (E c e).quotePot (E c e).totalBids (E c e).virtBids := hQpD
    rw [hEpWord EpochOff.quotePot (Or.inl (by decide)),
      hEpWord EpochOff.totalBids (Or.inl (by decide)),
      hEpWord EpochOff.virtBids (Or.inl (by decide)),
      hEpWord EpochOff.claimedBids (Or.inr (by decide)),
      hEpWord EpochOff.claimedQuote (Or.inr (by decide)), hQp]
    congr 1
    exact List.map_congr_left fun k hk => by
      unfold dbWord
      rw [hActRcSame k hk]
  have hSetSame : ∀ p ∈ L.settledEpochs, dbData d p.1 = dbData c p.1 ∧
      ∀ k ∈ p.2, dbData d k = dbData c k := by
    intro p hp
    have hSp := inv.epochs.settled p hp
    have hNeC : p.1 ≠ L.cfgKey := by
      intro hEq
      have h1 := inv.epochs.cfgMagic
      have h2 := hSp.2.1
      rw [hEq, show EpochOff.magic = RewOff.magic from rfl, h1] at h2
      exact (by decide : MAGIC_REWARD ≠ MAGIC_EPOCH) h2
    have hNeE : p.1 ≠ e := fun hEq =>
      (inv.epochs.active e act).2.2.2.2.1 (hEq ▸ List.mem_map_of_mem hp)
    exact ⟨op3_other_same inv fr hSp.1 hNeC hNeE, fun k hk =>
      hRcSame k ⟨p.1, _, ((inv.receipts.settled p hp).2 k).mp hk⟩⟩
  have hTailEq : ∀ p ∈ L.settledEpochs, dbEpoch d p.1 p.2 = dbEpoch c p.1 p.2 := by
    intro p hp
    obtain ⟨hP1, hP2⟩ := hSetSame p hp
    unfold dbEpoch
    simp only [dbWord, hP1]
    congr 1
    exact List.map_congr_left fun k hk => by rw [hP2 k hk]
  have hOldAct := inv.accounting.activeAccounting e act
  have hHeadInv : (dbEpoch d e L.activeReceipts).Inv := by
    rw [hHeadEq]
    exact settleRow hOldAct.2.1 hOldAct.2.2.1 hOldAct.2.2.2
  have hBind : RewardDbBinding (L.settle e) d := by
    refine ⟨inv.accounting.binding.notToken, inv.accounting.binding.notToken2022,
      (fr.owner _).trans inv.accounting.binding.cfgOwner,
      (fr.owner _).trans inv.accounting.binding.quoteOwner, ?_,
      (fun _ hNone => by cases hNone), ?_, ?_,
      (hCfgPk RewOff.quoteVault (by decide)).trans inv.accounting.binding.quoteKey,
      (hCfgPk RewOff.targetEscrow (by decide)).trans inv.accounting.binding.targetKey⟩
    · rw [fr.owner]
      exact inv.accounting.binding.targetOwner
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact (fr.owner _).trans (inv.epochs.active e act).1
      · exact (fr.owner _).trans (inv.accounting.binding.settledOwner p hp')
    · intro k hk
      unfold RewardDbLayout.receipts RewardDbLayout.settle at hk
      simp only [List.nil_append, List.flatMap_cons, List.mem_append] at hk
      rcases hk with h1 | h2
      · exact (fr.owner _).trans (inv.accounting.binding.receiptOwner k (List.mem_append_left _ h1))
      · exact (fr.owner _).trans (inv.accounting.binding.receiptOwner k (List.mem_append_right _ h2))
  have hAcc : RewardDbInv (L.settle e) d := by
    refine ⟨?_, (fun _ hNone => by cases hNone), (fun _ hNone => by cases hNone),
      (fun _ hNone => by cases hNone), ?_, ?_, ?_, ?_, ?_, fun _ => rfl, hBind⟩
    · change A L d + R L d + P L d ≤ bal d L.quoteVaultKey
      have hOldQ : A L c + R L c + P L c ≤ bal c L.quoteVaultKey := inv.accounting.quoteBacking
      have hPotEq : (E c e).quotePot = A L c := hOldAct.1
      have hQpLe : epochQuotePaidNat (E c e).quotePot (E c e).totalBids (E c e).virtBids ≤
          (E c e).quotePot := by
        unfold epochQuotePaidNat batchPayoutNat
        split
        · exact Nat.zero_le _
        · exact Nat.div_le_of_le_mul (Nat.mul_comm _ _ ▸ Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      omega
    · intro _
      exact UInt64.toNat_inj.mp hActD
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨hHeadInv, hSettD⟩
      · rw [hTailEq p hp']
        have hFl : dbByte d p.1 EpochOff.settled = dbByte c p.1 EpochOff.settled := by
          unfold dbByte
          rw [(hSetSame p hp').1]
        rw [hFl]
        exact inv.accounting.epochs p hp'
    · change (L.settle e).liability d ≤ P L d
      have hLiab : (L.settle e).liability d =
          epochQuotePaidNat (E c e).quotePot (E c e).totalBids (E c e).virtBids + L.liability c := by
        unfold RewardDbLayout.liability RewardDbLayout.epochs
        simp only [RewardDbLayout.settle, List.map_cons, List.sum_cons, List.map_map]
        have hRem : (dbEpoch d e L.activeReceipts).remaining =
            epochQuotePaidNat (E c e).quotePot (E c e).totalBids (E c e).virtBids := by
          rw [hHeadEq]
          change epochQuotePaidNat (E c e).quotePot (E c e).totalBids (E c e).virtBids -
            (dbEpoch c e L.activeReceipts).claimedQuote = _
          rw [hOldAct.2.2.1]
          exact Nat.sub_zero _
        have hRest : (L.settledEpochs.map (TypedRewardTraceInv.Epoch.remaining ∘
            fun p => dbEpoch d p.1 p.2)).sum = L.liability c := by
          unfold RewardDbLayout.liability RewardDbLayout.epochs
          simp only [List.map_map]
          apply congrArg List.sum
          exact List.map_congr_left fun p hp => by
            dsimp only [Function.comp_apply]
            rw [hTailEq p hp]
        rw [hRem, hRest]
        unfold RewardDbLayout.liability RewardDbLayout.epochs
        simp only [List.map_map]
      have hOldP : L.liability c ≤ P L c := inv.accounting.pendingBacking
      omega
    · simpa only [RewardDbLayout.settle, Option.toList_none, List.nil_append, List.map_cons,
        List.nodup_cons] using And.intro (inv.epochs.active e act).2.2.2.2.1
          inv.epochs.settledDistinct
    · simpa only [RewardDbLayout.receipts, RewardDbLayout.settle, List.nil_append,
        List.flatMap_cons] using inv.accounting.receiptDistinct
  have hRec : RewardReceiptExact (L.settle e) d := by
    have hR := receipt3 inv fr act
    refine ⟨(fun _ hNone => by cases hNone), (fun _ hNone => by cases hNone), fun _ => rfl, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · refine ⟨(List.nodup_append.mp inv.accounting.receiptDistinct).1, fun k => ?_⟩
        rw [hR, hEpWord EpochOff.epochId (Or.inl (by decide))]
        exact inv.receipts.active e act k
      · refine ⟨(inv.receipts.settled p hp').1, fun k => ?_⟩
        have hIdP : dbWord d p.1 EpochOff.epochId = dbWord c p.1 EpochOff.epochId := by
          unfold dbWord
          rw [(hSetSame p hp').1]
        rw [hR, hIdP]
        exact (inv.receipts.settled p hp').2 k
    · intro p hp k j hB
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact inv.receipts.activeComplete e act k j ((hR k e j).mp hB)
      · exact inv.receipts.settledComplete p hp' k j ((hR k p.1 j).mp hB)
    · intro ep' _ hNotS k j hB
      have hNeE : ep' ≠ e := fun hEq => hNotS (hEq ▸ List.mem_cons_self ..)
      have hNotOld : ep' ∉ L.settledEpochs.map Prod.fst :=
        fun hm => hNotS (List.mem_cons_of_mem e hm)
      exact inv.receipts.untracked ep' (by
        rw [act]
        exact fun hEq => hNeE (Option.some.inj hEq.symm)) hNotOld k j ((hR k ep' j).mp hB)
  have hEps : RewardEpochBinding (L.settle e) d := by
    refine ⟨?_, (fun _ hNone => by cases hNone), ?_,
      List.nodup_cons.mpr ⟨(inv.epochs.active e act).2.2.2.2.1, inv.epochs.settledDistinct⟩⟩
    · change (dbWord d L.cfgKey RewOff.magic).toUInt32 = MAGIC_REWARD
      have hMg : dbWord d L.cfgKey RewOff.magic = dbWord c L.cfgKey RewOff.magic :=
        byteArrayReadU64_eq_of_bytes fun i hi => op3_cfg_frozen inv fr act (0 + i) (by omega)
      rw [hMg]
      exact inv.epochs.cfgMagic
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · have hAct := inv.epochs.active e act
        refine ⟨(fr.owner _).trans hAct.1, ?_, ?_, ?_⟩
        · have hEq4 : byteArrayReadU32 (dbData d e) 0 = byteArrayReadU32 (dbData c e) 0 :=
            byteArrayReadU32_eq_of_bytes fun i hi => op3_ep_frozen inv fr act (0 + i)
              ⟨by omega, Or.inl (by omega)⟩
          have h32 (db : AccountDb) : (dbWord db e EpochOff.magic).toUInt32 =
              byteArrayReadU32 (dbData db e) 0 := by
            unfold dbWord byteArrayReadU64
            have shift (v : UInt64) : (v <<< 32).toUInt32 = 0 := by
              apply UInt32.toBitVec_inj.mp
              simp [UInt64.toBitVec_toUInt32]
            rw [UInt64.toUInt32_or, UInt32.toUInt32_toUInt64, shift, UInt32.or_zero]
            rfl
          rw [h32 d, hEq4, ← h32 c]
          exact hAct.2.1
        · unfold dbPubkey
          rw [hEpWord EpochOff.cfg (Or.inl (by decide)),
            hEpWord (EpochOff.cfg + 8) (Or.inl (by decide)),
            hEpWord (EpochOff.cfg + 16) (Or.inl (by decide)),
            hEpWord (EpochOff.cfg + 24) (Or.inl (by decide))]
          exact hAct.2.2.1
        · rw [hSettD]
          decide
      · have hSp := inv.epochs.settled p hp'
        have hEq := (hSetSame p hp').1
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
  refine ⟨hAcc, hRec, hEps, ?_, inv.custody.offCurve,
    (hVPk (Or.inl rfl) 32 (by decide)).trans inv.custody.quoteAuthority,
    (hVPk (Or.inr rfl) 32 (by decide)).trans inv.custody.targetAuthority,
    (hVU32 (Or.inl rfl) 72 (by decide)).trans inv.custody.quoteDelegate,
    (hVU32 (Or.inr rfl) 72 (by decide)).trans inv.custody.targetDelegate,
    (hVU32 (Or.inl rfl) 129 (by decide)).trans inv.custody.quoteCloseAuthority,
    (hVU32 (Or.inr rfl) 129 (by decide)).trans inv.custody.targetCloseAuthority,
    ?_, ?_, inv.custody.distinct,
    (hVPk (Or.inl rfl) 0 (by decide)).trans
      (inv.custody.quoteMint.trans (hCfgPk RewOff.quoteMint (by decide)).symm),
    (hVPk (Or.inr rfl) 0 (by decide)).trans
      (inv.custody.targetMint.trans (hCfgPk RewOff.targetMint (by decide)).symm),
    (fr.owner _).trans
      (inv.custody.targetProgram.trans (hCfgPk RewOff.targetTokProg (by decide)).symm)⟩
  · have hB : dbByte d L.cfgKey RewOff.pdaBump = dbByte c L.cfgKey RewOff.pdaBump :=
      op3_cfg_frozen inv fr act RewOff.pdaBump.toNat (by decide)
    exact (congrArg (fun b => pdaDerive (pda3SeedsBytes TAG_REW_AUTH L.cfgKey b)
      (pubkeyToBytes L.progId)) hB).trans inv.custody.derived
  · change byteArrayRead (dbData d L.quoteVaultKey) 108 = 1
    rw [op3_vault_frozen inv fr act (Or.inl rfl) 108 (Or.inr (by decide))]
    exact inv.custody.quoteInitialized
  · change byteArrayRead (dbData d L.targetEscrowKey) 108 = 1
    rw [op3_vault_frozen inv fr act (Or.inr rfl) 108 (Or.inr (by decide))]
    exact inv.custody.targetInitialized

end Percolator.Verify.TypedRewardDbOp3Pres

#print axioms Percolator.Verify.TypedRewardDbOp3Pres.op3
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbOp3Pres."
