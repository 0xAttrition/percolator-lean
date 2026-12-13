import Percolator.Verify.TypedRewardDbOp2Frame

/-!
Pure invariant reconstruction for `op2` (`submitBid`), closing `CompleteRewardDbInv a (L.bid r) d`
with zero assumed premises.
-/
namespace Percolator.Verify.TypedRewardDbOp2Pres

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbOp2Obs
open Percolator.Verify.TypedRewardDbOp2Frame

/-- `op2` (`submitBid`) preserves `CompleteRewardDbInv` with zero assumed premises. -/
theorem op2 {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb} {t : RewardDbTxn}
    (h : Run a L c d t 2) (act : L.activeEpoch? = some e)
    (ep : AtKey t 1 e) (rc : AtKey t 2 r) :
    CompleteRewardDbInv a (L.bid r) d := by
  have inv := h.1
  obtain ⟨u, ok, eq⟩ := h.2.2.2.2.2
  obtain ⟨fr, obs⟩ := mask2_and_obs2 h ep rc ok eq
  have ⟨hPreRc, hRcD, n, _, hBalD, hTotD, hAmtD⟩ := obs
  have hCfg := op2_cfg_same inv fr obs act
  have hQ := op2_quote_same inv fr obs act
  have hCfgW (o : UInt64) : dbWord d L.cfgKey o = dbWord c L.cfgKey o := by
    unfold dbWord
    rw [hCfg]
  have hCfgPk (o : UInt64) : dbPubkey d L.cfgKey o = dbPubkey c L.cfgKey o := by
    unfold dbPubkey
    rw [hCfgW, hCfgW, hCfgW, hCfgW]
  have hQPk (o : UInt64) : dbPubkey d L.quoteVaultKey o = dbPubkey c L.quoteVaultKey o := by
    unfold dbPubkey dbWord
    rw [hQ]
  have hEpWord (off : UInt64) (hf : off.toNat + 8 ≤ 64 ∨ 72 ≤ off.toNat) :
      dbWord d e off = dbWord c e off :=
    byteArrayReadU64_eq_of_bytes fun i hi =>
      op2_ep_frozen inv fr obs act (off.toNat + i) (by
        rcases hf with h1 | h2
        · exact Or.inl (by omega)
        · exact Or.inr (by omega))
  have hEpId : dbWord d e EpochOff.epochId = dbWord c e EpochOff.epochId :=
    hEpWord EpochOff.epochId (Or.inl (by decide))
  have hRMemIff : r ∈ L.activeReceipts ↔ magic c r ≠ 0 := by
    constructor
    · intro hr
      have hB := (inv.receipts.active e act r).mp hr
      change (dbWord c r BidOff.magic).toUInt32 ≠ 0
      rw [hB.2.1]
      decide
    · intro hne
      rcases hPreRc with h0 | hB
      · exact False.elim (hne h0)
      · exact (inv.receipts.active e act r).mpr hB
  have hActNd : L.activeReceipts.Nodup :=
    (List.nodup_append.mp inv.accounting.receiptDistinct).1
  have hAmtSum : ((if r ∈ L.activeReceipts then L.activeReceipts else r :: L.activeReceipts).map
      (amt d)).sum = (L.activeReceipts.map (amt c)).sum + n := by
    apply bidSum hActNd n
    · intro k hk hkr
      have hOwnK : dbOwner c k = L.progId :=
        inv.accounting.binding.receiptOwner k (List.mem_append_left _ hk)
      have hB := (inv.receipts.active e act k).mp hk
      have hke : k ≠ e := by
        intro hEq
        subst hEq
        have h1 := (inv.epochs.active k act).2.1
        have h2 := hB.2.1
        rw [show BidOff.magic = EpochOff.magic from rfl, h1] at h2
        exact (by decide : MAGIC_EPOCH ≠ MAGIC_BID) h2
      have hEq := op2_other_same inv fr hOwnK hke hkr
      unfold amt N dbWord
      rw [hEq]
    · by_cases hr : r ∈ L.activeReceipts
      · rw [ite_eq_left hr]
        rw [ite_eq_right (hRMemIff.mp hr)] at hAmtD
        exact hAmtD
      · have h0 : magic c r = 0 := Classical.byContradiction fun hne => hr (hRMemIff.mpr hne)
        rw [ite_eq_right hr]
        rw [ite_eq_left h0] at hAmtD
        exact hAmtD
  have hRNotSet := op2_r_not_settled inv obs act
  have hSetSame := op2_settled_same inv fr obs act
  have hEpEq : ∀ p ∈ L.settledEpochs, dbEpoch d p.1 p.2 = dbEpoch c p.1 p.2 := by
    intro p hp
    obtain ⟨hP1, hP2⟩ := hSetSame p hp
    unfold dbEpoch
    simp only [dbWord, hP1]
    congr 1
    exact List.map_congr_left fun k hk => by rw [hP2 k hk]
  have hLiab : (L.bid r).liability d = L.liability c := by
    unfold RewardDbLayout.liability RewardDbLayout.epochs
    simp only [RewardDbLayout.bid, List.map_map]
    apply congrArg List.sum
    exact List.map_congr_left fun p hp => by
      dsimp only [Function.comp_apply]
      rw [hEpEq p hp]
  have hTgtPk := op2_tgt_pk inv fr obs act
  have hTgtU32 := op2_tgt_u32 inv fr obs act
  have hBind : RewardDbBinding (L.bid r) d := by
    refine ⟨inv.accounting.binding.notToken, inv.accounting.binding.notToken2022,
      (fr.owner _).trans inv.accounting.binding.cfgOwner,
      (fr.owner _).trans inv.accounting.binding.quoteOwner,
      ?_,
      fun ep' hep => (fr.owner _).trans (inv.accounting.binding.activeOwner ep' hep),
      fun p hp => (fr.owner _).trans (inv.accounting.binding.settledOwner p hp), ?_,
      (hCfgPk _).trans inv.accounting.binding.quoteKey,
      (hCfgPk _).trans inv.accounting.binding.targetKey⟩
    · rw [fr.owner]
      exact inv.accounting.binding.targetOwner
    intro k hk
    unfold RewardDbLayout.receipts RewardDbLayout.bid at hk
    simp only [List.mem_append] at hk
    rcases hk with hkA | hkS
    · by_cases hr : r ∈ L.activeReceipts
      · rw [ite_eq_left hr] at hkA
        exact (fr.owner _).trans (inv.accounting.binding.receiptOwner k (List.mem_append_left _ hkA))
      · rw [ite_eq_right hr, List.mem_cons] at hkA
        rcases hkA with rfl | hkA
        · exact hRcD.1
        · exact (fr.owner _).trans (inv.accounting.binding.receiptOwner k (List.mem_append_left _ hkA))
    · exact (fr.owner _).trans (inv.accounting.binding.receiptOwner k (List.mem_append_right _ hkS))
  have hNotNone : (L.bid r).activeEpoch? ≠ none := by
    change L.activeEpoch? ≠ none
    rw [act]
    exact Option.some_ne_none e
  have hRIn : r ∈ (L.bid r).activeReceipts := by
    change r ∈ if r ∈ L.activeReceipts then L.activeReceipts else r :: L.activeReceipts
    by_cases hr : r ∈ L.activeReceipts
    · rw [ite_eq_left hr]
      exact hr
    · rw [ite_eq_right hr]
      exact List.mem_cons_self ..
  have hAcc : RewardDbInv (L.bid r) d := by
    refine ⟨?_, ?_, ?_, ?_, fun h => False.elim (hNotNone h), ?_, ?_,
      inv.accounting.epochDistinct, ?_, fun h => False.elim (hNotNone h), hBind⟩
    · change (dbWord d L.cfgKey RewOff.activeQuote).toNat +
        (dbWord d L.cfgKey RewOff.rolloverQuote).toNat +
        (dbWord d L.cfgKey RewOff.pendingClaims).toNat ≤
        (dbWord d L.quoteVaultKey SPL_TOKEN_AMOUNT_OFF).toNat
      rw [hCfgW, hCfgW, hCfgW, show dbWord d L.quoteVaultKey SPL_TOKEN_AMOUNT_OFF =
        dbWord c L.quoteVaultKey SPL_TOKEN_AMOUNT_OFF by simp only [dbWord, hQ]]
      exact inv.accounting.quoteBacking
    · intro ep' hep
      cases Option.some.inj (hep.symm.trans act)
      change (E d e).totalBids ≤ bal d L.targetEscrowKey
      rw [hTotD, hBalD]
      have h1 : (E c e).totalBids ≤ bal c L.targetEscrowKey := inv.accounting.targetBacking e act
      omega
    · intro ep' hep
      cases Option.some.inj (hep.symm.trans act)
      change byteArrayRead (dbData d e) 4 = 0
      rw [op2_ep_frozen inv fr obs act 4 (Or.inl (by decide))]
      exact inv.accounting.activeOpen e act
    · intro ep' hep
      cases Option.some.inj (hep.symm.trans act)
      have hOld := inv.accounting.activeAccounting e act
      refine ⟨?_, ?_, ?_, ?_⟩
      · change (dbWord d e EpochOff.quotePot).toNat = (dbWord d L.cfgKey RewOff.activeQuote).toNat
        rw [hEpWord EpochOff.quotePot (Or.inl (by decide)), hCfgW]
        exact hOld.1
      · change (dbWord d e EpochOff.claimedBids).toNat = 0
        rw [hEpWord EpochOff.claimedBids (Or.inr (by decide))]
        exact hOld.2.1
      · change (dbWord d e EpochOff.claimedQuote).toNat = 0
        rw [hEpWord EpochOff.claimedQuote (Or.inr (by decide))]
        exact hOld.2.2.1
      · change ((if r ∈ L.activeReceipts then L.activeReceipts else r :: L.activeReceipts).map
          (amt d)).sum = (E d e).totalBids
        rw [hAmtSum, hTotD]
        have h1 : (L.activeReceipts.map (amt c)).sum = (E c e).totalBids := hOld.2.2.2
        omega
    · intro p hp
      rw [hEpEq p hp, show dbByte d p.1 EpochOff.settled = dbByte c p.1 EpochOff.settled by
        simp only [dbByte, (hSetSame p hp).1]]
      exact inv.accounting.epochs p hp
    · change (L.bid r).liability d ≤ (dbWord d L.cfgKey RewOff.pendingClaims).toNat
      rw [hLiab, hCfgW]
      exact inv.accounting.pendingBacking
    · unfold RewardDbLayout.receipts RewardDbLayout.bid
      by_cases hr : r ∈ L.activeReceipts
      · rw [ite_eq_left hr]
        exact inv.accounting.receiptDistinct
      · rw [ite_eq_right hr, List.cons_append, List.nodup_cons]
        refine ⟨fun hm => ?_, inv.accounting.receiptDistinct⟩
        rcases List.mem_append.mp hm with h1 | h2
        · exact hr h1
        · obtain ⟨p, hp, hrm⟩ := List.mem_flatMap.mp h2
          exact (hRNotSet p hp).2 hrm
  have hRec : RewardReceiptExact (L.bid r) d := by
    refine ⟨?_, ?_, fun h => False.elim (hNotNone h), ?_, ?_, ?_⟩
    · intro ep' hep k
      cases Option.some.inj (hep.symm.trans act)
      rw [hEpId]
      by_cases hkr : k = r
      · subst k
        exact ⟨fun _ => hRcD, fun _ => hRIn⟩
      · rw [receipt2 inv fr obs act k e _ hkr, ← inv.receipts.active e act k]
        change (k ∈ if r ∈ L.activeReceipts then L.activeReceipts else r :: L.activeReceipts) ↔ _
        by_cases hr : r ∈ L.activeReceipts
        · rw [ite_eq_left hr]
        · rw [ite_eq_right hr, List.mem_cons]
          exact ⟨fun h1 => h1.resolve_left hkr, Or.inr⟩
    · intro ep' hep k j hB
      cases Option.some.inj (hep.symm.trans act)
      by_cases hkr : k = r
      · subst k
        exact hRIn
      · have hMem := inv.receipts.activeComplete e act k j
          ((receipt2 inv fr obs act k e j hkr).mp hB)
        change k ∈ if r ∈ L.activeReceipts then L.activeReceipts else r :: L.activeReceipts
        by_cases hr : r ∈ L.activeReceipts
        · rw [ite_eq_left hr]
          exact hMem
        · rw [ite_eq_right hr]
          exact List.mem_cons_of_mem r hMem
    · intro p hp
      refine ⟨(inv.receipts.settled p hp).1, fun k => ?_⟩
      rw [show dbWord d p.1 EpochOff.epochId = dbWord c p.1 EpochOff.epochId by
        simp only [dbWord, (hSetSame p hp).1]]
      by_cases hkr : k = r
      · subst k
        refine ⟨fun hm => False.elim ((hRNotSet p hp).2 hm), fun hB => ?_⟩
        exact False.elim ((inv.epochs.active e act).2.2.2.2.1
          (((recUniq hRcD).mp hB).1 ▸ List.mem_map_of_mem hp))
      · rw [receipt2 inv fr obs act k p.1 _ hkr]
        exact (inv.receipts.settled p hp).2 k
    · intro p hp k j hB
      by_cases hkr : k = r
      · subst k
        exact False.elim ((inv.epochs.active e act).2.2.2.2.1
          (((recUniq hRcD).mp hB).1 ▸ List.mem_map_of_mem hp))
      · exact inv.receipts.settledComplete p hp k j ((receipt2 inv fr obs act k p.1 j hkr).mp hB)
    · intro ep' hNeA hNotS k j hB
      by_cases hkr : k = r
      · subst k
        exact hNeA (((recUniq hRcD).mp hB).1 ▸ act)
      · exact inv.receipts.untracked ep' hNeA hNotS k j
          ((receipt2 inv fr obs act k ep' j hkr).mp hB)
  have hEps : RewardEpochBinding (L.bid r) d := by
    refine ⟨?_, ?_, ?_, inv.epochs.settledDistinct⟩
    · change (dbWord d L.cfgKey RewOff.magic).toUInt32 = MAGIC_REWARD
      rw [hCfgW]
      exact inv.epochs.cfgMagic
    · intro ep' hep
      cases Option.some.inj (hep.symm.trans act)
      have hAct := inv.epochs.active e act
      refine ⟨(fr.owner _).trans hAct.1, ?_, ?_, ?_, hAct.2.2.2.2.1,
        (hCfgPk _).trans hAct.2.2.2.2.2⟩
      · rw [hEpWord EpochOff.magic (Or.inl (by decide))]
        exact hAct.2.1
      · unfold dbPubkey
        rw [hEpWord EpochOff.cfg (Or.inl (by decide)),
          hEpWord (EpochOff.cfg + 8) (Or.inl (by decide)),
          hEpWord (EpochOff.cfg + 16) (Or.inl (by decide)),
          hEpWord (EpochOff.cfg + 24) (Or.inl (by decide))]
        exact hAct.2.2.1
      · change byteArrayRead (dbData d e) 4 = 0
        rw [op2_ep_frozen inv fr obs act 4 (Or.inl (by decide))]
        exact hAct.2.2.2.1
    · intro p hp
      simpa only [RewardDbLayout.bid, dbWord, dbPubkey, dbByte, (hSetSame p hp).1, fr.owner]
        using inv.epochs.settled p hp
  refine ⟨hAcc, hRec, hEps,
    by simpa only [RewardDbLayout.bid, dbByte, hCfg] using inv.custody.derived,
    inv.custody.offCurve, (hQPk _).trans inv.custody.quoteAuthority,
    (hTgtPk 32 (by decide)).trans inv.custody.targetAuthority,
    hQ ▸ inv.custody.quoteDelegate,
    (hTgtU32 72 (by decide)).trans inv.custody.targetDelegate,
    hQ ▸ inv.custody.quoteCloseAuthority,
    (hTgtU32 129 (by decide)).trans inv.custody.targetCloseAuthority,
    by simpa only [RewardDbLayout.bid, dbByte, hQ] using inv.custody.quoteInitialized,
    ?_, inv.custody.distinct, (hQPk _).trans (inv.custody.quoteMint.trans (hCfgPk _).symm),
    (hTgtPk 0 (by decide)).trans (inv.custody.targetMint.trans (hCfgPk _).symm),
    (fr.owner _).trans (inv.custody.targetProgram.trans (hCfgPk _).symm)⟩
  · change byteArrayRead (dbData d L.targetEscrowKey) 108 = 1
    rw [op2_target_frozen inv fr obs act 108 (Or.inr (by decide))]
    exact inv.custody.targetInitialized

end Percolator.Verify.TypedRewardDbOp2Pres

#print axioms Percolator.Verify.TypedRewardDbOp2Pres.op2
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbOp2Pres."
