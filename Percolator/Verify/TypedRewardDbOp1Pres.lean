import Percolator.Verify.TypedRewardDbOp1Exec

/-!
Pure invariant reconstruction for `op1` (`startEpoch`) from `Frame c d (edits L c 1 e e)` and
`D1 L c d e`, closing `op1` with zero assumed premises.
-/
namespace Percolator.Verify.TypedRewardDbOp1Pres

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardAccountDbOpPres
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbOp1Exec

private theorem op1_cfg_frozen {L : RewardDbLayout} {c d : AccountDb} {e : Pubkey}
    (fr : Frame c d (edits L c 1 e e)) (inv : CompleteRewardDbInv a L c) (obs : D1 L c d e)
    (i : Nat) (hi : i < 296 ∨ 376 ≤ i) :
    byteArrayRead (dbData d L.cfgKey) i = byteArrayRead (dbData c L.cfgKey) i := by
  apply fr.byte
  intro hw
  have hCfgOwn := inv.accounting.binding.cfgOwner
  have hNeV := inv.accounting.binding.not_vault hCfgOwn
  have hNeE : L.cfgKey ≠ e := by
    rintro rfl
    have h1 := inv.epochs.cfgMagic
    have h2 : magic c L.cfgKey = 0 := obs.2.1
    rw [show magic c L.cfgKey = (dbWord c L.cfgKey RewOff.magic).toUInt32 from rfl, h1] at h2
    exact (by decide : MAGIC_REWARD ≠ 0) h2
  rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, hC⟩ | ⟨hE, _⟩ | ⟨_, hR⟩
  · exact h1 hCfgOwn
  · exact (by decide : ¬ ((1 : UInt8) = 3 ∨ (1 : UInt8) = 4)) h1
  · exact h1 rfl
  · rcases hC with ⟨_, a1, a2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · omega
    · exact (by decide : (1 : UInt8) ≠ 3) h1
    · exact (by decide : (1 : UInt8) ≠ 4) h1
  · exact hNeE hE
  · exact (by decide : ¬ ((1 : UInt8) = 2 ∨ (1 : UInt8) = 4)) hR

private theorem op1_not_edited {L : RewardDbLayout} {c d : AccountDb} {e k : Pubkey}
    (fr : Frame c d (edits L c 1 e e))
    (hOwn : dbOwner c k = L.progId) (hNeC : k ≠ L.cfgKey) (hNeE : k ≠ e) :
    dbData d k = dbData c k := by
  apply fr.same
  intro i hw
  rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1⟩
  · exact h1 hOwn
  · exact (by decide : ¬ ((1 : UInt8) = 3 ∨ (1 : UInt8) = 4)) h1
  · exact h1 rfl
  · exact hNeC h1
  · exact hNeE h1
  · exact (by decide : ¬ ((1 : UInt8) = 2 ∨ (1 : UInt8) = 4)) h1

private theorem op1_cfg_magic {a e : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits L c 1 e e)) (obs : D1 L c d e) :
    dbWord d L.cfgKey 0 = dbWord c L.cfgKey 0 :=
  byteArrayReadU64_eq_of_bytes (fun i hi => op1_cfg_frozen fr inv obs (0 + i) (Or.inl (by omega)))

theorem receipt1 {a e : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits L c 1 e e)) (obs : D1 L c d e) :
    ∀ k x j, RewardReceiptBound (L.start e) d k x j ↔ RewardReceiptBound L c k x j := by
  intro k x j
  by_cases hc : k = L.cfgKey
  · subst hc
    have hMg := op1_cfg_magic inv fr obs
    have hC1 : (dbWord c L.cfgKey BidOff.magic).toUInt32 ≠ MAGIC_BID := by
      rw [show BidOff.magic = RewOff.magic from rfl, inv.epochs.cfgMagic]
      decide
    have hD1 : (dbWord d L.cfgKey BidOff.magic).toUInt32 ≠ MAGIC_BID := by
      rw [show BidOff.magic = 0 from rfl, hMg, show (0 : UInt64) = RewOff.magic from rfl,
        inv.epochs.cfgMagic]
      decide
    exact ⟨fun h => False.elim (hD1 h.2.1), fun h => False.elim (hC1 h.2.1)⟩
  · by_cases he : k = e
    · subst k
      have hC1 : (dbWord c e BidOff.magic).toUInt32 ≠ MAGIC_BID := by
        change magic c e ≠ MAGIC_BID
        rw [obs.2.1]
        decide
      have hD1 : (dbWord d e BidOff.magic).toUInt32 ≠ MAGIC_BID := by
        change magic d e ≠ MAGIC_BID
        rw [obs.2.2.1]
        decide
      exact ⟨fun h => False.elim (hD1 h.2.1), fun h => False.elim (hC1 h.2.1)⟩
    · unfold RewardReceiptBound
      rw [fr.owner]
      by_cases ho : dbOwner c k = L.progId
      · have hEq := op1_not_edited fr ho hc he
        simp only [RewardDbLayout.start, dbPubkey, dbWord, hEq]
      · simp [ho, RewardDbLayout.start]

private theorem op1_vault_same {a e k : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits L c 1 e e)) (obs : D1 L c d e)
    (hk : k = L.quoteVaultKey ∨ k = L.targetEscrowKey) :
    dbData d k = dbData c k := by
  have hNeQ := inv.accounting.binding.not_vault inv.accounting.binding.cfgOwner
  have hNeE := inv.accounting.binding.not_vault obs.1
  apply fr.same
  intro i hw
  rcases hw with ⟨_, h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1⟩
  · exact hk.elim h1 h2
  · exact (by decide : ¬ ((1 : UInt8) = 3 ∨ (1 : UInt8) = 4)) h1
  · exact h1 rfl
  · exact hk.elim (fun h => hNeQ.1 (h1.symm.trans h)) (fun h => hNeQ.2 (h1.symm.trans h))
  · exact hk.elim (fun h => hNeE.1 (h1.symm.trans h)) (fun h => hNeE.2 (h1.symm.trans h))
  · exact (by decide : ¬ ((1 : UInt8) = 2 ∨ (1 : UInt8) = 4)) h1

private theorem op1_cfg_pubkey {a e : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits L c 1 e e)) (obs : D1 L c d e)
    (off : UInt64) (fit : off.toNat + 32 ≤ 296) :
    dbPubkey d L.cfgKey off = dbPubkey c L.cfgKey off := by
  have w (n : UInt64) (hn : n.toNat + 8 ≤ 296) : dbWord d L.cfgKey n = dbWord c L.cfgKey n :=
    byteArrayReadU64_eq_of_bytes (fun i hi => op1_cfg_frozen fr inv obs (n.toNat + i)
      (Or.inl (by omega)))
  have h8 : (off + 8).toNat = off.toNat + 8 :=
    u64_add_toNat_noWrap (show off.toNat + 8 < 2 ^ 64 from by omega)
  have h16 : (off + 16).toNat = off.toNat + 16 :=
    u64_add_toNat_noWrap (show off.toNat + 16 < 2 ^ 64 from by omega)
  have h24 : (off + 24).toNat = off.toNat + 24 :=
    u64_add_toNat_noWrap (show off.toNat + 24 < 2 ^ 64 from by omega)
  unfold dbPubkey
  rw [w off (by omega), w (off + 8) (by omega), w (off + 16) (by omega), w (off + 24) (by omega)]

theorem op1 {a e : Pubkey} {L : RewardDbLayout} {c d : AccountDb} {t : RewardDbTxn}
    (h : Run a L c d t 1) (ep : AtKey t 1 e)
    (idle : L.activeEpoch? = none) (fresh : e ∉ L.settledEpochs.map Prod.fst) :
    CompleteRewardDbInv a (L.start e) d := by
  have inv := h.1
  obtain ⟨u, ok, eq⟩ := h.2.2.2.2.2
  obtain ⟨fr, obs⟩ := mask1_and_obs1 h ep ok eq
  have hQv := op1_vault_same inv fr obs (Or.inl rfl)
  have hTv := op1_vault_same inv fr obs (Or.inr rfl)
  have hPend : dbWord d L.cfgKey RewOff.pendingClaims = dbWord c L.cfgKey RewOff.pendingClaims :=
    byteArrayReadU64_eq_of_bytes (fun i hi =>
      op1_cfg_frozen fr inv obs (RewOff.pendingClaims.toNat + i)
        (Or.inr (by
          have : RewOff.pendingClaims.toNat = 376 := rfl
          omega)))
  have hOldAct : (dbWord c L.cfgKey RewOff.activeQuote).toNat = 0 := by
    rw [inv.accounting.inactive idle]
    rfl
  have hSett : ∀ p ∈ L.settledEpochs, dbData d p.1 = dbData c p.1 ∧
      ∀ rc ∈ p.2, dbData d rc = dbData c rc := by
    intro p hp
    have hEp := inv.epochs.settled p hp
    have hNeC : p.1 ≠ L.cfgKey := by
      intro hEq
      have hm := hEp.2.1
      rw [hEq, show EpochOff.magic = RewOff.magic from rfl, inv.epochs.cfgMagic] at hm
      exact (by decide : MAGIC_REWARD ≠ MAGIC_EPOCH) hm
    have hNeE : p.1 ≠ e := fun hEq => fresh (List.mem_map.mpr ⟨p, hp, hEq⟩)
    refine ⟨op1_not_edited fr hEp.1 hNeC hNeE, ?_⟩
    intro rc hrc
    have hB := ((inv.receipts.settled p hp).2 rc).mp hrc
    have hRNeC : rc ≠ L.cfgKey := by
      intro hEq
      have hm := hB.2.1
      rw [hEq, show BidOff.magic = RewOff.magic from rfl, inv.epochs.cfgMagic] at hm
      exact (by decide : MAGIC_REWARD ≠ MAGIC_BID) hm
    have hRNeE : rc ≠ e := by
      intro hEq
      have hm := hB.2.1
      rw [hEq] at hm
      have h0 : (dbWord c e 0).toUInt32 = 0 := obs.2.1
      rw [show BidOff.magic = 0 from rfl, h0] at hm
      exact (by decide : (0 : UInt32) ≠ MAGIC_BID) hm
    exact op1_not_edited fr hB.1 hRNeC hRNeE
  have hEpEq : ∀ p ∈ L.settledEpochs, dbEpoch d p.1 p.2 = dbEpoch c p.1 p.2 := fun p hp => by
    obtain ⟨hP, hR⟩ := hSett p hp
    unfold dbEpoch
    simp only [dbWord, hP]
    exact congrArg _ (List.map_congr_left fun rc hrc => by simp only [hR rc hrc])
  have hLiab : (L.start e).liability d = L.liability c := by
    unfold RewardDbLayout.liability RewardDbLayout.epochs
    simp only [RewardDbLayout.start, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun p hp => by
      dsimp only [Function.comp_apply]
      rw [hEpEq p hp])
  have hBind : RewardDbBinding (L.start e) d := by
    refine ⟨inv.accounting.binding.notToken, inv.accounting.binding.notToken2022,
      (fr.owner _).trans inv.accounting.binding.cfgOwner,
      (fr.owner _).trans inv.accounting.binding.quoteOwner, ?_, ?_, ?_, ?_,
      (op1_cfg_pubkey inv fr obs RewOff.quoteVault (by decide)).trans inv.accounting.binding.quoteKey,
      (op1_cfg_pubkey inv fr obs RewOff.targetEscrow (by decide)).trans
        inv.accounting.binding.targetKey⟩
    · rw [fr.owner]
      exact inv.accounting.binding.targetOwner
    · intro ep' hEq
      cases Option.some.inj hEq
      exact (fr.owner _).trans obs.1
    · intro p hp
      exact (fr.owner _).trans (inv.accounting.binding.settledOwner p hp)
    · intro rc hrc
      exact (fr.owner _).trans (inv.accounting.binding.receiptOwner rc
        (List.mem_append_right _ hrc))
  have hAcc : RewardDbInv (L.start e) d := by
    refine ⟨?_, ?_, ?_, ?_, (fun h => by cases h), ?_, ?_, ?_, ?_, (fun h => by cases h), hBind⟩
    · change A L d + R L d + (dbWord d L.cfgKey RewOff.pendingClaims).toNat ≤
        (dbWord d L.quoteVaultKey SPL_TOKEN_AMOUNT_OFF).toNat
      have hQ : A L c + R L c + (dbWord c L.cfgKey RewOff.pendingClaims).toNat ≤
          (dbWord c L.quoteVaultKey SPL_TOKEN_AMOUNT_OFF).toNat := inv.accounting.quoteBacking
      have hOldA : A L c = 0 := hOldAct
      have hQvBal : dbWord d L.quoteVaultKey SPL_TOKEN_AMOUNT_OFF =
          dbWord c L.quoteVaultKey SPL_TOKEN_AMOUNT_OFF := by simp only [dbWord, hQv]
      rw [hPend, hQvBal, obs.2.2.2.2.2.2.2.2.2.2]
      omega
    · intro ep' hEq
      cases Option.some.inj hEq
      rw [show (dbWord d e EpochOff.totalBids).toNat = 0 from obs.2.2.2.2.2.2.2.1]
      exact Nat.zero_le _
    · intro ep' hEq
      cases Option.some.inj hEq
      exact obs.2.2.2.2.1
    · intro ep' hEq
      cases Option.some.inj hEq
      exact ⟨obs.2.2.2.2.2.2.1, obs.2.2.2.2.2.2.2.2.1, obs.2.2.2.2.2.2.2.2.2.1,
        obs.2.2.2.2.2.2.2.1.symm⟩
    · intro p hp
      rw [hEpEq p hp, show dbByte d p.1 EpochOff.settled = dbByte c p.1 EpochOff.settled by
        simp only [dbByte, (hSett p hp).1]]
      exact inv.accounting.epochs p hp
    · change (L.start e).liability d ≤ (dbWord d L.cfgKey RewOff.pendingClaims).toNat
      rw [hLiab, hPend]
      exact inv.accounting.pendingBacking
    · simpa only [RewardDbLayout.start, Option.toList_some, List.singleton_append,
        List.nodup_cons] using And.intro fresh inv.epochs.settledDistinct
    · simpa only [RewardDbLayout.receipts, RewardDbLayout.start, List.nil_append,
        inv.receipts.inactive idle] using inv.accounting.receiptDistinct
  have hRec : RewardReceiptExact (L.start e) d := by
    have hR := receipt1 inv fr obs
    have hNoFresh (rc : Pubkey) (epId : UInt64) : ¬ RewardReceiptBound L c rc e epId :=
      inv.receipts.untracked e (by simp only [idle, ne_eq, reduceCtorEq, not_false_eq_true])
        fresh rc epId
    refine ⟨?_, ?_, (fun h => by cases h), ?_, ?_, ?_⟩
    · intro ep' hEq rc
      cases Option.some.inj hEq
      simp only [RewardDbLayout.start, List.not_mem_nil, false_iff]
      exact fun hb => hNoFresh rc _ ((hR rc e _).mp hb)
    · intro ep' hEq rc epId hb
      cases Option.some.inj hEq
      exact False.elim (hNoFresh rc epId ((hR rc e epId).mp hb))
    · intro p hp
      refine ⟨(inv.receipts.settled p hp).1, fun rc => ?_⟩
      rw [hR]
      have hId : dbWord d p.1 EpochOff.epochId = dbWord c p.1 EpochOff.epochId := by
        simp only [dbWord, (hSett p hp).1]
      rw [hId]
      exact (inv.receipts.settled p hp).2 rc
    · intro p hp rc epId hb
      exact inv.receipts.settledComplete p hp rc epId ((hR rc p.1 epId).mp hb)
    · intro ep' _ hU rc epId hb
      exact inv.receipts.untracked ep'
        (by simp only [idle, ne_eq, reduceCtorEq, not_false_eq_true]) hU rc epId
        ((hR rc ep' epId).mp hb)
  have hCfgMg : (dbWord d L.cfgKey RewOff.magic).toUInt32 = MAGIC_REWARD := by
    rw [show RewOff.magic = 0 from rfl, op1_cfg_magic inv fr obs]
    exact inv.epochs.cfgMagic
  have hEpBind : RewardEpochBinding (L.start e) d := by
    refine ⟨hCfgMg, ?_, ?_, inv.epochs.settledDistinct⟩
    · intro ep' hEq
      cases Option.some.inj hEq
      exact ⟨(fr.owner _).trans obs.1, obs.2.2.1, obs.2.2.2.1, obs.2.2.2.2.1, fresh,
        obs.2.2.2.2.2.1⟩
    · intro p hp
      simpa only [RewardDbLayout.start, dbWord, dbPubkey, dbByte, (hSett p hp).1, fr.owner]
        using inv.epochs.settled p hp
  have hBump : dbByte d L.cfgKey RewOff.pdaBump = dbByte c L.cfgKey RewOff.pdaBump :=
    op1_cfg_frozen fr inv obs 4 (Or.inl (by decide))
  have hCust : RewardDbCustody a (L.start e) d := by
    refine ⟨?_, inv.custody.offCurve, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, inv.custody.distinct,
      ?_, ?_, ?_⟩
    · simpa only [RewardDbLayout.start, hBump] using inv.custody.derived
    · simpa only [RewardDbLayout.start, dbPubkey, dbWord, hQv] using inv.custody.quoteAuthority
    · simpa only [RewardDbLayout.start, dbPubkey, dbWord, hTv] using inv.custody.targetAuthority
    · simpa only [RewardDbLayout.start, hQv] using inv.custody.quoteDelegate
    · simpa only [RewardDbLayout.start, hTv] using inv.custody.targetDelegate
    · simpa only [RewardDbLayout.start, hQv] using inv.custody.quoteCloseAuthority
    · simpa only [RewardDbLayout.start, hTv] using inv.custody.targetCloseAuthority
    · simpa only [RewardDbLayout.start, dbByte, hQv] using inv.custody.quoteInitialized
    · simpa only [RewardDbLayout.start, dbByte, hTv] using inv.custody.targetInitialized
    · change dbPubkey d L.quoteVaultKey 0 = dbPubkey d L.cfgKey RewOff.quoteMint
      rw [op1_cfg_pubkey inv fr obs RewOff.quoteMint (by decide)]
      simpa only [dbPubkey, dbWord, hQv] using inv.custody.quoteMint
    · change dbPubkey d L.targetEscrowKey 0 = dbPubkey d L.cfgKey RewOff.targetMint
      rw [op1_cfg_pubkey inv fr obs RewOff.targetMint (by decide)]
      simpa only [dbPubkey, dbWord, hTv] using inv.custody.targetMint
    · change dbOwner d L.targetEscrowKey = dbPubkey d L.cfgKey RewOff.targetTokProg
      rw [fr.owner, op1_cfg_pubkey inv fr obs RewOff.targetTokProg (by decide)]
      exact inv.custody.targetProgram
  exact ⟨hAcc, hRec, hEpBind, hCust⟩

end Percolator.Verify.TypedRewardDbOp1Pres

#print axioms Percolator.Verify.TypedRewardDbOp1Pres.receipt1
#print axioms Percolator.Verify.TypedRewardDbOp1Pres.op1
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbOp1Pres."
