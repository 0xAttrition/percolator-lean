import Percolator.Verify.TypedPoolBucketTransport

/-!
# Vault Ops + `InitDex` Preserve `PoolBucketSum` (Issue #136)

All 7 vault handlers (`depositCollateral`, `withdrawCollateral`, `depositInsurance`,
`withdrawInsurance`, `claimReward`, `depositBuffer`, `withdrawBuffer`) and `initDex`
preserve `PoolBucketSum kind` for both `kind = 0` (insurance) and `kind ≠ 0` (buffer).
-/

namespace Percolator.Verify.TypedPoolBucketVault

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedMarketSumsTransport Classical TypedSimpleSpecs TypedVaultSpecs AgaveAuto TxCommitFrame TypedSimpleWire
open TypedGenesisNonFlatBacking TypedPoolBucketBase TypedPoolBucketTransport

variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}

/-- All seven vault handlers preserve `PoolBucketSum kind`. -/
theorem vault_preserves_poolBucketSum {kind : UInt8} {o : LiveOp}
    (scope : o ∈ [.depositCollateral, .withdrawCollateral, .depositInsurance, .withdrawInsurance,
      .claimReward, .depositBuffer, .withdrawBuffer])
    (inv : w.Inv c) (h : PoolBucketSum kind w.progId c w.dexKey)
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    PoolBucketSum kind w.progId (commitTx c metas signers sPost) w.dexKey := by
  cases o
  all_goals simp at scope
  case' depositCollateral =>
    obtain ⟨b, _, _, _, _, pre, out, _, _⟩ := handleDepositCollateral_complete_noWrap bounds policy w.hProgNe2022 run
    have out := out.1
  case' withdrawCollateral =>
    obtain ⟨b, _, _, _, _, _, pre, out, _, _, _⟩ := handleWithdrawCollateral_complete bounds policy w.hProgNe2022 run
    have out := out.1
  case' depositCollateral | withdrawCollateral =>
    apply pbPreserve h
    · intro k
      by_cases eq : k = b.key 1
      · subst k
        obtain ⟨a, ha, _, hs, _⟩ := out.stateCommit
        exact pbSized pre.stPresent ha pre.stSize (hs.trans pre.stSize) (by decide)
      · exact pbVault_frame h22 pre out k eq
    · exact pbVault_capital inv pre out (by decide) (fun _ => rfl)
  case' depositInsurance =>
    obtain ⟨b, auth, _, link, _, _, pre, out, _⟩ := handleDepositInsurance_gen_noWrap bounds policy w.hProgNe2022 run
  case' depositBuffer =>
    obtain ⟨b, auth, _, link, _, _, pre, out⟩ := handleDepositBuffer_gen bounds policy w.hProgNe2022 run
  case' withdrawInsurance =>
    obtain ⟨b, _, link, _, _, _, enough, _, vaultEnough, pre, out⟩ :=
      handleWithdrawInsurance_gen bounds policy w.hProgNe2022 run
  case' withdrawBuffer =>
    obtain ⟨b, _, link, _, _, _, enough, _, vaultEnough, pre, out⟩ :=
      handleWithdrawBuffer_gen bounds policy w.hProgNe2022 run
  case' claimReward =>
    obtain ⟨b, _, link, _, _, _, enough, _, vaultEnough, pre, out, _⟩ :=
      handleClaimReward_complete bounds policy w.hProgNe2022 run
  all_goals
    have link' : (mktOf (b.acct 1)).dex = b.key 0 := (congrArg Market.dex pre.stRead).trans link
    apply pbVault_market h22 inv h pre out link' (fun _ => ⟨rfl, rfl⟩)
    intro eq
    obtain ⟨d, v, hd, _, vault, conserved, hv, hvI, _, _, _, backed, _⟩ := inv
    have rd : b.acct 0 = d := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← eq, hd]
    have oldCon : Conserves (dexOf (b.acct 0)) := rd ▸ conserved
    obtain ⟨da, _, _, _, dr⟩ := out.dexCommit
    obtain ⟨da', ha', hc⟩ := out.conservationCommit oldCon
    have ha : da' = da := Option.some.inj (ha'.symm.trans (by assumption))
    rw [ha, dr] at hc
    have creditBound := PoolBucketSum.market_le_dexTotal h
      (show MarketAt w.progId w.dexKey c (b.key 1) (b.acct 1) from
        ⟨pre.stPresent, ⟨pre.stOwner, pre.stSize, pre.stMagic⟩, link'.trans eq.symm⟩)
    have read : c.acctOrEmpty w.dexKey = b.acct 0 := by
      simp only [eq, Chain.acctOrEmpty, pre.dexPresent]
    rw [read] at creditBound
  case' depositInsurance | depositBuffer =>
    have vk : b.key 5 = w.vaultKey := auth.vault.trans
      ((congrArg Dex.vaultPda pre.dexRead.symm).trans (rd ▸ vault))
    have rv : b.acct 5 = v := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, vk, hv]
    have hTok1 : b.key 6 = splTokenProgId :=
      (auth.vaultOwner.symm.trans (congrArg (·.owner) rv)).trans hvI.1
    obtain ⟨_, _, _, _, _, _, _, _, tokenBound, _⟩ := (out.spl hTok1).dstCommit
    rw [rv] at tokenBound
    have vb : (dexOf (b.acct 0)).vaultBalance.toNat + (byteArrayReadU64 ix 1).toNat < 2 ^ 64 := by
      rw [rd]
      omega
    dsimp only [dexOf] at vb
  case' withdrawInsurance | withdrawBuffer | claimReward =>
    replace enough := UInt64.le_iff_toNat_le.mp enough
    have mr : Market.read b.sPre (b.dataPtr 1) = mktOf (b.acct 1) := pre.stRead.symm
    rw [mr] at enough
    try rw [mr] at vaultEnough hc ⊢
    dsimp only [mktOf, dexOf] at enough vaultEnough
  all_goals
    have vbLt := (dexOf (b.acct 0)).vaultBalance.toNat_lt
    simp only [Conserves] at oldCon hc
    dsimp only [dexPoolTotal, poolCredit, mktPool, dexOf, mktOf] at oldCon hc creditBound vbLt ⊢
  all_goals cases h0 : (kind == 0)
  all_goals simp only [h0, Bool.false_eq_true, ↓reduceIte] at creditBound
  all_goals simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals simp only [UInt64.toNat_add, UInt64.toNat_sub] at hc ⊢
  all_goals omega

theorem pbInitDex_sums {kind : UInt8} (inv : w.Inv c) (h : PoolBucketSum kind w.progId c w.dexKey)
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (run : LiveOp.initDex.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    PoolBucketSum kind w.progId (commitTx c metas signers sPost) w.dexKey := by
  obtain ⟨b, _, _, _, old, mid, hd, sd, mg, wd, wv, vsz, len, mem, header, tail⟩ :=
    initDex_effect bounds policy (Or.inr ⟨w.hProgNe2022, h22⟩) (fun h => initDex_unpack_default h) run
  have nd := b.allNonDup
  have tailHead : AccMemUnchanged mid sPost (b.tx.slotPtr 0) 88 := by
    apply tail.accMemUnchanged ((WireAuto.CpiBufAuto.inAccMem_slot (nd 0)).spanValid (by
      change 88 ≤ 88 + _ + _
      omega))
    intro x hx hit
    exact (Nat.not_le_of_lt hx.2)
      (dataPtr_toNat_of_lt (FrameAuto.header_end_lt (b := b.tx) (nd 0)) ▸ hit.1)
  have read : SlotReadback b.tx sPost 0 := (readback_of_header ⟨nd 0, wd⟩ (header.trans tailHead)).1
  have full := (tail.weaken (TypedMarketSumsTransport.span_dirty b.tx 0 (nd 0) hd sd)).weaken
    fun _ => b.tx.inDirtyDataSlots_sub_inDirtySlots
  have same := (b.tx.slot_unchanged_of_memStackOr full (nd 3) (by decide)).1.readU64
    (off := ABI.accDataLenOffset) (b.tx.slot_spanValid (nd 3)).2 (vsz ▸ by decide)
  have len' : (sPost.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset)).toNat ≤ 165 := by
    change mid.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) =
      sPost.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) at same
    have h165 : (165 : UInt64).toNat = 165 := rfl
    have hLe := UInt64.le_iff_toNat_le.mp len
    rw [← same]
    omega
  have vp : (commitTx c metas signers sPost).accts b.vaultPdaKey = some
      (readChainAcctFromSlot sPost b.vaultPdaKey (b.tx.slotPtr 3) (b.tx.acct 3).executable) :=
    commitTx_writable_at_slot c metas signers sPost wv
      (Nat.lt_of_lt_of_le (3 : Fin 6).isLt b.tx.hLen) rfl (b.tx.hNonDup 3 (nd 3))
  have vpost : (readChainAcctFromSlot sPost b.vaultPdaKey (b.tx.slotPtr 3)
      (b.tx.acct 3).executable).data.size ≤ 165 := by
    rw [readChainAcctFromSlot_size]
    exact len'
  let D k := k = b.dexKey ∨ k = b.vaultPdaKey
  have inside : FrameAuto.WithinSlot b.tx 3 (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 :=
    FrameAuto.slot_subspan (nd 3)
      (by simp [FrameAuto.slotSize, ABI.accOwnerOffset, ABI.maxPermittedDataIncrease])
  have avoidD : SlotsAvoid c metas signers D (inSpan b.dexData Dex.size) :=
    (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0]) fun i hi =>
      Or.inl (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi)))).mono
        (TypedMarketSumsTransport.span_dirty b.tx 0 (nd 0) hd sd)
  have avoidV : SlotsAvoid c metas signers D (inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213) :=
    (SlotsAvoid.of_dirtySlots (b := b.tx) (slots := [3]) fun i hi =>
      Or.inr (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi)))).mono fun _ hit =>
        ⟨3, by decide, nd 3, slot_contains_span inside hit⟩
  have fr := TypedMarketSumsTransport.avoid_frame bounds (mem.trans tail)
    (((lamports_avoid b.tx (nd 1)).union avoidV).union avoidD)
  have neD : w.dexKey ≠ b.dexKey := by
    obtain ⟨d, _, hd', live, _⟩ := inv
    intro eq
    cases Option.some.inj (hd.symm.trans (eq ▸ hd'))
    exact (by decide : MAGIC_DEX ≠ 0) (live.2.2.symm.trans mg)
  have neV : w.dexKey ≠ b.vaultPdaKey := by
    obtain ⟨d, _, hd', live, _⟩ := inv
    intro eq
    have hv : c.accts b.vaultPdaKey = some d := eq ▸ hd'
    have rd : b.tx.acct 3 = d := AgaveAuto.acctOrEmpty_eq_of_lookup hv
    exact (by decide : (0 : Nat) ≠ Dex.size.toNat) (vsz.symm.trans (rd ▸ live.2.1))
  apply pbPreserve h
  · intro k
    by_cases eqD : k = b.dexKey
    · subst k
      have rd : b.tx.acct 0 = old := AgaveAuto.acctOrEmpty_eq_of_lookup hd
      exact pbSized hd read.lookup sd (read.data_size_eq.trans (rd ▸ sd)) (by decide)
    by_cases eqV : k = b.vaultPdaKey
    · subst k
      apply pbNonlive_key
      · intro a ha hl
        have rd : b.tx.acct 3 = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
        exact (by decide : (0 : Nat) ≠ Market.size.toNat) (vsz.symm.trans (rd ▸ hl.2.1))
      · intro a ha hl
        have hSz : 165 < Market.size.toNat := by decide
        cases Option.some.inj (vp.symm.trans ha)
        have := hl.2.1
        omega
    · exact pbFramed fr (not_or.mpr ⟨eqD, eqV⟩)
  · obtain ⟨d, _, hd', _⟩ := inv
    obtain ⟨d', hp, _, bytes⟩ := fr.present _ _ (not_or.mpr ⟨neD, neV⟩) hd'
    simp only [Chain.acctOrEmpty, hp, hd', dexOf, bytes]

#print axioms vault_preserves_poolBucketSum
#print axioms pbInitDex_sums

end Percolator.Verify.TypedPoolBucketVault

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedPoolBucketVault."
