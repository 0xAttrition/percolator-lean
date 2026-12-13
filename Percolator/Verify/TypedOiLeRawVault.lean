import Percolator.Verify.TypedOiLeRawBase
import Percolator.Verify.TypedPoolBucketTransport
import LeanSVM.Verify.Hygiene

/-!
# Vault Ops + `InitDex` Preserve `AllMarketsOiLeRaw` (Issue #135)

All 7 vault handlers (`depositCollateral`, `withdrawCollateral`, `depositInsurance`,
`withdrawInsurance`, `claimReward`, `depositBuffer`, `withdrawBuffer`) and `initDex`
preserve `AllMarketsOiLeRaw` (`oiLong <= rawBasisLong` and `oiShort <= rawBasisShort`).
-/

namespace Percolator.Verify.TypedOiLeRawVault

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open TypedMarketSumsTransport Classical TypedSimpleSpecs TypedVaultSpecs AgaveAuto TxCommitFrame
open TypedSimpleWire TypedGenesisNonFlatBacking TypedPoolBucketBase TypedPoolBucketTransport
open TypedOiLeRawBase

variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}

private theorem oiVault_frame {α : Type} {codec : TypedStructCodec α}
    {b : TxSlotBundle c metas signers ix w.progId 7} {src dst mint amount du su sz magic}
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (h : AllMarketsOiLeRaw w.progId w.dexKey c)
    (pre : PreGen codec b sz magic) (out : PostGen codec b src dst mint amount du su hCpi sPost)
    (k : Pubkey) (ne : k ≠ b.key 1) :
    OiKeyOk w.progId w.dexKey (commitTx c metas signers sPost) k := by
  by_cases h0 : k = b.key 0
  · subst k
    obtain ⟨a, ha, _, hs, _⟩ := out.dexCommit
    exact oiKey_of_sized ha (hs.trans pre.dexSize) (by decide)
  have tokPres (i : Fin 7) (hi : i = src ∨ i = dst) :
      OiKeyOk w.progId w.dexKey (commitTx c metas signers sPost) (b.key i) := by
    rcases out.tokProg with hTok1 | hTok22
    · let spl := out.spl hTok1
      rcases hi with rfl | rfl
      · obtain ⟨a, ha, _, sz', _⟩ := spl.srcCommit
        exact oiKey_of_sized ha sz' (by decide)
      · obtain ⟨a, ha, _, sz', _⟩ := spl.dstCommit
        exact oiKey_of_sized ha sz' (by decide)
    · by_cases hOwn : (b.acct i).owner = splToken2022ProgId
      · exact oiKey_of_nonlive fun a' ha' hm => out.tok22NoEsc hTok22 h22 i hi hOwn a' ha' hm.1
      · obtain ⟨hKeep, hKeepN⟩ := out.tok22Keep hTok22 i hi hOwn
        exact oiKey_of_framed h (D := fun x => x ≠ b.key i) ⟨fun _ a hn ha => by
          simp only [ne_eq, Decidable.not_not] at hn
          subst hn
          exact hKeep a ha,
          fun _ hn hNone a' ha' => by
            simp only [ne_eq, Decidable.not_not] at hn
            subst hn
            exact hKeepN hNone a' ha'⟩ (by simp)
  by_cases hs : k = b.key src
  · subst k
    exact tokPres src (.inl rfl)
  by_cases hd : k = b.key dst
  · subst k
    exact tokPres dst (.inr rfl)
  apply oiKey_of_framed h (D := fun k => k = b.key 0 ∨ k = b.key 1 ∨ k = b.key src ∨ k = b.key dst)
  · exact ⟨fun k a hn hp => by
      obtain ⟨a', ha, ho, hd⟩ := out.others k a (fun h => hn (.inl h))
        (fun h => hn (.inr (.inl h))) (fun h => hn (.inr (.inr (.inl h))))
        (fun h => hn (.inr (.inr (.inr h)))) hp
      exact ⟨a', ha, ho, hd⟩,
      fun k hn => out.othersNone k (fun h => hn (.inl h)) (fun h => hn (.inr (.inl h)))
        (fun h => hn (.inr (.inr (.inl h)))) (fun h => hn (.inr (.inr (.inr h))))⟩
  · simp only [h0, ne, hs, hd, or_self, not_false_eq_true]

/-- All seven vault handlers preserve `AllMarketsOiLeRaw`. -/
theorem vault_preserves_oiLeRaw {o : LiveOp}
    (scope : o ∈ [.depositCollateral, .withdrawCollateral, .depositInsurance, .withdrawInsurance,
      .claimReward, .depositBuffer, .withdrawBuffer])
    (h : AllMarketsOiLeRaw w.progId w.dexKey c)
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    AllMarketsOiLeRaw w.progId w.dexKey (commitTx c metas signers sPost) := by
  cases o
  all_goals simp at scope
  case' depositCollateral =>
    obtain ⟨b, _, _, _, _, pre, out, _, _⟩ := handleDepositCollateral_complete_noWrap bounds policy w.hProgNe2022 run
    have out := out.1
  case' withdrawCollateral =>
    obtain ⟨b, _, _, _, _, _, pre, out, _, _, _⟩ := handleWithdrawCollateral_complete bounds policy w.hProgNe2022 run
    have out := out.1
  case' depositCollateral | withdrawCollateral =>
    intro k a ha
    by_cases eq : k = b.key 1
    · subst k
      obtain ⟨a', ha', _, hs, _⟩ := out.stateCommit
      exact oiKey_of_sized ha' (hs.trans pre.stSize) (by decide) a ha
    · exact oiVault_frame h22 h pre out k eq a ha
  case' depositInsurance =>
    obtain ⟨b, _, _, link, _, _, pre, out, _⟩ := handleDepositInsurance_gen_noWrap bounds policy w.hProgNe2022 run
  case' depositBuffer =>
    obtain ⟨b, _, _, link, _, _, pre, out⟩ := handleDepositBuffer_gen bounds policy w.hProgNe2022 run
  case' withdrawInsurance =>
    obtain ⟨b, _, link, _, _, _, _, _, _, pre, out⟩ :=
      handleWithdrawInsurance_gen bounds policy w.hProgNe2022 run
  case' withdrawBuffer =>
    obtain ⟨b, _, link, _, _, _, _, _, _, pre, out⟩ :=
      handleWithdrawBuffer_gen bounds policy w.hProgNe2022 run
  case' claimReward =>
    obtain ⟨b, _, link, _, _, _, _, _, _, pre, out, _⟩ :=
      handleClaimReward_complete bounds policy w.hProgNe2022 run
  all_goals
    intro k a ha
    by_cases eq : k = b.key 1
    · subst k
      obtain ⟨a', ha', _, _, hr⟩ := out.stateCommit
      cases Option.some.inj (ha'.symm.trans ha.1)
      have liveOld : MarketAt w.progId w.dexKey c (b.key 1) (b.acct 1) := by
        refine ⟨pre.stPresent, ⟨pre.stOwner, pre.stSize, pre.stMagic⟩, ?_⟩
        change mktOf a = _ at hr
        have hdex : (mktOf a).dex = (mktOf (b.acct 1)).dex := by
          rw [hr]
          rfl
        exact hdex.symm.trans ha.2.2
      have old := h (b.key 1) (b.acct 1) liveOld
      change mktOf a = _ at hr
      have eqOi : OiRawEq (mktOf (b.acct 1)) (mktOf a) := by
        rw [hr]
        exact ⟨rfl, rfl, rfl, rfl⟩
      exact eqOi.toOiLeRaw old
    · exact oiVault_frame h22 h pre out k eq a ha

/-- `initDex` preserves `AllMarketsOiLeRaw`. -/
theorem oiInitDex_pres (h : AllMarketsOiLeRaw w.progId w.dexKey c)
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (run : LiveOp.initDex.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    AllMarketsOiLeRaw w.progId w.dexKey (commitTx c metas signers sPost) := by
  obtain ⟨b, _, _, _, old, mid, hd, sd, _, wd, wv, vsz, len, mem, header, tail⟩ :=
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
  intro k a ha
  by_cases eqD : k = b.dexKey
  · subst k
    have rd : b.tx.acct 0 = old := AgaveAuto.acctOrEmpty_eq_of_lookup hd
    exact oiKey_of_sized read.lookup (read.data_size_eq.trans (rd ▸ sd)) (by decide) a ha
  by_cases eqV : k = b.vaultPdaKey
  · subst k
    have hSz : 165 < Market.size.toNat := by decide
    cases Option.some.inj (vp.symm.trans ha.1)
    have := ha.2.1.2.1
    omega
  exact oiKey_of_framed h fr (not_or.mpr ⟨eqD, eqV⟩) a ha

#print axioms vault_preserves_oiLeRaw
#print axioms oiInitDex_pres

end Percolator.Verify.TypedOiLeRawVault

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOiLeRawVault."
