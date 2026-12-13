import Percolator.Verify.TypedMarketSumsTransport
namespace Percolator.Verify.TypedMarketSumsSV
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedMarketSumsTransport Classical TypedSimpleSpecs TypedVaultSpecs AgaveAuto TxCommitFrame TypedSimpleWire
open TypedChainSums.Transport (key_ne_dex)
open Core.SimpleOps Percolator.TypedAccounts PeelFrameAuto WireAuto.CpiBufAuto SymExec SvmPeel FrameAuto
variable {w : TypedWorld} {c post : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}
/-- All seven vault handlers preserve the tracked DEX market-credit sum. -/
theorem vault_preserves_marketSums {o : LiveOp}
    (scope : o ∈ [.depositCollateral, .withdrawCollateral, .depositInsurance, .withdrawInsurance,
      .claimReward, .depositBuffer, .withdrawBuffer])
    (inv : w.Inv c) (h : MarketSums w.progId c w.dexKey) (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    MarketSums w.progId (commitTx c metas signers sPost) w.dexKey := by
  cases o
  all_goals simp at scope
  case' depositCollateral =>
    obtain ⟨b, _, _, _, _, pre, out, _, _⟩ := handleDepositCollateral_complete_noWrap bounds policy w.hProgNe2022 run
    have out := out.1
  case' withdrawCollateral =>
    obtain ⟨b, _, _, _, _, _, pre, out, _, _, _⟩ := handleWithdrawCollateral_complete bounds policy w.hProgNe2022 run
    have out := out.1
  case' depositCollateral | withdrawCollateral =>
    apply preserve h
    · intro k
      by_cases eq : k = b.key 1
      · subst k
        obtain ⟨a, ha, _, hs, _⟩ := out.stateCommit
        exact sized pre.stPresent ha pre.stSize (hs.trans pre.stSize) (by decide)
      · exact vault_frame h22 pre out k eq
    · exact vault_capital inv pre out (by decide) (fun _ => rfl)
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
    apply vault_market h22 inv h pre out link' (fun _ => ⟨rfl, rfl⟩)
    intro eq
    obtain ⟨d, v, hd, _, vault, conserved, hv, hvI, _, _, _, backed, _⟩ := inv
    have rd : b.acct 0 = d := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← eq, hd]
    have oldCon : Conserves (dexOf (b.acct 0)) := rd ▸ conserved
    obtain ⟨da, _, _, _, dr⟩ := out.dexCommit
    obtain ⟨da', ha', hc⟩ := out.conservationCommit oldCon
    have ha : da' = da := Option.some.inj (ha'.symm.trans (by assumption))
    rw [ha, dr] at hc
    have creditBound := MarketSums.market_le_dexMarketCredit h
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
    simp only [dexMarketCredit, marketCredit] at creditBound ⊢
    dsimp only [dexOf, mktOf] at oldCon hc creditBound vbLt ⊢
    simp only [UInt64.toNat_add, UInt64.toNat_sub] at hc ⊢
    omega
/-- All eight lifecycle handlers preserve the tracked DEX market-credit sum. -/
theorem simple_preserves_marketSums {o : LiveOp}
    (scope : o ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio, .startWindDown,
      .resolveMarket, .closeAccount, .setPortfolioMatcher])
    (inv : w.Inv c) (h : MarketSums w.progId c w.dexKey) (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    MarketSums w.progId (commitTx c metas signers sPost) w.dexKey := by
  by_cases init : o = .initDex
  · subst o
    exact initDex_sums inv h bounds policy h22 run
  · obtain ⟨t, run, commit⟩ := simple_default_run (by simpa [List.mem_cons, init] using scope) run
    rw [← commit]
    cases o
    all_goals simp at scope
    all_goals try contradiction
    case updateOracle =>
      obtain ⟨b, a, ha, _⟩ := (oracle_effect bounds run).1
      obtain ⟨_, sz, _, wr, _, mem⟩ := (oracle_effect bounds run).2 b a ha
      obtain ⟨b', fields⟩ := oracle_fields bounds run
      have old : b.tx.acct 0 = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
      apply one_market b.tx 0 (b.allNonDup 0) wr ha sz inv h mem
      exact fields.trans (congrArg mk
        ((Market.readBytes_eq_read_pre b.tx (b.allNonDup 0)
          (by simpa only [old, sz] using Nat.le_refl Market.size.toNat)).symm.trans (congrArg mktOf old)))
    case startWindDown =>
      obtain ⟨b, _, _, ⟨a, ha, _, _, hdr⟩, _⟩ := (startWindDown_effect bounds run).1
      have mem := (startWindDown_effect bounds run).2 b
      apply one_market b.tx 0 (b.allNonDup 0) b.mkt_writable b.mkt_some b.mkt_size inv h mem
      have frame := mem.weaken (span_dirty b.tx 0 (b.allNonDup 0) b.mkt_some b.mkt_size)
      obtain ⟨a', ha', _, _, _, read⟩ := Market.readBytes_commitTx b.tx rfl frame
        (b.allNonDup 0) b.mkt_some (b.mkt_size ▸ Nat.le_refl _) b.mkt_writable
      cases Option.some.inj (ha'.symm.trans ha)
      have hdrMk := congrArg mk hdr
      exact (congrArg mk read).symm.trans hdrMk
    case createMarket =>
      obtain ⟨b, d, m, hd, hm, dl, sm, magic, wi, wj, mem, read, _⟩ := createMarket_effect bounds run
      obtain ⟨b', zero⟩ := create_zero bounds run
      apply two_update b.tx 0 1 (b.allNonDup 0) (b.allNonDup 1) wi wj hd hm dl sm inv h mem
      intro a _ _ _ hr
      change (if w.dexKey = b.dexKey then dexMarketCredit (Dex.read t b.dexData) else _) +
        marketCreditAt w.progId w.dexKey c b.mktKey = _
      have no : ¬ IsMktAcct w.progId m := fun live =>
        (by decide : MAGIC_MARKET ≠ 0) (live.2.2.symm.trans magic)
      have za : marketCredit a = 0 := (congrArg mc hr).trans zero
      rw [credit_lookup hm]
      simp only [no, false_and, ite_false, za, ite_self, read]
      split
      · rename_i eq
        simp only [Chain.acctOrEmpty, eq, hd]
        rfl
      · rfl
    case resolveMarket =>
      -- Dust increases both credits equally. Orphan transfers preserve their exact difference.
      obtain ⟨b, d, m, mid, hd, hm, dl, ml, link, pf, mem, rd, rm, tail⟩ :=
        (resolveMarket_effect bounds run).2
      have fr := (TypedTradeWire1.sweepResolvedDust_frame pf tail).weaken fun _ hx =>
        hx.imp (Core.Kernels.Specs.inFieldSpans_inSpan pf.vd (by decide))
          (Core.Kernels.Specs.inFieldSpans_inSpan pf.vm (by decide))
      apply two_update b.tx 0 1 (b.allNonDup 0) (b.allNonDup 1) b.dex_writable b.mkt_writable
        hd hm dl ml.2.1 inv h ((mem.weaken fun _ => Or.inr).trans_same fr)
      intro a _ own sz hr
      change (if w.dexKey = b.dexKey then dexMarketCredit (Dex.read t b.dexData) else _) +
        marketCreditAt w.progId w.dexKey c b.mktKey = _
      have rmMagic := congrArg Market.magic rm
      have rmDex := congrArg Market.dex rm
      have ident := (TypedTradeWire1.sweepResolvedDust_id pf tail).1.2
      have magic : (mktOf a).magic = (mktOf m).magic :=
        (congrArg Market.magic hr).trans (ident.1.trans rmMagic)
      have dex : (mktOf a).dex = (mktOf m).dex :=
        (congrArg Market.dex hr).trans (ident.2.1.trans rmDex)
      have live : IsMktAcct w.progId a := ⟨own.trans ml.1, sz.trans ml.2.1, magic.trans ml.2.2⟩
      rw [credit_lookup hm]
      simp only [ml, live, true_and, dex, link]
      by_cases eq : w.dexKey = b.dexKey
      · simp only [eq, ite_true, Chain.acctOrEmpty, hd]
        have delta := sweep_delta pf tail
        rw [rd, rm] at delta
        exact (show _ = _ from delta.trans (congrArg (fun m => dexMarketCredit (dexOf d) + mc m) hr.symm))
      · simp only [eq, Ne.symm eq, ite_false, Nat.add_zero]
    case closeAccount =>
      obtain ⟨b, _, ne, _, wi, wj, _, sz, sizes, len, fits, tail⟩ := closeAccount_effect bounds run
      have ni := b.acc_nonDup
      have nj := b.dest_canon_nonDup
      have info := AgaveAuto.readAccDataLen_of_dataFrame (b := b.tx) (i := 0) (dirty := [])
        (s := b.tx.sPre) (MemStackOr.refl _ _) ni
      change (b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset)).toNat = _ at info
      rw [len] at info
      have hs : (b.tx.acct 0).data.size = sz.toNat := info.symm
      have fit4 : 4 ≤ sz.toNat := sizes.elim (· ▸ by decide) (· ▸ by decide)
      have pos : 0 < (b.tx.acct 0).data.size := by omega
      have hold : c.accts b.accKey = some (b.tx.acct 0) := present_of_data_size_pos pos
      obtain ⟨_, mid, mem, lam, magic⟩ := closeTail b.tx ni nj
        (fun eq => ne ((congrArg b.tx.key eq).trans b.dest_canon_key)) wi wj len fits fit4
        b.dest_canon_key tail
      have h4 : 4 ≤ (b.tx.acct 0).data.size := hs ▸ fit4
      have slot := b.tx.slot_info ni
      have keep {x} (hx : inSlotHeaderOrData (b.tx.slotPtr 0) (b.tx.acct 0).data.size x) :
          t.mem x = mid.mem x := by
        have lo := inSlotHeaderOrData_ge_accLo slot.1 slot.2.1 hx
        have sep {j : Fin 3} (hj : b.tx.nonDup j = true) := lamports_avoid b.tx hj (D := fun _ => False)
          (0 : Fin 3).val (Nat.lt_of_lt_of_le (0 : Fin 3).isLt b.tx.hLen) (b.tx.hNonDup 0 ni) id x hx
        exact lam x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide) lo),
          not_or.mpr ⟨sep nj, sep ni⟩⟩)
      have head := b.tx.hdr_unchanged_of_inDirtyDataSlots mem ni
      have valid := FrameAuto.slot_spanValid (FrameAuto.slot_base_span (b := b.tx) (i := 0) (w := 88)
        (by simp [FrameAuto.slotSize, ABI.maxPermittedDataIncrease])) ni
      have hm := (readU32_eq_of_memEqRange (a := b.tx.dataPtr 0) (s1 := t) (s2 := mid)
        (Nat.le_trans (Nat.add_le_add_left fit4 _) (Nat.le_of_lt (b.tx.slot_dataSpanValid_of_eq ni len).2))
        (fun x hx => keep (.inr (.inr ⟨hx.1, Nat.lt_of_lt_of_le hx.2
          (Nat.add_le_add_left h4 _)⟩)))).trans magic
      obtain ⟨a, ha, _, _, _, _, _, read, _⟩ := b.tx.commitTx_dirty_readback _ (i := 0) ni hold wi
        (fun x hx => (keep (.inl hx)).trans ((head.subspan valid (off := 40) (subSz := 32)
          (by decide) x hx).symm)) fun x hx => (keep (.inr (.inl hx))).trans
            ((head.subspan valid (off := 80) (subSz := 8) (by decide) x hx).symm)
      have retired : byteArrayReadU32 a.data 0 = MAGIC_CLOSED := by
        rw [read 0 h4, show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0]
        exact hm
      apply one_pres inv h (avoid_frame bounds (mem.trans_union lam)
        ((SlotsAvoid.of_dirtyDataSlots (b := b.tx) (dirty := (· = b.accKey)) (slots := [0]) fun i hi =>
          congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi))).union
            ((lamports_avoid b.tx nj).union (lamports_avoid b.tx ni))))
        (key_ne_dex b.tx 0 inv hold
          (sizes.elim (fun eq => hs.trans (congrArg UInt64.toNat eq) ▸ by decide)
            (fun eq => hs.trans (congrArg UInt64.toNat eq) ▸ by decide)))
      have ha' : (commitTx c metas signers t).accts b.accKey = some a := ha
      rw [credit_lookup hold, credit_lookup ha']
      have no : ¬ IsMktAcct w.progId a := fun live =>
        (by decide : MAGIC_MARKET ≠ MAGIC_CLOSED) (live.2.2.symm.trans retired)
      simp only [no, false_and, ite_false]
      by_cases live : IsMktAcct w.progId (b.tx.acct 0) ∧ (mktOf (b.tx.acct 0)).dex = w.dexKey
      · simp only [close_zero_market b bounds run hold live.1, ite_self]
      · simp only [live, ite_false]

    case' initPortfolio =>
      obtain ⟨b, _, ⟨a, ha, _, _, hdr, _⟩, _⟩ := (initPortfolio_effect bounds run).1
      obtain ⟨old, ho, sz, _, mem⟩ := (initPortfolio_effect bounds run).2 b
      let idx : Fin 3 := 1
      have nd := b.allNonDup idx
      have ne := key_ne_dex b.tx 1 inv ho (sz ▸ by decide)
    case' setPortfolioMatcher =>
      obtain ⟨b, old, ho, _, _, a, ha, own, sz, hdr, _, _⟩ := (setPortfolioMatcher_effect bounds run).1
      obtain ⟨old', ho', owner, size, magic, mem⟩ := (setPortfolioMatcher_effect bounds run).2 b
      cases Option.some.inj (ho.symm.trans ho')
      have sz := size
      let idx : Fin 2 := 0
      have nd := b.allNonDup idx
      have ne := key_ne_dex b.tx 0 inv ho (sz ▸ by decide)
    all_goals
      apply one_pres inv h (avoid_frame bounds mem
        ((SlotsAvoid.of_dirtyDataSlots (b := b.tx) (dirty := (· = b.pflKey))
          (slots := [idx.val]) fun i hi => congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi))).mono
            (span_dirty b.tx _ nd ho sz))) ne
      exact (sized ho ha sz (by assumption) (by decide)).1
end Percolator.Verify.TypedMarketSumsSV
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketSumsSV."
