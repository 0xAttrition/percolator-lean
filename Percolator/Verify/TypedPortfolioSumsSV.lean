import Percolator.Verify.TypedChainSums
namespace Percolator.Verify.TypedPortfolioSumsSV
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedChainSums.Transport
open Classical
open TypedSimpleSpecs TypedVaultSpecs AgaveAuto TxCommitFrame TypedSimpleWire
variable {w : TypedWorld} {c post : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}

/-- All seven vault handlers preserve the portfolio sum for every tracked DEX. -/
theorem vault_preserves_portfolioSums {o : LiveOp}
    (scope : o ∈ [.depositCollateral, .withdrawCollateral, .depositInsurance, .withdrawInsurance,
      .claimReward, .depositBuffer, .withdrawBuffer])
    (inv : w.Inv c) (h : PortfolioSums w.progId c w.dexKey) (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    PortfolioSums w.progId (commitTx c metas signers sPost) w.dexKey := by
  cases o
  all_goals simp at scope
  case depositInsurance =>
    obtain ⟨b, _, _, _, _, _, pre, out, _⟩ := handleDepositInsurance_gen_noWrap bounds policy w.hProgNe2022 run
    exact vault_market h22 inv h pre out (fun _ => rfl)
  case withdrawInsurance =>
    obtain ⟨b, _, _, _, _, _, _, _, _, pre, out⟩ := handleWithdrawInsurance_gen bounds policy w.hProgNe2022 run
    exact vault_market h22 inv h pre out (fun _ => rfl)
  case claimReward =>
    obtain ⟨b, _, _, _, _, _, _, _, _, pre, out, _⟩ := handleClaimReward_complete bounds policy w.hProgNe2022 run
    exact vault_market h22 inv h pre out (fun _ => rfl)
  case depositBuffer =>
    obtain ⟨b, _, _, _, _, _, pre, out⟩ := handleDepositBuffer_gen bounds policy w.hProgNe2022 run
    exact vault_market h22 inv h pre out (fun _ => rfl)
  case withdrawBuffer =>
    obtain ⟨b, _, _, _, _, _, _, _, _, pre, out⟩ := handleWithdrawBuffer_gen bounds policy w.hProgNe2022 run
    exact vault_market h22 inv h pre out (fun _ => rfl)
  case depositCollateral =>
    obtain ⟨b, auth, _, link, _, pre, out, _, noWrap⟩ :=
      handleDepositCollateral_complete_noWrap bounds policy w.hProgNe2022 run
    have link' : (pflOf (b.acct 1)).dex = b.key 0 :=
      (congrArg PortfolioHeader.dex pre.stRead).trans link
    apply vault_collateral h22 inv h pre out.1 link' (fun _ => ⟨rfl, rfl⟩)
    intro eq
    obtain ⟨d, v, hd, _, vault, conserved, hv, hvI, _, _, _, backed, _⟩ := inv
    have rd : b.acct 0 = d := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← eq, hd]
    have vk : b.key 5 = w.vaultKey := auth.vault.trans
      ((congrArg Dex.vaultPda pre.dexRead.symm).trans (rd ▸ vault))
    have rv : b.acct 5 = v := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, vk, hv]
    have hTok1 : b.key 6 = splTokenProgId :=
      (auth.vaultOwner.symm.trans (congrArg (·.owner) rv)).trans hvI.1
    obtain ⟨_, _, _, _, _, _, _, _, tokenBound, _⟩ := (out.1.spl hTok1).dstCommit
    have capBound : (dexOf d).totalCapital.toNat ≤ (dexOf d).vaultBalance.toNat := by
      unfold DexBucketsConserved at conserved
      omega
    have dexBound : (dexOf (b.acct 0)).totalCapital.toNat + (byteArrayReadU64 ix 1).toNat < 2 ^ 64 := by
      rw [rv] at tokenBound
      rw [rd]
      omega
    simp only [portfolioCredit, pflOf, MathAuto.toNat_add_eq dexBound, MathAuto.toNat_add_eq noWrap]
    omega
  case withdrawCollateral =>
    obtain ⟨b, _, _, funded, _, _, pre, out, _, link, _⟩ :=
      handleWithdrawCollateral_complete bounds policy w.hProgNe2022 run
    have link' : (pflOf (b.acct 1)).dex = b.key 0 :=
      (congrArg PortfolioHeader.dex pre.stRead).trans link
    apply vault_collateral h22 inv h pre out.1 link' (fun _ => ⟨rfl, rfl⟩)
    intro eq
    have pf : PortfolioAt w.progId w.dexKey c (b.key 1) (b.acct 1) :=
      ⟨pre.stPresent, ⟨pre.stOwner, pre.stSize, pre.stMagic⟩, link'.trans eq.symm⟩
    have cap := h.portfolio_le_totalCapital pf
    have rd : c.acctOrEmpty w.dexKey = b.acct 0 := by
      simp only [eq, Chain.acctOrEmpty, pre.dexPresent]
    have enough : (byteArrayReadU64 ix 1).toNat ≤ (pflOf (b.acct 1)).capital.toNat := by
      have read : pflOf (b.acct 1) = PortfolioHeader.read b.sPre (b.dataPtr 1) := pre.stRead
      rw [read]
      exact UInt64.le_iff_toNat_le.mp funded
    rw [rd] at cap
    have dexEnough : (byteArrayReadU64 ix 1).toNat ≤ (dexOf (b.acct 0)).totalCapital.toNat := by
      unfold portfolioCredit at cap
      omega
    simp only [portfolioCredit, MathAuto.toNat_sub_eq dexEnough, MathAuto.toNat_sub_eq enough]
    omega

/-- All eight lifecycle handlers preserve the portfolio sum. -/
theorem simple_preserves_portfolioSums {o : LiveOp}
    (scope : o ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio, .startWindDown,
      .resolveMarket, .closeAccount, .setPortfolioMatcher])
    (inv : w.Inv c) (h : PortfolioSums w.progId c w.dexKey) (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    PortfolioSums w.progId (commitTx c metas signers sPost) w.dexKey := by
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
      exact market_pres b.tx 0 (b.allNonDup 0) wr ha sz inv h mem
    case startWindDown =>
      obtain ⟨b, _, _, _, _⟩ := (startWindDown_effect bounds run).1
      exact market_pres b.tx 0 (b.allNonDup 0) b.mkt_writable b.mkt_some b.mkt_size inv h
        ((startWindDown_effect bounds run).2 b)
    case createMarket =>
      obtain ⟨b, d, m, hd, hm, dl, sm, _, wi, wj, mem, read, _⟩ := createMarket_effect bounds run
      exact dex_market_pres b.tx 0 1 (b.allNonDup 0) (b.allNonDup 1) wi wj hd hm dl sm inv h mem
        (by change (Dex.read t b.dexData).totalCapital = _
            rw [read])
    case resolveMarket =>
      obtain ⟨b, d, m, mid, hd, hm, dl, ml, _, pf, mem, read, _, tail⟩ :=
        (resolveMarket_effect bounds run).2
      have fr := (TypedTradeWire1.sweepResolvedDust_frame pf tail).weaken fun _ hx =>
        hx.imp (Core.Kernels.Specs.inFieldSpans_inSpan pf.vd (by decide))
          (Core.Kernels.Specs.inFieldSpans_inSpan pf.vm (by decide))
      exact dex_market_pres b.tx 0 1 (b.allNonDup 0) (b.allNonDup 1) b.dex_writable b.mkt_writable
        hd hm dl ml.2.1 inv h ((mem.weaken fun _ => Or.inr).trans_same fr)
        ((sweep_capital pf tail).trans (congrArg Dex.totalCapital read))
    case initPortfolio =>
      obtain ⟨b, _, ⟨a, ha, _, _, hdr, _⟩, _⟩ := (initPortfolio_effect bounds run).1
      obtain ⟨old, ho, sz, magic, mem⟩ := (initPortfolio_effect bounds run).2 b
      apply one_pres inv h (avoid_frame bounds mem
        ((SlotsAvoid.of_dirtyDataSlots (b := b.tx) (dirty := (· = b.pflKey)) (slots := [1]) fun i hi =>
          congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi))).mono
            (span_dirty b.tx 1 (b.allNonDup 1) ho sz)))
        (key_ne_dex b.tx 1 inv ho (sz ▸ by decide))
      have notLive : ¬ IsPflAcct w.progId old := fun hl =>
        (by decide : MAGIC_PORTFOLIO ≠ 0) (hl.2.2.symm.trans magic)
      have zero : portfolioCredit a = 0 := by
        simp only [portfolioCredit, pflOf, hdr]
        rfl
      simp only [credit_lookup ho, credit_lookup ha, notLive, false_and, ite_false, zero, ite_self]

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
      have no : ¬ IsPflAcct w.progId a := fun live =>
        (by decide : MAGIC_PORTFOLIO ≠ MAGIC_CLOSED) (live.2.2.symm.trans retired)
      simp only [no, false_and, ite_false]
      by_cases live : IsPflAcct w.progId (b.tx.acct 0) ∧ (pflOf (b.tx.acct 0)).dex = w.dexKey
      · simp only [close_zero b bounds run hold live.1, ite_self]
      · simp only [live, ite_false]

    case setPortfolioMatcher =>
      obtain ⟨b, old, ho, _, _, a, ha, own, sz, hdr, _, _⟩ := (setPortfolioMatcher_effect bounds run).1
      obtain ⟨old', ho', owner, size, magic, mem⟩ := (setPortfolioMatcher_effect bounds run).2 b
      cases Option.some.inj (ho.symm.trans ho')
      apply one_pres inv h (avoid_frame bounds mem
        ((SlotsAvoid.of_dirtyDataSlots (b := b.tx) (dirty := (· = b.pflKey)) (slots := [0]) fun i hi =>
          congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi))).mono
            (span_dirty b.tx 0 (b.allNonDup 0) ho size)))
        (key_ne_dex b.tx 0 inv ho (size ▸ by decide))
      apply (pair ho ha ?_ ?_).1
      · simp only [IsPflAcct, pflOf, hdr, own, owner, sz, size,
          show PflOff.size.toNat = portfolioLayout.totalSize.toNat from rfl]
      · simp only [portfolioCredit, pflOf, hdr]

end Percolator.Verify.TypedPortfolioSumsSV
open Lean Elab Command in
local elab "#audit_namespace " ns:str : command => liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace ns.getString
#audit_namespace "Percolator.Verify.TypedPortfolioSumsSV."
