import Percolator.Verify.TypedVaultLpTakeoverCert

/-! Compiled Core Op 12 (`handleLiquidate`) takeover-keeper delta and foreign-account frame (Issue #131). -/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpTakeoverCore

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreExactRules
open Percolator.Verify.TypedKernelInvPfl Percolator.Verify.TypedTradeWire1
open Percolator.Verify.TypedTradeWire2 Percolator.Verify.TypedLiqPhases
open Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedLiqId Percolator.Verify.TypedLiqEnv4
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedVaultLpMode1Pres
open Percolator.Verify.TypedVaultLpTakeoverCert
open LeanSVM.Verify.AgaveAuto (acctOrEmpty_eq_of_lookup)
open LeanSVM.Verify.TxCommitFrame (readback_of_header)

private theorem mode1KeeperReadback {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {ownerKey lpPflKey : Pubkey} {pre : ChainAcct} {cpi : VerifyCpiHandler}
    {sFee post : SvmState} {b : TxSlotBundle c metas signers ix w.progId 7}
    {b8 : TxSlotBundle c metas signers ix w.progId 8}
    (liveP : IsPflAcct w.progId pre) (dexP : (pflOf pre).dex = w.dexKey)
    (ownP : (pflOf pre).owner = ownerKey) (hIs7 : lpPflKey = b8.key 7)
    (eQ : c.accts (b8.key 7) = some pre) (ts : TakerSlots b8 sFee)
    (hdrQ : pflOf pre = PortfolioHeader.read sFee (b8.dataPtr 7))
    (hDM7 : DMId sFee post (b.dataPtr 0) (b.dataPtr 1) (b8.dataPtr 7))
    (hOM7 : PflOwnerMatcherKept (b8.dataPtr 7) sFee post)
    (hIm7 : (PortfolioHeader.read post (b8.dataPtr 7)).totalIm.toNat ≤
      (PortfolioHeader.read post (b8.dataPtr 7)).capital.toNat +
      (PortfolioHeader.read post (b8.dataPtr 7)).totalLockedMm.toNat)
    (agree6 : ∀ x, (b.slotPtr 6).toNat ≤ x.toNat → sFee.mem x = (b.sPreCpi cpi).mem x)
    (hTailF : MemStackOr sFee post (DirtyData b ([0, 1, 2] ++ [7]))) :
    ∃ after, (commitTx c metas signers post).accts lpPflKey = some after ∧
      OpenPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers post) lpPflKey ∧
      (pflOf after).matcherCtx = (pflOf pre).matcherCtx ∧
      (pflOf after).totalIm.toNat ≤ (pflOf after).capital.toNat + (pflOf after).totalLockedMm.toNat := by
  have h8 := b8.hLen
  have hdrFee7 : AccMemUnchanged b.sPre sFee (b8.slotPtr 7) 88 := fun x hx =>
    (agree6 x (Nat.le_trans (slotPtr_mono b (by decide : 6 ≤ 7) (by omega)) hx.1)).symm
  have hdrTail7 : AccMemUnchanged sFee post (b8.slotPtr 7) 88 := fun x hx =>
    (mem_clean (ds1 := []) (hTailF.weaken fun _ => Or.inl ∘ Or.inl)
      (by omega) (b8.hNonDup 7 ts.canonical) nofun (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
  have rb7 := (readback_of_header (b := b8) (i := 7) ⟨ts.canonical, ts.writable⟩
    (fun x hx => (hdrFee7 x hx).trans (hdrTail7 x hx))).1
  have hOrig7 : b8.acct 7 = pre := acctOrEmpty_eq_of_lookup eQ
  obtain ⟨read7, _⟩ := rb7.readArray portfolioLayout
    (Nat.le_of_eq ((congrArg (·.data.size) hOrig7).trans liveP.2.1).symm)
  let after := (commitTx c metas signers post).acctOrEmpty (b8.key 7)
  have hRd : pflOf after = PortfolioHeader.read post (b8.dataPtr 7) := read7
  have hLk : (commitTx c metas signers post).accts lpPflKey = some after := hIs7 ▸ rb7.lookup
  have hOwn : (pflOf after).owner = ownerKey :=
    (congrArg PortfolioHeader.owner hRd).trans (hOM7.1.trans ((congrArg PortfolioHeader.owner hdrQ.symm).trans ownP))
  have hCtx : (pflOf after).matcherCtx = (pflOf pre).matcherCtx :=
    (congrArg PortfolioHeader.matcherCtx hRd).trans (hOM7.2.trans (congrArg PortfolioHeader.matcherCtx hdrQ.symm))
  have hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers post) lpPflKey :=
    ⟨after, hLk, ⟨rb7.owner_eq.trans (hOrig7.symm ▸ liveP.1), rb7.data_size_eq.trans (hOrig7.symm ▸ liveP.2.1),
      (congrArg PortfolioHeader.magic hRd).trans
        (hDM7.2.2.2.1.trans ((congrArg PortfolioHeader.magic hdrQ.symm).trans liveP.2.2))⟩,
      (congrArg PortfolioHeader.dex hRd).trans
        (hDM7.2.2.2.2.trans ((congrArg PortfolioHeader.dex hdrQ.symm).trans dexP)), hOwn⟩
  exact ⟨after, hLk, hOpen, hCtx, hRd.symm ▸ hIm7⟩

/-- Compiled Core Op 12 (`handleLiquidate`) with `lpPflKey ≠ victim`: explicitly ALLOWS
`ownerKey = vaultAuthPda ∈ signers` and `lpPflKey` writable in slot 7, proves `w.Inv`, either
data/owner stutter or `TakeoverKeeperDelta` on `lpPflKey`, AND `owner`/`data` preservation of every
foreign-program account (`owner ∉ {w.progId, splTokenProgId, splToken2022ProgId}`). -/
theorem core_liquidate_takeover_keeper_delta
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey lpPflKey : Pubkey} {pre : ChainAcct}
    {cpi : VerifyCpiHandler} {post : SvmState}
    (hInv : w.Inv c) (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c lpPflKey)
    (lookup : c.accts lpPflKey = some pre) (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave w.progId cpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId cpi)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (hScope : w.VaultSeedScope .liquidate metas)
    (hProgNeSpl : w.progId ≠ splTokenProgId)
    (run : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post)
    (hNotVictim : ∀ b : TxSlotBundle c metas signers ix w.progId 7, lpPflKey ≠ b.key 2) :
    let c' := commitTx c metas signers post
    w.Inv c' ∧
    (∃ after, c'.accts lpPflKey = some after ∧
      ((after.owner = pre.owner ∧ after.data = pre.data) ∨
        TakeoverKeeperDelta w ownerKey lpPflKey c c' pre after)) ∧
    (∀ fk fa, c.accts fk = some fa →
      fa.owner ≠ w.progId → fa.owner ≠ splTokenProgId → fa.owner ≠ splToken2022ProgId →
      ∃ fa', c'.accts fk = some fa' ∧ fa'.owner = fa.owner ∧ fa'.data = fa.data) := by
  have hInvPost := handleLiquidate_pres w c metas signers ix cpi post bounds hInv policy h22 hSig run hScope
  have hSp0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId cpi
    (k := 2048) (by omega)
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB,
    slotIdx, curSlot, mid, sf, freshCtx, sIn, sSettle, sFresh, hP⟩ := liq_prefix_state hSp0
      (fun _ _ _ _ _ _ _ _ _ hu hc hm hp =>
        (liquidation_accounts bounds cpi hu hc hm hp).choose_spec.choose_spec.1) run
  obtain ⟨hU, hN, hDMP, hMD, hPD, hVM, _, _, hi, _, _, _, hIn, hLoc, hSettle, hFr, hStAll, _,
    liqFee, sFeeIn, sFee, hSt, hMP, hLe, _, hFeeBlk, hTail⟩ := hP
  obtain ⟨b, P, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
    liquidation_accounts bounds cpi hU hDMP hMD hPD
  have hSpIn : StackRoom sIn 56 := StackStep.room_after (need := 56) (k := 40) (hSp0.mono (by omega)) hIn.2
  have hA := (findLegLoop_spec (h := hLoc)).2.elim (·.2.2.1.1) fun h => absurd (h.1 ▸ hi) (by decide)
  obtain ⟨c2, _, hact⟩ := o13_settle_cert pf hi hSpIn hA hSettle
  have hMem : MemStackOr sSettle sFeeIn (fun _ => False) := MemStackOr.trans_same hFr.1 hSt.2.1
  obtain ⟨hHdr, hLeg⟩ := pfl_read_frame pf hMem (fun _ _ bad => bad)
  have hAct : (Leg.read sFeeIn (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) slotIdx)).active ≠ 0 := by
    rw [hLeg slotIdx hi, hact]
    exact hA
  have cert := ((o13_stack_cert pf hIn.1).trans c2).trans (o13_stack_cert pf hMem)
  have roomFee : StackRoom sFeeIn (448 + 456) :=
    StackStep.room_after (k := 336 + 56) (hSp0.mono (by omega)) (hStAll.trans hSt.1)
  have hCap2 := congrArg PortfolioHeader.capital hHdr
  have hLk2 := congrArg Leg.lockedMm (hLeg slotIdx hi)
  obtain ⟨dsS, _, FS⟩ := fee_stage P pf hnd hInv policy h22 hSig hScope hi roomFee cert hAct
    hCap2 hLk2 hMP hLe hVM hFeeBlk
  have fKeep := feeBlock_foreign_keep P pf hnd policy hi roomFee cert hCap2 hLk2 hMP hLe hVM hFeeBlk
  have fKeepAt {k : Pubkey} {a : ChainAcct} (hk : c.accts k = some a)
      (hS : a.owner ≠ splTokenProgId) (h2 : a.owner ≠ splToken2022ProgId) :
      ∀ j : Fin 7, j.val ∈ dsS → b.key j = k →
        ∀ x, (inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
            inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) →
          sFee.mem x = b.sPre.mem x := fun j hIn eq x hx =>
    have hEqJ : b.acct j = a := acctOrEmpty_eq_of_lookup (eq ▸ hk)
    fKeep j ((FS.hdsS j.val hIn).imp Fin.ext Fin.ext) (hEqJ.symm ▸ hS) (hEqJ.symm ▸ h2) x hx
  have ne012 {k : Pubkey} {a : ChainAcct} (hk : c.accts k = some a) (ho : a.owner ≠ w.progId) :
      k ≠ b.key 0 ∧ k ≠ b.key 1 ∧ k ≠ b.key 2 :=
    ⟨fun eq => ho (Option.some.inj ((eq ▸ hk).symm.trans P.hD) ▸ P.ownD),
     fun eq => ho (Option.some.inj ((eq ▸ hk).symm.trans P.hM) ▸ P.ownM),
     fun eq => ho (Option.some.inj ((eq ▸ hk).symm.trans P.hP) ▸ P.ownP)⟩
  obtain ⟨oldP, oldLk, liveP, dexP, ownP⟩ := id hOpen
  cases Option.some.inj (oldLk.symm.trans lookup)
  have lpNe0 : lpPflKey ≠ b.key 0 := fun eq =>
    (by decide : MAGIC_DEX ≠ MAGIC_PORTFOLIO)
      (P.magD.symm.trans (Option.some.inj ((eq ▸ lookup).symm.trans P.hD) ▸ liveP.2.2))
  have lpNe1 : lpPflKey ≠ b.key 1 := fun eq =>
    (by decide : MAGIC_MARKET ≠ MAGIC_PORTFOLIO)
      (P.magM.symm.trans (Option.some.inj ((eq ▸ lookup).symm.trans P.hM) ▸ liveP.2.2))
  have lpNe2 : lpPflKey ≠ b.key 2 := hNotVictim b
  by_cases hm1 : mode = 1
  · subst hm1
    obtain ⟨hn9, lq, lo, hlq, _, hG, oi, rest⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ hTail
    have agree6 := FS.agree6 hnd
    have h0NotDs : 0 ∉ dsS := fun m => by
      rcases FS.hdsS 0 m with h | h
      all_goals exact absurd h (by decide)
    have feeHdr0 : AccMemUnchanged b.sPre sFee (b.slotPtr 0) 88 := fun _ hx =>
      (mem_clean FS.foot (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 0 (hnd 0))
        h0NotDs (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
    obtain ⟨b8, rfl, ts⟩ := takeover_accounts bounds cpi b hnd agree6
      (b.slot_hdr_info_of_unchanged (hnd 0) feeHdr0).1 hN hn9 pf (size_le P.hD P.szD)
      (size_le P.hM P.szM) (size_le P.hP P.szP) hlq hG
    obtain ⟨oQ, eQ, typedQ, hdrQ, _⟩ := ts.account
    have zQ : oQ.data.size = PflOff.size.toNat := portfolioLayout_totalSize ▸ typedQ.2.1
    obtain ⟨hU2, _, _, _, _⟩ := mode1_rest pf hi ts.frame FS.room rest
    obtain ⟨hOM7, hIm7⟩ := mode1Rest_keeper_owner_matcher_im pf hi ts.frame FS.room rest
    have victimF {x : Ptr} (h : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) :
        DirtyData b [0, 1, 2, 7] x :=
      let ⟨j, hj, m, nj, span⟩ := dirty_lift (pflFoot_inDirty b hnd P h)
      ⟨j, hj, List.mem_append_left [7] m, nj, span⟩
    have hTailF : MemStackOr sFee post (DirtyData b ([0, 1, 2] ++ [7])) :=
      hU2.2.2.2.weaken fun x hx => hx.elim victimF fun h =>
        h.elim (victimF ∘ .inl) fun h => h.elim (victimF ∘ .inr ∘ .inl)
          (span7_dirty b8 ts.canonical (acctOrEmpty_eq_of_lookup eQ ▸ zQ))
    have hFor : ∀ fk fa, c.accts fk = some fa →
        fa.owner ≠ w.progId → fa.owner ≠ splTokenProgId → fa.owner ≠ splToken2022ProgId →
        ∃ fa', (commitTx c metas signers post).accts fk = some fa' ∧
          fa'.owner = fa.owner ∧ fa'.data = fa.data := fun fk fa hfk hNeP hNeS hNe22 =>
      commitDataClean FS.hdsS FS.foot hfk hTailF
        (fun j _ mem eq => by
          obtain ⟨h0, h1, h2⟩ := ne012 hfk hNeP
          rcases (by simpa using mem : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 7) with rfl | rfl | rfl | rfl
          · exact h0 eq.symm
          · exact h1 eq.symm
          · exact h2 eq.symm
          · exact hNeP (Option.some.inj ((eq.symm ▸ hfk).symm.trans eQ) ▸ typedQ.1))
        (fKeepAt hfk hNeS hNe22)
    refine ⟨hInvPost.1, ?_, hFor⟩
    by_cases hIs7 : lpPflKey = b8.key 7
    · have hPreQ : pre = oQ := Option.some.inj ((hIs7 ▸ lookup).symm.trans eQ)
      subst hPreQ
      obtain ⟨after, hLkA, hOpenPost, hCtxA, hImA⟩ :=
        mode1KeeperReadback liveP dexP ownP hIs7 eQ ts hdrQ hU2.2.1 hOM7 hIm7 agree6 hTailF
      obtain ⟨d0, m0, v0, l0, mi0, va0, tp0, sl0, p0, mo0, si0, nn0, rq0, rb0, idx0, slt0, md0,
        sf0, fc0, sI0, sSe0, sD0, sFr0, hHd0, _, hTr0, hFee0⟩ :=
        liquidation_trigger_fee_and_bound hSp0 (fun _ _ _ _ _ _ _ _ _ hu _ => by
          cases hU.symm.trans hu
          exact pf) run
      exact ⟨after, hLkA, Or.inr (.mk lookup hLkA hOpenPost hCtxA hImA metas signers ix cpi post rfl
        (.mk b lpNe2.symm run d0 m0 v0 l0 mi0 va0 tp0 sl0 p0 mo0 si0 nn0 rq0 rb0
          idx0 slt0 md0 sf0 fc0 sI0 sSe0 sD0 sFr0 hHd0 hTr0 (liquidation_exact_fee_bounded _ _ _ _)))⟩
    · obtain ⟨a', ha', ho, hd⟩ := commitDataClean FS.hdsS FS.foot lookup hTailF
        (fun j _ mem eq => by
          rcases (by simpa using mem : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 7) with rfl | rfl | rfl | rfl
          · exact lpNe0.symm eq
          · exact lpNe1.symm eq
          · exact lpNe2.symm eq
          · exact hIs7 eq.symm)
        (fKeepAt lookup (liveP.1 ▸ hProgNeSpl) (liveP.1 ▸ w.hProgNe2022))
      exact ⟨a', ha', Or.inl ⟨ho, hd⟩⟩
  · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ slotIdx hm1] at hTail
    obtain ⟨_, _, tMem, _, _⟩ := mode0_id_frame_gsum pf hi side _ curSlot (FS.room.mono (by omega)) hTail
    have hTailF : MemStackOr sFee post (DirtyData b ([0, 1, 2] ++ [])) :=
      tMem.weaken fun _ h => dirty_lift (pflFoot_inDirty b hnd P h)
    obtain ⟨a', ha', ho, hd⟩ := commitDataClean FS.hdsS FS.foot lookup hTailF
      (fun j _ mem eq => by
        rcases (by simpa using mem : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · exact lpNe0.symm eq
        · exact lpNe1.symm eq
        · exact lpNe2.symm eq)
      (fKeepAt lookup (liveP.1 ▸ hProgNeSpl) (liveP.1 ▸ w.hProgNe2022))
    refine ⟨hInvPost.1, ⟨a', ha', Or.inl ⟨ho, hd⟩⟩, fun fk fa hfk hNeP hNeS hNe22 =>
      commitDataClean FS.hdsS FS.foot hfk hTailF
        (fun j _ mem eq => by
          obtain ⟨h0, h1, h2⟩ := ne012 hfk hNeP
          rcases (by simpa using mem : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
          · exact h0 eq.symm
          · exact h1 eq.symm
          · exact h2 eq.symm)
        (fKeepAt hfk hNeS hNe22)⟩

#print axioms core_liquidate_takeover_keeper_delta

end Percolator.Verify.TypedVaultLpTakeoverCore

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpTakeoverCore."
