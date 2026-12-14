import Percolator.Verify.TypedOpenStepLiqHelpers
namespace Percolator.Verify.TypedOpenStepLiqTail
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.AgaveAuto Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedKernelInvPfl Percolator.Verify.TypedTradeWire1
open Percolator.Verify.TypedTradeWire2 Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedLiqPhases Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedLiqId
open Percolator.Verify.TypedLiqEnv4 Percolator.Verify.TypedOpenOwnerScopedNi
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedLiqMode1Helpers2
open Percolator.Verify.TypedOpenStepTradeM01 Percolator.Verify.TypedOpenStepDmpHelpers
open Percolator.Verify.TypedOpenStepLiqHelpers
private theorem liq_lt3 {j : Nat} (h : j ∈ [0, 1, 2]) : j < 3 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega
private theorem fee_agree6 {w : TypedWorld} {c metas signers ix}
    {b : TxSlotBundle c metas signers ix w.progId 7} {hCpi : VerifyCpiHandler} {sFee : SvmState}
    (foot : MemStackOr (b.sPreCpi hCpi) sFee
      (fun x => (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots [5, 3] x) ∨ x.toNat < ACC_MEM_LO.toNat))
    (hnd : ∀ i, b.nonDup i = true) (x : Ptr) (hx : (b.slotPtr 6).toNat ≤ x.toNat) :
    sFee.mem x = (b.sPreCpi hCpi).mem x := by
  have above := Nat.le_trans (b.slot_info (hnd 6)).1 hx
  have below {ds' : List Nat} (earlier : ∀ j ∈ ds', j < 6) (hit : b.inDirtySlots ds' x) :
      x.toNat < (b.slotPtr 6).toNat := by
    obtain ⟨j, mem, ndj, _, stop⟩ := hit
    have mono := slotPtr_mono b (Nat.le_of_lt (earlier j mem)) (Nat.le_trans (by decide : 6 ≤ 7) b.hLen)
    have sep := TxCommitFrame.slotDisjoint (Fin.ne_of_lt (earlier j mem)) ndj (hnd 6)
    change _ ≤ (b.slotPtr 6).toNat ∨ (b.slotPtr 6).toNat + _ + _ + _ ≤ _ at sep
    omega
  exact foot x (not_or.mpr ⟨Nat.not_lt_of_ge (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) above),
    not_or.mpr ⟨fun hit => Nat.not_lt_of_ge hx (hit.elim
      (fun ⟨j, _, mj, _, hit⟩ => below (fun _ hj => Nat.lt_trans (liq_lt3 hj) (by decide))
        (b.inDirtyDataSlots_sub_inDirtySlots ⟨⟨j, Nat.lt_trans (liq_lt3 mj) (by decide)⟩, mj, hnd _, hit⟩))
      (below fun j hj => (by simpa using hj : j = 5 ∨ j = 3).elim (fun h => h ▸ by decide) (fun h => h ▸ by decide))),
      Nat.not_lt_of_ge above⟩⟩)

private theorem takeover_excludes {w : TypedWorld} {c metas signers ix ownerKey pKey} {cpi : VerifyCpiHandler}
    {b : TxSlotBundle c metas signers ix w.progId 7} {sFee : SvmState}
    {n : UInt64} {lo : AccountView} {b8 : TxSlotBundle c metas signers ix w.progId 8}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey) (hNoSign : ownerKey ∉ signers)
    (num : Input.numAccounts ACC_MEM_LO (b.sPreCpi cpi) = .ok n (b.sPreCpi cpi))
    (nine : 9 ≤ n) (ag : ∀ x, (b.slotPtr 6).toNat ≤ x.toNat → sFee.mem x = (b.sPreCpi cpi).mem x)
    (cursor7 : AccountView.nextCursor (b8.slotPtr 7) sFee = .ok lo sFee)
    (guards : TakerGuards (b.slotPtr 0) (b.slotPtr 2) (b8.slotPtr 7) lo b.progIdPtr sFee)
    (ts : TakerSlots b8 sFee) : b8.key 7 ≠ pKey := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix w.progId cpi b.hB
  have h9 : 9 ≤ metas.length := by
    have bound := UInt64.le_iff_toNat_le.mp nine
    have count := ((rawLoadU64_ok_iff ..).mp num).1.trans hv.numAccsEq
    rw [count, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64, txAccSpecs_length] at bound
    exact bound
  have mem : MemStackOr (b.sPreCpi cpi) sFee (fun x => x.toNat < (b.slotPtr 6).toNat) :=
    fun x hx => ag x (Nat.le_of_not_lt (hx ∘ Or.inr))
  have cursor := MemStackOr.validInput_cursor_readback hv mem (idx := 7)
    (txAccSpecs_length .. ▸ (by omega : 7 < metas.length))
    (fun x hx hw => absurd hw (Nat.not_lt.mpr (Nat.le_trans (slotPtr_mono b (by decide : 6 ≤ 7) (by omega)) hx.1)))
  cases cursor7.symm.trans cursor.1
  obtain ⟨_, ndOwner, signed, _, _, _, _, own⟩ := guards
  have cursor8 := MemStackOr.validInput_cursor_readback hv mem (idx := 8)
    (txAccSpecs_length .. ▸ (by omega : 8 < metas.length))
    (fun x hx hw => absurd hw (Nat.not_lt.mpr (Nat.le_trans (slotPtr_mono b (by decide : 6 ≤ 8) (by omega)) hx.1)))
  have nd8 := cursor8.2.2.2.1.mp ((requireNonDup_ok_iff ..).mp ndOwner).1
  let all := fullBundle b.hB w.progId
  have canonical : all.nonDup ⟨8, by omega⟩ = true := by
    change !((txAccSpecs c metas signers)[8]'_).isDup = true
    rw [nd8]
    rfl
  have header : AccMemUnchanged all.sPre sFee (all.slotPtr 8) 88 :=
    fun x hx => (ag x (Nat.le_trans (slotPtr_mono b (by decide : 6 ≤ 8) (by omega)) hx.1)).symm
  have valid8 : SpanValid (all.slotPtr 8) 88 := by
    have low := (all.slot_info canonical).1
    have high := (all.slot_info canonical).2.1
    change (all.slotPtr 8).toNat + 88 + (all.acct ⟨8, by omega⟩).data.size + _ < 2 ^ 64 at high
    exact ⟨Nat.le_trans (by decide) low, by
      change (all.slotPtr 8).toNat + 88 < 2 ^ 64
      omega⟩
  have signedKey : all.key ⟨8, by omega⟩ ∈ signers :=
    (all.slot_info canonical).2.2.2.2.2.2.2.1.mp (fun hz => ((requireSigner_ok_iff ..).mp signed).1
      ((header.readU8 valid8 (off := ABI.accIsSignerOffset) (by decide)).symm.trans hz))
  obtain ⟨_, old, _, hdr, _⟩ := ts.account
  have authority := (congrArg PortfolioHeader.owner hdr).trans
    (((PortfolioHeader.require_owner_ok_iff ..).mp own).1.trans (all.slot_hdr_info_of_unchanged canonical header).1)
  intro same
  obtain ⟨_, lookup, _, _, owner⟩ := hOpen
  exact hNoSign ((owner.symm.trans (Option.some.inj ((same ▸ old).symm.trans lookup) ▸ authority)) ▸ signedKey)

private theorem mode1_victim_equity {dex mkt victim keeper : AccountView} {side : UInt8}
    {rawClose curSlot mid freshCtx slotIdx oi : UInt64} {sFee post : SvmState}
    (pfV : PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim))
    (pfK : PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr keeper))
    (disjVK : spansDisjoint (AccountView.dataPtr victim) PflOff.size (AccountView.dataPtr keeper) PflOff.size)
    (hiV : slotIdx.toNat < 8) (hAct : (Leg.read sFee (legPtrAt (AccountView.dataPtr victim) slotIdx)).active ≠ 0)
    (hRm : StackRoom sFee 600)
    (hRun : mode1Rest dex mkt victim keeper side rawClose curSlot mid freshCtx slotIdx oi sFee = .ok () post) :
    portfolioEquityState post (AccountView.dataPtr victim) = portfolioEquityState sFee (AccountView.dataPtr victim) ∧
    legEquityState post (AccountView.dataPtr victim) slotIdx =
      legEquityState sFee (AccountView.dataPtr victim) slotIdx ∧
    (InactiveLegsZeroPnl sFee (AccountView.dataPtr victim) →
      InactiveLegsZeroPnl post (AccountView.dataPtr victim)) := by
  let d := AccountView.dataPtr dex
  let m := AccountView.dataPtr mkt
  let v := AccountView.dataPtr victim
  let k := AccountView.dataPtr keeper
  have hDisj : ∀ x, inSpan v PflOff.size x → ¬ PflFoot d m k x := fun x hx hf => by
    rcases hf with hd | hm | hk
    · exact not_inSpan_of_spansDisjoint pfV.dp hx (inFieldSpans_inSpan pfK.vd (by decide) hd)
    · exact not_inSpan_of_spansDisjoint pfV.mp hx (inFieldSpans_inSpan pfK.vm (by decide) hm)
    · exact not_inSpan_of_spansDisjoint disjVK hk hx
  unfold mode1Rest at hRun
  obtain ⟨_, hRun⟩ := bind_require_ok hRun
  obtain ⟨liqSlot, sAlloc, hAlloc, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hiK, _, _, _, _, hKMemA, hKSpA, _, _, _⟩ := findOrAllocLegSlot_equity pfK hAlloc
  have hVicA := equity_eq_of_memStackOr pfV.vp hiV (fun x hx => hKMemA x fun hw => hx (Or.inr hw))
    (fun x hx hk => not_inSpan_of_spansDisjoint disjVK hk hx)
  replace hRun := SvmPeel.bind_loadU8_ok hRun
  obtain ⟨_, hRun⟩ := bind_require_ok hRun
  obtain ⟨kSf, sKSet, hKSet, hRun⟩ := (bind_ok_iff ..).mp hRun
  have hRmA : StackRoom sAlloc 600 := StackRoom.of_sp_eq hRm hKSpA
  have hKSetFr := settleAndRefreshLeg_frame pfK hiK (hRmA.mono (by omega)) hKSet
  have hVicS := equity_eq_of_memStackOr pfV.vp hiV (hKSetFr.mem.to_memStackOr hRmA.2)
    (fun x hx hw => hw.elim (not_inSpan_of_spansDisjoint pfV.dp hx)
      (fun hw => hw.elim (not_inSpan_of_spansDisjoint pfV.mp hx) (fun hk => not_inSpan_of_spansDisjoint disjVK hk hx)))
  obtain ⟨_, sKCred, hKCred, hRun⟩ := (bind_ok_iff ..).mp hRun
  have hRmS : StackRoom sKSet 544 := hKSetFr.stack.room_after (hRmA.mono (by omega))
  have hCrM := (creditLegRaw_preserves_inv pfK hiK sKSet sKCred (hRmS.mono (by omega)) hKCred).2.2.2
  have hCrSp := creditLegRaw_stack pfK hiK sKSet sKCred (hRmS.mono (by omega)) hKCred
  have hVicC := equity_eq_of_memStackOr pfV.vp hiV hCrM hDisj
  obtain ⟨_, sIm, hIm, hDF⟩ := (bind_ok_iff ..).mp hRun
  have hRmC : StackRoom sKCred 504 := hCrSp.room_after (hRmS.mono (by omega))
  obtain ⟨hImM, hImSp⟩ := requirePortfolioIm_stack k freshCtx curSlot (hRmC.mono (by omega)) hIm
  have hVicI := equity_eq_of_memStackOr pfV.vp hiV hImM (fun _ _ b => b)
  have hActI : (Leg.read sIm (legPtrAt v slotIdx)).active ≠ 0 :=
    (hVicI.2.1 slotIdx hiV).symm ▸ (hVicC.2.1 slotIdx hiV).symm ▸ (hVicS.2.1 slotIdx hiV).symm ▸
      (hVicA.2.1 slotIdx hiV).symm ▸ hAct
  obtain ⟨hDF1, hDF2, hDFCl⟩ := debitFreeK_equity pfV hiV hActI (hImSp.room_after (hRmC.mono (by omega))) hDF
  exact ⟨hDF1.trans (hVicI.2.2.1.trans (hVicC.2.2.1.trans (hVicS.2.2.1.trans hVicA.2.2.1))),
    hDF2.trans (hVicI.2.2.2.trans (hVicC.2.2.2.trans (hVicS.2.2.2.trans hVicA.2.2.2))),
    fun hc => hDFCl ((((hc.of_legs_eq hVicA.2.1).of_legs_eq hVicS.2.1).of_legs_eq hVicC.2.1).of_legs_eq hVicI.2.1)⟩

theorem liq_tail_equity {w : TypedWorld} {c metas signers ix ownerKey pKey} {cpi : VerifyCpiHandler}
    {b : TxSlotBundle c metas signers ix w.progId 7} {sFee post : SvmState}
    {n sf raw cur mid fresh idx : UInt64} {mode side : UInt8}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey) (hNoSign : ownerKey ∉ signers)
    (P : DMPCtx c metas signers ix w.progId) (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hnd : ∀ i, b.nonDup i = true) (hi : idx.toNat < 8)
    (hAct : (Leg.read sFee (legPtrAt (b.dataPtr 2) idx)).active ≠ 0)
    (num : Input.numAccounts ACC_MEM_LO (b.sPreCpi cpi) = .ok n (b.sPreCpi cpi))
    (foot : MemStackOr (b.sPreCpi cpi) sFee
      (fun x => (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots [5, 3] x) ∨ x.toNat < ACC_MEM_LO.toNat))
    (room : StackRoom sFee 600)
    (tail : liqTail (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) (b.slotPtr 6) b.progIdPtr n sf
      mode side raw cur mid fresh idx sFee = .ok () post) :
    portfolioEquityState post (b.dataPtr 2) = portfolioEquityState sFee (b.dataPtr 2) ∧
    legEquityState post (b.dataPtr 2) idx = legEquityState sFee (b.dataPtr 2) idx ∧
    (InactiveLegsZeroPnl sFee (b.dataPtr 2) → InactiveLegsZeroPnl post (b.dataPtr 2)) ∧
    (mode = 1 → sf = 0) ∧
    ∃ ex : List Nat, MemStackOr sFee post (DirtyData b ([0, 1, 2] ++ ex)) ∧
      (∀ j (hj : j < metas.length), j ∈ ex → (metas[j]'hj).key ≠ pKey) := by
  by_cases mode1 : mode = 1
  · subst mode
    have hSf0 : sf = 0 := by
      unfold liqTail at tail
      simp only [beq_self_eq_true, ↓reduceIte] at tail
      obtain ⟨hB, _⟩ := bind_require_ok tail
      exact beq_iff_eq.mp hB
    subst hSf0
    obtain ⟨nine, lq, lo, cursor, cursor7, guards, oi, rest⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ tail
    have feeHdr : AccMemUnchanged b.sPre sFee (b.slotPtr 0) 88 := fun _ hx =>
      (mem_clean foot (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 0 (hnd 0))
        (by decide) (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
    have szFit (i : Fin 7) {o : ChainAcct} {n : Nat} (hl : c.accts (b.key i) = some o) (hsz : o.data.size = n) :
        n ≤ (b.acct i).data.size := by
      have h : (b.acct i).data.size = o.data.size := congrArg (·.data.size) (acctOrEmpty_eq_of_lookup hl)
      rw [h, hsz]
      exact Nat.le_refl _
    obtain ⟨b8, rfl, ts⟩ := takeover_accounts b.hB cpi b hnd (fee_agree6 foot hnd)
      (b.slot_hdr_info_of_unchanged (hnd 0) feeHdr).1 num nine pf
      (szFit 0 P.hD P.szD) (szFit 1 P.hM P.szM) (szFit 2 P.hP P.szP) cursor guards
    have excluded := takeover_excludes hOpen hNoSign num nine (fee_agree6 foot hnd) cursor7 guards ts
    obtain ⟨oQ, oldQ, typedQ, _, _⟩ := ts.account
    have zQ : oQ.data.size = PflOff.size.toNat := portfolioLayout_totalSize ▸ typedQ.2.1
    obtain ⟨out, _⟩ := mode1_rest pf hi ts.frame (room.mono (by omega)) rest
    obtain ⟨hP, hL, hCl⟩ := mode1_victim_equity pf ts.frame.pf ts.frame.disj hi hAct room rest
    have victim {x : Ptr} (hit : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) :
        DirtyData b [0, 1, 2, 7] x := by
      obtain ⟨j, hj, hit, ndj, span⟩ := dirty_lift (pflFoot_inDirty b hnd P hit)
      exact ⟨j, hj, List.mem_append_left [7] hit, ndj, span⟩
    exact ⟨hP, hL, hCl, fun _ => rfl, [7], out.2.2.2.weaken (fun x hx => hx.elim victim fun h =>
      h.elim (victim ∘ .inl) fun h => h.elim (victim ∘ .inr ∘ .inl)
        (span7_dirty b8 ts.canonical (acctOrEmpty_eq_of_lookup oldQ ▸ zQ))),
      fun j hj mem => (List.mem_singleton.mp mem) ▸ excluded⟩
  · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ idx mode1] at tail
    obtain ⟨_, _, frame, _, _⟩ := mode0_id_frame_gsum pf hi side raw cur (room.mono (by omega)) tail
    have hM0 := bind_loadU8_ok tail
    rw [← ite_bind_solana, ← ite_bind_solana] at hM0
    obtain ⟨_, s1, hk, hDF⟩ := (bind_ok_iff ..).mp hM0
    have q3 : StackStep sFee s1 64 ∧ Q3 false (b.dataPtr 0) (b.dataPtr 1) sFee s1 :=
      IdK.run (hr := fun _ => room.mono (by omega)) (hok := hk) (by
        have c := cl3 false (b.dataPtr 0) (b.dataPtr 1)
        apply IdK.mono
        unfold adlActive proportionalOiForRawU64 deriveAdlU64
        ikunf
        repeat' first | exact close_idk3_long pf _ _ | exact close_idk3_short pf _ _ | ik3s | omega)
    have hW1 := q3.2.weaken fun _ hx => hx.elim (fun h => absurd h.1 (by decide)) id
    have hE1 := equity_eq_of_memStackOr pf.vp hi hW1
      (fun x hx hF => not_inSpan_of_spansDisjoint pf.mp hx (inFieldSpans_inSpan pf.vm (by decide) hF))
    have hAct1 : (Leg.read s1 (legPtrAt (b.dataPtr 2) idx)).active ≠ 0 := (hE1.2.1 idx hi).symm ▸ hAct
    obtain ⟨hP, hL, hCl⟩ := debitFreeK_equity pf hi hAct1 (q3.1.room_after (need := 40) (room.mono (by omega))) hDF
    exact ⟨hP.trans hE1.2.2.1, hL.trans hE1.2.2.2, fun hc => hCl (hc.of_legs_eq hE1.2.1),
      fun h => absurd h mode1, [], frame.weaken (fun _ h => dirty_lift (pflFoot_inDirty b hnd P h)), nofun⟩

theorem liq_non_target_dataUnchanged {w : TypedWorld} {c metas signers ix ownerKey pKey} {cpi : VerifyCpiHandler}
    {b : TxSlotBundle c metas signers ix w.progId 7} {sFee post : SvmState} {pre : ChainAcct} {ex : List Nat}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey) (lookup : c.accts pKey = some pre)
    (hnd : ∀ i, b.nonDup i = true) (ne0 : pKey ≠ b.key 0) (ne1 : pKey ≠ b.key 1) (ne2 : pKey ≠ b.key 2)
    (foot : MemStackOr (b.sPreCpi cpi) sFee
      (fun x => (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots [5, 3] x) ∨ x.toNat < ACC_MEM_LO.toNat))
    (keep : ∀ j : Fin 7, j = 3 ∨ j = 5 → IsPflAcct w.progId (b.acct j) → ∀ x,
      (inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
        inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) →
      sFee.mem x = b.sPre.mem x)
    (tail : MemStackOr sFee post (DirtyData b ([0, 1, 2] ++ ex)))
    (extra : ∀ j (hj : j < metas.length), j ∈ ex → (metas[j]'hj).key ≠ pKey) :
    ∃ after, (commitTx c metas signers post).accts pKey = some after ∧
      after.owner = pre.owner ∧ after.data = pre.data := by
  obtain ⟨after, hLk, hO, hD, _⟩ :=
    commitTx_data_unchanged_of_mem_agree c metas signers ix w.progId post pKey pre b.hB lookup (by
    intro j hj key nd
    have info := serializeTx_slot_info c metas signers ix w.progId b.hB hj nd
    have orig : c.acctOrEmpty (metas[j]'hj).key = pre := acctOrEmpty_eq_of_lookup (key ▸ lookup)
    have bound := info.2.1
    rw [orig] at bound
    have hOff (off len : Nat) (h1 : off + len ≤ 88 + pre.data.size) (x : Ptr)
        (hx : inSpanNat (b.slotPtr j + UInt64.ofNat off) len x) : inSpanNat (b.slotPtr j) (88 + pre.data.size) x := by
      have hNW : (b.slotPtr j + UInt64.ofNat off).toNat = (b.slotPtr j).toNat + off := by
        have hM : (UInt64.ofNat off).toNat = off := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        rw [u64_add_toNat_noWrap (by
          change (b.slotPtr j).toNat + 88 + pre.data.size + _ < 2 ^ 64 at bound
          omega), hM]
      unfold inSpanNat at hx ⊢
      omega
    have hClean : j ∉ [0, 1, 2] ++ ex := fun hit => by
      rcases List.mem_append.mp hit with hit | hit
      · rcases (by simpa using hit : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · exact ne0 key.symm
        · exact ne1 key.symm
        · exact ne2 key.symm
      · exact extra j hj hit key
    have hTail (x : Ptr) (hx : inSpanNat (b.slotPtr j) (88 + pre.data.size) x) : post.mem x = sFee.mem x :=
      mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl) hj nd nofun (Or.inl hClean) (orig ▸ Nat.le_refl _) hx
    by_cases hTok : pKey = b.key 3 ∨ pKey = b.key 5
    · obtain ⟨k, choice, same⟩ : ∃ k : Fin 7, (k = 3 ∨ k = 5) ∧ pKey = b.key k :=
        hTok.elim (fun h => ⟨3, .inl rfl, h⟩) (fun h => ⟨5, .inr rfl, h⟩)
      have eqK : j = k.val := txAccSpecs_nonDup_unique c metas signers hj (Nat.lt_of_lt_of_le k.isLt b.hLen)
        nd (b.hNonDup k (hnd k)) (key.trans same)
      subst eqK
      have origK : b.acct k = pre := acctOrEmpty_eq_of_lookup (same ▸ lookup)
      obtain ⟨old, oldLk, live, _⟩ := hOpen
      cases Option.some.inj (oldLk.symm.trans lookup)
      have hAdd (off : UInt64) (ho : off.toNat ≤ 88) :
          (b.slotPtr k.val + off).toNat = (b.slotPtr k.val).toNat + off.toNat :=
        u64_add_toNat_noWrap (by
          change (b.slotPtr k.val).toNat + 88 + pre.data.size + _ < 2 ^ 64 at bound
          omega)
      refine ⟨fun x hx => (hTail x (hOff 40 32 (by omega) x hx)).trans (keep k choice (origK ▸ live) x (Or.inl hx)),
        fun x hx => (hTail x (hOff 80 8 (by omega) x hx)).trans (keep k choice (origK ▸ live) x (Or.inr (by
          rw [origK]
          change inSpanNat (b.slotPtr k.val + 80) 8 x at hx
          change inSpanNat (b.slotPtr k.val + 80) (8 + pre.data.size) x
          unfold inSpanNat at hx ⊢
          omega))),
        fun x hx => (hTail x (hOff 88 pre.data.size (by omega) x hx)).trans (keep k choice (origK ▸ live) x (Or.inr (by
          rw [origK]
          have h88 := hAdd 88 (by decide)
          have h80 := hAdd 80 (by decide)
          change inSpanNat (b.slotPtr k.val + 88) pre.data.size x at hx
          change inSpanNat (b.slotPtr k.val + 80) (8 + pre.data.size) x
          unfold inSpanNat at hx ⊢
          have : (88 : UInt64).toNat = 88 ∧ (80 : UInt64).toNat = 80 := ⟨rfl, rfl⟩
          omega)))⟩
    · have feeClean : j ∉ [5, 3] := fun hit => by
        rcases (by simpa using hit : j = 5 ∨ j = 3) with rfl | rfl
        · exact hTok (.inr key.symm)
        · exact hTok (.inl key.symm)
      have hFee (x : Ptr) (hx : inSpanNat (b.slotPtr j) (88 + pre.data.size) x) : sFee.mem x = b.sPre.mem x :=
        (mem_clean foot hj nd feeClean (Or.inl fun hit => hClean (List.mem_append_left ex hit))
          (orig ▸ Nat.le_refl _) hx).trans (congrFun (b.sPreCpi_mem cpi) x)
      exact ⟨fun x hx => (hTail x (hOff 40 32 (by omega) x hx)).trans (hFee x (hOff 40 32 (by omega) x hx)),
        fun x hx => (hTail x (hOff 80 8 (by omega) x hx)).trans (hFee x (hOff 80 8 (by omega) x hx)),
        fun x hx => (hTail x (hOff 88 pre.data.size (by omega) x hx)).trans
          (hFee x (hOff 88 pre.data.size (by omega) x hx))⟩)
  exact ⟨after, hLk, hO, hD⟩
#print axioms liq_tail_equity
#print axioms liq_non_target_dataUnchanged
end Percolator.Verify.TypedOpenStepLiqTail
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepLiqTail."
