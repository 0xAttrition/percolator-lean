import Percolator.Verify.TypedLiqMode1Headline
import Percolator.Verify.TypedLiqEnv4
import Percolator.Verify.TypedOpenStepLiqTx

/-! Agave-level discharge of all frame, mode, and CPI hypotheses for
`TypedLiqMode1Headline.handleLiquidate_mode1_exact` from `AgaveTxBounds` and `CpiPolicyAgave`. -/
namespace Percolator.Verify.TypedLiqMode1AgaveHyps
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.AgaveAuto Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedKernelInvPfl Percolator.Verify.TypedTradeWire1
open Percolator.Verify.TypedLiqPhases Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedLiqMeta
open Percolator.Verify.TypedLiqEnv4 Percolator.Verify.TypedLiqMode1Exact
open Percolator.Verify.TypedLiqMode1Headline Percolator.Verify.TypedOpenStepLiqTx

private theorem szFit_slot {c metas signers ix progId n}
    (b : TxSlotBundle c metas signers ix progId n) (i : Fin n) {o : ChainAcct} {k : Nat}
    (hl : c.accts (b.key i) = some o) (hsz : o.data.size = k) : k ≤ (b.acct i).data.size := by
  change k ≤ (c.acctOrEmpty (b.key i)).data.size
  rw [acctOrEmpty_eq_of_lookup hl, hsz]
  exact Nat.le_refl _

private theorem slot_span88 {c metas signers ix progId n}
    (b : TxSlotBundle c metas signers ix progId n) {i : Fin n} (hnd : b.nonDup i = true) :
    SpanValid (b.slotPtr i.val) 88 := by
  have hSp := (b.slot_spanValid hnd).2
  have hInfo := (b.slot_info hnd).2.1
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hSz : (UInt64.ofNat (88 + (b.acct i).data.size)).toNat = 88 + (b.acct i).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact hSp.mono (by
    rw [h88, hSz]
    omega)

private theorem slot_before6 {c metas signers ix progId}
    (b : TxSlotBundle c metas signers ix progId 7) (hnd : ∀ i, b.nonDup i = true)
    {j : Fin 7} (hj : j.val < 6) {sz : UInt64} (hFit : sz.toNat ≤ (b.acct j).data.size)
    {x : Ptr} (hx : inSpan (b.dataPtr j.val) sz x) : x.toNat < (b.slotPtr 6).toNat := by
  have hSp := FrameAuto.slot_data_span (b := b) (i := j) (hnd j) (Nat.le_add_right_of_le hFit)
  have hMono := TypedLiqEnv4.slotPtr_mono b (Nat.le_of_lt hj) (Nat.le_trans (by decide : 6 ≤ 7) b.hLen)
  have hSep := TxCommitFrame.slotDisjoint (Fin.ne_of_lt hj) (hnd j) (hnd 6)
  change _ ≤ (b.slotPtr 6).toNat ∨ (b.slotPtr 6).toNat + _ + _ + _ ≤ _ at hSep
  have ⟨_, _⟩ := hx
  have ⟨_, h4⟩ := hSp
  dsimp only [FrameAuto.slotSize] at h4
  omega
private theorem dirty53_before6 {c metas signers ix progId}
    (b : TxSlotBundle c metas signers ix progId 7) (hnd : ∀ i, b.nonDup i = true)
    {x : Ptr} (hx : b.inDirtySlots [5, 3] x) : x.toNat < (b.slotPtr 6).toNat := by
  obtain ⟨j, mem, ndj, _, stop⟩ := hx
  have hj6 : j.val < 6 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    omega
  have hMono := TypedLiqEnv4.slotPtr_mono b (Nat.le_of_lt hj6) (Nat.le_trans (by decide : 6 ≤ 7) b.hLen)
  have hSep := TxCommitFrame.slotDisjoint (Fin.ne_of_lt hj6) ndj (hnd 6)
  change _ ≤ (b.slotPtr 6).toNat ∨ (b.slotPtr 6).toNat + _ + _ + _ ≤ _ at hSep
  omega

private theorem cpi_frame_agave {c metas signers ix progId} {cpi : VerifyCpiHandler}
    {b : TxSlotBundle c metas signers ix progId 7} {u sFee : SvmState} {amt : UInt64} {dec bump : UInt8}
    (hNe2022 : progId ≠ splToken2022ProgId) (hnd : ∀ i, b.nonDup i = true)
    (policy : CpiPolicyAgave progId cpi)
    (frame : MemStackOr b.sPre u (dirtyData b ([0, 1, 2] : List (Fin 7))))
    (runtime : u.cpiHandler = cpi ∧ u.callerProgramId = pubkeyToBytes progId ∧
      u.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (room : StackRoom u 1600) (token : b.key 6 = splTokenProgId ∨ b.key 6 = splToken2022ProgId)
    (run : LeanSVM.CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4)
      (b.slotPtr 3) (b.slotPtr 5) amt dec TAG_DEX_VAULT (AccountView.keyPtr (b.slotPtr 0)) bump u = .ok () sFee) :
    MemStackOr u sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) ∧ StackRoom sFee 600 := by
  have seed := FrameAuto.slot_subspan (b := b) (i := 0) (off := ABI.accKeyOffset) (w := 32) (hnd 0)
    (Nat.le_trans (by decide) (Nat.le_add_left 10240 _))
  have hb := room.mono (by decide : 449 ≤ 1600)
  have pol : CpiPolicyAgave (bytesToPubkey u.callerProgramId) u.cpiHandler := by
    rwa [runtime.1, runtime.2.1, bytesToPubkey_pubkeyToBytes]
  have hdr (i : Fin 7) := b.slot_hdr_info_of_unchanged (hnd i) (b.hdr_unchanged_of_inDirtyDataSlots frame (hnd i))
  rcases token with token | token
  · let slots : TransferSlots b := ⟨6, 5, 4, 3, 5, hnd 6, hnd 5, hnd 4, hnd 3, hnd 5, by decide, token⟩
    have ctx := TransferContext.of_bundle slots frame
    obtain ⟨out, cpiFrame, _, stackEq, _⟩ := SplTransferAuto.spl_transfer_checked_signed_postgen_spec pol hb
      (SplTransferAuto.TransferGeometry.of_context ctx).1 (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1)
      (FrameAuto.slot_spanValid seed (hnd 0)).2 (fun _ => ctx.disjoint) run
    refine ⟨fun x hx => TxCommitFrame.transfer_slotFrame (hnd 5) (hnd 3) out.frame x
        (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h)),
      StackStep.room_after (need := 600) (k := 448) (room.mono (by omega))
        ⟨Nat.le_of_eq ((congrArg UInt64.toNat stackEq).trans
          (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1))).symm, cpiFrame.spLe⟩⟩
  · obtain ⟨stackEq, _, _, foot, _, _, _⟩ := TypedToken2022Vault.tokenTransferCheckedSigned_tok22_frame
      b hnd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide) (by decide) (by decide) (Or.inl rfl)
      policy hNe2022 frame runtime.1 runtime.2.1 runtime.2.2 hb.1 hb.2
      (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1) (FrameAuto.slot_spanValid seed (hnd 0)).2
      ((hdr 6).1.trans token) run
    refine ⟨fun x hx => foot x (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h)),
      StackStep.room_after (need := 600) (k := 448) (room.mono (by omega))
        ⟨Nat.le_of_eq ((congrArg UInt64.toNat stackEq).trans
          (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1))).symm,
        Nat.le_trans (Nat.le_of_eq ((congrArg UInt64.toNat stackEq).trans
          (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1)))) (Nat.sub_le _ _)⟩⟩

private theorem numAccounts_ge9 {c metas signers ix progId cpi n}
    (bounds : AgaveTxBounds c metas signers ix)
    (hNum : Input.numAccounts ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId cpi) =
      .ok n (serializeTxWithCpi c metas signers ix progId cpi)) (hNine : 9 ≤ n) : 9 ≤ metas.length := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId cpi bounds
  have hB := UInt64.le_iff_toNat_le.mp hNine
  have hC := ((rawLoadU64_ok_iff ..).mp hNum).1.trans hv.numAccsEq
  rw [hC, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64, txAccSpecs_length] at hB
  exact hB

/-- Every Agave-serialized mode-1 liquidation transaction with `AgaveTxBounds` and `CpiPolicyAgave`
satisfies all frame, mode, and CPI hypotheses of `handleLiquidate_mode1_exact`. -/
theorem handleLiquidate_mode1_agave_hyps {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {cpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave progId cpi)
    (hNe2022 : progId ≠ splToken2022ProgId) (hLen : 2 ≤ ix.size) (hModeByte : byteArrayRead ix 1 = 1) :
    let s := serializeTxWithCpi c metas signers ix progId cpi
    StackRoom s 2048 ∧
    (∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr),
      LiquidateBaseAccs.unpack ACC_MEM_LO s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      checkDMP dex mkt victim pid s = .ok () s →
      Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim) ∧
      SpanValid tokProg 88 ∧
      (∀ x, inSpanNat tokProg 88 x →
        ¬ inSpan (AccountView.dataPtr dex) Dex.size x ∧
        ¬ inSpan (AccountView.dataPtr mkt) Market.size x ∧
        ¬ inSpan (AccountView.dataPtr victim) PflOff.size x) ∧
      (∀ n keeper, Input.numAccounts ACC_MEM_LO s = .ok n s → 9 ≤ n →
        AccountView.nextCursor tokProg s = .ok keeper s →
        STACK_MEM_HI.toNat ≤ keeper.toNat ∧
        ∀ x, inSpanNat keeper 88 x →
          ¬ inSpan (AccountView.dataPtr dex) Dex.size x ∧
          ¬ inSpan (AccountView.dataPtr mkt) Market.size x ∧
          ¬ inSpan (AccountView.dataPtr victim) PflOff.size x)) ∧
    (∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (mode : UInt8),
      LiquidateBaseAccs.unpack ACC_MEM_LO s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      loadOptU8 slice.ptr slice.len 1 s = .ok mode s → mode = 1) ∧
    (∀ (dex mkt victim liqTok mint vault tokProg keeper owner : AccountView)
      (slice : LeanSVM.ByteSlice) (pid : Ptr) (n : UInt64) (sFee : SvmState),
      LiquidateBaseAccs.unpack ACC_MEM_LO s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      Input.numAccounts ACC_MEM_LO s = .ok n s → 9 ≤ n →
      checkDMP dex mkt victim pid s = .ok () s →
      Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      AccountView.nextCursor tokProg s = .ok keeper s →
      AccountView.nextCursor tokProg sFee = .ok keeper sFee →
      AccountView.nextCursor keeper sFee = .ok owner sFee →
      AccountView.dataPtr mkt ≠ AccountView.dataPtr keeper →
      AccMemUnchanged s sFee keeper 88 →
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim) →
      TakerGuards dex victim keeper owner pid sFee →
      Mode1Frame (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr victim) (AccountView.dataPtr keeper)) ∧
    (∀ (dex mkt victim liqTok mint vault tokProg : AccountView)
      (slice : LeanSVM.ByteSlice) (pid : Ptr) (n fee : UInt64) (dec bump : UInt8) (u sFee : SvmState),
      LiquidateBaseAccs.unpack ACC_MEM_LO s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      Input.numAccounts ACC_MEM_LO s = .ok n s → 9 ≤ n →
      checkDMP dex mkt victim pid s = .ok () s →
      Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      checkDexVaultAndMint (AccountView.dataPtr dex) mint vault tokProg s = .ok () s →
      MemStackOr s u (PflFoot (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)) →
      MPq s u → StackRoom u 1600 →
      LeanSVM.CPI.tokenTransferCheckedSigned tokProg vault mint liqTok vault fee dec
        TAG_DEX_VAULT (AccountView.keyPtr dex) bump u = .ok () sFee →
      AccMemUnchanged u sFee tokProg 88 ∧
      ∀ keeper, AccountView.nextCursor tokProg s = .ok keeper s →
        AccMemUnchanged u sFee keeper 88 ∧
        (s.mem keeper = ABI.nonDupMarker →
          FeeCpiFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
            (AccountView.dataPtr victim) (AccountView.dataPtr keeper) u sFee)) := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId cpi bounds
  have hSp := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix progId cpi (k := 2048) (by decide)
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  refine ⟨hSp, ?_, ?_, ?_, ?_⟩
  · intro dex mkt victim liqTok mint vault tokProg slice pid unpack checks md pd
    obtain ⟨b, P, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
      liquidation_accounts bounds cpi unpack checks md pd
    have hDisjGe : ∀ x : Ptr, (b.slotPtr 6).toNat ≤ x.toNat →
        ¬ inSpan (b.dataPtr 0) Dex.size x ∧ ¬ inSpan (b.dataPtr 1) Market.size x ∧
        ¬ inSpan (b.dataPtr 2) PflOff.size x := fun x hge =>
      ⟨fun h => Nat.not_lt_of_ge hge (slot_before6 b hnd (j := 0) (by decide) (szFit_slot b 0 P.hD P.szD) h),
       fun h => Nat.not_lt_of_ge hge (slot_before6 b hnd (j := 1) (by decide) (szFit_slot b 1 P.hM P.szM) h),
       fun h => Nat.not_lt_of_ge hge (slot_before6 b hnd (j := 2) (by decide) (szFit_slot b 2 P.hP P.szP) h)⟩
    refine ⟨pf, slot_span88 b (hnd 6), fun x hx => hDisjGe x hx.1, fun n keeper hNum hNine hCur => ?_⟩
    have h9 := numAccounts_ge9 bounds hNum hNine
    cases hCur.symm.trans (b.nextCursor_at_cpi cpi (i := 6) (by omega))
    have hMono := TypedLiqEnv4.slotPtr_mono b (by decide : 6 ≤ 7) (by omega)
    exact ⟨Nat.le_trans hSt (Nat.le_trans (b.slot_info (hnd 6)).1 hMono),
      fun x hx => hDisjGe x (Nat.le_trans hMono hx.1)⟩
  · intro dex mkt victim liqTok mint vault tokProg slice pid mode unpack hModeLd
    obtain ⟨hSlPtr, hSlLen⟩ := liqUnpack_ixSlice bounds unpack
    rw [hSlPtr, hSlLen] at hModeLd
    exact (loadOptU8_ix_eq bounds (by decide) hModeLd).trans (by simp [ixOptU8, hLen, hModeByte])
  · intro dex mkt victim liqTok mint vault tokProg keeper owner slice pid n sFee
      unpack hNum hNine checks md pd hCurS _ _ _ hKeepUnch pf hGuards
    obtain ⟨b, P, _, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
      liquidation_accounts bounds cpi unpack checks md pd
    have h9 := numAccounts_ge9 bounds hNum hNine
    have h7Lt : 7 < (txAccSpecs c metas signers).length := txAccSpecs_length .. ▸ by omega
    cases hCurS.symm.trans (b.nextCursor_at_cpi cpi (i := 6) (by omega))
    have hMkS : (serializeTxWithCpi c metas signers ix progId cpi).mem (b.slotPtr 7) = ABI.nonDupMarker :=
      (hKeepUnch _ ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (by decide)⟩).trans
        ((requireNonDup_ok_iff ..).mp hGuards.1).1
    have hNd7 : ((txAccSpecs c metas signers)[7]'h7Lt).isDup = false :=
      nonDup_of_marker_on_validInput hv h7Lt hMkS
    let b8 := mkStrictBundle (progId := progId) bounds (show 8 ≤ metas.length by omega)
      (fun i => Fin.lastCases hNd7 (fun j => b.hNonDup j (hnd j)) i)
    have hKV : SpanValid (b8.slotPtr 7) 88 := slot_span88 b8 (i := 7) rfl
    have hMagicLen : sFee.readU64 (b8.slotPtr 7 + ABI.accDataLenOffset) = PflOff.size :=
      (TypedTradeWire1.dmp_checkOwnedMagic_ok hGuards.2.2.2.2.2.1).2.1
    have hLenS : (serializeTxWithCpi c metas signers ix progId cpi).readU64
        (b8.slotPtr 7 + ABI.accDataLenOffset) = PflOff.size := by
      have hNw := hKV.field_noWrap (by decide : ABI.accDataLenOffset.toNat + 8 ≤ (88 : UInt64).toNat)
      have hOff : ABI.accDataLenOffset.toNat = 80 := rfl
      have h88 : (88 : UInt64).toNat = 88 := rfl
      have hS7 : (b8.slotPtr 7).toNat = (b.slotPtr (6 + 1)).toNat := rfl
      have hEq80 := hNw.1
      exact (readU64_eq_of_mem_agree hNw.2.1 fun x hx =>
        hKeepUnch x ⟨Nat.le_trans (by omega) hx.1, Nat.lt_of_lt_of_le hx.2 (by omega)⟩).trans hMagicLen
    have hFit7 : PflOff.size.toNat ≤ (b8.acct 7).data.size := by
      have hInfo := (b8.slot_info (i := 7) rfl).2.2.2.2.2.2.1
      rw [serializeTxWithCpi_readU64] at hLenS
      have hEq := congrArg UInt64.toNat (hInfo.symm.trans hLenS)
      have hSzLt : (b8.acct 7).data.size < 2 ^ 64 := by
        have := (b8.slot_info (i := 7) rfl).2.1
        omega
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt] at hEq
      omega
    have hVK : SpanValid (b8.dataPtr 7) PflOff.size :=
      FrameAuto.slot_spanValid (FrameAuto.slot_data_span (b := b8) (i := 7) rfl (Nat.le_add_right_of_le hFit7)) rfl
    have hDK := b8.lift_disj_data (i := 0) (j := 7) (by decide) rfl rfl (szFit_slot b8 0 P.hD P.szD) hFit7
    have hMK := b8.lift_disj_data (i := 1) (j := 7) (by decide) rfl rfl (szFit_slot b8 1 P.hM P.szM) hFit7
    have hVKd := b8.lift_disj_data (i := 2) (j := 7) (by decide) rfl rfl (szFit_slot b8 2 P.hP P.szP) hFit7
    exact ⟨pf, ⟨pf.vd, pf.vm, hVK, pf.dm, hDK, hMK⟩, hVKd⟩
  · intro dex mkt victim liqTok mint vault tokProg slice pid n fee dec bump u sFee
      unpack hNum hNine checks md pd vm hMemU hMpqU hRmU hCpiRun
    obtain ⟨b, P, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
      liquidation_accounts bounds cpi unpack checks md pd
    have h9 := numAccounts_ge9 bounds hNum hNine
    have hFrame : MemStackOr b.sPre u (dirtyData b ([0, 1, 2] : List (Fin 7))) :=
      (show MemStackOr b.sPre (b.sPreCpi cpi) (dirtyData b ([0, 1, 2] : List (Fin 7))) from fun x _ =>
        congrFun (b.sPreCpi_mem cpi) x).trans_same
        (hMemU.weaken fun _ => TypedLiqMode1.pflFoot_inDirty b hnd P)
    obtain ⟨tok, _, _⟩ := TypedVaultWire.checkDexVaultAndMint_tok_vault b hnd vm
    obtain ⟨hCpiMem, hRmFee⟩ := cpi_frame_agave hNe2022 hnd policy hFrame
      ⟨hMpqU.1, hMpqU.2.trans (serializeTx_resets_runtime c metas signers ix progId).2.2.2.2, hMpqU.3⟩
      hRmU tok hCpiRun
    have hGe6 : ∀ x : Ptr, (b.slotPtr 6).toNat ≤ x.toNat → sFee.mem x = u.mem x := fun x hge => by
      have hAbv := Nat.le_trans (b.slot_info (hnd 6)).1 hge
      exact hCpiMem x (not_or.mpr ⟨Nat.not_lt_of_ge (Nat.le_trans hSt hAbv),
        not_or.mpr ⟨fun h => Nat.not_lt_of_ge hge (dirty53_before6 b hnd h), Nat.not_lt_of_ge hAbv⟩⟩)
    refine ⟨fun x hx => (hGe6 x hx.1).symm, fun keeper hCurS => ?_⟩
    cases hCurS.symm.trans (b.nextCursor_at_cpi cpi (i := 6) (by omega))
    have hMono := TypedLiqEnv4.slotPtr_mono b (by decide : 6 ≤ 7) (by omega)
    refine ⟨fun x hx => (hGe6 x (Nat.le_trans hMono hx.1)).symm, fun hMkS => ?_⟩
    have h7Lt : 7 < (txAccSpecs c metas signers).length := txAccSpecs_length .. ▸ by omega
    have hNd7 : ((txAccSpecs c metas signers)[7]'h7Lt).isDup = false :=
      nonDup_of_marker_on_validInput hv h7Lt hMkS
    have hInfo7 := serializeTx_slot_info c metas signers ix progId bounds (j := 7) (by omega) hNd7
    have hKDataGe : (b.slotPtr 6).toNat ≤ (AccountView.dataPtr (b.slotPtr 7)).toNat := by
      have h88 : ABI.accDataOffset.toNat = 88 := rfl
      have hInfoLt : (b.slotPtr 7).toNat + 88 + (c.acctOrEmpty (metas[7]'(by omega)).key).data.size +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo7.2.1
      have hNw : (b.slotPtr 7 + ABI.accDataOffset).toNat = (b.slotPtr 7).toNat + 88 := by
        rw [UInt64.toNat_add, h88, Nat.mod_eq_of_lt (by omega)]
      change (b.slotPtr 6).toNat ≤ (b.slotPtr 7 + ABI.accDataOffset).toNat
      omega
    have hCleanSlot (j : Fin 7) (hj : j.val < 3) {sz : UInt64} (hFit : sz.toNat ≤ (b.acct j).data.size) :
        ∀ x, inSpan (b.dataPtr j.val) sz x → ¬ (b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) := by
      intro x hx hBad
      have hSp := FrameAuto.slot_data_span (b := b) (i := j) (hnd j) (Nat.le_add_right_of_le hFit)
      rcases hBad with ⟨k, hk, ndk, hLo, hHi⟩ | hLt
      · have hne : j ≠ k := fun e => by
          subst e
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          omega
        have hSep := TxCommitFrame.slotDisjoint hne (hnd j) ndk
        change _ ≤ (b.slotPtr k.val).toNat ∨ _ ≤ (b.slotPtr j.val).toNat at hSep
        have ⟨_, _⟩ := hx
        have ⟨_, h4⟩ := hSp
        dsimp only [FrameAuto.slotSize] at h4
        omega
      · exact Nat.not_lt_of_ge (Nat.le_trans (b.slot_info (hnd j)).1 (Nat.le_trans hSp.1 hx.1)) hLt
    refine ⟨hCpiMem.weaken fun x hx => ?_, hRmFee⟩
    exact ⟨fun h => hCleanSlot 0 (by decide) (szFit_slot b 0 P.hD P.szD) x h hx,
      fun h => hCleanSlot 1 (by decide) (szFit_slot b 1 P.hM P.szM) x h hx,
      fun h => hCleanSlot 2 (by decide) (szFit_slot b 2 P.hP P.szP) x h hx,
      fun h => hx.elim (fun hd => Nat.not_lt_of_ge (Nat.le_trans hKDataGe h.1) (dirty53_before6 b hnd hd))
        (fun hlt => Nat.not_lt_of_ge (Nat.le_trans (b.slot_info (hnd 6)).1 (Nat.le_trans hKDataGe h.1)) hlt)⟩

#print axioms handleLiquidate_mode1_agave_hyps
end Percolator.Verify.TypedLiqMode1AgaveHyps

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqMode1AgaveHyps."
