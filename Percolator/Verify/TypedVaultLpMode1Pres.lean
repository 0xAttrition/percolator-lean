import Percolator.Verify.TypedVaultLpCoreFrame
import Percolator.Verify.TypedTradeWire2

/-! Mode-1 keeper identity/IM preservation and fee-stage foreign-account frame (Issue #131). -/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpMode1Pres

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.SplTransferAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedTradeWire2 Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedLiqPhases Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedLiqId

/-- Header identity fields (`owner` and `matcherCtx`) preserved on a portfolio pointer `p`. -/
def PflOwnerMatcherKept (p : Ptr) (s t : SvmState) : Prop :=
  (PortfolioHeader.read t p).owner = (PortfolioHeader.read s p).owner ∧
  (PortfolioHeader.read t p).matcherCtx = (PortfolioHeader.read s p).matcherCtx

theorem PflOwnerMatcherKept.trans {p : Ptr} {s u t : SvmState}
    (h1 : PflOwnerMatcherKept p s u) (h2 : PflOwnerMatcherKept p u t) : PflOwnerMatcherKept p s t :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem PflOwnerMatcherKept.of_hdr {p : Ptr} {s t : SvmState}
    (h : PortfolioHeader.read t p = PortfolioHeader.read s p) : PflOwnerMatcherKept p s t :=
  ⟨congrArg PortfolioHeader.owner h, congrArg PortfolioHeader.matcherCtx h⟩

private theorem syncLegMargins_om {d m p : Ptr} (pf : PFrame d m p)
    {i : UInt64} (hi : i.toNat < 8) (cur : UInt64) {s t : SvmState}
    (hSp : StackRoom s 40) (h : syncLegMargins m p i cur s = .ok () t) :
    PflOwnerMatcherKept p s t ∧ StackStep s t 40 := by
  obtain ⟨_, _, _, _, ctx, _, _⟩ := syncLegMargins_spec pf hi cur s t rfl rfl rfl rfl hSp h
  refine ⟨⟨?_, ?_⟩, (syncLegMargins_frame pf hi h hSp).2⟩
  · simpa only using congrArg PortfolioHeader.owner ctx.rh
  · simpa only using congrArg PortfolioHeader.matcherCtx ctx.rh

private theorem creditLegRaw_om {d m p : Ptr} (pf : PFrame d m p)
    {i : UInt64} (hi : i.toNat < 8) (side : UInt8) (raw cur : UInt64)
    {s t : SvmState} (hSp : StackRoom s 40)
    (h : creditLegRaw m p i side raw cur s = .ok () t) :
    PflOwnerMatcherKept p s t := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  unfold creditLegRaw at h
  ctx_peel h
  split at h
  all_goals
    ctx_peel h
    have hSync := (syncLegMargins_om pf hi cur (StackRoom.of_sp_eq hSp (by
      simp only [Leg.add_rawBasis, Leg.set_side, Leg.set_entryK, Market.add_activeLegs] at *
      grind only [→ storeU8_sp, → storeU64_sp, → addU64AtErr_sp, → subU64At_sp])) h).1
    exact (PflOwnerMatcherKept.of_hdr c.rh).trans hSync

private theorem realizeWinnerPnl_om {d m p : Ptr} (pf : PFrame d m p)
    {i : UInt64} (hi : i.toNat < 8) {posPnl ret : UInt64} {s t : SvmState}
    (hSp : StackRoom s 8) (h : realizeWinnerPnl d m p posPnl s = .ok ret t) :
    PflOwnerMatcherKept p s t ∧ StackStep s t 8 := by
  refine ⟨?_, TypedCommitAndSplBridge.realizeWinnerPnl_stackStep d m p posPnl hSp h⟩
  rcases realizeWinnerPnl_spec (pf.leg hi) posPnl ret s t rfl rfl rfl rfl hSp h with
    ⟨_, ctx⟩ | ⟨_, _, _, _, _, ctx, _, _, _, _, hB⟩
  · exact PflOwnerMatcherKept.of_hdr ctx.rh
  · rcases hB with ⟨_, _, _, hH⟩ | ⟨_, _, hH⟩
    all_goals
      exact ⟨by simpa only using congrArg PortfolioHeader.owner (ctx.rh.trans hH),
        by simpa only using congrArg PortfolioHeader.matcherCtx (ctx.rh.trans hH)⟩

private theorem settleFirewallLoss_om {d m p : Ptr} (pf : PFrame d m p)
    {i : UInt64} (hi : i.toNat < 8) {posPnl loss : UInt64} {ab : Bool}
    {ret : UInt64 × UInt64} {s t : SvmState}
    (h : settleFirewallLoss d m p (legPtrAt p i) posPnl loss ab s = .ok ret t) :
    PflOwnerMatcherKept p s t ∧ StackStep s t 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, ctx, hH, _⟩ :=
    settleFirewallLoss_spec (pf.leg hi) posPnl loss ab s t ret rfl rfl rfl rfl h
  refine ⟨⟨by simpa only using congrArg PortfolioHeader.owner (ctx.rh.trans hH),
    by simpa only using congrArg PortfolioHeader.matcherCtx (ctx.rh.trans hH)⟩,
    PeelFrameAuto.StackStep.of_sp_eq 0
      (TypedCommitAndSplBridge.settleFirewallLoss_sp d m p (legPtrAt p i) posPnl loss ab h)⟩

private theorem sat_om {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {a b den r : UInt64} {s t : SvmState}
    (h : mulDiv64Sat a b den s = .ok r t) (hPos : 0 < den.toNat) (hSp : StackRoom s 8) :
    PflOwnerMatcherKept p s t ∧ StackStep s t 8 := by
  obtain ⟨_, step, mem, _⟩ := mulDiv64Sat_spec hPos hSp h
  exact ⟨PflOwnerMatcherKept.of_hdr
    (PortfolioHeader.read_eq_of_memStackOr (pf.leg hi).vp mem (fun _ _ bad => bad)), step⟩

private theorem settleAndRefreshLeg_om {d m p : Ptr} (pf : PFrame d m p)
    {i : UInt64} (hi : i.toNat < 8) {cur ret : UInt64} {ab : Bool}
    {s t : SvmState} (hSp : StackRoom s 56)
    (run : settleAndRefreshLeg d m p i cur ab s = .ok ret t) :
    PflOwnerMatcherKept p s t := by
  have vd := pf.vd
  have vm := pf.vm
  have vp := pf.vp
  have vl := (pf.leg hi).vl
  have vh := (pf.leg hi).vp
  have hMP := (pf.leg hi).mp
  have hPL := (pf.leg hi).pl
  have := legPtrAt_toNat pf hi
  have hRoomLow := hSp.1
  have hRoomHigh := hSp.2
  let anchor := s
  have saved : PflOwnerMatcherKept p s anchor := ⟨rfl, rfl⟩
  unfold settleAndRefreshLeg at run
  svm_symexec +split run using [ceilSat_frame]
  iterate 4
    all_goals try
      obtain ⟨res, mid, call, next⟩ := (bind_ok_iff ..).mp run
      clear run
      have run := next
      clear next
      first
      | guard_hyp call : mulDiv64Sat _ _ _ _ = .ok _ _
        obtain ⟨om, step⟩ := sat_om pf hi call (by decide) ⟨by svm_frame_arith, by svm_frame_arith⟩
      | guard_hyp call : creditSatGain _ _ _ _ = .ok _ _
        obtain ⟨_, sameSp, _, ctx⟩ := creditSatGain_spec (pf.leg hi) _ _ _ _ _ rfl rfl rfl rfl call
        have om := PflOwnerMatcherKept.of_hdr ctx.rh
        have step := PeelFrameAuto.StackStep.of_sp_eq 0 sameSp
      | guard_hyp call : settleFirewallLoss d m p (legPtrAt p i) _ _ _ _ = .ok _ _
        obtain ⟨om, step⟩ := settleFirewallLoss_om pf hi call
        have hStackLow := step.1
        have upper := step.2
      | guard_hyp call : realizeWinnerPnl d m p _ _ = .ok _ _
        obtain ⟨om, step⟩ := realizeWinnerPnl_om pf hi ⟨by svm_frame_arith, by svm_frame_arith⟩ call
        have hStackLow := step.1
        have upper := step.2
      | guard_hyp call : syncLegMargins m p i _ _ = .ok _ _
        obtain ⟨om, step⟩ := syncLegMargins_om pf hi _ ⟨by svm_frame_arith, by svm_frame_arith⟩ call
        have hStackLow := step.1
        have upper := step.2
      have saved' : PflOwnerMatcherKept p s mid := by
        apply PflOwnerMatcherKept.trans _ om
        apply saved.trans
        constructor
        · first
          | rfl
          | change readPubkey _ (p + PortfolioHeader.ownerOff) = readPubkey _ (p + PortfolioHeader.ownerOff)
            apply hframe.readPubkey_preserved
            · svm_frame_arith
            · exact (vh.field_noWrap (off := PortfolioHeader.ownerOff) (w := 32) (by decide)).2.1
            · intro x hx hw
              svm_frame_arith
        · first
          | rfl
          | change readPubkey _ (p + PortfolioHeader.matcherCtxOff) = readPubkey _ (p + PortfolioHeader.matcherCtxOff)
            apply hframe.readPubkey_preserved
            · svm_frame_arith
            · exact (vh.field_noWrap (off := PortfolioHeader.matcherCtxOff) (w := 32) (by decide)).2.1
            · intro x hx hw
              svm_frame_arith
      let anchor := mid
      have saved : PflOwnerMatcherKept p s anchor := saved'
      try have earlierLow := hstack.1
      try have earlierHigh := hstack.2
      try clear hframe hstack
      svm_symexec +split run using [ceilSat_frame]
      simp only [StackStep] at *
  all_goals
    try subst t
    exact saved

/-- Compiled `mode1Rest` preserves keeper `owner`/`matcherCtx` and proves post-takeover IM. -/
theorem mode1Rest_keeper_owner_matcher_im {dex mkt pfl lq : AccountView} {slotIdx : UInt64}
    (pf : PFrame dex.dataPtr mkt.dataPtr pfl.dataPtr) (hi : slotIdx.toNat < 8)
    (tf : TakerFrameU dex.dataPtr mkt.dataPtr pfl.dataPtr lq.dataPtr mkt.keyPtr)
    {sFee sPost : SvmState} (hSp : StackRoom sFee 456)
    {side : UInt8} {rawClose curSlot mid freshCtx oi : UInt64}
    (h : mode1Rest dex mkt pfl lq side rawClose curSlot mid freshCtx slotIdx oi sFee = .ok () sPost) :
    PflOwnerMatcherKept lq.dataPtr sFee sPost ∧
    (PortfolioHeader.read sPost lq.dataPtr).totalIm.toNat ≤
      (PortfolioHeader.read sPost lq.dataPtr).capital.toNat +
      (PortfolioHeader.read sPost lq.dataPtr).totalLockedMm.toNat := by
  obtain ⟨_, s4, hfind, h⟩ := (bind_ok_iff ..).mp (bind_require_ok h).2
  obtain ⟨hs8, hA4, hHq, _, _, _, hsp4, _⟩ := findOrAllocLegSlot_pres tf.pf _ _ hfind
  have hR4 := hSp.of_sp_eq hsp4
  obtain ⟨_, s6, hset, h⟩ := (bind_ok_iff ..).mp (bind_require_ok (bind_loadU8_ok h)).2
  obtain ⟨_, _, _, a6, _, _, st6, _⟩ := settleAndRefreshLeg_pres tf.pf hs8 curSlot hA4 (hR4.mono (by omega)) hset
  have k6 := settleAndRefreshLeg_om tf.pf hs8 (hR4.mono (by omega)) hset
  have hR6 := st6.room_after (need := 400) hR4
  obtain ⟨_, s7, hcr, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, _, _, _, _, st7, _⟩ :=
    creditLegRaw_pres tf.pf hs8 side rawClose curSlot (a6 ▸ hA4) (hR6.mono (by omega)) hcr
  have k7 := creditLegRaw_om tf.pf hs8 side rawClose curSlot (hR6.mono (by omega)) hcr
  have hR7 := st7.room_after (need := 360) hR6
  obtain ⟨_, s8, hIm, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hm8, st8⟩ := requirePortfolioIm_stack _ _ _ (hR7.mono (by omega)) hIm
  have hImOk := (TypedTradeAndLiqSpecs.requirePortfolioIm_header hIm).2
  have hHdr8 := (pfl_read_frame tf.pf hm8 (fun _ _ bad => bad)).1
  obtain ⟨_, _, hW9, _, _, _, _⟩ := debitFree_id_frame_gsum pf hi rawClose curSlot (st8.room_after (need := 40) hR7) h
  have hHdr9 := (pfl_read_frame tf.pf hW9 (pflFoot_disj tf.pf (spansDisjoint_symm tf.disj))).1
  refine ⟨(((PflOwnerMatcherKept.of_hdr hHq).trans k6).trans k7).trans
    (PflOwnerMatcherKept.of_hdr (hHdr9.trans hHdr8)), ?_⟩
  rwa [hHdr9]

/-- Compiled `liqFeeBlock` preserves `owner`, `dataLen`, `data` of non-SPL/2022 slots 3 and 5. -/
theorem feeBlock_foreign_keep {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {b : TxSlotBundle c metas signers ix w.progId 7} {hCpi : VerifyCpiHandler}
    {sFeeIn sFee : SvmState} {cap lock liqFee idx : UInt64}
    (P : DMPCtx c metas signers ix w.progId) (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hnd : ∀ i, b.nonDup i = true) (hPol : CpiPolicyAgave w.progId hCpi)
    (hi : idx.toNat < 8) (room : StackRoom sFeeIn 904)
    (cert : TxCert (b.sPreCpi hCpi) sFeeIn (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hCap : (PortfolioHeader.read sFeeIn (b.dataPtr 2)).capital = cap)
    (hLock : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) idx)).lockedMm = lock)
    (hMP : TypedLiqMeta.MPq (b.sPreCpi hCpi) sFeeIn) (hLe : liqFee.toNat ≤ cap.toNat + lock.toNat)
    (hVM : checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      (b.sPreCpi hCpi) = .ok () (b.sPreCpi hCpi))
    (hFeeBlk : liqFeeBlock (b.dataPtr 0) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) idx) cap lock liqFee
      (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (AccountView.keyPtr (b.slotPtr 0))
      sFeeIn = .ok () sFee) :
    ∀ j : Fin 7, j = 3 ∨ j = 5 →
      (b.acct j).owner ≠ splTokenProgId → (b.acct j).owner ≠ splToken2022ProgId →
      ∀ x, (inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
          inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) →
        sFee.mem x = b.sPre.mem x := by
  have prefixFrame : MemStackOr b.sPre sFeeIn (b.inDirtyDataSlots [0, 1, 2]) :=
    cert.1.weaken fun _ => pflFoot_inDirty b hnd P
  have preKeep {t : SvmState} (fr : MemStackOr b.sPre t (b.inDirtyDataSlots [0, 1, 2]))
      (j : Fin 7) (ch : j = 3 ∨ j = 5) {x : Ptr}
      (hx : inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
        inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) :
      t.mem x = b.sPre.mem x := by
    have hHi := (b.slot_info (hnd j)).2.1
    change (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + _ < 2 ^ 64 at hHi
    have hSp : inSpanNat (b.slotPtr j.val) (88 + (b.acct j).data.size) x := by
      have hLt (c : UInt64) (hc : c.toNat ≤ 88) : (b.slotPtr j.val + c).toNat = (b.slotPtr j.val).toNat + c.toNat :=
        u64_add_toNat_noWrap (by omega)
      have h40 : (40 : UInt64).toNat = 40 := rfl
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have h80 : (80 : UInt64).toNat = 80 := rfl
      rcases hx with hO | hD
      · have hOff := hLt 40 (by decide)
        change inSpan (b.slotPtr j.val + 40) 32 x at hO
        unfold inSpan at hO
        unfold inSpanNat
        rw [hOff, h40, h32] at hO
        omega
      · have hOff := hLt 80 (by decide)
        change inSpanNat (b.slotPtr j.val + 80) _ x at hD
        unfold inSpanNat at hD ⊢
        rw [hOff, h80] at hD
        omega
    have hNotIn : j.val ∉ [0, 1, 2] := by
      rcases ch with rfl | rfl
      all_goals decide
    exact mem_clean (ds1 := []) (fr.weaken fun _ => Or.inl ∘ Or.inl ∘ dirty_lift)
      (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j)) nofun (Or.inl hNotIn) (Nat.le_refl _) hSp
  rcases liqFeeBlock_readback pf hi _ _ liqFee _ _ _ _ _ hCap hLock hLe hFeeBlk with
    ⟨_, rfl⟩ | ⟨_, sD, _, _, ctxD, _, _, _, _, _, _, _, _, rt, hspD, hCPI⟩
  · exact fun j ch _ _ _ hx => preKeep prefixFrame j ch hx
  · have frD : MemStackOr b.sPre sD (dirtyData b ([0, 1, 2] : List (Fin 7))) :=
      prefixFrame.trans_same ((ctxD.w.weaken fun _ h => wall_pflFoot pf hi h).weaken
        fun _ => pflFoot_inDirty b hnd P)
    obtain ⟨hTok, _, _⟩ := TypedVaultWire.checkDexVaultAndMint_tok_vault b hnd hVM
    have seed := FrameAuto.slot_subspan (b := b) (i := 0) (off := ABI.accKeyOffset) (w := 32) (hnd 0)
      (Nat.le_trans (by decide) (Nat.le_add_left 10240 _))
    have hb := (room.of_sp_eq hspD).mono (by decide : 449 ≤ 904)
    have hCpiD : sD.cpiHandler = hCpi := rt.1.trans hMP.1
    have hCalD : sD.callerProgramId = pubkeyToBytes w.progId :=
      rt.2.trans (hMP.2.trans (serializeTx_resets_runtime c metas signers ix w.progId).2.2.2.2)
    have pol : CpiPolicyAgave (bytesToPubkey sD.callerProgramId) sD.cpiHandler := by
      rwa [hCalD, bytesToPubkey_pubkeyToBytes, hCpiD]
    have hdr (i : Fin 7) := b.slot_hdr_info_of_unchanged (hnd i)
      (b.hdr_unchanged_of_inDirtyDataSlots frD (hnd i))
    rcases hTok with hTok | hTok22
    · let slots : TransferSlots b := ⟨6, 5, 4, 3, 5, hnd 6, hnd 5, hnd 4, hnd 3, hnd 5, by decide, hTok⟩
      have ctx := TransferContext.of_bundle slots frD
      obtain ⟨out, _, _, _, _⟩ := spl_transfer_checked_signed_postgen_spec pol hb
        (TransferGeometry.of_context ctx).1 (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1)
        (FrameAuto.slot_spanValid seed (hnd 0)).2 (fun _ => ctx.disjoint) hCPI
      intro j ch hNeSpl _ _ _
      obtain ⟨_, _, hOwn5, hOwn3, _⟩ := out.pre
      rcases ch with rfl | rfl
      · exact False.elim (hNeSpl ((hdr 3).2.1.symm.trans hOwn3))
      · exact False.elim (hNeSpl ((hdr 5).2.1.symm.trans hOwn5))
    · obtain ⟨_, _, _, _, keep, _, _⟩ := TypedToken2022Vault.tokenTransferCheckedSigned_tok22_frame
        b hnd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide) (by decide) (by decide)
        (Or.inl rfl) hPol w.hProgNe2022 frD hCpiD hCalD (rt.3.trans hMP.3) hb.1 hb.2
        (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1) (FrameAuto.slot_spanValid seed (hnd 0)).2
        ((hdr 6).1.trans hTok22) hCPI
      intro j ch _ hNe22 x hx
      have hNeSlot : accOwner sD (b.slotPtr j.val) ≠ splToken2022ProgId := by
        rw [(hdr j).2.1]
        exact hNe22
      exact (keep j hNeSlot x hx).trans (preKeep frD j ch hx)

#print axioms mode1Rest_keeper_owner_matcher_im
#print axioms feeBlock_foreign_keep

end Percolator.Verify.TypedVaultLpMode1Pres

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpMode1Pres."
