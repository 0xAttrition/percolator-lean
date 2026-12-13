import Percolator.Verify.TypedOiLeRawT1
import Percolator.Verify.TypedPoolBucketT2Fee
import LeanSVM.Verify.Hygiene

/-!
# Fee-Stage Preservation for Op 12 (`liquidate`) `AllMarketsOiLeRaw` (Issue #135)
-/

namespace Percolator.Verify.TypedOiLeRawT2Fee

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open TypedChainComposition TypedChainSums TypedTradeWire1 TypedTradeWire2 TypedLiqPhases
open TypedKernelInvPfl Percolator.Core.Kernels Percolator.Core.Kernels.Specs TypedLiqMode1
open TypedLiqId TypedLiqEnv4 LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.AgaveAuto
open TypedMarketSumsTransport TypedMarketSumsT1 TypedMarketSumsT2
open TypedOiLeRawBase TypedPoolBucketT2Fee

structure OiFeeAccounting {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {w : TypedWorld} (b : TxSlotBundle c metas signers ix w.progId 7)
    (hCpi : VerifyCpiHandler) (t : SvmState) (ds : List Nat) : Prop where
  slots : ∀ j, j ∈ ds → j = 3 ∨ j = 5
  foot : MemStackOr (b.sPreCpi hCpi) t (fun x =>
    (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots ds x) ∨ x.toNat < ACC_MEM_LO.toNat)
  tokens : ∀ {post : SvmState} {ex : List Nat}, MemStackOr t post (DirtyData b ex) →
    (∀ j ∈ ex, j < 3 ∨ j = 7) → AllMarketsOiLeRaw w.progId w.dexKey c →
    ∀ j (hj : j < metas.length), j ∈ ds →
      OiKeyOk w.progId w.dexKey (commitTx c metas signers post) (metas[j]'hj).key

private theorem oi_token_frame {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {i : Fin 7} {ds : List Nat} {u t post : SvmState} (nd : b.nonDup i = true)
    (pre : MemStackOr b.sPre u (b.inDirtyDataSlots [0, 1, 2]))
    (tail : MemStackOr t post (DirtyData b ds)) (cleanT : i.val ∉ ds)
    (sz : (b.acct i).data.size = 165) (wr : metaIsWritable metas (b.key i) = true)
    (ownerU : accOwner u (b.slotPtr i.val) = splTokenProgId)
    (lenT : t.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165)
    (ownerT : accOwner t (b.slotPtr i.val) = splTokenProgId) :
    OiKeyOk w.progId w.dexKey (commitTx c metas signers post) (b.key i) := by
  have old := (b.slot_hdr_info_of_unchanged nd (b.hdr_unchanged_of_inDirtyDataSlots pre nd)).2.1.symm.trans ownerU
  have header : AccMemUnchanged post t (b.slotPtr i.val) 253 := fun _ hx =>
    mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl)
      (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) nofun (Or.inl cleanT)
      (sz ▸ (by decide : 253 ≤ 88 + 165)) hx
  have valid := FrameAuto.slot_spanValid
    (FrameAuto.slot_base_span (b := b) (i := i) (w := 253)
      (Nat.le_trans (by decide) (Nat.le_add_left 10240 _))) nd
  have len := (header.readU64 (off := ABI.accDataLenOffset) valid (by decide)).trans lenT
  have own := (header.readPubkey (off := ABI.accOwnerOffset) valid (by decide)).trans ownerT
  have rd := TxCommitFrame.readback_of_fields ⟨nd, wr⟩ (own.trans old.symm)
    ((congrArg UInt64.toNat len).trans sz.symm)
  exact oiKey_of_sized rd.lookup (rd.data_size_eq.trans sz) (by decide)

theorem oi_fee_stage {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {sFeeIn sFee : SvmState} {cap lock liqFee slotIdx : UInt64}
    (accounts : DMPCtx c metas signers ix w.progId)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hnd : ∀ i, b.nonDup i = true) (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (hi : slotIdx.toNat < 8) (room : StackRoom sFeeIn 904)
    (cert : TxCert (b.sPreCpi hCpi) sFeeIn (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (capital : (PortfolioHeader.read sFeeIn (b.dataPtr 2)).capital = cap)
    (lockedMm : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm = lock)
    (hMP : TypedLiqMeta.MPq (b.sPreCpi hCpi) sFeeIn) (hLe : liqFee.toNat ≤ cap.toNat + lock.toNat)
    (hVM : checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      (b.sPreCpi hCpi) = .ok () (b.sPreCpi hCpi))
    (run : liqFeeBlock (b.dataPtr 0) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) slotIdx) cap lock liqFee
      (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (AccountView.keyPtr (b.slotPtr 0))
      sFeeIn = .ok () sFee) :
    Market.read sFee (b.dataPtr 1) = Market.read sFeeIn (b.dataPtr 1) ∧
    ∃ ds, OiFeeAccounting b hCpi sFee ds := by
  have prefixFrame : MemStackOr b.sPre sFeeIn (b.inDirtyDataSlots [0, 1, 2]) :=
    cert.1.weaken fun _ => pflFoot_inDirty b hnd accounts
  rcases liqFeeBlock_readback pf hi _ _ liqFee _ _ _ _ _ capital lockedMm hLe run with
    ⟨-, rfl⟩ | ⟨_, sD, _, _, ctxD, _, _, _, _, _, _, _, _, runtime, hspD, hCPI⟩
  · exact ⟨rfl, [], nofun, prefixFrame.weaken (fun _ => Or.inl ∘ Or.inl ∘ dirty_lift),
      fun _ _ _ => nofun⟩
  · have frame := prefixFrame.trans_same ((ctxD.w.weaken fun _ h => wall_pflFoot pf hi h).weaken
      fun _ => pflFoot_inDirty b hnd accounts)
    obtain ⟨tok, _, _⟩ := TypedVaultWire.checkDexVaultAndMint_tok_vault b hnd hVM
    have frameD : MemStackOr b.sPre sD (TxCommitFrame.dirtyData b ([0, 1, 2] : List (Fin 7))) := frame
    have seed := FrameAuto.slot_subspan (b := b) (i := 0) (off := ABI.accKeyOffset) (w := 32) (hnd 0)
      (Nat.le_trans (by decide) (Nat.le_add_left 10240 _))
    have hb := (room.of_sp_eq hspD).mono (by decide : 449 ≤ 448 + 456)
    have caller : sD.callerProgramId = pubkeyToBytes w.progId :=
      runtime.2.trans (hMP.2.trans (serializeTx_resets_runtime c metas signers ix w.progId).2.2.2.2)
    have policy : CpiPolicyAgave (bytesToPubkey sD.callerProgramId) sD.cpiHandler := by
      rwa [caller, bytesToPubkey_pubkeyToBytes, runtime.1.trans hMP.1]
    have hdr (i : Fin 7) := b.slot_hdr_info_of_unchanged (hnd i) (b.hdr_unchanged_of_inDirtyDataSlots frame (hnd i))
    have hPrivD : sD.callerSlotPrivileges = b.sPre.callerSlotPrivileges := runtime.3.trans hMP.3
    have clear {i : Fin 7} (clean : i.val ∉ ([5, 3] : List Nat)) {sz : UInt64}
        (fit : sz.toNat ≤ (b.acct i).data.size) {x : Ptr} (hx : inSpan (b.dataPtr i.val) sz x) :
        ¬ (b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) := by
      have r := FrameAuto.slot_data_span (hnd i) (Nat.le_add_right_of_le fit)
      exact slot_avoid b (ds0 := []) (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (hnd i)) clean
        ⟨Nat.le_trans r.1 hx.1, Nat.lt_of_lt_of_le hx.2 r.2⟩ (Or.inl nofun) ∘ Or.imp_left Or.inr
    rcases tok with tok | hTok22
    · let slots : TxCommitFrame.TransferSlots b :=
        ⟨6, 5, 4, 3, 5, hnd 6, hnd 5, hnd 4, hnd 3, hnd 5, by decide, tok⟩
      have ctx := TransferContext.of_bundle slots frameD
      obtain ⟨transferPost, _, _, _, _⟩ := SplTransferAuto.spl_transfer_checked_signed_postgen_spec policy hb
        (SplTransferAuto.TransferGeometry.of_context ctx).1 (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1)
        (FrameAuto.slot_spanValid seed (hnd 0)).2 (fun _ => ctx.disjoint) hCPI
      obtain ⟨wSrc, wDst, ownSrc, ownDst, lenSrc, lenDst, _⟩ := transferPost.pre
      have z5 := (readAccDataLen_of_dataFrame frameD (hnd 5)).symm.trans (congrArg UInt64.toNat lenSrc)
      have z3 := (readAccDataLen_of_dataFrame frameD (hnd 3)).symm.trans (congrArg UInt64.toNat lenDst)
      have mem : MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) :=
        fun x hx => TxCommitFrame.transfer_slotFrame (hnd 5) (hnd 3) transferPost.frame x
          (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h))
      have eM := Market.read_eq_of_memStackOr pf.vm mem
        (fun _ hx => clear (i := 1) (by decide) (size_le accounts.hM accounts.szM) hx)
      have wr {i : Fin 7} (writable : SplTokenSpecs.accCallerWritable sD (b.slotPtr i.val) = true) :
          metaIsWritable metas (b.key i) = true :=
        (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c metas signers ix w.progId b.hB hPrivD
          (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (hnd i))).mp writable
      refine ⟨eM.trans ctxD.rm, [5, 3], fun j hj => (by simpa using hj : j = 5 ∨ j = 3).symm,
        (frame.trans mem).weaken (fun _ hit => hit.elim
          (Or.inl ∘ Or.inl ∘ dirty_lift) (Or.imp_left Or.inr)), ?_⟩
      intro post ex tail slots _ j hj hit
      rcases (by simpa using hit : j = 5 ∨ j = 3) with rfl | rfl
      · exact oi_token_frame (hnd 5) frame tail
          (fun hit => (slots 5 hit).elim (by omega) (by omega)) z5 (wr wSrc)
          ownSrc transferPost.srcLen transferPost.srcOwner
      · exact oi_token_frame (hnd 3) frame tail
          (fun hit => (slots 3 hit).elim (by omega) (by omega)) z3 (wr wDst)
          ownDst transferPost.dstLen transferPost.dstOwner
    · obtain ⟨_, _, _, hFr, hKeep, hGuard, _⟩ := TypedToken2022Vault.tokenTransferCheckedSigned_tok22_frame
        b hnd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide) (by decide) (by decide) (Or.inl rfl)
        hPol w.hProgNe2022 frameD (runtime.1.trans hMP.1) caller hPrivD hb.1 hb.2
        (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1) (FrameAuto.slot_spanValid seed (hnd 0)).2
        ((hdr 6).1.trans hTok22) hCPI
      have mem : MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) :=
        fun x hx => hFr x (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h))
      have eM := Market.read_eq_of_memStackOr pf.vm mem
        (fun _ hx => clear (i := 1) (by decide) (size_le accounts.hM accounts.szM) hx)
      have slotKeep {post : SvmState} {ex : List Nat} (tail : MemStackOr sFee post (DirtyData b ex))
          (slots : ∀ j ∈ ex, j < 3 ∨ j = 7) (j : Fin 7) (hj : j = 5 ∨ j = 3)
          (hNot22 : (b.acct j).owner ≠ splToken2022ProgId) :=
        TypedVaultWire.commit_slot_unchanged_of_mem b (hnd j) fun x hx =>
          have hSub := TypedVaultWire.span_owner_or_data_sub_slot b (hnd j) hx
          have clEx : j.val ∉ ex := fun h => by
            have := slots j.val h
            have := hj.imp (congrArg Fin.val) (congrArg Fin.val)
            omega
          have cl012 : j.val ∉ ([0, 1, 2] : List Nat) := fun h => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            have := hj.imp (congrArg Fin.val) (congrArg Fin.val)
            omega
          have hPostFee := mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl)
            (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j)) nofun (Or.inl clEx) (Nat.le_refl _) hSub
          have hDPre := mem_clean (ds1 := []) (frameD.weaken fun _ => Or.inl ∘ Or.inl ∘ dirty_lift)
            (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j)) nofun (Or.inl cl012) (Nat.le_refl _) hSub
          hPostFee.trans ((hKeep j ((hdr j).2.1.symm ▸ hNot22) x hx).trans hDPre)
      refine ⟨eM.trans ctxD.rm, [5, 3], fun j hj => (by simpa using hj : j = 5 ∨ j = 3).symm,
        (frame.trans mem).weaken (fun _ hit => hit.elim
          (Or.inl ∘ Or.inl ∘ dirty_lift) (Or.imp_left Or.inr)), ?_⟩
      intro post ex tail slots hAll j hj hit
      have tokPres (i : Fin 7) (hi : i = 5 ∨ i = 3) :
          OiKeyOk w.progId w.dexKey (commitTx c metas signers post) (b.key i) := by
        by_cases hOwn22 : (b.acct i).owner = splToken2022ProgId
        · have clEx : i.val ∉ ex := fun h => by
            have := slots i.val h
            have := hi.imp (congrArg Fin.val) (congrArg Fin.val)
            omega
          have hInfo := b.slot_info (hnd i)
          have ownerMem : ∀ x : Ptr, inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 32 x →
              post.mem x = sFee.mem x := fun x hx => by
            have ho := ownerPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
            have h32 : (32 : UInt64).toNat = 32 := rfl
            unfold inSpan at hx
            exact mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl)
              (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (hnd i)) nofun (Or.inl clEx)
              (Nat.le_add_right 88 _) ⟨by omega, by omega⟩
          obtain ⟨_, hQ⟩ := TypedVaultWire.commit_slot_not_progOwned b (hnd i)
            (hOwn22 ▸ w.hProgNe2022.symm) (hGuard h22 i hi ((hdr i).2.1.trans hOwn22)) ownerMem
          exact oiKey_of_nonlive fun a' ha' hm => absurd hm.1 (hQ a' ha')
        · obtain ⟨hK1, hK2⟩ := slotKeep tail slots i hi hOwn22
          exact oiKey_of_framed hAll (D := fun x => x ≠ b.key i)
            ⟨fun _ a hn ha => by
              simp only [ne_eq, Decidable.not_not] at hn
              subst hn
              exact hK1 a ha,
              fun _ hn hNone a' ha' => by
                simp only [ne_eq, Decidable.not_not] at hn
                subst hn
                exact hK2 hNone a' ha'⟩ (by simp)
      rcases (by simpa using hit : j = 5 ∨ j = 3) with rfl | rfl
      · exact tokPres 5 (.inl rfl)
      · exact tokPres 3 (.inr rfl)

theorem oi_commit_frames {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {u t : SvmState} {ds ex : List Nat}
    (_hnd : ∀ i, b.nonDup i = true) (fee : OiFeeAccounting b hCpi u ds)
    (tail : MemStackOr u t (DirtyData b ([0, 1, 2] ++ ex))) (_ex7 : ∀ j ∈ ex, j = 7) :
    (∀ j (hj : j < metas.length), NdSlot c metas signers j hj → j < 3 ∨ j = 7 →
      AccMemUnchanged b.sPre t (b.slotPtr j) 88) ∧
    TypedMarketSumsTransport.CreditFrame c (commitTx c metas signers t)
      (fun k => ∃ j, ∃ hj : j < metas.length, j ∈ [0, 1, 2] ++ ex ++ ds ∧ (metas[j]'hj).key = k) := by
  constructor
  · intro j hj ndj small
    have feeHdr : AccMemUnchanged b.sPre u (b.slotPtr j) 88 := fun _ hx =>
      (mem_clean fee.foot hj ndj (fun hit => by
        rcases fee.slots j hit with h | h
        all_goals omega) (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
    exact feeHdr.trans fun _ hx =>
      (mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl) hj ndj nofun
        (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
  · have avoid : SlotsAvoid c metas signers
        (fun k => ∃ j, ∃ hj : j < metas.length, j ∈ [0, 1, 2] ++ ex ++ ds ∧ (metas[j]'hj).key = k)
        (fun x => (DirtyData b ([0, 1, 2] ++ ex) x ∨ b.inDirtySlots ds x) ∨ x.toNat < ACC_MEM_LO.toNat) := by
      intro j hj ndj clean x hx
      exact slot_avoid b hj ndj (fun hit => clean ⟨j, hj, List.mem_append_right _ hit, rfl⟩)
        (inSlotHeaderOrData_sub_inSlotFull
          (serializeTx_slot_info c metas signers ix w.progId b.hB hj ndj).2.1 hx)
        (Or.inl fun hit => clean ⟨j, hj, List.mem_append_left _ hit, rfl⟩)
    have frame := accountFrame_of_avoid (pid := w.progId) (s := b.sPreCpi hCpi) b.hB rfl
      ((fee.foot.trans tail).weaken fun _ hit => hit.elim
        (Or.imp_left (Or.imp_left fun ⟨j, hj, mem, ndj, span⟩ =>
          ⟨j, hj, List.mem_append_left _ mem, ndj, span⟩)) (Or.inl ∘ Or.inl)) avoid
    exact ⟨fun k a clean ha => by
      obtain ⟨a', ha', owner, bytes, _⟩ := frame.present k a clean ha
      exact ⟨a', ha', owner, bytes⟩, frame.absent⟩

#print axioms oi_fee_stage

end Percolator.Verify.TypedOiLeRawT2Fee

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOiLeRawT2Fee."
