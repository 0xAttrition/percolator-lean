import Percolator.Verify.TypedMarketSumsT1
import Percolator.Verify.TypedPortfolioSumsT2
namespace Percolator.Verify.TypedMarketSumsT2
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open TypedChainComposition TypedChainSums TypedTradeWire1 TypedTradeWire2 TypedLiqPhases TypedKernelInvPfl
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs TypedLiqMode1 TypedLiqId TypedLiqEnv4
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.AgaveAuto TypedMarketSumsTransport TypedMarketSumsT1
open TypedChainSums.Transport
theorem token_credit_frame {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {i : Fin 7} {ds : List Nat} {u t post : SvmState}
    (nd : b.nonDup i = true)
    (pre : MemStackOr b.sPre u (b.inDirtyDataSlots [0, 1, 2]))
    (tail : MemStackOr t post (DirtyData b ds)) (_clean : i.val ∉ ([0, 1, 2] : List Nat))
    (cleanT : i.val ∉ ds) (sz : (b.acct i).data.size = 165)
    (wr : metaIsWritable metas (b.key i) = true)
    (ownerU : accOwner u (b.slotPtr i.val) = splTokenProgId)
    (lenT : t.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165)
    (ownerT : accOwner t (b.slotPtr i.val) = splTokenProgId) :
    TypedMarketSumsTransport.KeyPres w.progId w.dexKey c (commitTx c metas signers post) (b.key i) := by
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
  exact TypedMarketSumsTransport.sized (TypedVaultSpecs.token_slot_present sz) rd.lookup sz
    (rd.data_size_eq.trans sz) (by decide)

structure FeeAccounting {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {w : TypedWorld} (b : TxSlotBundle c metas signers ix w.progId 7)
    (hCpi : VerifyCpiHandler) (t : SvmState) (ds : List Nat) : Prop where
  slots : ∀ j, j ∈ ds → j = 3 ∨ j = 5
  dexNe : b.key 0 ≠ w.dexKey → ∀ {post : SvmState} {ex : List Nat},
    MemStackOr t post (DirtyData b ex) → (∀ j ∈ ex, j < 3 ∨ j = 7) →
    (∀ j (hj : j < metas.length), j ∈ ds → (metas[j]'hj).key ≠ w.dexKey) ∨
    (∀ dA : ChainAcct, c.accts w.dexKey = some dA →
      ∃ d', (commitTx c metas signers post).accts w.dexKey = some d' ∧ d'.data = dA.data)
  foot : MemStackOr (b.sPreCpi hCpi) t (fun x =>
    (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots ds x) ∨ x.toNat < ACC_MEM_LO.toNat)
  tokens : ∀ {post : SvmState} {ex : List Nat}, MemStackOr t post (DirtyData b ex) →
    (∀ j ∈ ex, j < 3 ∨ j = 7) → ∀ j (hj : j < metas.length), j ∈ ds →
      TypedMarketSumsTransport.KeyPres w.progId w.dexKey c (commitTx c metas signers post) (metas[j]'hj).key

theorem fee_credit {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {sFeeIn sFee : SvmState} {cap lock liqFee slotIdx : UInt64}
    (accounts : DMPCtx c metas signers ix w.progId)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hnd : ∀ i, b.nonDup i = true) (hInv : w.Inv c) (hPol : CpiPolicyAgave w.progId hCpi)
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
      sFeeIn = .ok () sFee) : MktDelta sFeeIn sFee (b.dataPtr 0) (b.dataPtr 1) ∧
      ∃ ds, FeeAccounting b hCpi sFee ds := by
  have prefixFrame : MemStackOr b.sPre sFeeIn (b.inDirtyDataSlots [0, 1, 2]) :=
    cert.1.weaken fun _ => pflFoot_inDirty b hnd accounts
  rcases liqFeeBlock_readback pf hi _ _ liqFee _ _ _ _ _ capital lockedMm hLe run with
    ⟨-, rfl⟩ | ⟨_, sD, H, L, ctxD, _, _, _, hc, hl, _, debit, _, runtime, hspD, hCPI⟩
  · exact ⟨rfl, [], nofun, fun _ {_ _} _ _ => Or.inl (fun _ _ h => nomatch h),
      prefixFrame.weaken (fun _ => Or.inl ∘ Or.inl ∘ dirty_lift), fun _ _ => nofun⟩
  · have frame := prefixFrame.trans_same ((ctxD.w.weaken fun _ h => wall_pflFoot pf hi h).weaken
      fun _ => pflFoot_inDirty b hnd accounts)
    obtain ⟨tok, hOwn5, _⟩ := TypedVaultWire.checkDexVaultAndMint_tok_vault b hnd hVM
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
      obtain ⟨transferPost, cpiFrame, _, hstk, _⟩ := SplTransferAuto.spl_transfer_checked_signed_postgen_spec policy hb
        (SplTransferAuto.TransferGeometry.of_context ctx).1 (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1)
        (FrameAuto.slot_spanValid seed (hnd 0)).2 (fun _ => ctx.disjoint) hCPI
      obtain ⟨wSrc, wDst, ownSrc, ownDst, lenSrc, lenDst, _⟩ := transferPost.pre
      have z5 := (readAccDataLen_of_dataFrame frameD (hnd 5)).symm.trans (congrArg UInt64.toNat lenSrc)
      have z3 := (readAccDataLen_of_dataFrame frameD (hnd 3)).symm.trans (congrArg UInt64.toNat lenDst)
      have mem : MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) :=
        fun x hx => TxCommitFrame.transfer_slotFrame (hnd 5) (hnd 3) transferPost.frame x
          (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h))
      have eD := Dex.read_eq_of_memStackOr pf.vd mem
        (fun _ hx => clear (i := 0) (by decide) (size_le accounts.hD accounts.szD) hx)
      have eM := Market.read_eq_of_memStackOr pf.vm mem
        (fun _ hx => clear (i := 1) (by decide) (size_le accounts.hM accounts.szM) hx)
      have wr {i : Fin 7} (writable : SplTokenSpecs.accCallerWritable sD (b.slotPtr i.val) = true) :
          metaIsWritable metas (b.key i) = true :=
        (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c metas signers ix w.progId b.hB hPrivD
          (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (hnd i))).mp writable
      refine ⟨by simp only [MktDelta, eD, eM, ctxD.rd, ctxD.rm, feeDex, dexMarketCredit],
        [5, 3], fun j hj => (by simpa using hj : j = 5 ∨ j = 3).symm, ?_,
        (frame.trans mem).weaken (fun _ hit => hit.elim
          (Or.inl ∘ Or.inl ∘ dirty_lift) (Or.imp_left Or.inr)), ?_⟩
      · intro _ _ _ _ _
        refine Or.inl fun j hj hit eq => ?_
        obtain ⟨d, _, hd, typed, _⟩ := id hInv
        rcases (by simpa using hit : j = 5 ∨ j = 3) with rfl | rfl
        · have e5 := z5
          change (c.acctOrEmpty (metas[5]'_).key).data.size = 165 at e5
          rw [eq, AgaveAuto.acctOrEmpty_eq_of_lookup hd] at e5
          exact (by decide : (136 : Nat) ≠ 165) (typed.2.1.symm.trans e5)
        · have e3 := z3
          change (c.acctOrEmpty (metas[3]'_).key).data.size = 165 at e3
          rw [eq, AgaveAuto.acctOrEmpty_eq_of_lookup hd] at e3
          exact (by decide : (136 : Nat) ≠ 165) (typed.2.1.symm.trans e3)
      · intro post ex tail slots j hj hit
        rcases (by simpa using hit : j = 5 ∨ j = 3) with rfl | rfl
        · exact token_credit_frame (hnd 5) frame tail (by decide)
            (fun hit => (slots 5 hit).elim (by omega) (by omega)) z5 (wr wSrc)
            ownSrc transferPost.srcLen transferPost.srcOwner
        · exact token_credit_frame (hnd 3) frame tail (by decide)
            (fun hit => (slots 3 hit).elim (by omega) (by omega)) z3 (wr wDst)
            ownDst transferPost.dstLen transferPost.dstOwner
    · obtain ⟨_, _, _, hFr, hKeep, hGuard, _⟩ := TypedToken2022Vault.tokenTransferCheckedSigned_tok22_frame
        b hnd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide) (by decide) (by decide) (Or.inl rfl)
        hPol w.hProgNe2022 frameD (runtime.1.trans hMP.1) caller hPrivD hb.1 hb.2
        (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1) (FrameAuto.slot_spanValid seed (hnd 0)).2
        ((hdr 6).1.trans hTok22) hCPI
      have mem : MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) :=
        fun x hx => hFr x (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h))
      have eD := Dex.read_eq_of_memStackOr pf.vd mem
        (fun _ hx => clear (i := 0) (by decide) (size_le accounts.hD accounts.szD) hx)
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
      refine ⟨by simp only [MktDelta, eD, eM, ctxD.rd, ctxD.rm, feeDex, dexMarketCredit],
        [5, 3], fun j hj => (by simpa using hj : j = 5 ∨ j = 3).symm, ?_,
        (frame.trans mem).weaken (fun _ hit => hit.elim
          (Or.inl ∘ Or.inl ∘ dirty_lift) (Or.imp_left Or.inr)), ?_⟩
      · intro _ post ex tail slots
        by_cases k3 : b.key 3 = w.dexKey
        · refine Or.inr fun dA hdA => ?_
          obtain ⟨d', hd', _, hda⟩ := (slotKeep tail slots 3 (.inr rfl) (by
            have eq3 : b.acct 3 = dA := (congrArg c.acctOrEmpty k3).trans (acctOrEmpty_eq_of_lookup hdA)
            obtain ⟨dA0, _, hdA0, hDl, -⟩ := id hInv
            obtain rfl : dA0 = dA := Option.some.inj (hdA0.symm.trans hdA)
            rw [eq3, hDl.1]
            exact w.hProgNe2022)).1 dA (k3.symm ▸ hdA)
          exact ⟨d', k3 ▸ hd', hda⟩
        · refine Or.inl fun j hj hit eq => ?_
          have hj53 : j = 5 ∨ j = 3 := by simpa using hit
          rcases hj53 with rfl | rfl
          · obtain ⟨dA0, _, hdA0, hDl, -⟩ := id hInv
            have eq5 : b.acct 5 = dA0 := (congrArg c.acctOrEmpty eq).trans (acctOrEmpty_eq_of_lookup hdA0)
            exact w.hProgNe2022 (hDl.1.symm.trans (eq5 ▸ hOwn5.trans hTok22))
          · exact k3 eq
      · intro post ex tail slots j hj hit
        have tokPres (i : Fin 7) (hi : i = 5 ∨ i = 3) :
            TypedMarketSumsTransport.KeyPres w.progId w.dexKey c (commitTx c metas signers post) (b.key i) := by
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
            obtain ⟨hP, hQ⟩ := TypedVaultWire.commit_slot_not_progOwned b (hnd i)
              (hOwn22 ▸ w.hProgNe2022.symm) (hGuard h22 i hi ((hdr i).2.1.trans hOwn22)) ownerMem
            exact TypedMarketSumsTransport.nonlive_key (fun a ha hm => absurd hm.1 (hP a ha))
              (fun a' ha' hm => absurd hm.1 (hQ a' ha'))
          · obtain ⟨hK1, hK2⟩ := slotKeep tail slots i hi hOwn22
            exact TypedMarketSumsTransport.framed (D := fun x => x ≠ b.key i)
              ⟨fun _ a hn ha => by
                simp only [ne_eq, Decidable.not_not] at hn
                subst hn
                exact hK1 a ha,
                fun _ hn hNone a' ha' => by
                  simp only [ne_eq, Decidable.not_not] at hn
                  subst hn
                  exact hK2 hNone a' ha'⟩ (by simp)
        have hj53 : j = 5 ∨ j = 3 := by simpa using hit
        rcases hj53 with rfl | rfl
        · exact tokPres 5 (.inl rfl)
        · exact tokPres 3 (.inr rfl)

theorem commit_frames {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {u t : SvmState} {ds ex : List Nat}
    (_hnd : ∀ i, b.nonDup i = true) (fee : FeeAccounting b hCpi u ds)
    (tail : MemStackOr u t (DirtyData b ([0, 1, 2] ++ ex))) (_ex7 : ∀ j ∈ ex, j = 7) :
    (∀ j (hj : j < metas.length), NdSlot c metas signers j hj → j < 3 ∨ j = 7 →
      AccMemUnchanged b.sPre t (b.slotPtr j) 88) ∧
    TypedMarketSumsTransport.CreditFrame c (commitTx c metas signers t)
      (fun k => ∃ j, ∃ hj : j < metas.length, j ∈ [0, 1, 2] ++ ex ++ ds ∧ (metas[j]'hj).key = k) := by
  have first3 {j : Nat} (mem : j ∈ [0, 1, 2]) : j < 3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    omega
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
        (fun k => ∃ j, ∃ hj : j < metas.length,
          j ∈ [0, 1, 2] ++ ex ++ ds ∧ (metas[j]'hj).key = k)
        (fun x => (DirtyData b ([0, 1, 2] ++ ex) x ∨ b.inDirtySlots ds x) ∨
          x.toNat < ACC_MEM_LO.toNat) := by
      intro j hj ndj clean x hx
      exact slot_avoid b hj ndj
        (fun hit => clean ⟨j, hj, List.mem_append_right _ hit, rfl⟩)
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

theorem commit_marketSums {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {u t : SvmState} {ds ex : List Nat}
    (P : DMPCtx c metas signers ix w.progId) (hnd : ∀ i, b.nonDup i = true)
    (inv : w.Inv c) (sums : MarketSums w.progId c w.dexKey) (fee : FeeAccounting b hCpi u ds)
    (tail : MemStackOr u t (DirtyData b ([0, 1, 2] ++ ex))) (ex7 : ∀ j ∈ ex, j = 7)
    (extra : ∀ j (hj : j < metas.length), j ∈ ex →
      TypedMarketSumsTransport.KeyPres w.progId w.dexKey c (commitTx c metas signers t) (metas[j]'hj).key ∧
        (metas[j]'hj).key ≠ w.dexKey)
    (ident : DMId (b.sPreCpi hCpi) t (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (delta : MktDelta (b.sPreCpi hCpi) t (b.dataPtr 0) (b.dataPtr 1)) :
    MarketSums w.progId (commitTx c metas signers t) w.dexKey := by
  obtain ⟨header, frame⟩ := commit_frames hnd fee tail ex7
  have read (i : Fin 7) (small : i.val < 3) (wr : metaIsWritable metas (b.key i) = true) :=
    (TxCommitFrame.readback_of_header (b := b) ⟨hnd i, wr⟩
      (header i.val (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (hnd i)) (.inl small))).1
  have rd := read 0 (by decide) P.wD
  have rm := read 1 (by decide) P.wM
  have rp := read 2 (by decide) P.wP
  have oldD : b.acct 0 = P.oD := acctOrEmpty_eq_of_lookup P.hD
  have oldM : b.acct 1 = P.oM := acctOrEmpty_eq_of_lookup P.hM
  have oldP : b.acct 2 = P.oP := acctOrEmpty_eq_of_lookup P.hP
  have dp : dexOf ((commitTx c metas signers t).acctOrEmpty (b.key 0)) = Dex.read t (b.dataPtr 0) :=
    rd.readStruct (svm_codec Dex) (size_le P.hD P.szD)
  have mp : mktOf ((commitTx c metas signers t).acctOrEmpty (b.key 1)) = Market.read t (b.dataPtr 1) :=
    rm.readStruct (svm_codec Market) (size_le P.hM P.szM)
  have slots : ∀ j ∈ [0, 1, 2] ++ ex, j < 3 ∨ j = 7 := by
    intro j hit
    rcases List.mem_append.mp hit with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
    · exact .inr (ex7 j h)
  have other (k : Pubkey) (ne : k ≠ b.key 1) :
      TypedMarketSumsTransport.KeyPres w.progId w.dexKey c (commitTx c metas signers t) k := by
    by_cases dx : k = b.key 0
    · subst k
      exact TypedMarketSumsTransport.sized P.hD rd.lookup P.szD (rd.data_size_eq.trans (oldD ▸ P.szD)) (by decide)
    by_cases pfl : k = b.key 2
    · subst k
      exact TypedMarketSumsTransport.sized P.hP rp.lookup P.szP (rp.data_size_eq.trans (oldP ▸ P.szP)) (by decide)
    by_cases dirty : ∃ j, ∃ hj : j < metas.length,
        j ∈ [0, 1, 2] ++ ex ++ ds ∧ (metas[j]'hj).key = k
    · obtain ⟨j, hj, hit, key⟩ := dirty
      rcases List.mem_append.mp hit with body | token
      · rcases List.mem_append.mp body with small | ext
        · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by simpa using small
          · exact (dx key.symm).elim
          · exact (ne key.symm).elim
          · exact (pfl key.symm).elim
        · exact key ▸ (extra j hj ext).1
      · exact key ▸ fee.tokens tail slots j hj token
    · exact TypedMarketSumsTransport.framed frame dirty
  apply sums.of_single_update (key := b.key 1)
  · intro k a live
    by_cases eq : k = b.key 1
    · exact .inl eq
    · exact .inr ((other k eq).2 a live)
  · exact fun k ne => (other k ne).1
  · have pre : IsMktAcct w.progId P.oM := ⟨P.ownM, P.szM, P.magM⟩
    have preM : mktOf P.oM = Market.read (b.sPreCpi hCpi) (b.dataPtr 1) :=
      P.rdM.trans (dmp_mkt_mem (b.sPreCpi_mem hCpi) _).symm
    have preD : dexOf P.oD = Dex.read (b.sPreCpi hCpi) (b.dataPtr 0) :=
      P.rdD.trans (dmp_dex_mem (b.sPreCpi_mem hCpi) _).symm
    have post : IsMktAcct w.progId ((commitTx c metas signers t).acctOrEmpty (b.key 1)) := by
      refine ⟨rm.owner_eq.trans (oldM ▸ P.ownM), rm.data_size_eq.trans (oldM ▸ P.szM), ?_⟩
      change (mktOf _).magic = _
      rw [mp, ident.2.1, ← preM]
      exact P.magM
    have link : (mktOf P.oM).dex = b.key 0 := (congrArg Market.dex P.rdM).trans P.mktDex
    have linkPost : (mktOf ((commitTx c metas signers t).acctOrEmpty (b.key 1))).dex = b.key 0 :=
      (congrArg Market.dex mp).trans (ident.2.2.1.trans
        ((dmp_mkt_mem (b.sPreCpi_mem hCpi) _ |> congrArg Market.dex).trans P.mktDex))
    rw [TypedMarketSumsTransport.credit_lookup (show c.accts (b.key 1) = some P.oM from P.hM),
      TypedMarketSumsTransport.credit_lookup rm.lookup]
    simp only [pre, post, true_and, link, linkPost]
    by_cases eq : w.dexKey = b.key 0
    · change c.acctOrEmpty (b.key 0) = P.oD at oldD
      simp only [eq, ite_true, dp, oldD, marketCredit, mp]
      simpa only [MktDelta, ← preD, ← preM, marketCredit, mc] using delta
    · rcases fee.dexNe (Ne.symm eq) tail slots with hDexNe | hDexKeep
      · obtain ⟨d, _, hd, typed, _⟩ := id inv
        obtain ⟨d', hd', _, bytes⟩ := frame.present w.dexKey d (by
          rintro ⟨j, hj, hit, key⟩
          rcases List.mem_append.mp hit with body | token
          · rcases List.mem_append.mp body with small | ext
            · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by simpa using small
              · exact eq key.symm
              · exact TypedChainSums.Transport.key_ne_dex b 1 inv P.hM (P.szM ▸ by decide) key.symm
              · exact TypedChainSums.Transport.key_ne_dex b 2 inv P.hP (P.szP ▸ by decide) key.symm
            · exact (extra j hj ext).2 key
          · exact hDexNe j hj token key) hd
        simp only [Ne.symm eq, ite_false, Nat.add_zero, Chain.acctOrEmpty, hd', hd, dexOf, bytes]
      · obtain ⟨d, _, hd, _⟩ := inv
        obtain ⟨d', hd', bytes⟩ := hDexKeep d hd
        simp only [Ne.symm eq, ite_false, Nat.add_zero, Chain.acctOrEmpty, hd', hd, dexOf, bytes]
theorem raw_mktDelta {d m p i raw cur : Ptr} {s t : SvmState} {side : Option UInt8}
    (pf : PFrame d m p) (hi : i.toNat < 8) (room : StackRoom s 40)
    (run : rawLegOp m p i raw cur side s = .ok () t) : MktDelta s t d m := by
  obtain ⟨_, _, _, c, _⟩ := rawLeg_effect pf hi room run
  simp only [MktDelta, c.rd, c.rm, mc]
theorem adl_step {a b r : UInt64} {s t : SvmState} (room : StackRoom s 8)
    (h : deriveAdlU64 a b s = .ok r t) : StackStep s t 8 ∧ MemStackOr s t (fun _ => False) :=
  ⟨(deriveAdlU64_spec room h).2.2.1, (deriveAdlU64_spec room h).2.2.2.1⟩
theorem prop_step {a b c r : UInt64} {s t : SvmState} (room : StackRoom s 8)
    (h : proportionalOiForRawU64 a b c s = .ok r t) : StackStep s t 8 ∧ MemStackOr s t (fun _ => False) :=
  ⟨(proportionalOiForRawU64_spec room h).2.1, (proportionalOiForRawU64_spec room h).2.2.1⟩
theorem adl_mktDelta {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (side : UInt8) (raw : UInt64) (room : StackRoom s 48)
    (h : adlActive m side raw s = .ok () t) : MktDelta s t d m := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  unfold adlActive at h
  svm_symexec h using [prop_step, adl_step]
  have c := ((c.stackOnly f hproportionalOiForRawU64_1).stackOnly f hderiveAdlU64_1).stackOnly f hderiveAdlU64_1_1
  have sr : StackRoom _ 16 := hstack.room_after (room.mono (by omega))
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · setM Market.read_after_set_status
    have next := close_mktDelta pf (side == SIDE_LONG) raw true (sr.of_sp_eq (storeU8_sp hk)) h
    simpa only [MktDelta, c.rd, c.rm, mc] using next
  · obtain ⟨_, h⟩ := bind_require_ok h
    setM Market.read_after_set_oiLong
    have hstack := StackStep.of_sp hstack (storeU64_sp hk)
    setM Market.read_after_set_oiShort
    have hstack := StackStep.of_sp hstack (storeU64_sp hk)
    setM Market.read_after_set_rawBasisLong
    have hstack := StackStep.of_sp hstack (storeU64_sp hk)
    setM Market.read_after_set_rawBasisShort
    have hstack := StackStep.of_sp hstack (storeU64_sp hk)
    bd
    obtain ⟨_, _, st⟩ := deriveAdlU64_spec (hstack.room_after (need := 8) (room.mono (by omega))) hk
    have c := c.stackOnly f st.2.1
    setM Market.read_after_set_adlLong
    have hstack := StackStep.of_sp (hstack.trans st.1) (storeU64_sp hk)
    bd
    obtain ⟨_, _, st⟩ := deriveAdlU64_spec (hstack.room_after (need := 8) (room.mono (by omega))) hk
    have c := c.stackOnly f st.2.1
    obtain ⟨read, writes⟩ := Market.read_after_set_adlShort _ _ _ _ f.vm h
    have c := c.wM f (by decide) (by decide) (c.rm ▸ read) writes
    simp only [MktDelta, c.rd, c.rm, mc]
theorem mode0_mktDelta {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (side : UInt8) (raw cur : UInt64) (room : StackRoom s 128)
    (h : mode0Phase m p i side raw cur s = .ok () t) : MktDelta s t d m := by
  replace h := bind_loadU8_ok h
  rw [← ite_bind_solana, ← ite_bind_solana] at h
  obtain ⟨_, u, close, h⟩ := (bind_ok_iff ..).mp h
  have balance : MktDelta s u d m := by
    split at close
    · exact close_mktDelta pf (side == SIDE_LONG) raw true (room.mono (by omega)) close
    · exact adl_mktDelta pf hi side raw (room.mono (by omega)) close
  have step : StackStep s u 64 := (IdK.run (hr := fun _ => room.mono (by omega)) (hok := close) (by
    have c := cl3 false d m
    apply IdK.mono
    unfold adlActive proportionalOiForRawU64 deriveAdlU64
    ikunf
    repeat' first | exact close_idk3_long pf _ _ | exact close_idk3_short pf _ _ | ik3s | omega)).1
  bdn ret v debit
  exact balance.trans ((raw_mktDelta (side := none) pf hi (step.room_after (room.mono (by omega))) debit).trans
    (free_mktDelta pf hi h))
theorem mode1_mktDelta {dex mkt victim takeover : AccountView}
    (pf : PFrame dex.dataPtr mkt.dataPtr victim.dataPtr) {i : UInt64} (hi : i.toNat < 8)
    (tf : TakerFrameU dex.dataPtr mkt.dataPtr victim.dataPtr takeover.dataPtr mkt.keyPtr)
    {side : UInt8} {raw cur mid fresh oi : UInt64} {s t : SvmState} (room : StackRoom s 456)
    (h : mode1Rest dex mkt victim takeover side raw cur mid fresh i oi s = .ok () t) :
    MktDelta s t dex.dataPtr mkt.dataPtr := by
  obtain ⟨j, s4, find, h⟩ := (bind_ok_iff ..).mp (bind_require_ok h).2
  obtain ⟨hj, _, dx4, mk4, _⟩ :=
    findOrAllocLegSlot_preserves_lockedMm tf.pf tf.keyDisj tf.keyNW s s4 find
  obtain ⟨_, active, _, _, _, _, sp4, _⟩ := TypedTradeWire3.findOrAllocLegSlot_pres tf.pf _ _ find
  have room4 := room.of_sp_eq sp4
  obtain ⟨_, s6, settle, h⟩ := (bind_ok_iff ..).mp (bind_require_ok (bind_loadU8_ok h)).2
  have b6 := settleAndRefreshLeg_mktDelta tf.pf hj (room4.mono (by omega)) settle
  obtain ⟨_, step6, _⟩ := o13_settle_cert tf.pf hj (room4.mono (by omega)) active settle
  have room6 := step6.room_after (need := 400) room4
  obtain ⟨_, s7, raw7, h⟩ := (bind_ok_iff ..).mp h
  have b7 := raw_mktDelta (side := some side) tf.pf hj (room6.mono (by omega)) raw7
  obtain ⟨_, _, _, _, _, _, step7, _⟩ := TypedTradeWire3.creditLegRaw_pres tf.pf hj side raw cur
    ((settleAndRefreshLeg_id tf.pf hj (room4.mono (by omega)) settle).2 ▸ active)
    (room6.mono (by omega)) raw7
  have room7 := step7.room_after (need := 360) room6
  obtain ⟨_, s8, im, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨mem8, step8⟩ := requirePortfolioIm_stack _ _ _ (room7.mono (by omega)) im
  obtain ⟨_, v, debit, free⟩ := (bind_ok_iff ..).mp h
  exact (MktDelta.of_reads dx4 mk4).trans (b6.trans (b7.trans ((stack_mktDelta pf mem8).trans
    ((raw_mktDelta (side := none) pf hi (step8.room_after (room7.mono (by omega))) debit).trans
      (free_mktDelta pf hi free)))))
theorem liquidate_preserves_marketSums {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (bounds : AgaveTxBounds c metas signers ix) (inv : w.Inv c)
    (sums : MarketSums w.progId c w.dexKey) (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.VaultSeedScope .liquidate metas)
    (run : LiveOp.liquidate.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    MarketSums w.progId (commitTx c metas signers sPost) w.dexKey := by
  have room0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 2048) (by omega)
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, i,
      cur, mid, shortfall, fresh, sIn, sSettle, sFresh, parsed⟩ := liq_prefix_state room0
    (fun _ _ _ _ _ _ _ _ _ hu hc hm hp =>
      (liquidation_accounts bounds hCpi hu hc hm hp).choose_spec.choose_spec.1) run
  obtain ⟨unpack, num, checks, md, pd, vm, _, _, hi, _, _, _, input, loc, settle, refresh, steps, _,
    liqFee, feeIn, feeOut, feeStep, metadata, bound, _, feeRun, tail⟩ := parsed
  obtain ⟨b, P, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
    liquidation_accounts bounds hCpi unpack checks md pd
  have roomIn : StackRoom sIn 56 := input.2.room_after (need := 56) (room0.mono (by omega))
  have active := (findLegLoop_spec (h := loc)).2.elim (·.2.2.1.1)
    fun h => absurd (h.1 ▸ hi) (by decide)
  obtain ⟨cert2, _, act2⟩ := o13_settle_cert pf hi roomIn active settle
  have mem : MemStackOr sSettle feeIn (fun _ => False) := MemStackOr.trans_same refresh.1 feeStep.2.1
  obtain ⟨header, legs⟩ := pfl_read_frame pf mem (fun _ _ bad => bad)
  have legFrame : Leg.read feeIn (legPtrAt (b.dataPtr 2) i) =
      Leg.read sSettle (legPtrAt (b.dataPtr 2) i) := legs i hi
  have act : (Leg.read feeIn (legPtrAt (b.dataPtr 2) i)).active ≠ 0 := by
    rw [legFrame]
    exact act2 ▸ active
  have cert := ((o13_stack_cert pf input.1).trans cert2).trans (o13_stack_cert pf mem)
  have roomFee : StackRoom feeIn 904 :=
    (steps.trans feeStep.1).room_after (room0.mono (by omega))
  obtain ⟨feeDS, fee, FS⟩ := fee_stage P pf hnd inv policy h22 signer scope hi roomFee cert act
    (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
  obtain ⟨deltaFee, ds, FA⟩ := fee_credit P pf hnd inv policy h22 hi roomFee cert
    (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
  have balance := ((stack_mktDelta pf input.1).trans
    (settleAndRefreshLeg_mktDelta pf hi roomIn settle)).trans
      ((stack_mktDelta pf mem).trans deltaFee)
  by_cases mode1 : mode = 1
  · subst mode
    obtain ⟨nine, lq, lo, cursor, _, guards, oi, rest⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ tail
    have feeHdr : AccMemUnchanged b.sPre feeOut (b.slotPtr 0) 88 := fun _ hx =>
      (mem_clean FS.foot (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 0 (hnd 0))
        (fun hit => by
          rcases FS.hdsS 0 hit with h | h
          all_goals omega) (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
    obtain ⟨b8, rfl, ts⟩ := takeover_accounts b.hB hCpi b hnd (FS.agree6 hnd)
      (b.slot_hdr_info_of_unchanged (hnd 0) feeHdr).1 num nine pf (size_le P.hD P.szD)
        (size_le P.hM P.szM) (size_le P.hP P.szP) cursor guards
    obtain ⟨oQ, oldQ, typedQ, _, _⟩ := ts.account
    have zQ : oQ.data.size = PflOff.size.toNat := portfolioLayout_totalSize ▸ typedQ.2.1
    obtain ⟨out, _⟩ := mode1_rest pf hi ts.frame FS.room rest
    have victim {x : Ptr} (hit : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) :
        DirtyData b [0, 1, 2, 7] x := by
      obtain ⟨j, hj, hit, ndj, span⟩ := dirty_lift (pflFoot_inDirty b hnd P hit)
      exact ⟨j, hj, List.mem_append_left [7] hit, ndj, span⟩
    have tailMem : MemStackOr feeOut sPost (DirtyData b ([0, 1, 2] ++ [7])) :=
      out.2.2.2.weaken fun x hx => hx.elim victim fun h =>
        h.elim (victim ∘ .inl) fun h => h.elim (victim ∘ .inr ∘ .inl)
          (span7_dirty b8 ts.canonical (acctOrEmpty_eq_of_lookup oldQ ▸ zQ))
    apply commit_marketSums P hnd inv sums FA tailMem (fun _ => List.mem_singleton.mp) ?_
      (FS.id.trans out.1) (balance.trans (mode1_mktDelta pf hi ts.frame FS.room rest))
    intro j hj hit
    obtain rfl := List.mem_singleton.mp hit
    obtain ⟨hdr, _⟩ := commit_frames hnd FA tailMem (fun _ => List.mem_singleton.mp)
    have read := (TxCommitFrame.readback_of_header (b := b8) (i := 7) ⟨ts.canonical, ts.writable⟩
      (hdr 7 (Nat.lt_of_lt_of_le (by decide) b8.hLen) (b8.hNonDup 7 ts.canonical) (.inr rfl))).1
    exact ⟨TypedMarketSumsTransport.sized oldQ read.lookup zQ
      (read.data_size_eq.trans (show (b8.acct 7).data.size = _ from
        (congrArg (fun a : ChainAcct => a.data.size) (acctOrEmpty_eq_of_lookup oldQ)).trans zQ)) (by decide),
      Ne.symm (TypedChainSums.Transport.key_ne_dex b8 7 inv oldQ (zQ ▸ by decide))⟩
  · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ i mode1] at tail
    obtain ⟨ident, _, frame, _, _⟩ := mode0_id_frame_gsum pf hi side _ cur
      (FS.room.mono (by omega)) tail
    exact commit_marketSums P hnd inv sums FA
      (frame.weaken fun _ hit => dirty_lift (pflFoot_inDirty b hnd P hit)) nofun nofun
      (FS.id.trans ident) (balance.trans (mode0_mktDelta pf hi side _ cur (FS.room.mono (by omega)) tail))
end Percolator.Verify.TypedMarketSumsT2
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketSumsT2."
