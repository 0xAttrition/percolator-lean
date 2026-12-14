import Percolator.Verify.TypedCoreLiveFrameVault
import Percolator.Verify.TypedCoreMarketIdLiq
import Percolator.Verify.TypedTradeWire2

/-!
Account-data framing for initialized foreign accounts and `Market.marketId` preservation on live
markets for `handleLiquidate` (Core LiveOp `.liquidate`, across both liquidation modes and all
fee-transfer branches: zero fee, SPL Token v1, and Token-2022).
-/
namespace Percolator.Verify.TypedCoreLiveFrameLiq
open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Verify.AgaveAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedToken2022Vault Percolator.Verify.TypedTradeWire1
open Percolator.Verify.TypedKernelInvPfl Percolator.Verify.TypedLiqPhases
open Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedLiqId Percolator.Verify.TypedLiqEnv4
open Percolator.Verify.TypedLiqMeta (MPq)
open Percolator.Verify.TypedTradeWire2 Percolator.Verify.TypedCoreMarketIdKernels
open Percolator.Verify.TypedCoreMarketIdLiq Percolator.Verify.TypedCoreLiveFrameVault
section LiqFrame
variable {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
private theorem lt3 {j : Nat} (h : j ∈ [0, 1, 2]) : j < 3 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega
private theorem dataClear {b : TxSlotBundle c metas sg ix pid 7} {i : Fin 7} {ds : List Nat}
    (nd : b.nonDup i = true) (clean : i.val ∉ ds) {sz : UInt64}
    (fit : sz.toNat ≤ (b.acct i).data.size) (x : Ptr) (hx : inSpan (b.dataPtr i.val) sz x) :
    ¬ (b.inDirtySlots ds x ∨ x.toNat < ACC_MEM_LO.toNat) :=
  have r := FrameAuto.slot_data_span nd (Nat.le_add_right_of_le fit)
  fun h => slot_avoid b (ds0 := []) (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) clean
    ⟨Nat.le_trans r.1 hx.1, Nat.lt_of_lt_of_le hx.2 r.2⟩ (Or.inl nofun) (Or.imp_left Or.inr h)
private abbrev KeepSplSlots (b : TxSlotBundle c metas sg ix pid 7) (sFee : SvmState)
    (dsS : List Nat) : Prop :=
  ∀ {sPost : SvmState} {ds : List Nat}, MemStackOr sFee sPost (DirtyData b ds) →
    (∀ j ∈ ds, j < 3 ∨ j = 7) → ∀ j (hj : j < metas.length), j ∈ dsS →
    ∀ a, c.accts (metas[j]'hj).key = some a → a.owner ≠ splToken2022ProgId →
    (a.owner ≠ splTokenProgId ∨ a.data.size ≠ 165) →
    ∃ a', (commitTx c metas sg sPost).accts (metas[j]'hj).key = some a' ∧
      a'.owner = a.owner ∧ a'.data = a.data
private structure LiqFeeFrame (b : TxSlotBundle c metas sg ix pid 7)
    (hCpi : VerifyCpiHandler) (sFee : SvmState) (dsS : List Nat) : Prop where
  hdsS : ∀ j, j ∈ dsS → j = 3 ∨ j = 5
  foot : MemStackOr (b.sPreCpi hCpi) sFee (fun x =>
    (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots dsS x) ∨ x.toNat < ACC_MEM_LO.toNat)
  mid : KeepsMid (b.dataPtr 1) (b.sPreCpi hCpi) sFee
  room : StackRoom sFee 456
  keepSpl : KeepSplSlots b sFee dsS
private theorem liqFeeFrame_agree6 {b : TxSlotBundle c metas sg ix pid 7} {hCpi : VerifyCpiHandler}
    {sFee : SvmState} {dsS : List Nat} (FF : LiqFeeFrame b hCpi sFee dsS)
    (hnd : ∀ i, b.nonDup i = true) (x : Ptr) (hx : (b.slotPtr 6).toNat ≤ x.toNat) :
    sFee.mem x = (b.sPreCpi hCpi).mem x := by
  have above := Nat.le_trans (b.slot_info (hnd 6)).1 hx
  have below {ds' : List Nat} (earlier : ∀ j ∈ ds', j < 6) (hit : b.inDirtySlots ds' x) :
      x.toNat < (b.slotPtr 6).toNat := by
    obtain ⟨j, mem, ndj, _, _⟩ := hit
    have mono := slotPtr_mono b (Nat.le_of_lt (earlier j mem)) (Nat.le_trans (by decide : 6 ≤ 7) b.hLen)
    have sep := TxCommitFrame.slotDisjoint (Fin.ne_of_lt (earlier j mem)) ndj (hnd 6)
    change _ ≤ (b.slotPtr 6).toNat ∨ (b.slotPtr 6).toNat + _ + _ + _ ≤ _ at sep
    omega
  exact FF.foot x (not_or.mpr ⟨Nat.not_lt_of_ge (Nat.le_trans
    (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) above), not_or.mpr ⟨fun hit =>
      Nat.not_lt_of_ge hx (hit.elim
        (fun ⟨j, _, mj, _, hit⟩ => below (fun _ hj => Nat.lt_trans (lt3 hj) (by decide))
          (b.inDirtyDataSlots_sub_inDirtySlots ⟨⟨j, Nat.lt_trans (lt3 mj) (by decide)⟩, mj, hnd _, hit⟩))
        (below fun j hj => (FF.hdsS j hj).elim (fun h => h ▸ by decide) (fun h => h ▸ by decide))),
      Nat.not_lt_of_ge above⟩⟩)
private theorem feeRoom {sFeeIn sD sFee : SvmState} (room : StackRoom sFeeIn (448 + 456))
    (hspD : sD.stackSp = sFeeIn.stackSp) (hstk : sFee.stackSp = sD.stackSp - 448) :
    StackRoom sFee 456 := by
  have hb := (room.of_sp_eq hspD).mono (by decide : 449 ≤ 448 + 456)
  have hSub := (congrArg UInt64.toNat hstk).trans (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1))
  exact StackStep.room_after (need := 456) (k := 448) ((room.of_sp_eq hspD).mono (by omega))
    ⟨Nat.le_of_eq hSub.symm, Nat.le_trans (Nat.le_of_eq hSub) (Nat.sub_le _ _)⟩
private theorem liqFee_frame {b : TxSlotBundle c metas sg ix pid 7} {hCpi : VerifyCpiHandler}
    {sFeeIn sFee : SvmState} {cap lock liqFee slotIdx : UInt64}
    (P : DMPCtx c metas sg ix pid) (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hnd : ∀ i, b.nonDup i = true) (hPol : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId) (hi : slotIdx.toNat < 8) (room : StackRoom sFeeIn (448 + 456))
    (hF : MemStackOr (b.sPreCpi hCpi) sFeeIn (PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)))
    (hMidIn : KeepsMid (b.dataPtr 1) (b.sPreCpi hCpi) sFeeIn)
    (hCap : (PortfolioHeader.read sFeeIn (b.dataPtr 2)).capital = cap)
    (hLock : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm = lock)
    (hMP : MPq (b.sPreCpi hCpi) sFeeIn) (hLe : liqFee.toNat ≤ cap.toNat + lock.toNat)
    (hVM : checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      (b.sPreCpi hCpi) = .ok () (b.sPreCpi hCpi))
    (hFeeBlk : liqFeeBlock (b.dataPtr 0) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) slotIdx) cap lock
      liqFee (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3)
      (AccountView.keyPtr (b.slotPtr 0)) sFeeIn = .ok () sFee) :
    ∃ dsS, LiqFeeFrame b hCpi sFee dsS := by
  have preF : MemStackOr b.sPre sFeeIn (b.inDirtyDataSlots [0, 1, 2]) :=
    hF.weaken fun _ => pflFoot_inDirty b hnd P
  rcases liqFeeBlock_readback pf hi _ _ liqFee _ _ _ _ _ hCap hLock hLe hFeeBlk with
    ⟨-, rfl⟩ | ⟨_, sD, _, _, ctxD, _, _, _, _, _, _, _, _, rt, hspD, hCPI⟩
  · exact ⟨[], nofun, preF.weaken (fun _ => Or.inl ∘ Or.inl ∘ dirty_lift),
      hMidIn, room.mono (by omega), fun _ _ _ _ h => nomatch h⟩
  · have fr := preF.trans_same ((ctxD.w.weaken fun _ h => wall_pflFoot pf hi h).weaken
      fun _ => pflFoot_inDirty b hnd P)
    obtain ⟨hTok, -, -⟩ := TypedVaultWire.checkDexVaultAndMint_tok_vault b hnd hVM
    have frD : MemStackOr b.sPre sD (TxCommitFrame.dirtyData b ([0, 1, 2] : List (Fin 7))) := fr
    have seed := FrameAuto.slot_subspan (b := b) (i := 0) (off := ABI.accKeyOffset) (w := 32) (hnd 0)
      (Nat.le_trans (by decide) (Nat.le_add_left 10240 _))
    have hb := (room.of_sp_eq hspD).mono (by decide : 449 ≤ 448 + 456)
    have hCallerD : sD.callerProgramId = pubkeyToBytes pid :=
      rt.2.trans (hMP.2.trans (serializeTx_resets_runtime c metas sg ix pid).2.2.2.2)
    have hPolD : CpiPolicyAgave (bytesToPubkey sD.callerProgramId) sD.cpiHandler := by
      rwa [hCallerD, bytesToPubkey_pubkeyToBytes, rt.1.trans hMP.1]
    have hdr (i : Fin 7) := b.slot_hdr_info_of_unchanged (hnd i)
      (b.hdr_unchanged_of_inDirtyDataSlots fr (hnd i))
    have mkFrame (hstk : sFee.stackSp = sD.stackSp - 448)
        (cpiMem : MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat))
        (hKeepS : KeepSplSlots b sFee [5, 3]) : ∃ dsS, LiqFeeFrame b hCpi sFee dsS :=
      ⟨[5, 3], fun j h => (by simpa using h : j = 5 ∨ j = 3).symm,
        (fr.trans cpiMem).weaken fun _ h => h.elim (Or.inl ∘ Or.inl ∘ dirty_lift) (Or.imp_left Or.inr),
        (hMidIn.trans (congrArg Market.marketId ctxD.rm)).trans
          (congrArg Market.marketId (Market.read_eq_of_memStackOr pf.vm cpiMem
            (dataClear (b := b) (i := 1) (hnd 1) (by decide) (size_le P.hM P.szM)))),
        feeRoom room hspD hstk, hKeepS⟩
    rcases hTok with hTok | hTok22
    · let slots : TxCommitFrame.TransferSlots b :=
        ⟨6, 5, 4, 3, 5, hnd 6, hnd 5, hnd 4, hnd 3, hnd 5, by decide, hTok⟩
      have ctx := TransferContext.of_bundle slots frD
      obtain ⟨post, _, _, hstk, _⟩ := SplTransferAuto.spl_transfer_checked_signed_postgen_spec
        hPolD hb (SplTransferAuto.TransferGeometry.of_context ctx).1
        (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1) (FrameAuto.slot_spanValid seed (hnd 0)).2
        (fun _ => ctx.disjoint) hCPI
      obtain ⟨-, -, ownsSrc, ownsDst, lenSrc, lenDst, -⟩ := post.pre
      have z5 := (readAccDataLen_of_dataFrame frD (hnd 5)).symm.trans (congrArg UInt64.toNat lenSrc)
      have z3 := (readAccDataLen_of_dataFrame frD (hnd 3)).symm.trans (congrArg UInt64.toNat lenDst)
      refine mkFrame hstk (fun x hx => TxCommitFrame.transfer_slotFrame (hnd 5) (hnd 3) post.frame x
        (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h))) ?_
      intro _ _ _ _ j hj mem a ha _ hNSpl
      rcases (by simpa using mem : j = 5 ∨ j = 3) with rfl | rfl
      · exact hNSpl.elim (fun h => absurd (acctOrEmpty_eq_of_lookup ha ▸ ((hdr 5).2.1.symm.trans ownsSrc)) h)
          (fun h => absurd (acctOrEmpty_eq_of_lookup ha ▸ z5) h)
      · exact hNSpl.elim (fun h => absurd (acctOrEmpty_eq_of_lookup ha ▸ ((hdr 3).2.1.symm.trans ownsDst)) h)
          (fun h => absurd (acctOrEmpty_eq_of_lookup ha ▸ z3) h)
    · obtain ⟨hstk, _, _, hFr, hKeep, _, _⟩ := tokenTransferCheckedSigned_tok22_frame
        b hnd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide) (by decide) (by decide) (Or.inl rfl)
        hPol hNe22 frD (rt.1.trans hMP.1) hCallerD (rt.3.trans hMP.3) hb.1 hb.2
        (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1) (FrameAuto.slot_spanValid seed (hnd 0)).2
        ((hdr 6).1.trans hTok22) hCPI
      refine mkFrame hstk (fun x hx => hFr x (Nat.le_of_not_lt fun h => hx (.inr (.inr h)))
        fun h => hx (.inr (.inl h))) ?_
      intro sPost ds tail ds37 j hj mem a ha hN22 _
      have keepSlot (i : Fin 7) (hii : i = 5 ∨ i = 3) (hEq : (metas[j]'hj).key = b.key i) :
          ∃ a', (commitTx c metas sg sPost).accts (metas[j]'hj).key = some a' ∧
            a'.owner = a.owner ∧ a'.data = a.data := by
        rw [hEq] at ha ⊢
        have hNot22 : accOwner sD (b.slotPtr i.val) ≠ splToken2022ProgId :=
          fun he => hN22 (acctOrEmpty_eq_of_lookup ha ▸ ((hdr i).2.1.symm.trans he))
        exact (TypedVaultWire.commit_slot_unchanged_of_mem b (hnd i) fun x hx =>
          have hSub := TypedVaultWire.span_owner_or_data_sub_slot b (hnd i) hx
          (mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl) (Nat.lt_of_lt_of_le i.isLt b.hLen)
            (b.hNonDup i (hnd i)) nofun (Or.inl fun h => absurd (ds37 i.val h) (hii.elim (· ▸ by decide)
              (· ▸ by decide))) (Nat.le_refl _) hSub).trans ((hKeep i hNot22 x hx).trans
            (mem_clean (ds1 := []) (frD.weaken fun _ => Or.inl ∘ Or.inl ∘ dirty_lift)
              (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (hnd i)) nofun
              (Or.inl fun h => absurd (lt3 h) (hii.elim (· ▸ by decide) (· ▸ by decide)))
              (Nat.le_refl _) hSub))).1 a ha
      rcases (by simpa using mem : j = 5 ∨ j = 3) with rfl | rfl
      · exact keepSlot 5 (.inl rfl) rfl
      · exact keepSlot 3 (.inr rfl) rfl
private theorem finish_liq_frames {b : TxSlotBundle c metas sg ix pid 7} {hCpi : VerifyCpiHandler}
    {sFee post : SvmState} {dsS ex : List Nat} (P : DMPCtx c metas sg ix pid)
    (hnd : ∀ i, b.nonDup i = true) (hNe22 : pid ≠ splToken2022ProgId) (FF : LiqFeeFrame b hCpi sFee dsS)
    (ex7 : ∀ j ∈ ex, j = 7)
    (exPfl : ∀ j (hj : j < metas.length), j ∈ ex →
      ∃ oQ, c.accts (metas[j]'hj).key = some oQ ∧ oQ.owner = pid ∧
        oQ.data.size = portfolioLayout.totalSize.toNat)
    (tailMem : MemStackOr sFee post (DirtyData b ([0, 1, 2] ++ ex)))
    (midTail : KeepsMid (b.dataPtr 1) sFee post) :
    CoreOpFrames pid c (commitTx c metas sg post) := by
  have hL := b.hLen
  let D (k : Pubkey) : Prop :=
    ∃ j, ∃ hj : j < metas.length, j ∈ [0, 1, 2] ++ ex ++ dsS ∧ (metas[j]'hj).key = k
  have avoidD : SlotsAvoid c metas sg D
      (fun x => (DirtyData b ([0, 1, 2] ++ ex) x ∨ b.inDirtySlots dsS x) ∨ x.toNat < ACC_MEM_LO.toNat) :=
    fun j hj ndj clean x hx => slot_avoid b hj ndj
      (fun h => clean ⟨_, by omega, List.mem_append_right _ h, rfl⟩)
      (inSlotHeaderOrData_sub_inSlotFull (serializeTx_slot_info c metas sg ix pid b.hB hj ndj).2.1 hx)
      (Or.inl fun h => clean ⟨j, hj, List.mem_append_left _ h, rfl⟩)
  have ac := (accountFrame_of_avoid (pid := pid) (s := b.sPreCpi hCpi) b.hB rfl · avoidD)
    ((FF.foot.trans tailMem).weaken fun _ h => h.elim (Or.imp_left
      (Or.imp_left fun ⟨j, hj, m, n, s⟩ => ⟨j, hj, List.mem_append_left _ m, n, s⟩)) (Or.inl ∘ Or.inl))
  have ds37 : ∀ j ∈ ([0, 1, 2] ++ ex), j < 3 ∨ j = 7 := fun j h =>
    (List.mem_append.mp h).elim (.inl ∘ lt3) fun e => .inr (ex7 j e)
  have keepOther (k : Pubkey) (a : ChainAcct) (ha : c.accts k = some a) (hN22 : a.owner ≠ splToken2022ProgId)
      (hNSpl : a.owner ≠ splTokenProgId ∨ a.data.size ≠ 165)
      (hNP : a.owner ≠ pid ∨ (a.data.size ≠ Dex.size.toNat ∧ a.data.size ≠ PflOff.size.toNat ∧
        a.data.size ≠ portfolioLayout.totalSize.toNat)) (hN1 : k ≠ b.key 1) :
      ∃ a', (commitTx c metas sg post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data := by
    by_cases hD : D k
    · obtain ⟨j, hj, mem, rfl⟩ := hD
      rcases List.mem_append.mp mem with mem1 | memS
      · rcases List.mem_append.mp mem1 with mem012 | memEx
        · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by simpa using mem012
          · have hEq := Option.some.inj (ha.symm.trans P.hD)
            exact hNP.elim (fun h => absurd (hEq ▸ P.ownD) h) (fun h => absurd (hEq ▸ P.szD) h.1)
          · exact absurd rfl hN1
          · have hEq := Option.some.inj (ha.symm.trans P.hP)
            exact hNP.elim (fun h => absurd (hEq ▸ P.ownP) h) (fun h => absurd (hEq ▸ P.szP) h.2.1)
        · obtain ⟨oQ, hQ, oOw, oSz⟩ := exPfl j hj memEx
          have hEq := Option.some.inj (ha.symm.trans hQ)
          exact hNP.elim (fun h => absurd (hEq ▸ oOw) h) (fun h => absurd (hEq ▸ oSz) h.2.2)
      · exact FF.keepSpl tailMem ds37 j hj memS a ha hN22 hNSpl
    · obtain ⟨a', ha', ow, da, -⟩ := ac.present k a hD ha
      exact ⟨a', ha', ow, da⟩
  refine ⟨fun k a ha ho hNSpl hN22 _ _ =>
      keepOther k a ha hN22 (Or.inl hNSpl) (Or.inl ho)
        (fun e => ho ((congrArg ChainAcct.owner (Option.some.inj ((e ▸ ha).symm.trans P.hM))).trans P.ownM)),
    fun k m1 m2 h1 h2 l1 _ => ?_⟩
  by_cases e1 : k = b.key 1
  · subst e1
    have hdr1 : AccMemUnchanged b.sPre post (b.slotPtr 1) 88 := fun x hx =>
      ((mem_clean (ds1 := []) (tailMem.weaken fun _ => Or.inl ∘ Or.inl) (by omega)
        (b.hNonDup 1 (hnd 1)) nofun (Or.inr rfl) (Nat.le_add_right _ _) hx).trans
      (mem_clean FF.foot (by omega) (b.hNonDup 1 (hnd 1))
        (fun h => (FF.hdsS 1 h).elim (by omega) (by omega)) (Or.inr rfl) (Nat.le_add_right _ _) hx)).symm
    have rb := (TxCommitFrame.readback_of_header (b := b) (i := 1) ⟨hnd 1, P.wM⟩ hdr1).1
    have hEq2 : m2 = (commitTx c metas sg post).acctOrEmpty (b.key 1) := (acctOrEmpty_eq_of_lookup h2).symm
    have rd2 := rb.readStruct (svm_codec Market) (size_le P.hM P.szM)
    change Market.readBytes ((commitTx c metas sg post).acctOrEmpty (b.key 1)).data =
      Market.read post (b.dataPtr 1) at rd2
    change (Market.readBytes m2.data).marketId = (Market.readBytes m1.data).marketId
    rw [hEq2, rd2, FF.mid.trans midTail, Option.some.inj (h1.symm.trans P.hM), P.rdM]
    exact congrArg Market.marketId (dmp_mkt_mem (b.sPreCpi_mem hCpi) (b.dataPtr 1))
  · obtain ⟨a', ha', -, hda⟩ := keepOther k m1 h1 (l1.1 ▸ hNe22) (Or.inr (l1.2.1 ▸ by decide))
      (Or.inr ⟨l1.2.1 ▸ by decide, l1.2.1 ▸ by decide, l1.2.1 ▸ by decide⟩) e1
    cases Option.some.inj (h2.symm.trans ha')
    exact mid_eq_of_data hda
private theorem finish_liq_tail {b : TxSlotBundle c metas sg ix pid 7} {hCpi : VerifyCpiHandler}
    {sFee post : SvmState} {dsS : List Nat} {slotIdx n shortfall rawClose curSlot mid freshCtx : UInt64}
    {mode side : UInt8} (P : DMPCtx c metas sg ix pid)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)) (hnd : ∀ i, b.nonDup i = true)
    (hNe22 : pid ≠ splToken2022ProgId) (hi : slotIdx.toNat < 8)
    (hN : Input.numAccounts ACC_MEM_LO (b.sPreCpi hCpi) = .ok n (b.sPreCpi hCpi))
    (FF : LiqFeeFrame b hCpi sFee dsS)
    (hTail : liqTail (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) (b.slotPtr 6) b.progIdPtr n shortfall
      mode side rawClose curSlot mid freshCtx slotIdx sFee = .ok () post) :
    CoreOpFrames pid c (commitTx c metas sg post) := by
  by_cases hm1 : mode = 1
  · subst hm1
    obtain ⟨hn9, lq, lo, hlq, _, hG, oi, rest⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ hTail
    have feeHdr0 : AccMemUnchanged b.sPre sFee (b.slotPtr 0) 88 := fun _ hx =>
      (mem_clean FF.foot (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 0 (hnd 0))
        (fun h => (FF.hdsS 0 h).elim (by omega) (by omega)) (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
    obtain ⟨b8, rfl, ts⟩ := takeover_accounts b.hB hCpi b hnd (liqFeeFrame_agree6 FF hnd)
      (b.slot_hdr_info_of_unchanged (hnd 0) feeHdr0).1 hN hn9 pf (size_le P.hD P.szD)
      (size_le P.hM P.szM) (size_le P.hP P.szP) hlq hG
    obtain ⟨oQ, eQ, typed, -, -⟩ := ts.account
    obtain ⟨hU2, -⟩ := mode1_rest pf hi ts.frame FF.room rest
    have victim {x : Ptr} (h : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) :
        DirtyData b [0, 1, 2, 7] x :=
      let ⟨j, hj, mem, nj, lo, hi⟩ := dirty_lift (pflFoot_inDirty b hnd P h)
      ⟨j, hj, List.mem_append_left [7] mem, nj, lo, hi⟩
    have tMem : MemStackOr sFee post (DirtyData b ([0, 1, 2] ++ [7])) :=
      hU2.2.2.2.weaken fun x hx => hx.elim victim fun h => h.elim (victim ∘ .inl) fun h =>
        h.elim (victim ∘ .inr ∘ .inl) (span7_dirty b8 ts.canonical
          (acctOrEmpty_eq_of_lookup eQ ▸ (portfolioLayout_totalSize ▸ typed.2.1)))
    exact finish_liq_frames P hnd hNe22 FF (fun _ => List.mem_singleton.mp)
      (fun _ _ mem => by obtain rfl := List.mem_singleton.mp mem
                         exact ⟨oQ, eQ, typed.1, typed.2.1⟩) tMem (mode1Rest_mid pf hi ts.frame FF.room rest)
  · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ slotIdx hm1] at hTail
    obtain ⟨-, -, tMem, -, -⟩ := mode0_id_frame_gsum pf hi side _ curSlot (FF.room.mono (by omega)) hTail
    exact finish_liq_frames (ex := []) P hnd hNe22 FF nofun nofun
      (tMem.weaken fun _ h => dirty_lift (pflFoot_inDirty b hnd P h))
      (mode0Phase_mid pf hi side _ curSlot (FF.room.mono (by omega)) hTail)
/-- `handleLiquidate` preserves initialized foreign accounts and every live market's `marketId`. -/
theorem liquidate_coreOpFrames {hCpi : VerifyCpiHandler} {post : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    (hRun : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    CoreOpFrames pid c (commitTx c metas sg post) := by
  have hSp0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix pid hCpi (k := 2048) (by omega)
  obtain ⟨_, _, _, _, _, _, _, _, _, mode, side, n, _, _, slotIdx, curSlot, _, _, _, sIn, sSettle,
      _, hP⟩ := liq_prefix_state hSp0
    (fun _ _ _ _ _ _ _ _ _ hu hc hm hp => (liquidation_accounts hB hCpi hu hc hm hp).choose_spec.choose_spec.1) hRun
  obtain ⟨hU, hN, hDMP, hMD, hPD, hVM, _, _, hi, _, _, _, hIn, hLoc, hSettle, hFr, hStAll, -,
    liqFee, sFeeIn, sFee, hSt, hMP, hLe, _, hFeeBlk, hTail⟩ := hP
  obtain ⟨b, P, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
    liquidation_accounts hB hCpi hU hDMP hMD hPD
  have hSpIn : StackRoom sIn 56 := StackStep.room_after (need := 56) (k := 40) (hSp0.mono (by omega)) hIn.2
  have hA := (findLegLoop_spec (h := hLoc)).2.elim (·.2.2.1.1) fun h => absurd (h.1 ▸ hi) (by decide)
  obtain ⟨c2, -, -⟩ := o13_settle_cert pf hi hSpIn hA hSettle
  have hMem : MemStackOr sSettle sFeeIn (fun _ => False) := MemStackOr.trans_same hFr.1 hSt.2.1
  obtain ⟨hHdr, hLeg⟩ := pfl_read_frame pf hMem (fun _ _ h => h)
  have cert := ((o13_stack_cert pf hIn.1).trans c2).trans (o13_stack_cert pf hMem)
  have room : StackRoom sFeeIn (448 + 456) :=
    StackStep.room_after (k := 336 + 56) (hSp0.mono (by omega)) (hStAll.trans hSt.1)
  obtain ⟨dsS, FF⟩ := liqFee_frame P pf hnd hPol hNe22 hi room cert.1
    (liq_prefix_mid pf hi hSpIn hIn.1 hSettle hMem)
    (congrArg PortfolioHeader.capital hHdr) (congrArg Leg.lockedMm (hLeg slotIdx hi)) hMP hLe hVM hFeeBlk
  exact finish_liq_tail P pf hnd hNe22 hi hN FF hTail
end LiqFrame
#print axioms liquidate_coreOpFrames
end Percolator.Verify.TypedCoreLiveFrameLiq
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCoreLiveFrameLiq."
