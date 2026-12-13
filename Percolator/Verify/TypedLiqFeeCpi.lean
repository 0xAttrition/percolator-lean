/-
  Reusable SPL / Token-2022 CPI framing for `liqFeeBlock` (Issue #137):
  proves that under `AgaveTxBounds` and `CpiPolicyAgave`, `liqFeeBlock` preserves the market
  account, victim leg identity, and other legs byte-for-byte, debits `liqFee` exactly from
  `capital + lockedMm` and `capital + totalLockedMm`, preserves program-owned accounts in slots
  3 and 5 (`cpiOwnKeep`), and provides `agree6_of_feeFoot`.
-/
import Percolator.Verify.TypedToken2022Vault
import Percolator.Verify.TypedLiqEnv4
import Percolator.Verify.TypedVaultWire
import Percolator.Verify.TypedTradeWire2
import Percolator.Verify.TypedLiqFeePrefix
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify Percolator.Verify.TypedLiqPhases Percolator.Verify.TypedLiqMode1
open Percolator.Verify.TypedLiqId Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedTradeWire2
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedLiqFeePrefix

namespace Percolator.Verify.TypedLiqFeeCpi

/-- Verified post-state of `liqFeeBlock` covering both classic SPL Token and Token-2022 CPIs. -/
structure LiqFeeOut {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (b : TxSlotBundle c metas sg ix pid 7) (hCpi : VerifyCpiHandler)
    (slotIdx freeCap legLock liqFee : UInt64) (sFeeIn sFee : SvmState) : Prop where
  mktEq      : Market.read sFee (b.dataPtr 1) = Market.read sFeeIn (b.dataPtr 1)
  hdrMag     : (PortfolioHeader.read sFee (b.dataPtr 2)).magic =
      (PortfolioHeader.read sFeeIn (b.dataPtr 2)).magic
  capLeg     : (PortfolioHeader.read sFee (b.dataPtr 2)).capital.toNat +
      (Leg.read sFee (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm.toNat + liqFee.toNat =
      freeCap.toNat + legLock.toNat
  capTot     : (PortfolioHeader.read sFee (b.dataPtr 2)).capital.toNat +
      (PortfolioHeader.read sFee (b.dataPtr 2)).totalLockedMm.toNat + liqFee.toNat =
      freeCap.toNat + (PortfolioHeader.read sFeeIn (b.dataPtr 2)).totalLockedMm.toNat
  sideEq     : (Leg.read sFee (legPtrAt (b.dataPtr 2) slotIdx)).side =
      (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).side
  rawEq      : (Leg.read sFee (legPtrAt (b.dataPtr 2) slotIdx)).rawBasis =
      (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).rawBasis
  ekEq       : (Leg.read sFee (legPtrAt (b.dataPtr 2) slotIdx)).entryK =
      (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).entryK
  pnlEq      : (Leg.read sFee (legPtrAt (b.dataPtr 2) slotIdx)).posPnl =
      (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).posPnl
  actEq      : (Leg.read sFee (legPtrAt (b.dataPtr 2) slotIdx)).active =
      (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).active
  midEq      : (Leg.read sFee (legPtrAt (b.dataPtr 2) slotIdx)).marketId =
      (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).marketId
  otherLegs  : ∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx →
      Leg.read sFee (legPtrAt (b.dataPtr 2) j) = Leg.read sFeeIn (legPtrAt (b.dataPtr 2) j)
  roomFee    : StackRoom sFee 456
  feeFoot    : MemStackOr (b.sPreCpi hCpi) sFee
      (fun x => (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots [5, 3] x) ∨ x.toNat < ACC_MEM_LO.toNat)
  cpiOwnKeep : ∀ j : Fin 7, (j = 3 ∨ j = 5) → (b.acct j).owner = pid → pid ≠ splTokenProgId →
      ∀ x, (inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
        inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) →
        sFee.mem x = (b.sPreCpi hCpi).mem x

private theorem cpi_room_456 {sD sFee : SvmState} (hRoom : StackRoom sD (448 + 456))
    (hstk : sFee.stackSp = sD.stackSp - 448) : StackRoom sFee 456 := by
  have h448 : (448 : UInt64).toNat = 448 := rfl
  have h1 := hRoom.1
  have h2 := hRoom.2
  have hSub := MathAuto.toNat_sub_eq (a := sD.stackSp) (b := 448) (by omega)
  have hEq : sFee.stackSp.toNat = sD.stackSp.toNat - 448 :=
    (congrArg UInt64.toNat hstk).trans (hSub.trans (by omega))
  exact ⟨by omega, by omega⟩

private theorem pre_keep_of_dirty3 {c metas sg ix pid} {hCpi : VerifyCpiHandler}
    (b : TxSlotBundle c metas sg ix pid 7) (hnd : ∀ i, b.nonDup i = true) {s : SvmState}
    (fr : MemStackOr b.sPre s (b.inDirtyDataSlots [0, 1, 2]))
    (j : Fin 7) (hj : j = 3 ∨ j = 5) (x : Ptr)
    (hx : inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
      inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) :
    s.mem x = (b.sPreCpi hCpi).mem x := by
  have hI := b.slot_info (hnd j)
  have hW := hI.2.1
  have hOOff : ABI.accOwnerOffset.toNat = 40 := rfl
  have hDOff : ABI.accDataLenOffset.toNat = 80 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h40 : (AccountView.ownerPtr (b.slotPtr j.val)).toNat = (b.slotPtr j.val).toNat + 40 := by
    unfold AccountView.ownerPtr
    exact (u64_add_toNat_noWrap (by omega)).trans (by omega)
  have h80 : (b.slotPtr j.val + ABI.accDataLenOffset).toNat = (b.slotPtr j.val).toNat + 80 :=
    (u64_add_toNat_noWrap (by omega)).trans (by omega)
  have hF : inSlotFull (b.slotPtr j.val) (b.acct j).data.size x := by
    rcases hx with hO | hD
    · unfold inSpan at hO
      rw [h40, h32] at hO
      exact ⟨by omega, by omega⟩
    · unfold inSpanNat at hD
      rw [h80] at hD
      exact ⟨by omega, by omega⟩
  have hNotIn : j.val ∉ ([0, 1, 2] : List Nat) :=
    hj.elim (fun h => h ▸ by decide) (fun h => h ▸ by decide)
  have hSt : STACK_MEM_HI.toNat ≤ x.toNat :=
    Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) (Nat.le_trans hI.1 hF.1)
  exact (fr x (fun h => h.elim (Nat.not_lt_of_ge hSt) fun hd =>
    slot_avoid b (ds0 := [0, 1, 2]) (ds1 := []) (Nat.lt_of_lt_of_le j.isLt b.hLen)
      (b.hNonDup j (hnd j)) nofun hF (Or.inl hNotIn) (Or.inl (Or.inl (dirty_lift hd))))).trans
    (congrFun (serializeTxWithCpi_mem c metas sg ix pid hCpi).symm x)

private theorem clear_data_from_53 {c metas sg ix pid}
    (b : TxSlotBundle c metas sg ix pid 7) (hnd : ∀ i, b.nonDup i = true)
    (i : Fin 7) (hiNe : i.val ≠ 3 ∧ i.val ≠ 5) {sz : UInt64}
    (hSz : sz.toNat ≤ (b.acct i).data.size) :
    ∀ x, inSpan (b.dataPtr i.val) sz x → ¬ (b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) := by
  intro x hx
  have r := FrameAuto.slot_data_span (b := b) (i := i) (hnd i) (Nat.le_add_right_of_le hSz)
  have hAvoid : i.val ∉ ([5, 3] : List Nat) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  exact fun h => slot_avoid b (ds0 := []) (Nat.lt_of_lt_of_le i.isLt b.hLen)
    (b.hNonDup i (hnd i)) hAvoid ⟨Nat.le_trans r.1 hx.1, Nat.lt_of_lt_of_le hx.2 r.2⟩
    (Or.inl nofun) (Or.imp_left Or.inr h)

private theorem cpi_preserves_mkt_pfl {c metas sg ix pid}
    (b : TxSlotBundle c metas sg ix pid 7) (accounts : DMPCtx c metas sg ix pid)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)) (hnd : ∀ i, b.nonDup i = true)
    {sD sFee : SvmState}
    (cpiMem : MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat)) :
    Market.read sFee (b.dataPtr 1) = Market.read sD (b.dataPtr 1) ∧
    PortfolioHeader.read sFee (b.dataPtr 2) = PortfolioHeader.read sD (b.dataPtr 2) ∧
    (∀ j : UInt64, j.toNat < 8 →
      Leg.read sFee (legPtrAt (b.dataPtr 2) j) = Leg.read sD (legPtrAt (b.dataPtr 2) j)) := by
  have hClr1 := clear_data_from_53 b hnd 1 (by decide) (size_le accounts.hM accounts.szM)
  have hClr2 := clear_data_from_53 b hnd 2 (by decide) (size_le accounts.hP accounts.szP)
  obtain ⟨hH, hL⟩ := pfl_read_frame pf cpiMem hClr2
  exact ⟨Market.read_eq_of_memStackOr pf.vm cpiMem hClr1, hH, hL⟩

/-- Full `liqFeeBlock` post-state characterization across BOTH classic SPL Token and Token-2022. -/
theorem liqFeeBlock_dmp_preserve {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    (b : TxSlotBundle c metas sg ix pid 7) (accounts : DMPCtx c metas sg ix pid)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)) (hnd : ∀ i, b.nonDup i = true)
    (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    (hVM : checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      (b.sPreCpi hCpi) = .ok () (b.sPreCpi hCpi))
    {slotIdx freeCap legLock liqFee : UInt64} {sFeeIn sFee : SvmState} (hi : slotIdx.toNat < 8)
    (hCap : (PortfolioHeader.read sFeeIn (b.dataPtr 2)).capital = freeCap)
    (hLk : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm = legLock)
    (hLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (prefixFrame : MemStackOr b.sPre sFeeIn (b.inDirtyDataSlots [0, 1, 2]))
    (hMP : TypedLiqMeta.MPq (b.sPreCpi hCpi) sFeeIn) (room : StackRoom sFeeIn (448 + 456))
    (hFeeBlk : liqFeeBlock (b.dataPtr 0) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) slotIdx)
      freeCap legLock liqFee (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3)
      (AccountView.keyPtr (b.slotPtr 0)) sFeeIn = .ok () sFee) :
    LiqFeeOut b hCpi slotIdx freeCap legLock liqFee sFeeIn sFee := by
  by_cases hp : liqFee > 0
  · obtain ⟨sD, H', L', ctxD, hLShape, hMagD, hCapD, hTlmD, hLkD, runtime, hspD, hCPI⟩ :=
      liqFeeBlock_prefix_exact pf hi freeCap legLock liqFee _ _ _ _ _ hCap hLk hLe hp hFeeBlk
    have hFfLe : (feeFreeOf liqFee freeCap).toNat ≤ liqFee.toNat := by
      unfold feeFreeOf
      have := minU_toNat liqFee freeCap
      unfold minU at this
      omega
    have hFlNat : (liqFee - feeFreeOf liqFee freeCap).toNat =
        liqFee.toNat - (feeFreeOf liqFee freeCap).toNat := MathAuto.toNat_sub_eq hFfLe
    have hD_other : ∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx →
        Leg.read sD (legPtrAt (b.dataPtr 2) j) = Leg.read sFeeIn (legPtrAt (b.dataPtr 2) j) :=
      fun j hj hne => Ctx.other_leg pf hi hj hne.symm ctxD
    have frame : MemStackOr b.sPre sD (b.inDirtyDataSlots [0, 1, 2]) :=
      prefixFrame.trans_same ((ctxD.w.weaken fun _ h => wall_pflFoot pf hi h).weaken
        fun _ => pflFoot_inDirty b hnd accounts)
    have frameD : MemStackOr b.sPre sD (TxCommitFrame.dirtyData b ([0, 1, 2] : List (Fin 7))) := frame
    obtain ⟨hTok, _, _⟩ := TypedVaultWire.checkDexVaultAndMint_tok_vault b hnd hVM
    have seed := FrameAuto.slot_subspan (b := b) (i := 0) (off := ABI.accKeyOffset) (w := 32) (hnd 0)
      (Nat.le_trans (by decide) (Nat.le_add_left 10240 _))
    have hb := (room.of_sp_eq hspD).mono (by decide : 449 ≤ 448 + 456)
    have hCallerD : sD.callerProgramId = pubkeyToBytes pid :=
      runtime.2.trans (hMP.2.trans (serializeTx_resets_runtime c metas sg ix pid).2.2.2.2)
    have policy : CpiPolicyAgave (bytesToPubkey sD.callerProgramId) sD.cpiHandler := by
      rwa [hCallerD, bytesToPubkey_pubkeyToBytes, runtime.1.trans hMP.1]
    have hdrU (i : Fin 7) := b.hdr_unchanged_of_inDirtyDataSlots frame (hnd i)
    have hdr (i : Fin 7) := b.slot_hdr_info_of_unchanged (hnd i) (hdrU i)
    have hPrivD : sD.callerSlotPrivileges = b.sPre.callerSlotPrivileges := runtime.3.trans hMP.3
    have hCpiOut : MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) ∧
        StackRoom sFee 456 ∧
        (∀ j : Fin 7, (j = 3 ∨ j = 5) → (b.acct j).owner = pid → pid ≠ splTokenProgId →
          ∀ x, (inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
            inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) →
            sFee.mem x = (b.sPreCpi hCpi).mem x) := by
      rcases hTok with hTok | hTok22
      · let slots : TxCommitFrame.TransferSlots b :=
          ⟨6, 5, 4, 3, 5, hnd 6, hnd 5, hnd 4, hnd 3, hnd 5, by decide, hTok⟩
        have ctx := AgaveAuto.TransferContext.of_bundle slots frameD
        obtain ⟨post, _, _, hstk, _⟩ := SplTransferAuto.spl_transfer_checked_signed_postgen_spec
          policy hb (SplTransferAuto.TransferGeometry.of_context ctx).1
          (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1) (FrameAuto.slot_spanValid seed (hnd 0)).2
          (fun _ => ctx.disjoint) hCPI
        refine ⟨fun x hx => TxCommitFrame.transfer_slotFrame (hnd 5) (hnd 3) post.frame x
            (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h)),
          cpi_room_456 (room.of_sp_eq hspD) hstk, fun j hj hOwn hNeSpl _ _ => ?_⟩
        rcases hj with rfl | rfl
        · exact absurd (hOwn.symm.trans ((hdr 3).2.1.symm.trans post.pre.2.2.2.1)) hNeSpl
        · exact absurd (hOwn.symm.trans ((hdr 5).2.1.symm.trans post.pre.2.2.1)) hNeSpl
      · obtain ⟨hstk, _, _, hFr22, hOwn22, _, _⟩ :=
          TypedToken2022Vault.tokenTransferCheckedSigned_tok22_frame b hnd (src := 5) (dst := 3)
            (mint := 4) (auth := 5) (by decide) (by decide) (by decide) (Or.inl rfl) hPol hNe22
            frameD (runtime.1.trans hMP.1) hCallerD hPrivD hb.1 hb.2
            (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1) (FrameAuto.slot_spanValid seed (hnd 0)).2
            ((hdr 6).1.trans hTok22) hCPI
        exact ⟨fun x hx => hFr22 x (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h)),
          cpi_room_456 (room.of_sp_eq hspD) hstk, fun j hj hOwn _ x hx =>
            (hOwn22 j ((hdr j).2.1.symm ▸ hOwn.symm ▸ hNe22) x hx).trans
              (pre_keep_of_dirty3 b hnd frame j hj x hx)⟩
    obtain ⟨hM2, hH2, hL2⟩ := cpi_preserves_mkt_pfl b accounts pf hnd hCpiOut.1
    refine ⟨hM2.trans ctxD.rm, by rw [hH2, ctxD.rh, hMagD], ?_, ?_,
      by rw [hL2 slotIdx hi, ctxD.rl, hLShape], by rw [hL2 slotIdx hi, ctxD.rl, hLShape],
      by rw [hL2 slotIdx hi, ctxD.rl, hLShape], by rw [hL2 slotIdx hi, ctxD.rl, hLShape],
      by rw [hL2 slotIdx hi, ctxD.rl, hLShape], by rw [hL2 slotIdx hi, ctxD.rl, hLShape],
      fun j hj hne => (hL2 j hj).trans (hD_other j hj hne), hCpiOut.2.1,
      (frame.trans hCpiOut.1).weaken fun _ h =>
        h.elim (Or.inl ∘ Or.inl ∘ dirty_lift) (Or.imp_left Or.inr), hCpiOut.2.2⟩
    · rw [hH2, hL2 slotIdx hi, ctxD.rh, ctxD.rl]
      omega
    · rw [hH2, ctxD.rh]
      omega
  · have hZ := u64_eq_zero_of_not_pos hp
    unfold liqFeeBlock at hFeeBlk
    have hPure : (pure () : SolanaM Unit) sFeeIn = SvmStep.ok () sFee := by
      simpa only [hp, ↓reduceIte] using hFeeBlk
    have hEq : sFee = sFeeIn := ((pure_ok_iff ..).mp hPure).2
    subst hEq hZ
    exact ⟨rfl, rfl, by rw [hCap, hLk, UInt64.toNat_zero, Nat.add_zero],
      by rw [hCap, UInt64.toNat_zero, Nat.add_zero], rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl,
      room.mono (by omega),
      prefixFrame.weaken fun _ => Or.inl ∘ Or.inl ∘ dirty_lift,
      fun j hj _ _ x hx => pre_keep_of_dirty3 b hnd prefixFrame j hj x hx⟩

/-- Bytes at or above slot 6 are untouched by `feeFoot` (enabling `takeover_accounts` at slot 7). -/
theorem agree6_of_feeFoot {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {b : TxSlotBundle c metas sg ix pid 7} {hCpi : VerifyCpiHandler}
    {sFee : SvmState} {dsS : List Nat} (hnd : ∀ i, b.nonDup i = true)
    (hdsS : ∀ j ∈ dsS, j = 3 ∨ j = 5)
    (foot : MemStackOr (b.sPreCpi hCpi) sFee
      (fun x => (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots dsS x) ∨ x.toNat < ACC_MEM_LO.toNat))
    (x : Ptr) (hx : (b.slotPtr 6).toNat ≤ x.toNat) : sFee.mem x = (b.sPreCpi hCpi).mem x := by
  have lt3 {j : Nat} (hj : j ∈ ([0, 1, 2] : List Nat)) : j < 3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    omega
  have above := Nat.le_trans (b.slot_info (hnd 6)).1 hx
  have below {ds' : List Nat} (earlier : ∀ j ∈ ds', j < 6) (hit : b.inDirtySlots ds' x) :
      x.toNat < (b.slotPtr 6).toNat := by
    obtain ⟨j, mem, ndj, _, stop⟩ := hit
    have mono := TypedLiqEnv4.slotPtr_mono b (Nat.le_of_lt (earlier j mem))
      (Nat.le_trans (by decide : 6 ≤ 7) b.hLen)
    have sep := TxCommitFrame.slotDisjoint (Fin.ne_of_lt (earlier j mem)) ndj (hnd 6)
    change _ ≤ (b.slotPtr 6).toNat ∨ (b.slotPtr 6).toNat + _ + _ + _ ≤ _ at sep
    omega
  exact foot x (not_or.mpr ⟨Nat.not_lt_of_ge (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat)
    above), not_or.mpr ⟨fun hit => Nat.not_lt_of_ge hx (hit.elim
      (fun ⟨j, _, mj, _, hit⟩ => below (fun _ hj => Nat.lt_trans (lt3 hj) (by decide))
        (b.inDirtyDataSlots_sub_inDirtySlots
          ⟨⟨j, Nat.lt_trans (lt3 mj) (by decide)⟩, mj, hnd _, hit⟩))
      (below fun j hj => (hdsS j hj).elim (fun h => h ▸ by decide) (fun h => h ▸ by decide))),
      Nat.not_lt_of_ge above⟩⟩)

end Percolator.Verify.TypedLiqFeeCpi

#print axioms Percolator.Verify.TypedLiqFeeCpi.liqFeeBlock_dmp_preserve
#print axioms Percolator.Verify.TypedLiqFeeCpi.agree6_of_feeFoot
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqFeeCpi."
