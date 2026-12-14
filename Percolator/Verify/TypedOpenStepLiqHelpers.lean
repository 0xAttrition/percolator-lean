import Percolator.Verify.TypedOpenStepRefreshClaim
import Percolator.Verify.TypedToken2022Vault
import Percolator.Verify.TypedLiqId
import Percolator.Verify.TypedLiqEnv4

namespace Percolator.Verify.TypedOpenStepLiqHelpers
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedTradeWire2 Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedLiqPhases Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedLiqId
open Percolator.Verify.TypedLiqEnv4 Percolator.Verify.TypedOpenOwnerScopedNi
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedLiqMode1Helpers2
open Percolator.Verify.TypedOpenStepTradeFields Percolator.Verify.TypedOpenStepTradeM01
open Percolator.Verify.TypedOpenStepDmpHelpers

private theorem quiet_step {α : Type} {s t u : SvmState} {v : α} {m : SolanaM α}
    (h : TypedLiqMeta.MPq s t ∧ t.stackSp = s.stackSp)
    (hm : SvmMetaPres m) (hp : TypedLiqMeta.PrivPres m) (hk : m t = .ok v u) (hsp : u.stackSp = t.stackSp) :
    TypedLiqMeta.MPq s u ∧ u.stackSp = s.stackSp :=
  ⟨h.1.trans (TypedLiqMeta.MPq.of_pres hm hp hk), hsp.trans h.2⟩

private theorem liqFeeBlock_preCpi {d m p slotIdx freeCap legLock liqFee : Ptr}
    {t1 t2 t3 t4 t5 : Ptr} {s sF : SvmState} (pf : PFrame d m p) (hi : slotIdx.toNat < 8)
    (hCap : (PortfolioHeader.read s p).capital = freeCap)
    (hLock : (Leg.read s (legPtrAt p slotIdx)).lockedMm = legLock)
    (hBound : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (h : liqFeeBlock d p (legPtrAt p slotIdx) freeCap legLock liqFee t1 t2 t3 t4 t5 s = .ok () sF) :
    (liqFee = 0 ∧ sF = s) ∨
    (0 < liqFee.toNat ∧ ∃ u : SvmState,
      portfolioEquityState u p + liqFee.toNat = portfolioEquityState s p ∧
      legEquityState u p slotIdx + liqFee.toNat = legEquityState s p slotIdx ∧
      (Leg.read u (legPtrAt p slotIdx)).active = (Leg.read s (legPtrAt p slotIdx)).active ∧
      (Leg.read u (legPtrAt p slotIdx)).posPnl = (Leg.read s (legPtrAt p slotIdx)).posPnl ∧
      (Leg.read u (legPtrAt p slotIdx)).side = (Leg.read s (legPtrAt p slotIdx)).side ∧
      (Leg.read u (legPtrAt p slotIdx)).rawBasis = (Leg.read s (legPtrAt p slotIdx)).rawBasis ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read u (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
      MemStackOr s u (Wall d m p (legPtrAt p slotIdx)) ∧
      TypedLiqMeta.MPq s u ∧ u.stackSp = s.stackSp ∧
      LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 liqFee (Dex.read s d).decimals TAG_DEX_VAULT t5
        (Dex.read s d).vaultBump u = .ok () sF) := by
  have f := pf.leg hi
  have c := Ctx.init (s := s) (d := d) (m := m) (p := p) (lp := legPtrAt p slotIdx)
  unfold liqFeeBlock at h
  by_cases hp : liqFee > 0
  · right
    refine ⟨UInt64.lt_iff_toNat_lt.mp hp, ?_⟩
    have hff := minU_toNat liqFee freeCap
    unfold minU at hff
    have hSplit : (feeFreeOf liqFee freeCap).toNat + (liqFee - feeFreeOf liqFee freeCap).toNat = liqFee.toNat := by
      have hle : (feeFreeOf liqFee freeCap).toNat ≤ liqFee.toNat := by
        change (minU liqFee freeCap).toNat ≤ liqFee.toNat
        rw [minU_toNat]
        exact Nat.min_le_left _ _
      rw [u64_sub_toNat hle]
      omega
    have hCore : ∃ u : SvmState,
        (PortfolioHeader.read u p).capital.toNat + (feeFreeOf liqFee freeCap).toNat = freeCap.toNat ∧
        (PortfolioHeader.read u p).totalLockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat =
          (PortfolioHeader.read s p).totalLockedMm.toNat ∧
        (Leg.read u (legPtrAt p slotIdx)).lockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat = legLock.toNat ∧
        (Leg.read u (legPtrAt p slotIdx)).active = (Leg.read s (legPtrAt p slotIdx)).active ∧
        (Leg.read u (legPtrAt p slotIdx)).posPnl = (Leg.read s (legPtrAt p slotIdx)).posPnl ∧
        (Leg.read u (legPtrAt p slotIdx)).side = (Leg.read s (legPtrAt p slotIdx)).side ∧
        (Leg.read u (legPtrAt p slotIdx)).rawBasis = (Leg.read s (legPtrAt p slotIdx)).rawBasis ∧
        (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read u (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
        MemStackOr s u (Wall d m p (legPtrAt p slotIdx)) ∧
        TypedLiqMeta.MPq s u ∧ u.stackSp = s.stackSp ∧
        LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 liqFee (Dex.read s d).decimals TAG_DEX_VAULT t5
          (Dex.read s d).vaultBump u = .ok () sF := by
      have md : TypedLiqMeta.MPq s s ∧ s.stackSp = s.stackSp := ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      by_cases hf : (if liqFee < freeCap then liqFee else freeCap) > 0
      all_goals by_cases hl : liqFee - (if liqFee < freeCap then liqFee else freeCap) > 0
      all_goals simp only [hp, hf, hl, ↓reduceIte] at h
      iterate 2
        setH PortfolioHeader.read_after_set_capital
        have md := quiet_step md (SvmMetaPres.st64 _ _ _) (TypedLiqMeta.PrivPres.st64 _ _ _) hk (storeU64_sp hk)
        rotate_left
      iterate 2
        setL Leg.read_after_set_lockedMm
        have md := quiet_step md (SvmMetaPres.st64 _ _ _) (TypedLiqMeta.PrivPres.st64 _ _ _) hk (storeU64_sp hk)
        sbH PortfolioHeader.read_after_sub_totalLockedMm
        have md := quiet_step md (SvmMetaPres.sub64 _ _ _ _) (TypedLiqMeta.PrivPres.sub64 _ _ _ _) hk (subU64At_sp hk)
        rotate_left 2
      all_goals
        sbD Dex.read_after_sub_totalCapital
        have md := quiet_step md (SvmMetaPres.sub64 _ _ _ _) (TypedLiqMeta.PrivPres.sub64 _ _ _ _) hk (subU64At_sp hk)
        sbD Dex.read_after_sub_vaultBalance
        have md := quiet_step md (SvmMetaPres.sub64 _ _ _ _) (TypedLiqMeta.PrivPres.sub64 _ _ _ _) hk (subU64At_sp hk)
        getD Dex.get_decimals_ok_iff
        getD Dex.get_vaultBump_ok_iff
        refine ⟨_, ?_, ?_, ?_, by rw [c.rl], by rw [c.rl], by rw [c.rl], by rw [c.rl],
          fun j hj ne => Ctx.other_leg pf hi hj ne.symm c, c.w, md.1, md.2, h⟩
        · rw [c.rh]
          unfold feeFreeOf
          u64_arith
        · rw [c.rh]
          unfold feeFreeOf
          u64_arith
        · rw [c.rl]
          unfold feeFreeOf
          u64_arith
    obtain ⟨u, hUC, hUT, hUL, hUA, hUP, hUSd, hURw, hUO, hUW, hUM, hUS, hCpi⟩ := hCore
    have hPnlAll : ∀ j : UInt64, j.toNat < 8 →
        (Leg.read u (legPtrAt p j)).posPnl = (Leg.read s (legPtrAt p j)).posPnl :=
      fun j hj => if hji : j = slotIdx then hji ▸ hUP else congrArg Leg.posPnl (hUO j hj hji)
    refine ⟨u, ?_, ?_, hUA, hUP, hUSd, hURw, hUO, hUW, hUM, hUS, hCpi⟩
    · unfold portfolioEquityState
      rw [sumPosPnl_eq_of_legs hPnlAll, hCap]
      omega
    · unfold legEquityState
      rw [hCap, hLock, hUP]
      omega
  · simp only [hp, ↓reduceIte] at h
    exact Or.inl ⟨u64_eq_zero_of_not_pos hp, ((pure_ok_iff ..).mp h).2⟩

theorem liq_fee_cpi_frame {w : TypedWorld} {c metas signers ix}
    {b : TxSlotBundle c metas signers ix w.progId 7} {cpi : VerifyCpiHandler} {sD sFee : SvmState}
    {amount : UInt64} {decimals bump : UInt8} (hnd : ∀ i, b.nonDup i = true)
    (policy : CpiPolicyAgave w.progId cpi) (frame : MemStackOr b.sPre sD (dirtyData b ([0, 1, 2] : List (Fin 7))))
    (runtime : sD.cpiHandler = cpi ∧ sD.callerProgramId = pubkeyToBytes w.progId ∧
      sD.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (room : StackRoom sD 1200) (token : b.key 6 = splTokenProgId ∨ b.key 6 = splToken2022ProgId)
    (run : LeanSVM.CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4)
      (b.slotPtr 3) (b.slotPtr 5) amount decimals TAG_DEX_VAULT
      (AccountView.keyPtr (b.slotPtr 0)) bump sD = .ok () sFee) :
    MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) ∧ StackRoom sFee 600 ∧
    (∀ j : Fin 7, j = 3 ∨ j = 5 → IsPflAcct w.progId (b.acct j) → ∀ x,
      (inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
        inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) →
      sFee.mem x = sD.mem x) := by
  have seed := FrameAuto.slot_subspan (b := b) (i := 0) (off := ABI.accKeyOffset) (w := 32) (hnd 0)
    (Nat.le_trans (by decide) (Nat.le_add_left 10240 _))
  have hb := room.mono (by decide : 449 ≤ 1200)
  have pol : CpiPolicyAgave (bytesToPubkey sD.callerProgramId) sD.cpiHandler := by
    rwa [runtime.1, runtime.2.1, bytesToPubkey_pubkeyToBytes]
  have hdr (i : Fin 7) := b.slot_hdr_info_of_unchanged (hnd i) (b.hdr_unchanged_of_inDirtyDataSlots frame (hnd i))
  rcases token with token | token
  · let slots : TransferSlots b := ⟨6, 5, 4, 3, 5, hnd 6, hnd 5, hnd 4, hnd 3, hnd 5, by decide, token⟩
    have ctx := TransferContext.of_bundle slots frame
    obtain ⟨out, cpiFrame, _, stackEq, _⟩ := SplTransferAuto.spl_transfer_checked_signed_postgen_spec pol hb
      (SplTransferAuto.TransferGeometry.of_context ctx).1 (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1)
      (FrameAuto.slot_spanValid seed (hnd 0)).2 (fun _ => ctx.disjoint) run
    refine ⟨fun x hx => transfer_slotFrame (hnd 5) (hnd 3) out.frame x
        (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h)),
      StackStep.room_after (need := 600) (k := 448) (room.mono (by omega))
        ⟨Nat.le_of_eq ((congrArg UInt64.toNat stackEq).trans
          (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1))).symm, cpiFrame.spLe⟩, ?_⟩
    obtain ⟨_, _, _, _, src, dst, _⟩ := out.pre
    have z5 := (readAccDataLen_of_dataFrame frame (hnd 5)).symm.trans (congrArg UInt64.toNat src)
    have z3 := (readAccDataLen_of_dataFrame frame (hnd 3)).symm.trans (congrArg UInt64.toNat dst)
    intro j choice live
    have size : (b.acct j).data.size = 165 := choice.elim (· ▸ z3) (· ▸ z5)
    exact False.elim ((by decide : (165 : Nat) ≠ portfolioLayout.totalSize.toNat) (size.symm.trans live.2.1))
  · obtain ⟨stackEq, _, _, foot, keep, _, _⟩ := TypedToken2022Vault.tokenTransferCheckedSigned_tok22_frame
      b hnd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide) (by decide) (by decide) (Or.inl rfl)
      policy w.hProgNe2022 frame runtime.1 runtime.2.1 runtime.2.2 hb.1 hb.2
      (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1) (FrameAuto.slot_spanValid seed (hnd 0)).2
      ((hdr 6).1.trans token) run
    refine ⟨fun x hx => foot x (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h)),
      StackStep.room_after (need := 600) (k := 448) (room.mono (by omega))
        ⟨Nat.le_of_eq ((congrArg UInt64.toNat stackEq).trans
          (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1))).symm,
        Nat.le_trans (Nat.le_of_eq ((congrArg UInt64.toNat stackEq).trans
          (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1)))) (Nat.sub_le _ _)⟩, ?_⟩
    intro j _ live
    apply keep j
    rw [(hdr j).2.1, live.1]
    exact w.hProgNe2022

theorem liq_fee_stage_equity {w : TypedWorld} {c metas signers ix}
    {b : TxSlotBundle c metas signers ix w.progId 7} {cpi : VerifyCpiHandler}
    {sFeeIn sFee : SvmState} {cap lock fee idx : UInt64}
    (P : DMPCtx c metas signers ix w.progId) (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hnd : ∀ i, b.nonDup i = true) (policy : CpiPolicyAgave w.progId cpi)
    (hi : idx.toNat < 8) (room : StackRoom sFeeIn 1200)
    (cert : TxCert (b.sPreCpi cpi) sFeeIn (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (capital : (PortfolioHeader.read sFeeIn (b.dataPtr 2)).capital = cap)
    (locked : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) idx)).lockedMm = lock)
    (metadata : TypedLiqMeta.MPq (b.sPreCpi cpi) sFeeIn) (bound : fee.toNat ≤ cap.toNat + lock.toNat)
    (vm : checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      (b.sPreCpi cpi) = .ok () (b.sPreCpi cpi))
    (run : liqFeeBlock (b.dataPtr 0) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) idx) cap lock fee
      (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (AccountView.keyPtr (b.slotPtr 0))
      sFeeIn = .ok () sFee) :
    portfolioEquityState sFee (b.dataPtr 2) + fee.toNat = portfolioEquityState sFeeIn (b.dataPtr 2) ∧
    legEquityState sFee (b.dataPtr 2) idx + fee.toNat = legEquityState sFeeIn (b.dataPtr 2) idx ∧
    (Leg.read sFee (legPtrAt (b.dataPtr 2) idx)).active = (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) idx)).active ∧
    (InactiveLegsZeroPnl sFeeIn (b.dataPtr 2) → InactiveLegsZeroPnl sFee (b.dataPtr 2)) ∧
    MemStackOr (b.sPreCpi cpi) sFee
      (fun x => (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots [5, 3] x) ∨ x.toNat < ACC_MEM_LO.toNat) ∧
    StackRoom sFee 600 ∧
    (∀ j : Fin 7, j = 3 ∨ j = 5 → IsPflAcct w.progId (b.acct j) → ∀ x,
      (inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
        inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) →
      sFee.mem x = b.sPre.mem x) := by
  have prefixFrame : MemStackOr b.sPre sFeeIn (b.inDirtyDataSlots [0, 1, 2]) :=
    cert.1.weaken fun _ => pflFoot_inDirty b hnd P
  have preKeep {t : SvmState} (frame : MemStackOr b.sPre t (dirtyData b ([0, 1, 2] : List (Fin 7))))
      (j : Fin 7) (choice : j = 3 ∨ j = 5) {x : Ptr}
      (hx : inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
        inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) :
      t.mem x = b.sPre.mem x := by
    apply mem_clean (ds1 := []) (frame.weaken fun _ => Or.inl ∘ Or.inl ∘ dirty_lift)
      (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j)) nofun
      (Or.inl (choice.elim (fun h => h ▸ by decide) fun h => h ▸ by decide)) (Nat.le_refl _)
    have hSlot := b.slot_info (hnd j)
    have hHi : (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSlot.2.1
    have hSzEq : (c.acctOrEmpty (metas[j.val]'(Nat.lt_of_lt_of_le j.isLt b.hLen)).key).data.size =
        (b.acct j).data.size := rfl
    rcases hx with hO | hD
    · change inSpan (b.slotPtr j.val + 40) 32 x at hO
      have h40 : (b.slotPtr j.val + 40).toNat = (b.slotPtr j.val).toNat + 40 :=
        u64_add_toNat_noWrap (by
          change (b.slotPtr j.val).toNat + 40 < 2 ^ 64
          omega)
      unfold inSpan at hO
      unfold inSpanNat
      rw [hSzEq]
      have h32 : (32 : UInt64).toNat = 32 := rfl
      omega
    · have h80 : (b.slotPtr j.val + 80).toNat = (b.slotPtr j.val).toNat + 80 :=
        u64_add_toNat_noWrap (by
          change (b.slotPtr j.val).toNat + 80 < 2 ^ 64
          omega)
      unfold inSpanNat at hD ⊢
      rw [hSzEq]
      change (b.slotPtr j.val + 80).toNat ≤ x.toNat ∧
        x.toNat < (b.slotPtr j.val + 80).toNat + (8 + (b.acct j).data.size) at hD
      omega
  rcases liqFeeBlock_preCpi pf hi capital locked bound run with
    ⟨rfl, rfl⟩ | ⟨_, u, hUP, hUL, hUA, hUPnl, hUSd, hURw, hUO, hUW, hUM, hUSp, hCpi⟩
  · refine ⟨by rw [UInt64.toNat_zero, Nat.add_zero], by rw [UInt64.toNat_zero, Nat.add_zero], rfl, id,
      prefixFrame.weaken (fun _ => Or.inl ∘ Or.inl ∘ dirty_lift), room.mono (by omega),
      fun j choice _ x hx => preKeep prefixFrame j choice hx⟩
  · have frame := prefixFrame.trans_same ((hUW.weaken fun _ h => wall_pflFoot pf hi h).weaken
      fun _ => pflFoot_inDirty b hnd P)
    obtain ⟨tok, _, _⟩ := TypedVaultWire.checkDexVaultAndMint_tok_vault b hnd vm
    obtain ⟨mem, roomFee, keep⟩ := liq_fee_cpi_frame hnd policy frame
      ⟨hUM.1.trans metadata.1, hUM.2.trans (metadata.2.trans
        (serializeTx_resets_runtime c metas signers ix w.progId).2.2.2.2), hUM.3.trans metadata.3⟩
      (room.of_sp_eq hUSp) tok hCpi
    have hFitP : PflOff.size.toNat ≤ (b.acct 2).data.size := by
      have h : (b.acct 2).data.size = P.oP.data.size := congrArg (·.data.size) (acctOrEmpty_eq_of_lookup P.hP)
      rw [h, P.szP]
      exact Nat.le_refl _
    have hClean2 : ∀ x, inSpan (b.dataPtr 2) PflOff.size x →
        ¬ (b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) := fun x hx =>
      have r := FrameAuto.slot_data_span (b := b) (i := 2) (hnd 2) (Nat.le_add_right_of_le hFitP)
      slot_avoid b (ds0 := []) (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 2 (hnd 2)) (by decide)
        ⟨Nat.le_trans r.1 hx.1, Nat.lt_of_lt_of_le hx.2 r.2⟩ (Or.inl nofun) ∘ Or.imp_left Or.inr
    have hECpi := equity_eq_of_memStackOr pf.vp hi mem hClean2
    refine ⟨by rw [hECpi.2.2.1, hUP], by rw [hECpi.2.2.2, hUL],
      (congrArg Leg.active (hECpi.2.1 idx hi)).trans hUA, fun hc => ?_,
      (frame.trans mem).weaken (fun _ h => h.elim (Or.inl ∘ Or.inl ∘ dirty_lift) (Or.imp_left Or.inr)),
      roomFee, fun j choice live x hx => (keep j choice live x hx).trans (preKeep frame j choice hx)⟩
    have hCU : InactiveLegsZeroPnl u (b.dataPtr 2) :=
      ⟨fun j hj ha => by
        by_cases hji : j = idx
        · subst hji
          rw [hUPnl]
          exact hc.1 j hj (hUA ▸ ha)
        · rw [hUO j hj hji] at ha ⊢
          exact hc.1 j hj ha,
       fun j hj ha hr => by
        by_cases hji : j = idx
        · subst hji
          rw [hUSd]
          exact hc.2 j hj (hUA ▸ ha) (hURw ▸ hr)
        · rw [hUO j hj hji] at ha hr ⊢
          exact hc.2 j hj ha hr⟩
    exact hCU.of_legs_eq hECpi.2.1

theorem debitFreeK_equity {d m p slotIdx rawClose curSlot : Ptr} {s post : SvmState}
    (pf : PFrame d m p) (hi : slotIdx.toNat < 8) (hAct : (Leg.read s (legPtrAt p slotIdx)).active ≠ 0)
    (hRm : StackRoom s 40) (h : debitFreeK m p slotIdx rawClose curSlot s = .ok () post) :
    portfolioEquityState post p = portfolioEquityState s p ∧
    legEquityState post p slotIdx = legEquityState s p slotIdx ∧
    (InactiveLegsZeroPnl s p → InactiveLegsZeroPnl post p) := by
  obtain ⟨_, s1, hDeb, hFree⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hDP, hDL, _, _, hDOth⟩ := debitLegRaw_equity pf hi hRm hDeb
  obtain ⟨_, _, _, hFlL, _⟩ := debitLegRaw_fields pf hi hRm hDeb
  obtain ⟨_, _, _, hAct1, _, _, _, _⟩ := debitLegRaw_pres pf hi rawClose curSlot hAct hRm hDeb
  obtain ⟨hFP, hFL, _, _, _⟩ := freeLegIfEmpty_equity pf hi hFree
  refine ⟨hFP.trans hDP, hFL.trans hDL, fun hc => freeLegIfEmpty_preserves_clean pf hi hFree
    ⟨fun j hj ha => ?_, fun j hj ha hr => ?_⟩⟩
  · by_cases hji : j = slotIdx
    · exact absurd (hji ▸ ha) (hAct1 ▸ hAct)
    · rw [hDOth j hj hji] at ha ⊢
      exact hc.1 j hj ha
  · by_cases hji : j = slotIdx
    · subst hji
      exact hFlL hr
    · rw [hDOth j hj hji] at ha hr ⊢
      exact hc.2 j hj ha hr

#print axioms liq_fee_stage_equity
#print axioms debitFreeK_equity
end Percolator.Verify.TypedOpenStepLiqHelpers

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepLiqHelpers."
