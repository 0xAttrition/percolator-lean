import Percolator.Verify.TypedVaultLpVaultLink
import Percolator.Verify.TypedVaultDepositNavPost

/-!
Pre-CPI stack, `cpiHandler`, layout, and frame helpers for compiled `handleDepositVault` under
`deferredCoreCpiHandler` (fixing Astra 6.3 Findings #1 and #3).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpDepositAux

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerVault
open Percolator.Verify.TypedVaultDepositNoDilution Percolator.Verify.TypedVaultDepositNavPost
open Percolator.Verify.TypedVaultQueueNiSteps Percolator.Verify.TypedVaultQueueNiWithdrawCfg
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpReceiptNi

private theorem pubkeyCopy_cpi {dst src : Ptr} {s t : SvmState}
    (h : pubkeyCopy dst src s = .ok () t) : t.cpiHandler = s.cpiHandler := by
  unfold pubkeyCopy at h
  repeat
    obtain ⟨_, _, h1, h⟩ := (bind_ok_iff ..).mp h
    try cases h1
  cases h
  rfl

theorem receiptBranch_frame_stack_cpi {vault receipt depositor : AccountView} {magic : UInt32}
    {s t : SvmState} (hSp : s.stackSp = STACK_MEM_HI)
    (hValid : SpanValid (AccountView.dataPtr receipt) PvRecOff.size)
    (h : depositReceiptBranch vault receipt depositor magic s = .ok () t) :
    MemStackOr s t (inSpan (AccountView.dataPtr receipt) PvRecOff.size) ∧
    t.stackSp = STACK_MEM_HI ∧ t.cpiHandler = s.cpiHandler := by
  unfold depositReceiptBranch at h
  svm_symexec +split h using [Percolator.Verify.TypedVaultAmmRewards.pvInitDepositReceipt]
  · have hZ := (zeroWords_metaPres _ _ _).cpiHandler hzero
    have hSpEq : t.stackSp = STACK_MEM_HI := by
      have h1 := hstack.1
      have h2 := hstack.2
      rw [hSp] at h1 h2
      exact UInt64.toNat_inj.mp (Nat.le_antisymm h2 (by omega))
    exact ⟨by svm_frame_close, hSpEq,
      (pubkeyCopy_cpi hcopy_1).trans ((pubkeyCopy_cpi hcopy).trans (by
        rw [hs₂]
        exact hZ))⟩
  · exact ⟨hpost ▸ fun _ _ => rfl, hpost ▸ hSp, congrArg SvmState.cpiHandler hpost⟩

private theorem depositMktCount_pure {vData : Ptr} {pfl : AccountView} {n nMkts : UInt64}
    {s t : SvmState} (h : pvDepositMktCount vData pfl n s = .ok nMkts t) : t = s := by
  unfold pvDepositMktCount at h
  svm_symexec +split h
  all_goals exact hpost

private theorem navCtx_stack_cpi {nMkts : UInt64} {perc : AccountView} {mCtx : Ptr}
    {s t : SvmState} (room : 24 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Percolator.Verify.TypedVaultAmmRewards.pvNavCtx nMkts perc s = .ok mCtx t) :
    MemStackOr s t (fun _ => False) ∧ MathSpecs.StackStep s t 24 ∧ t.cpiHandler = s.cpiHandler ∧
    t.readU64 (mCtx + 16) = nMkts ∧ mCtx = s.stackSp - 24 ∧ t.stackSp = mCtx := by
  unfold Percolator.Verify.TypedVaultAmmRewards.pvNavCtx
    Percolator.Verify.TypedVaultAmmRewards.withNavCtx at h
  have hRm : MathSpecs.StackRoom s 24 := ⟨room, hi⟩
  by_cases hPos : nMkts > 0
  · simp only [hPos, ↓reduceIte] at h
    svm_symexec h
    subst hret
    refine ⟨by svm_frame_close, hstack, ?_, by svm_pres_close, hctx, ?_⟩
    · simp_all only [writeU64_cpiHandler, SymExec.withStackSp]
    · simp_all only [writeU64_stackSp, SymExec.withStackSp]
  · simp only [hPos, ↓reduceIte] at h
    svm_symexec h
    subst hret
    refine ⟨by svm_frame_close, hstack, ?_, by svm_pres_close, hctx, ?_⟩
    · simp_all only [writeU64_cpiHandler, SymExec.withStackSp]
    · simp_all only [writeU64_stackSp, SymExec.withStackSp]

/-- Stack headroom, pre-NAV memory frame, and `cpiHandler` invariance through
`pvCheckDepositSpotAligned`. -/
theorem deposit_aligned_stack_cpi {vault receipt depositor pfl perc : AccountView}
    {n nMkts mCtx slot nav : UInt64} {s ready sC sM pre navOut aligned : SvmState}
    (hSp : s.stackSp = STACK_MEM_HI) (hCount : nMkts.toNat ≤ 8)
    (hValid : SpanValid (AccountView.dataPtr receipt) PvRecOff.size)
    (hRec : depositReceiptBranch vault receipt depositor
      (s.readU32 (AccountView.dataPtr receipt + PvRecOff.magic)) s = .ok () ready)
    (hClk : PercolatorVault.getClockSlot ready = .ok slot sC)
    (hCnt : pvDepositMktCount vault.dataPtr pfl n sC = .ok nMkts sM)
    (hCtx : Percolator.Verify.TypedVaultAmmRewards.pvNavCtx nMkts perc sM = .ok mCtx pre)
    (hNav : loadFreshPvNav vault.dataPtr pfl perc mCtx slot 1 pre = .ok (nav, nav) navOut)
    (hSpot : pvCheckDepositSpotAligned vault.dataPtr pfl perc mCtx false navOut = .ok () aligned) :
    MemStackOr s pre (inSpan (AccountView.dataPtr receipt) PvRecOff.size) ∧
    192 ≤ pre.stackSp.toNat ∧ pre.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    1272 ≤ aligned.stackSp.toNat ∧ aligned.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    aligned.cpiHandler = s.cpiHandler := by
  have hHiTot : 3640 ≤ STACK_MEM_HI.toNat := by decide
  obtain ⟨hRFr, hRSp, hRCpi⟩ := receiptBranch_frame_stack_cpi hSp hValid hRec
  have hClkFr := withdraw_clk_frame (s0 := ready) hRSp hClk
  have hClkCpi := getClockSlot_cpi (by rw [hRSp]
                                       omega) hClk
  have hMEq := depositMktCount_pure hCnt
  subst hMEq
  have hRoom24 : 24 ≤ sM.stackSp.toNat := by
    have := hClkFr.1
    omega
  obtain ⟨hCtxFr, hCtxSt, hCtxCpi, hCtxN, hMcAl, hMcSp⟩ := navCtx_stack_cpi hRoom24 hClkFr.2.1 hCtx
  have hPreFr : MemStackOr s pre (inSpan (AccountView.dataPtr receipt) PvRecOff.size) :=
    (((hRFr.trans_union hClkFr.2.2).weaken (fun _ h => h.elim id False.elim)).trans_union hCtxFr).weaken
      (fun _ h => h.elim id False.elim)
  have hPreLo : 192 ≤ pre.stackSp.toNat := by
    have := hClkFr.1
    have := hCtxSt.1
    omega
  have hPreHi : pre.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hCtxSt.2 hClkFr.2.1
  have hNavEff := vault_nav_stack hPreLo hPreHi hNav
  have hNavCpi := loadFreshPvNav_cpi hNav
  have hNavN : (navOut.readU64 (mCtx + 16)).toNat ≤ 255 := by
    have h24 : (24 : UInt64).toNat ≤ sM.stackSp.toNat := hRoom24
    have hSub24 := u64_sub_toNat_noWrap h24
    have hSub : (mCtx + 16).toNat = mCtx.toNat + 16 := by
      have hFit : (sM.stackSp - 24).toNat + (16 : UInt64).toNat < 2 ^ 64 := by
        rw [hSub24]
        have := hClkFr.2.1
        have : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
        change sM.stackSp.toNat - 24 + 16 < 2 ^ 64
        omega
      rw [hMcAl, u64_add_toNat_noWrap hFit]
      rfl
    have hHi24 : STACK_MEM_HI.toNat + 24 < 2 ^ 64 := by decide
    have hEq := hNavEff.1.readU64_preserved (by rw [hMcSp, hSub]
                                                omega) (by rw [hSub, ← hMcSp]
                                                           omega) (fun _ _ h => h.elim)
    rw [hEq, hCtxN]
    omega
  have hSpotEff := Percolator.Verify.TypedShareLedgerVaultDeposit.deposit_spot_stack
    (by have := hNavEff.2.1
        have := hCtxSt.1
        have := hClkFr.1
        omega) (Nat.le_trans hNavEff.2.2 hPreHi) hNavN hSpot
  have hSpotCpi := spotAligned_cpi (by have := hNavEff.2.1
                                       have := hCtxSt.1
                                       have := hClkFr.1
                                       omega) hSpot
  refine ⟨hPreFr, hPreLo, hPreHi, ?_, Nat.le_trans hSpotEff.2.2 (Nat.le_trans hNavEff.2.2 hPreHi),
    hSpotCpi.trans (hNavCpi.trans (hCtxCpi.trans (hClkCpi.trans hRCpi)))⟩
  have := hClkFr.1
  have := hCtxSt.1
  have := hNavEff.2.1
  have := hSpotEff.2.1
  omega

/-- Stack headroom and `cpiHandler` invariance through `mulDiv64` and `pvApplyDepositReceipt`. -/
theorem deposit_post_stack_cpi {rData vData : Ptr} {existing : Bool}
    {amt totSh nav mint slot newTot : UInt64} {aligned sPre sPost : SvmState}
    (hLo : 1272 ≤ aligned.stackSp.toNat) (hHi : aligned.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMul : Math.mulDiv64 amt totSh nav aligned = .ok mint sPre)
    (hApp : pvApplyDepositReceipt rData vData existing slot amt mint newTot sPre = .ok () sPost) :
    1264 ≤ sPost.stackSp.toNat ∧ sPost.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    sPost.cpiHandler = aligned.cpiHandler := by
  have hAppEff : sPost.stackSp = sPre.stackSp ∧ sPost.cpiHandler = sPre.cpiHandler := by
    unfold pvApplyDepositReceipt accruePvReceipt at hApp
    svm_symexec +split hApp
    all_goals exact ⟨by simp_all only [writeU64_stackSp], by simp_all only [writeU64_cpiHandler]⟩
  rcases MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ hMul with hE | hE
  · rw [hAppEff.1, hAppEff.2, hE]
    exact ⟨by omega, hHi, rfl⟩
  · rw [hAppEff.1, hAppEff.2, hE]
    have hSub := u64_sub_toNat_noWrap (a := aligned.stackSp) (b := 8)
      (by change 8 ≤ aligned.stackSp.toNat
          omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    refine ⟨?_, ?_, rfl⟩
    · change 1264 ≤ (aligned.stackSp - 8).toNat
      rw [hSub, h8]
      omega
    · change (aligned.stackSp - 8).toNat ≤ STACK_MEM_HI.toNat
      rw [hSub, h8]
      omega

/-- Derive `DepositReadLayout` directly from a canonical 10-slot bundle. -/
theorem deposit_read_layout_of_bundle {vaultProgId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (b : TxSlotBundle c metas sg ix vaultProgId 10) (hNd : ∀ i : Fin 10, b.nonDup i = true)
    (hSz0 : (b.acct 0).data.size = PvOff.size.toNat)
    (hSz1 : (b.acct 1).data.size = PvRecOff.size.toNat)
    (hSz5 : (b.acct 5).data.size = PflOff.size.toNat) :
    DepositReadLayout (serializeTxWithCpi c metas sg ix vaultProgId hCpi)
      (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 5) := by
  have hStk : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := by decide
  have mkSp (i : Fin 10) (sz : UInt64) (hSz : (b.acct i).data.size = sz.toNat) :
      SpanValid (b.dataPtr i.val) sz := by
    have hLo := (b.slot_info (hNd i)).1
    have hHi := (b.slot_info (hNd i)).2.1
    have hDP : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 :=
      dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
    exact ⟨by omega, by omega⟩
  have mkDj (i j : Fin 10) (hij : i ≠ j) (si sj : UInt64)
      (hSi : (b.acct i).data.size = si.toNat) (hSj : (b.acct j).data.size = sj.toNat) :
      spansDisjoint (b.dataPtr i.val) si (b.dataPtr j.val) sj := by
    have hHiI := (b.slot_info (hNd i)).2.1
    have hHiJ := (b.slot_info (hNd j)).2.1
    have hDPi : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 :=
      dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
    have hDPj : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
      dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
    have hD := slotDisjoint (b := b) (i := i) (j := j) hij (hNd i) (hNd j)
    unfold SlotDisjoint at hD
    unfold spansDisjoint
    omega
  have hLo0 := (b.slot_info (hNd 0)).1
  have hHi0 := (b.slot_info (hNd 0)).2.1
  have hLo5 := (b.slot_info (hNd 5)).1
  have hHi5 := (b.slot_info (hNd 5)).2.1
  change ACC_MEM_LO.toNat ≤ (b.slotPtr 0).toNat at hLo0
  change (b.slotPtr 0).toNat + 88 + (b.acct 0).data.size +
    ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at hHi0
  change ACC_MEM_LO.toNat ≤ (b.slotPtr 5).toNat at hLo5
  change (b.slotPtr 5).toNat + 88 + (b.acct 5).data.size +
    ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at hHi5
  have hDP0 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
  have hDP5 : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr 5) (by omega)
  exact {
    receiptValid := mkSp 1 PvRecOff.size hSz1
    vaultValid := mkSp 0 PvOff.size hSz0
    portfolioValid := mkSp 5 PflOff.size hSz5
    receiptVault := mkDj 1 0 (by decide) PvRecOff.size PvOff.size hSz1 hSz0
    receiptPortfolio := mkDj 1 5 (by decide) PvRecOff.size PflOff.size hSz1 hSz5
    vaultPortfolio := mkDj 0 5 (by decide) PvOff.size PflOff.size hSz0 hSz5
    vaultAbove := by change STACK_MEM_HI.toNat ≤ (b.dataPtr 0).toNat
                     omega
    portfolioAbove := by change STACK_MEM_HI.toNat ≤ (b.dataPtr 5).toNat
                         omega
    room := by change 512 ≤ STACK_MEM_HI.toNat
               decide }

#print axioms receiptBranch_frame_stack_cpi
#print axioms deposit_aligned_stack_cpi
#print axioms deposit_post_stack_cpi
#print axioms deposit_read_layout_of_bundle

end Percolator.Verify.TypedVaultLpDepositAux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpDepositAux."
