import Percolator.Verify.TypedAuthenticModuleDepositStage

/-!
Derives `CpiCallsWithin WellFormedCorePoolCpi (handleDeposit ACC_MEM_LO)` and `InsDepositLayoutOk`
directly from `AgaveTxBounds` and compiled `handleDeposit` execution.
-/
namespace Percolator.Verify.TypedAuthenticModuleDeposit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.InsuranceModule Percolator.Verify.TypedAuthenticCorePoolFrame
open Percolator.Verify.TypedAuthenticCorePoolCpi Percolator.Verify.TypedAuthenticModuleCpiStage
open Percolator.Verify.TypedAuthenticModuleCpiCalls Percolator.Verify.TypedAuthenticModuleLayout
open Percolator.Verify.TypedAuthenticModuleDepositStage
open Percolator.Verify.TypedCorePoolHistoryProjection Percolator.Verify.TypedGovernanceSpecs
open Percolator.Verify.TypedInsuranceSpecs Percolator.Verify.TypedModuleMathAndIns
open Percolator.Verify.TypedShareLedgerIns

/-- Every compiled `handleDeposit` execution from `serializeTxWithCpi` makes only
    `WellFormedCorePoolCpi` CPI calls and satisfies `InsDepositLayoutOk`. -/
theorem cpiCallsWithin_handleDeposit {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {modId : Pubkey} {hCpi : VerifyCpiHandler} {t : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (hRun : handleDeposit ACC_MEM_LO (serializeTxWithCpi c metas sg ix modId hCpi) = .ok () t) :
    let s := serializeTxWithCpi c metas sg ix modId hCpi
    CpiCallsWithin WellFormedCorePoolCpi (handleDeposit ACC_MEM_LO) s t ∧
    ∃ a : InsLiquidityAccounts, a.Parsed ACC_MEM_LO s ∧
      InsDepositLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault a.tokenProgram a.core := by
  intro s
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas sg ix modId hCpi bounds
  unfold handleDeposit at hRun ⊢
  obtain ⟨kind, uP, hPeek, hRunK⟩ := (bind_ok_iff ..).mp hRun
  have hPeekS : uP = s := peekPoolKind_ro hPeek
  subst hPeekS
  rw [handleDepositK_eq_stages] at hRunK
  obtain ⟨⟨a, amount, minted, newTot, nav⟩, priced, hPre, hRest1⟩ := (bind_ok_iff ..).mp hRunK
  obtain ⟨⟨⟩, inited, hInit, hRest2⟩ := (bind_ok_iff ..).mp hRest1
  obtain ⟨accs7, cpiStart, hWr, hRest3⟩ := (bind_ok_iff ..).mp hRest2
  obtain ⟨⟨⟩, cpiEnd, hCpiRun, hLogRun⟩ := (bind_ok_iff ..).mp hRest3
  have hR16 : StackRoom s 16 := ⟨by
    change 16 ≤ STACK_MEM_HI.toNat
    decide, Nat.le_refl _⟩
  obtain ⟨hAdm, hMktSz, ⟨navSt, hNavFr, hRecSzNav⟩, hStPre, hFrPre⟩ := depPreInit_facts hR16 hPre
  obtain ⟨b, hNdB, ep0, ep1, ep2, ep3, ep4, ep5, ep6, ep7, ep8, ep9, _⟩ := deposit_bundle bounds hAdm
  have hLen10 : 10 ≤ metas.length := b.hLen
  have hSL : 10 ≤ (txAccSpecs c metas sg).length := by
    rw [txAccSpecs_length]
    exact hLen10
  have hNd : ∀ k : Fin 10, ((txAccSpecs c metas sg)[k.val]'(Nat.lt_of_lt_of_le k.isLt hSL)).isDup = false :=
    fun k => b.hNonDup k (hNdB k)
  have hb (k : Nat) (hk : k < 10) := nonDup_slot_bounds hv (Nat.lt_of_lt_of_le hk hSL) (hNd ⟨k, hk⟩)
  have hDl0 (k : Nat) (hk : k < 10) :
      s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k + ABI.accDataLenOffset) =
        ((txAccSpecs c metas sg)[k]'(Nat.lt_of_lt_of_le hk hSL)).dataLen := by
    have hbk := hb k hk
    dsimp only at hbk
    exact hbk.2.2.1
  have hKey0 (k : Nat) (hk : k < 10) :
      readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k)) =
        ((txAccSpecs c metas sg)[k]'(Nat.lt_of_lt_of_le hk hSL)).key := by
    have hs := hv.slotsValid k (Nat.lt_of_lt_of_le hk hSL)
    simp only [ValidAccSlot, hNd ⟨k, hk⟩, Bool.false_eq_true, ↓reduceIte] at hs
    exact hs.2.2.2.2.1
  have hSz0 : InsPoolOff.size.toNat ≤
      ((txAccSpecs c metas sg)[0]'(Nat.lt_of_lt_of_le (by decide : 0 < 10) hSL)).dataLen.toNat := by
    have h := UInt64.le_iff_toNat_le.mp hAdm.poolSize
    rw [ep0] at h
    change InsPoolOff.size.toNat ≤
      (s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0 + ABI.accDataLenOffset)).toNat at h
    rw [hDl0 0 (by decide)] at h
    exact h
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hKey8 : ABI.accKeyOffset.toNat = 8 := rfl
  have hRecSz0 : s.readU64 (a.receipt + ABI.accDataLenOffset) = InsRecOff.size := by
    have hb1 := hb 1 (by decide)
    dsimp only at hb1
    rw [hb1.2.2.1] at hb1
    have hEq1 : navSt.readU64 (a.receipt + ABI.accDataLenOffset) = s.readU64 (a.receipt + ABI.accDataLenOffset) := by
      rw [ep1]
      change navSt.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1 + ABI.accDataLenOffset) = _
      have hAdd : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1 + ABI.accDataLenOffset).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1).toNat + 80 := u64_add_toNat_noWrap (by omega)
      refine readU64_eq_of_memEqRange (by omega) fun y hy => symFrame_mem_above hNavFr (by
        unfold inSpan at hy
        omega) (Nat.le_refl _)
    exact hEq1.symm.trans hRecSzNav
  have hSz1 : InsRecOff.size.toNat ≤
      ((txAccSpecs c metas sg)[1]'(Nat.lt_of_lt_of_le (by decide : 1 < 10) hSL)).dataLen.toNat := by
    rw [ep1] at hRecSz0
    change s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1 + ABI.accDataLenOffset) = InsRecOff.size at hRecSz0
    rw [hDl0 1 (by decide)] at hRecSz0
    exact Nat.le_of_eq (congrArg UInt64.toNat hRecSz0).symm
  have hSz4 : MktOff.size.toNat ≤
      ((txAccSpecs c metas sg)[4]'(Nat.lt_of_lt_of_le (by decide : 4 < 10) hSL)).dataLen.toNat := by
    have h := UInt64.le_iff_toNat_le.mp hMktSz
    rw [ep4] at h
    change MktOff.size.toNat ≤
      (s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4 + ABI.accDataLenOffset)).toNat at h
    rw [hDl0 4 (by decide)] at h
    exact h
  have hLay := liquidityLayout_of_ten_slots (modId := modId) (hCpi := hCpi) bounds hLen10 hNd hSz0 hSz1 hSz4
    (pIdx := [3, 4, 2, 5, 6, 7, 8]) (rIdx := [3, 4, 2, 5, 6, 7, 8]) (by decide) (by decide)
  have hLayA : InsDepositLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault
      a.tokenProgram a.core := by
    rw [ep0, ep1, ep2, ep3, ep4, ep5, ep6, ep7, ep8, ep9]
    exact hLay
  have hPrRoom : 97 ≤ priced.stackSp.toNat := by
    have h1 := hStPre.1
    have hSpS : s.stackSp.toNat = STACK_MEM_HI.toNat := rfl
    have hBig : 97 + 16 ≤ STACK_MEM_HI.toNat := by decide
    omega
  have hPrHi : priced.stackSp.toNat ≤ STACK_MEM_HI.toNat := hStPre.2
  have hSpan (k : Nat) (hk : k < 10) (off w : UInt64)
      (hFit : off.toNat + w.toNat ≤ 88 + ((txAccSpecs c metas sg)[k]'(Nat.lt_of_lt_of_le hk hSL)).dataLen.toNat) :
      SpanValid (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k + off) w := by
    have hbk := hb k hk
    dsimp only at hbk
    rw [hbk.2.2.1] at hbk
    have hAdd : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k + off).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k).toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact ⟨by omega, by omega⟩
  have hDisj (i j : Nat) (hi : i < 10) (hj : j < 10) (oi wi oj wj : UInt64) (hne : i ≠ j)
      (hfi : oi.toNat + wi.toNat ≤ 88 + ((txAccSpecs c metas sg)[i]'(Nat.lt_of_lt_of_le hi hSL)).dataLen.toNat)
      (hfj : oj.toNat + wj.toNat ≤ 88 + ((txAccSpecs c metas sg)[j]'(Nat.lt_of_lt_of_le hj hSL)).dataLen.toNat) :
      spansDisjoint (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i + oi) wi
        (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + oj) wj := by
    have hbi := hb i hi
    have hbj := hb j hj
    have hd := slot_disj_other hv (Nat.lt_of_lt_of_le hi hSL) (Nat.lt_of_lt_of_le hj hSL) hne
    dsimp only at hbi hbj
    rw [hbi.2.2.1] at hbi
    rw [hbj.2.2.1] at hbj
    have hai := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) i) (b := oi) (by omega)
    have haj := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) (b := oj) (by omega)
    unfold spansDisjoint
    omega
  have hPoolSp : SpanValid a.pool.dataPtr InsPoolOff.size := by
    rw [ep0]
    exact hSpan 0 (by decide) ABI.accDataOffset InsPoolOff.size (by omega)
  have hRecSp : SpanValid a.receipt.dataPtr InsRecOff.size := by
    rw [ep1]
    exact hSpan 1 (by decide) ABI.accDataOffset InsRecOff.size (by omega)
  have hK32 : ABI.accKeyOffset.toNat + (32 : UInt64).toNat ≤ 88 := by decide
  have hPoolKeySp : SpanValid a.pool.keyPtr 32 := by
    rw [ep0]
    exact hSpan 0 (by decide) ABI.accKeyOffset 32 (by omega)
  have hOwnKeySp : SpanValid a.owner.keyPtr 32 := by
    rw [ep2]
    exact hSpan 2 (by decide) ABI.accKeyOffset 32 (by omega)
  have hRecPoolK : spansDisjoint a.receipt.dataPtr InsRecOff.size a.pool.keyPtr 32 := by
    rw [ep1, ep0]
    exact hDisj 1 0 (by decide) (by decide) ABI.accDataOffset InsRecOff.size ABI.accKeyOffset 32
      (by decide) (by omega) (by omega)
  have hRecOwnK : spansDisjoint a.receipt.dataPtr InsRecOff.size a.owner.keyPtr 32 := by
    rw [ep1, ep2]
    exact hDisj 1 2 (by decide) (by decide) ABI.accDataOffset InsRecOff.size ABI.accKeyOffset 32
      (by decide) (by omega) (by omega)
  have hInitBody : (if priced.readU32 (a.receipt.dataPtr + InsRecOff.magic) == 0 then do
        SolanaM.require (← AccountView.isSigner a.receipt) Err.missingRequiredSignature
        CPI.zeroWords a.receipt.dataPtr 0 (InsRecOff.size >>> 3)
        storeU32 a.receipt.dataPtr InsRecOff.magic MAGIC_INS_RECPT
        pubkeyCopy (a.receipt.dataPtr + InsRecOff.pool) a.pool.keyPtr
        pubkeyCopy (a.receipt.dataPtr + InsRecOff.owner) a.owner.keyPtr
      else do
        SolanaM.require (priced.readU32 (a.receipt.dataPtr + InsRecOff.magic) == MAGIC_INS_RECPT) PErr.invalidMagic
        SolanaM.require (← pubkeyEq (a.receipt.dataPtr + InsRecOff.pool) a.pool.keyPtr) IErr.poolMismatch
        SolanaM.require (← pubkeyEq (a.receipt.dataPtr + InsRecOff.owner) a.owner.keyPtr) PErr.ownerMismatch)
        priced = .ok () inited := by
    unfold depInitReceipt at hInit
    exact SvmPeel.bind_loadU32_ok hInit
  obtain ⟨hWrFr, hWrStep, _, _, _, _, _, _, _, _, _⟩ :=
    ins_deposit_init_writes_frame hPrRoom hPrHi hPoolSp hRecSp hLayA.poolRecDisj.symm
      hPoolKeySp hOwnKeySp hRecPoolK hRecOwnK hInitBody hWr
  have hInitSp : inited.stackSp = priced.stackSp :=
    (ins_deposit_initialize_frame hPoolSp hRecSp hLayA.poolRecDisj.symm
      hPoolKeySp hOwnKeySp hRecPoolK hRecOwnK hInitBody).2.1
  have hTblA := depWrites_table (hInitSp ▸ hPrRoom) (hInitSp ▸ hPrHi) hWr
  rw [ep3, ep4, ep2, ep5, ep6, ep7, ep8] at hTblA
  have hPreM : MemStackOr s priced (fun _ => False) := fun x hx =>
    hFrPre.mem x fun hOr => hx (hOr.imp (fun hLt => Nat.lt_of_lt_of_le hLt (Nat.le_refl _)) id)
  have hFrAll : MemStackOr s cpiStart (fun x => inSpan a.pool.dataPtr InsPoolOff.size x ∨
      inSpan a.receipt.dataPtr InsRecOff.size x) :=
    (hPreM.weaken fun _ hf => False.elim hf).trans_same hWrFr
  have hHdrDisj (k : Nat) (hk : k < 10) (off w : UInt64) (hFit : off.toNat + w.toNat ≤ 88) :
      ∀ y, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k + off) w y →
        ¬ (inSpan a.pool.dataPtr InsPoolOff.size y ∨ inSpan a.receipt.dataPtr InsRecOff.size y) := by
    intro y hy hIn
    have hbk := hb k hk
    dsimp only at hbk
    rw [hbk.2.2.1] at hbk
    have hAdd : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k + off).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k).toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    rcases hIn with hP | hR
    · by_cases hk0 : k = 0
      · subst hk0
        rw [ep0] at hP
        change inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)) InsPoolOff.size y at hP
        have hD0 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0).toNat + 88 := by
          rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
        unfold inSpan at hy hP
        omega
      · have hDj := hDisj k 0 hk (by decide) off w ABI.accDataOffset InsPoolOff.size hk0 (by omega) (by omega)
        rw [ep0] at hP
        exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDj) hy hP
    · by_cases hk1 : k = 1
      · subst hk1
        rw [ep1] at hR
        change inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1)) InsRecOff.size y at hR
        have hD1 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1)).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1).toNat + 88 := by
          rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
        unfold inSpan at hy hR
        omega
      · have hDj := hDisj k 1 hk (by decide) off w ABI.accDataOffset InsRecOff.size hk1 (by omega) (by omega)
        rw [ep1] at hR
        exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDj) hy hR
  have hDlCpi (k : Fin 10) :
      cpiStart.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k.val + ABI.accDataLenOffset) =
        ((txAccSpecs c metas sg)[k.val]'(Nat.lt_of_lt_of_le k.isLt hSL)).dataLen := by
    have hbk := hb k.val k.isLt
    dsimp only at hbk
    rw [hbk.2.2.1] at hbk
    have hAdd : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k.val + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k.val).toNat + 80 := u64_add_toNat_noWrap (by omega)
    exact (memStackOr_readU64_outside hFrAll (by omega) (by omega)
      (hHdrDisj k.val k.isLt ABI.accDataLenOffset 8 (by decide))).trans (hDl0 k.val k.isLt)
  have hKeyCpi (k : Nat) (hk : k < 10) :
      readPubkey cpiStart (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k)) =
        ((txAccSpecs c metas sg)[k]'(Nat.lt_of_lt_of_le hk hSL)).key := by
    have hbk := hb k hk
    dsimp only at hbk
    rw [hbk.2.2.1] at hbk
    have hAdd : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k + ABI.accKeyOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k).toNat + 8 := u64_add_toNat_noWrap (by omega)
    rw [AccountView.keyPtr]
    exact (memStackOr_readPubkey_outside hFrAll (by omega) (by omega)
      (hHdrDisj k hk ABI.accKeyOffset 32 (by decide))).trans (hKey0 k hk)
  have hCpiRoom : StackRoom cpiStart 560 := by
    have h1 := hStPre.1
    have h2 := hWrStep.1
    have hSpS : s.stackSp.toNat = STACK_MEM_HI.toNat := rfl
    have hBig : 560 + 96 + 16 + 1 ≤ STACK_MEM_HI.toNat := by decide
    exact ⟨by omega, Nat.le_trans hWrStep.2 hStPre.2⟩
  have hCpiNz : (560 : UInt64) < cpiStart.stackSp := UInt64.lt_iff_toNat_lt.mpr (by
    have h1 := hStPre.1
    have h2 := hWrStep.1
    have hSpS : s.stackSp.toNat = STACK_MEM_HI.toNat := rfl
    have h560 : (560 : UInt64).toNat = 560 := rfl
    have hBig : 560 + 96 + 16 + 1 ≤ STACK_MEM_HI.toNat := by decide
    omega)
  have hKeyNe := nonDup_keys_ne (Nat.lt_of_lt_of_le (by decide : 3 < 10) hLen10)
    (Nat.lt_of_lt_of_le (by decide : 4 < 10) hLen10) (by decide) (hNd 3) (hNd 4)
  have hCpiCalls := cpiCallsWithin_cpiDepositInsurance hv hSL hNd hKeyNe hDlCpi (hKeyCpi 3 (by decide))
    (hKeyCpi 4 (by decide)) hCpiRoom hCpiNz hTblA hCpiRun
  have hFreePeek : CpiHandlerFree (peekPoolKind ACC_MEM_LO) := by cpi_free
  refine ⟨cpiRunWithin_free_bind hFreePeek hPeek rfl ?_, ⟨a, hAdm.parsed, hLayA⟩⟩
  rw [handleDepositK_eq_stages]
  exact cpiRunWithin_free_bind (cpiFree_depPreInit _ _) hPre (cpiHandler_eq_of_free (cpiFree_depPreInit _ _) hPre)
    (cpiRunWithin_free_bind (cpiFree_depInitReceipt _ _ _) hInit
      (cpiHandler_eq_of_free (cpiFree_depInitReceipt _ _ _) hInit)
    (cpiRunWithin_free_bind (cpiFree_depWrites _ _ _) hWr (cpiHandler_eq_of_free (cpiFree_depWrites _ _ _) hWr)
    (.bind hCpiCalls (.free (cpiFree_log64 _ _ _ _ _) hLogRun
      (cpiHandler_eq_of_free (cpiFree_log64 _ _ _ _ _) hLogRun)))))

#print axioms cpiCallsWithin_handleDeposit

end Percolator.Verify.TypedAuthenticModuleDeposit

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticModuleDeposit."