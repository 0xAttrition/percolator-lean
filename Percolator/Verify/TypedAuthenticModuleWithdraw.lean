import Percolator.Verify.TypedAuthenticModuleWithdrawFrame

/-!
Derives `CpiCallsWithin WellFormedCorePoolCpi (handleWithdraw ACC_MEM_LO)` and `InsWithdrawLayoutOk`
directly from `AgaveTxBounds` and compiled `handleWithdraw` execution.
-/
namespace Percolator.Verify.TypedAuthenticModuleWithdraw

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.InsuranceModule Percolator.Verify.TypedAuthenticCorePoolFrame
open Percolator.Verify.TypedAuthenticCorePoolCpi Percolator.Verify.TypedAuthenticModuleCpiStage
open Percolator.Verify.TypedAuthenticModuleCpiCalls Percolator.Verify.TypedAuthenticModuleCpiWithdraw
open Percolator.Verify.TypedAuthenticModuleLayout Percolator.Verify.TypedAuthenticModuleWithdrawStage
open Percolator.Verify.TypedAuthenticModuleWithdrawFrame
open Percolator.Verify.TypedCorePoolHistoryProjection Percolator.Verify.TypedGovernanceSpecs
open Percolator.Verify.TypedInsuranceSpecs Percolator.Verify.TypedModuleMathAndIns
open Percolator.Verify.TypedShareLedgerIns

/-- Every compiled `handleWithdraw` execution from `serializeTxWithCpi` makes only
    `WellFormedCorePoolCpi` CPI calls and satisfies `InsWithdrawLayoutOk` when the market is sized
    and the module program differs from Core. -/
theorem cpiCallsWithin_handleWithdraw {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {modId : Pubkey} {hCpi : VerifyCpiHandler} {t : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (hRun : handleWithdraw ACC_MEM_LO (serializeTxWithCpi c metas sg ix modId hCpi) = .ok () t) :
    let s := serializeTxWithCpi c metas sg ix modId hCpi
    CpiCallsWithin WellFormedCorePoolCpi (handleWithdraw ACC_MEM_LO) s t ∧
    ∃ a : InsLiquidityAccounts, a.Parsed ACC_MEM_LO s ∧
      (MktOff.size.toNat ≤ (s.readU64 (a.market + ABI.accDataLenOffset)).toNat →
        modId ≠ accKey s a.core →
        InsWithdrawLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault
          a.tokenProgram a.core) := by
  intro s
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas sg ix modId hCpi bounds
  unfold handleWithdraw at hRun ⊢
  obtain ⟨kind, uP, hPeek, hRunK⟩ := (bind_ok_iff ..).mp hRun
  have hPeekS : uP = s := peekPoolKind_ro hPeek
  subst hPeekS
  rw [handleWithdrawK_eq_stages] at hRunK
  obtain ⟨⟨a, bSh, curSh, totSh, delay, capLim, ins, pay, newTot⟩, pre, hPre, hRest1⟩ := (bind_ok_iff ..).mp hRunK
  obtain ⟨⟨⟩, written, hWr, hRest2⟩ := (bind_ok_iff ..).mp hRest1
  obtain ⟨⟨⟩, cpiEnd, hBr, hLogRun⟩ := (bind_ok_iff ..).mp hRest2
  have hR120 : StackRoom s 120 := ⟨by
    change 120 ≤ STACK_MEM_HI.toNat
    decide, Nat.le_refl _⟩
  obtain ⟨hAdm, hRecSz, hStPre, hFrPre⟩ := wdPreWrites_facts hR120 hPre
  obtain ⟨b, hNdB, ep0, ep1, ep2, ep3, ep4, ep5, ep6, ep7, ep8, ep9, epP⟩ := deposit_bundle bounds hAdm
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
  have hSz1 : InsRecOff.size.toNat ≤
      ((txAccSpecs c metas sg)[1]'(Nat.lt_of_lt_of_le (by decide : 1 < 10) hSL)).dataLen.toNat := by
    rw [ep1] at hRecSz
    change s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1 + ABI.accDataLenOffset) = InsRecOff.size at hRecSz
    rw [hDl0 1 (by decide)] at hRecSz
    exact Nat.le_of_eq (congrArg UInt64.toNat hRecSz).symm
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hKey8 : ABI.accKeyOffset.toNat = 8 := rfl
  have hSpan (k : Nat) (hk : k < 10) (off w : UInt64)
      (hFit : off.toNat + w.toNat ≤ 88 + ((txAccSpecs c metas sg)[k]'(Nat.lt_of_lt_of_le hk hSL)).dataLen.toNat) :
      SpanValid (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k + off) w := by
    have hbk := hb k hk
    dsimp only at hbk
    rw [hbk.2.2.1] at hbk
    have hAdd : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k + off).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k).toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact ⟨by omega, by omega⟩
  have hPoolSp : SpanValid a.pool.dataPtr InsPoolOff.size := by
    rw [ep0]
    exact hSpan 0 (by decide) ABI.accDataOffset InsPoolOff.size (by omega)
  have hRecSp : SpanValid a.receipt.dataPtr InsRecOff.size := by
    rw [ep1]
    exact hSpan 1 (by decide) ABI.accDataOffset InsRecOff.size (by omega)
  obtain ⟨hWrSp, hWrFr⟩ := wdBurnWrites_frame hPoolSp hRecSp hWr
  have hPreM : MemStackOr s pre (fun _ => False) := fun x hx =>
    hFrPre.mem x fun hOr => hx (hOr.imp (fun hLt => Nat.lt_of_lt_of_le hLt (Nat.le_refl _)) id)
  have hFrWr : MemStackOr s written (fun x => inSpan a.pool.dataPtr InsPoolOff.size x ∨
      inSpan a.receipt.dataPtr InsRecOff.size x) :=
    (hPreM.weaken fun _ hf => False.elim hf).trans_same hWrFr
  have hBrCalls : CpiCallsWithin WellFormedCorePoolCpi
      (if pay > 0 then wdCpiPrep a >>= fun p =>
          cpiWithdrawInsurance a.core p.1 pay (AccountView.keyPtr a.market)
            (AccountView.dataPtr a.pool + InsPoolOff.cooldownSlots)
            (AccountView.dataPtr a.pool + InsPoolOff.withdrawDelaySlots) p.2
            (poolWithdrawOp kind) (poolTag kind)
        else pure ()) written cpiEnd := by
    by_cases hPay : pay > 0
    · simp only [hPay, ↓reduceIte] at hBr ⊢
      obtain ⟨⟨accs7, bump⟩, cpiStart, hPrep, hCpiRun⟩ := (bind_ok_iff ..).mp hBr
      have hWrRoom : 56 ≤ written.stackSp.toNat := by
        rw [hWrSp]
        have h1 := hStPre.1
        have hSpS : s.stackSp.toNat = STACK_MEM_HI.toNat := rfl
        have hBig : 56 + 96 ≤ STACK_MEM_HI.toNat := by decide
        omega
      have hWrHi : written.stackSp.toNat ≤ STACK_MEM_HI.toNat := hWrSp ▸ hStPre.2
      obtain ⟨hPrepSt, hPrepFr, hTblA⟩ := wdCpiPrep_frame hWrRoom hWrHi hPrep
      rw [ep3, ep4, ep0, ep5, ep6, ep7, ep8] at hTblA
      have hFrAll : MemStackOr s cpiStart (fun x => inSpan a.pool.dataPtr InsPoolOff.size x ∨
          inSpan a.receipt.dataPtr InsRecOff.size x) :=
        hFrWr.trans_same (hPrepFr.weaken fun _ hf => False.elim hf)
      have hDlCpi (k : Fin 10) :
          cpiStart.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k.val + ABI.accDataLenOffset) =
            ((txAccSpecs c metas sg)[k.val]'(Nat.lt_of_lt_of_le k.isLt hSL)).dataLen := by
        have hbk := hb k.val k.isLt
        dsimp only at hbk
        rw [hbk.2.2.1] at hbk
        have hAdd : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k.val + ABI.accDataLenOffset).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k.val).toNat + 80 := u64_add_toNat_noWrap (by omega)
        refine (memStackOr_readU64_outside hFrAll (by omega) (by omega) fun y hy => ?_).trans (hDl0 k.val k.isLt)
        rw [ep0, ep1]
        exact slot_hdr_disj_pool_rec hv hSL hNd hSz0 hSz1 k.isLt (by decide) y hy
      have hKeyCpi (k : Nat) (hk : k < 10) :
          readPubkey cpiStart (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k)) =
            ((txAccSpecs c metas sg)[k]'(Nat.lt_of_lt_of_le hk hSL)).key := by
        have hbk := hb k hk
        dsimp only at hbk
        rw [hbk.2.2.1] at hbk
        have hAdd : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k + ABI.accKeyOffset).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k).toNat + 8 := u64_add_toNat_noWrap (by omega)
        rw [AccountView.keyPtr]
        refine (memStackOr_readPubkey_outside hFrAll (by omega) (by omega) fun y hy => ?_).trans (hKey0 k hk)
        rw [ep0, ep1]
        exact slot_hdr_disj_pool_rec hv hSL hNd hSz0 hSz1 hk (by decide) y hy
      have hCpiRoom : StackRoom cpiStart 736 := by
        have h1 := hStPre.1
        have h2 := hPrepSt.1
        rw [hWrSp] at h2
        have hSpS : s.stackSp.toNat = STACK_MEM_HI.toNat := rfl
        have hBig : 736 + 56 + 96 + 1 ≤ STACK_MEM_HI.toNat := by decide
        exact ⟨by omega, Nat.le_trans hPrepSt.2 hWrHi⟩
      have hCpiNz : (736 : UInt64) < cpiStart.stackSp := UInt64.lt_iff_toNat_lt.mpr (by
        have h1 := hStPre.1
        have h2 := hPrepSt.1
        rw [hWrSp] at h2
        have hSpS : s.stackSp.toNat = STACK_MEM_HI.toNat := rfl
        have h736 : (736 : UInt64).toNat = 736 := rfl
        have hBig : 736 + 56 + 96 + 1 ≤ STACK_MEM_HI.toNat := by decide
        omega)
      have hKeyNe := nonDup_keys_ne (Nat.lt_of_lt_of_le (by decide : 3 < 10) hLen10)
        (Nat.lt_of_lt_of_le (by decide : 4 < 10) hLen10) (by decide) (hNd 3) (hNd 4)
      exact cpiRunWithin_free_bind (cpiFree_wdCpiPrep _) hPrep
        (cpiHandler_eq_of_free (cpiFree_wdCpiPrep _) hPrep)
        (cpiCallsWithin_cpiWithdrawInsurance hv hSL hNd hKeyNe hDlCpi (hKeyCpi 3 (by decide))
          (hKeyCpi 4 (by decide)) hCpiRoom hCpiNz hTblA hCpiRun)
    · simp only [hPay, ↓reduceIte] at hBr ⊢
      exact .free (by cpi_free) hBr (cpiHandler_eq_of_free (by cpi_free) hBr)
  have hFreePeek : CpiHandlerFree (peekPoolKind ACC_MEM_LO) := by cpi_free
  refine ⟨cpiRunWithin_free_bind hFreePeek hPeek rfl ?_, ⟨a, hAdm.parsed, ?_⟩⟩
  · rw [handleWithdrawK_eq_stages]
    exact cpiRunWithin_free_bind (cpiFree_wdPreWrites _ _) hPre
      (cpiHandler_eq_of_free (cpiFree_wdPreWrites _ _) hPre)
      (cpiRunWithin_free_bind (cpiFree_wdBurnWrites _ _ _ _ _ _) hWr
        (cpiHandler_eq_of_free (cpiFree_wdBurnWrites _ _ _ _ _ _) hWr)
      (.bind hBrCalls (.free (cpiFree_log64 _ _ _ _ _) hLogRun
        (cpiHandler_eq_of_free (cpiFree_log64 _ _ _ _ _) hLogRun))))
  · intro hMktSz hModNe
    have hSz4 : MktOff.size.toNat ≤
        ((txAccSpecs c metas sg)[4]'(Nat.lt_of_lt_of_le (by decide : 4 < 10) hSL)).dataLen.toNat := by
      rw [ep4] at hMktSz
      change MktOff.size.toNat ≤
        (s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4 + ABI.accDataLenOffset)).toNat at hMktSz
      rw [hDl0 4 (by decide)] at hMktSz
      exact hMktSz
    have hLay := liquidityLayout_of_ten_slots (modId := modId) (hCpi := hCpi) bounds hLen10 hNd hSz0 hSz1 hSz4
      (pIdx := [3, 4, 5, 6, 7, 8]) (rIdx := [3, 4, 0, 5, 6, 7, 8]) (by decide) (by decide)
    have hProgEq : readPubkey s a.program = modId := by
      rw [epP]
      have hMemEq : s.mem = (serializeTx c metas sg ix modId).mem := rfl
      have hR : readPubkey s b.progIdPtr = readPubkey (serializeTx c metas sg ix modId) b.progIdPtr := by
        unfold readPubkey SvmState.readU64 SvmState.readU32
        simp only [hMemEq]
      rw [hR]
      exact serializeTx_progId_eq c metas sg ix modId bounds
    have hOwnNe : accOwner s a.pool ≠ accKey s a.core := by
      rw [hAdm.poolOwner, hProgEq]
      exact hModNe
    refine ⟨?_, hOwnNe⟩
    rw [ep0, ep1, ep3, ep4, ep5, ep6, ep7, ep8, ep9]
    exact hLay

#print axioms cpiCallsWithin_handleWithdraw

end Percolator.Verify.TypedAuthenticModuleWithdraw

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticModuleWithdraw."