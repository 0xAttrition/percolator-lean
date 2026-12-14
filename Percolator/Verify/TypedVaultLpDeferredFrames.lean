import Percolator.Verify.TypedVaultLpDeferredCpi

/-!
Deferred-CPI memory-frame theorems for `cpiVaultTransfer7`, `cpiTakeoverLiquidateSigned`,
and `hwCpi` in linked atomic Vault + Core CPI steps (Issue #131).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpDeferredFrames

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.DoStep
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedVaultLpDeferredCpi

theorem add_hi1 {buf : Ptr} {sz off : UInt64} {w : Nat}
    (hBuf : buf.toNat + sz.toNat ≤ STACK_MEM_HI.toNat) (hFit : off.toNat + w ≤ sz.toNat) :
    (buf + off).toNat + w ≤ STACK_MEM_HI.toNat := by
  have hMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  rw [u64_add_toNat_noWrap (by omega)]
  omega

theorem add_hi2 {buf : Ptr} {sz a b : UInt64} {w : Nat}
    (hBuf : buf.toNat + sz.toNat ≤ STACK_MEM_HI.toNat)
    (hFit : a.toNat + b.toNat + w ≤ sz.toNat) :
    (buf + a + b).toNat + w ≤ STACK_MEM_HI.toNat := by
  have hMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hA : (buf + a).toNat = buf.toNat + a.toNat := u64_add_toNat_noWrap (by omega)
  rw [u64_add_toNat_noWrap (by omega), hA]
  omega

theorem add_hi2_lt {buf : Ptr} {sz a b : UInt64}
    (hBuf : buf.toNat + sz.toNat ≤ STACK_MEM_HI.toNat) (hFit : a.toNat + b.toNat < sz.toNat) :
    (buf + a + b).toNat < STACK_MEM_HI.toNat := by
  have hMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hA : (buf + a).toNat = buf.toNat + a.toNat := u64_add_toNat_noWrap (by omega)
  rw [u64_add_toNat_noWrap (by omega), hA]
  omega

theorem stack_storeU8_bind {β : Type} {f : Unit → SolanaM β} {p off stk : Ptr} {v : UInt8}
    {s0 s t : SvmState} {r : β} (hCur : StackDeferredInv s0 stk s)
    (run : (storeU8 p off v >>= f) s = .ok r t)
    (hp : (p + off).toNat < STACK_MEM_HI.toNat) :
    ∃ u, StackDeferredInv s0 stk u ∧ f () u = .ok r t := by
  obtain ⟨_, u, hSt, rest⟩ := (bind_ok_iff ..).mp run
  cases hSt
  refine ⟨s.writeU8 (p + off) v, ⟨fun x hx => ?_, hCur.2.1, hCur.2.2.1, hCur.2.2.2⟩, rest⟩
  have hGt : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun h => hx (Or.inl h)
  have hNe : (x == p + off) = false := beq_false_of_ne (fun eq => by
    have := congrArg UInt64.toNat eq
    omega)
  unfold SvmState.writeU8
  dsimp only
  simp only [hNe, Bool.false_eq_true, ↓reduceIte]
  exact hCur.1 x hx

theorem stack_storeU64_bind {β : Type} {f : Unit → SolanaM β} {p off stk : Ptr} {v : UInt64}
    {s0 s t : SvmState} {r : β} (hCur : StackDeferredInv s0 stk s)
    (run : (storeU64 p off v >>= f) s = .ok r t)
    (hp : (p + off).toNat + 8 ≤ STACK_MEM_HI.toNat) :
    ∃ u, StackDeferredInv s0 stk u ∧ f () u = .ok r t := by
  obtain ⟨_, u, hSt, rest⟩ := (bind_ok_iff ..).mp run
  svm_symexec hSt
  subst u
  have hF : MemStackOr s (s.writeU64 (p + off) v) (fun _ => False) :=
    symFrame_to_stackOnly hframe (hCur.2.1 ▸ hCur.2.2.1) (fun x hw =>
      wspan_lt_hi (p := p + off) (off := 0) (by change (p + off).toNat + 0 + 8 ≤ _
                                                omega) (by simpa only [u64_add_0] using hw))
  exact ⟨s.writeU64 (p + off) v, ⟨hCur.1.trans_same hF, hCur.2.1, hCur.2.2.1, hCur.2.2.2⟩, rest⟩

/-- `cpiVaultTransfer7` under `deferredCoreCpiHandler` modifies strictly stack memory. -/
theorem cpiVaultTransfer7_deferred_frame {perc : AccountView} {accs7 : Ptr} {op : UInt8}
    {amount vk : UInt64} {bump usePda : UInt8} {trail : AccountView} {nTrail : UInt64}
    {s t : SvmState} (room : 1208 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hHdl : s.cpiHandler = deferredCoreCpiHandler)
    (run : cpiVaultTransfer7 perc accs7 op amount vk bump usePda trail nTrail s = .ok () t) :
    StackDeferredInv s (s.stackSp - 1208) t := by
  unfold cpiVaultTransfer7 at run
  obtain ⟨hTrLe, run⟩ := step_require run
  have hTr8 : nTrail.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hTrLe)
  iterate 7 (obtain ⟨_, _, hL, run⟩ := (bind_ok_iff ..).mp run
             cases hL)
  obtain ⟨buf, sB, hAl, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, hBufHi, hCur⟩ := stack_alloc_deferred (n := 1208) ⟨fun _ _ => rfl, rfl, hi, hHdl⟩
    (by decide) room hAl
  obtain ⟨_, hCur, run⟩ := stack_storeU8_bind hCur run (add_hi2_lt hBufHi (by decide))
  obtain ⟨_, hCur, run⟩ := stack_storeU64_bind hCur run (add_hi2 hBufHi (by decide))
  obtain ⟨_, hCur, run⟩ := stack_meta_step hCur (add_hi1 hBufHi (off := 40) (w := 16) (by decide)) run
  obtain ⟨_, hCur, run⟩ := stack_meta_step hCur (add_hi2 hBufHi (a := 40) (b := 16) (w := 16) (by decide)) run
  obtain ⟨_, hCur, run⟩ := stack_meta_step hCur (add_hi2 hBufHi (a := 40) (b := 32) (w := 16) (by decide)) run
  obtain ⟨_, hCur, run⟩ := stack_meta_step hCur (add_hi2 hBufHi (a := 40) (b := 48) (w := 16) (by decide)) run
  obtain ⟨_, hCur, run⟩ := stack_meta_step hCur (add_hi2 hBufHi (a := 40) (b := 64) (w := 16) (by decide)) run
  obtain ⟨_, hCur, run⟩ := stack_meta_step hCur (add_hi2 hBufHi (a := 40) (b := 80) (w := 16) (by decide)) run
  obtain ⟨_, hCur, run⟩ := stack_meta_step hCur (add_hi2 hBufHi (a := 40) (b := 96) (w := 16) (by decide)) run
  obtain ⟨_, hCur, run⟩ := stack_info_step hCur (add_hi1 hBufHi (off := 280) (w := 56) (by decide)) run
  obtain ⟨_, hCur, run⟩ := stack_info_step hCur (add_hi2 hBufHi (a := 280) (b := 56) (w := 56) (by decide)) run
  obtain ⟨_, hCur, run⟩ := stack_info_step hCur (add_hi2 hBufHi (a := 280) (b := 112) (w := 56) (by decide)) run
  obtain ⟨_, hCur, run⟩ := stack_info_step hCur (add_hi2 hBufHi (a := 280) (b := 168) (w := 56) (by decide)) run
  obtain ⟨_, hCur, run⟩ := stack_info_step hCur (add_hi2 hBufHi (a := 280) (b := 224) (w := 56) (by decide)) run
  obtain ⟨_, hCur, run⟩ := stack_info_step hCur (add_hi2 hBufHi (a := 280) (b := 280) (w := 56) (by decide)) run
  obtain ⟨uA, hCur, run⟩ := stack_info_step hCur (add_hi2 hBufHi (a := 280) (b := 336) (w := 56) (by decide)) run
  let buf := s.stackSp - 1208
  have hTail : ∀ (u : SvmState), StackDeferredInv s buf u →
      (do
        CPI.writeInstruction buf (AccountView.keyPtr perc) (buf + 40) (7 + nTrail) (buf + 1120) 9
        let rc ← if usePda != 0 then do
            let signersArr ← writePvPdaSeeds (buf + 1136) vk bump
            sysInvokeSignedC buf (buf + 280) (7 + nTrail) signersArr 1
          else sysInvokeSignedC buf (buf + 280) (7 + nTrail) 0 0
        SolanaM.require (rc == 0) rc) u = .ok () t → StackDeferredInv s buf t := by
    intro u hU hRest
    obtain ⟨_, u1, hInst, hRest⟩ := (bind_ok_iff ..).mp hRest
    obtain ⟨hFI, hSI, hCI⟩ := writeInst_stack (hU.2.1 ▸ hU.2.2.1)
      (by change buf.toNat + 1208 ≤ _ at hBufHi
          omega) hInst
    have hU1 : StackDeferredInv s buf u1 :=
      ⟨hU.1.trans_same hFI, hSI.trans hU.2.1, hU.2.2.1, hCI.trans hU.2.2.2⟩
    by_cases hPda : (usePda != 0) = true
    · simp only [hPda, ↓reduceIte] at hRest
      obtain ⟨_, u2, hSd, hRest⟩ := (bind_ok_iff ..).mp hRest
      obtain ⟨hFS, hSS, hCS⟩ := writeSeeds_stack (hU1.2.1 ▸ hU1.2.2.1) (add_hi1 hBufHi (by decide)) hSd
      obtain ⟨rc, u3, hSys, hReq2⟩ := (bind_ok_iff ..).mp hRest
      obtain ⟨hRc0, rfl⟩ := (require_ok_iff ..).mp hReq2
      have hRcEq : rc = 0 := beq_iff_eq.mp hRc0
      subst hRcEq
      obtain ⟨hMem, hSpS, hCSys⟩ := sysInvokeSignedC_deferred (hCS.trans hU1.2.2.2) hSys
      exact ⟨(hU1.1.trans_same hFS).trans_same (fun x _ => congrFun hMem x),
        hSpS.trans (hSS.trans hU1.2.1), hU1.2.2.1, hCSys.trans (hCS.trans hU1.2.2.2)⟩
    · simp only [hPda, Bool.false_eq_true, ↓reduceIte] at hRest
      obtain ⟨rc, u3, hSys, hReq2⟩ := (bind_ok_iff ..).mp hRest
      obtain ⟨hRc0, rfl⟩ := (require_ok_iff ..).mp hReq2
      have hRcEq : rc = 0 := beq_iff_eq.mp hRc0
      subst hRcEq
      obtain ⟨hMem, hSpS, hCSys⟩ := sysInvokeSignedC_deferred hU1.2.2.2 hSys
      exact ⟨hU1.1.trans_same (fun x _ => congrFun hMem x),
        hSpS.trans hU1.2.1, hU1.2.2.1, hCSys.trans hU1.2.2.2⟩
  by_cases hTr : nTrail > 0
  · simp only [hTr, ↓reduceIte] at run
    obtain ⟨_, s17, hAT, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨hFA, hSA, hCA⟩ := appendTrail_stack (hCur.2.1 ▸ hCur.2.2.1)
      (by have := add_hi2 hBufHi (a := 40) (b := 112) (w := 128) (by decide)
          change _ + 128 ≤ _ at this
          omega)
      (by have := add_hi2 hBufHi (a := 280) (b := 392) (w := 448) (by decide)
          change _ + 448 ≤ _ at this
          omega) (by omega) hAT
    exact hTail s17 ⟨hCur.1.trans_same hFA, hSA.trans hCur.2.1, hCur.2.2.1, hCA.trans hCur.2.2.2⟩ run
  · simp only [hTr, ↓reduceIte] at run
    exact hTail uA hCur run

/-- `cpiTakeoverLiquidateSigned` under `deferredCoreCpiHandler` modifies strictly stack memory. -/
theorem cpiTakeoverLiquidateSigned_deferred_frame {perc : AccountView} {accs9 : Ptr}
    {reqQty vk : UInt64} {bump : UInt8} {trail : AccountView} {nTrail : UInt64}
    {s t : SvmState} (room : 1928 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hHdl : s.cpiHandler = deferredCoreCpiHandler)
    (run : cpiTakeoverLiquidateSigned perc accs9 reqQty vk bump trail nTrail s = .ok () t) :
    StackDeferredInv s (s.stackSp - 1928) t := by
  unfold cpiTakeoverLiquidateSigned at run
  obtain ⟨hTrLe, run⟩ := step_require run
  have hTr16 : nTrail.toNat ≤ 16 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hTrLe)
  iterate 9 (obtain ⟨_, _, hL, run⟩ := (bind_ok_iff ..).mp run
             cases hL)
  obtain ⟨buf, sB, hAl, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, hBufHi, hCur⟩ := stack_alloc_deferred (n := 1928) ⟨fun _ _ => rfl, rfl, hi, hHdl⟩
    (by decide) room hAl
  obtain ⟨_, hCur, run⟩ := stack_storeU8_bind hCur run (add_hi2_lt hBufHi (by decide))
  obtain ⟨_, hCur, run⟩ := stack_storeU8_bind hCur run (add_hi2_lt hBufHi (by decide))
  obtain ⟨_, hCur, run⟩ := stack_storeU64_bind hCur run (add_hi2 hBufHi (by decide))
  obtain ⟨_, hCur, run⟩ := stack_meta_step hCur (add_hi1 hBufHi (off := 40) (w := 16) (by decide)) run
  obtain ⟨_, hCur, run⟩ := stack_meta_step hCur (add_hi2 hBufHi (a := 40) (b := 16) (w := 16) (by decide)) run
  obtain ⟨_, hCur, run⟩ := stack_meta_step hCur (add_hi2 hBufHi (a := 40) (b := 32) (w := 16) (by decide)) run
  obtain ⟨_, hCur, run⟩ := stack_meta_step hCur (add_hi2 hBufHi (a := 40) (b := 48) (w := 16) (by decide)) run
  obtain ⟨_, hCur, run⟩ := stack_meta_step hCur (add_hi2 hBufHi (a := 40) (b := 64) (w := 16) (by decide)) run
  obtain ⟨_, hCur, run⟩ := stack_meta_step hCur (add_hi2 hBufHi (a := 40) (b := 80) (w := 16) (by decide)) run
  obtain ⟨_, hCur, run⟩ := stack_meta_step hCur (add_hi2 hBufHi (a := 40) (b := 96) (w := 16) (by decide)) run
  obtain ⟨_, hCur, run⟩ := stack_meta_step hCur (add_hi2 hBufHi (a := 40) (b := 112) (w := 16) (by decide)) run
  obtain ⟨_, hCur, run⟩ := stack_meta_step hCur (add_hi2 hBufHi (a := 40) (b := 128) (w := 16) (by decide)) run
  obtain ⟨_, hCur, run⟩ := stack_info_step hCur (add_hi1 hBufHi (off := 440) (w := 56) (by decide)) run
  obtain ⟨_, hCur, run⟩ := stack_info_step hCur (add_hi2 hBufHi (a := 440) (b := 56) (w := 56) (by decide)) run
  obtain ⟨_, hCur, run⟩ := stack_info_step hCur (add_hi2 hBufHi (a := 440) (b := 112) (w := 56) (by decide)) run
  obtain ⟨_, hCur, run⟩ := stack_info_step hCur (add_hi2 hBufHi (a := 440) (b := 168) (w := 56) (by decide)) run
  obtain ⟨_, hCur, run⟩ := stack_info_step hCur (add_hi2 hBufHi (a := 440) (b := 224) (w := 56) (by decide)) run
  obtain ⟨_, hCur, run⟩ := stack_info_step hCur (add_hi2 hBufHi (a := 440) (b := 280) (w := 56) (by decide)) run
  obtain ⟨_, hCur, run⟩ := stack_info_step hCur (add_hi2 hBufHi (a := 440) (b := 336) (w := 56) (by decide)) run
  obtain ⟨_, hCur, run⟩ := stack_info_step hCur (add_hi2 hBufHi (a := 440) (b := 392) (w := 56) (by decide)) run
  obtain ⟨uA, hCur, run⟩ := stack_info_step hCur (add_hi2 hBufHi (a := 440) (b := 448) (w := 56) (by decide)) run
  let buf := s.stackSp - 1928
  have hTail : ∀ (u : SvmState), StackDeferredInv s buf u →
      (do
        CPI.writeInstruction buf (AccountView.keyPtr perc) (buf + 40) (9 + nTrail) (buf + 1840) 10
        let signersArr ← writePvPdaSeeds (buf + 1856) vk bump
        let rc ← sysInvokeSignedC buf (buf + 440) (9 + nTrail) signersArr 1
        SolanaM.require (rc == 0) rc) u = .ok () t → StackDeferredInv s buf t := by
    intro u hU hRest
    obtain ⟨_, u1, hInst, hRest⟩ := (bind_ok_iff ..).mp hRest
    obtain ⟨hFI, hSI, hCI⟩ := writeInst_stack (hU.2.1 ▸ hU.2.2.1)
      (by change buf.toNat + 1928 ≤ _ at hBufHi
          omega) hInst
    have hU1 : StackDeferredInv s buf u1 :=
      ⟨hU.1.trans_same hFI, hSI.trans hU.2.1, hU.2.2.1, hCI.trans hU.2.2.2⟩
    obtain ⟨_, u2, hSd, hRest⟩ := (bind_ok_iff ..).mp hRest
    obtain ⟨hFS, hSS, hCS⟩ := writeSeeds_stack (hU1.2.1 ▸ hU1.2.2.1) (add_hi1 hBufHi (by decide)) hSd
    obtain ⟨rc, u3, hSys, hReq2⟩ := (bind_ok_iff ..).mp hRest
    obtain ⟨hRc0, rfl⟩ := (require_ok_iff ..).mp hReq2
    have hRcEq : rc = 0 := beq_iff_eq.mp hRc0
    subst hRcEq
    obtain ⟨hMem, hSpS, hCSys⟩ := sysInvokeSignedC_deferred (hCS.trans hU1.2.2.2) hSys
    exact ⟨(hU1.1.trans_same hFS).trans_same (fun x _ => congrFun hMem x),
      hSpS.trans (hSS.trans hU1.2.1), hU1.2.2.1, hCSys.trans (hCS.trans hU1.2.2.2)⟩
  by_cases hTr : nTrail > 0
  · simp only [hTr, ↓reduceIte] at run
    obtain ⟨_, s17, hAT, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨hFA, hSA, hCA⟩ := appendTrail_stack (hCur.2.1 ▸ hCur.2.2.1)
      (by have := add_hi2 hBufHi (a := 40) (b := 144) (w := 256) (by decide)
          change _ + 256 ≤ _ at this
          omega)
      (by have := add_hi2 hBufHi (a := 440) (b := 504) (w := 896) (by decide)
          change _ + 896 ≤ _ at this
          omega) hTr16 hAT
    exact hTail s17 ⟨hCur.1.trans_same hFA, hSA.trans hCur.2.1, hCur.2.2.1, hCA.trans hCur.2.2.2⟩ run
  · simp only [hTr, ↓reduceIte] at run
    exact hTail uA hCur run

/-- `TypedVaultWithdrawExists.hwCpi` under `deferredCoreCpiHandler` modifies strictly stack memory. -/
theorem hwCpi_deferred_frame {a : TypedVaultWithdrawExists.Accs} {payout mk nm : UInt64}
    {u t : SvmState} (room : 1264 ≤ u.stackSp.toNat) (hi : u.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hHdl : u.cpiHandler = deferredCoreCpiHandler)
    (run : TypedVaultWithdrawExists.hwCpi a payout mk nm u = .ok () t) :
    MemStackOr u t (fun _ => False) := by
  unfold TypedVaultWithdrawExists.hwCpi TypedVaultWithdrawExists.hwGate at run
  by_cases hPos : payout > 0
  · simp only [hPos, ↓reduceIte] at run
    obtain ⟨accs7, sA, hAl, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨rfl, hABuf, hCur⟩ := stack_alloc_deferred (n := 56) ⟨fun _ _ => rfl, rfl, hi, hHdl⟩
      (by decide) (by change 56 ≤ u.stackSp.toNat
                      omega) hAl
    obtain ⟨_, hCur, run⟩ := stack_storeU64_bind hCur run (add_hi1 hABuf (by decide))
    obtain ⟨_, hCur, run⟩ := stack_storeU64_bind hCur run (add_hi1 hABuf (by decide))
    obtain ⟨_, hCur, run⟩ := stack_storeU64_bind hCur run (add_hi1 hABuf (by decide))
    obtain ⟨_, hCur, run⟩ := stack_storeU64_bind hCur run (add_hi1 hABuf (by decide))
    obtain ⟨_, hCur, run⟩ := stack_storeU64_bind hCur run (add_hi1 hABuf (by decide))
    obtain ⟨_, hCur, run⟩ := stack_storeU64_bind hCur run (add_hi1 hABuf (by decide))
    obtain ⟨u7, hCur, run⟩ := stack_storeU64_bind hCur run (add_hi1 hABuf (by decide))
    obtain ⟨_, _, hBp, run⟩ := (bind_ok_iff ..).mp run
    cases hBp
    obtain ⟨_, sX, hXfer, hGate⟩ := (bind_ok_iff ..).mp run
    have hSp7 : 1208 ≤ u7.stackSp.toNat := by
      rw [hCur.2.1, u64_sub_toNat_noWrap (by change 56 ≤ u.stackSp.toNat
                                             omega)]
      change 1208 ≤ u.stackSp.toNat - 56
      omega
    have hFX := cpiVaultTransfer7_deferred_frame hSp7 (hCur.2.1 ▸ hCur.2.2.1) hCur.2.2.2 hXfer
    obtain ⟨rfl, _⟩ := TypedVaultLpNavMath.exit_gate_compiled_spec hGate
    exact hCur.1.trans_same hFX.1
  · simp only [hPos, ↓reduceIte] at run
    obtain ⟨rfl, _⟩ := TypedVaultLpNavMath.exit_gate_compiled_spec run
    exact fun _ _ => rfl

#print axioms cpiVaultTransfer7_deferred_frame
#print axioms cpiTakeoverLiquidateSigned_deferred_frame
#print axioms hwCpi_deferred_frame

end Percolator.Verify.TypedVaultLpDeferredFrames

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpDeferredFrames."
