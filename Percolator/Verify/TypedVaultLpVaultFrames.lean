import Percolator.Verify.TypedVaultLpDeferredFrames

/-!
Outer-Vault memory-frame theorems under `deferredCoreCpiHandler` for:
- `handleSetVaultMatcher` (strictly stack-only writes),
- `depositTransferTail` (strictly stack-only writes).

These prove outer Vault frame preservation on `lpPflKey` directly from compiled handler writes
WITHOUT requiring `lpPflKey` to be read-only in `pvMetas` (Issue #131).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpVaultFrames

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.DoStep
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedVaultDepositNoDilution
open Percolator.Verify.TypedVaultLpDeferredCpi
open Percolator.Verify.TypedVaultLpDeferredFrames

private theorem checkPvMarketAllowedLoop_pure (vData mid i count : UInt64) :
    PureM (checkPvMarketAllowedLoop vData mid i count) := by
  intro s r t run
  rw [checkPvMarketAllowedLoop.eq_def] at run
  by_cases hLt : i < count
  · simp only [hLt, ↓reduceDIte] at run
    obtain ⟨v, s1, hLd, run⟩ := (bind_ok_iff ..).mp run
    cases hLd
    split at run
    · cases run
      rfl
    · exact checkPvMarketAllowedLoop_pure vData mid (i + 1) count s r t run
  · simp only [hLt, ↓reduceDIte] at run
    cases run
termination_by count.toNat - i.toNat
decreasing_by
  have hL : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp hLt
  rw [u64_add_toNat_noWrap (by have := count.toNat_lt
                               change i.toNat + 1 < 2 ^ 64
                               omega)]
  change count.toNat - (i.toNat + 1) < count.toNat - i.toNat
  omega

private theorem checkSubsetMarketsLoop_pure (vData mcPtr vCount i mcCount : UInt64) :
    PureM (checkSubsetMarketsLoop vData mcPtr vCount i mcCount) := by
  intro s r t run
  rw [checkSubsetMarketsLoop.eq_def] at run
  by_cases hLt : i < mcCount
  · simp only [hLt, ↓reduceDIte] at run
    obtain ⟨_, s1, hLd, run⟩ := (bind_ok_iff ..).mp run
    cases hLd
    obtain ⟨_, s2, hChk, run⟩ := (bind_ok_iff ..).mp run
    have hEq := checkPvMarketAllowedLoop_pure vData _ 0 vCount s () s2 hChk
    subst s2
    exact checkSubsetMarketsLoop_pure vData mcPtr vCount (i + 1) mcCount s r t run
  · simp only [hLt, ↓reduceDIte] at run
    cases run
    rfl
termination_by mcCount.toNat - i.toNat
decreasing_by
  have hL : i.toNat < mcCount.toNat := UInt64.lt_iff_toNat_lt.mp hLt
  rw [u64_add_toNat_noWrap (by have := mcCount.toNat_lt
                               change i.toNat + 1 < 2 ^ 64
                               omega)]
  change mcCount.toNat - (i.toNat + 1) < mcCount.toNat - i.toNat
  omega

private theorem checkAmmNoCustomFeedLoop_pure (mcData i mcCount : UInt64) :
    PureM (checkAmmNoCustomFeedLoop mcData i mcCount) := by
  intro s r t run
  rw [checkAmmNoCustomFeedLoop.eq_def] at run
  by_cases hLt : i < mcCount
  · simp only [hLt, ↓reduceDIte] at run
    iterate 3 (obtain ⟨_, _, hL, run⟩ := (bind_ok_iff ..).mp run
               cases hL)
    obtain ⟨_, run⟩ := step_require run
    exact checkAmmNoCustomFeedLoop_pure mcData (i + 1) mcCount s r t run
  · simp only [hLt, ↓reduceDIte] at run
    cases run
    rfl
termination_by mcCount.toNat - i.toNat
decreasing_by
  have hL : i.toNat < mcCount.toNat := UInt64.lt_iff_toNat_lt.mp hLt
  rw [u64_add_toNat_noWrap (by have := mcCount.toNat_lt
                               change i.toNat + 1 < 2 ^ 64
                               omega)]
  change mcCount.toNat - (i.toNat + 1) < mcCount.toNat - i.toNat
  omega

private theorem step_meta {s0 s t : SvmState} {stk dst : UInt64} {acc : AccountView}
    {w sg : UInt8} (hInv : StackDeferredInv s0 stk s)
    (hHi : dst.toNat + 16 ≤ STACK_MEM_HI.toNat)
    (run : CPI.writeMeta dst acc w sg s = .ok () t) : StackDeferredInv s0 stk t := by
  obtain ⟨hF, hSp, hCpi⟩ := writeMeta_stack (hInv.2.1 ▸ hInv.2.2.1) hHi run
  exact ⟨hInv.1.trans_same hF, hSp.trans hInv.2.1, hInv.2.2.1, hCpi.trans hInv.2.2.2⟩

private theorem step_info {s0 s t : SvmState} {stk dst : UInt64} {acc : AccountView}
    (hInv : StackDeferredInv s0 stk s) (hHi : dst.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (run : CPI.writeAccountInfo dst acc s = .ok () t) : StackDeferredInv s0 stk t := by
  obtain ⟨hF, hSp, hCpi⟩ := writeInfo_stack (hInv.2.1 ▸ hInv.2.2.1) hHi run
  exact ⟨hInv.1.trans_same hF, hSp.trans hInv.2.1, hInv.2.2.1, hCpi.trans hInv.2.2.2⟩

/-- Compiled `handleSetVaultMatcher` under `deferredCoreCpiHandler` modifies strictly stack memory
(zero writes to ANY account slot, even when `vaultPfl` is writable in `pvMetas`). -/
theorem setVaultMatcher_deferred_frame {input : Ptr} {s t : SvmState}
    (room : 336 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hHdl : s.cpiHandler = deferredCoreCpiHandler)
    (run : handleSetVaultMatcher input s = .ok () t) :
    MemStackOr s t (fun _ => False) := by
  haveI : ∀ v m vc i mc, SvmPeel.PureOp (checkSubsetMarketsLoop v m vc i mc) :=
    fun v m vc i mc => ⟨checkSubsetMarketsLoop_pure v m vc i mc⟩
  haveI : ∀ m i mc, SvmPeel.PureOp (checkAmmNoCustomFeedLoop m i mc) :=
    fun m i mc => ⟨checkAmmNoCustomFeedLoop_pure m i mc⟩
  haveI : ∀ p, SvmPeel.PureOp (pvPubkeyIsZero p) := fun p => ⟨fun s r t h => by
    unfold pvPubkeyIsZero at h
    svm_symexec h
    exact hpost⟩
  unfold handleSetVaultMatcher at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup]
  obtain ⟨_, u2, hSd, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rc, u3, hSys, hReq⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hRc0, rfl⟩ := (require_ok_iff ..).mp hReq
  have hRcEq : rc = 0 := beq_iff_eq.mp hRc0
  subst hRcEq
  have hBufHi : buf.toNat + (336 : UInt64).toNat ≤ STACK_MEM_HI.toNat := by
    have hSub := u64_sub_toNat_noWrap (a := s.stackSp) (b := 336) (by exact room)
    rw [hbuf]
    change (s.stackSp - 336).toNat + 336 ≤ _
    rw [hSub]
    change s.stackSp.toNat - 336 + 336 ≤ _
    omega
  have hInv : StackDeferredInv s s₂.stackSp s₂ :=
    ⟨by svm_frame_close, rfl, Nat.le_trans hstack.2 hi,
     by simp_all only [writeU8_cpiHandler, SymExec.withStackSp]⟩
  have hInv := step_meta hInv (add_hi1 hBufHi (off := 40) (w := 16) (by decide)) hwriteMeta
  have hInv := step_meta hInv (add_hi2 hBufHi (a := 40) (b := 16) (w := 16) (by decide)) hwriteMeta_1
  have hInv := step_meta hInv (add_hi2 hBufHi (a := 40) (b := 32) (w := 16) (by decide)) hwriteMeta_2
  have hInv := step_info hInv (add_hi1 hBufHi (off := 88) (w := 56) (by decide)) hwriteAccountInfo
  have hInv := step_info hInv (add_hi2 hBufHi (a := 88) (b := 56) (w := 56) (by decide))
    hwriteAccountInfo_1
  have hInv := step_info hInv (add_hi2 hBufHi (a := 88) (b := 112) (w := 56) (by decide))
    hwriteAccountInfo_2
  obtain ⟨hFIn, hSIn, hCIn⟩ := writeInst_stack (hInv.2.1 ▸ hInv.2.2.1)
    (by omega) hwriteInstruction
  obtain ⟨hFS, _, hCS⟩ := writeSeeds_stack (hSIn ▸ hInv.2.1 ▸ hInv.2.2.1)
    (add_hi1 hBufHi (off := 264) (w := 72) (by decide)) hSd
  obtain ⟨hMem, _, _⟩ := sysInvokeSignedC_deferred (hCS.trans (hCIn.trans hInv.2.2.2)) hSys
  exact ((hInv.1.trans_same hFIn).trans_same hFS).trans_same (fun x _ => congrFun hMem x)

/-- `depositTransferTail` under `deferredCoreCpiHandler` modifies strictly stack memory. -/
theorem depositTransferTail_deferred_frame {perc dex pfl dep depTok mint dv tok : AccountView}
    {amount : UInt64} {s t : SvmState} (room : 1264 ≤ s.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hHdl : s.cpiHandler = deferredCoreCpiHandler)
    (run : depositTransferTail perc dex pfl dep depTok mint dv tok amount s = .ok () t) :
    MemStackOr s t (fun _ => False) := by
  unfold depositTransferTail at run
  obtain ⟨accs7, sA, hAl, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, hABuf, hCur⟩ := stack_alloc_deferred (n := 56) ⟨fun _ _ => rfl, rfl, hi, hHdl⟩
    (by decide) (by change 56 ≤ s.stackSp.toNat
                    omega) hAl
  obtain ⟨_, hCur, run⟩ := stack_storeU64_bind hCur run (add_hi1 hABuf (by decide))
  obtain ⟨_, hCur, run⟩ := stack_storeU64_bind hCur run (add_hi1 hABuf (by decide))
  obtain ⟨_, hCur, run⟩ := stack_storeU64_bind hCur run (add_hi1 hABuf (by decide))
  obtain ⟨_, hCur, run⟩ := stack_storeU64_bind hCur run (add_hi1 hABuf (by decide))
  obtain ⟨_, hCur, run⟩ := stack_storeU64_bind hCur run (add_hi1 hABuf (by decide))
  obtain ⟨_, hCur, run⟩ := stack_storeU64_bind hCur run (add_hi1 hABuf (by decide))
  obtain ⟨u7, hCur, run⟩ := stack_storeU64_bind hCur run (add_hi1 hABuf (by decide))
  have hSp7 : 1208 ≤ u7.stackSp.toNat := by
    rw [hCur.2.1, u64_sub_toNat_noWrap (by change 56 ≤ s.stackSp.toNat
                                           omega)]
    change 1208 ≤ s.stackSp.toNat - 56
    omega
  exact hCur.1.trans_same
    (cpiVaultTransfer7_deferred_frame hSp7 (hCur.2.1 ▸ hCur.2.2.1) hCur.2.2.2 run).1

#print axioms setVaultMatcher_deferred_frame
#print axioms depositTransferTail_deferred_frame

end Percolator.Verify.TypedVaultLpVaultFrames

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpVaultFrames."
