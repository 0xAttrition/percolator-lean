import Percolator.Verify.TypedSameSlotPoolVaultWdHelper

/-!
B1 (delay/queue gate), B2 (receipt burn/close), and default-CPI rejection lemmas
for `PercolatorVault` Op 3 (`WithdrawVault`) in Issue #138.
-/

namespace Percolator.Verify.TypedSameSlotPoolVaultWdSteps

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault Percolator.Verify.TypedShareLedgerVaultOps
open Percolator.Verify.TypedShareLedgerVaultWithdraw
open Percolator.Verify.TypedShareLedgerVaultWithdrawCommit
open Percolator.Verify.TypedSameSlotPoolVaultDepCfg

private theorem wd_mul_cfg {a b d q : UInt64} {s t : SvmState}
    (run : Math.mulDiv64 a b d s = .ok q t) : DepCfg s t := by
  rcases MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ run with rfl | rfl
  all_goals exact ⟨rfl, rfl⟩

theorem wd_b1_extra {a : Percolator.Verify.TypedVaultWithdrawExists.Accs}
    {ix : LeanSVM.ByteSlice} {slot cap mk nm : UInt64} {s t : SvmState}
    (vspan : SpanValid a.vault.dataPtr PvOff.size)
    (rspan : SpanValid a.receipt.dataPtr PvRecOff.size)
    (disjoint : spansDisjoint a.vault.dataPtr PvOff.size a.receipt.dataPtr PvRecOff.size)
    (room : 32 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : Percolator.Verify.TypedVaultWithdrawExists.hwB1 a ix slot cap mk nm s = .ok () t) :
    ∃ (payout : UInt64) (u : SvmState),
      MemStackOr s u (fun x => inSpan (a.vault.dataPtr + PvOff.totalShares) 8 x ∨
        inSpan (a.receipt.dataPtr + PvRecOff.cumShareSlots) 16 x) ∧
      MathSpecs.StackStep s u 16 ∧
      s.readU64 (ix.ptr + 1) ≤ s.readU64 (a.receipt.dataPtr + PvRecOff.shares) ∧
      s.readU64 (ix.ptr + 1) ≤ s.readU64 (a.vault.dataPtr + PvOff.totalShares) ∧
      u.readU64 (a.vault.dataPtr + PvOff.totalShares) =
        s.readU64 (a.vault.dataPtr + PvOff.totalShares) - s.readU64 (ix.ptr + 1) ∧
      (0 < (s.readU64 (a.vault.dataPtr + PvOff.withdrawDelaySlots)).toNat →
        s.readU64 (ix.ptr + 1) ≤ s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) ∧
        s.readU64 (a.receipt.dataPtr + PvRecOff.withdrawUnlockSlot) ≤ slot) ∧
      Percolator.Verify.TypedVaultWithdrawExists.hwB2 a (s.readU64 (ix.ptr + 1))
        (s.readU64 (a.receipt.dataPtr + PvRecOff.shares)) payout mk nm u = .ok () t ∧
      DepCfg s u := by
  unfold Percolator.Verify.TypedVaultWithdrawExists.hwB1
    Percolator.Verify.TypedVaultWithdrawExists.hwB1b pvQueuedPayout pvExitCapLimit
    accruePvReceipt at run
  svm_symexec +split run
  all_goals
    refine ⟨_, _, by svm_frame_close, ?_, hreq.1.1.2, UInt64.le_trans hreq.1.1.2 hreq.1.2,
      by svm_pres_close, ?_, run, ?_⟩
    · first | exact hstack.mono (by decide) | exact MathSpecs.StackStep.refl _ _
    · intro hpos
      first
      | exact ⟨hreq_2, hreq_3⟩
      | (have h1 := hreq_2
         have h2 := hreq_3
         have hp : s₁.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) =
             s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) := by svm_pres_close
         have hu : s₁.readU64 (a.receipt.dataPtr + PvRecOff.withdrawUnlockSlot) =
             s.readU64 (a.receipt.dataPtr + PvRecOff.withdrawUnlockSlot) := by svm_pres_close
         rw [hp] at h1
         rw [hu] at h2
         exact ⟨h1, h2⟩)
      | (have hle := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hc_1)
         change (s.readU64 (a.vault.dataPtr + PvOff.withdrawDelaySlots)).toNat ≤ 0 at hle
         omega)
      | (have hle := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hc_1)
         have hd : s₁.readU64 (a.vault.dataPtr + PvOff.withdrawDelaySlots) =
             s.readU64 (a.vault.dataPtr + PvOff.withdrawDelaySlots) := by svm_pres_close
         rw [hd] at hle
         change (s.readU64 (a.vault.dataPtr + PvOff.withdrawDelaySlots)).toNat ≤ 0 at hle
         omega)
    · try have c1 := wd_mul_cfg hmulDiv
      try have c2 := wd_mul_cfg hmulDiv_3
      simp_all only [DepCfg, writeU64_cpiHandler, dep_write64_linked, and_self]

private theorem wd_receipt_frame {receipt owner : AccountView} {remaining burn : UInt64}
    {s t : SvmState} (rspan : SpanValid receipt 240) (ospan : SpanValid owner 88)
    (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvApplyWithdrawReceipt receipt owner remaining burn s = .ok () t) :
    MemStackOr s t (fun x => inSpan receipt.dataPtr PvRecOff.size x ∨
      inSpan (receipt + ABI.accLamportsOffset) 8 x ∨ inSpan (owner + ABI.accLamportsOffset) 8 x) := by
  have data : SpanValid receipt.dataPtr PvRecOff.size := rspan.subspan (by decide)
  by_cases nonzero : remaining ≠ 0
  · exact (vault_apply_partial_effect data room hi nonzero run).1.weaken
      (fun _ hit => Or.inl (data.inSpan_sub (by decide) hit))
  · have zero : remaining = 0 := Classical.not_not.mp nonzero
    subst remaining
    unfold pvApplyWithdrawReceipt at run
    simp only [beq_self_eq_true, ↓reduceIte] at run
    obtain ⟨_, z, zeroRun, run⟩ := (bind_ok_iff ..).mp run
    have effect := LeanSVM.CPI.zeroWords_exact receipt.dataPtr 0 (PvRecOff.size >>> 3) s z (by
      have bound := data.2
      change receipt.dataPtr.toNat + 0 + 19 * 8 < 2 ^ 64
      change receipt.dataPtr.toNat + 152 < 2 ^ 64 at bound
      omega) zeroRun
    have zeroFrame : MemStackOr s z (inSpan receipt.dataPtr PvRecOff.size) := fun x out =>
      effect.2.2 x (by
        have avoids : ¬ inSpan receipt.dataPtr PvRecOff.size x := fun hit => out (Or.inr hit)
        change ¬ (receipt.dataPtr.toNat ≤ x.toNat ∧ x.toNat < receipt.dataPtr.toNat + 152) at avoids
        change x.toNat < receipt.dataPtr.toNat + 0 ∨ receipt.dataPtr.toNat + 0 + 19 * 8 ≤ x.toNat
        omega)
    have hlow : STACK_MEM_HI.toNat ≤ receipt.dataPtr.toNat := Nat.le_trans rspan.1 (by
      have := rspan.2
      change receipt.toNat ≤ receipt.dataPtr.toNat
      change receipt.toNat + 240 < 2 ^ 64 at this
      rw [AccountView.dataPtr, u64_add_toNat_noWrap (by change receipt.toNat + 88 < 2 ^ 64
                                                        omega)]
      omega)
    svm_symexec run
    have tailFrame : MemStackOr z t (fun x => inSpan receipt.dataPtr PvRecOff.size x ∨
        inSpan (receipt + ABI.accLamportsOffset) 8 x ∨
        inSpan (owner + ABI.accLamportsOffset) 8 x) := by svm_frame_close
    exact (zeroFrame.weaken (fun _ => Or.inl)).trans_same tailFrame

theorem wd_b2_extra {a : Percolator.Verify.TypedVaultWithdrawExists.Accs}
    {current burn payout mk nm : UInt64} {s t : SvmState}
    (rspan : SpanValid a.receipt 240) (ospan : SpanValid a.owner 88)
    (disjoint : spansDisjoint a.receipt 240 a.owner 88)
    (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (covered : burn ≤ current)
    (run : Percolator.Verify.TypedVaultWithdrawExists.hwB2 a burn current payout mk nm s =
      .ok () t) :
    ∃ u : SvmState,
      MemStackOr s u (fun x => inSpan a.receipt.dataPtr PvRecOff.size x ∨
        inSpan (a.receipt + ABI.accLamportsOffset) 8 x ∨
        inSpan (a.owner + ABI.accLamportsOffset) 8 x) ∧
      MathSpecs.StackStep s u 8 ∧
      (current = burn → u.readU32 (a.receipt.dataPtr + PvRecOff.magic) = MAGIC_CLOSED) ∧
      (current ≠ burn →
        (u.readU64 (a.receipt.dataPtr + PvRecOff.shares)).toNat = current.toNat - burn.toNat ∧
        (u.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares)).toNat =
          (s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares)).toNat - burn.toNat ∧
        u.readU32 (a.receipt.dataPtr + PvRecOff.magic) =
          s.readU32 (a.receipt.dataPtr + PvRecOff.magic) ∧
        readPubkey u (a.receipt.dataPtr + PvRecOff.vault) =
          readPubkey s (a.receipt.dataPtr + PvRecOff.vault) ∧
        readPubkey u (a.receipt.dataPtr + PvRecOff.owner) =
          readPubkey s (a.receipt.dataPtr + PvRecOff.owner)) ∧
      DepCfg s u ∧
      Percolator.Verify.TypedVaultWithdrawExists.hwCpi a payout mk nm u = .ok () t := by
  unfold Percolator.Verify.TypedVaultWithdrawExists.hwB2 at run
  obtain ⟨_, u, hApp, hcpi⟩ := (bind_ok_iff ..).mp run
  have hpl := Percolator.Verify.TypedVaultWithdrawExists.app_pl a.receipt a.owner
    (current - burn) burn s () u room hApp
  have hCfg : DepCfg s u := by
    obtain ⟨_, _, heq⟩ := hpl.1
    rw [heq]
    exact ⟨rfl, rfl⟩
  have hfr := wd_receipt_frame rspan ospan room hi hApp
  refine ⟨u, hfr, hpl.2, ?_, ?_, hCfg, hcpi⟩
  · intro heq
    rw [heq, UInt64.sub_self] at hApp
    exact (vault_apply_full_effect rspan ospan disjoint hApp).2.1
  · intro hne
    have hsub := u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp covered)
    have hrem : current - burn ≠ 0 := by
      intro hz
      have h0 : (current - burn).toNat = 0 := congrArg UInt64.toNat hz
      rw [hsub] at h0
      apply hne
      apply UInt64.toNat_inj.mp
      have hle := UInt64.le_iff_toNat_le.mp covered
      omega
    have hdata : SpanValid a.receipt.dataPtr PvRecOff.size := rspan.subspan (by decide)
    obtain ⟨hpfr, hsh, hpd⟩ := vault_apply_partial_effect hdata room hi hrem hApp
    have hfit := hdata.field_noWrap (by decide :
      PvRecOff.shares.toNat + (64 : UInt64).toNat ≤ PvRecOff.size.toNat)
    refine ⟨by rw [hsh, hsub], hpd, ?_, hpfr.readPubkey_outside hdata (by decide) (fun x hx hw => by
      have hv := hdata.field_noWrap (by decide : PvRecOff.vault.toNat + 32 ≤ PvRecOff.size.toNat)
      unfold inSpan at hx hw
      rw [hfit.1] at hw
      rw [hv.1] at hx
      change _ + 8 ≤ _ ∧ _ < _ + 8 + 32 at hx
      change _ + 72 ≤ _ ∧ _ < _ + 72 + 64 at hw
      omega), hpfr.readPubkey_outside hdata (by decide) (fun x hx hw => by
      have ho := hdata.field_noWrap (by decide : PvRecOff.owner.toNat + 32 ≤ PvRecOff.size.toNat)
      unfold inSpan at hx hw
      rw [hfit.1] at hw
      rw [ho.1] at hx
      change _ + 40 ≤ _ ∧ _ < _ + 40 + 32 at hx
      change _ + 72 ≤ _ ∧ _ < _ + 72 + 64 at hw
      omega)⟩
    exact hpfr.readU32_outside hdata (by decide) (fun x hx hw => by
      have hm := hdata.field_noWrap (by decide : PvRecOff.magic.toNat + 4 ≤ PvRecOff.size.toNat)
      unfold inSpan at hx hw
      rw [hfit.1] at hw
      rw [hm.1] at hx
      change _ + 0 ≤ _ ∧ _ < _ + 0 + 4 at hx
      change _ + 72 ≤ _ ∧ _ < _ + 72 + 64 at hw
      omega)

theorem wd_default_rejects_pfl {mem : Ptr → UInt8} {inv : CpiInvocation}
    {dex pfl : CpiAccountInfo} {rest : List CpiAccountInfo}
    (length : inv.dataLen = 9) (opcode : mem inv.dataPtr = IxOp.withdrawCollateral)
    (infos : inv.infos = dex :: pfl :: rest) (pflSize : pfl.dataLen ≠ 165) :
    defaultCpiHandler mem inv = (1, mem) := by
  unfold defaultCpiHandler
  extract_lets w0 w1 w2 w3 isSystem isSplTokenV1 validTokSize validMintSize execSplTransfer
    opSys amtSys newTxAlloc opSpl amtSpl decSpl authType newOpt lenOk
  cases isSystem
  · simp -zeta only [Bool.false_eq_true, ite_false]
    cases isSplTokenV1
    · rfl
    · simp -zeta [opSpl, opcode, IxOp.withdrawCollateral, length, infos]
      split
      · rename_i src dst auth tail heq
        cases heq
        simp [validTokSize, pflSize]
      · rfl
  · simp -zeta only [ite_true, length, UInt64.reduceLT, ite_false]
    repeat' split
    all_goals rfl

end Percolator.Verify.TypedSameSlotPoolVaultWdSteps

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolVaultWdSteps."

#print axioms Percolator.Verify.TypedSameSlotPoolVaultWdSteps.wd_b1_extra
#print axioms Percolator.Verify.TypedSameSlotPoolVaultWdSteps.wd_b2_extra
#print axioms Percolator.Verify.TypedSameSlotPoolVaultWdSteps.wd_default_rejects_pfl
