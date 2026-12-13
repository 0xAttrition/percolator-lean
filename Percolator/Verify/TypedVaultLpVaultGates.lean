import Percolator.Verify.TypedVaultLpNavMath
import Percolator.Verify.TypedShareLedgerVaultTrace

/-!
Compiled `PercolatorVault` handler gates (Issue #131).

Extracts the exact on-chain invariants directly from compiled `handleSetVaultMatcher`,
`handleVaultTakeoverLiquidate`, and `handleWithdrawVault`, with zero assumed frame or
preservation predicates.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpVaultGates

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep
open Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Verify.TypedVaultLpNavMath
open Percolator.Verify.TypedShareLedgerVaultWithdraw
open Percolator.Verify.TypedShareLedgerVaultTakeover

/-- Compiled `PercolatorVault.handleSetVaultMatcher` enforces strict one-shot binding
(`vaultPfl.matcherCtx = 0`), vault signer authorization, and verified `OracleAmmMatcher` pinning. -/
theorem setVaultMatcher_compiled_one_shot_gates {input : Ptr} {s t : SvmState}
    (run : handleSetVaultMatcher input s = .ok () t) :
    ∃ (n : UInt64) (vault payer vaultPfl vaultAuthPda percProg mc : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧ 6 ≤ n.toNat ∧
      AccountView.nextCursor vault s = .ok payer s ∧
      AccountView.nextCursor payer s = .ok vaultPfl s ∧
      AccountView.nextCursor vaultPfl s = .ok vaultAuthPda s ∧
      AccountView.nextCursor vaultAuthPda s = .ok percProg s ∧
      AccountView.nextCursor percProg s = .ok mc s ∧
      s.readU8 (vault + ABI.accIsSignerOffset) ≠ 0 ∧
      s.readU32 (vault.dataPtr + PvOff.magic) = MAGIC_PVAULT ∧
      readPubkey s vaultPfl.keyPtr = readPubkey s (vault.dataPtr + PvOff.vaultPortfolio) ∧
      readPubkey s (AccountView.dataPtr vaultPfl + PflOff.matcherCtx) = Pubkey.zero ∧
      readPubkey s mc.ownerPtr = readPubkey s (vault.dataPtr + PvOff.allowedMatcherProg) ∧
      s.readU64 (mc + ABI.accDataLenOffset) = AmmOff.size ∧
      s.readU32 (mc.dataPtr + 0) = MAGIC_MRET ∧
      readPubkey s (mc.dataPtr + AmmOff.percolatorProg) = readPubkey s (vault.dataPtr + PvOff.percProg) ∧
      readPubkey s (mc.dataPtr + AmmOff.dex) = readPubkey s (vault.dataPtr + PvOff.dex) ∧
      readPubkey s (mc.dataPtr + AmmOff.lpPfl) = readPubkey s (vault.dataPtr + PvOff.vaultPortfolio) := by
  unfold handleSetVaultMatcher at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup]
  obtain ⟨isZ, sZ, hZ, run1⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hZTrue, run2⟩ := step_require run1
  subst hZTrue
  obtain ⟨rfl, hZero⟩ := pvPubkeyIsZero_true_eq hZ
  svm_symexec run2 using [checkPvVault, PercolatorVault.requireNonDup]
  refine ⟨n, vault, payer, vaultPfl, vaultAuthPda, percProg, mc, _, progId,
    hparse, UInt64.le_iff_toNat_le.mp hreq, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4,
    by assumption, by assumption, by assumption, hZero, by assumption, by assumption,
    by assumption, by assumption, by assumption, by assumption⟩

/-- Post-takeover IM entry cap extracted directly from the tail of `handleVaultTakeoverLiquidate`. -/
private theorem takeover_tail_im_cap {vault pfl : AccountView} {postFee preFee : UInt64}
    {s3 t : SvmState}
    (tail : (do
      if (← AccountView.isWritable vault) then
        let gained := if postFee > preFee then postFee - preFee else 0
        storeU64 vault.dataPtr PvOff.totalTakeoverCount
          (PercolatorVault.satAdd64 (← loadU64 vault.dataPtr PvOff.totalTakeoverCount) 1)
        storeU64 vault.dataPtr PvOff.totalTakeoverFees
          (PercolatorVault.satAdd64 (← loadU64 vault.dataPtr PvOff.totalTakeoverFees) gained)
      let postCap ← loadU64 pfl.dataPtr PflOff.capital
      let postLock ← loadU64 pfl.dataPtr PflOff.totalLockedMm
      let postIm ← loadU64 pfl.dataPtr PflOff.totalIm
      let postEq ← checkedAdd64 postCap postLock
      SolanaM.require (postIm <= postEq / 10) VErr.imCapExceeded) s3 = .ok () t) :
    (t.readU64 (pfl.dataPtr + PflOff.capital)).toNat +
      (t.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat < 2 ^ 64 ∧
    (t.readU64 (pfl.dataPtr + PflOff.totalIm)).toNat ≤
      ((t.readU64 (pfl.dataPtr + PflOff.capital)).toNat +
        (t.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat) / 10 := by
  have finish {s' : SvmState} (hTail : (do
      let postCap ← loadU64 pfl.dataPtr PflOff.capital
      let postLock ← loadU64 pfl.dataPtr PflOff.totalLockedMm
      let postIm ← loadU64 pfl.dataPtr PflOff.totalIm
      let postEq ← checkedAdd64 postCap postLock
      SolanaM.require (postIm <= postEq / 10) VErr.imCapExceeded) s' = .ok () t) :
      (t.readU64 (pfl.dataPtr + PflOff.capital)).toNat +
        (t.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat < 2 ^ 64 ∧
      (t.readU64 (pfl.dataPtr + PflOff.totalIm)).toNat ≤
        ((t.readU64 (pfl.dataPtr + PflOff.capital)).toNat +
          (t.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat) / 10 := by
    svm_symexec hTail
    subst hpost
    have hEq : (t.readU64 (pfl.dataPtr + PflOff.capital) +
        t.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat =
        (t.readU64 (pfl.dataPtr + PflOff.capital)).toNat +
          (t.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat := MathAuto.toNat_add_eq hadd
    have hDiv : ((t.readU64 (pfl.dataPtr + PflOff.capital) +
        t.readU64 (pfl.dataPtr + PflOff.totalLockedMm)) / 10).toNat =
        ((t.readU64 (pfl.dataPtr + PflOff.capital)).toNat +
          (t.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat) / 10 := by
      rw [UInt64.toNat_div, hEq]
      rfl
    have hLe := UInt64.le_iff_toNat_le.mp hreq
    rw [hDiv] at hLe
    exact ⟨hadd, hLe⟩
  obtain ⟨wr, sw, hWr, rest⟩ := (bind_ok_iff ..).mp tail
  have hWrSt : sw = s3 := by
    unfold AccountView.isWritable at hWr
    svm_symexec hWr
    exact hpost
  subst hWrSt
  cases wr
  · simp only [Bool.false_eq_true, ite_false] at rest
    exact finish rest
  · simp only [ite_true] at rest
    obtain ⟨_, s4, _, rest⟩ := (bind_ok_iff ..).mp rest
    obtain ⟨_, s5, _, rest⟩ := (bind_ok_iff ..).mp rest
    obtain ⟨_, s6, _, rest⟩ := (bind_ok_iff ..).mp rest
    obtain ⟨_, s7, _, rest⟩ := (bind_ok_iff ..).mp rest
    exact finish rest

/-- Compiled `PercolatorVault.handleVaultTakeoverLiquidate` enforces `ammCtx.paused = 1`
(excluding active AMM vaults), `ammCtx = vaultPfl.matcherCtx`, market allowlist membership,
`pvTakeoverSpotGap`, `pvCheckTakeoverFee`, and the post-takeover `≤ 10%` IM entry cap. -/
theorem takeoverLiquidate_compiled_gates {input : Ptr} {s t : SvmState}
    (room : 256 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : handleVaultTakeoverLiquidate input s = .ok () t) :
    ∃ (vault ammCtx mkt victim fee pfl feed : AccountView)
      (mid gap gapFee preFee preRaw postFee : UInt64) (sGap s1 s2 : SvmState),
      s.readU32 (vault.dataPtr + PvOff.magic) = MAGIC_PVAULT ∧
      readPubkey s pfl.keyPtr = readPubkey s (vault.dataPtr + PvOff.vaultPortfolio) ∧
      readPubkey s ammCtx.keyPtr = readPubkey s (pfl.dataPtr + PflOff.matcherCtx) ∧
      readPubkey s ammCtx.ownerPtr = readPubkey s (vault.dataPtr + PvOff.allowedMatcherProg) ∧
      s.readU64 (ammCtx + ABI.accDataLenOffset) = AmmOff.size ∧
      s.readU32 (ammCtx.dataPtr + 0) = MAGIC_MRET ∧
      s.readU8 (ammCtx.dataPtr + AmmOff.paused) = 1 ∧
      s.readU32 (mkt.dataPtr + MktOff.magic) = MAGIC_MARKET ∧
      readPubkey s (mkt.dataPtr + MktOff.dex) = readPubkey s (vault.dataPtr + PvOff.dex) ∧
      pvTakeoverSpotGap ammCtx.dataPtr mkt.dataPtr feed
        (s.readU64 (mkt.dataPtr + MktOff.marketId)) s = .ok gap sGap ∧
      pvCheckTakeoverFee fee victim.dataPtr mid gapFee preFee preRaw s1 = .ok postFee s2 ∧
      (t.readU64 (pfl.dataPtr + PflOff.capital)).toNat +
        (t.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat < 2 ^ 64 ∧
      (t.readU64 (pfl.dataPtr + PflOff.totalIm)).toNat ≤
        ((t.readU64 (pfl.dataPtr + PflOff.capital)).toNat +
          (t.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat) / 10 := by
  have phases := takeover_handler_execution_phases room hi run
  obtain ⟨vaultP, pflP, percP, feeP, victimP, trailP, accsP, qtyP, vkP, countP, midP, gapP,
    preFeeP, preRawP, bumpP, postFeeP, s0P, s1P, s2P, s3P, entry, _, _, _, _, _, _, feeRunP, _, tail⟩ :=
    phases
  have hIm := takeover_tail_im_cap tail
  haveI : ∀ d mid i, SvmPeel.PureOp (pvLegRawByMid d mid i) :=
    fun d mid i => ⟨Percolator.Verify.TypedVaultAmmRewards.pure_pvLegRawByMid d mid i⟩
  unfold handleVaultTakeoverLiquidate at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg]
  obtain ⟨gap, sGap, gapRun, _⟩ := (bind_ok_iff ..).mp run
  have hPflEq : pflP = vaultPfl := by
    have hp := entry.parsed.symm.trans hparse
    have hv : vaultP = vault := (Prod.mk.inj (Prod.mk.inj (SvmStep.ok.inj hp).1).2).1
    subst hv
    have c0 : entry.amm = ammCtx := (SvmStep.ok.inj (entry.cursor0.symm.trans hcursor)).1
    rw [← c0] at hcursor_1
    have c1 : entry.dex = dex := (SvmStep.ok.inj (entry.cursor1.symm.trans hcursor_1)).1
    rw [← c1] at hcursor_2
    have c2 : entry.market = mkt := (SvmStep.ok.inj (entry.cursor2.symm.trans hcursor_2)).1
    rw [← c2] at hcursor_3
    have c3 : victimP = victimPfl := (SvmStep.ok.inj (entry.cursor3.symm.trans hcursor_3)).1
    rw [← c3] at hcursor_4
    have c4 : feeP = vaultFeeTok := (SvmStep.ok.inj (entry.cursor4.symm.trans hcursor_4)).1
    rw [← c4] at hcursor_5
    have c5 : entry.mint = mint := (SvmStep.ok.inj (entry.cursor5.symm.trans hcursor_5)).1
    rw [← c5] at hcursor_6
    have c6 : entry.dexVault = dexVault := (SvmStep.ok.inj (entry.cursor6.symm.trans hcursor_6)).1
    rw [← c6] at hcursor_7
    have c7 : entry.token = tokProg := (SvmStep.ok.inj (entry.cursor7.symm.trans hcursor_7)).1
    rw [← c7] at hcursor_8
    exact (SvmStep.ok.inj (entry.cursor8.symm.trans hcursor_8)).1
  rw [hPflEq] at hIm
  exact ⟨vault, ammCtx, mkt, victimP, feeP, vaultPfl, feedAcc,
    midP, gap, gapP, preFeeP, preRawP, postFeeP, sGap, s1P, s2P,
    by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
    by assumption, by assumption, by assumption, gapRun, feeRunP, hIm.1, hIm.2⟩

/-- Active AMM vaults (`ammCtx.paused = 0`) can NEVER execute `handleVaultTakeoverLiquidate`. -/
theorem amm_vault_cannot_takeover {input : Ptr} {s t : SvmState}
    (room : 256 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNotPaused : ∀ ammCtx : AccountView,
      s.readU32 (ammCtx.dataPtr + 0) = MAGIC_MRET →
      s.readU8 (ammCtx.dataPtr + AmmOff.paused) = 0)
    (run : handleVaultTakeoverLiquidate input s = .ok () t) : False := by
  obtain ⟨_, ammCtx, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, hMag, hPaused, _⟩ := takeoverLiquidate_compiled_gates room hi run
  have hZero := hNotPaused ammCtx hMag
  rw [hZero] at hPaused
  exact (by decide : (0 : UInt8) ≠ 1) hPaused

/-- Compiled `hwB1` extracts exact burn bounds, pro-rata payout cap, and non-dilution of remaining
LPs' realized NAV per share, together with the `hwCpi` tail containing `pvRequireExitGate`. -/
theorem withdraw_b1_prorata_and_nondilution
    {a : TypedVaultWithdrawExists.Accs} {ix : LeanSVM.ByteSlice} {curSlot cap mk nm : UInt64}
    {s t : SvmState} (room : 8 ≤ s.stackSp.toNat)
    (run : TypedVaultWithdrawExists.hwB1 a ix curSlot cap mk nm s = .ok () t) :
    let burnSh := s.readU64 (ix.ptr + 1)
    let curSh := s.readU64 (a.receipt.dataPtr + PvRecOff.shares)
    let totSh := s.readU64 (a.vault.dataPtr + PvOff.totalShares)
    0 < burnSh.toNat ∧ burnSh.toNat ≤ curSh.toNat ∧ curSh.toNat ≤ totSh.toNat ∧
    DEAD_PV_SHARES.toNat ≤ totSh.toNat - burnSh.toNat ∧
    ∃ (payout : UInt64) (u : SvmState),
      payout.toNat * totSh.toNat ≤ burnSh.toNat * cap.toNat ∧
      payout.toNat ≤ cap.toNat ∧
      NavPerShareNonDecreasing cap.toNat (cap.toNat - payout.toNat) totSh.toNat
        (totSh.toNat - burnSh.toNat) ∧
      TypedVaultWithdrawExists.hwCpi a payout mk nm u = .ok () t := by
  unfold TypedVaultWithdrawExists.hwB1 at run
  svm_symexec run
  obtain ⟨⟨⟨hPos, hLeCur⟩, hLeTot⟩, hDead⟩ := hreq
  have hBurnLeTot : s.readU64 (ix.ptr + 1) ≤ s.readU64 (a.vault.dataPtr + PvOff.totalShares) :=
    UInt64.le_trans hLeCur hLeTot
  have hSubNat : (s.readU64 (a.vault.dataPtr + PvOff.totalShares) -
      s.readU64 (ix.ptr + 1)).toNat =
      (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat -
        (s.readU64 (ix.ptr + 1)).toNat := UInt64.toNat_sub_of_le _ _ hBurnLeTot
  have hLive : ∃ (livePayout : UInt64) (sLive : SvmState),
      livePayout.toNat * (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat ≤
        (s.readU64 (ix.ptr + 1)).toNat * cap.toNat ∧
      TypedVaultWithdrawExists.hwB1b a curSlot (s.readU64 (ix.ptr + 1))
        (s.readU64 (a.receipt.dataPtr + PvRecOff.shares))
        (s.readU64 (a.vault.dataPtr + PvOff.totalShares)) livePayout mk nm sLive = .ok () t := by
    by_cases hC0 : cap = 0
    · simp only [hC0, beq_self_eq_true, ↓reduceIte] at run
      obtain ⟨lp, sL, hp, tail⟩ := (bind_ok_iff ..).mp run
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hp
      exact ⟨0, sL, by simp, tail⟩
    · have hCb : (cap == 0) = false := beq_eq_false_iff_ne.mpr hC0
      simp only [hCb, Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨lp, sL, hm, tail⟩ := (bind_ok_iff ..).mp run
      have hDiv := (MathAuto.mulDiv64_lift room hm).2.1
      exact ⟨lp, sL, hDiv ▸ Nat.div_mul_le_self _ _, tail⟩
  obtain ⟨livePayout, sLive, hLiveMul, run⟩ := hLive
  unfold TypedVaultWithdrawExists.hwB1b TypedVaultWithdrawExists.hwB2 at run
  obtain ⟨delay, sDel, _, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨payout, sPay, hPayRun, run⟩ := (bind_ok_iff ..).mp run
  have hPayLeLive := queued_payout_le_live hPayRun
  obtain ⟨_, sAcc, _, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, sTot, _, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, u, _, cpiRun⟩ := (bind_ok_iff ..).mp run
  have hTotPos : 0 < (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat := by
    have := UInt64.lt_iff_toNat_lt.mp hPos
    have := UInt64.le_iff_toNat_le.mp hBurnLeTot
    omega
  have hProRata : payout.toNat * (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat ≤
      (s.readU64 (ix.ptr + 1)).toNat * cap.toNat :=
    Nat.le_trans (Nat.mul_le_mul_right _ hPayLeLive) hLiveMul
  have hPayLeCap : payout.toNat ≤ cap.toNat := by
    have hMul : payout.toNat * (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat ≤
        cap.toNat * (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat := by
      calc payout.toNat * (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat
          ≤ (s.readU64 (ix.ptr + 1)).toNat * cap.toNat := hProRata
        _ ≤ (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat * cap.toNat :=
            Nat.mul_le_mul_right cap.toNat (UInt64.le_iff_toNat_le.mp hBurnLeTot)
        _ = cap.toNat * (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat :=
            Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hMul hTotPos
  refine ⟨UInt64.lt_iff_toNat_lt.mp hPos, UInt64.le_iff_toNat_le.mp hLeCur,
    UInt64.le_iff_toNat_le.mp hLeTot, hSubNat ▸ UInt64.le_iff_toNat_le.mp hDead,
    payout, u, hProRata, hPayLeCap,
    navPerShare_nonDecreasing_of_withdraw (UInt64.le_iff_toNat_le.mp hBurnLeTot) hPayLeCap hProRata,
    cpiRun⟩

#print axioms setVaultMatcher_compiled_one_shot_gates
#print axioms takeoverLiquidate_compiled_gates
#print axioms amm_vault_cannot_takeover
#print axioms withdraw_b1_prorata_and_nondilution

end Percolator.Verify.TypedVaultLpVaultGates

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpVaultGates."
