import Percolator.Verify.TypedVaultLpTakeoverFrame
import Percolator.Verify.TypedVaultQueueNiWithdraw

/-!
Deterministic pre-CPI prefix `pvWithdrawPreCpi` for `PercolatorVault.handleWithdrawVault` (Op 3),
fixing Astra 6.3 Finding #2 (positive withdrawals excluded) cleanly (Issue #131).

By factoring `handleWithdrawVault = pvWithdrawPreCpi >>= hwCpi`, the exact concrete `(payout, uB2)`
is uniquely determined by the compiled Vault execution without universally quantifying over
arbitrary `hwCpi` tails (which previously forced `payout = 0`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpWithdrawPre

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerVaultWithdraw
open Percolator.Verify.TypedVaultDepositNoDilution
open Percolator.Verify.TypedVaultQueueNiSteps
open Percolator.Verify.TypedVaultQueueNiWithdrawAux

/-- Pre-CPI tail starting from `hwB1`: validates burn, computes `payout`, accrues receipt, updates
`vault.totalShares` and `pvApplyWithdrawReceipt`, and returns `(a, payout, mk, nm)` right before
`hwCpi`. -/
def pvWB1Pre (a : TypedVaultWithdrawExists.Accs) (ix : LeanSVM.ByteSlice)
    (curSlot cap mk nm : UInt64) :
    SolanaM (TypedVaultWithdrawExists.Accs × UInt64 × UInt64 × UInt64) := do
  let vData := AccountView.dataPtr a.vault
  let rData := AccountView.dataPtr a.receipt
  let burnSh ← loadU64 ix.ptr 1
  let curSh  ← loadU64 rData PvRecOff.shares
  let totSh  ← loadU64 vData PvOff.totalShares
  SolanaM.require (burnSh > 0 && burnSh <= curSh && curSh <= totSh &&
                   totSh - burnSh >= DEAD_PV_SHARES) PErr.insufficientFunds
  let livePayout ← if cap == 0 then pure 0 else Math.mulDiv64 burnSh cap totSh
  let delay ← loadU64 vData PvOff.withdrawDelaySlots
  let payout ← pvQueuedPayout rData delay burnSh livePayout curSlot
  accruePvReceipt rData curSlot
  storeU64 vData PvOff.totalShares (totSh - burnSh)
  pvApplyWithdrawReceipt a.receipt a.owner (curSh - burnSh) burnSh
  pure (a, payout, mk, nm)

/-- Pre-CPI navigation stage (lockup, pending decrement, fresh NAV, spot alignment) into `pvWB1Pre`. -/
def pvWNavPre (a : TypedVaultWithdrawExists.Accs) (n : UInt64) (ix : LeanSVM.ByteSlice)
    (curSlot : UInt64) :
    SolanaM (TypedVaultWithdrawExists.Accs × UInt64 × UInt64 × UInt64) := do
  let vData := AccountView.dataPtr a.vault
  let rData := AccountView.dataPtr a.receipt
  let unlockSlot ← checkedAdd64 (← loadU64 rData PvRecOff.lastDepositSlot)
    (← loadU64 vData PvOff.lockupSlots)
  SolanaM.require (curSlot >= unlockSlot) VErr.lockupActive
  let preIm ← loadU64 (AccountView.dataPtr a.vaultPfl) PflOff.totalIm
  SolanaM.require (preIm == 0 || curSlot > (← loadU64 rData PvRecOff.lastDepositSlot))
    VErr.lockupActive
  let earlyBurn ← loadU64 ix.ptr 1
  let earlyPend ← loadU64 rData PvRecOff.pendingWithdrawShares
  let pendDec := if earlyBurn >= earlyPend then earlyPend else earlyBurn
  let curPend ← loadU64 vData PvOff.totalPendingShares
  let newPend ← checkedSub64 curPend pendDec
  storeU64 vData PvOff.totalPendingShares newPend
  let nMkts ← pvDepositMktCount vData a.vaultPfl (n - 1)
  let mktStart ← if n > 11 then AccountView.nextCursor a.percProg else pure 0
  let mCtx ← stackAlloc 24
  storeU64 mCtx 0 mktStart
  storeU64 mCtx 8 (AccountView.keyPtr a.percProg)
  storeU64 mCtx 16 nMkts
  let loadedCount ← loadU64 mCtx 16
  SolanaM.require (preIm == 0 || loadedCount <= MAX_LEGS) Err.invalidInstructionData
  let nMkts := if preIm == 0 then n - 11 else loadedCount
  SolanaM.require (n >= 11 + nMkts) Err.notEnoughAccountKeys
  let (cap, _) ← loadFreshPvNav vData a.vaultPfl a.percProg mCtx curSlot
  pvCheckDepositSpotAligned vData a.vaultPfl a.percProg mCtx true
  pvWB1Pre a ix curSlot cap mktStart nMkts

/-- Deterministic pre-CPI prefix of `handleWithdrawVault` up to right before `if payout > 0`.
Returns `(accs, payout, mktStart, nMkts)` at the pre-CPI state `uB2`. -/
def pvWithdrawPreCpi (input : Ptr) :
    SolanaM (TypedVaultWithdrawExists.Accs × UInt64 × UInt64 × UInt64) := do
  let (n, vault, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (n >= 11 && ix.len >= 9) Err.invalidInstructionData
  let receipt      ← AccountView.nextCursor vault
  let owner        ← AccountView.nextCursor receipt
  let destTok      ← AccountView.nextCursor owner
  let dex          ← AccountView.nextCursor destTok
  let vaultPfl     ← AccountView.nextCursor dex
  let vaultAuthPda ← AccountView.nextCursor vaultPfl
  let mint         ← AccountView.nextCursor vaultAuthPda
  let dexVault     ← AccountView.nextCursor mint
  let tokProg      ← AccountView.nextCursor dexVault
  let percProg     ← AccountView.nextCursor tokProg
  PercolatorVault.requireNonDup vault
  PercolatorVault.requireNonDup receipt
  PercolatorVault.requireNonDup owner
  PercolatorVault.requireNonDup destTok
  PercolatorVault.requireNonDup dex
  PercolatorVault.requireNonDup vaultPfl
  PercolatorVault.requireNonDup vaultAuthPda
  PercolatorVault.requireNonDup mint
  PercolatorVault.requireNonDup dexVault
  PercolatorVault.requireNonDup tokProg
  PercolatorVault.requireNonDup percProg
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable receipt) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable owner) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr receipt) (AccountView.keyPtr owner)))
    PErr.aliasedAccounts
  checkPvVault vault progId
  let vData := AccountView.dataPtr vault
  SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (vData + PvOff.percProg)) VErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr dex) (vData + PvOff.dex)) PErr.dexMismatch
  checkSplTokenProg tokProg
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen receipt) == PvRecOff.size) Err.invalidAccountData
  let rData := AccountView.dataPtr receipt
  SolanaM.require ((← loadU32 rData PvRecOff.magic) == MAGIC_PVREC) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (rData + PvRecOff.vault) (AccountView.keyPtr vault)) VErr.vaultMismatch
  SolanaM.require (← pubkeyEq (rData + PvRecOff.owner) (AccountView.keyPtr owner)) PErr.ownerMismatch
  let curSlot ← PercolatorVault.getClockSlot
  pvWNavPre ⟨vault, receipt, owner, destTok, dex, vaultPfl, vaultAuthPda, mint, dexVault,
    tokProg, percProg⟩ n ix curSlot

/-- Exact factorization: `handleWithdrawVault = pvWithdrawPreCpi >>= hwCpi`. -/
theorem handleWithdrawVault_eq_preCpi_bind_hwCpi (input : Ptr) :
    handleWithdrawVault input = (do
      let (a, payout, mk, nm) ← pvWithdrawPreCpi input
      TypedVaultWithdrawExists.hwCpi a payout mk nm) := by
  unfold handleWithdrawVault pvWithdrawPreCpi pvWNavPre pvWB1Pre
    TypedVaultWithdrawExists.hwCpi TypedVaultWithdrawExists.hwGate
  simp only [bind_assoc, pure_bind, TypedLiqPhases.ite_bind_solana]

/-- Running `pvWithdrawPreCpi` followed by `hwCpi` executes compiled `handleWithdrawVault`. -/
theorem handleWithdrawVault_of_preCpi {input : Ptr} {s uB2 t : SvmState}
    {a : TypedVaultWithdrawExists.Accs} {payout mk nm : UInt64}
    (hPre : pvWithdrawPreCpi input s = .ok (a, payout, mk, nm) uB2)
    (hCpi : TypedVaultWithdrawExists.hwCpi a payout mk nm uB2 = .ok () t) :
    handleWithdrawVault input s = .ok () t := by
  rw [handleWithdrawVault_eq_preCpi_bind_hwCpi]
  exact (bind_ok_iff ..).mpr ⟨(a, payout, mk, nm), uB2, hPre, hCpi⟩

/-- Entry extraction from `pvWithdrawPreCpi`. -/
theorem pvWithdrawPreCpi_entry {input : Ptr} {s uB2 : SvmState}
    {res : TypedVaultWithdrawExists.Accs × UInt64 × UInt64 × UInt64}
    (run : pvWithdrawPreCpi input s = .ok res uB2) :
    ∃ (a : TypedVaultWithdrawExists.Accs) (entry : WithdrawEntry input s a)
      (slot : UInt64) (u : SvmState),
      PercolatorVault.getClockSlot s = .ok slot u ∧
      pvWNavPre a entry.count entry.slice slot u = .ok res uB2 := by
  unfold pvWithdrawPreCpi at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg]
  obtain ⟨slot, u, clock, tail⟩ := (bind_ok_iff ..).mp run
  let a : TypedVaultWithdrawExists.Accs :=
    ⟨vault, receipt, owner, destTok, dex, vaultPfl, vaultAuthPda, mint, dexVault, tokProg, percProg⟩
  refine ⟨a, {
    count := n, slice := ix, program := progId, parsed := hparse, enough := hreq,
    cursor0 := hcursor, cursor1 := hcursor_1, cursor2 := hcursor_2, cursor3 := hcursor_3,
    cursor4 := hcursor_4, cursor5 := hcursor_5, cursor6 := hcursor_6, cursor7 := hcursor_7,
    cursor8 := hcursor_8, cursor9 := hcursor_9, markers := ?_,
    vaultWritable := by assumption, receiptWritable := by assumption, ownerWritable := by assumption,
    vaultOwner := by assumption, vaultSize := by assumption, vaultMagic := by assumption,
    receiptOwner := by assumption, receiptSize := by assumption, receiptMagic := by assumption,
    receiptVault := by assumption }, slot, u, clock, tail⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals assumption

/-- Navigation + fresh-NAV + spot-alignment extraction from `pvWNavPre`. -/
theorem pvWNavPre_facts {a : TypedVaultWithdrawExists.Accs} {n slot : UInt64}
    {ix : LeanSVM.ByteSlice} {s uB2 : SvmState}
    {res : TypedVaultWithdrawExists.Accs × UInt64 × UInt64 × UInt64}
    (enough : 11 ≤ n.toNat) (bound : n.toNat ≤ 255)
    (room : 2296 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvWNavPre a n ix slot s = .ok res uB2) :
    ∃ (mkt ctx cap nav nm : UInt64) (u v aligned : SvmState),
      MemStackOr s u (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8) ∧
      MemStackOr s aligned (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8) ∧
      192 ≤ u.stackSp.toNat ∧ u.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      loadFreshPvNav a.vault.dataPtr a.vaultPfl a.percProg ctx slot 0 u = .ok (cap, nav) v ∧
      MathSpecs.StackStep s aligned 2296 ∧ aligned.cpiHandler = s.cpiHandler ∧
      pvWB1Pre a ix slot cap mkt nm aligned = .ok res uB2 := by
  unfold pvWNavPre at run
  svm_symexec +split run
  all_goals
    obtain ⟨⟨cap, nav⟩, v, navRun, tail⟩ := (bind_ok_iff ..).mp run
    obtain ⟨⟨⟩, aligned, spotRun, tail⟩ := (bind_ok_iff ..).mp tail
    have hLo := hstack.1
    have hHi := hstack.2
    have navEff := Percolator.Verify.TypedShareLedgerVault.vault_nav_stack
      (by omega) (by omega) navRun
    have navFrame := navEff.1
    have count : (v.readU64 (mCtx + 16)).toNat ≤ 255 := by
      have stored : v.readU64 (mCtx + 16) = nMkts := by svm_pres_close
      rw [stored]
      have hSub := u64_sub_toNat_noWrap (a := n) (b := 1) (by change 1 ≤ n.toNat
                                                              omega)
      exact Percolator.Verify.TypedShareLedgerVaultDeposit.deposit_count_bound
        (by rw [hSub]
            change n.toNat - 1 ≤ 255
            omega)
        (by rw [hSub]
            change 10 ≤ n.toNat - 1
            omega) hpvDepositMktCount
    have spotEff := Percolator.Verify.TypedShareLedgerVaultDeposit.deposit_spot_stack
      (by have := navEff.2.1
          omega) (by have := navEff.2.2
                     omega) count spotRun
    have hAlSt : MathSpecs.StackStep s aligned 2296 :=
      ⟨by have h1 := Nat.le_trans (Nat.sub_le_sub_right hLo 192) navEff.2.1
          have h2 := Nat.le_trans (Nat.sub_le_sub_right h1 2080) spotEff.2.1
          rwa [Nat.sub_sub, Nat.sub_sub] at h2,
       Nat.le_trans spotEff.2.2 (Nat.le_trans navEff.2.2 hHi)⟩
    have hAlCpi : aligned.cpiHandler = s.cpiHandler :=
      (Percolator.Verify.TypedVaultQueueNiWithdrawCfg.spotAligned_cpi
        (by have := navEff.2.1
            omega) spotRun).trans
        ((Percolator.Verify.TypedVaultQueueNiWithdrawCfg.loadFreshPvNav_cpi navRun).trans
          (by simp_all only [SymExec.withStackSp, writeU64_cpiHandler]))
    refine ⟨_, _, cap, nav, _, _, v, aligned, ?_, ?_, by omega, by omega,
      navRun, hAlSt, hAlCpi, tail⟩
    · svm_frame_close
    · have hNAl : MemStackOr _ aligned (fun _ => False) :=
        ((navEff.1.trans spotEff.1).to_memStackOr (by omega)).weaken (fun _ h => h.elim id id)
      exact ((show MemStackOr s _ (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8) by
        svm_frame_close).trans_union hNAl).weaken (fun _ h => h.elim id False.elim)

#print axioms handleWithdrawVault_eq_preCpi_bind_hwCpi
#print axioms handleWithdrawVault_of_preCpi
#print axioms pvWithdrawPreCpi_entry
#print axioms pvWNavPre_facts

end Percolator.Verify.TypedVaultLpWithdrawPre

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpWithdrawPre."
