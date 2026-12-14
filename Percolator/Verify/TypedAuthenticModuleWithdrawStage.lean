import Percolator.Verify.TypedAuthenticModuleDeposit

/-!
Staged decomposition of `InsuranceModule.handleWithdrawK` into CPI-free stages,
table readbacks, and `cpiWithdrawInsurance`.
-/
namespace Percolator.Verify.TypedAuthenticModuleWithdrawStage

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.InsuranceModule Percolator.Verify.TypedAuthenticCorePoolFrame
open Percolator.Verify.TypedAuthenticModuleCpiCalls Percolator.Verify.TypedAuthenticModuleLayout
open Percolator.Verify.TypedGovernanceSpecs Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedModuleMathAndIns Percolator.Verify.TypedShareLedgerIns

def wdPreWrites (kind : UInt8) (input : Ptr) :
    SolanaM (InsLiquidityAccounts × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) := do
  let (n, pool, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 10 && ix.len >= 9) Err.invalidInstructionData
  let receipt ← AccountView.nextCursor pool
  let owner ← AccountView.nextCursor receipt
  let dex ← AccountView.nextCursor owner
  let mkt ← AccountView.nextCursor dex
  let destTok ← AccountView.nextCursor mkt
  let mint ← AccountView.nextCursor destTok
  let vaultPda ← AccountView.nextCursor mint
  let tokProg ← AccountView.nextCursor vaultPda
  let percProg ← AccountView.nextCursor tokProg
  InsuranceModule.requireNonDup pool
  InsuranceModule.requireNonDup receipt
  InsuranceModule.requireNonDup owner
  InsuranceModule.requireNonDup dex
  InsuranceModule.requireNonDup mkt
  InsuranceModule.requireNonDup destTok
  InsuranceModule.requireNonDup mint
  InsuranceModule.requireNonDup vaultPda
  InsuranceModule.requireNonDup tokProg
  InsuranceModule.requireNonDup percProg
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable receipt) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  checkInsPool pool progId
  let pData := AccountView.dataPtr pool
  SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (pData + InsPoolOff.percolatorProg)) IErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr dex) (pData + InsPoolOff.dex)) IErr.dexMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mkt) (pData + InsPoolOff.market)) IErr.mktMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mint) (pData + InsPoolOff.quoteMint)) IErr.mintMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen receipt) == InsRecOff.size) Err.invalidAccountData
  let rData := AccountView.dataPtr receipt
  SolanaM.require ((← loadU32 rData InsRecOff.magic) == MAGIC_INS_RECPT) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (rData + InsRecOff.pool) (AccountView.keyPtr pool)) IErr.poolMismatch
  SolanaM.require (← pubkeyEq (rData + InsRecOff.owner) (AccountView.keyPtr owner)) PErr.ownerMismatch
  let burnShares ← loadU64 ix.ptr 1
  let minPayout ← if ix.len == 17 then loadU64 ix.ptr 9 else pure 0
  SolanaM.require (burnShares > 0) PErr.invalidParams
  let curSh ← loadU64 rData InsRecOff.shares
  let totSh ← loadU64 pData InsPoolOff.totalShares
  SolanaM.require (curSh <= totSh) PErr.nonzeroState
  SolanaM.require (burnShares <= curSh) PErr.insufficientFunds
  SolanaM.require (totSh > 0) PErr.nonzeroState
  let cd ← loadU64 pData InsPoolOff.cooldownSlots
  if cd > 0 then
    let curSlot ← InsuranceModule.getClockSlot
    let depSlot ← loadU64 rData InsRecOff.lastDepositSlot
    let unlockSlot ← checkedAdd64 depSlot cd
    SolanaM.require (curSlot >= unlockSlot) IErr.cooldownActive
  let delay ← loadU64 pData InsPoolOff.withdrawDelaySlots
  let capLimit ← exitCapLimit rData delay burnShares
  let ins ←
    if (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) &&
       (← AccountView.dataLen mkt) >= MktOff.size &&
       (← loadU32 (AccountView.dataPtr mkt) MktOff.magic) == MAGIC_MARKET &&
       (← loadU64 (AccountView.dataPtr mkt) MktOff.marketId) ==
         (← loadU64 pData InsPoolOff.marketId) then
      loadU64 (AccountView.dataPtr mkt) (poolCashOff kind)
    else pure 0
  let livePayout ← Math.mulDiv64 burnShares ins totSh
  let payout := if livePayout <= capLimit then livePayout else capLimit
  SolanaM.require (payout >= minPayout) IErr.minPayoutNotMet
  pure (⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId⟩,
    burnShares, curSh, totSh, delay, capLimit, ins, payout, totSh - burnShares)

theorem cpiFree_wdPreWrites (kind : UInt8) (input : Ptr) : CpiHandlerFree (wdPreWrites kind input) := by
  unfold wdPreWrites
  cpi_free

def wdBurnWrites (a : InsLiquidityAccounts) (burnShares curSh totSh delay capLimit : UInt64) : SolanaM Unit := do
  let pData := AccountView.dataPtr a.pool
  let rData := AccountView.dataPtr a.receipt
  let newRecSh := curSh - burnShares
  let newTotSh := totSh - burnShares
  storeU64 rData InsRecOff.shares newRecSh
  let oldMin ← loadU64 rData InsRecOff.minShares
  let newMin := if newRecSh == 0 then 0 else if oldMin <= newRecSh then oldMin else newRecSh
  storeU64 rData InsRecOff.minShares newMin
  storeU64 pData InsPoolOff.totalShares newTotSh
  commitExitQueue rData delay burnShares capLimit

theorem cpiFree_wdBurnWrites (a : InsLiquidityAccounts) (b c t d k : UInt64) :
    CpiHandlerFree (wdBurnWrites a b c t d k) := by
  unfold wdBurnWrites
  cpi_free

def wdCpiPrep (a : InsLiquidityAccounts) : SolanaM (Ptr × UInt8) := do
  SolanaM.require (← AccountView.isWritable a.dex) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable a.market) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable a.token) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable a.vault) Err.invalidAccountData
  LeanSVM.Token2022.checkTokenOr2022ProgWithErr a.tokenProgram PErr.invalidTokenProg
  let accs7 ← stackAlloc 56
  storeU64 accs7 0 a.dex
  storeU64 accs7 8 a.market
  storeU64 accs7 16 a.pool
  storeU64 accs7 24 a.token
  storeU64 accs7 32 a.mint
  storeU64 accs7 40 a.vault
  storeU64 accs7 48 a.tokenProgram
  let bump ← loadU8 (AccountView.dataPtr a.pool) InsPoolOff.bump
  pure (accs7, bump)

theorem cpiFree_wdCpiPrep (a : InsLiquidityAccounts) : CpiHandlerFree (wdCpiPrep a) := by
  unfold wdCpiPrep
  cpi_free

private theorem ite_bind {α β : Type} (c : Prop) [Decidable c] (a b : SolanaM α) (f : α → SolanaM β) :
    ((if c then a else b) >>= f) = (if c then a >>= f else b >>= f) := by
  split
  · rfl
  · rfl

theorem handleWithdrawK_eq_stages (kind : UInt8) (input : Ptr) :
    handleWithdrawK kind input =
      (wdPreWrites kind input >>= fun r =>
        wdBurnWrites r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1 >>= fun _ =>
        (if r.2.2.2.2.2.2.2.1 > 0 then
          wdCpiPrep r.1 >>= fun p =>
            cpiWithdrawInsurance r.1.core p.1 r.2.2.2.2.2.2.2.1 (AccountView.keyPtr r.1.market)
              (AccountView.dataPtr r.1.pool + InsPoolOff.cooldownSlots)
              (AccountView.dataPtr r.1.pool + InsPoolOff.withdrawDelaySlots) p.2
              (poolWithdrawOp kind) (poolTag kind)
        else pure ()) >>= fun _ =>
        log64 EVT_INS_WITHDRAW r.2.1 r.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2 r.2.2.2.2.2.2.1) := by
  simp only [handleWithdrawK, wdPreWrites, wdBurnWrites, wdCpiPrep, bind_assoc, pure_bind, ite_bind]

private theorem insClockStep {β : Type} {f : UInt64 → SolanaM β} {r : β} {s u : SvmState}
    (hr : 41 ≤ s.stackSp.toNat) (h : (InsuranceModule.getClockSlot >>= f) s = .ok r u) :
    ∃ w, StackStep s w 40 ∧ SymExec.SymFrame (fun _ => False) s w ∧ f s.slot w = .ok r u := by
  have h' : (LeanSVM.getClockSlot >>= f) s = .ok r u := by
    obtain ⟨v, w, hc, ht⟩ := (bind_ok_iff ..).mp h
    refine (bind_ok_iff ..).mpr ⟨v, w, ?_, ht⟩
    unfold InsuranceModule.getClockSlot at hc
    unfold LeanSVM.getClockSlot LeanSVM.getClock
    simpa only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] using hc
  obtain ⟨w, _, fr, st, tail⟩ := AgaveAuto.step_getClockSlot hr h'
  exact ⟨w, st, fr, tail⟩

private theorem wdAfterCd_facts {kind : UInt8} {a0 a : InsLiquidityAccounts}
    {minPay b0 c0 t0 b c t d k ins pay nt : UInt64} {sCd pre : SvmState} (hRoom : StackRoom sCd 80)
    (hRun : (do
      let pData := AccountView.dataPtr a0.pool
      let rData := AccountView.dataPtr a0.receipt
      let delay ← loadU64 pData InsPoolOff.withdrawDelaySlots
      let capLimit ← exitCapLimit rData delay b0
      let ins0 ←
        if (← pubkeyEq (AccountView.ownerPtr a0.market) (AccountView.keyPtr a0.core)) &&
           (← AccountView.dataLen a0.market) >= MktOff.size &&
           (← loadU32 (AccountView.dataPtr a0.market) MktOff.magic) == MAGIC_MARKET &&
           (← loadU64 (AccountView.dataPtr a0.market) MktOff.marketId) ==
             (← loadU64 pData InsPoolOff.marketId) then
          loadU64 (AccountView.dataPtr a0.market) (poolCashOff kind)
        else pure 0
      let livePayout ← Math.mulDiv64 b0 ins0 t0
      let payout := if livePayout <= capLimit then livePayout else capLimit
      SolanaM.require (payout >= minPay) IErr.minPayoutNotMet
      pure (a0, b0, c0, t0, delay, capLimit, ins0, payout, t0 - b0)) sCd =
        .ok (a, b, c, t, d, k, ins, pay, nt) pre) :
    a = a0 ∧ StackStep sCd pre 56 ∧ SymExec.SymFrame (fun _ => False) sCd pre := by
  obtain ⟨delay0, sD, hLdD, hRun⟩ := (bind_ok_iff ..).mp hRun
  cases hLdD
  obtain ⟨cap0, sCap, hCap, hRun⟩ := (bind_ok_iff ..).mp hRun
  have hCapSpec : StackStep sCd sCap 48 ∧ SymExec.SymFrame (fun _ => False) sCd sCap := by
    unfold exitCapLimit at hCap
    split at hCap
    · svm_symexec hCap
      have hR41 : 41 ≤ sCd.stackSp.toNat := by
        have := hRoom.1
        omega
      obtain ⟨w, st1, fr1, hCap1⟩ := insClockStep hR41 hCap
      svm_symexec hCap1
      have hR8 : StackRoom w 8 := ⟨by
        have := hRoom.1
        have := st1.1
        omega, Nat.le_trans st1.2 hRoom.2⟩
      have hSp := mulDiv64_full_spec _ _ _ _ _ _ hR8 hmulDiv
      exact ⟨st1.trans hSp.2.2.2.2.1, fr1.trans_same (SymExec.SymFrame.of_mulDiv64 hR8.1 hmulDiv)⟩
    · cases hCap
      exact ⟨.refl _ _, .refl _ _⟩
  svm_symexec hRun
  have hR8' : StackRoom sCap 8 := ⟨by
    have := hRoom.1
    have := hCapSpec.1.1
    omega, Nat.le_trans hCapSpec.1.2 hRoom.2⟩
  split at hRun
  · svm_symexec hRun
    have hLpSpec := mulDiv64_full_spec _ _ _ _ _ _ hR8' hmulDiv
    exact ⟨(Prod.mk.inj hret).1, hCapSpec.1.trans hLpSpec.2.2.2.2.1,
      hCapSpec.2.trans_same (SymExec.SymFrame.of_mulDiv64 hR8'.1 hmulDiv)⟩
  · svm_symexec hRun
    have hLpSpec := mulDiv64_full_spec _ _ _ _ _ _ hR8' hmulDiv
    exact ⟨(Prod.mk.inj hret).1, hCapSpec.1.trans hLpSpec.2.2.2.2.1,
      hCapSpec.2.trans_same (SymExec.SymFrame.of_mulDiv64 hR8'.1 hmulDiv)⟩

theorem wdPreWrites_facts {kind : UInt8} {input : Ptr} {s pre : SvmState}
    {a : InsLiquidityAccounts} {b c t d k ins pay nt : UInt64}
    (hRoom : StackRoom s 120)
    (hRun : wdPreWrites kind input s = .ok (a, b, c, t, d, k, ins, pay, nt) pre) :
    InsLiquidityAdmission a input s ∧
    s.readU64 (a.receipt + ABI.accDataLenOffset) = InsRecOff.size ∧
    StackStep s pre 96 ∧ SymExec.SymFrame (fun _ => False) s pre := by
  unfold wdPreWrites at hRun
  svm_symexec hRun using [InsuranceModule.requireNonDup, checkInsPool]
  replace hRun := TypedInsuranceSpecs.withdrawMinRead hRun
  svm_symexec hRun
  let a0 : InsLiquidityAccounts :=
    ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId⟩
  have hCd : ∃ sCd, StackStep s sCd 40 ∧ SymExec.SymFrame (fun _ => False) s sCd ∧
      a = a0 ∧ StackStep sCd pre 56 ∧ SymExec.SymFrame (fun _ => False) sCd pre := by
    split at hRun
    · have hR41 : 41 ≤ s.stackSp.toNat := by
        have := hRoom.1
        omega
      obtain ⟨w, st, fr, hTail⟩ := insClockStep hR41 hRun
      svm_symexec hTail
      have hR80 : StackRoom w 80 := ⟨by
        have := hRoom.1
        have := st.1
        omega, Nat.le_trans st.2 hRoom.2⟩
      obtain ⟨hEq, hSt2, hFr2⟩ := wdAfterCd_facts (a0 := a0) hR80 hTail
      exact ⟨w, st, fr, hEq, hSt2, hFr2⟩
    · have hR80 : StackRoom s 80 := ⟨Nat.le_trans (by decide : 80 ≤ 120) hRoom.1, hRoom.2⟩
      obtain ⟨hEq, hSt2, hFr2⟩ := wdAfterCd_facts (a0 := a0) hR80 hRun
      exact ⟨s, .refl _ _, .refl _ _, hEq, hSt2, hFr2⟩
  obtain ⟨sCd, hStCd, hFrCd, rfl, hSt2, hFr2⟩ := hCd
  refine ⟨⟨⟨hparse, UInt64.le_iff_toNat_le.mp hreq.1, UInt64.le_iff_toNat_le.mp hreq.2,
      hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8⟩,
      ?_, hreq_1, hreq_2, hreq_3, hreq_4, hreq_5, hreq_6⟩, hreq_12,
    hStCd.trans hSt2, hFrCd.trans_same hFr2⟩
  simp only [List.forall_mem_cons]
  exact ⟨hrequireNonDup, hrequireNonDup_1, hrequireNonDup_2, hrequireNonDup_3,
    hrequireNonDup_4, hrequireNonDup_5, hrequireNonDup_6, hrequireNonDup_7,
    hrequireNonDup_8, hrequireNonDup_9, fun _ m => False.elim (List.not_mem_nil m)⟩

#print axioms cpiFree_wdPreWrites
#print axioms cpiFree_wdBurnWrites
#print axioms cpiFree_wdCpiPrep
#print axioms handleWithdrawK_eq_stages
#print axioms wdPreWrites_facts

end Percolator.Verify.TypedAuthenticModuleWithdrawStage

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticModuleWithdrawStage."