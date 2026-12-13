import Percolator.Verify.TypedSameSlotPoolInsWdHelper

/-!
Pre-CPI symbolic execution split for `InsuranceModule` Op 2 (`Withdraw`),
separating pure `SvmState` handler splitting from `TxSlotBundle` construction.
-/

namespace Percolator.Verify.TypedSameSlotPoolInsWdSplit

open LeanSVM LeanSVM.Verify Percolator
open Percolator.InsuranceModule
open Percolator.Verify.TypedModuleMathAndIns
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerIns
open Percolator.Verify.TypedSameSlotPoolInsWdCpi
open Percolator.Verify.TypedSameSlotPoolInsWdHelper
open MathSpecs

/-- Pure `SvmState` pre-CPI execution witness for `InsuranceModule.handleWithdraw`. -/
structure InsWdRaw (input : Ptr) (s t : SvmState) where
  a : InsLiquidityAccounts
  kind : UInt8
  payout : UInt64
  cool : SvmState
  cool1 : SvmState
  cool2 : SvmState
  s3 : SvmState
  s4 : SvmState
  s5 : SvmState
  written : SvmState
  final : SvmState
  admission : InsLiquidityAdmission a input s
  recOwnerEq : accOwner s a.receipt = readPubkey s a.program
  recLenEq : s.readU64 (a.receipt + ABI.accDataLenOffset) = InsRecOff.size
  recMagicPre : s.readU32 (a.receipt.dataPtr + InsRecOff.magic) = MAGIC_INS_RECPT
  recPoolPre : readPubkey s (a.receipt.dataPtr + InsRecOff.pool) = accKey s a.pool
  recOwnPre : readPubkey s (a.receipt.dataPtr + InsRecOff.owner) = accKey s a.owner
  burnLeShares : (s.readU64 (a.ix.ptr + 1)).toNat ≤ (s.readU64 (a.receipt.dataPtr + InsRecOff.shares)).toNat
  suffixRoom : MathSpecs.StackRoom written 849
  cfgEq : WdCfgEq s written
  loggedMem : t.mem = final.mem
  coolFrame : SymExec.SymFrame (fun _ => False) s cool
  cool1Step : SymExec.SymFrame (fun _ => False) cool cool1
  cool2Step : SymExec.SymFrame (fun _ => False) cool1 cool2
  storeShares : s3 = cool2.writeU64 (a.receipt.dataPtr + InsRecOff.shares)
    (s.readU64 (a.receipt.dataPtr + InsRecOff.shares) - s.readU64 (a.ix.ptr + 1))
  storeMin : ∃ minV, s4 = s3.writeU64 (a.receipt.dataPtr + InsRecOff.minShares) minV
  storeTotal : s5 = s4.writeU64 (a.pool.dataPtr + InsPoolOff.totalShares)
    (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares) - s.readU64 (a.ix.ptr + 1))
  queueFrame : SymExec.SymFrame (SymExec.WSpan (a.receipt.dataPtr + InsRecOff.pendingWithdrawShares) 40)
    s5 written
  pendingEq : SpanValid a.receipt.dataPtr InsRecOff.size →
    written.readU64 (a.receipt.dataPtr + InsRecOff.pendingWithdrawShares) =
      if cool.readU64 (a.pool.dataPtr + InsPoolOff.withdrawDelaySlots) > 0 then
        s5.readU64 (a.receipt.dataPtr + InsRecOff.pendingWithdrawShares) - s.readU64 (a.ix.ptr + 1)
      else s5.readU64 (a.receipt.dataPtr + InsRecOff.pendingWithdrawShares)
  coolCheck : 0 < (s.readU64 (a.pool.dataPtr + InsPoolOff.cooldownSlots)).toNat →
    (cool.readU64 (a.receipt.dataPtr + InsRecOff.lastDepositSlot)).toNat +
      (s.readU64 (a.pool.dataPtr + InsPoolOff.cooldownSlots)).toNat ≤ s.slot.toNat
  exitCheck : SpanValid a.receipt.dataPtr InsRecOff.size →
    0 < (cool.readU64 (a.pool.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat →
    (s.readU64 (a.ix.ptr + 1)).toNat ≤ (cool.readU64 (a.receipt.dataPtr + InsRecOff.pendingWithdrawShares)).toNat ∧
      (cool.readU64 (a.receipt.dataPtr + InsRecOff.withdrawUnlockSlot)).toNat ≤ cool.slot.toNat
  mktPos : payout > 0 → MktOff.size ≤ cool1.readU64 (a.market + ABI.accDataLenOffset)
  suffix : WdSuffix a kind payout written = .ok () final

theorem ins_wd_raw_split {input : Ptr} {s t : SvmState}
    (room : MathSpecs.StackRoom s 1000)
    (run : InsuranceModule.handleWithdraw input s = .ok () t) :
    Nonempty (InsWdRaw input s t) := by
  unfold InsuranceModule.handleWithdraw at run
  obtain ⟨kind, u, peek, run⟩ := (bind_ok_iff ..).mp run
  have same := wd_peek_readonly peek
  subst u
  unfold InsuranceModule.handleWithdrawK at run
  svm_symexec run using [InsuranceModule.requireNonDup, checkInsPool]
  replace run := TypedInsuranceSpecs.withdrawMinRead run
  svm_symexec run
  let a : InsLiquidityAccounts :=
    ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId⟩
  have admission : InsLiquidityAdmission a input s := by
    refine ⟨?_, ?_, hreq_1, hreq_2, hreq_3, hreq_4, hreq_5, hreq_6⟩
    · exact ⟨hparse, UInt64.le_iff_toNat_le.mp hreq.1, UInt64.le_iff_toNat_le.mp hreq.2,
        hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8⟩
    · simp only [a, List.forall_mem_cons]
      exact ⟨hrequireNonDup, hrequireNonDup_1, hrequireNonDup_2, hrequireNonDup_3,
        hrequireNonDup_4, hrequireNonDup_5, hrequireNonDup_6, hrequireNonDup_7,
        hrequireNonDup_8, hrequireNonDup_9, fun _ member => False.elim (List.not_mem_nil member)⟩
  obtain ⟨cool, coolFrame, coolStep, coolCfg, coolCheck, run⟩ := wd_cooldown (by
    have := room.1
    omega) run
  svm_symexec run using [wd_exitCap_run]
  replace run := wd_readLiveCash run
  svm_symexec run using [wd_commitExitQueue_step]
  have suffixRoom : MathSpecs.StackRoom cool₆ 849 :=
    ⟨by have := room.1
        have := coolStep.1
        have := hstack.1
        omega, Nat.le_trans hstack.2 (Nat.le_trans coolStep.2 room.2)⟩
  have cfg : WdCfgEq s cool₆ := by
    have md := wd_mulDiv_linked _ _ _ _ _ _ hmulDiv
    have mh := (mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv).2.2.2.2.2.2.2
    exact ⟨by rw [hcommitExitQueue, hcool₅, hcool₄, hcool₃]
              exact mh.trans (hexitCapLimit.1.trans coolCfg.1),
           by rw [hcommitExitQueue_1, hcool₅, hcool₄, hcool₃]
              exact md.trans (hexitCapLimit.2.trans coolCfg.2)⟩
  let payout := if livePayout ≤ capLimit then livePayout else capLimit
  let cash := if
      (decide (readPubkey cool₁ (AccountView.ownerPtr mkt) = readPubkey cool₁ (AccountView.keyPtr percProg)) &&
        decide (cool₁.readU64 (mkt + ABI.accDataLenOffset) ≥ MktOff.size) &&
        cool₁.readU32 (AccountView.dataPtr mkt + MktOff.magic) == MAGIC_MARKET &&
        cool₁.readU64 (AccountView.dataPtr mkt + MktOff.marketId) ==
          cool₁.readU64 (pool.dataPtr + InsPoolOff.marketId)) then
      cool₁.readU64 (AccountView.dataPtr mkt + poolCashOff kind) else 0
  have grouped : (WdSuffix a kind payout >>= fun _ =>
      log64 EVT_INS_WITHDRAW (s.readU64 (ix.ptr + 1)) payout
        (s.readU64 (pool.dataPtr + InsPoolOff.totalShares) - s.readU64 (ix.ptr + 1)) cash)
      cool₆ = .ok () t := by
    unfold WdSuffix
    by_cases hp : payout > 0
    · simpa only [a, payout, cash, hp, ite_true, bind_assoc] using run
    · simpa only [a, payout, cash, hp, ite_false, pure_bind] using run
  obtain ⟨res, final, suffix, logged⟩ := (bind_ok_iff ..).mp grouped
  cases res
  have loggedMem : t.mem = final.mem := by
    cases logged
    rfl
  exact ⟨⟨a, kind, payout, cool, cool₁, cool₂, cool₃, cool₄, cool₅, cool₆, final, admission,
    hreq_11, hreq_12, hreq_13, hreq_14, hreq_15, UInt64.le_iff_toNat_le.mp (by assumption),
    suffixRoom, cfg, loggedMem, coolFrame, by assumption, by assumption, hcool₃, ⟨_, hcool₄⟩,
    hcool₅, by assumption, hcommitExitQueue_2, coolCheck,
    fun hsp hgt => ⟨(hexitCapLimit_1 hsp hgt).2.1, (hexitCapLimit_1 hsp hgt).2.2⟩,
    fun hpos => (wd_mkt_of_pos hmulDiv_2 hpos).1.1.2, suffix⟩⟩

end Percolator.Verify.TypedSameSlotPoolInsWdSplit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolInsWdSplit."

#print axioms Percolator.Verify.TypedSameSlotPoolInsWdSplit.ins_wd_raw_split
