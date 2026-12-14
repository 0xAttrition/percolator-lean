import Percolator.Verify.TypedVaultQueueNiTrace
import LeanSVM.Verify.Hygiene

/-!
# Concrete Compiled `PercolatorVault.dispatch` Non-Vacuity Witness (Issue #134)

Executes compiled `PercolatorVault.dispatch` Op 6 (`CancelWithdrawVault`) by
another LP AND a non-vacuous Op 3 (`WithdrawVault`) step via
`rejectCpiHandler_withdraw_contract` on a real serialized chain satisfying real
share-ledger invariants (`withdrawDelaySlots = 10`, `percProg = vPercProg`,
`vaultPortfolio = vPflKey`, `totalShares = 1501 = 1000 dead + 500 + 1`,
`totalPendingShares = 501 = 500 + 1` dropping to `500`), instantiating
`compiled_vault_queue_ni` with a partial prorated burn `burn = 250 ≤ 500`.
-/

namespace Percolator.Verify.TypedVaultQueueNiWitness

open LeanSVM LeanSVM.Verify Percolator PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedWithdrawQueueNi (Matured)
open Percolator.Verify.TypedQueueNiMath
open Percolator.Verify.TypedVaultQueueNiSteps
open Percolator.Verify.TypedVaultQueueNiCommit
open Percolator.Verify.TypedVaultQueueNiTrace

private def wWord (v : UInt64) : ByteArray :=
  ByteArray.mk #[u64Byte v 0, u64Byte v 1, u64Byte v 2, u64Byte v 3,
    u64Byte v 4, u64Byte v 5, u64Byte v 6, u64Byte v 7]

private def wZeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)
private def wKey (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
private def wPub (k : Pubkey) : ByteArray := wWord k.w0 ++ wWord k.w1 ++ wWord k.w2 ++ wWord k.w3
private def wAcct (key owner : Pubkey) (data : ByteArray) : ChainAcct :=
  ⟨key, owner, 10000000, data, false⟩

private def vVaultProg : Pubkey := wKey 404
private def vPercProg : Pubkey := wKey 409
private def vVaultKey : Pubkey := wKey 401
private def vOtherRec : Pubkey := wKey 402
private def vOtherOwn : Pubkey := wKey 403
private def vPflKey : Pubkey := wKey 405
private def vProtRec : Pubkey := wKey 406
private def vProtOwn : Pubkey := wKey 407

/-- 304-byte vault matching real share-ledger invariants:
`magic @ 0`, `percProg = vPercProg @ 8`, `vaultPortfolio = vPflKey @ 72`,
`totalShares = 1501 @ 152` (`1000` dead + `500` protected + `1` other),
`withdrawDelaySlots = 10 @ 264`, `totalPendingShares = 501 @ 296` (`500 + 1`). -/
private def vVaultData : ByteArray :=
  wWord MAGIC_PVAULT.toUInt64 ++ wPub vPercProg ++ wZeros 32 ++ wPub vPflKey ++ wZeros 48 ++
    wWord 1501 ++ wZeros 104 ++ wWord 10 ++ wZeros 24 ++ wWord 501

private def vPflData : ByteArray :=
  wWord MAGIC_PORTFOLIO.toUInt64 ++ wWord 0 ++ wWord 500 ++ wZeros 64 ++ wWord 2500 ++ wZeros 880

private def vOtherRecData : ByteArray :=
  wWord MAGIC_PVREC.toUInt64 ++ wPub vVaultKey ++ wPub vOtherOwn ++
    wWord 1 ++ wWord 0 ++ wWord 1 ++ wZeros 56

private def vProtRecData : ByteArray :=
  wWord MAGIC_PVREC.toUInt64 ++ wPub vVaultKey ++ wPub vProtOwn ++
    wWord 500 ++ wWord 0 ++ wWord 500 ++ wWord 5 ++ wWord 0 ++ wWord 0 ++ wWord 800 ++ wZeros 24

private def vVaultAcct : ChainAcct := wAcct vVaultKey vVaultProg vVaultData
private def vPflAcct : ChainAcct := wAcct vPflKey vPercProg vPflData
private def vProtAcct : ChainAcct := wAcct vProtRec vVaultProg vProtRecData

private def vAccts : List ChainAcct :=
  [vVaultAcct, wAcct vOtherRec vVaultProg vOtherRecData, wAcct vOtherOwn vVaultProg .empty,
    vPflAcct, vProtAcct]

private def vChain0 : Chain where
  accts := fun k => vAccts.find? (fun a => a.key == k)
  slot := 10
  keysConsistent := fun _ _ h => by simpa only [beq_iff_eq] using List.find?_some h

private def vMetas : List TxAccMeta := [⟨vVaultKey, true⟩, ⟨vOtherRec, true⟩, ⟨vOtherOwn, false⟩]
private def vIx : ByteArray := ByteArray.mk #[6]

private def vChain1 : Chain :=
  executeChainTxnWithCpi vChain0 vVaultProg PercolatorVault.dispatch vMetas [vOtherOwn]
    vIx defaultCpiHandler

private def vWdMetas : List TxAccMeta :=
  [⟨vVaultKey, true⟩, ⟨vOtherRec, true⟩, ⟨vOtherOwn, true⟩, ⟨wKey 410, true⟩,
    ⟨wKey 411, false⟩, ⟨vPflKey, true⟩, ⟨wKey 412, false⟩, ⟨wKey 413, false⟩,
    ⟨wKey 414, true⟩, ⟨wKey 415, false⟩, ⟨vPercProg, false⟩]

private def vWdIx : ByteArray := ByteArray.mk #[3] ++ wWord 1

private def vChain2 : Chain :=
  executeChainTxnWithCpi vChain1 vVaultProg PercolatorVault.dispatch vWdMetas [vOtherOwn]
    vWdIx rejectCpiHandler

private theorem vLookupVault : vChain0.accts vVaultKey = some vVaultAcct := by
  change vAccts.find? (fun a => a.key == vVaultKey) = some vVaultAcct
  unfold vAccts
  apply List.find?_cons_of_pos
  decide +kernel

private theorem vLookupPfl : vChain0.accts vPflKey = some vPflAcct := by
  change vAccts.find? (fun a => a.key == vPflKey) = some vPflAcct
  unfold vAccts
  rw [List.find?_cons_of_neg (by decide +kernel), List.find?_cons_of_neg (by decide +kernel),
    List.find?_cons_of_neg (by decide +kernel)]
  apply List.find?_cons_of_pos
  decide +kernel

private theorem vLookupProt : vChain0.accts vProtRec = some vProtAcct := by
  change vAccts.find? (fun a => a.key == vProtRec) = some vProtAcct
  unfold vAccts
  rw [List.find?_cons_of_neg (by decide +kernel), List.find?_cons_of_neg (by decide +kernel),
    List.find?_cons_of_neg (by decide +kernel), List.find?_cons_of_neg (by decide +kernel)]
  apply List.find?_cons_of_pos
  decide +kernel

private theorem vBounds : AgaveTxBounds vChain0 vMetas [vOtherOwn] vIx := by
  unfold AgaveTxBounds
  decide +kernel

private theorem vWdBounds : AgaveTxBounds vChain1 vWdMetas [vOtherOwn] vWdIx := by
  unfold AgaveTxBounds
  decide +kernel

private theorem vLive0 : VaultLive vVaultProg vPercProg vVaultKey vPflKey vChain0 :=
  ⟨⟨vVaultAcct, vLookupVault, rfl, by decide +kernel, by decide +kernel⟩,
    ⟨vPflAcct, vLookupPfl, rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

private theorem vProt0 :
    ProtectedVaultReceipt vChain0 vVaultProg vVaultKey vProtRec vProtOwn 500 500 5 800 0 :=
  ⟨vProtAcct, vLookupProt, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- Concrete state-changing compiled `PercolatorVault.dispatch` witness proving
non-vacuity of BOTH `compiled_vault_queue_ni` (with realistic share-ledger invariants
`withdrawDelaySlots = 10`, `totalPendingShares = 501 → 500`, `vaultPortfolio = vPflKey`,
and partial prorated burn `250 ≤ 500`) AND the non-vacuous Op 3 `vaultWithdraw`
step constructor via `rejectCpiHandler_withdraw_contract`. -/
theorem compiled_vault_queue_ni_witness :
    ∃ (c0 c2 : Chain),
      CompiledVaultQueueTrace vVaultProg vPercProg vVaultKey vPflKey vProtRec c0 c2 ∧
      c2 ≠ c0 ∧
      byteArrayReadU64 (c0.acctOrEmpty vVaultKey).data PvOff.withdrawDelaySlots.toNat = 10 ∧
      byteArrayReadPubkey (c0.acctOrEmpty vVaultKey).data PvOff.vaultPortfolio.toNat = vPflKey ∧
      vaultTotalPendingShares c0 vVaultKey = 501 ∧
      vaultTotalPendingShares c2 vVaultKey = 500 ∧
      c2.accts vProtRec = c0.accts vProtRec ∧
      ProtectedVaultReceipt c2 vVaultProg vVaultKey vProtRec vProtOwn 500 500 5 800 0 ∧
      Matured 5 0 5 c2.slot.toNat ∧
      proratedClaimPayout 250 3000 1501 800 500 ≤
        proratedClaimPayout 250 (vaultCapNav c2 vPflKey)
          (vaultTotalShares c2 vVaultKey) 800 500 := by
  have hStep1 : CompiledVaultQueueStep vVaultProg vPercProg vVaultKey vPflKey vProtRec
      vChain0 vChain1 :=
    .vaultQueueOp vMetas [vOtherOwn] vIx defaultCpiHandler (by decide +kernel) vBounds
      (Or.inr (Or.inr (Or.inl (by decide +kernel)))) (by
        intro m hm hw
        simp only [vMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · contradiction)
  have hStep2 : CompiledVaultQueueStep vVaultProg vPercProg vVaultKey vPflKey vProtRec
      vChain1 vChain2 :=
    .vaultWithdraw vWdMetas [vOtherOwn] vWdIx rejectCpiHandler vWdBounds
      (by decide +kernel) (by decide +kernel) (by
        intro m hm hw
        simp only [vWdMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | decide +kernel | contradiction)
      rfl rfl rejectCpiHandler_withdraw_contract
  have hTr : CompiledVaultQueueTrace vVaultProg vPercProg vVaultKey vPflKey vProtRec
      vChain0 vChain2 := .snoc (.snoc (.refl _) hStep1) hStep2
  have hMat0 : Matured 5 0 5 vChain0.slot.toNat := ⟨by decide +kernel, by decide +kernel⟩
  obtain ⟨_, hRecEq, hProt1, hMat1, hPay⟩ :=
    compiled_vault_queue_ni (burn := 250) vLive0 vProt0 hMat0 hTr
  have hP0 : vaultTotalPendingShares vChain0 vVaultKey = 501 := by decide +kernel
  have hP2 : vaultTotalPendingShares vChain2 vVaultKey = 500 := by decide +kernel
  have hNe : vChain2 ≠ vChain0 := by
    intro hEq
    have h02 := congrArg (fun c => vaultTotalPendingShares c vVaultKey) hEq
    omega
  have hNav0 : vaultCapNav vChain0 vPflKey = 3000 := by decide +kernel
  have hSh0 : vaultTotalShares vChain0 vVaultKey = 1501 := by decide +kernel
  rw [hNav0, hSh0] at hPay
  exact ⟨vChain0, vChain2, hTr, hNe, by decide +kernel, by decide +kernel, hP0, hP2,
    hRecEq, hProt1, hMat1, hPay⟩

#print axioms compiled_vault_queue_ni_witness

end Percolator.Verify.TypedVaultQueueNiWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueNiWitness."
