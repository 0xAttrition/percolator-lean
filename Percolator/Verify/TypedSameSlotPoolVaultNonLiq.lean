import Percolator.Verify.TypedSameSlotPoolVaultInit
import Percolator.Verify.TypedSameSlotPoolVaultTakeover
import Percolator.Verify.TypedSameSlotPoolVaultQueue
import Percolator.Verify.TypedSameSlotPoolVaultCpiSplits

/-!
Same-slot timing and withdrawal-rights preservation for all non-liquidity
`PercolatorVault` opcodes (Ops 0, 1, 4, 5, 6, 7, 8, short, and invalid)
for Issue #138.
-/

namespace Percolator.Verify.TypedSameSlotPoolVaultNonLiq

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault Percolator.Verify.TypedShareLedgerVaultOps
open Percolator.Verify.TypedShareLedgerVaultTakeoverCommit Percolator.Verify.TypedSameSlotPoolTypes
open Percolator.Verify.TypedSameSlotPoolTrace Percolator.Verify.TypedSameSlotPoolVaultPres
open Percolator.Verify.TypedSameSlotPoolVaultInit Percolator.Verify.TypedSameSlotPoolVaultTakeover
open Percolator.Verify.TypedSameSlotPoolVaultQueue Percolator.Verify.TypedSameSlotPoolVaultCpiHelper
open Percolator.Verify.TypedSameSlotPoolVaultCpiSplits

private theorem vault_set_matcher_step {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (hk : p.kind = .vault) (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveStrict p.program hCpi) (inv : PoolLedger p c)
    (run : handleSetVaultMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix p.program hCpi) = .ok () t) :
    timing p (commitTx c metas signers t) = timing p c ∧
      (∀ r, rights p (commitTx c metas signers t) r ≤ rights p c r) := by
  obtain ⟨n, v, payer, pfl, auth, perc, mc, slice, pid, parsed, c1, c2, c3, c4, c5,
    cnt, markers, owned, cpi⟩ := matcher_split run
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix p.program hCpi bounds
  rw [valid.parseIxOnly_valid] at parsed
  cases parsed
  have length : 6 ≤ (txAccSpecs c metas signers).length := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64] at cnt
    exact cnt
  rw [valid.nextCursor_at (by omega : 0 < (txAccSpecs c metas signers).length)] at c1
  cases c1
  rw [valid.nextCursor_at (by omega : 1 < (txAccSpecs c metas signers).length)] at c2
  cases c2
  rw [valid.nextCursor_at (by omega : 2 < (txAccSpecs c metas signers).length)] at c3
  cases c3
  rw [valid.nextCursor_at (by omega : 3 < (txAccSpecs c metas signers).length)] at c4
  cases c4
  rw [valid.nextCursor_at (by omega : 4 < (txAccSpecs c metas signers).length)] at c5
  cases c5
  let b : TxSlotBundle c metas signers ix p.program 6 := {
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using length
    hNonDup := by
      intro i _
      apply nonDup_of_marker_on_validInput valid
      apply markers
      have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by
        omega
      rcases cases with eq | eq | eq | eq | eq | eq
      all_goals simp only [eq, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true] }
  have pre : MemStackOr b.sPre (serializeTxWithCpi c metas signers ix p.program hCpi)
      (fun _ => False) :=
    fun x _ => congrFun (serializeTxWithCpi_mem c metas signers ix p.program hCpi) x
  have hsp : (serializeTxWithCpi c metas signers ix p.program hCpi).stackSp = STACK_MEM_HI := rfl
  have hroom : 337 ≤ (serializeTxWithCpi c metas signers ix p.program hCpi).stackSp.toNat := by
    rw [hsp]
    decide
  have hhi : (serializeTxWithCpi c metas signers ix p.program hCpi).stackSp.toNat ≤
      STACK_MEM_HI.toNat := by
    rw [hsp]
    exact Nat.le_refl _
  exact matcher_commit_same_slot b hk inv (fun _ => rfl) pre env hroom hhi owned cpi

private theorem amm_exit_from_split {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {bump op : UInt8} {n : UInt64} {v pfl auth mp amm : AccountView} {slice : LeanSVM.ByteSlice}
    {pid : Ptr} {u t : SvmState} (hk : p.kind = .vault)
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict p.program hCpi)
    (inv : PoolLedger p c)
    (parsed : Input.parseIxOnly ACC_MEM_LO (serializeTxWithCpi c metas signers ix p.program hCpi) =
      .ok (n, v, slice, pid) (serializeTxWithCpi c metas signers ix p.program hCpi))
    (c1 : v.nextCursor (serializeTxWithCpi c metas signers ix p.program hCpi) =
      .ok pfl (serializeTxWithCpi c metas signers ix p.program hCpi))
    (c2 : pfl.nextCursor (serializeTxWithCpi c metas signers ix p.program hCpi) =
      .ok auth (serializeTxWithCpi c metas signers ix p.program hCpi))
    (c3 : auth.nextCursor (serializeTxWithCpi c metas signers ix p.program hCpi) =
      .ok mp (serializeTxWithCpi c metas signers ix p.program hCpi))
    (c4 : mp.nextCursor (serializeTxWithCpi c metas signers ix p.program hCpi) =
      .ok amm (serializeTxWithCpi c metas signers ix p.program hCpi))
    (cnt : 5 ≤ n.toNat)
    (markers : ∀ a ∈ [v, pfl, auth, mp, amm],
      (serializeTxWithCpi c metas signers ix p.program hCpi).readU8 a = ABI.nonDupMarker)
    (owned : accOwner (serializeTxWithCpi c metas signers ix p.program hCpi) amm =
      accKey (serializeTxWithCpi c metas signers ix p.program hCpi) mp)
    (hframe : SymExec.SymFrame (fun _ => False)
      (serializeTxWithCpi c metas signers ix p.program hCpi) u)
    (hstack : MathSpecs.StackStep (serializeTxWithCpi c metas signers ix p.program hCpi) u 8)
    (hhdl : u.cpiHandler = (serializeTxWithCpi c metas signers ix p.program hCpi).cpiHandler)
    (cpi : cpiVaultAmmExit mp amm pfl auth v.keyPtr bump op u = .ok () t) :
    timing p (commitTx c metas signers t) = timing p c ∧
      (∀ r, rights p (commitTx c metas signers t) r ≤ rights p c r) := by
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix p.program hCpi bounds
  rw [valid.parseIxOnly_valid] at parsed
  cases parsed
  have length : 5 ≤ (txAccSpecs c metas signers).length := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64] at cnt
    exact cnt
  rw [valid.nextCursor_at (by omega : 0 < (txAccSpecs c metas signers).length)] at c1
  cases c1
  rw [valid.nextCursor_at (by omega : 1 < (txAccSpecs c metas signers).length)] at c2
  cases c2
  rw [valid.nextCursor_at (by omega : 2 < (txAccSpecs c metas signers).length)] at c3
  cases c3
  rw [valid.nextCursor_at (by omega : 3 < (txAccSpecs c metas signers).length)] at c4
  cases c4
  let b : TxSlotBundle c metas signers ix p.program 5 := {
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using length
    hNonDup := by
      intro i _
      apply nonDup_of_marker_on_validInput valid
      apply markers
      have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
      rcases cases with eq | eq | eq | eq | eq
      all_goals simp only [eq, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true] }
  have nd : ∀ i : Fin 5, b.nonDup i = true := fun _ => rfl
  have pre : MemStackOr b.sPre u (fun _ => False) := hframe.to_memStackOr (Nat.le_refl _)
  have hdr (i : Fin 5) := b.slot_hdr_info_of_unchanged (nd i)
    (b.hdr_unchanged_of_inDirtyDataSlots (dirty := []) (pre.weaken (fun _ h => h.elim)) (nd i))
  have hownU : accOwner u (b.slotPtr 4) = accKey u (b.slotPtr 3) := by
    have h4u : accOwner u (b.slotPtr 4) = (b.acct 4).owner := (hdr 4).2.1
    have h3u : accKey u (b.slotPtr 3) = b.key 3 := (hdr 3).1
    rw [h4u, h3u]
    have h4 := (b.slot_info (nd 4)).2.2.2.2.1
    have h3 := (b.slot_info (nd 3)).2.2.2.1
    have hown0 : accOwner b.sPre (b.slotPtr 4) = accKey b.sPre (b.slotPtr 3) := by
      simpa only [accOwner, accKey, serializeTxWithCpi_readPubkey, TxSlotBundle.sPre,
        TxSlotBundle.slotPtr, TxSlotBundle.specs] using owned
    exact h4.symm.trans (hown0.trans h3)
  have hsp : (serializeTxWithCpi c metas signers ix p.program hCpi).stackSp = STACK_MEM_HI := rfl
  have hlo : STACK_MEM_HI.toNat - 8 ≤ u.stackSp.toNat := by
    have h1 := hstack.1
    rwa [hsp] at h1
  have hhi : u.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have h2 := hstack.2
    rwa [hsp] at h2
  have h345 : 345 ≤ STACK_MEM_HI.toNat := by decide
  have henv : CpiAgaveStrict p.program u.cpiHandler := by
    rw [hhdl]
    exact env
  exact amm_exit_commit_same_slot b hk inv nd pre henv (by omega) hhi hownU cpi

theorem vault_nonliq_step {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hk : p.kind = .vault) (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict p.program
      (txSlotLayout c metas signers ix p.program hCpi bounds) hCpi)
    (inv : PoolLedger p c)
    (hnonliq : ix.size = 0 ∨ (byteArrayRead ix 0 ≠ 2 ∧ byteArrayRead ix 0 ≠ 3)) :
    let post := executeChainTxnWithCpi c p.program PercolatorVault.dispatch metas signers ix hCpi
    let f := vaultStepFlow p c metas signers ix hCpi
    timing p post = timing p c ∧
      (∀ r, rights p post r + (if f.receipt = r then f.burn else 0) ≤ rights p c r) := by
  have hburn0 : (vaultStepFlow p c metas signers ix hCpi).burn = 0 := by
    unfold vaultStepFlow
    cases PercolatorVault.dispatch ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix p.program hCpi) with
    | err _ _ => rfl
    | ok _ _ =>
        dsimp only
        split
        · rename_i hcond
          rcases hnonliq with hz | ⟨hn2, hn3⟩
          · omega
          · simp only [hn2, hn3, ite_false]
        · rfl
  have hzero : ∀ r, (if (vaultStepFlow p c metas signers ix hCpi).receipt = r then
      (vaultStepFlow p c metas signers ix hCpi).burn else 0) = 0 := fun r => by
    rw [hburn0]
    split
    all_goals rfl
  suffices h : timing p (executeChainTxnWithCpi c p.program PercolatorVault.dispatch
      metas signers ix hCpi) = timing p c ∧
      (∀ r, rights p (executeChainTxnWithCpi c p.program PercolatorVault.dispatch
        metas signers ix hCpi) r ≤ rights p c r) by
    exact ⟨h.1, fun r => by rw [hzero r, Nat.add_zero]
                            exact h.2 r⟩
  by_cases short : ix.size = 0
  · rw [vault_compiled_invalid_eq bounds (Or.inl short)]
    exact ⟨rfl, fun _ => Nat.le_refl _⟩
  have nonempty : 0 < ix.size := by omega
  have allowed := hnonliq.resolve_left short
  have parsed :=
    (serializeTxWithCpi_valid_input_of_bounds c metas signers ix p.program hCpi bounds).parseIxOnly_valid
  have read0 := ChainLiveness.serializeTx_ix_readU8 c metas signers ix p.program bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at read0
  have room8 : 8 ≤ (serializeTxWithCpi c metas signers ix p.program hCpi).stackSp.toNat := by
    change 8 ≤ STACK_MEM_HI.toNat
    decide
  by_cases h0 : byteArrayRead ix 0 = 0
  · unfold executeChainTxnWithCpi
    dsimp only
    cases run : PercolatorVault.dispatch ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix p.program hCpi) with
    | err _ _ => exact ⟨rfl, fun _ => Nat.le_refl _⟩
    | ok r t =>
        cases r
        exact vault_init_step hk bounds env inv
          (vault_dispatch_init_run parsed (h0 ▸ read0) run)
  by_cases h1 : byteArrayRead ix 0 = 1
  · unfold executeChainTxnWithCpi
    dsimp only
    cases run : PercolatorVault.dispatch ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix p.program hCpi) with
    | err _ _ => exact ⟨rfl, fun _ => Nat.le_refl _⟩
    | ok r t =>
        cases r
        exact vault_set_matcher_step hk bounds env.1 inv
          (vault_dispatch_set_matcher_run parsed (h1 ▸ read0) run)
  by_cases h4 : byteArrayRead ix 0 = 4
  · unfold executeChainTxnWithCpi
    dsimp only
    cases run : PercolatorVault.dispatch ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix p.program hCpi) with
    | err _ _ => exact ⟨rfl, fun _ => Nat.le_refl _⟩
    | ok r t =>
        cases r
        exact vault_takeover_step hk bounds env inv
          (vault_dispatch_takeover_run parsed (h4 ▸ read0) run)
  by_cases h5 : byteArrayRead ix 0 = 5
  · unfold executeChainTxnWithCpi
    dsimp only
    cases run : PercolatorVault.dispatch ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix p.program hCpi) with
    | err _ _ => exact ⟨rfl, fun _ => Nat.le_refl _⟩
    | ok r t =>
        cases r
        exact vault_request_step hk bounds inv
          (vault_dispatch_request_run parsed (h5 ▸ read0) run)
  by_cases h6 : byteArrayRead ix 0 = 6
  · unfold executeChainTxnWithCpi
    dsimp only
    cases run : PercolatorVault.dispatch ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix p.program hCpi) with
    | err _ _ => exact ⟨rfl, fun _ => Nat.le_refl _⟩
    | ok r t =>
        cases r
        exact vault_cancel_step hk bounds inv
          (vault_dispatch_cancel_run parsed (h6 ▸ read0) run)
  by_cases h7 : byteArrayRead ix 0 = 7
  · unfold executeChainTxnWithCpi
    dsimp only
    cases run : PercolatorVault.dispatch ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix p.program hCpi) with
    | err _ _ => exact ⟨rfl, fun _ => Nat.le_refl _⟩
    | ok r t =>
        cases r
        obtain ⟨n, v, pfl, auth, mp, amm, sl, pid, bump, u, hp, hc1, hc2, hc3, hc4, cnt, mk, own,
          hfr, hst, hhd, cpi⟩ := amm_exit_split_req room8
            (vault_dispatch_request_amm_exit_run parsed (h7 ▸ read0) run)
        exact amm_exit_from_split hk bounds env.1 inv hp hc1 hc2 hc3 hc4 cnt mk own hfr hst hhd cpi
  by_cases h8 : byteArrayRead ix 0 = 8
  · unfold executeChainTxnWithCpi
    dsimp only
    cases run : PercolatorVault.dispatch ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix p.program hCpi) with
    | err _ _ => exact ⟨rfl, fun _ => Nat.le_refl _⟩
    | ok r t =>
        cases r
        obtain ⟨n, v, pfl, auth, mp, amm, sl, pid, bump, u, hp, hc1, hc2, hc3, hc4, cnt, mk, own,
          hfr, hst, hhd, cpi⟩ := amm_exit_split_can room8
            (vault_dispatch_cancel_amm_exit_run parsed (h8 ▸ read0) run)
        exact amm_exit_from_split hk bounds env.1 inv hp hc1 hc2 hc3 hc4 cnt mk own hfr hst hhd cpi
  have unsupported : 9 ≤ (byteArrayRead ix 0).toNat := by
    have ne (v : UInt8) (eq : (byteArrayRead ix 0).toNat = v.toNat) : byteArrayRead ix 0 = v :=
      UInt8.toNat_inj.mp eq
    have n0 : (byteArrayRead ix 0).toNat ≠ 0 := fun h => h0 (ne 0 h)
    have n1 : (byteArrayRead ix 0).toNat ≠ 1 := fun h => h1 (ne 1 h)
    have n2 : (byteArrayRead ix 0).toNat ≠ 2 := fun h => allowed.1 (ne 2 h)
    have n3 : (byteArrayRead ix 0).toNat ≠ 3 := fun h => allowed.2 (ne 3 h)
    have n4 : (byteArrayRead ix 0).toNat ≠ 4 := fun h => h4 (ne 4 h)
    have n5 : (byteArrayRead ix 0).toNat ≠ 5 := fun h => h5 (ne 5 h)
    have n6 : (byteArrayRead ix 0).toNat ≠ 6 := fun h => h6 (ne 6 h)
    have n7 : (byteArrayRead ix 0).toNat ≠ 7 := fun h => h7 (ne 7 h)
    have n8 : (byteArrayRead ix 0).toNat ≠ 8 := fun h => h8 (ne 8 h)
    omega
  rw [vault_compiled_invalid_eq bounds (Or.inr unsupported)]
  exact ⟨rfl, fun _ => Nat.le_refl _⟩

end Percolator.Verify.TypedSameSlotPoolVaultNonLiq

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolVaultNonLiq."

#print axioms Percolator.Verify.TypedSameSlotPoolVaultNonLiq.vault_nonliq_step
