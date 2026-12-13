import Percolator.Verify.TypedSameSlotPoolVaultWdCpi
import Percolator.Verify.TypedSameSlotPoolVaultDeposit
import Percolator.Verify.TypedSameSlotPoolVaultNonLiq

/-!
Same-slot timing and withdrawal-rights accounting for `PercolatorVault`
Op 3 (`WithdrawVault`) and the unified `vault_dispatch_step` covering all
opcodes of `PercolatorVault.dispatch` for Issue #138.
-/

namespace Percolator.Verify.TypedSameSlotPoolVaultWithdraw

open LeanSVM LeanSVM.Verify LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto Percolator
open Percolator.PercolatorVault Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps Percolator.Verify.TypedShareLedgerVault
open Percolator.Verify.TypedShareLedgerVaultOps Percolator.Verify.TypedShareLedgerVaultWithdraw
open Percolator.Verify.TypedShareLedgerVaultWithdrawCommit
open Percolator.Verify.TypedShareLedgerVaultTakeover
open Percolator.Verify.TypedShareLedgerVaultTakeoverCommit
open Percolator.Verify.TypedShareLedgerVaultTrace
open Percolator.Verify.TypedSameSlotPoolTypes Percolator.Verify.TypedSameSlotPoolTrace
open Percolator.Verify.TypedSameSlotPoolVaultPres Percolator.Verify.TypedSameSlotPoolVaultNonLiq
open Percolator.Verify.TypedSameSlotPoolVaultDeposit Percolator.Verify.TypedSameSlotPoolVaultWdSteps
open Percolator.Verify.TypedSameSlotPoolVaultWdBook Percolator.Verify.TypedSameSlotPoolVaultWdRights
open Percolator.Verify.TypedSameSlotPoolVaultWdCpi

private theorem wd_cpi_same_slot {p : Pool} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : Percolator.Verify.TypedVaultWithdrawExists.Accs} {payout mk nm : UInt64}
    {u t : SvmState} {b : TxSlotBundle c metas signers ix p.program 11}
    (hk : p.kind = .vault) (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict p.program
      (txSlotLayout c metas signers ix p.program hCpi bounds) hCpi)
    (inv : PoolLedger p c)
    (st : WdStaged p c metas signers ix hCpi a payout mk nm u t b) :
    timing p (commitTx c metas signers t) = timing p (commitTx c metas signers u) ∧
      ∀ r, rights p (commitTx c metas signers t) r ≤
        rights p (commitTx c metas signers u) r := by
  by_cases hp0 : payout = 0
  · have ht : t = u := vault_withdraw_zero_cpi_state (hp0 ▸ st.cpiRun)
    rw [ht]
    exact ⟨rfl, fun _ => Nat.le_refl _⟩
  · have positive : payout > 0 := UInt64.lt_iff_toNat_lt.mpr (by
      have hne : payout.toNat ≠ 0 := fun h => hp0 (UInt64.toNat_inj.mp h)
      have hz : (0 : UInt64).toNat = 0 := rfl
      omega)
    let L := txSlotLayout c metas signers ix p.program hCpi bounds
    let idx (j : Fin 11) : OriginalSlotIndex (txAccSpecs c metas signers) :=
      ⟨⟨j.val, by rw [txAccSpecs_length]
                  exact Nat.lt_of_lt_of_le j.isLt b.hLen⟩, b.hNonDup j (st.nd j)⟩
    have entryLengths := wd_entry_lengths (hCpi := hCpi) st.nd st.frame
    have capacity : L.Capacity u := by
      intro i
      rw [entryLengths i]
      exact Nat.le_add_right _ _
    obtain ⟨trailing, trails, trailLength, trailPath, trailSlots⟩ :=
      withdraw_trail_checked b st.nd st.bindings st.frame st.fitCount st.trailEq st.room st.hi
        positive st.cpiRun
    obtain ⟨accs, bump, staged, prep, stack, pointers, transfer, handlerStage, linkedStage⟩ :=
      withdraw_pos_payout_execution positive (by have := st.room
                                                 omega) st.hi st.cpiRun
    have low := stack.1
    have high := stack.2
    have slots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
        ∃ i, staged.readU64 (accs + k) = L.slotPtr i := by
      intro k member
      have hit : staged.readU64 (accs + k) ∈
          ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map
            (fun off => staged.readU64 (accs + off)) := List.mem_map.mpr ⟨k, member, rfl⟩
      rw [pointers] at hit
      have hb := st.bindings
      simp only [List.cons.injEq, and_true] at hb
      obtain ⟨_, _, _, dest, dex, pfl, auth, mint, dv, tok, _⟩ := hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with eq | eq | eq | eq | eq | eq | eq
      · exact ⟨idx 4, eq.trans dex⟩
      · exact ⟨idx 5, eq.trans pfl⟩
      · exact ⟨idx 6, eq.trans auth⟩
      · exact ⟨idx 3, eq.trans dest⟩
      · exact ⟨idx 7, eq.trans mint⟩
      · exact ⟨idx 8, eq.trans dv⟩
      · exact ⟨idx 9, eq.trans tok⟩
    have lengths (i : OriginalSlotIndex (txAccSpecs c metas signers)) :
        (staged.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i := by
      have before := takeover_stack_readback i Pubkey.zero false capacity prep
      have size := congrArg ByteArray.size before.2
      simp only [readChainAcctFromSlot_size] at size
      change (staged.readU64 (L.slotPtr i + ABI.accDataLenOffset)).toNat = _ at size
      have addr : L.lamportsPtr i + 8 = L.slotPtr i + ABI.accDataLenOffset := by
        change L.slotPtr i + ABI.accLamportsOffset + 8 = _
        rw [u64_add_assoc]
        rfl
      rw [addr, size]
      have entry : (u.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i := entryLengths i
      rw [addr] at entry
      exact entry
    obtain ⟨buf, called, wire, ok, scratch, opcode, _⟩ := withdraw_cpi_decode_trail
      (by have := st.room
          omega) (by have := st.hi
                     omega) slots trailing trailLength (takeover_trail_path_stack prep trailPath)
      trailSlots lengths transfer
    let call : CpiCallArgs := ⟨buf, buf + 280, 7 + nm, buf + 1136 + 56, 1⟩
    have cfg := wd_transfer_config a.percProg mk accs payout a.vault.keyPtr nm bump
      staged () t transfer
    have callCfg := takeover_call_config ok.run
    have noLinked : called.linkedCalleeProgs = [] := by
      rw [← callCfg.2.1, cfg.2]
      exact linkedStage.trans st.unlinked
    have direct : cpiModeOf called (call.inv called) = .direct := by
      simp only [cpiModeOf, noLinked, List.contains_nil, Bool.false_eq_true, ite_false]
    have stageHandler : staged.cpiHandler = hCpi := handlerStage.trans st.handler
    have callEnv : CpiAgaveTxStrict p.program L called.cpiHandler := by
      rw [scratch.handler, stageHandler]
      exact env
    have step : OriginalSlotCall L call called t := by
      apply originalSlot_call_of_wire wire _ ok direct callEnv.2
      intro v member
      rcases List.mem_append.mp member with base | extra
      · obtain ⟨k, hk0, rfl⟩ := List.mem_map.mp base
        exact slots k hk0
      · exact trailSlots v extra
    have reject : defaultCpiHandler called.mem (call.inv called) = (1, called.mem) := by
      have table := pointers
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at table
      have pfl := table.2.1
      have pflBinding : a.vaultPfl = b.slotPtr 5 := by
        have hb := st.bindings
        simp only [List.cons.injEq, and_true] at hb
        exact hb.2.2.2.2.2.1
      have infoLength : (expectedCpiInfo staged (call.infosPtr + 56) a.vaultPfl).dataLen ≠ 165 := by
        intro equal
        have nat := congrArg UInt64.toNat equal
        have hdr := (withdraw_pre_cpi_facts b st.nd st.frame).1 5
        have before := takeover_stack_readback (idx 5) Pubkey.zero false capacity prep
        have same := congrArg ByteArray.size before.2
        simp only [readChainAcctFromSlot_size] at same
        change (staged.readU64 (b.slotPtr 5 + ABI.accDataLenOffset)).toNat =
          (u.readU64 (b.slotPtr 5 + ABI.accDataLenOffset)).toNat at same
        apply st.pflSize
        change (staged.readU64 (a.vaultPfl + ABI.accDataLenOffset)).toNat = 165 at nat
        rw [pflBinding, same] at nat
        exact hdr.2.symm.trans nat
      apply wd_default_rejects_pfl wire.dataLen opcode
      · rw [wire.infos]
        change expectedCpiInfosList staged (buf + 280)
          ([staged.readU64 (accs + 0), staged.readU64 (accs + 8), staged.readU64 (accs + 16),
            staged.readU64 (accs + 24), staged.readU64 (accs + 32), staged.readU64 (accs + 40),
            staged.readU64 (accs + 48)] ++ trails) = _
        simp only [List.cons_append, List.nil_append, expectedCpiInfosList, pfl]
        rfl
      · exact infoLength
    have scratchFrame : MemStackOr staged called (fun _ => False) := by
      intro x outside
      apply scratch.agreeAccMem (by have := st.hi
                                    omega)
      exact Nat.le_of_not_gt (fun low0 => outside (Or.inl low0))
    have hPrepAll : MemStackOr u called (fun _ => False) := prep.trans_same scratchFrame
    have capCalled : L.Capacity called := originalSlot_capacity_of_stack_frame hPrepAll capacity
    refine wd_mid_to_post (hCpi := hCpi) hk bounds (wd_mid_pool hk inv st) ?_ ?_
    · intro i key exec ho
      have hU := takeover_stack_readback i key exec capacity hPrepAll
      have hT := takeover_one_cpi_owned_readback i key exec callEnv.1 step capCalled (hU.1.trans ho)
      exact ⟨hT.1.trans hU.1, hT.2.trans hU.2⟩
    · intro i key exec hno hyes
      have hU := takeover_stack_readback i key exec capacity hPrepAll
      exact takeover_one_cpi_assigned_zero i key exec callEnv.1 step capCalled reject
        (fun h => hno (hU.1.symm.trans h)) hyes

theorem vault_withdraw_step {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hk : p.kind = .vault) (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict p.program
      (txSlotLayout c metas signers ix p.program hCpi bounds) hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 3) (inv : PoolLedger p c) :
    let post := executeChainTxnWithCpi c p.program PercolatorVault.dispatch metas signers ix hCpi
    let fl := vaultStepFlow p c metas signers ix hCpi
    timing p post = timing p c ∧
      (∀ r, rights p post r + (if fl.receipt = r then fl.burn else 0) ≤ rights p c r) := by
  unfold executeChainTxnWithCpi vaultStepFlow
  dsimp only
  cases hdisp : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix p.program hCpi) with
  | err _ _ =>
      refine ⟨rfl, fun r => ?_⟩
      simp only [ite_self, Nat.add_zero]
      exact Nat.le_refl _
  | ok r t =>
      cases r
      have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix p.program hCpi bounds
      have hread := ChainLiveness.serializeTx_ix_readU8 c metas signers ix p.program bounds
        0 nonempty
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at hread
      have hrun := vault_dispatch_withdraw_run valid.parseIxOnly_valid
        (by simpa only [serializeTxWithCpi_readU8] using hread) hdisp
      obtain ⟨a, payout, mk, nm, u, b, st⟩ := wd_bookkeeping hk bounds inv hrun
      have hStRts := wd_staged_rights hk st
      have hCpi := wd_cpi_same_slot hk bounds env inv st
      refine ⟨hCpi.1.trans st.tim, fun r => ?_⟩
      have h0 : (metas[0]?).map TxAccMeta.key = some (b.key 0) := by
        have hlt : 0 < metas.length := Nat.lt_of_lt_of_le (by decide) b.hLen
        rw [List.getElem?_eq_getElem hlt]
        rfl
      have h1 : ((metas[1]?).map TxAccMeta.key).getD Pubkey.zero = b.key 1 := by
        have hlt : 1 < metas.length := Nat.lt_of_lt_of_le (by decide) b.hLen
        rw [List.getElem?_eq_getElem hlt]
        rfl
      have h2 : (metas[2]?).map TxAccMeta.key = some (b.key 2) := by
        have hlt : 2 < metas.length := Nat.lt_of_lt_of_le (by decide) b.hLen
        rw [List.getElem?_eq_getElem hlt]
        rfl
      have hle := hCpi.2 r
      have hst := hStRts r
      simp only [nonempty, true_and, h0, h1, h2, Option.some.injEq, opcode,
        show (3 : UInt8) ≠ 2 from by decide, ↓reduceIte]
      by_cases hm : b.key 0 = p.key ∧ b.key 2 = p.owner
      · simp only [hm, and_self, true_and, ↓reduceIte] at hst ⊢
        omega
      · simp only [hm, ↓reduceIte, ite_self, Nat.add_zero] at hst ⊢
        omega

theorem vault_dispatch_step {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hk : p.kind = .vault) (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict p.program
      (txSlotLayout c metas signers ix p.program hCpi bounds) hCpi)
    (prot : (timing p c).protectedPool) (inv : PoolLedger p c) :
    let post := executeChainTxnWithCpi c p.program PercolatorVault.dispatch metas signers ix hCpi
    let fl := vaultStepFlow p c metas signers ix hCpi
    timing p post = timing p c ∧
      (∀ r, rights p post r + (if fl.receipt = r then fl.burn else 0) ≤ rights p c r) := by
  by_cases hne : 0 < ix.size
  · by_cases h2 : byteArrayRead ix 0 = 2
    · have hdep := vault_deposit_step hk bounds env hne h2 prot inv
      have hburn : (vaultStepFlow p c metas signers ix hCpi).burn = 0 := by
        unfold vaultStepFlow
        cases PercolatorVault.dispatch ACC_MEM_LO
            (serializeTxWithCpi c metas signers ix p.program hCpi) with
        | err _ _ => rfl
        | ok _ _ =>
            dsimp only
            by_cases hcond : 0 < ix.size ∧ (metas[0]?).map TxAccMeta.key = some p.key ∧
                (metas[2]?).map TxAccMeta.key = some p.owner
            · simp only [hcond.1, hcond.2.1, hcond.2.2, and_self, h2, ↓reduceIte]
            · simp only [hcond, ↓reduceIte]
      refine ⟨hdep.1, fun r => ?_⟩
      rw [hburn, ite_self, Nat.add_zero]
      exact hdep.2 r
    · by_cases h3 : byteArrayRead ix 0 = 3
      · exact vault_withdraw_step hk bounds env hne h3 inv
      · exact vault_nonliq_step hk bounds env inv (Or.inr ⟨h2, h3⟩)
  · exact vault_nonliq_step hk bounds env inv (Or.inl (by omega))

end Percolator.Verify.TypedSameSlotPoolVaultWithdraw

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolVaultWithdraw."

#print axioms Percolator.Verify.TypedSameSlotPoolVaultWithdraw.vault_withdraw_step
#print axioms Percolator.Verify.TypedSameSlotPoolVaultWithdraw.vault_dispatch_step
