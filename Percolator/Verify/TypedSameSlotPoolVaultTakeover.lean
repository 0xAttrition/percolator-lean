import Percolator.Verify.TypedSameSlotPoolVaultPres

/-!
Same-slot timing and withdrawal-rights preservation for `PercolatorVault`
Op 4 (`VaultTakeoverLiquidate`) for Issue #138.
-/

namespace Percolator.Verify.TypedSameSlotPoolVaultTakeover

open LeanSVM LeanSVM.Verify Percolator
open LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault
open Percolator.Verify.TypedShareLedgerVaultOps
open Percolator.Verify.TypedShareLedgerVaultTakeover
open Percolator.Verify.TypedShareLedgerVaultTakeoverCommit
open Percolator.Verify.TypedSameSlotPoolTypes
open Percolator.Verify.TypedSameSlotPoolTrace
open Percolator.Verify.TypedSameSlotPoolVaultPres

private theorem takeover_calls_same_slot {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {u t : SvmState} (hk : p.kind = .vault) (bounds : AgaveTxBounds c metas signers ix)
    (inv : PoolLedger p c)
    (counterSlot : OriginalSlotIndex (txAccSpecs c metas signers))
    (calls : TakeoverCalls (txSlotLayout c metas signers ix p.program hCpi bounds) p.program
      (serializeTxWithCpi c metas signers ix p.program hCpi) u)
    (counter : MemStackOr u t
      (inSpan ((txSlotLayout c metas signers ix p.program hCpi bounds).dataPtr counterSlot +
        PvOff.totalTakeoverFees) 16)) :
    timing p (commitTx c metas signers t) = timing p c ∧
      (∀ r, rights p (commitTx c metas signers t) r ≤ rights p c r) := by
  let L := txSlotLayout c metas signers ix p.program hCpi bounds
  let pre := serializeTxWithCpi c metas signers ix p.program hCpi
  have cap : L.Capacity pre := txSlotLayout_capacity c metas signers ix p.program hCpi bounds
  have capU := calls.capacity cap
  obtain ⟨keys, dead, invLed⟩ := vault_live_of_ledger hk inv
  have entryInv : PoolLedger p (commitTx c metas signers pre) := by
    unfold PoolLedger
    simp only [hk]
    exact ⟨keys, dead, takeover_entry_commit_preserves bounds invLed⟩
  have hbridge := vault_same_slot_of_slot_bridge hk bounds entryInv (t := t)
    (fun i key exec owner =>
      let keep := calls.owned cap i key exec owner
      (TakeoverAccountEq.of_data keep.1 keep.2).trans
        (takeover_counter_readback counterSlot i key exec capU counter))
    (fun i key exec before after =>
      let eq := takeover_counter_readback counterSlot i key exec capU counter
      eq.magic.trans (calls.assigned_zero cap i key exec before (eq.owner.symm.trans after)))
  have hentry := vault_same_slot_of_entry_commit (p := p) (hCpi := hCpi) bounds
  exact ⟨hbridge.1.trans hentry.1, fun r => Nat.le_trans (hbridge.2 r) (Nat.le_of_eq (hentry.2 r))⟩

theorem vault_takeover_step {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (hk : p.kind = .vault) (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict p.program
      (txSlotLayout c metas signers ix p.program hCpi bounds) hCpi)
    (inv : PoolLedger p c)
    (run : handleVaultTakeoverLiquidate ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix p.program hCpi) = .ok () t) :
    timing p (commitTx c metas signers t) = timing p c ∧
      (∀ r, rights p (commitTx c metas signers t) r ≤ rights p c r) := by
  let pre := serializeTxWithCpi c metas signers ix p.program hCpi
  let L := txSlotLayout c metas signers ix p.program hCpi bounds
  have ample : 100000 ≤ STACK_MEM_HI.toNat := by decide
  have initSp : pre.stackSp.toNat = STACK_MEM_HI.toNat := rfl
  obtain ⟨v, pfl, perc, fee, victim, trail, accs, qty, vk, count, mid, gap, preFee, preRaw,
    bump, postFee, s0, s1, s2, s3, entry, countEq, prefixStack, trailing, pointers, prep,
    handler0, linked0, marketSize, liquidate, feeRun, sweep, finish⟩ :=
    takeover_handler_commit_phases (by change 256 ≤ pre.stackSp.toNat
                                       omega) (Nat.le_of_eq initSp) run
  obtain ⟨b, nd, fixed, countLength⟩ := takeover_entry_bundle bounds entry
  change [v, entry.amm, entry.dex, entry.market, victim, fee, entry.mint, entry.dexVault,
      entry.token, pfl, entry.auth, perc, entry.feed] =
    [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5,
      b.slotPtr 6, b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10, b.slotPtr 11,
      b.slotPtr 12] at fixed
  simp only [List.cons.injEq, and_true] at fixed
  obtain ⟨vEq, ammEq, dexEq, marketEq, victimEq, feeEq, mintEq, dvEq, tokenEq, pflEq, authEq,
    percEq, feedEq⟩ := fixed
  let idx (j : Fin 13) : OriginalSlotIndex (txAccSpecs c metas signers) :=
    ⟨⟨j.val, by rw [txAccSpecs_length]
                exact Nat.lt_of_lt_of_le j.isLt b.hLen⟩, b.hNonDup j (nd j)⟩
  have slot (j : Fin 13) : b.slotPtr j.val = L.slotPtr (idx j) := rfl
  have window (j : Fin 13) : AccWindow (b.slotPtr j.val) := by
    rw [slot]
    refine ⟨L.above _, ?_⟩
    have := L.fits (idx j)
    omega
  have cap : L.Capacity pre := txSlotLayout_capacity c metas signers ix p.program hCpi bounds
  have low0 : pre.stackSp.toNat - 200 ≤ s0.stackSp.toNat := prefixStack.1
  have high0 : s0.stackSp.toNat ≤ pre.stackSp.toNat := prefixStack.2
  have minimum := b.hLen
  have room0 : 1929 ≤ s0.stackSp.toNat := by omega
  have hi0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  have slots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      ∃ i, s0.readU64 (accs + k) = L.slotPtr i := by
    intro k member
    have hit : s0.readU64 (accs + k) ∈
        ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64).map
          (fun off => s0.readU64 (accs + off)) := List.mem_map.mpr ⟨k, member, rfl⟩
    rw [pointers] at hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with eq | eq | eq | eq | eq | eq | eq | eq | eq
    · exact ⟨idx 2, eq.trans dexEq⟩
    · exact ⟨idx 3, eq.trans marketEq⟩
    · exact ⟨idx 4, eq.trans victimEq⟩
    · exact ⟨idx 5, eq.trans feeEq⟩
    · exact ⟨idx 6, eq.trans mintEq⟩
    · exact ⟨idx 7, eq.trans dvEq⟩
    · exact ⟨idx 8, eq.trans tokenEq⟩
    · exact ⟨idx 9, eq.trans pflEq⟩
    · exact ⟨idx 10, eq.trans authEq⟩
  have windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      AccWindow (s0.readU64 (accs + k)) := by
    intro k member
    obtain ⟨i, eq⟩ := slots k member
    rw [eq]
    exact ⟨L.above i, by have := L.fits i
                         omega⟩
  have countNat : count.toNat = metas.length - 13 := by
    rw [countEq, u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp entry.enough.1)]
    simpa only [UInt64.reduceToNat] using congrArg (fun n => n - 13) countLength
  have countFit : 13 + count.toNat ≤ (txAccSpecs c metas signers).length := by
    rw [countNat, txAccSpecs_length]
    omega
  have trailEq : 0 < count → trail = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 13 := by
    intro positive
    rcases trailing with ⟨_, cursor⟩ | ⟨zero, _⟩
    · have original := b.nextCursor_at_cpi hCpi (i := 12) (by omega)
      have current := takeover_cursor_stack prep (window 12) original
      change AccountView.nextCursor (b.slotPtr 12) s0 = .ok (b.slotPtr 13) s0 at current
      rw [feedEq, current] at cursor
      exact (SvmStep.ok.inj cursor).1.symm
    · exact False.elim (zero positive)
  have checked := takeover_liquidate_trail_checked
    (serializeTxWithCpi_valid_input_of_bounds c metas signers ix p.program hCpi bounds)
    prep 13 countFit trailEq room0 hi0 windows liquidate
  let full := mkCanonBundle (progId := p.program) bounds (Nat.le_refl metas.length)
  have trailNd (j : Fin metas.length) (low : 13 ≤ j.val) (high : j.val < 13 + count.toNat) :
      full.nonDup j = true := by
    have nondup := checked.2 j.val low high
    simp only [full, mkCanonBundle, Bool.not_eq_true']
    exact nondup
  let trails := (List.range' 13 count.toNat).map full.slotPtr
  have trailLength : trails.length = count.toNat := by
    simp only [trails, List.length_map, List.length_range']
  have trailSlots : ∀ a ∈ trails, ∃ i, a = L.slotPtr i :=
    takeover_bundle_trail_slots full hCpi 13 count.toNat
      (by simpa only [txAccSpecs_length] using countFit) trailNd
  have path : TakeoverTrailPath s0 trail trails := by
    by_cases positive : 0 < count
    · rw [trailEq positive]
      exact takeover_trail_path_stack prep (takeover_bundle_trail_path full hCpi 13 count.toNat
        (by simpa only [txAccSpecs_length] using countFit) trailNd)
    · have zero : count.toNat = 0 := by
        have le := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp positive)
        change count.toNat ≤ 0 at le
        omega
      simp only [trails, zero, List.range'_zero, List.map_nil]
      exact .nil _
  have fields := pointers
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at fields
  have marketPtr := fields.2.1
  have readback := takeover_stack_readback (idx 3) Pubkey.zero false cap prep
  have lengthEq := congrArg ByteArray.size readback.2
  simp only [readChainAcctFromSlot_size] at lengthEq
  have lengthWord := UInt64.toNat_inj.mp lengthEq
  change s0.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) =
    pre.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) at lengthWord
  have marketLen : s0.readU64 (s0.readU64 (accs + 8) + ABI.accDataLenOffset) = MktOff.size := by
    rw [marketPtr, marketEq, lengthWord]
    simpa only [marketEq] using marketSize
  have env0 : CpiAgaveTxStrict p.program L s0.cpiHandler := handler0 ▸ env
  have unlinked0 : s0.linkedCalleeProgs = [] := linked0.trans rfl
  obtain ⟨calls1, stack1, handler1, linked1⟩ := takeover_liquidate_calls env0 unlinked0 room0 hi0
    slots checked.1 trailLength path trailSlots marketLen liquidate
  have low1 := stack1.1
  have high1 := stack1.2
  obtain ⟨feeFrame, feeStack⟩ := takeover_fee_check_stack (by omega) (by omega) feeRun
  have feeCfg := takeover_fee_config fee victim.dataPtr mid gap preFee preRaw s1 postFee s2 feeRun
  have low2 := feeStack.1
  have high2 := feeStack.2
  have vaultSpan : SpanValid v.dataPtr PvOff.size := by
    rw [vEq]
    apply b.slot_dataSpanValid_of_eq (nd 0)
    have len : (b.sPreCpi hCpi).readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = PvOff.size := by
      simpa only [TxSlotBundle.sPreCpi, vEq] using entry.size
    simpa using (b.sPreCpi_readU64 hCpi (b.slotPtr 0 + ABI.accDataLenOffset)).symm.trans len
  have vaultData : v.dataPtr = L.dataPtr (idx 0) := by
    rw [vEq]
    simpa only [OriginalSlotLayout.dataPtr, Fin.val_zero] using congrArg AccountView.dataPtr (slot 0)
  rcases sweep with ⟨gained, accs7, u, sweepPrep, deposit⟩ | ⟨noGain, same⟩
  · obtain ⟨sweepFrame, sweepStack, sweepPointers⟩ :=
      takeover_sweep_accounts_stack (by omega) (by omega) sweepPrep
    have sweepCfg := takeover_sweep_config entry.dex pfl entry.auth fee entry.mint entry.dexVault
      entry.token s2 accs7 u sweepPrep
    have lowU := sweepStack.1
    have highU := sweepStack.2
    have envU : CpiAgaveTxStrict p.program L u.cpiHandler := by
      rw [sweepCfg.1, feeCfg.1, handler1]
      exact env0
    have unlinkedU : u.linkedCalleeProgs = [] := by
      rw [sweepCfg.2, feeCfg.2, linked1]
      exact unlinked0
    have sweepSlots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
        ∃ i, u.readU64 (accs7 + k) = L.slotPtr i := by
      intro k member
      have hit : u.readU64 (accs7 + k) ∈
          ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map (fun off => u.readU64 (accs7 + off)) :=
        List.mem_map.mpr ⟨k, member, rfl⟩
      rw [sweepPointers] at hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with eq | eq | eq | eq | eq | eq | eq
      · exact ⟨idx 2, eq.trans dexEq⟩
      · exact ⟨idx 9, eq.trans pflEq⟩
      · exact ⟨idx 10, eq.trans authEq⟩
      · exact ⟨idx 5, eq.trans feeEq⟩
      · exact ⟨idx 6, eq.trans mintEq⟩
      · exact ⟨idx 7, eq.trans dvEq⟩
      · exact ⟨idx 8, eq.trans tokenEq⟩
    obtain ⟨calls2, stack2, _, _⟩ := takeover_deposit_calls envU unlinkedU (by omega) (by omega)
      sweepSlots deposit
    have high3 := stack2.2
    have counter := takeover_finish_frame vaultSpan (by omega) finish
    have counterFrame : MemStackOr s3 t (inSpan (L.dataPtr (idx 0) + PvOff.totalTakeoverFees) 16) := by
      simpa only [vaultData] using counter
    exact takeover_calls_same_slot hk bounds inv (idx 0)
      (.seq (.stack prep) (.seq calls1 (.seq (.stack feeFrame) (.seq (.stack sweepFrame) calls2))))
      counterFrame
  · subst s3
    have counter := takeover_finish_frame vaultSpan (by omega) finish
    have counterFrame : MemStackOr s2 t (inSpan (L.dataPtr (idx 0) + PvOff.totalTakeoverFees) 16) := by
      simpa only [vaultData] using counter
    exact takeover_calls_same_slot hk bounds inv (idx 0)
      (.seq (.stack prep) (.seq calls1 (.stack feeFrame))) counterFrame

end Percolator.Verify.TypedSameSlotPoolVaultTakeover

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolVaultTakeover."

#print axioms Percolator.Verify.TypedSameSlotPoolVaultTakeover.vault_takeover_step
