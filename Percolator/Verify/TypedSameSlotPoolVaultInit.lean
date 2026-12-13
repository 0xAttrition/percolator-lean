import Percolator.Verify.TypedSameSlotPoolVaultInitSplit

/-!
Same-slot timing and withdrawal-rights preservation for `PercolatorVault`
Op 0 (`InitVault`) for Issue #138.
-/

namespace Percolator.Verify.TypedSameSlotPoolVaultInit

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
open Percolator.Verify.TypedSameSlotPoolVaultInitSplit

theorem vault_init_step {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (hk : p.kind = .vault) (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict p.program
      (txSlotLayout c metas signers ix p.program hCpi bounds) hCpi)
    (inv : PoolLedger p c)
    (run : handleInitVault ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix p.program hCpi) = .ok () t) :
    timing p (commitTx c metas signers t) = timing p c ∧
      (∀ r, rights p (commitTx c metas signers t) r ≤ rights p c r) := by
  let pre := serializeTxWithCpi c metas signers ix p.program hCpi
  let L := txSlotLayout c metas signers ix p.program hCpi bounds
  obtain ⟨fresh, payer, dex, pfl, auth, fee, core, matcher, slice, pid, delay, s,
    parsed, vlen, zero, count, fill, cpi⟩ := init_split run
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix p.program hCpi bounds
  obtain ⟨_, cnt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl,
    nd0, nd1, nd2, nd3, nd4, nd5, nd6, nd7⟩ := valid.parseStrict8_ok parsed
  let b : TxSlotBundle c metas signers ix p.program 8 := {
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using cnt
    hNonDup := by
      intro i _
      have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
          i.val = 6 ∨ i.val = 7 := by omega
      rcases cases with eq | eq | eq | eq | eq | eq | eq | eq
      · simpa only [eq] using nd0
      · simpa only [eq] using nd1
      · simpa only [eq] using nd2
      · simpa only [eq] using nd3
      · simpa only [eq] using nd4
      · simpa only [eq] using nd5
      · simpa only [eq] using nd6
      · simpa only [eq] using nd7 }
  have nd : ∀ i : Fin 8, b.nonDup i = true := fun _ => rfl
  let idx (j : Fin 8) : OriginalSlotIndex (txAccSpecs c metas signers) :=
    ⟨⟨j.val, by rw [txAccSpecs_length]
                exact Nat.lt_of_lt_of_le j.isLt b.hLen⟩, b.hNonDup j (nd j)⟩
  have len0 : b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = PvOff.size := by
    simpa only [serializeTxWithCpi_readU64, TxSlotBundle.sPre, TxSlotBundle.slotPtr,
      TxSlotBundle.specs] using vlen
  have vspan : SpanValid (b.dataPtr 0) PvOff.size := b.slot_dataSpanValid_of_eq (nd 0) len0
  obtain ⟨fillFrame, spS, hdlS, lnkS⟩ := init_fill_frame vspan count fill
  have win (j : Fin 8) : AccWindow (b.slotPtr j.val) := by
    change AccWindow (L.slotPtr (idx j))
    exact ⟨L.above (idx j), by have := L.fits (idx j)
                               omega⟩
  obtain ⟨buf, u, wire, ok, scratch⟩ := vault_init_wire (by rw [spS]
                                                            change 337 ≤ STACK_MEM_HI.toNat
                                                            decide)
    (by rw [spS]
        exact Nat.le_refl _) (by intro a ha
                                 simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                                 rcases ha with rfl | rfl | rfl
                                 · exact win 2
                                 · exact win 3
                                 · exact win 4) cpi
  let call : CpiCallArgs := ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩
  have stackPrep : MemStackOr s u (fun _ => False) := fun x hx =>
    wire.above x (by have hsp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat := by rw [spS]
                                                                           exact Nat.le_refl _
                     have := Nat.le_of_not_gt (fun h => hx (Or.inl h))
                     omega)
  have envU : CpiAgaveTxStrict p.program L u.cpiHandler := scratch.handler ▸ hdlS ▸ env
  have direct : cpiModeOf u (call.inv u) = .direct := by
    have cfg := init_cpi_config _ _ _ _ _ _ s () t cpi
    have callCfg := takeover_call_config ok.run
    have hlnk : u.linkedCalleeProgs = [] := by
      rw [← callCfg.2.1, cfg.2, lnkS]
      rfl
    simp only [cpiModeOf, hlnk, List.contains_nil, Bool.false_eq_true, ite_false]
  have step : OriginalSlotCall L call u t := originalSlot_call_of_wire wire (by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨idx 2, rfl⟩
    · exact ⟨idx 3, rfl⟩
    · exact ⟨idx 4, rfl⟩) ok direct envU.2
  have capPre : L.Capacity pre := txSlotLayout_capacity c metas signers ix p.program hCpi bounds
  have fillClean : ∀ i : OriginalSlotIndex (txAccSpecs c metas signers),
      ∀ x, L.inWindow i x → (i = idx 0 → ¬ inSpan (b.dataPtr 0) PvOff.size x) →
        s.mem x = pre.mem x := by
    intro i x hx hout
    apply fillFrame x
    rintro (hstk | hdat)
    · exact Nat.not_lt_of_ge (Nat.le_trans (L.above i) hx.1) hstk
    · by_cases hi : i = idx 0
      · exact hout hi hdat
      · have hwin0 : L.inWindow (idx 0) x := by
          have hdp : (b.dataPtr 0).toNat = (L.slotPtr (idx 0)).toNat + 88 := L.dataPtr_toNat (idx 0)
          unfold OriginalSlotLayout.inWindow OriginalSlotLayout.capacity
          unfold inSpan at hdat
          change (b.dataPtr 0).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr 0).toNat + 304 at hdat
          omega
        exact L.window_disjoint (Ne.symm hi) hwin0 hx
  have hdrS (i : OriginalSlotIndex (txAccSpecs c metas signers)) :
      s.readU64 (L.lamportsPtr i + 8) = pre.readU64 (L.lamportsPtr i + 8) ∧
      readPubkey s (L.ownerPtr i) = readPubkey pre (L.ownerPtr i) := by
    have hfits := L.fits i
    have hdp0 : (b.dataPtr 0).toNat = (L.slotPtr (idx 0)).toNat + 88 := L.dataPtr_toNat (idx 0)
    have hhdr : ∀ x, (L.slotPtr i).toNat ≤ x.toNat → x.toNat < (L.slotPtr i).toNat + 88 →
        s.mem x = pre.mem x := by
      intro x hlo hhi
      apply fillClean i x ⟨hlo, by unfold OriginalSlotLayout.capacity
                                   omega⟩
      intro hi hit
      subst i
      unfold inSpan at hit
      change (b.dataPtr 0).toNat ≤ x.toNat ∧ _ at hit
      omega
    refine ⟨readU64_eq_of_memEqRange (by rw [L.lengthPtr_toNat]
                                         omega) (fun x hx => by
      unfold inSpan at hx
      rw [L.lengthPtr_toNat] at hx
      change _ ≤ _ ∧ _ < _ + (8 : Nat) at hx
      exact hhdr x (by omega) (by omega)),
      readPubkey_eq_of_memEqRange (by rw [L.ownerPtr_toNat]
                                      omega) (fun x hx => by
        unfold inSpan at hx
        rw [L.ownerPtr_toNat] at hx
        change _ ≤ _ ∧ _ < _ + (32 : Nat) at hx
        exact hhdr x (by omega) (by omega))⟩
  have capS : L.Capacity s := fun i => (congrArg UInt64.toNat (hdrS i).1).symm ▸ capPre i
  have capU : L.Capacity u := originalSlot_capacity_of_stack_frame stackPrep capS
  have hentry := vault_same_slot_of_entry_commit (p := p) (hCpi := hCpi) bounds
  obtain ⟨keys, dead, invLed⟩ := vault_live_of_ledger hk inv
  have entryInv : PoolLedger p (commitTx c metas signers pre) := by
    unfold PoolLedger
    simp only [hk]
    exact ⟨keys, dead, takeover_entry_commit_preserves bounds invLed⟩
  have hzero0 : ∀ k exec, byteArrayReadU32 (readChainAcctFromSlot pre k (L.slotPtr (idx 0))
      exec).data 0 = 0 := by
    intro k exec
    have hszPre : (pre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset)).toNat = PvOff.size.toNat :=
      congrArg UInt64.toNat vlen
    change byteArrayReadU32 (readByteArray pre (b.dataPtr 0)
      (pre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset)).toNat) 0 = 0
    rw [hszPre, byteArrayReadU32_readByteArray pre (b.dataPtr 0) PvOff.size.toNat 0 (by decide)
      (by have := vspan.2
          omega)]
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, pre, TxSlotBundle.dataPtr,
      TxSlotBundle.slotPtr, TxSlotBundle.specs] using zero
  have hbridge : timing p (commitTx c metas signers t) =
      timing p (commitTx c metas signers pre) ∧
      (∀ r, rights p (commitTx c metas signers t) r ≤
        rights p (commitTx c metas signers pre) r) := by
    apply vault_same_slot_of_takeover_eq (c := commitTx c metas signers pre)
      (post := commitTx c metas signers t) hk rfl entryInv
    · intro key a old owner hmag
      by_cases wr : metaIsWritable metas key = true
      · obtain ⟨j, hj, keyEq, ndj, lookup⟩ := commitTx_writable_slot c metas signers pre wr
        let i : OriginalSlotIndex (txAccSpecs c metas signers) :=
          ⟨⟨j, by simpa only [txAccSpecs_length] using hj⟩, ndj⟩
        have same : readChainAcctFromSlot pre key (L.slotPtr i) (c.acctOrEmpty key).executable =
            a := Option.some.inj (lookup.symm.trans old)
        have hne0 : i ≠ idx 0 := by
          intro hi
          have hm0 : byteArrayReadU32 a.data 0 = 0 := by
            rw [← same, hi]
            exact hzero0 key (c.acctOrEmpty key).executable
          exact hmag hm0
        have hkeepS : (readChainAcctFromSlot s key (L.slotPtr i)
            (c.acctOrEmpty key).executable).owner = a.owner ∧
            (readChainAcctFromSlot s key (L.slotPtr i)
              (c.acctOrEmpty key).executable).data = a.data := by
          rw [← same]
          exact originalSlot_protected_readback i key _ capPre (fun x hx _ =>
            fillClean i x hx (fun h0 => False.elim (hne0 h0)))
        have hkeepU := takeover_stack_readback i key (c.acctOrEmpty key).executable capS stackPrep
        have hkeepT := takeover_one_cpi_owned_readback i key (c.acctOrEmpty key).executable
          envU.1 step capU (hkeepU.1.trans (hkeepS.1.trans owner))
        exact ⟨_, commitTx_writable_at_slot c metas signers t wr hj keyEq ndj,
          TakeoverAccountEq.of_data (hkeepT.1.trans (hkeepU.1.trans hkeepS.1))
            (hkeepT.2.trans (hkeepU.2.trans hkeepS.2))⟩
      · have ro := Bool.eq_false_iff.mpr wr
        rw [commitTx_readOnly_eq c metas signers pre ro] at old
        exact ⟨a, (commitTx_readOnly_eq c metas signers t ro).trans old,
          TakeoverAccountEq.of_data rfl rfl⟩
    · intro key bpost post owner
      by_cases wr : metaIsWritable metas key = true
      · obtain ⟨j, hj, keyEq, ndj, lookup⟩ := commitTx_writable_slot c metas signers t wr
        let i : OriginalSlotIndex (txAccSpecs c metas signers) :=
          ⟨⟨j, by simpa only [txAccSpecs_length] using hj⟩, ndj⟩
        have same : readChainAcctFromSlot t key (L.slotPtr i) (c.acctOrEmpty key).executable =
            bpost := Option.some.inj (lookup.symm.trans post)
        by_cases hi : i = idx 0
        · rw [hi] at same
          by_cases hown0 : readPubkey pre (L.ownerPtr (idx 0)) = p.program
          · right
            right
            have hkeepU := takeover_stack_readback (idx 0) key (c.acctOrEmpty key).executable
              capS stackPrep
            have hkeepT := takeover_one_cpi_owned_readback (idx 0) key
              (c.acctOrEmpty key).executable envU.1 step capU
              (hkeepU.1.trans ((hdrS (idx 0)).2.trans hown0))
            rw [← same, hkeepT.2, hkeepU.2, readChainAcctFromSlot_size]
            have hlenS : s.readU64 (L.slotPtr (idx 0) + ABI.accDataLenOffset) = PvOff.size := by
              have hl := (hdrS (idx 0)).1
              have hslot0 : L.slotPtr (idx 0) = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 :=
                rfl
              change s.readU64 (L.slotPtr (idx 0) + ABI.accLamportsOffset + 8) =
                pre.readU64 (L.slotPtr (idx 0) + ABI.accLamportsOffset + 8) at hl
              rw [u64_add_assoc, show ABI.accLamportsOffset + 8 = ABI.accDataLenOffset from rfl] at hl
              rw [hslot0] at hl ⊢
              exact hl.trans vlen
            rw [hlenS]
            decide
          · right
            left
            have hkeepU := takeover_stack_readback (idx 0) key (c.acctOrEmpty key).executable
              capS stackPrep
            have hzero := takeover_one_cpi_assigned_zero (idx 0) key (c.acctOrEmpty key).executable
              envU.1 step capU
              (default_one_byte_rejects wire.dataLen)
              (fun h => hown0 ((hdrS (idx 0)).2.symm.trans (hkeepU.1.symm.trans h)))
              (by change (readChainAcctFromSlot t key (L.slotPtr (idx 0))
                    (c.acctOrEmpty key).executable).owner = p.program
                  rw [same, owner])
            rwa [same] at hzero
        · by_cases hown : readPubkey pre (L.ownerPtr i) = p.program
          · left
            have hkeepS := originalSlot_protected_readback i key (c.acctOrEmpty key).executable
              capPre (fun x hx _ => fillClean i x hx (fun h0 => False.elim (hi h0)))
            have hkeepU := takeover_stack_readback i key (c.acctOrEmpty key).executable
              capS stackPrep
            have hkeepT := takeover_one_cpi_owned_readback i key (c.acctOrEmpty key).executable
              envU.1 step capU
              (hkeepU.1.trans (hkeepS.1.trans hown))
            refine ⟨_, commitTx_writable_at_slot c metas signers pre wr hj keyEq ndj, hown, ?_⟩
            rw [← same]
            exact TakeoverAccountEq.of_data (hkeepT.1.trans (hkeepU.1.trans hkeepS.1))
              (hkeepT.2.trans (hkeepU.2.trans hkeepS.2))
          · right
            left
            have hkeepU := takeover_stack_readback i key (c.acctOrEmpty key).executable
              capS stackPrep
            have hzero := takeover_one_cpi_assigned_zero i key (c.acctOrEmpty key).executable
              envU.1 step capU
              (default_one_byte_rejects wire.dataLen)
              (fun h => hown ((hdrS i).2.symm.trans (hkeepU.1.symm.trans h)))
              (by change (readChainAcctFromSlot t key (L.slotPtr i)
                    (c.acctOrEmpty key).executable).owner = p.program
                  rw [same, owner])
            rwa [same] at hzero
      · have ro := Bool.eq_false_iff.mpr wr
        rw [commitTx_readOnly_eq c metas signers t ro] at post
        exact Or.inl ⟨bpost, (commitTx_readOnly_eq c metas signers pre ro).trans post, owner,
          TakeoverAccountEq.of_data rfl rfl⟩
  exact ⟨hbridge.1.trans hentry.1,
    fun r => Nat.le_trans (hbridge.2 r) (Nat.le_of_eq (hentry.2 r))⟩

end Percolator.Verify.TypedSameSlotPoolVaultInit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolVaultInit."

#print axioms Percolator.Verify.TypedSameSlotPoolVaultInit.vault_init_step
