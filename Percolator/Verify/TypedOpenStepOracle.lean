import Percolator.Verify.TypedOpenStepSimpleOracle

namespace Percolator.Verify.TypedOpenStepOracle
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator TypedChainComposition TypedCoreNoninterference
open TypedSimpleSpecs AgaveAuto TxCommitFrame TypedSimpleWire
open TypedCoreExactRules TypedOpenOwnerScopedNi

/-- Real-step oracle funding, mark-snap, and ADL k-accumulator rule on the REAL
`(c, metas, signers, ix, cpi)`: a successful `handleUpdateOracle` updates the market at
`b.key 0` directly from `mktOf mPre` in `c` to `mktOf mPost` in `commitTx c metas signers sPost`
obeying `OracleRules` (mark snap within `maxMoveBps`, funding within `fundingCfg` cap,
and `KUpdate` with exact `gainK`/`lossK` ADL scaling). -/
theorem updateOracle_real_market_rule {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c metas signers ix)
    (hRun : LiveOp.updateOracle.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ (b : TxSlotBundle c metas signers ix w.progId 2) (mPre mPost : ChainAcct),
      c.accts (b.key 0) = some mPre ∧
      (commitTx c metas signers sPost).accts (b.key 0) = some mPost ∧
      OracleRules b.sPre ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat ix.size⟩
        (mktOf mPre) (mktOf mPost) := by
  obtain ⟨t, run, commit⟩ := simple_default_run (by simp) hRun
  rw [← commit]
  obtain ⟨b, mPre, hPre, _⟩ := (oracle_effect hB run).1
  obtain ⟨_, hSz, _, hWr, hVm, hMem⟩ := (oracle_effect hB run).2 b mPre hPre
  have hRoom : StackRoom b.tx.sPre 400 :=
    TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId
      defaultCpiHandler (k := 400) (by decide)
  have hNe : b.tx.sPre.stackSp - 40 ≠ 0 := by
    change STACK_MEM_HI - 40 ≠ 0
    decide
  obtain ⟨mkt, auth, ixS, pid, hUnp, hRule⟩ := oracle_funding_and_snap_rule hRoom hNe run
  obtain ⟨_, b', hMktEq, _, hIxEq, _⟩ := TypedAccounts.Lifecycle.UpdateOracleAccs.unpack_sound hB hUnp
  have hSlot0 : b'.tx.slotPtr 0 = b.tx.slotPtr 0 := rfl
  have hSpecsEq : b'.tx.specs = b.tx.specs := rfl
  subst hMktEq
  subst hIxEq
  have hAcctEq : b.tx.acct 0 = mPre := AgaveAuto.acctOrEmpty_eq_of_lookup hPre
  have hFits : Market.size.toNat ≤ (b.tx.acct 0).data.size := by
    rw [hAcctEq, hSz]
    exact Nat.le_refl _
  have hMktPre : Market.read b.tx.sPre (b.tx.dataPtr 0) = mktOf mPre := by
    rw [← hAcctEq]
    exact (Market.readBytes_eq_read_pre b.tx (b.allNonDup 0) hFits).symm
  have hHdr : AccMemUnchanged b.tx.sPre t (b.tx.slotPtr 0) 88 := by
    intro x hx
    apply (hMem x ?_).symm
    rintro (hStk | hIn)
    · have hLo : ACC_MEM_LO.toNat ≤ (b.tx.slotPtr 0).toNat := (b.tx.slot_info (b.allNonDup 0)).1
      have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
      have hXlo : (b.tx.slotPtr 0).toNat ≤ x.toNat := hx.1
      omega
    · have hDataEq : b.mktData = b.tx.slotPtr 0 + 88 := rfl
      have hV88 := FrameAuto.slot_spanValid
        (FrameAuto.slot_base_span (w := 88) (by simp [FrameAuto.slotSize, ABI.maxPermittedDataIncrease]))
        (b.allNonDup 0)
      have hAdd : (b.tx.slotPtr 0 + 88).toNat = (b.tx.slotPtr 0).toNat + 88 :=
        MathAuto.toNat_add_eq hV88.2
      have hXhi : x.toNat < (b.tx.slotPtr 0).toNat + 88 := hx.2
      have hXlo2 : (b.tx.slotPtr 0 + 88).toNat ≤ x.toNat := hDataEq ▸ hIn.1
      omega
  have rb := (readback_of_header ⟨b.allNonDup 0, hWr⟩ hHdr).1
  have hMktPost : mktOf ((commitTx c metas signers t).acctOrEmpty (b.tx.key 0)) =
      Market.read t (b.tx.dataPtr 0) :=
    rb.readStruct (svm_codec Market) hFits
  obtain ⟨mPost, hPost⟩ : ∃ mPost, (commitTx c metas signers t).accts (b.tx.key 0) = some mPost :=
    ⟨_, rb.lookup⟩
  have hPostOr : (commitTx c metas signers t).acctOrEmpty (b.tx.key 0) = mPost :=
    AgaveAuto.acctOrEmpty_eq_of_lookup hPost
  have hVix : SpanValid (afterAccsPtr ACC_MEM_LO b.tx.specs + 8) (UInt64.ofNat ix.size) := by
    have hv := b.tx.validInput
    have hAft : (afterAccsPtr ACC_MEM_LO b.tx.specs).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes b.tx.specs :=
      hv.accPtr_toNat (Nat.le_refl _)
    have hNw := hv.noWrap
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hNw8 : (afterAccsPtr ACC_MEM_LO b.tx.specs).toNat + (8 : UInt64).toNat < 2 ^ 64 := by
      rw [hAft, h8]
      omega
    have hAdd : (afterAccsPtr ACC_MEM_LO b.tx.specs + 8).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes b.tx.specs + 8 := by
      rw [MathAuto.toNat_add_eq hNw8, hAft, h8]
    have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    refine ⟨?_, ?_⟩
    · omega
    · omega
  refine ⟨b.tx, mPre, mPost, hPre, hPost, ?_⟩
  rw [← hMktPre, ← hPostOr, hMktPost]
  exact hRule (hSlot0 ▸ hVm) (hSpecsEq ▸ hVix)

theorem updateOracle_open_data_unchanged {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct}
    {sPost : SvmState} {hCpi : VerifyCpiHandler}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey) (hPre : c.accts pKey = some pre)
    (hB : AgaveTxBounds c metas signers ix)
    (hRun : LiveOp.updateOracle.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ after : ChainAcct, (commitTx c metas signers sPost).accts pKey = some after ∧
      after.owner = pre.owner ∧ after.data = pre.data := by
  obtain ⟨t, run, commit⟩ := simple_default_run (by simp) hRun
  rw [← commit]
  obtain ⟨b, a, ha, _⟩ := (oracle_effect hB run).1
  obtain ⟨_, sz, _, _, _, mem⟩ := (oracle_effect hB run).2 b a ha
  have hNe : pKey ≠ b.tx.key 0 := by
    obtain ⟨old, hOld, live, _⟩ := hOpen
    intro eq
    have hEq := Option.some.inj ((eq ▸ hOld).symm.trans ha)
    exact (by decide : Market.size.toNat ≠ portfolioLayout.totalSize.toNat) (sz.symm.trans (hEq ▸ live.2.1))
  have frame : MemStackOr b.tx.sPre t (b.tx.inDirtyDataSlots [0]) :=
    mem.weaken fun _ hx => in_slot_dirty (b.allNonDup 0) (by simp) ha sz hx
  have hUnch := b.tx.commitTx_untouched_of_memStackOr rfl
    (frame.weaken fun _ => b.tx.inDirtyDataSlots_sub_inDirtySlots)
    (fun i _ same hMem => by
      have hi : i = 0 := Fin.ext (List.mem_singleton.mp hMem)
      exact hNe (same.symm.trans (congrArg b.tx.key hi)))
    (fun hMiss => by simp [hPre] at hMiss)
  exact ⟨pre, hUnch.trans hPre, rfl, rfl⟩

#print axioms updateOracle_real_market_rule
#print axioms updateOracle_open_data_unchanged
end Percolator.Verify.TypedOpenStepOracle

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepOracle."
