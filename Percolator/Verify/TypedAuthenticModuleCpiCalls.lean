import Percolator.Verify.TypedAuthenticModuleCpiStage

/-!
`CpiCallsWithin WellFormedCorePoolCpi` derivations for `InsuranceModule.cpiDepositInsurance` and
`InsuranceModule.cpiWithdrawInsurance` on any 10 non-dup `ValidSerializedInput` slots.
-/
namespace Percolator.Verify.TypedAuthenticModuleCpiCalls

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiStaging
open Percolator Percolator.InsuranceModule Percolator.Verify.TypedAuthenticCorePoolFrame
open Percolator.Verify.TypedAuthenticCorePoolCpi Percolator.Verify.TypedAuthenticModuleCpiStage
open Percolator.Verify.TypedCorePoolHistoryProjection Percolator.Verify.TypedGovernanceSpecs
open WireAuto.CpiBufAuto (inAccMem)

/-- Any `CpiHandlerFree` action preserves `cpiHandler`. -/
theorem cpiHandler_eq_of_free {α : Type} {m : SolanaM α} {s t : SvmState} {v : α}
    (hf : CpiHandlerFree m) (hm : m s = .ok v t) : t.cpiHandler = s.cpiHandler := by
  have h := hf s.cpiHandler s t v hm
  have hs : { s with cpiHandler := s.cpiHandler } = s := by
    cases s
    rfl
  rw [hs, hm] at h
  have hst : { t with cpiHandler := s.cpiHandler } = t := (SvmStep.ok.inj h).2.symm
  exact (congrArg SvmState.cpiHandler hst).symm

/-- `sysInvokeSignedC` always preserves `cpiHandler`. -/
theorem sysInvokeSignedC_cpiHandler {ix infos n seeds ns rc : UInt64} {s t : SvmState}
    (h : sysInvokeSignedC ix infos n seeds ns s = .ok rc t) : t.cpiHandler = s.cpiHandler := by
  unfold sysInvokeSignedC at h
  dsimp only at h
  generalize decodeCpiInvocation s.mem ix infos n seeds ns
    s.callerProgramId s.txDataAllocated s.callerSlotPrivileges = inv at h
  by_cases c0 : (ix == 0 || (n != 0 && infos == 0) || decide (n > 255)) = true
  · rw [ite_eq_left c0] at h
    cases h
  rw [ite_eq_right c0] at h
  by_cases c1 : (!cpiPrivilegesValid s.mem inv || !cpiAccountInfosValid inv) = true
  · rw [ite_eq_left c1] at h
    cases h
  rw [ite_eq_right c1] at h
  by_cases c2 : (s.cpiBaselineMem.isSome &&
      !cpiDirectDiffValid (s.cpiBaselineMem.getD s.mem) s.mem s.callerProgramId s.cpiBaselineSlots) = true
  · rw [ite_eq_left c2] at h
    cases h
  rw [ite_eq_right c2] at h
  by_cases c3 : ((s.cpiHandler s.mem inv).1 != 0) = true
  · rw [ite_eq_left c3] at h
    cases h
  rw [ite_eq_right c3] at h
  by_cases c4 : (cpiModeOf s inv == .committed &&
      !cpiCommittedWritebackOk s.mem (s.cpiHandler s.mem inv).2 inv) = true
  · rw [ite_eq_left c4] at h
    cases h
  rw [ite_eq_right c4] at h
  by_cases c5 : (!cpiDataLensValid s.mem (s.cpiHandler s.mem inv).2 inv inv.infos) = true
  · rw [ite_eq_left c5] at h
    cases h
  rw [ite_eq_right c5] at h
  by_cases c6 :
      (decide (s.txDataAllocated + cpiTotalDataIncrease s.mem (s.cpiHandler s.mem inv).2 inv inv.infos <
        s.txDataAllocated) ||
      decide (s.txDataAllocated + cpiTotalDataIncrease s.mem (s.cpiHandler s.mem inv).2 inv inv.infos >
        MAX_TX_DATA_ALLOC)) = true
  · rw [ite_eq_left c6] at h
    cases h
  rw [ite_eq_right c6] at h
  cases h
  rfl

/-- `log64` is CPI-free. -/
theorem cpiFree_log64 (a b c d e : UInt64) : CpiHandlerFree (log64 a b c d e) :=
  cpiFree_step _ fun _ _ => rfl

/-- `CPI.zeroWords` is CPI-free. -/
theorem cpiFree_zeroWords (base off count : Ptr) : CpiHandlerFree (CPI.zeroWords base off count) := by
  induction off, count using CPI.zeroWords.induct with
  | case1 off n hn =>
    rw [CPI.zeroWords, dite_eq_left hn]
    cpi_free
  | case2 off n hn ih =>
    rw [CPI.zeroWords, dite_eq_right hn]
    exact cpiFree_bind (by cpi_free) fun _ => ih

/-- `writeInsPoolPdaSeedsD` is CPI-free. -/
theorem cpiFree_writeInsPoolPdaSeedsD (sbuf mk cd dl : Ptr) (bump : UInt8) (tag : UInt64) :
    CpiHandlerFree (writeInsPoolPdaSeedsD sbuf mk cd dl bump tag) := by
  unfold writeInsPoolPdaSeedsD writeInsPoolPdaSeeds writeInsPoolPdaSeeds5
  cpi_free

private def cpiDepositStage (percProg : AccountView) (accs7Ptr : Ptr) (amount : UInt64) (op : UInt8) :
    SolanaM (Ptr × Ptr) := do
  let dex ← loadU64 accs7Ptr 0
  let mkt ← loadU64 accs7Ptr 8
  let owner ← loadU64 accs7Ptr 16
  let srcTok ← loadU64 accs7Ptr 24
  let mint ← loadU64 accs7Ptr 32
  let vaultPda ← loadU64 accs7Ptr 40
  let tokProg ← loadU64 accs7Ptr 48
  let buf ← stackAlloc 560
  let metas := buf + 40
  let infos := buf + 152
  let data := buf + 544
  storeU8 data 0 op
  storeU64 data 1 amount
  CPI.writeMeta metas dex 1 0
  CPI.writeMeta (metas + 16) mkt 1 0
  CPI.writeMeta (metas + 32) owner 0 1
  CPI.writeMeta (metas + 48) srcTok 1 0
  CPI.writeMeta (metas + 64) mint 0 0
  CPI.writeMeta (metas + 80) vaultPda 1 0
  CPI.writeMeta (metas + 96) tokProg 0 0
  CPI.writeAccountInfo infos dex
  CPI.writeAccountInfo (infos + 56) mkt
  CPI.writeAccountInfo (infos + 112) owner
  CPI.writeAccountInfo (infos + 168) srcTok
  CPI.writeAccountInfo (infos + 224) mint
  CPI.writeAccountInfo (infos + 280) vaultPda
  CPI.writeAccountInfo (infos + 336) tokProg
  CPI.writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9
  pure (buf, infos)

private theorem cpiDepositInsurance_eq_stage (percProg : AccountView) (accs7Ptr : Ptr)
    (amount : UInt64) (op : UInt8) :
    cpiDepositInsurance percProg accs7Ptr amount op =
      (cpiDepositStage percProg accs7Ptr amount op >>= fun p =>
        sysInvokeSignedC p.1 p.2 7 0 0 >>= fun rc => SolanaM.require (rc == 0) rc) := by
  simp only [cpiDepositInsurance, cpiDepositStage, bind_assoc, pure_bind]

theorem inAccMem_of_slot {s0 : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s0 ACC_MEM_LO specs ixLen) (hLen : 10 ≤ specs.length)
    (hNd : ∀ k : Fin 10, (specs[k.val]'(by omega)).isDup = false) (k : Fin 10) :
    inAccMem (accPtr ACC_MEM_LO specs k.val) 88 := by
  have hb := nonDup_slot_bounds hv (k := k.val) (by omega) (hNd k)
  dsimp only at hb
  rw [hb.2.2.1] at hb
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact ⟨by omega, by omega⟩

theorem memReadPubkey_of_scratch {s u : SvmState} {buf p : Ptr}
    (hSc : CpiScratchFrame buf s.stackSp s u) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hp : ACC_MEM_LO.toNat ≤ p.toNat) (hnw : p.toNat + 32 ≤ 2 ^ 64) :
    memReadPubkey u.mem p = readPubkey s p := by
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have eqW (c : UInt64) (hc : c.toNat + 8 ≤ 32) : u.readU64 (p + c) = s.readU64 (p + c) := by
    have hpc : (p + c).toNat = p.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun y hy => hSc.outside y (Or.inr (by
      unfold inSpan at hy
      omega))
  have h0 : u.readU64 p = s.readU64 p := by simpa only [u64_add_0] using eqW 0 (by decide)
  unfold memReadPubkey readPubkey
  simp only [memReadU64_eq_readU64, h0, eqW 8 (by decide), eqW 16 (by decide), eqW 24 (by decide)]

/-- `cpiDepositInsurance` makes a single `WellFormedCorePoolCpi` CPI call. -/
theorem cpiCallsWithin_cpiDepositInsurance {s0 s t : SvmState} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput s0 ACC_MEM_LO specs ixLen) (hLen : 10 ≤ specs.length)
    (hNd : ∀ k : Fin 10, (specs[k.val]'(by omega)).isDup = false)
    (hKeyNe : (specs[3]'(by omega)).key ≠ (specs[4]'(by omega)).key)
    (hDl : ∀ k : Fin 10, s.readU64 (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset) =
      (specs[k.val]'(by omega)).dataLen)
    (hK3 : readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3)) = (specs[3]'(by omega)).key)
    (hK4 : readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 4)) = (specs[4]'(by omega)).key)
    {prog : AccountView} {accs amount : UInt64} {op : UInt8}
    (hRoom : StackRoom s 560) (hNz : (560 : UInt64) < s.stackSp)
    (hTbl : s.readU64 (accs + 0) = accPtr ACC_MEM_LO specs 3 ∧
      s.readU64 (accs + 8) = accPtr ACC_MEM_LO specs 4 ∧
      s.readU64 (accs + 16) = accPtr ACC_MEM_LO specs 2 ∧
      s.readU64 (accs + 24) = accPtr ACC_MEM_LO specs 5 ∧
      s.readU64 (accs + 32) = accPtr ACC_MEM_LO specs 6 ∧
      s.readU64 (accs + 40) = accPtr ACC_MEM_LO specs 7 ∧
      s.readU64 (accs + 48) = accPtr ACC_MEM_LO specs 8)
    (hRun : cpiDepositInsurance prog accs amount op s = .ok () t) :
    CpiCallsWithin WellFormedCorePoolCpi (cpiDepositInsurance prog accs amount op) s t := by
  rw [cpiDepositInsurance_eq_stage] at hRun ⊢
  obtain ⟨⟨buf0, infos0⟩, u, hStg, hRest⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rc, mid, hInv, hReq⟩ := (bind_ok_iff ..).mp hRest
  have hFreeStg : CpiHandlerFree (cpiDepositStage prog accs amount op) := by
    unfold cpiDepositStage
    cpi_free
  refine cpiRunWithin_free_bind hFreeStg hStg (cpiHandler_eq_of_free hFreeStg hStg) ?_
  have hBuf := CpiScratchBudget.of_room hRoom hNz
  let buf := s.stackSp - 560
  let entries := [(accPtr ACC_MEM_LO specs 3, (1 : UInt8), (0 : UInt8)),
    (accPtr ACC_MEM_LO specs 4, 1, 0), (accPtr ACC_MEM_LO specs 2, 0, 1),
    (accPtr ACC_MEM_LO specs 5, 1, 0), (accPtr ACC_MEM_LO specs 6, 0, 0),
    (accPtr ACC_MEM_LO specs 7, 1, 0), (accPtr ACC_MEM_LO specs 8, 0, 0)]
  let views := [accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs 2,
    accPtr ACC_MEM_LO specs 5, accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7, accPtr ACC_MEM_LO specs 8]
  let L := metasFirstLayout buf entries views 0 0
  have hFitLen : 40 + 16 * entries.length + 56 * views.length ≤ (560 : UInt64).toNat := by
    simp only [entries, views, List.length_cons, List.length_nil]
    decide
  have h7le : entries.length ≤ 255 := by
    simp only [entries, List.length_cons, List.length_nil]
    decide
  have h7le' : views.length ≤ 255 := by
    simp only [views, List.length_cons, List.length_nil]
    decide
  have hFit : L.Fits buf s.stackSp := hBuf.fits_metasFirst hFitLen h7le h7le'
  have hMems : ∀ a ∈ L.views, inAccMem a 88 := by
    intro a ha
    simp only [L, views, metasFirstLayout, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact inAccMem_of_slot hv hLen hNd ⟨3, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨4, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨2, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨5, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨6, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨7, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨8, by decide⟩
  have hmLe : (40 : UInt64).toNat + 16 * L.entries.length ≤ (544 : UInt64).toNat := by
    simp only [L, entries, metasFirstLayout, List.length_cons, List.length_nil]
    decide
  have hiLe : (152 : UInt64).toNat + 56 * L.views.length ≤ (544 : UInt64).toNat := by
    simp only [L, views, metasFirstLayout, List.length_cons, List.length_nil]
    decide
  obtain ⟨s2, sM, sI, u0, hOp, hM, hI, hX, hWire, hSc, _, _, _, _, _, _⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 152) (kd := 544)
      prog op amount hBuf hFit hMems rfl rfl rfl (by decide) hmLe hiLe (by decide)
  have hStg1 := hStg
  unfold cpiDepositStage at hStg1
  have hLd {β : Type} (p off : Ptr) (f : UInt64 → SolanaM β) (st : SvmState) :
      (loadU64 p off >>= f) st = f (st.readU64 (p + off)) st := rfl
  rw [hLd, hLd, hLd, hLd, hLd, hLd, hLd,
    hTbl.1, hTbl.2.1, hTbl.2.2.1, hTbl.2.2.2.1, hTbl.2.2.2.2.1, hTbl.2.2.2.2.2.1, hTbl.2.2.2.2.2.2] at hStg1
  have alloc : stackAlloc 560 s = .ok buf { s with stackSp := buf } := rfl
  obtain ⟨_, _, allocRun, hStg1⟩ := (bind_ok_iff ..).mp hStg1
  rw [alloc] at allocRun
  cases allocRun
  have hG : (do
      (storeU8 (buf + 544) 0 op >>= fun _ => storeU64 (buf + 544) 1 amount)
      writeMetasList L.metasPtr L.entries
      writeInfosList L.infosPtr L.views
      CPI.writeInstruction buf prog.keyPtr L.metasPtr (UInt64.ofNat L.entries.length) (buf + 544) 9
      pure (buf, buf + 152)) { s with stackSp := buf } = .ok (buf0, infos0) u := by
    simpa only [L, entries, views, metasFirstLayout, writeMetasList, writeInfosList,
      bind_assoc, pure_bind, u64_add_assoc, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceMul, UInt64.reduceOfNat, UInt64.reduceAdd] using hStg1
  obtain ⟨_, _, b1, hG⟩ := (bind_ok_iff ..).mp hG
  rw [hOp] at b1
  cases b1
  obtain ⟨_, _, b2, hG⟩ := (bind_ok_iff ..).mp hG
  rw [hM] at b2
  cases b2
  obtain ⟨_, _, b3, hG⟩ := (bind_ok_iff ..).mp hG
  rw [hI] at b3
  cases b3
  obtain ⟨_, _, b4, hG⟩ := (bind_ok_iff ..).mp hG
  rw [hX] at b4
  cases b4
  have hInj := SvmStep.ok.inj hG
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hInj.1
  cases hInj.2
  have hB3 := nonDup_slot_bounds hv (k := 3) (by omega) (hNd ⟨3, by decide⟩)
  have hB4 := nonDup_slot_bounds hv (k := 4) (by omega) (hNd ⟨4, by decide⟩)
  dsimp only at hB3 hB4
  have hKey8 : ABI.accKeyOffset.toNat = 8 := rfl
  have hKp3 : (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3)).toNat = (accPtr ACC_MEM_LO specs 3).toNat + 8 := by
    rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), hKey8]
  have hKp4 : (AccountView.keyPtr (accPtr ACC_MEM_LO specs 4)).toNat = (accPtr ACC_MEM_LO specs 4).toNat + 8 := by
    rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), hKey8]
  have hK3u : memReadPubkey u.mem (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3)) = (specs[3]'(by omega)).key := by
    rw [memReadPubkey_of_scratch hSc hRoom.2 (by omega) (by omega), hK3]
  have hK4u : memReadPubkey u.mem (AccountView.keyPtr (accPtr ACC_MEM_LO specs 4)) = (specs[4]'(by omega)).key := by
    rw [memReadPubkey_of_scratch hSc hRoom.2 (by omega) (by omega), hK4]
  have hBufHi : buf.toNat + 560 ≤ STACK_MEM_HI.toNat := by
    have h560 : (560 : UInt64).toNat = 560 := rfl
    rw [hBuf.bNat, h560, Nat.sub_add_cancel hRoom.1]
    exact hRoom.2
  have hWf : WellFormedCorePoolCpi u.mem (L.call.inv u) :=
    wf_of_seven_slots hv hLen hNd hKeyNe hDl hK3u hK4u (j2 := ⟨2, by decide⟩) (by decide) hBufHi hWire
  have hInvEq : L.call.inv u = decodeCpiInvocation u.mem buf (buf + 152) 7 0 0
      u.callerProgramId u.txDataAllocated u.callerSlotPrivileges := rfl
  rw [hInvEq] at hWf
  have hCpiH : mid.cpiHandler = u.cpiHandler := sysInvokeSignedC_cpiHandler hInv
  refine .bind (.invoke hWf hInv hCpiH) (.free (by cpi_free) hReq (cpiHandler_eq_of_free (by cpi_free) hReq))

#print axioms cpiHandler_eq_of_free
#print axioms cpiCallsWithin_cpiDepositInsurance

end Percolator.Verify.TypedAuthenticModuleCpiCalls

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticModuleCpiCalls."