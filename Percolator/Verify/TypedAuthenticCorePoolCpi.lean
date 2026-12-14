import Percolator.Verify.TypedAuthenticCorePoolVm
import Percolator.Verify.TypedCorePoolHistoryProjection
/-!
Universal derivation of Core's insurance and buffer deposit/withdraw CPI contracts
(`DepositPost`, `WithdrawPost`, `CoreInsDepositAt`, `CoreBufDepositAt`, `CoreWithdrawAt`)
directly from `AuthenticCpi w hCpi` (`calleeLinkedProgramCpiHandler w.progId Core.dispatch
defaultCpiHandler`) for EVERY well-formed CPI invocation (`WellFormedCorePoolCpi`).
-/
namespace Percolator.Verify.TypedAuthenticCorePoolCpi
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCorePoolHelpers
open Percolator.Verify.TypedAuthenticCorePoolVm Percolator.Verify.TypedInsCpiNonVacuity
open Percolator.Verify.TypedCorePoolHistoryProjection
/-- Non-aliasing and no-wrap geometry for a Core pool CPI invocation around market slot 1. -/
def WellFormedCorePoolCpi (mem : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  inv.dataPtr.toNat + 9 ≤ 2 ^ 64 ∧
  ∀ mi, cpiMetaInfo mem inv 1 = some mi →
    mi.dataPtr.toNat + mi.dataLen.toNat ≤ 2 ^ 64 ∧
    spansDisjoint mi.lamportsPtr 8 mi.dataPtr mi.dataLen ∧
    ∀ info ∈ inv.infos, info ≠ mi →
      spansDisjoint info.dataPtr info.dataLen mi.dataPtr mi.dataLen ∧
      spansDisjoint info.ownerPtr 32 mi.dataPtr mi.dataLen ∧
      spansDisjoint info.lamportsPtr 8 mi.dataPtr mi.dataLen ∧
      spansDisjoint (info.lamportsPtr + 8) 8 mi.dataPtr mi.dataLen ∧
      spansDisjoint (info.infoPtr + 16) 8 mi.dataPtr mi.dataLen
private theorem findKeyIdx_some_of_mem {k : Pubkey} : ∀ {ks : List Pubkey}, k ∈ ks →
    ∃ j, findKeyIdx k ks = some j
  | [], h => absurd h List.not_mem_nil
  | x :: xs, h => by
    by_cases hxk : x == k
    · exact ⟨0, by simp [findKeyIdx, hxk]⟩
    · have hne : k ≠ x := fun heq => hxk (beq_iff_eq.mpr heq.symm)
      obtain ⟨j, hj⟩ := findKeyIdx_some_of_mem ((List.mem_cons.mp h).resolve_left hne)
      exact ⟨j + 1, by simp [findKeyIdx, hxk, hj]⟩
private theorem resolved_ne_of_nonDup_gt {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {resolved : List CpiAccountInfo} (hRes : resolveCpiInfos mem inv = some resolved)
    {i j : Nat} (hj : j < resolved.length) (hij : i < j)
    (hNd : ((cpiCalleeAccSpecs mem inv)[j]'(by rw [cpiCalleeAccSpecs_length hRes]
                                               exact hj)).isDup = false) :
    resolved[j]'hj ≠ resolved[i]'(Nat.lt_trans hij hj) := by
  intro heq
  have hSpecOf : cpiCalleeAccSpecs mem inv = cpiCalleeAccSpecsOf mem inv resolved := by
    simp [cpiCalleeAccSpecs, hRes]
  simp only [hSpecOf] at hNd
  rw [cpiCalleeAccSpecsOf_getElem mem inv resolved hj] at hNd
  have hMem : cpiInfoKey mem (resolved[j]'hj) ∈ List.take j (resolved.map (cpiInfoKey mem)) := by
    rw [heq]
    have hi : i < (List.take j (resolved.map (cpiInfoKey mem))).length := by
      rw [List.length_take, List.length_map]
      omega
    have hEqI : (List.take j (resolved.map (cpiInfoKey mem)))[i]'hi =
        cpiInfoKey mem (resolved[i]'(Nat.lt_trans hij hj)) := by
      rw [List.getElem_take, List.getElem_map]
    rw [← hEqI]
    exact List.getElem_mem hi
  obtain ⟨idx, hIdx⟩ := findKeyIdx_some_of_mem hMem
  simp [hIdx] at hNd
private theorem resolved_at_1 {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {resolved : List CpiAccountInfo} {mi : CpiAccountInfo}
    (hRes : resolveCpiInfos mem inv = some resolved) (h1 : 1 < resolved.length)
    (hMi : cpiMetaInfo mem inv 1 = some mi) : resolved[1]'h1 = mi := by
  have hLen := resolveCpiInfos_length hRes
  have hML := decodeCpiMetas_length mem inv.metasPtr inv.metasLen.toNat
  have hm : 1 < (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length := by omega
  have hGe := resolveCpiInfos_getElem hRes hm h1
  unfold cpiMetaInfo at hMi
  rw [List.getElem?_eq_getElem hm, Option.bind_some] at hMi
  exact Option.some.inj (hGe.symm.trans hMi)
private theorem span_not_mem {a b la lb : UInt64} {k : Nat}
    (hd : spansDisjoint a la b lb) (hk : k < lb.toNat) (hbNW : b.toNat + lb.toNat ≤ 2 ^ 64) :
    ¬ inSpanNat a la.toNat (b + UInt64.ofNat k) := fun hIn => by
  unfold spansDisjoint at hd
  unfold inSpanNat at hIn
  rw [u64_add_ofNat_toNat_noWrap (by omega)] at hIn
  omega
private theorem span_not_inSpan {a b lb : UInt64} {k : Nat}
    (hd : spansDisjoint a 8 b lb) (hk : k < lb.toNat) (hbNW : b.toNat + lb.toNat ≤ 2 ^ 64) :
    ¬ inSpan a 8 (b + UInt64.ofNat k) := fun hIn => by
  unfold spansDisjoint at hd
  unfold inSpan at hIn
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rw [u64_add_ofNat_toNat_noWrap (by omega)] at hIn
  omega
private theorem commit_slot1_reads {pid : Pubkey} {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {cs : SvmState} (cs' : SvmState) {resolved : List CpiAccountInfo} {mi : CpiAccountInfo}
    (hM : marshalCpiCalleeState pid mem inv = some cs)
    (hRes : resolveCpiInfos mem inv = some resolved) (hMi : cpiMetaInfo mem inv 1 = some mi)
    (hProg : isProgInv pid mem inv) (hDl : inv.dataLen = 9) (hSz : MktOff.size.toNat ≤ mi.dataLen.toNat)
    (hWf : WellFormedCorePoolCpi mem inv) (hLen : 7 ≤ (cpiCalleeAccSpecs mem inv).length)
    (hNd1 : ((cpiCalleeAccSpecs mem inv)[1]'(by omega)).isDup = false)
    (hW1 : ((cpiCalleeAccSpecs mem inv)[1]'(by omega)).isWritable ≠ 0)
    (hO1 : ((cpiCalleeAccSpecs mem inv)[1]'(by omega)).owner =
      readPubkey cs (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 9))
    {off : UInt64} (hOffB : off.toNat + 8 ≤ MktOff.size.toNat) :
    let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1)
    let prop := commitCpiCalleeWritable mem inv cs'
    cs.readU64 (mData + off) = memReadU64 mem (mi.dataPtr + off) ∧
    cs.mem (mData + MktOff.status) = mem (mi.dataPtr + MktOff.status) ∧
    memReadU64 prop (mi.dataPtr + off) = cs'.readU64 (mData + off) ∧
    prop (mi.dataPtr + MktOff.status) = cs'.mem (mData + MktOff.status) := by
  have hResLen : 7 ≤ resolved.length := (cpiCalleeAccSpecs_length hRes) ▸ hLen
  have hR1 : resolved[1]'(by omega) = mi := resolved_at_1 hRes (by omega) hMi
  have hSpecOf : cpiCalleeAccSpecs mem inv = cpiCalleeAccSpecsOf mem inv resolved := by
    simp [cpiCalleeAccSpecs, hRes]
  have hSpec1 : (cpiCalleeAccSpecs mem inv)[1]'(by omega) = cpiCalleeAccSpec mem inv mi := by
    rw [← hR1]
    simp only [hSpecOf] at hNd1 ⊢
    exact cpiCalleeAccSpecsOf_nonDup_eq mem inv resolved (by omega) hNd1
  have hAllowW : cpiMetaAllowsWrite mem inv mi = true := by
    rw [hSpec1] at hW1
    unfold cpiCalleeAccSpec at hW1
    cases h : cpiMetaAllowsWrite mem inv mi with
    | false => simp [h] at hW1
    | true => rfl
  have hOwnEq : memEq32 mem mi.ownerPtr inv.progKeyPtr = true := by
    have hP := marshalCpiCalleeState_progId hM
    rw [hDl] at hP
    rw [hSpec1, hP] at hO1
    have hProgEq : memReadPubkey mem inv.progKeyPtr = pid := by
      rcases pid with ⟨w0, w1, w2, w3⟩
      rcases hProg with ⟨e0, e1, e2, e3⟩
      unfold memReadPubkey
      simp [e0, e1, e2, e3]
    exact (memEq32_iff_memReadPubkey mem mi.ownerPtr inv.progKeyPtr).mpr (hO1.trans hProgEq.symm)
  obtain ⟨hMiNW, hSelfLam, hOther⟩ := hWf.2 mi hMi
  have hv := marshalCpiCalleeState_valid_input hM
  have hb1 := nonDup_slot_bounds hv (k := 1) (by omega) hNd1
  dsimp only at hb1
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hMD : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1)).toNat =
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1).toNat + 88 := by
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
  have hDl1 : ((cpiCalleeAccSpecs mem inv)[1]'(by omega)).dataLen = mi.dataLen := by
    rw [hSpec1]
    rfl
  rw [hb1.2.2.1, hDl1] at hb1
  have hLat (k : Nat) (hk : k < mi.dataLen.toNat) (j : Nat) (hj : j < resolved.length) (h1j : 1 < j)
      (hNdj : ((cpiCalleeAccSpecs mem inv)[j]'(by rw [cpiCalleeAccSpecs_length hRes]
                                                  exact hj)).isDup = false) :
      ¬ inSpanNat (resolved[j]'hj).ownerPtr 32 (mi.dataPtr + UInt64.ofNat k) ∧
      ¬ inSpanNat ((resolved[j]'hj).infoPtr + 16) 8 (mi.dataPtr + UInt64.ofNat k) ∧
      ¬ inSpanNat ((resolved[j]'hj).lamportsPtr + 8) 8 (mi.dataPtr + UInt64.ofNat k) ∧
      ¬ inSpanNat (resolved[j]'hj).dataPtr (resolved[j]'hj).dataLen.toNat (mi.dataPtr + UInt64.ofNat k) ∧
      ¬ inSpan (resolved[j]'hj).lamportsPtr 8 (mi.dataPtr + UInt64.ofNat k) := by
    have hNe : resolved[j]'hj ≠ mi := hR1 ▸ resolved_ne_of_nonDup_gt hRes hj h1j hNdj
    obtain ⟨hdD, hdO, hdL, hdL8, hdI⟩ := hOther (resolved[j]'hj)
      (resolveCpiInfos_mem_subset hRes _ (List.getElem_mem hj)) hNe
    exact ⟨span_not_mem hdO hk hMiNW, span_not_mem hdI hk hMiNW, span_not_mem hdL8 hk hMiNW,
      span_not_mem hdD hk hMiNW, span_not_inSpan hdL hk hMiNW⟩
  have hOffEq : UInt64.ofNat off.toNat = off := UInt64.ofNat_toNat
  have hStEq : UInt64.ofNat MktOff.status.toNat = MktOff.status := UInt64.ofNat_toNat
  have hStB : MktOff.status.toNat < MktOff.size.toNat := by decide
  have hOffMi : off.toNat + 8 ≤ (resolved[1]'(by omega)).dataLen.toNat := hR1.symm ▸ (by omega)
  have hMiNW1 : (resolved[1]'(by omega)).dataPtr.toNat + (resolved[1]'(by omega)).dataLen.toNat ≤ 2 ^ 64 :=
    hR1.symm ▸ hMiNW
  have hSrcNW1 : (resolved[1]'(by omega)).dataPtr.toNat + off.toNat + 8 ≤ 2 ^ 64 := hR1.symm ▸ (by omega)
  have hStMi : MktOff.status.toNat < (resolved[1]'(by omega)).dataLen.toNat := hR1.symm ▸ (by omega)
  have hPreU64 := marshalCpiCalleeState_data_u64 hM hRes (k := 1) (by omega) hNd1 hOffMi hSrcNW1
  have hPreSt := marshalCpiCalleeState_data_byte hM hRes (k := 1) (by omega) hNd1 hStMi
  have hPostU64 := commitCpiCalleeWritable_data_u64 mem inv cs' hRes (i := 1) (by omega) hNd1
    (off := off.toNat) (hR1.symm ▸ hAllowW) (hR1.symm ▸ hOwnEq) hMiNW1 (by omega) hOffMi
    (fun k hk => hR1.symm ▸ span_not_inSpan hSelfLam (by omega) hMiNW)
    (fun j hj h1j hNdj _ k hk => hR1.symm ▸ hLat (off.toNat + k) (by omega) j hj h1j hNdj)
  have hPostSt := commitCpiCalleeWritable_data_byte mem inv cs' hRes (i := 1) (by omega) hNd1
    (off := MktOff.status.toNat) (hR1.symm ▸ hAllowW) (hR1.symm ▸ hOwnEq) hMiNW1 hStMi
    (hR1.symm ▸ span_not_inSpan hSelfLam (by omega) hMiNW)
    (fun j hj h1j hNdj _ => hR1.symm ▸ hLat MktOff.status.toNat (by omega) j hj h1j hNdj)
  rw [hR1, hOffEq] at hPreU64 hPostU64
  rw [hR1, hStEq] at hPreSt hPostSt
  exact ⟨hPreU64, hPreSt, hPostU64, hPostSt⟩
private theorem authentic_pool_gen {w : TypedWorld} {hCpi : VerifyCpiHandler}
    (hAuth : AuthenticCpi w hCpi) {mem prop : UInt64 → UInt8} {inv : CpiInvocation} {mi : CpiAccountInfo}
    (hWf : WellFormedCorePoolCpi mem inv) (isWithdraw isBuf : Bool) (hCall : hCpi mem inv = (0, prop))
    (hProg : isProgInv w.progId mem inv) (hDl : inv.dataLen = 9)
    (hOp : mem inv.dataPtr = if isWithdraw then (if isBuf then IxOp.withdrawBuffer else IxOp.withdrawInsurance)
      else (if isBuf then IxOp.depositBuffer else IxOp.depositInsurance))
    (hMi : cpiMetaInfo mem inv 1 = some mi) (hSz : MktOff.size.toNat ≤ mi.dataLen.toNat) :
    let off := if isBuf then MktOff.buffer else MktOff.insurance
    let amt := memReadU64 mem (inv.dataPtr + 1)
    let cash := memReadU64 mem (mi.dataPtr + off)
    (if isWithdraw then amt.toNat ≤ cash.toNat ∧ memReadU64 prop (mi.dataPtr + off) = cash - amt
      else cash.toNat + amt.toNat < 2 ^ 64 ∧ memReadU64 prop (mi.dataPtr + off) = cash + amt) ∧
    memReadU64 prop (mi.dataPtr + MktOff.insFronted) = memReadU64 mem (mi.dataPtr + MktOff.insFronted) ∧
    prop (mi.dataPtr + MktOff.status) = mem (mi.dataPtr + MktOff.status) := by
  rw [hAuth] at hCall
  obtain ⟨cs, cs', hM, hv, hDisp, rfl⟩ := calleeLinkedProgramCpiHandler_callee_ok _ _ _ _ _ _ hProg hCall
  obtain ⟨-, resolved, hRes, -, -⟩ := calleeLinkedProgramCpiHandler_callee_ok_resolved _ _ _ _ _ _ hProg hCall
  have hDlPos : 0 < inv.dataLen.toNat := by
    rw [hDl]
    decide
  have hIx0 : cs.mem (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8) = mem inv.dataPtr := by
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using marshalCpiCalleeState_ix_byte hM hDlPos
  have hAmt := marshal_ix_u64_at1 hM hDl hWf.1
  have hOffB : (if isBuf then MktOff.buffer else MktOff.insurance).toNat + 8 ≤ MktOff.size.toNat := by
    cases isBuf
    · decide
    · decide
  cases isWithdraw
  · simp only [Bool.false_eq_true, ↓reduceIte] at hOp ⊢
    have hHdl : (if isBuf then Core.VaultOps.handleDepositBuffer else Core.VaultOps.handleDepositInsurance)
        ACC_MEM_LO cs = .ok () cs' := by
      cases isBuf
      · exact (dispatch_pool_op (hDl ▸ hv) hDisp).1 (hIx0.trans hOp)
      · exact (dispatch_pool_op (hDl ▸ hv) hDisp).2.1 (hIx0.trans hOp)
    obtain ⟨hLen, hNd1, hW1, hO1, hOv, hAdd, hFr, hSt⟩ :=
      deposit_vm_post (isBuf := isBuf) (hDl ▸ hv) (marshalCpiCalleeState_fields hM).2.2.1 hHdl
    have hC := commit_slot1_reads cs' hM hRes hMi hProg hDl hSz hWf hLen hNd1 hW1 hO1 hOffB
    have hFrR := commit_slot1_reads cs' hM hRes hMi hProg hDl hSz hWf hLen hNd1 hW1 hO1
      (off := MktOff.insFronted) (by decide)
    dsimp only at *
    rw [← hAmt, ← hC.1]
    exact ⟨⟨hOv, hC.2.2.1.trans hAdd⟩, (hFrR.2.2.1.trans hFr).trans hFrR.1, (hC.2.2.2.trans hSt).trans hC.2.1⟩
  · simp only [↓reduceIte] at hOp ⊢
    have hHdl : (if isBuf then Core.VaultOps.handleWithdrawBuffer else Core.VaultOps.handleWithdrawInsurance)
        ACC_MEM_LO cs = .ok () cs' := by
      cases isBuf
      · exact (dispatch_pool_op (hDl ▸ hv) hDisp).2.2.1 (hIx0.trans hOp)
      · exact (dispatch_pool_op (hDl ▸ hv) hDisp).2.2.2 (hIx0.trans hOp)
    obtain ⟨hLen, hNd1, hW1, hO1, hLe, hSub, hFr, hSt⟩ :=
      withdraw_vm_post (isBuf := isBuf) (hDl ▸ hv) (marshalCpiCalleeState_fields hM).2.2.1 hHdl
    have hC := commit_slot1_reads cs' hM hRes hMi hProg hDl hSz hWf hLen hNd1 hW1 hO1 hOffB
    have hFrR := commit_slot1_reads cs' hM hRes hMi hProg hDl hSz hWf hLen hNd1 hW1 hO1
      (off := MktOff.insFronted) (by decide)
    dsimp only at *
    rw [← hAmt, ← hC.1]
    exact ⟨⟨hLe, hC.2.2.1.trans hSub⟩, (hFrR.2.2.1.trans hFr).trans hFrR.1, (hC.2.2.2.trans hSt).trans hC.2.1⟩
/-- Universal insurance deposit CPI contract derived directly from `AuthenticCpi`. -/
theorem authenticCpi_coreInsDepositAt {w : TypedWorld} {hCpi : VerifyCpiHandler}
    (hAuth : AuthenticCpi w hCpi) {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (hWf : WellFormedCorePoolCpi mem inv) : CoreInsDepositAt w.progId hCpi mem inv :=
  fun _ _ hC hP hD hO hM hS =>
    have h := authentic_pool_gen hAuth hWf false false hC hP hD hO hM hS
    ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
/-- Universal buffer deposit CPI contract derived directly from `AuthenticCpi`. -/
theorem authenticCpi_coreBufDepositAt {w : TypedWorld} {hCpi : VerifyCpiHandler}
    (hAuth : AuthenticCpi w hCpi) {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (hWf : WellFormedCorePoolCpi mem inv) : CoreBufDepositAt w.progId hCpi mem inv :=
  fun _ _ hC hP hD hO hM hS =>
    have h := authentic_pool_gen hAuth hWf false true hC hP hD hO hM hS
    ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
/-- Universal insurance withdraw CPI contract derived directly from `AuthenticCpi`. -/
theorem authenticCpi_coreWithdrawAt_ins {w : TypedWorld} {hCpi : VerifyCpiHandler}
    (hAuth : AuthenticCpi w hCpi) {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (hWf : WellFormedCorePoolCpi mem inv) :
    CoreWithdrawAt w.progId hCpi IxOp.withdrawInsurance MktOff.insurance mem inv :=
  fun _ _ hC hP hD hO hM hS =>
    have h := authentic_pool_gen hAuth hWf true false hC hP hD hO hM hS
    ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
/-- Universal buffer withdraw CPI contract derived directly from `AuthenticCpi`. -/
theorem authenticCpi_coreWithdrawAt_buf {w : TypedWorld} {hCpi : VerifyCpiHandler}
    (hAuth : AuthenticCpi w hCpi) {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (hWf : WellFormedCorePoolCpi mem inv) :
    CoreWithdrawAt w.progId hCpi IxOp.withdrawBuffer MktOff.buffer mem inv :=
  fun _ _ hC hP hD hO hM hS =>
    have h := authentic_pool_gen hAuth hWf true true hC hP hD hO hM hS
    ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
#print axioms authenticCpi_coreInsDepositAt
#print axioms authenticCpi_coreBufDepositAt
#print axioms authenticCpi_coreWithdrawAt_ins
#print axioms authenticCpi_coreWithdrawAt_buf
end Percolator.Verify.TypedAuthenticCorePoolCpi
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticCorePoolCpi."
