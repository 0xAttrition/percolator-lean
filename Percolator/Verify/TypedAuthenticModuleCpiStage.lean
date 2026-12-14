import Percolator.Verify.TypedAuthenticCorePoolCpi
import LeanSVM.Verify.CpiStaging

/-!
Staging and `CpiCallsWithin WellFormedCorePoolCpi` derivations for `InsuranceModule.cpiDepositInsurance`,
`InsuranceModule.cpiWithdrawInsurance`, and `InsuranceModule.dispatch` routing.
-/
namespace Percolator.Verify.TypedAuthenticModuleCpiStage

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiStaging
open Percolator Percolator.InsuranceModule Percolator.Verify.TypedAuthenticCorePoolFrame
open Percolator.Verify.TypedAuthenticCorePoolCpi Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedInsuranceSpecs

/-- Monotonicity of `CpiRunWithin` under pointwise implication on invocations. -/
theorem cpiRunWithin_weaken {P Q : (UInt64 → UInt8) → CpiInvocation → Prop}
    (hImp : ∀ mem inv, P mem inv → Q mem inv) {α : Type} {m : SolanaM α} {s post : SvmState} {v : α}
    (h : CpiRunWithin P m s v post) : CpiRunWithin Q m s v post := by
  induction h with
  | free hf hr hh => exact .free hf hr hh
  | invoke hw hr hh => exact .invoke (hImp _ _ hw) hr hh
  | bind _ _ ih1 ih2 => exact .bind ih1 ih2

/-- Prepend a CPI-free prefix to a `CpiRunWithin` derivation. -/
theorem cpiRunWithin_free_bind {P : (UInt64 → UInt8) → CpiInvocation → Prop}
    {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s mid post : SvmState} {a : α} {b : β}
    (hf : CpiHandlerFree m) (hm : m s = .ok a mid) (hh : mid.cpiHandler = s.cpiHandler)
    (hnext : CpiRunWithin P (f a) mid b post) : CpiRunWithin P (m >>= f) s b post :=
  .bind (.free hf hm hh) hnext

/-- Lift `CpiCallsWithin P (handleDeposit input)` to `CpiCallsWithin P (InsuranceModule.dispatch input)`. -/
theorem cpiCallsWithin_dispatch_deposit {P : (UInt64 → UInt8) → CpiInvocation → Prop}
    {input : Ptr} {s post : SvmState} {n : UInt64} {a0 : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (hParse : Input.parseIxOnly input s = .ok (n, a0, ix, pid) s) (hLen : 1 ≤ ix.len.toNat)
    (hOp : s.readU8 (ix.ptr + 0) = 1) (hRun : CpiCallsWithin P (handleDeposit input) s post) :
    CpiCallsWithin P (InsuranceModule.dispatch input) s post := by
  unfold InsuranceModule.dispatch
  refine cpiRunWithin_free_bind (by cpi_free) hParse rfl ?_
  have hReq : SolanaM.require (decide (ix.len ≥ 1)) Err.invalidInstructionData s = .ok () s := by
    unfold SolanaM.require
    have hc : (decide (ix.len ≥ 1)) = true := decide_eq_true (UInt64.le_iff_toNat_le.mpr hLen)
    simp [hc, SolanaM.pure]
  refine cpiRunWithin_free_bind (by cpi_free) hReq rfl ?_
  have hLd : loadU8 ix.ptr 0 s = .ok (s.readU8 (ix.ptr + 0)) s := rfl
  refine cpiRunWithin_free_bind (by cpi_free) hLd rfl ?_
  have hb0 : ((1 : UInt8) == 0) = false := by decide
  have hb1 : ((1 : UInt8) == 1) = true := by decide
  simp only [hOp, hb0, hb1, Bool.false_eq_true, ↓reduceIte]
  exact hRun

/-- Lift `CpiCallsWithin P (handleWithdraw input)` to `CpiCallsWithin P (InsuranceModule.dispatch input)`. -/
theorem cpiCallsWithin_dispatch_withdraw {P : (UInt64 → UInt8) → CpiInvocation → Prop}
    {input : Ptr} {s post : SvmState} {n : UInt64} {a0 : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (hParse : Input.parseIxOnly input s = .ok (n, a0, ix, pid) s) (hLen : 1 ≤ ix.len.toNat)
    (hOp : s.readU8 (ix.ptr + 0) = 2) (hRun : CpiCallsWithin P (handleWithdraw input) s post) :
    CpiCallsWithin P (InsuranceModule.dispatch input) s post := by
  unfold InsuranceModule.dispatch
  refine cpiRunWithin_free_bind (by cpi_free) hParse rfl ?_
  have hReq : SolanaM.require (decide (ix.len ≥ 1)) Err.invalidInstructionData s = .ok () s := by
    unfold SolanaM.require
    have hc : (decide (ix.len ≥ 1)) = true := decide_eq_true (UInt64.le_iff_toNat_le.mpr hLen)
    simp [hc, SolanaM.pure]
  refine cpiRunWithin_free_bind (by cpi_free) hReq rfl ?_
  have hLd : loadU8 ix.ptr 0 s = .ok (s.readU8 (ix.ptr + 0)) s := rfl
  refine cpiRunWithin_free_bind (by cpi_free) hLd rfl ?_
  have hb0 : ((2 : UInt8) == 0) = false := by decide
  have hb1 : ((2 : UInt8) == 1) = false := by decide
  have hb2 : ((2 : UInt8) == 2) = true := by decide
  simp only [hOp, hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte]
  exact hRun

/-- Any two distinct non-dup slots satisfy the five `WellFormedCorePoolCpi` disjointness spans. -/
private theorem expectedInfo_disj_slot4 {s0 s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s0 ACC_MEM_LO specs ixLen) (hLen : 10 ≤ specs.length)
    (hNd4 : (specs[4]'(by omega)).isDup = false) {k : Nat} (hk : k < 10) (hne : k ≠ 4)
    (hNdk : (specs[k]'(by omega)).isDup = false)
    (hDl4 : s.readU64 (accPtr ACC_MEM_LO specs 4 + ABI.accDataLenOffset) = (specs[4]'(by omega)).dataLen)
    (hDlk : s.readU64 (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset) = (specs[k]'(by omega)).dataLen)
    {ip ip4 : Ptr} (hip : ip.toNat + 24 ≤ STACK_MEM_HI.toNat) :
    let mi := expectedCpiInfo s ip4 (accPtr ACC_MEM_LO specs 4)
    let info := expectedCpiInfo s ip (accPtr ACC_MEM_LO specs k)
    spansDisjoint info.dataPtr info.dataLen mi.dataPtr mi.dataLen ∧
    spansDisjoint info.ownerPtr 32 mi.dataPtr mi.dataLen ∧
    spansDisjoint info.lamportsPtr 8 mi.dataPtr mi.dataLen ∧
    spansDisjoint (info.lamportsPtr + 8) 8 mi.dataPtr mi.dataLen ∧
    spansDisjoint (info.infoPtr + 16) 8 mi.dataPtr mi.dataLen := by
  have h4 := nonDup_slot_bounds hv (k := 4) (by omega) hNd4
  have hkb := nonDup_slot_bounds hv (k := k) (by omega) hNdk
  have hD := slot_disj_other hv (i := 4) (j := k) (by omega) (by omega) hne.symm
  dsimp only at h4 hkb
  rw [h4.2.2.1] at h4
  rw [hkb.2.2.1] at hkb
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hMD : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4)).toNat = (accPtr ACC_MEM_LO specs 4).toNat + 88 := by
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
  have hKD : (AccountView.dataPtr (accPtr ACC_MEM_LO specs k)).toNat = (accPtr ACC_MEM_LO specs k).toNat + 88 := by
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
  have hKO : (AccountView.ownerPtr (accPtr ACC_MEM_LO specs k)).toNat = (accPtr ACC_MEM_LO specs k).toNat + 40 := by
    rw [AccountView.ownerPtr, u64_add_toNat_noWrap (by omega), h40]
  have hKL : (accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO specs k).toNat + 72 := by
    rw [u64_add_toNat_noWrap (by omega), h72]
  have hKL8 : (accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset + 8).toNat =
      (accPtr ACC_MEM_LO specs k).toNat + 80 := by
    rw [u64_add_toNat_noWrap (by omega), hKL, h8]
  have hI16 : (ip + 16).toNat = ip.toNat + 16 := u64_add_toNat_noWrap (by omega)
  unfold expectedCpiInfo spansDisjoint
  dsimp only
  rw [hDl4, hDlk, hMD, hKD, hKO, hKL, hKL8, hI16, h8, h32]
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Any 7-account Core pool CPI staged from 10 non-dup `ValidSerializedInput` slots with
    slot 3 (`dex`) and slot 4 (`market`) having distinct keys satisfies `WellFormedCorePoolCpi`. -/
theorem wf_of_seven_slots {s0 s u : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s0 ACC_MEM_LO specs ixLen) (hLen : 10 ≤ specs.length)
    (hNd : ∀ k : Fin 10, (specs[k.val]'(by omega)).isDup = false)
    (hKeyNe : (specs[3]'(by omega)).key ≠ (specs[4]'(by omega)).key)
    (hDl : ∀ k : Fin 10, s.readU64 (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset) =
      (specs[k.val]'(by omega)).dataLen)
    (hKey3 : memReadPubkey u.mem (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3)) = (specs[3]'(by omega)).key)
    (hKey4 : memReadPubkey u.mem (AccountView.keyPtr (accPtr ACC_MEM_LO specs 4)) = (specs[4]'(by omega)).key)
    {j2 : Fin 10} (hj2 : j2.val ≠ 4) {call : CpiCallArgs} {prog : AccountView} {buf : Ptr}
    (hBuf : buf.toNat + 560 ≤ STACK_MEM_HI.toNat)
    (hWire : CpiInvokeSpec s u call prog ⟨buf + 544, 9⟩
      [(accPtr ACC_MEM_LO specs 3, 1, 0), (accPtr ACC_MEM_LO specs 4, 1, 0),
       (accPtr ACC_MEM_LO specs j2.val, 0, 1), (accPtr ACC_MEM_LO specs 5, 1, 0),
       (accPtr ACC_MEM_LO specs 6, 0, 0), (accPtr ACC_MEM_LO specs 7, 1, 0),
       (accPtr ACC_MEM_LO specs 8, 0, 0)]
      [accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs j2.val,
       accPtr ACC_MEM_LO specs 5, accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7,
       accPtr ACC_MEM_LO specs 8]) :
    WellFormedCorePoolCpi u.mem (call.inv u) := by
  have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h544 : (544 : UInt64).toNat = 544 := rfl
  have hDataNW : (call.inv u).dataPtr.toNat + 9 ≤ 2 ^ 64 := by
    rw [hWire.dataPtr, u64_add_toNat_noWrap (by omega), h544]
    omega
  refine ⟨hDataNW, fun mi hMi => ?_⟩
  have h4 := nonDup_slot_bounds hv (k := 4) (by omega) (hNd ⟨4, by decide⟩)
  dsimp only at h4
  rw [h4.2.2.1] at h4
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hNe34 : memReadPubkey u.mem (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3)) ≠
      memReadPubkey u.mem (AccountView.keyPtr (accPtr ACC_MEM_LO specs 4)) := by
    rw [hKey3, hKey4]
    exact hKeyNe
  have hMiEq : mi = expectedCpiInfo s (call.infosPtr + 56) (accPtr ACC_MEM_LO specs 4) := by
    unfold TypedInsuranceSpecs.cpiMetaInfo at hMi
    rw [hWire.metas] at hMi
    simp only [expectedCpiMetasList, expectedCpiMeta, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.bind_some] at hMi
    unfold resolveCpiInfo resolveKey at hMi
    rw [hWire.infos] at hMi
    simp only [expectedCpiInfosList, List.find?_cons, cpiInfoKey, expectedCpiInfo, beq_self_eq_true] at hMi
    split at hMi
    · rename_i hEq
      exfalso
      apply hNe34
      revert hEq
      generalize memReadPubkey u.mem (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3)) = p3
      generalize memReadPubkey u.mem (AccountView.keyPtr (accPtr ACC_MEM_LO specs 4)) = p4
      intro hEq
      exact (@LawfulBEq.eq_of_beq Pubkey instBEqOfDecidableEq _ p3 p4) hEq
    · exact (Option.some.inj hMi).symm
  subst hMiEq
  have hMiNW : (expectedCpiInfo s (call.infosPtr + 56) (accPtr ACC_MEM_LO specs 4)).dataPtr.toNat +
      (expectedCpiInfo s (call.infosPtr + 56) (accPtr ACC_MEM_LO specs 4)).dataLen.toNat ≤ 2 ^ 64 := by
    unfold expectedCpiInfo
    dsimp only
    have hDl4 : s.readU64 (accPtr ACC_MEM_LO specs 4 + ABI.accDataLenOffset) = (specs[4]'(by omega)).dataLen :=
      hDl ⟨4, by decide⟩
    rw [hDl4, AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
    omega
  have hSelfLam : spansDisjoint (expectedCpiInfo s (call.infosPtr + 56) (accPtr ACC_MEM_LO specs 4)).lamportsPtr 8
      (expectedCpiInfo s (call.infosPtr + 56) (accPtr ACC_MEM_LO specs 4)).dataPtr
      (expectedCpiInfo s (call.infosPtr + 56) (accPtr ACC_MEM_LO specs 4)).dataLen := by
    unfold expectedCpiInfo spansDisjoint
    dsimp only
    rw [u64_add_toNat_noWrap (by omega), h72, AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88, h8]
    omega
  have hEnd := hWire.infosEnd
  simp only [List.length_cons, List.length_nil] at hEnd
  have h56 : (56 : UInt64).toNat = 56 := rfl
  have hIp : ∀ m : Nat, m < 7 →
      (call.infosPtr + UInt64.ofNat (56 * m)).toNat + 24 ≤ STACK_MEM_HI.toNat := fun m hm => by
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  have hStep (p : Ptr) (n : Nat) (hn : p.toNat = call.infosPtr.toNat + 56 * n) (h7 : n + 1 < 7) :
      (p + 56).toNat = call.infosPtr.toNat + 56 * (n + 1) := by
    rw [u64_add_toNat_noWrap (by omega), h56]
    omega
  refine ⟨hMiNW, hSelfLam, fun info hMem hNe => ?_⟩
  rw [hWire.infos] at hMem
  simp only [expectedCpiInfosList, List.mem_cons, List.not_mem_nil, or_false] at hMem
  have hp0 : call.infosPtr.toNat + 24 ≤ STACK_MEM_HI.toNat := by omega
  have hp1 : (call.infosPtr + 56).toNat = call.infosPtr.toNat + 56 * 1 := hStep _ 0 (by omega) (by omega)
  have hp2 : (call.infosPtr + 56 + 56).toNat = call.infosPtr.toNat + 56 * 2 := hStep _ 1 hp1 (by omega)
  have hp3 : (call.infosPtr + 56 + 56 + 56).toNat = call.infosPtr.toNat + 56 * 3 := hStep _ 2 hp2 (by omega)
  have hp4 : (call.infosPtr + 56 + 56 + 56 + 56).toNat = call.infosPtr.toNat + 56 * 4 := hStep _ 3 hp3 (by omega)
  have hp5 : (call.infosPtr + 56 + 56 + 56 + 56 + 56).toNat = call.infosPtr.toNat + 56 * 5 := hStep _ 4 hp4 (by omega)
  have hp6 : (call.infosPtr + 56 + 56 + 56 + 56 + 56 + 56).toNat = call.infosPtr.toNat + 56 * 6 :=
    hStep _ 5 hp5 (by omega)
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact expectedInfo_disj_slot4 hv hLen (hNd ⟨4, by decide⟩) (k := 3) (by decide) (by decide)
      (hNd ⟨3, by decide⟩) (hDl ⟨4, by decide⟩) (hDl ⟨3, by decide⟩) hp0
  · exact absurd rfl hNe
  · exact expectedInfo_disj_slot4 hv hLen (hNd ⟨4, by decide⟩) (k := j2.val) j2.isLt hj2
      (hNd j2) (hDl ⟨4, by decide⟩) (hDl j2) (by omega)
  · exact expectedInfo_disj_slot4 hv hLen (hNd ⟨4, by decide⟩) (k := 5) (by decide) (by decide)
      (hNd ⟨5, by decide⟩) (hDl ⟨4, by decide⟩) (hDl ⟨5, by decide⟩) (by omega)
  · exact expectedInfo_disj_slot4 hv hLen (hNd ⟨4, by decide⟩) (k := 6) (by decide) (by decide)
      (hNd ⟨6, by decide⟩) (hDl ⟨4, by decide⟩) (hDl ⟨6, by decide⟩) (by omega)
  · exact expectedInfo_disj_slot4 hv hLen (hNd ⟨4, by decide⟩) (k := 7) (by decide) (by decide)
      (hNd ⟨7, by decide⟩) (hDl ⟨4, by decide⟩) (hDl ⟨7, by decide⟩) (by omega)
  · exact expectedInfo_disj_slot4 hv hLen (hNd ⟨4, by decide⟩) (k := 8) (by decide) (by decide)
      (hNd ⟨8, by decide⟩) (hDl ⟨4, by decide⟩) (hDl ⟨8, by decide⟩) (by omega)

#print axioms cpiRunWithin_weaken
#print axioms cpiCallsWithin_dispatch_deposit
#print axioms cpiCallsWithin_dispatch_withdraw
#print axioms wf_of_seven_slots

end Percolator.Verify.TypedAuthenticModuleCpiStage

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticModuleCpiStage."
