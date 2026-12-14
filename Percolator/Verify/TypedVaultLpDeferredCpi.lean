import Percolator.Verify.TypedVaultLpVaultGates
import Percolator.Verify.TypedVaultQueueNiCommit

/-!
Deferred-CPI memory-frame core helpers for the outer `PercolatorVault` stage of linked atomic
Vault + Core CPI transitions (Issue #131).

In a 2-stage linked Vault + Core CPI step (`c -> cPv -> c'`), the outer Vault handler runs with
`deferredCoreCpiHandler` (which validates `cpiPrivilegesValid` — requiring `lpPflKey` to be
writable in `pvMetas` — while deferring Core's own writes to the linked Core execution `cPv -> c'`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpDeferredCpi

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.DoStep
open Percolator Percolator.PercolatorVault

/-- Deferred CPI handler for the outer Vault stage of a 2-stage linked Vault+Core CPI step.
`sysInvokeSignedC` still checks `cpiPrivilegesValid` (so writable CPI targets must be writable in
the outer transaction), while memory changes of the callee are applied in the linked Core stage. -/
def deferredCoreCpiHandler : VerifyCpiHandler := fun mem _ => (0, mem)

/-- Bundled stack-only invariant threaded across CPI staging writes. -/
def StackDeferredInv (s0 : SvmState) (stk : Ptr) (s : SvmState) : Prop :=
  MemStackOr s0 s (fun _ => False) ∧ s.stackSp = stk ∧ stk.toNat ≤ STACK_MEM_HI.toNat ∧
  s.cpiHandler = deferredCoreCpiHandler

theorem sysInvokeSignedC_deferred {ix infos len seeds slen : UInt64} {s s' : SvmState}
    (hHdl : s.cpiHandler = deferredCoreCpiHandler)
    (run : sysInvokeSignedC ix infos len seeds slen s = .ok 0 s') :
    s'.mem = s.mem ∧ s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler := by
  obtain ⟨_, _, _, prop, hCall, hSp, hCpi, _, _, hWb, _, _⟩ :=
    sysInvokeSignedC_ok0_elim ix infos len seeds slen s s' run
  rw [hHdl] at hCall
  have hProp : prop = s.mem := (Prod.mk.inj hCall).2.symm
  subst hProp
  refine ⟨funext fun a => ?_, hSp, hCpi⟩
  rw [hWb a, ite_self]

theorem wspan_lt_hi {p off : Ptr} {w : Nat} {x : Ptr}
    (hHi : p.toNat + off.toNat + w ≤ STACK_MEM_HI.toNat) (hw : WSpan (p + off) w x) :
    x.toNat < STACK_MEM_HI.toNat := by
  have hMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hAdd : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have hX : x.toNat < 2 ^ 64 := x.toNat_lt
  unfold WSpan at hw
  rw [hAdd] at hw
  omega

theorem symFrame_to_stackOnly {W : Ptr → Prop} {s t : SvmState}
    (hFr : SymFrame W s t) (hSp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hW : ∀ x, W x → x.toNat < STACK_MEM_HI.toNat) :
    MemStackOr s t (fun _ => False) := fun x hx => by
  have hGt : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun h => hx (Or.inl h)
  exact hFr.mem x (fun h => h.elim (by omega) (fun hw => absurd (hW x hw) (by omega)))

theorem writeMeta_stack {p : Ptr} {a : AccountView} {w sg : UInt8} {s t : SvmState}
    (hSp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hi : p.toNat + 16 ≤ STACK_MEM_HI.toNat)
    (run : CPI.writeMeta p a w sg s = .ok () t) :
    MemStackOr s t (fun _ => False) ∧ t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler := by
  unfold CPI.writeMeta at run
  svm_symexec run
  refine ⟨symFrame_to_stackOnly hframe hSp (fun x hw => ?_),
    by simp_all only [writeU64_stackSp, writeU8_stackSp],
    by simp_all only [writeU64_cpiHandler, writeU8_cpiHandler]⟩
  rcases hw with (h | h) | h
  · exact wspan_lt_hi (p := p) (off := 0) (by change p.toNat + 0 + 8 ≤ _
                                              omega) (by simpa only [u64_add_0] using h)
  · exact wspan_lt_hi (by change p.toNat + 8 + 1 ≤ _
                          omega) h
  · exact wspan_lt_hi (by change p.toNat + 9 + 1 ≤ _
                          omega) h

theorem writeInfo_stack {p : Ptr} {a : AccountView} {s t : SvmState}
    (hSp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hi : p.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (run : CPI.writeAccountInfo p a s = .ok () t) :
    MemStackOr s t (fun _ => False) ∧ t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler := by
  unfold CPI.writeAccountInfo at run
  svm_symexec run
  refine ⟨symFrame_to_stackOnly hframe hSp (fun x hw => ?_),
    by simp_all only [writeU64_stackSp, writeU8_stackSp],
    by simp_all only [writeU64_cpiHandler, writeU8_cpiHandler]⟩
  rcases hw with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  all_goals exact wspan_lt_hi (by simp only [UInt64.reduceToNat]
                                  omega) h

theorem writeInst_stack {p : Ptr} {prog : AccountView} {mp n dp dl : UInt64} {s t : SvmState}
    (hSp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hi : p.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (run : CPI.writeInstruction p prog mp n dp dl s = .ok () t) :
    MemStackOr s t (fun _ => False) ∧ t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler := by
  unfold CPI.writeInstruction at run
  svm_symexec run
  refine ⟨symFrame_to_stackOnly hframe hSp (fun x hw => ?_),
    by simp_all only [writeU64_stackSp], by simp_all only [writeU64_cpiHandler]⟩
  rcases hw with (((h | h) | h) | h) | h
  all_goals exact wspan_lt_hi (by simp only [UInt64.reduceToNat]
                                  omega) h

theorem writeSeeds_stack {p vk : Ptr} {bump : UInt8} {r : Ptr} {s t : SvmState}
    (hSp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hi : p.toNat + 72 ≤ STACK_MEM_HI.toNat)
    (run : writePvPdaSeeds p vk bump s = .ok r t) :
    MemStackOr s t (fun _ => False) ∧ t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler := by
  have hMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  unfold writePvPdaSeeds at run
  svm_symexec run
  refine ⟨symFrame_to_stackOnly hframe hSp (fun x hw => ?_),
    by simp_all only [writeU64_stackSp, writeU32_stackSp, writeU8_stackSp],
    by simp_all only [writeU64_cpiHandler, writeU32_cpiHandler, writeU8_cpiHandler]⟩
  have h2 {a b : UInt64} {w : Nat} (hFit : a.toNat + b.toNat + w ≤ 72)
      (h : WSpan (p + a + b) w x) : x.toNat < STACK_MEM_HI.toNat := by
    have hA : (p + a).toNat = p.toNat + a.toNat := u64_add_toNat_noWrap (by omega)
    have hB : (p + a).toNat + b.toNat + w ≤ STACK_MEM_HI.toNat := by
      rw [hA]
      omega
    exact wspan_lt_hi hB h
  rcases hw with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact wspan_lt_hi (by simp only [UInt64.reduceToNat]
                          omega) h
  · exact wspan_lt_hi (by simp only [UInt64.reduceToNat]
                          omega) h
  all_goals exact h2 (by decide) h

theorem appendTrail_stack {cur mp ip idx n : UInt64} {s t : SvmState}
    (hSp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMp : mp.toNat + n.toNat * 16 ≤ STACK_MEM_HI.toNat)
    (hIp : ip.toNat + n.toNat * 56 ≤ STACK_MEM_HI.toNat) (hN : n.toNat ≤ 16)
    (run : appendTrailReadonlyLoop cur mp ip idx n s = .ok () t) :
    MemStackOr s t (fun _ => False) ∧ t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler := by
  have hMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  rw [appendTrailReadonlyLoop.eq_def] at run
  by_cases h16 : idx < 16
  · simp only [h16, ↓reduceDIte] at run
    by_cases hLt : idx < n
    · simp only [hLt, ↓reduceIte] at run
      have hIdxLt : idx.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp hLt
      obtain ⟨_, u0, h0, r0⟩ := (bind_ok_iff (PercolatorVault.requireNonDup cur) ..).mp run
      obtain ⟨_, u1, h1, r1⟩ := (bind_ok_iff (CPI.writeMeta (mp + idx * 16) cur 0 0) ..).mp r0
      obtain ⟨_, u2, h2, r2⟩ := (bind_ok_iff (CPI.writeAccountInfo (ip + idx * 56) cur) ..).mp r1
      have hu0 : u0 = s := SvmPeel.PureOp.pureM s () u0 h0
      subst u0
      have hMul16 : (idx * 16).toNat = idx.toNat * 16 := by
        rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by change idx.toNat * 16 < 2 ^ 64
                                                   omega)]
        rfl
      have hMul56 : (idx * 56).toNat = idx.toNat * 56 := by
        rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by change idx.toNat * 56 < 2 ^ 64
                                                   omega)]
        rfl
      obtain ⟨hF1, hS1, hC1⟩ := writeMeta_stack hSp (by rw [u64_add_toNat_noWrap (by omega), hMul16]
                                                        omega) h1
      obtain ⟨hF2, hS2, hC2⟩ := writeInfo_stack (hS1 ▸ hSp)
        (by rw [u64_add_toNat_noWrap (by omega), hMul56]
            omega) h2
      have hF12 : MemStackOr s u2 (fun _ => False) := hF1.trans_same hF2
      by_cases hNxt : idx + 1 < n
      · simp only [hNxt, ↓reduceIte] at r2
        obtain ⟨next, u3, h3, r3⟩ := (bind_ok_iff (AccountView.nextCursor cur) ..).mp r2
        have hu3 : u3 = u2 := SvmPeel.PureOp.pureM u2 next u3 h3
        subst u3
        obtain ⟨hF3, hS3, hC3⟩ := appendTrail_stack (hS2.symm ▸ hS1.symm ▸ hSp) hMp hIp hN r3
        exact ⟨hF12.trans_same hF3, hS3.trans (hS2.trans hS1), hC3.trans (hC2.trans hC1)⟩
      · simp only [hNxt, ↓reduceIte] at r2
        cases r2
        exact ⟨hF12, hS2.trans hS1, hC2.trans hC1⟩
    · simp only [hLt, ↓reduceIte] at run
      cases run
      exact ⟨fun _ _ => rfl, rfl, rfl⟩
  · simp only [h16, ↓reduceDIte] at run
    cases run
    exact ⟨fun _ _ => rfl, rfl, rfl⟩
termination_by 16 - idx.toNat
decreasing_by
  have hL : idx.toNat < 16 := UInt64.lt_iff_toNat_lt.mp h16
  rw [u64_add_toNat_noWrap (by change idx.toNat + 1 < 2 ^ 64
                               omega)]
  change 16 - (idx.toNat + 1) < 16 - idx.toNat
  omega

theorem stack_meta_step {β : Type} {f : Unit → SolanaM β} {p stk : Ptr} {a : AccountView}
    {w sg : UInt8} {s0 s t : SvmState} {r : β} (hCur : StackDeferredInv s0 stk s)
    (hi : p.toNat + 16 ≤ STACK_MEM_HI.toNat)
    (run : (CPI.writeMeta p a w sg >>= f) s = .ok r t) :
    ∃ u, StackDeferredInv s0 stk u ∧ f () u = .ok r t := by
  obtain ⟨_, u, hM, rest⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hF, hS, hC⟩ := writeMeta_stack (hCur.2.1 ▸ hCur.2.2.1) hi hM
  exact ⟨u, ⟨hCur.1.trans_same hF, hS.trans hCur.2.1, hCur.2.2.1, hC.trans hCur.2.2.2⟩, rest⟩

theorem stack_info_step {β : Type} {f : Unit → SolanaM β} {p stk : Ptr} {a : AccountView}
    {s0 s t : SvmState} {r : β} (hCur : StackDeferredInv s0 stk s)
    (hi : p.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (run : (CPI.writeAccountInfo p a >>= f) s = .ok r t) :
    ∃ u, StackDeferredInv s0 stk u ∧ f () u = .ok r t := by
  obtain ⟨_, u, hI, rest⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hF, hS, hC⟩ := writeInfo_stack (hCur.2.1 ▸ hCur.2.2.1) hi hI
  exact ⟨u, ⟨hCur.1.trans_same hF, hS.trans hCur.2.1, hCur.2.2.1, hC.trans hCur.2.2.2⟩, rest⟩

theorem stack_alloc_deferred {n buf stk : UInt64} {s0 s sB : SvmState}
    (hCur : StackDeferredInv s0 stk s) (hAlign : ((n + 7) &&& 0xFFFFFFFFFFFFFFF8) = n)
    (hRoom : n.toNat ≤ s.stackSp.toNat) (hAl : stackAlloc n s = .ok buf sB) :
    buf = s.stackSp - n ∧ buf.toNat + n.toNat ≤ STACK_MEM_HI.toNat ∧ StackDeferredInv s0 buf sB := by
  obtain ⟨rfl, rfl⟩ := (stackAlloc_ok_iff n buf s sB).mp hAl
  rw [hAlign]
  have hSub := u64_sub_toNat_noWrap hRoom
  have hSp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat := hCur.2.1 ▸ hCur.2.2.1
  exact ⟨rfl, by rw [hSub]
                 omega, hCur.1, rfl, by change (s.stackSp - n).toNat ≤ _
                                        rw [hSub]
                                        omega, hCur.2.2.2⟩

#print axioms sysInvokeSignedC_deferred
#print axioms writeMeta_stack
#print axioms writeInfo_stack
#print axioms writeInst_stack
#print axioms writeSeeds_stack
#print axioms appendTrail_stack

end Percolator.Verify.TypedVaultLpDeferredCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpDeferredCpi."
