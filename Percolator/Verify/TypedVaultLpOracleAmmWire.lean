import Percolator.Verify.TypedOpenOwnerScopedNi
import Percolator.Verify.TypedReduceOnlyMultiLegDispatch
import Percolator.Verify.TypedTradeWire3
import Percolator.Verify.TypedVaultLpDeferredCpi

/-!
Compiled `matcherFront`, `matcherCpiWire`, `validateMatcherHeader`, and `matcherBackSetup`
wire facts for Core Op 23 (Issue #131, Astra 6.3 Finding #5).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpOracleAmmWire

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedOpenOwnerScopedNi
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedVaultLpDeferredCpi

/-- `Core.Kernels.getClockSlot` preserves `cpiHandler` and all memory at or above `STACK_MEM_HI`. -/
theorem getClockSlot_wire {slot : UInt64} {s t : SvmState}
    (room : 40 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Core.Kernels.getClockSlot s = .ok slot t) :
    s.stackSp.toNat - 40 ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ s.stackSp.toNat ∧
    t.cpiHandler = s.cpiHandler ∧
    (∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x) := by
  unfold Core.Kernels.getClockSlot at h
  have hRm : StackRoom s 40 := ⟨room, hi⟩
  svm_symexec h
  have hSys : t.cpiHandler = s₁.cpiHandler ∧
      (∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s₁.mem x) := by
    unfold sysGetClock at hclock
    split at hclock
    · cases hclock
      exact ⟨rfl, fun _ _ => rfl⟩
    · split at hclock
      · cases hclock
      · cases hclock
        refine ⟨rfl, fun x hx => ?_⟩
        have hPtr : buf.toNat + 40 ≤ STACK_MEM_HI.toNat := by omega
        have hAdd (k : UInt64) (hk : k.toNat + 8 ≤ 40) : (buf + k).toNat + 8 ≤ 2 ^ 64 := by
          rw [u64_add_toNat_noWrap (by have := STACK_MEM_HI.toNat_lt
                                       omega)]
          have := STACK_MEM_HI.toNat_lt
          omega
        have hOut (k : UInt64) (hk : k.toNat + 8 ≤ 40) : ¬ inSpan (buf + k) 8 x := fun hin => by
          have := hin.2
          rw [u64_add_toNat_noWrap (by have := STACK_MEM_HI.toNat_lt
                                       omega)] at this
          simp only [UInt64.reduceToNat] at this
          omega
        rw [mem_writeU64_outside_span _ _ _ _ (hAdd 32 (by decide)) (hOut 32 (by decide)),
            mem_writeU64_outside_span _ _ _ _ (hAdd 24 (by decide)) (hOut 24 (by decide)),
            mem_writeU64_outside_span _ _ _ _ (hAdd 16 (by decide)) (hOut 16 (by decide)),
            mem_writeU64_outside_span _ _ _ _ (hAdd 8 (by decide)) (hOut 8 (by decide)),
            mem_writeU64_outside_span _ _ _ _ (by have := STACK_MEM_HI.toNat_lt
                                                  omega) (fun hin => by
              have := hin.2
              simp only [UInt64.reduceToNat] at this
              omega)]
  have hC1 : s₁.cpiHandler = s.cpiHandler := by
    rw [hs₁]
    rfl
  refine ⟨hstack.1, hstack.2, hSys.1.trans hC1, fun x hx => ?_⟩
  rw [hSys.2 x hx, hs₁]
  rfl

private theorem inSpanNat_of_not_above {p x : Ptr} {len : Nat}
    (hHi : p.toNat + len ≤ STACK_MEM_HI.toNat) (hx : STACK_MEM_HI.toNat ≤ x.toNat) :
    ¬ inSpanNat p len x := fun hin => by
  have := hin.2
  omega

/-- Exact stack, memory-frame, and decoded slot-0 CPI wire specification of `matcherCpiWire`. -/
theorem matcherCpiWire_spec {prog ctx extra lp req : Ptr} {packed : UInt64}
    {w : Ptr × Ptr × UInt64} {s t : SvmState}
    (hRoom : 256 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCtxAbove : STACK_MEM_HI.toNat ≤ ctx.toNat) (hCtxNW : ctx.toNat + 88 ≤ 2 ^ 64)
    (h : matcherCpiWire prog ctx extra lp req packed s = .ok w t) :
    let buf := s.stackSp - 256
    t.stackSp = buf ∧ t.cpiHandler = s.cpiHandler ∧
    w = (buf, buf + 88, packed &&& 3) ∧
    (∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x) ∧
    t.readU64 buf = AccountView.keyPtr prog ∧
    t.readU64 (buf + 8) = buf + 40 ∧
    t.readU64 (buf + 16) = packed &&& 3 ∧
    t.readU64 (buf + 40) = AccountView.keyPtr ctx ∧
    t.mem (buf + 40 + 8) = 1 ∧
    t.readU64 (buf + 88) = AccountView.keyPtr ctx ∧
    t.readU64 (buf + 88 + 16) = s.readU64 (ctx + ABI.accDataLenOffset) ∧
    t.readU64 (buf + 88 + 24) = AccountView.dataPtr ctx ∧
    t.readU64 (buf + 88 + 32) = AccountView.ownerPtr ctx := by
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hBufNat : (s.stackSp - 256).toNat = s.stackSp.toNat - 256 :=
    u64_sub_toNat_noWrap (by change 256 ≤ s.stackSp.toNat
                             omega)
  have hAdd (c : UInt64) (hc : c.toNat ≤ 256) :
      (s.stackSp - 256 + c).toNat = s.stackSp.toNat - 256 + c.toNat := by
    rw [u64_add_toNat_noWrap (by omega), hBufNat]
  have h40 := hAdd 40 (by decide)
  have h56 := hAdd 56 (by decide)
  have h72 := hAdd 72 (by decide)
  have h88 := hAdd 88 (by decide)
  have h144 := hAdd 144 (by decide)
  have h200 := hAdd 200 (by decide)
  simp only [UInt64.reduceToNat] at h40 h56 h72 h88 h144 h200
  unfold matcherCpiWire at h
  obtain ⟨buf, s1, hAl, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, rfl⟩ := (stackAlloc_ok_iff 256 buf s s1).mp hAl
  have h256 : ((256 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 256 := by decide
  simp only [h256] at h
  obtain ⟨_, s2, hM0, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hI0, h⟩ := (bind_ok_iff ..).mp h
  have hS4Step : ∃ s4, (s4.stackSp = s3.stackSp ∧ s4.cpiHandler = s3.cpiHandler ∧
      ∀ x : Ptr, ¬ inSpanNat (s.stackSp - 256 + 56) 10 x →
        ¬ inSpanNat (s.stackSp - 256 + 144) 51 x → s4.mem x = s3.mem x) ∧
      (if (packed &&& 3 == 3) = true then do
          CPI.writeMeta (s.stackSp - 256 + 40 + 32) lp 0 0
          CPI.writeAccountInfo (s.stackSp - 256 + 88 + 112) lp
          CPI.writeInstruction (s.stackSp - 256) (AccountView.keyPtr prog) (s.stackSp - 256 + 40)
            (packed &&& 3) req (packed >>> 8)
          pure (s.stackSp - 256, s.stackSp - 256 + 88, packed &&& 3)
        else do
          CPI.writeInstruction (s.stackSp - 256) (AccountView.keyPtr prog) (s.stackSp - 256 + 40)
            (packed &&& 3) req (packed >>> 8)
          pure (s.stackSp - 256, s.stackSp - 256 + 88, packed &&& 3)) s4 = .ok w t := by
    split at h
    · obtain ⟨_, u, hM1, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, s4, hI1, h⟩ := (bind_ok_iff ..).mp h
      rw [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl] at hM1
      rw [u64_add_assoc, show (88 : UInt64) + 56 = 144 from rfl] at hI1
      have hU := writeMeta_ok_spec _ extra 0 0 _ _ (by omega) hM1
      have hV := writeAccountInfo_ok_spec _ extra _ _ (by omega) hI1
      exact ⟨s4, ⟨hV.1.trans hU.1, hV.2.1.trans hU.2.1, fun x h1 h2 =>
        (hV.2.2.2.2.2.2.2.2.2.2.2 x h2).trans (hU.2.2.2.2.2.2.2 x h1)⟩, h⟩
    · exact ⟨s3, ⟨rfl, rfl, fun _ _ _ => rfl⟩, h⟩
  obtain ⟨s4, hS4, h⟩ := hS4Step
  have hS5Step : ∃ s5, (s5.stackSp = s4.stackSp ∧ s5.cpiHandler = s4.cpiHandler ∧
      ∀ x : Ptr, ¬ inSpanNat (s.stackSp - 256 + 72) 10 x →
        ¬ inSpanNat (s.stackSp - 256 + 200) 51 x → s5.mem x = s4.mem x) ∧
      (do
        CPI.writeInstruction (s.stackSp - 256) (AccountView.keyPtr prog) (s.stackSp - 256 + 40)
          (packed &&& 3) req (packed >>> 8)
        pure (s.stackSp - 256, s.stackSp - 256 + 88, packed &&& 3)) s5 = .ok w t := by
    split at h
    · obtain ⟨_, u, hM2, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, s5, hI2, h⟩ := (bind_ok_iff ..).mp h
      rw [u64_add_assoc, show (40 : UInt64) + 32 = 72 from rfl] at hM2
      rw [u64_add_assoc, show (88 : UInt64) + 112 = 200 from rfl] at hI2
      have hU := writeMeta_ok_spec _ lp 0 0 _ _ (by omega) hM2
      have hV := writeAccountInfo_ok_spec _ lp _ _ (by omega) hI2
      exact ⟨s5, ⟨hV.1.trans hU.1, hV.2.1.trans hU.2.1, fun x h1 h2 =>
        (hV.2.2.2.2.2.2.2.2.2.2.2 x h2).trans (hU.2.2.2.2.2.2.2 x h1)⟩, h⟩
    · exact ⟨s4, ⟨rfl, rfl, fun _ _ _ => rfl⟩, h⟩
  obtain ⟨s5, hS5, h⟩ := hS5Step
  obtain ⟨_, s6, hIn, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
  have hS2 := writeMeta_ok_spec (s.stackSp - 256 + 40) ctx 1 0 _ _ (by omega) hM0
  have hS3 := writeAccountInfo_ok_spec (s.stackSp - 256 + 88) ctx _ _ (by omega) hI0
  have hS6 := writeInstruction_ok_spec (s.stackSp - 256) (AccountView.keyPtr prog)
    (s.stackSp - 256 + 40) (packed &&& 3) req (packed >>> 8) _ _ (by omega) hIn
  have hStay : ∀ x : Ptr, (inSpanNat (s.stackSp - 256 + 40) 10 x ∨
      inSpanNat (s.stackSp - 256 + 88) 51 x) → t.mem x = s3.mem x := fun x hx => by
    have hDisj (a b : Ptr) (la lb : Nat) (h : a.toNat + la ≤ b.toNat ∨ b.toNat + lb ≤ a.toNat)
        (ha : inSpanNat a la x) (hb : inSpanNat b lb x) : False := by
      have := ha.1
      have := ha.2
      have := hb.1
      have := hb.2
      omega
    have h65 := hS6.2.2.2.2.2.2.2.2.2 x (fun hin =>
      hx.elim (hDisj _ _ _ _ (by omega) hin) (hDisj _ _ _ _ (by omega) hin))
    have h54 := hS5.2.2 x
      (fun hin => hx.elim (hDisj _ _ _ _ (by omega) hin) (hDisj _ _ _ _ (by omega) hin))
      (fun hin => hx.elim (hDisj _ _ _ _ (by omega) hin) (hDisj _ _ _ _ (by omega) hin))
    have h43 := hS4.2.2 x
      (fun hin => hx.elim (hDisj _ _ _ _ (by omega) hin) (hDisj _ _ _ _ (by omega) hin))
      (fun hin => hx.elim (hDisj _ _ _ _ (by omega) hin) (hDisj _ _ _ _ (by omega) hin))
    exact h65.trans (h54.trans h43)
  have hM0Stay : ∀ x : Ptr, inSpanNat (s.stackSp - 256 + 40) 10 x → t.mem x = s2.mem x :=
    fun x hx => (hStay x (Or.inl hx)).trans (hS3.2.2.2.2.2.2.2.2.2.2.2 x fun hin => by
      have := hin.1
      have := hx.2
      omega)
  have hMeta0R : t.readU64 (s.stackSp - 256 + 40) = s2.readU64 (s.stackSp - 256 + 40) :=
    readU64_eq_of_mem_agree (by omega) fun x hx => hM0Stay x ⟨hx.1, by have := hx.2
                                                                       omega⟩
  have hInfo0R (off : UInt64) (ho : off.toNat + 8 ≤ 51) :
      t.readU64 (s.stackSp - 256 + 88 + off) = s3.readU64 (s.stackSp - 256 + 88 + off) := by
    have hOff : (s.stackSp - 256 + 88 + off).toNat = s.stackSp.toNat - 256 + 88 + off.toNat := by
      rw [u64_add_toNat_noWrap (by omega), h88]
    exact readU64_eq_of_mem_agree (by omega) fun x hx =>
      hStay x (Or.inr ⟨by have := hx.1
                          omega, by have := hx.2
                                    omega⟩)
  refine ⟨hS6.1.trans (hS5.1.trans (hS4.1.trans (hS3.1.trans hS2.1))),
    hS6.2.1.trans (hS5.2.1.trans (hS4.2.1.trans (hS3.2.1.trans hS2.2.1))),
    rfl, fun x hx => ?_, hS6.2.2.2.2.1, hS6.2.2.2.2.2.1, hS6.2.2.2.2.2.2.1,
    hMeta0R.trans hS2.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS6.2.2.2.2.2.2.2.2.2 x (inSpanNat_of_not_above (by omega) hx),
      hS5.2.2 x (inSpanNat_of_not_above (by omega) hx) (inSpanNat_of_not_above (by omega) hx),
      hS4.2.2 x (inSpanNat_of_not_above (by omega) hx) (inSpanNat_of_not_above (by omega) hx),
      hS3.2.2.2.2.2.2.2.2.2.2.2 x (inSpanNat_of_not_above (by omega) hx),
      hS2.2.2.2.2.2.2.2 x (inSpanNat_of_not_above (by omega) hx)]
  · have h8 : (s.stackSp - 256 + 40 + 8).toNat = s.stackSp.toNat - 256 + 40 + 8 := by
      rw [u64_add_toNat_noWrap (by simp only [UInt64.reduceToNat]
                                   omega), h40]
      rfl
    exact (hM0Stay _ ⟨by omega, by omega⟩).trans hS2.2.2.2.2.2.1
  · have h0 := hInfo0R 0 (by decide)
    rw [u64_add_0] at h0
    exact h0.trans hS3.2.2.2.2.1
  · have hDL : s2.readU64 (ctx + ABI.accDataLenOffset) = s.readU64 (ctx + ABI.accDataLenOffset) := by
      have hOff : (ctx + ABI.accDataLenOffset).toNat = ctx.toNat + 80 := by
        rw [u64_add_toNat_noWrap (by simp only [ABI.accDataLenOffset, UInt64.reduceToNat]
                                     omega)]
        rfl
      exact readU64_eq_of_mem_agree (by omega) fun x hx =>
        hS2.2.2.2.2.2.2.2 x (inSpanNat_of_not_above (by omega) (by have := hx.1
                                                                   omega))
    exact (hInfo0R 16 (by decide)).trans (hS3.2.2.2.2.2.2.1.trans hDL)
  · exact (hInfo0R 24 (by decide)).trans hS3.2.2.2.2.2.2.2.1
  · exact (hInfo0R 32 (by decide)).trans hS3.2.2.2.2.2.2.2.2.1

/-- `validateMatcherHeader` is pure (modifies zero state). -/
theorem validateMatcherHeader_pure {mcData reqSeq : UInt64} {s t : SvmState}
    (h : validateMatcherHeader mcData reqSeq s = .ok () t) : t = s := by
  unfold validateMatcherHeader at h
  svm_symexec h
  exact hpost

/-- `matcherBackSetup` preserves all memory at or above `STACK_MEM_HI` and writes `f.mcData` to
`f.ctxBuf + 16` and `f.k` to `f.ctxBuf + 24`. -/
theorem matcherBackSetup_above_stack_mem {f : MatcherFront} {s t : SvmState}
    (room : 80 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (ctxHi : f.ctxBuf.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hRun : matcherBackSetup f s = .ok () t) :
    (∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x) ∧
    t.readU64 (f.ctxBuf + 16) = f.mcData ∧ t.readU64 (f.ctxBuf + 24) = f.k := by
  have hRm : StackRoom s 80 := ⟨room, hi⟩
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  unfold matcherBackSetup at hRun
  svm_symexec hRun
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · apply hframe.mem x
    intro hBad
    rcases hBad with hStk | hW
    · omega
    · have hSp6 : s₆.stackSp = freshCtx := by
        rw [hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
        rfl
      rcases hW with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
      all_goals
        have hLt := wspan_lt_hi (by
          rw [hSp6] at halloc_1
          simp only [UInt64.reduceToNat] at *
          have := halloc
          have := halloc_1
          omega) h
        omega
  · svm_pres_close
  · svm_pres_close

#print axioms getClockSlot_wire
#print axioms matcherCpiWire_spec
#print axioms validateMatcherHeader_pure
#print axioms matcherBackSetup_above_stack_mem

end Percolator.Verify.TypedVaultLpOracleAmmWire

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpOracleAmmWire."
