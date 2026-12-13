import Percolator.Verify.TypedOiLeRawBase
import Percolator.Verify.TypedPoolBucketTransport
import LeanSVM.Verify.Hygiene

/-!
# `createMarket` Establishes `OiLeRawMkt` (Issue #135)

Proves that `Core.SimpleOps.handleCreateMarket` initializes a market with `oiLong = 0`,
`oiShort = 0`, `rawBasisLong = 0`, `rawBasisShort = 0`, hence `OiLeRawMkt`.
-/

namespace Percolator.Verify.TypedOiLeRawCreate

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.SimpleOps Percolator.TypedAccounts
open TypedChainComposition TypedChainSums TypedMarketSumsTransport Classical TypedSimpleSpecs
open AgaveAuto TxCommitFrame TypedSimpleWire TypedOiLeRawBase

private theorem specVia {α β : Type} {act : SolanaM α} {f : α → SolanaM β} {s t : SvmState} {r : β}
    {P : α → SvmState → Prop} (run : (act >>= f) s = .ok r t) (spec : ∀ {v u}, act s = .ok v u → P v u) :
    ∃ v u, P v u ∧ f v u = .ok r t :=
  let ⟨v, u, ok, next⟩ := (bind_ok_iff ..).mp run
  ⟨v, u, spec ok, next⟩

private theorem specDoIfSame {α β : Type} {c : Prop} [Decidable c] {act : SolanaM α} {v0 : α}
    {k : α → SolanaM β} {s t : SvmState} {r : β} (hm : PureM act)
    (h : (if c then (act >>= k) else (pure v0 >>= k)) s = .ok r t) : ∃ v, k v s = .ok r t := by
  obtain ⟨v, _, hs, hk⟩ := KernelSpecs.do_if_val_jp_ok h
  by_cases hc : c
  · exact ⟨v, (hm _ _ _ (by simpa only [hc, ↓reduceIte] using hs)) ▸ hk⟩
  · exact ⟨v, ((pure_ok_iff ..).mp (by simpa only [hc, ↓reduceIte] using hs)).2 ▸ hk⟩

private theorem specPeelFeeGuard {α : Type} {c : Prop} [Decidable c] {g1 : Bool} {e1 p e2 : UInt64}
    {k : SolanaM α} {s t : SvmState} {r : α} (h : (if c then (SolanaM.require g1 e1 >>= fun _ =>
      Core.Kernels.pubkeyIsZero p >>= fun b => SolanaM.require (!b) e2 >>= fun _ => k) else k) s = .ok r t) :
    k s = .ok r t := by
  by_cases hc : c
  · obtain ⟨_, _, hs, h⟩ := (bind_ok_iff ..).mp (SvmPeel.bind_require_ok (by simpa only [hc, ↓reduceIte] using h)).2
    exact (SvmPeel.bind_require_ok (PeelFrameAuto.pureM_pubkeyIsZero p _ _ _ hs ▸ h)).2
  · simpa only [hc, ↓reduceIte] using h

private theorem copy_oiRaw {mData off src : Ptr} {c : Prop} [Decidable c] {s t : SvmState}
    (vm : SpanValid mData Market.size) (fit : off.toNat + 32 ≤ Market.size.toNat)
    (hb : off = Market.rewardRecipientOff ∨ off = Market.insuranceAuthOff ∨ off = Market.bufferAuthOff)
    (h : (if c then pubkeyCopy (mData + off) src else pure ()) s = .ok () t) :
    OiRawEq (Market.read s mData) (Market.read t mData) := by
  split at h
  · have fr := PeelFrameAuto.pubkeyCopy_memStackOr (vm.field_noWrap fit).2.1 h
    have q : QOiRaw mData s t := QOiRaw.of_memStackOr vm fr fun x hx hhit => by
      have ho : NonOiRawOff off 32 := by
        unfold NonOiRawOff
        rcases hb with rfl | rfl | rfl
        all_goals exact ⟨by decide, Or.inr (by decide)⟩
      exact (safe_mkt_nonOiRaw vm ho).2 x hhit hx
    exact q.toEq vm
  · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- `handleCreateMarket` leaves the newly initialized market with `OiLeRawMkt`. -/
theorem create_oi_zero {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : Core.SimpleOps.handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.CreateMarketAccs.Bundle c metas signers ix p,
      OiLeRawMkt (Market.read t b.mktData) := by
  obtain ⟨⟨_, _, _, _, _, _⟩, _, unpack, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.CreateMarketAccs.unpack_sound bounds unpack
  dsimp only at run
  svm_peel_step run
  obtain ⟨⟨⟩, _, ⟨_, rfl⟩, run⟩ := specVia run (b.tx.lift_checkWritable (b.allNonDup 0))
  have nd := b.allNonDup
  obtain ⟨⟨⟩, _, ⟨rfl, _, _, _, _, _, _⟩, run⟩ :=
    specVia run (b.tx.lift_checkOwnedMagic (nd 0) (by decide))
  obtain ⟨⟨⟩, _, checkM, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, _, _, _, _, _, _, vm⟩ :=
    freshChecked (hCpi := defaultCpiHandler) b.tx (nd 1) (by decide) checkM
  obtain ⟨⟨⟩, _, ⟨_, rfl⟩, run⟩ := specVia run (Dex.require_quoteMint_ok_iff _ _ _ _ _).mp
  obtain ⟨_, run⟩ := specDoIfSame (PureM.loadU64 _ _) run
  obtain ⟨_, run⟩ := specDoIfSame (PureM.loadU16 _ _) run
  svm_peel_all run
  replace run := specPeelFeeGuard run
  svm_peel_all run
  obtain ⟨_, mid, mul, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, run⟩ := Verify.bind_require_ok run
  obtain ⟨_, _, ⟨rfl, hMid⟩, run⟩ := specVia run (Dex.get_nextMarketId_ok_iff _ _ _ _).mp
  rw [hMid] at run
  obtain ⟨⟨_, _⟩, run⟩ := Verify.bind_checkedAdd64_ok run
  obtain ⟨⟨⟩, u, setId, run⟩ := (bind_ok_iff ..).mp run
  have hMul := Core.Kernels.Specs.mulDiv64Ceil_step ⟨(by decide : 8 ≤ STACK_MEM_HI.toNat), Nat.le_refl _⟩ mul
  have hSp := Dex.set_nextMarketId_stackSp _ _ _ _ setId
  have hSpLo : 41 ≤ u.stackSp.toNat := hSp ▸ Nat.le_trans (by decide : 41 ≤ STACK_MEM_HI.toNat - 8) hMul.2.2.1.1
  have vm1 : SpanValid (AccountView.dataPtr (b.tx.slotPtr 1)) Market.size := vm
  obtain ⟨⟨⟩, s0, ⟨_, hSp0, _, _, _, _, _, z64, _⟩, run⟩ :=
    specVia run (zeroInit_all_zero_fields _ _ vm1 (by decide))
  svm_symexec run 7
  have hSp7 : s0₇.stackSp = u.stackSp := (by svm_frame_close : s0₇.stackSp = s0.stackSp).trans hSp0
  obtain ⟨_, sC, ⟨_, _, _⟩, run⟩ :=
    specVia run (clock (hSp7.symm ▸ hSpLo) (hSp7.symm ▸ (hSp ▸ hMul.2.2.1.2)))
  svm_symexec run 13
  have z : OiLeRawMkt (Market.read sC₁₃ (AccountView.dataPtr (b.tx.slotPtr 1))) := by
    have zero : OiLeRawMkt (Market.read s0 (AccountView.dataPtr (b.tx.slotPtr 1))) := by
      simp only [OiLeRawMkt, Market.read, z64 Market.oiLongOff (by decide), z64 Market.oiShortOff (by decide),
        z64 Market.rawBasisLongOff (by decide), z64 Market.rawBasisShortOff (by decide)]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    have same : OiRawEq (Market.read s0 (AccountView.dataPtr (b.tx.slotPtr 1)))
        (Market.read sC₁₃ (AccountView.dataPtr (b.tx.slotPtr 1))) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      all_goals
        dsimp only [Market.read]
        svm_pres_close
    exact same.toOiLeRaw zero
  obtain ⟨u1, h1, run⟩ := KernelSpecs.do_if_jp_ok run
  have p1 := copy_oiRaw vm1 (by decide) (Or.inl rfl) h1
  obtain ⟨⟨⟩, u2, ⟨rf, _⟩, run⟩ := specVia run (Market.read_after_set_fundingCfg _ _ _ _ vm1)
  obtain ⟨⟨⟩, uPrem, ⟨rp, _⟩, run⟩ := specVia run (Market.read_after_set_premiumEwma _ _ _ _ vm1)
  obtain ⟨u3, h3, run⟩ := KernelSpecs.do_if_jp_ok run
  have p3 := copy_oiRaw vm1 (by decide) (Or.inr (Or.inl rfl)) h3
  have p4 := copy_oiRaw vm1 (by decide) (Or.inr (Or.inr rfl)) run
  refine ⟨b, ?_⟩
  have eqAll : OiRawEq (Market.read sC₁₃ (AccountView.dataPtr (b.tx.slotPtr 1)))
      (Market.read t (AccountView.dataPtr (b.tx.slotPtr 1))) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact p4.1.trans (p3.1.trans ((congrArg Market.oiLong rp).trans ((congrArg Market.oiLong rf).trans p1.1)))
    · exact p4.2.1.trans (p3.2.1.trans ((congrArg Market.oiShort rp).trans ((congrArg Market.oiShort rf).trans p1.2.1)))
    · exact p4.2.2.1.trans (p3.2.2.1.trans
        ((congrArg Market.rawBasisLong rp).trans ((congrArg Market.rawBasisLong rf).trans p1.2.2.1)))
    · exact p4.2.2.2.trans (p3.2.2.2.trans
        ((congrArg Market.rawBasisShort rp).trans ((congrArg Market.rawBasisShort rf).trans p1.2.2.2)))
  exact eqAll.toOiLeRaw z

#print axioms create_oi_zero

end Percolator.Verify.TypedOiLeRawCreate

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOiLeRawCreate."
