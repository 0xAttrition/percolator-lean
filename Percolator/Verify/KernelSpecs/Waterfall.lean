/-
  Percolator.Verify.KernelSpecs.Waterfall
  Kernel specs 1-6: creditMarketFromLoser, writeOffShortfall, settleFirewallLoss, realizeFrontedPnl, realizeWinnerPnl, creditTradeFee, sweepResolvedDust.
-/
import Percolator.Verify.KernelSpecs.Primitives

namespace Percolator.Verify.KernelSpecs

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator
open Percolator.Verify
open Percolator.Verify.Spec
open Internal

/-! ===========================================================================
    SECTION 2: KERNEL SPECS 1–6 (LOSER CREDIT, SHORTFALL, FIREWALL, REALIZE, FEE, DUST)
    =========================================================================== -/

/-! #### Svm-Level Max-Fronting, Pot-Mutex & Wrapping Fronting-Counter Invariants -/

/-- Svm-level max-fronting configuration validity matching `Spec.ChainMktMaxFrontValid`. -/
def SvmMktMaxFrontValid (mData : Ptr) (s : SvmState) : Prop :=
  (s.readU16 (mData + MktOff.maxFrontBps)).toNat ≤ BPS_DEN.toNat ∧
  (s.readU16 (mData + MktOff.maxFrontBps) = 0 → s.readU64 (mData + MktOff.insFronted) = 0)

/-- Helper: `SvmMktMaxFrontValid` is preserved whenever `maxFrontBps` and `insFronted` are unchanged. -/
theorem svmMktMaxFrontValid_of_fields_eq {mData : Ptr} {s s' : SvmState}
    (hMax : s'.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps))
    (hFr  : s'.readU64 (mData + MktOff.insFronted) = s.readU64 (mData + MktOff.insFronted)) :
    SvmMktMaxFrontValid mData s → SvmMktMaxFrontValid mData s' := by
  unfold SvmMktMaxFrontValid; rw [hMax, hFr]; exact id

/-- Helper: `SvmMktMaxFrontValid` is preserved whenever `maxFrontBps` is unchanged and `insFronted` does not increase. -/
theorem svmMktMaxFrontValid_of_le {mData : Ptr} {s s' : SvmState}
    (hMax : s'.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps))
    (hLe  : (s'.readU64 (mData + MktOff.insFronted)).toNat ≤ (s.readU64 (mData + MktOff.insFronted)).toNat) :
    SvmMktMaxFrontValid mData s → SvmMktMaxFrontValid mData s' := fun hV => by
  refine ⟨by rw [hMax]; exact hV.1, fun h0 => ?_⟩
  have hF0 := hV.2 (hMax.symm.trans h0)
  rw [hF0] at hLe
  exact UInt64.toNat_inj.mp (by have : (0 : UInt64).toNat = 0 := rfl; omega)

/-- **Svm-Level Pot Mutex Invariant (`SvmMktPotMutex` — Refactor #3 / Gap 7)**:
    `realizedPool` and `insFronted` are NEVER both nonzero on any live market. -/
def SvmMktPotMutex (mData : Ptr) (s : SvmState) : Prop :=
  s.readU64 (mData + MktOff.realizedPool) = 0 ∨ s.readU64 (mData + MktOff.insFronted) = 0

/-- Helper: `SvmMktPotMutex` is preserved whenever `realizedPool` and `insFronted` are unchanged. -/
theorem svmMktPotMutex_of_fields_eq {mData : Ptr} {s s' : SvmState}
    (hR : s'.readU64 (mData + MktOff.realizedPool) = s.readU64 (mData + MktOff.realizedPool))
    (hF : s'.readU64 (mData + MktOff.insFronted) = s.readU64 (mData + MktOff.insFronted)) :
    SvmMktPotMutex mData s → SvmMktPotMutex mData s' := by
  unfold SvmMktPotMutex; rw [hR, hF]; exact id

/-- Helper: `SvmMktPotMutex` is preserved whenever neither `realizedPool` nor `insFronted` increases. -/
theorem svmMktPotMutex_of_le {mData : Ptr} {s s' : SvmState}
    (hR : (s'.readU64 (mData + MktOff.realizedPool)).toNat ≤ (s.readU64 (mData + MktOff.realizedPool)).toNat)
    (hF : (s'.readU64 (mData + MktOff.insFronted)).toNat ≤ (s.readU64 (mData + MktOff.insFronted)).toNat) :
    SvmMktPotMutex mData s → SvmMktPotMutex mData s' := fun h => by
  have h0 : (0 : UInt64).toNat = 0 := rfl
  rcases h with hR0 | hF0
  · left; rw [hR0, h0] at hR; exact UInt64.toNat_inj.mp (by omega)
  · right; rw [hF0, h0] at hF; exact UInt64.toNat_inj.mp (by omega)

/-- **Svm-Level Wrapping Fronting Counter Invariant (`SvmMktFrontCounterInv`)**:
    Matches `Spec.ChainMktFrontCounterInv`: on every active or winding-down market,
    `insFronted + cumRepaid = cumFronted` in exact wrapping `UInt64` arithmetic. -/
def SvmMktFrontCounterInv (mData : Ptr) (s : SvmState) : Prop :=
  (s.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∨
   s.readU8 (mData + MktOff.status) = STATUS_WINDDOWN) →
  s.readU64 (mData + MktOff.insFronted) + s.readU64 (mData + MktOff.cumRepaid) =
    s.readU64 (mData + MktOff.cumFronted)

/-- Helper: `SvmMktFrontCounterInv` is preserved whenever `status`, `insFronted`, `cumRepaid`,
    and `cumFronted` are unchanged. -/
theorem svmMktFrontCounterInv_of_fields_eq {mData : Ptr} {s s' : SvmState}
    (hSt : s'.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status))
    (hF  : s'.readU64 (mData + MktOff.insFronted) = s.readU64 (mData + MktOff.insFronted))
    (hR  : s'.readU64 (mData + MktOff.cumRepaid) = s.readU64 (mData + MktOff.cumRepaid))
    (hC  : s'.readU64 (mData + MktOff.cumFronted) = s.readU64 (mData + MktOff.cumFronted)) :
    SvmMktFrontCounterInv mData s → SvmMktFrontCounterInv mData s' := fun hInv hAct => by
  rw [hF, hR, hC]; exact hInv (by rw [← hSt]; exact hAct)

/-- Helper: `SvmMktFrontCounterInv` is preserved whenever pre-resolution status implies pre-state
    was pre-resolution and the three counters are unchanged. -/
theorem svmMktFrontCounterInv_of_status_imp {mData : Ptr} {s s' : SvmState}
    (hSt : (s'.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∨
            s'.readU8 (mData + MktOff.status) = STATUS_WINDDOWN) →
           (s.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∨
            s.readU8 (mData + MktOff.status) = STATUS_WINDDOWN))
    (hF  : s'.readU64 (mData + MktOff.insFronted) = s.readU64 (mData + MktOff.insFronted))
    (hR  : s'.readU64 (mData + MktOff.cumRepaid) = s.readU64 (mData + MktOff.cumRepaid))
    (hC  : s'.readU64 (mData + MktOff.cumFronted) = s.readU64 (mData + MktOff.cumFronted)) :
    SvmMktFrontCounterInv mData s → SvmMktFrontCounterInv mData s' := fun hInv hAct => by
  rw [hF, hR, hC]; exact hInv (hSt hAct)

/-! #### Kernel 2: `creditMarketFromLoser` (Senior `insFronted → I_m` Repay + `cumRepaid` + `R_m` Credit) -/

def CreditLoserFootprint (dData mData : Ptr) : UInt64 → Prop :=
  fun x =>
    inSpan (mData + MktOff.insFronted) 8 x ∨
    inSpan (mData + MktOff.insurance) 8 x ∨
    inSpan (dData + DexOff.totalInsurance) 8 x ∨
    inSpan (mData + MktOff.cumRepaid) 8 x ∨
    inSpan (mData + MktOff.realizedPool) 8 x ∨
    inSpan (dData + DexOff.totalResidual) 8 x

theorem kernel_creditMarketFromLoser_spec (dData mData capDeb : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hok : Program.creditMarketFromLoser dData mData capDeb s = .ok () s') :
    let mF1 := (s.readU64 (mData + MktOff.insFronted)).toNat
    let mF2 := (s'.readU64 (mData + MktOff.insFronted)).toNat
    let mI1 := (s.readU64 (mData + MktOff.insurance)).toNat
    let mI2 := (s'.readU64 (mData + MktOff.insurance)).toNat
    let dI1 := (s.readU64 (dData + DexOff.totalInsurance)).toNat
    let dI2 := (s'.readU64 (dData + DexOff.totalInsurance)).toNat
    let mR1 := (s.readU64 (mData + MktOff.realizedPool)).toNat
    let mR2 := (s'.readU64 (mData + MktOff.realizedPool)).toNat
    let dR1 := (s.readU64 (dData + DexOff.totalResidual)).toNat
    let dR2 := (s'.readU64 (dData + DexOff.totalResidual)).toNat
    let repay := min capDeb.toNat mF1
    memEqOutside s'.mem s.mem (CreditLoserFootprint dData mData) ∧ s'.stackSp = s.stackSp ∧
    mF2 + repay = mF1 ∧
    mI2 = mI1 + repay ∧
    dI2 = dI1 + repay ∧
    mR2 = mR1 + (capDeb.toNat - repay) ∧
    dR2 = dR1 + (capDeb.toNat - repay) ∧
    mI2 + mF2 = mI1 + mF1 ∧
    dI2 + mF2 = dI1 + mF1 ∧
    mR2 + mF1 = mR1 + mF2 + capDeb.toNat ∧
    dI2 + dR2 = dI1 + dR1 + capDeb.toNat ∧
    mI1 ≤ mI2 ∧
    (SvmMktMaxFrontValid mData s → SvmMktMaxFrontValid mData s') ∧
    (SvmMktPotMutex mData s → SvmMktPotMutex mData s') ∧
    (SvmMktFrontCounterInv mData s → SvmMktFrontCounterInv mData s') := by
  have hNW_D := fun o hf' => (hd.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  unfold Program.creditMarketFromLoser at hok
  have hok := bind_loadU64_ok hok
  let fronted := s.readU64 (mData + MktOff.insFronted)
  have hFrDef : fronted.toNat = (s.readU64 (mData + MktOff.insFronted)).toNat := rfl
  let repay := if capDeb < fronted then capDeb else fronted
  have hRepNat : repay.toNat = min capDeb.toNat fronted.toNat := by
    change (if capDeb < fronted then capDeb else fronted).toNat = _
    by_cases h : capDeb < fronted
    · simp only [h, ↓reduceIte]; have := UInt64.lt_iff_toNat_lt.mp h; omega
    · simp only [h, ↓reduceIte]; have : ¬ capDeb.toNat < fronted.toNat := fun h' => h (UInt64.lt_iff_toNat_lt.mpr h'); omega
  rcases do_if3_bind_jp_ok hok with ⟨s1, hRepStep, hToRStep⟩
  have hS1 : memEqOutside s1.mem s.mem (fun x =>
      inSpan (mData + MktOff.insFronted) 8 x ∨ inSpan (mData + MktOff.insurance) 8 x ∨
      inSpan (dData + DexOff.totalInsurance) 8 x ∨ inSpan (mData + MktOff.cumRepaid) 8 x) ∧
      s1.stackSp = s.stackSp ∧
      (s1.readU64 (mData + MktOff.insFronted)).toNat + repay.toNat = fronted.toNat ∧
      s1.readU64 (mData + MktOff.insFronted) = fronted - repay ∧
      (s1.readU64 (mData + MktOff.insurance)).toNat = (s.readU64 (mData + MktOff.insurance)).toNat + repay.toNat ∧
      (s1.readU64 (dData + DexOff.totalInsurance)).toNat = (s.readU64 (dData + DexOff.totalInsurance)).toNat + repay.toNat ∧
      s1.readU64 (mData + MktOff.cumRepaid) = s.readU64 (mData + MktOff.cumRepaid) + repay := by
    change (if repay > 0 then (Program.subU64At mData MktOff.insFronted repay >>= fun _ =>
        Program.addU64At mData MktOff.insurance repay >>= fun _ =>
        Program.addU64At dData DexOff.totalInsurance repay >>= fun _ =>
        loadU64 mData MktOff.cumRepaid >>= fun cr =>
        storeU64 mData MktOff.cumRepaid (cr + repay)) else pure ()) s = .ok () s1 at hRepStep
    by_cases hp : repay > 0
    · simp only [hp, ↓reduceIte, bind_ok_iff] at hRepStep
      rcases hRepStep with ⟨_, sa, hSubF, _, sb, hAddMI, _, sc, hAddDI, cr, sc', hLdCR, hStCR⟩
      rw [loadU64_ok_iff] at hLdCR; rcases hLdCR with ⟨rfl, hsc'⟩; subst sc'
      rw [storeU64_ok_iff] at hStCR; subst s1
      have ⟨hMF, hSpF, hRF⟩ := subU64At_step hm (by decide) hSubF
      have ⟨hMI, hSpI, hRI, hRDI⟩ := pair_add_step hm hd (by decide) (by decide) (spansDisjoint_symm hDM)
        ((bind_ok_iff _ _ () sa sc).mpr ⟨(), sb, hAddMI, hAddDI⟩)
      have hMSc : memEqOutside sc.mem s.mem (fun x =>
          inSpan (mData + MktOff.insFronted) 8 x ∨ inSpan (mData + MktOff.insurance) 8 x ∨
          inSpan (dData + DexOff.totalInsurance) 8 x) := fun x hx => by
        rw [hMI x (by rintro (h | h); exact hx (Or.inr (Or.inl h)); exact hx (Or.inr (Or.inr h))),
            hMF x (fun h => hx (Or.inl h))]
      have hReadMI : sa.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) :=
        readU64_eq_of_memEqRange (hNW_M MktOff.insurance (by decide)) fun x hx =>
          hMF x (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)
      have hReadDI : sa.readU64 (dData + DexOff.totalInsurance) = s.readU64 (dData + DexOff.totalInsurance) :=
        readU64_eq_of_memEqRange (hNW_D DexOff.totalInsurance (by decide)) fun x hx =>
          hMF x (spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx)
      have hReadCR : sc.readU64 (mData + MktOff.cumRepaid) = s.readU64 (mData + MktOff.cumRepaid) :=
        readU64_eq_of_memEqRange (hNW_M MktOff.cumRepaid (by decide)) fun x hx =>
          hMSc x (by rintro (h | h | h)
                     · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                     · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                     · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h)
      have hNW_CR := hNW_M MktOff.cumRepaid (by decide)
      have hReadF1 : (sc.writeU64 (mData + MktOff.cumRepaid) (sc.readU64 (mData + MktOff.cumRepaid) + repay)).readU64 (mData + MktOff.insFronted) =
          sa.readU64 (mData + MktOff.insFronted) := by
        rw [readU64_eq_of_memEqRange (hNW_M MktOff.insFronted (by decide)) fun x hx =>
              mem_writeU64_outside_span sc _ x _ hNW_CR (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)]
        exact readU64_eq_of_memEqRange (hNW_M MktOff.insFronted (by decide)) fun x hx =>
          hMI x (by rintro (h | h)
                    · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                    · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h)
      have hReadMI1 : (sc.writeU64 (mData + MktOff.cumRepaid) (sc.readU64 (mData + MktOff.cumRepaid) + repay)).readU64 (mData + MktOff.insurance) =
          sc.readU64 (mData + MktOff.insurance) :=
        readU64_eq_of_memEqRange (hNW_M MktOff.insurance (by decide)) fun x hx =>
          mem_writeU64_outside_span sc _ x _ hNW_CR (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)
      have hReadDI1 : (sc.writeU64 (mData + MktOff.cumRepaid) (sc.readU64 (mData + MktOff.cumRepaid) + repay)).readU64 (dData + DexOff.totalInsurance) =
          sc.readU64 (dData + DexOff.totalInsurance) :=
        readU64_eq_of_memEqRange (hNW_D DexOff.totalInsurance (by decide)) fun x hx =>
          mem_writeU64_outside_span sc _ x _ hNW_CR (spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx)
      rw [hReadMI] at hRI; rw [hReadDI] at hRDI
      have hF1Sub : (sc.writeU64 (mData + MktOff.cumRepaid) (sc.readU64 (mData + MktOff.cumRepaid) + repay)).readU64 (mData + MktOff.insFronted) =
          fronted - repay := UInt64.toNat_inj.mp (by rw [hReadF1, u64_sub_toNat_noWrap (by omega)]; omega)
      refine ⟨fun x hx => ?_, hSpI.trans hSpF, by rw [hReadF1]; exact hRF, hF1Sub,
        by rw [hReadMI1]; exact hRI, by rw [hReadDI1]; exact hRDI,
        by rw [SvmState.readU64_writeU64_same, hReadCR]⟩
      rw [mem_writeU64_outside_span sc _ x _ hNW_CR (fun h => hx (Or.inr (Or.inr (Or.inr h)))),
          hMSc x (by rintro (h | h | h); exact hx (Or.inl h); exact hx (Or.inr (Or.inl h)); exact hx (Or.inr (Or.inr (Or.inl h))))]
    · simp only [hp, ↓reduceIte, pure_ok_iff] at hRepStep; rcases hRepStep with ⟨_, hs1⟩; subst s1
      have h0Nat : repay.toNat = 0 := by have : ¬ 0 < repay.toNat := fun h => hp (UInt64.lt_iff_toNat_lt.mpr h); omega
      have h0Eq : repay = 0 := UInt64.toNat_inj.mp h0Nat
      exact ⟨memEqOutside_refl _ _, rfl, by omega, by rw [h0Eq, UInt64.sub_zero], by omega, by omega,
        by rw [h0Eq, UInt64.add_zero]⟩
  let toR := capDeb - repay
  have hToRNat : toR.toNat = capDeb.toNat - repay.toNat := u64_sub_toNat_noWrap (by omega)
  have hS2 : memEqOutside s'.mem s1.mem (fun x =>
      inSpan (mData + MktOff.realizedPool) 8 x ∨ inSpan (dData + DexOff.totalResidual) 8 x) ∧
      s'.stackSp = s1.stackSp ∧
      (s'.readU64 (mData + MktOff.realizedPool)).toNat = (s1.readU64 (mData + MktOff.realizedPool)).toNat + toR.toNat ∧
      (s'.readU64 (dData + DexOff.totalResidual)).toNat = (s1.readU64 (dData + DexOff.totalResidual)).toNat + toR.toNat := by
    change (if toR > 0 then (do Program.addU64At mData MktOff.realizedPool toR; Program.addU64At dData DexOff.totalResidual toR) else pure ()) s1 = .ok () s' at hToRStep
    by_cases hp : toR > 0
    · simp only [hp, ↓reduceIte] at hToRStep
      exact pair_add_step hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hToRStep
    · simp only [hp, ↓reduceIte, pure_ok_iff] at hToRStep; rcases hToRStep with ⟨_, hs'⟩; subst s'
      have h0 : toR.toNat = 0 := by have : ¬ 0 < toR.toNat := fun h => hp (UInt64.lt_iff_toNat_lt.mpr h); omega
      exact ⟨memEqOutside_refl _ _, rfl, by omega, by omega⟩
  have hMOut : memEqOutside s'.mem s.mem (CreditLoserFootprint dData mData) := fun x hx => by
    rw [hS2.1 x (by rintro (h | h); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))),
        hS1.1 x (by rintro (h | h | h | h); exact hx (Or.inl h); exact hx (Or.inr (Or.inl h)); exact hx (Or.inr (Or.inr (Or.inl h))); exact hx (Or.inr (Or.inr (Or.inr (Or.inl h)))))]
  have hS1mR : s1.readU64 (mData + MktOff.realizedPool) = s.readU64 (mData + MktOff.realizedPool) :=
    readU64_eq_of_memEqRange (hNW_M MktOff.realizedPool (by decide)) fun x hx =>
      hS1.1 x (by rintro (h | h | h | h)
                  · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                  · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                  · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
                  · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h)
  have hS1dR : s1.readU64 (dData + DexOff.totalResidual) = s.readU64 (dData + DexOff.totalResidual) :=
    readU64_eq_of_memEqRange (hNW_D DexOff.totalResidual (by decide)) fun x hx =>
      hS1.1 x (by rintro (h | h | h | h)
                  · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
                  · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
                  · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h
                  · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h)
  have hS2mF : s'.readU64 (mData + MktOff.insFronted) = s1.readU64 (mData + MktOff.insFronted) :=
    readU64_eq_of_memEqRange (hNW_M MktOff.insFronted (by decide)) fun x hx =>
      hS2.1 x (by rintro (h | h)
                  · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                  · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h)
  have hS2mI : s'.readU64 (mData + MktOff.insurance) = s1.readU64 (mData + MktOff.insurance) :=
    readU64_eq_of_memEqRange (hNW_M MktOff.insurance (by decide)) fun x hx =>
      hS2.1 x (by rintro (h | h)
                  · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                  · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h)
  have hS2dI : s'.readU64 (dData + DexOff.totalInsurance) = s1.readU64 (dData + DexOff.totalInsurance) :=
    readU64_eq_of_memEqRange (hNW_D DexOff.totalInsurance (by decide)) fun x hx =>
      hS2.1 x (by rintro (h | h)
                  · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
                  · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h)
  have hS2mCR : s'.readU64 (mData + MktOff.cumRepaid) = s1.readU64 (mData + MktOff.cumRepaid) :=
    readU64_eq_of_memEqRange (hNW_M MktOff.cumRepaid (by decide)) fun x hx =>
      hS2.1 x (by rintro (h | h)
                  · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                  · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h)
  have hMaxEq : s'.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) :=
    DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hMOut fun x hx hr => by
      rcases hr with h | h | h | h | h | h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
  have hStEq : s'.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) := by
    have hInSt : inSpan (mData + MktOff.status) 1 (mData + MktOff.status) :=
      ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
    exact hMOut _ (by
      rintro (h | h | h | h | h | h)
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h
      · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInSt h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h
      · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInSt h)
  have hCFEq : s'.readU64 (mData + MktOff.cumFronted) = s.readU64 (mData + MktOff.cumFronted) :=
    readU64_eq_of_memEqRange (hNW_M MktOff.cumFronted (by decide)) fun x hx =>
      hMOut x (by
        rintro (h | h | h | h | h | h)
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h)
  have hF2e := hS1.2.2.1; rw [← hS2mF] at hF2e
  have hF2Sub : s'.readU64 (mData + MktOff.insFronted) = fronted - repay := hS2mF.trans hS1.2.2.2.1
  have hI2e := hS1.2.2.2.2.1; rw [← hS2mI] at hI2e
  have hDI2e := hS1.2.2.2.2.2.1; rw [← hS2dI] at hDI2e
  have hCR2e : s'.readU64 (mData + MktOff.cumRepaid) = s.readU64 (mData + MktOff.cumRepaid) + repay :=
    hS2mCR.trans hS1.2.2.2.2.2.2
  have hR2e := hS2.2.2.1; rw [hS1mR] at hR2e
  have hDR2e := hS2.2.2.2; rw [hS1dR] at hDR2e
  have hPotMutex : SvmMktPotMutex mData s → SvmMktPotMutex mData s' := fun hPM => by
    have h0 : (0 : UInt64).toNat = 0 := rfl
    rcases hPM with hR0 | hF0
    · rw [hR0, h0] at hR2e
      by_cases hCapLe : capDeb.toNat ≤ fronted.toNat
      · left; exact UInt64.toNat_inj.mp (by omega)
      · right; exact UInt64.toNat_inj.mp (by omega)
    · rw [hF0, h0] at hFrDef
      right; exact UInt64.toNat_inj.mp (by omega)
  have hFrontCnt : SvmMktFrontCounterInv mData s → SvmMktFrontCounterInv mData s' := fun hFC hAct => by
    rw [hF2Sub, hCR2e, hCFEq]
    exact u64_front_counter_repay (hFC (by rw [← hStEq]; exact hAct))
  dsimp only
  exact ⟨hMOut, hS2.2.1.trans hS1.2.1,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    svmMktMaxFrontValid_of_le hMaxEq (by omega), hPotMutex, hFrontCnt⟩

/-! #### Kernel 1: `writeOffShortfall` (Bad-Debt Buffer Charge + Senior Repay — NEVER touches `mData.insurance`!) -/

def WriteOffShortfallFootprint (dData mData : Ptr) (allowBankrupt : Bool := true) : UInt64 → Prop :=
  fun x =>
    allowBankrupt = true ∧
    (inSpan (mData + MktOff.buffer) 8 x ∨
     inSpan (dData + DexOff.totalBuffer) 8 x ∨
     inSpan (mData + MktOff.cumBadDebtPaid) 8 x ∨
     CreditLoserFootprint dData mData x)

theorem kernel_writeOffShortfall_spec (dData mData sf ret : UInt64) (allowBankrupt : Bool) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hok : Program.writeOffShortfall dData mData sf allowBankrupt s = .ok ret s') :
    let mB1 := (s.readU64 (mData + MktOff.buffer)).toNat
    let mB2 := (s'.readU64 (mData + MktOff.buffer)).toNat
    let dB1 := (s.readU64 (dData + DexOff.totalBuffer)).toNat
    let dB2 := (s'.readU64 (dData + DexOff.totalBuffer)).toNat
    let dI1 := (s.readU64 (dData + DexOff.totalInsurance)).toNat
    let dI2 := (s'.readU64 (dData + DexOff.totalInsurance)).toNat
    let dR1 := (s.readU64 (dData + DexOff.totalResidual)).toNat
    let dR2 := (s'.readU64 (dData + DexOff.totalResidual)).toNat
    let mI1 := (s.readU64 (mData + MktOff.insurance)).toNat
    let mI2 := (s'.readU64 (mData + MktOff.insurance)).toNat
    let mF1 := (s.readU64 (mData + MktOff.insFronted)).toNat
    let mF2 := (s'.readU64 (mData + MktOff.insFronted)).toNat
    let mR1 := (s.readU64 (mData + MktOff.realizedPool)).toNat
    let mR2 := (s'.readU64 (mData + MktOff.realizedPool)).toNat
    let bufCharge := min sf.toNat mB1
    memEqOutside s'.mem s.mem (WriteOffShortfallFootprint dData mData allowBankrupt) ∧
    s'.stackSp = s.stackSp ∧ ret = sf ∧
    (sf = 0 → s' = s) ∧
    (sf ≠ 0 → allowBankrupt = true) ∧
    mB2 + bufCharge = mB1 ∧
    dB2 + bufCharge = dB1 ∧
    dI2 + dR2 = dI1 + dR1 + bufCharge ∧
    dI2 + dR2 + dB2 = dI1 + dR1 + dB1 ∧
    mI2 + mF2 = mI1 + mF1 ∧
    dI2 + mF2 = dI1 + mF1 ∧
    mR2 + mF1 = mR1 + mF2 + bufCharge ∧
    mI1 ≤ mI2 ∧
    (SvmMktMaxFrontValid mData s → SvmMktMaxFrontValid mData s') ∧
    (SvmMktPotMutex mData s → SvmMktPotMutex mData s') ∧
    (SvmMktFrontCounterInv mData s → SvmMktFrontCounterInv mData s') := by
  have hNW_D := fun o hf' => (hd.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  unfold Program.writeOffShortfall at hok
  by_cases h0 : sf = 0
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte, pure_ok_iff] at hok
    rcases hok with ⟨rfl, hs'⟩; subst s'
    have h0N : (0 : UInt64).toNat = 0 := rfl
    exact ⟨memEqOutside_refl _ _, rfl, rfl, fun _ => rfl, fun h => absurd rfl h,
      by rw [h0N, Nat.zero_min]; omega, by rw [h0N, Nat.zero_min]; omega,
      by rw [h0N, Nat.zero_min]; omega, rfl, rfl, rfl,
      by rw [h0N, Nat.zero_min]; omega, Nat.le_refl _, id, id, id⟩
  · have hf : (sf == 0) = false := beq_false_of_ne h0
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hok
    cases allowBankrupt with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, bind_ok_iff] at hok
      rcases hok with ⟨_, _, hFail, _⟩; unfold SolanaM.fail at hFail; cases hFail
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      have hok := bind_loadU64_ok hok
      let buf := s.readU64 (mData + MktOff.buffer)
      let c := if sf < buf then sf else buf
      have hCNat : c.toNat = min sf.toNat buf.toNat := by
        change (if sf < buf then sf else buf).toNat = _
        by_cases h : sf < buf
        · simp only [h, ↓reduceIte]; have := UInt64.lt_iff_toNat_lt.mp h; omega
        · simp only [h, ↓reduceIte]; have : ¬ sf.toNat < buf.toNat := fun h' => h (UInt64.lt_iff_toNat_lt.mpr h'); omega
      by_cases hPos : (if sf < s.readU64 (mData + MktOff.buffer) then sf else s.readU64 (mData + MktOff.buffer)) > 0
      · simp only [hPos, ↓reduceIte, bind_ok_iff] at hok
        rcases hok with ⟨_, sa, hSubMB, _, sb, hSubDB, bd, sb', hLdBD, _, sc, hStBD, _, sd, hCred, hRet⟩
        rw [loadU64_ok_iff] at hLdBD; rcases hLdBD with ⟨rfl, hsb'⟩; subst sb'
        rw [storeU64_ok_iff] at hStBD; subst sc
        rw [pure_ok_iff] at hRet; rcases hRet with ⟨rfl, hs'⟩; subst sd
        have ⟨hMBD, hSpBD, hRMB, hRDB⟩ := pair_sub_step hm hd (by decide) (by decide) (spansDisjoint_symm hDM)
          ((bind_ok_iff _ _ () s sb).mpr ⟨(), sa, hSubMB, hSubDB⟩)
        have hNW_BD := hNW_M MktOff.cumBadDebtPaid (by decide)
        let sc := sb.writeU64 (mData + MktOff.cumBadDebtPaid) (sb.readU64 (mData + MktOff.cumBadDebtPaid) + c)
        have hScOut : memEqOutside sc.mem s.mem (fun x =>
            inSpan (mData + MktOff.buffer) 8 x ∨ inSpan (dData + DexOff.totalBuffer) 8 x ∨
            inSpan (mData + MktOff.cumBadDebtPaid) 8 x) := fun x hx => by
          rw [mem_writeU64_outside_span sb _ x _ hNW_BD (fun h => hx (Or.inr (Or.inr h))),
              hMBD x (by rintro (h | h); exact hx (Or.inl h); exact hx (Or.inr (Or.inl h)))]
        have ⟨hML, hSpL, _, _, _, _, _, hNavL, hDNavL, hMRFL, hDIRL, hILeL, hFrL, hPmL, hFCL⟩ :=
          kernel_creditMarketFromLoser_spec dData mData c sc s' hd hm hDM hCred
        have hMOut : memEqOutside s'.mem s.mem (WriteOffShortfallFootprint dData mData true) := fun x hx => by
          rw [hML x (fun h => hx ⟨rfl, Or.inr (Or.inr (Or.inr h))⟩),
              hScOut x (by rintro (h | h | h); exact hx ⟨rfl, Or.inl h⟩; exact hx ⟨rfl, Or.inr (Or.inl h)⟩; exact hx ⟨rfl, Or.inr (Or.inr (Or.inl h))⟩)]
        have hScD : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat →
            ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalBuffer, size := 8 } = true →
            sc.readU64 (dData + o) = s.readU64 (dData + o) := fun o hf' hdj =>
          readU64_eq_of_memEqRange (hNW_D o hf') fun x hx => hScOut x (by
            rintro (h | h | h)
            · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
            · exact spanValid_field_disj hd hf' (by decide) hdj hx h
            · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h)
        have hScM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
            ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.buffer, size := 8 } = true →
            ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.cumBadDebtPaid, size := 8 } = true →
            sc.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' d1 d2 =>
          readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => hScOut x (by
            rintro (h | h | h)
            · exact spanValid_field_disj hm hf' (by decide) d1 hx h
            · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
            · exact spanValid_field_disj hm hf' (by decide) d2 hx h)
        have hScMax : sc.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) :=
          DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hScOut fun x hx hr => by
            rcases hr with h | h | h
            · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
            · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
            · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        have hInSt : inSpan (mData + MktOff.status) 1 (mData + MktOff.status) :=
          ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
        have hScSt : sc.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) :=
          hScOut _ (by rintro (h | h | h)
                       · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h
                       · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInSt h
                       · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h)
        have hMB2 : s'.readU64 (mData + MktOff.buffer) = sb.readU64 (mData + MktOff.buffer) := by
          rw [readU64_eq_of_memEqRange (hNW_M MktOff.buffer (by decide)) fun x hx => hML x (by
            rintro (h | h | h | h | h | h)
            · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
            · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
            · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
            · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
            · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
            · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h)]
          exact readU64_eq_of_memEqRange (hNW_M MktOff.buffer (by decide)) fun x hx =>
            mem_writeU64_outside_span sb _ x _ hNW_BD (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)
        have hDB2 : s'.readU64 (dData + DexOff.totalBuffer) = sb.readU64 (dData + DexOff.totalBuffer) := by
          rw [readU64_eq_of_memEqRange (hNW_D DexOff.totalBuffer (by decide)) fun x hx => hML x (by
            rintro (h | h | h | h | h | h)
            · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
            · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
            · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h
            · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
            · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
            · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h)]
          exact readU64_eq_of_memEqRange (hNW_D DexOff.totalBuffer (by decide)) fun x hx =>
            mem_writeU64_outside_span sb _ x _ hNW_BD (spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx)
        rw [hScD DexOff.totalInsurance (by decide) (by decide), hScD DexOff.totalResidual (by decide) (by decide)] at hDIRL
        rw [hScM MktOff.insurance (by decide) (by decide) (by decide), hScM MktOff.insFronted (by decide) (by decide) (by decide)] at hNavL
        rw [hScD DexOff.totalInsurance (by decide) (by decide), hScM MktOff.insFronted (by decide) (by decide) (by decide)] at hDNavL
        rw [hScM MktOff.realizedPool (by decide) (by decide) (by decide), hScM MktOff.insFronted (by decide) (by decide) (by decide)] at hMRFL
        rw [hScM MktOff.insurance (by decide) (by decide) (by decide)] at hILeL
        dsimp only
        refine ⟨hMOut, hSpL.trans hSpBD, rfl, fun hz => absurd hz h0, fun _ => rfl,
          by rw [hMB2, ← hCNat]; exact hRMB, by rw [hDB2, ← hCNat]; exact hRDB,
          by rw [← hCNat]; exact hDIRL,
          by rw [hDB2, hDIRL, Nat.add_assoc, Nat.add_comm c.toNat,
                 show (sb.readU64 (dData + DexOff.totalBuffer)).toNat + c.toNat =
                   (s.readU64 (dData + DexOff.totalBuffer)).toNat from hRDB],
          hNavL, hDNavL, by rw [← hCNat]; exact hMRFL, hILeL,
          fun hFr => hFrL (svmMktMaxFrontValid_of_fields_eq hScMax (hScM MktOff.insFronted (by decide) (by decide) (by decide)) hFr),
          fun hPm => hPmL (svmMktPotMutex_of_fields_eq (hScM MktOff.realizedPool (by decide) (by decide) (by decide)) (hScM MktOff.insFronted (by decide) (by decide) (by decide)) hPm),
          fun hFC => hFCL (svmMktFrontCounterInv_of_fields_eq hScSt
            (hScM MktOff.insFronted (by decide) (by decide) (by decide))
            (hScM MktOff.cumRepaid (by decide) (by decide) (by decide))
            (hScM MktOff.cumFronted (by decide) (by decide) (by decide)) hFC)⟩
      · simp only [hPos, ↓reduceIte, pure_ok_iff] at hok
        rcases hok with ⟨rfl, hs'⟩; subst s'
        have hC0 : c.toNat = 0 := by have : ¬ 0 < c.toNat := fun h => hPos (UInt64.lt_iff_toNat_lt.mpr h); omega
        have hMin0 : min ret.toNat (s.readU64 (mData + MktOff.buffer)).toNat = 0 := by
          dsimp only [buf] at hCNat; rw [← hCNat]; exact hC0
        exact ⟨memEqOutside_refl _ _, rfl, rfl, fun hz => absurd hz h0, fun _ => rfl,
          by rw [hMin0]; omega, by rw [hMin0]; omega, by rw [hMin0]; omega, rfl, rfl, rfl,
          by rw [hMin0]; omega, Nat.le_refl _, id, id, id⟩

theorem writesWithin_writeOffShortfall (dData mData sf : UInt64) (allowBankrupt : Bool)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size) :
    WritesWithin (WriteOffShortfallFootprint dData mData allowBankrupt)
      (Program.writeOffShortfall dData mData sf allowBankrupt) :=
  fun s r s' hok => (kernel_writeOffShortfall_spec dData mData sf r allowBankrupt s s' hd hm hDM hok).1

/-! #### Kernel 3: `settleFirewallLoss` (P1 Firewall Inequality + P4 Value Identity + 5-Bucket + Buffer Charge + Fronting) -/

def SettleFirewallFootprint (dData mData fData lp : Ptr) (allowBankrupt : Bool := true) : UInt64 → Prop :=
  fun x =>
    inSpan (dData + DexOff.totalInsurance) 8 x ∨ inSpan (mData + MktOff.insurance) 8 x ∨
    inSpan (mData + MktOff.insFronted) 8 x ∨ inSpan (mData + MktOff.cumRepaid) 8 x ∨
    inSpan (fData + PflOff.capital) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x ∨
    inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (dData + DexOff.totalCapital) 8 x ∨
    inSpan (dData + DexOff.totalResidual) 8 x ∨ inSpan (mData + MktOff.realizedPool) 8 x ∨
    inSpan (mData + MktOff.totalPosPnl) 8 x ∨
    (allowBankrupt = true ∧
      (inSpan (mData + MktOff.buffer) 8 x ∨ inSpan (dData + DexOff.totalBuffer) 8 x ∨
       inSpan (mData + MktOff.cumBadDebtPaid) 8 x))

theorem kernel_settleFirewallLoss_spec (dData mData fData lp posPnl loss posPnl' sf : UInt64)
    (allowBankrupt : Bool) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData)
    (slotIdx : UInt64) (hIdx : slotIdx.toNat < 8) (hLpEq : lp = Program.legPtrAt fData slotIdx)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hok : Program.settleFirewallLoss dData mData fData lp posPnl loss allowBankrupt s = .ok (posPnl', sf) s') :
    let freeCap1 := (s.readU64 (fData + PflOff.capital)).toNat
    let totLock1 := (s.readU64 (fData + PflOff.totalLockedMm)).toNat
    let legLock1 := (s.readU64 (lp + LegOff.lockedMm)).toNat
    let freeCap2 := (s'.readU64 (fData + PflOff.capital)).toNat
    let totLock2 := (s'.readU64 (fData + PflOff.totalLockedMm)).toNat
    let dC1 := (s.readU64 (dData + DexOff.totalCapital)).toNat
    let dI1 := (s.readU64 (dData + DexOff.totalInsurance)).toNat
    let dR1 := (s.readU64 (dData + DexOff.totalResidual)).toNat
    let dB1 := (s.readU64 (dData + DexOff.totalBuffer)).toNat
    let dC2 := (s'.readU64 (dData + DexOff.totalCapital)).toNat
    let dI2 := (s'.readU64 (dData + DexOff.totalInsurance)).toNat
    let dR2 := (s'.readU64 (dData + DexOff.totalResidual)).toNat
    let dB2 := (s'.readU64 (dData + DexOff.totalBuffer)).toNat
    let mP1 := (s.readU64 (mData + MktOff.totalPosPnl)).toNat
    let mR1 := (s.readU64 (mData + MktOff.realizedPool)).toNat
    let mI1 := (s.readU64 (mData + MktOff.insurance)).toNat
    let mF1 := (s.readU64 (mData + MktOff.insFronted)).toNat
    let mB1 := (s.readU64 (mData + MktOff.buffer)).toNat
    let mP2 := (s'.readU64 (mData + MktOff.totalPosPnl)).toNat
    let mR2 := (s'.readU64 (mData + MktOff.realizedPool)).toNat
    let mI2 := (s'.readU64 (mData + MktOff.insurance)).toNat
    let mF2 := (s'.readU64 (mData + MktOff.insFronted)).toNat
    let mB2 := (s'.readU64 (mData + MktOff.buffer)).toNat
    let capDeb := (freeCap1 - freeCap2) + (totLock1 - totLock2)
    let bufCharge := min sf.toNat mB1
    memEqOutside s'.mem s.mem (SettleFirewallFootprint dData mData fData lp allowBankrupt) ∧ s'.stackSp = s.stackSp ∧
    dC2 + capDeb = dC1 ∧ dB2 + bufCharge = dB1 ∧ mB2 + bufCharge = mB1 ∧
    dI2 + dR2 = dI1 + dR1 + capDeb + bufCharge ∧
    dC2 + dI2 + dR2 + dB2 = dC1 + dI1 + dR1 + dB1 ∧
    mI2 + mF2 = mI1 + mF1 ∧ dI2 + mF2 = dI1 + mF1 ∧
    sf.toNat ≤ loss.toNat - posPnl.toNat - legLock1 ∧
    capDeb ≤ freeCap1 + legLock1 ∧ capDeb ≤ loss.toNat ∧
    freeCap2 + totLock2 + capDeb = freeCap1 + totLock1 ∧
    (freeCap1 + totLock1) - (freeCap1 + legLock1) ≤ freeCap2 + totLock2 ∧
    mP2 + mR1 + mF2 + loss.toNat + bufCharge = mP1 + mR2 + mF1 + sf.toNat ∧
    posPnl'.toNat = posPnl.toNat - min loss.toNat posPnl.toNat ∧
    (sf ≠ 0 → allowBankrupt = true) ∧
    mI1 ≤ mI2 ∧
    (SvmMktMaxFrontValid mData s → SvmMktMaxFrontValid mData s') ∧
    (SvmMktPotMutex mData s → SvmMktPotMutex mData s') ∧
    (SvmMktFrontCounterInv mData s → SvmMktFrontCounterInv mData s') := by
  subst hLpEq
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjDLp : spansDisjoint dData DexOff.size lp PflOff.legStride := by
    have hL : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_toNat hf hIdx
    have : PflOff.size.toNat = 976 := rfl; have : PflOff.legStride.toNat = 104 := rfl
    unfold spansDisjoint at hDF ⊢; rcases hDF with h | h <;> omega
  have hDisjMLp : spansDisjoint mData MktOff.size lp PflOff.legStride := by
    have hL : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_toNat hf hIdx
    have : PflOff.size.toNat = 976 := rfl; have : PflOff.legStride.toNat = 104 := rfl
    unfold spansDisjoint at hMF ⊢; rcases hMF with h | h <;> omega
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hNW_D := fun o hf' => (hd.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_L := (hLpV.off_noWrap (off := LegOff.lockedMm) (w := 8) (by decide) (by decide)).2.1
  unfold Program.settleFirewallLoss at hok
  let pnlBurned := if loss < posPnl then loss else posPnl
  have hPB : pnlBurned.toNat = min loss.toNat posPnl.toNat := by
    change (if loss < posPnl then loss else posPnl).toNat = _
    by_cases h : loss < posPnl
    · simp only [h, ↓reduceIte]; have := UInt64.lt_iff_toNat_lt.mp h; omega
    · simp only [h, ↓reduceIte]; have : ¬ loss.toNat < posPnl.toNat := fun h' => h (UInt64.lt_iff_toNat_lt.mpr h'); omega
  -- Step 1: pnlBurned
  rcases do_if_jp_ok hok with ⟨s1, h1, hok⟩
  have hS1 : memEqOutside s1.mem s.mem (inSpan (mData + MktOff.totalPosPnl) 8) ∧ s1.stackSp = s.stackSp ∧
      (s1.readU64 (mData + MktOff.totalPosPnl)).toNat + pnlBurned.toNat = (s.readU64 (mData + MktOff.totalPosPnl)).toNat := by
    change (if pnlBurned > 0 then Program.subU64At mData MktOff.totalPosPnl pnlBurned else pure ()) s = .ok () s1 at h1
    by_cases hp : pnlBurned > 0
    · simp only [hp, ↓reduceIte] at h1; exact subU64At_step hm (by decide) h1
    · simp only [hp, ↓reduceIte, pure_ok_iff] at h1; rcases h1 with ⟨_, hs1⟩; subst s1
      have h0 : pnlBurned.toNat = 0 := by have : ¬ 0 < pnlBurned.toNat := fun h => hp (UInt64.lt_iff_toNat_lt.mpr h); omega
      exact ⟨memEqOutside_refl _ _, rfl, by omega⟩
  -- Step 2: freeDeb
  have hok := bind_loadU64_ok hok
  have hFree1 : s1.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) :=
    readU64_eq_of_memEqRange (hNW_F PflOff.capital (by decide)) fun x hx =>
      hS1.1 x (spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx)
  let rem1 := loss - pnlBurned
  let freeDeb := if rem1 < s1.readU64 (fData + PflOff.capital) then rem1 else s1.readU64 (fData + PflOff.capital)
  have hRem1 : rem1.toNat = loss.toNat - pnlBurned.toNat := u64_sub_toNat_noWrap (by omega)
  have hFD : freeDeb.toNat = min rem1.toNat (s.readU64 (fData + PflOff.capital)).toNat := by
    change (if rem1 < s1.readU64 (fData + PflOff.capital) then rem1 else s1.readU64 (fData + PflOff.capital)).toNat = _
    rw [hFree1]
    split
    · next h => have := UInt64.lt_iff_toNat_lt.mp h; omega
    · next h => have : ¬ rem1.toNat < (s.readU64 (fData + PflOff.capital)).toNat := fun h' => h (UInt64.lt_iff_toNat_lt.mpr h'); omega
  rcases do_if_jp_ok hok with ⟨s2, h2, hok⟩
  have hS2 : memEqOutside s2.mem s1.mem (inSpan (fData + PflOff.capital) 8) ∧ s2.stackSp = s1.stackSp ∧
      (s2.readU64 (fData + PflOff.capital)).toNat + freeDeb.toNat = (s.readU64 (fData + PflOff.capital)).toNat := by
    change (if freeDeb > 0 then storeU64 fData PflOff.capital (s1.readU64 (fData + PflOff.capital) - freeDeb) else pure ()) s1 = .ok () s2 at h2
    by_cases hp : freeDeb > 0
    · simp only [hp, ↓reduceIte, storeU64_ok_iff] at h2; subst h2
      have hNW := hNW_F PflOff.capital (by decide)
      exact ⟨fun x hx => mem_writeU64_outside_span s1 _ x _ hNW hx, rfl,
        by rw [SvmState.readU64_writeU64_same, hFree1, u64_sub_toNat_noWrap (by omega)]; omega⟩
    · simp only [hp, ↓reduceIte, pure_ok_iff] at h2; rcases h2 with ⟨_, hs2⟩; subst s2
      have h0 : freeDeb.toNat = 0 := by have : ¬ 0 < freeDeb.toNat := fun h => hp (UInt64.lt_iff_toNat_lt.mpr h); omega
      exact ⟨memEqOutside_refl _ _, rfl, by rw [hFree1]; omega⟩
  -- Step 3: lockDeb
  have hok := bind_loadU64_ok hok
  have hLock1 : s2.readU64 (lp + LegOff.lockedMm) = s.readU64 (lp + LegOff.lockedMm) :=
    readU64_eq_of_memEqRange hNW_L fun x hx => by
      rw [hS2.1 x (fun hxF => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx)
        (hHdrV.inSpan_sub (by decide) hxF)),
        hS1.1 x (spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hDisjMLp) hx)]
  have hTotLock1 : s2.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) :=
    readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx => by
      rw [hS2.1 x (spanValid_field_disj hf (by decide) (by decide) (by decide) hx),
          hS1.1 x (spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx)]
  let rem2 := rem1 - freeDeb
  let lockDeb := if rem2 < s2.readU64 (lp + LegOff.lockedMm) then rem2 else s2.readU64 (lp + LegOff.lockedMm)
  have hRem2 : rem2.toNat = rem1.toNat - freeDeb.toNat := u64_sub_toNat_noWrap (by omega)
  have hLD : lockDeb.toNat = min rem2.toNat (s.readU64 (lp + LegOff.lockedMm)).toNat := by
    change (if rem2 < s2.readU64 (lp + LegOff.lockedMm) then rem2 else s2.readU64 (lp + LegOff.lockedMm)).toNat = _
    rw [hLock1]
    by_cases h : rem2 < s.readU64 (lp + LegOff.lockedMm)
    · simp only [h, ↓reduceIte]; have := UInt64.lt_iff_toNat_lt.mp h; omega
    · simp only [h, ↓reduceIte]; have : ¬ rem2.toNat < (s.readU64 (lp + LegOff.lockedMm)).toNat := fun h' => h (UInt64.lt_iff_toNat_lt.mpr h'); omega
  rcases do_if2_jp_ok hok with ⟨s3, h3, hok⟩
  have hS3 : memEqOutside s3.mem s2.mem (fun x => inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x) ∧
      s3.stackSp = s2.stackSp ∧
      (s3.readU64 (fData + PflOff.totalLockedMm)).toNat + lockDeb.toNat = (s.readU64 (fData + PflOff.totalLockedMm)).toNat := by
    change (if lockDeb > 0 then (storeU64 lp LegOff.lockedMm (s2.readU64 (lp + LegOff.lockedMm) - lockDeb) >>= fun _ => Program.subU64At fData PflOff.totalLockedMm lockDeb) else pure ()) s2 = .ok () s3 at h3
    by_cases hp : lockDeb > 0
    · simp only [hp, ↓reduceIte, bind_ok_iff, storeU64_ok_iff] at h3
      rcases h3 with ⟨_, s2a, rfl, hSubT⟩
      have ⟨hMT, hSpT, hRT⟩ := subU64At_step hf (by decide) hSubT
      have hReadT : (s2.writeU64 (lp + LegOff.lockedMm) (s2.readU64 (lp + LegOff.lockedMm) - lockDeb)).readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) := by
        rw [readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
          mem_writeU64_outside_span s2 _ x _ hNW_L (fun hxL => not_inSpan_of_spansDisjoint hDisjHdrLp
            (hLpV.inSpan_sub (by decide) hxL) (hHdrV.inSpan_sub (by decide) hx)), hTotLock1]
      rw [hReadT] at hRT
      exact ⟨fun x hx => by rw [hMT x (fun h => hx (Or.inr h)), mem_writeU64_outside_span s2 _ x _ hNW_L (fun h => hx (Or.inl h))],
        hSpT, hRT⟩
    · simp only [hp, ↓reduceIte, pure_ok_iff] at h3; rcases h3 with ⟨_, hs3⟩; subst s3
      have h0 : lockDeb.toNat = 0 := by have : ¬ 0 < lockDeb.toNat := fun h => hp (UInt64.lt_iff_toNat_lt.mpr h); omega
      exact ⟨memEqOutside_refl _ _, rfl, by rw [hTotLock1]; omega⟩
  have hS3Out : memEqOutside s3.mem s.mem (fun x =>
      inSpan (mData + MktOff.totalPosPnl) 8 x ∨ inSpan (fData + PflOff.capital) 8 x ∨
      inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x) := fun x hx => by
    rw [hS3.1 x (fun h => by rcases h with h | h; exact hx (Or.inr (Or.inr (Or.inl h))); exact hx (Or.inr (Or.inr (Or.inr h)))),
        hS2.1 x (fun h => hx (Or.inr (Or.inl h))), hS1.1 x (fun h => hx (Or.inl h))]
  have hS3D : ∀ off : UInt64, off.toNat + 8 ≤ DexOff.size.toNat → s3.readU64 (dData + off) = s.readU64 (dData + off) :=
    fun off hf' => readU64_eq_of_memEqRange (hNW_D off hf') fun x hx => hS3Out x (by
      rintro (h | h | h | h)
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact spanValid_disj_other_acct hd hf hf' (by decide) hDF hx h
      · exact spanValid_disj_other_acct hd hLpV hf' (by decide) hDisjDLp hx h
      · exact spanValid_disj_other_acct hd hf hf' (by decide) hDF hx h)
  have hS3M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.totalPosPnl, size := 8 } = true →
      s3.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' d1 =>
    readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => hS3Out x (by
      rintro (h | h | h | h)
      · exact spanValid_field_disj hm hf' (by decide) d1 hx h
      · exact spanValid_disj_other_acct hm hf hf' (by decide) hMF hx h
      · exact spanValid_disj_other_acct hm hLpV hf' (by decide) hDisjMLp hx h
      · exact spanValid_disj_other_acct hm hf hf' (by decide) hMF hx h)
  have hS3Max : s3.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) :=
    DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hS3Out fun x hx hr => by
      rcases hr with h | h | h | h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
      · exact spanValid_disj_other_acct hm hLpV (by decide) (by decide) hDisjMLp hx h
      · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
  have hInSt : inSpan (mData + MktOff.status) 1 (mData + MktOff.status) :=
    ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
  have hS3St : s3.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) :=
    hS3Out _ (by rintro (h | h | h | h)
                 · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h
                 · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hInSt h
                 · exact spanValid_disj_other_acct hm hLpV (by decide) (by decide) hDisjMLp hInSt h
                 · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hInSt h)
  -- Step 4: writeOffShortfall
  rw [bind_ok_iff] at hok; rcases hok with ⟨sf1, s4, hWO, hok⟩
  have ⟨hWOm, hWOsp, hSfEq, _, hSfNe, hWOmB, hWOdB, hWOdIR, _, hWOnav, hWOdNav, hWOmRF, hWOiLe, hWOfr, hWOpm, hWOfc⟩ :=
    kernel_writeOffShortfall_spec dData mData (rem2 - lockDeb) sf1 allowBankrupt s3 s4 hd hm hDM hWO
  -- Step 5: capDeb → subU64At dData.totalCapital + creditMarketFromLoser
  rcases do_if2_jp_ok hok with ⟨s5, h5, hRet⟩
  rw [pure_ok_iff] at hRet; rcases hRet with ⟨hPair, hs'⟩; subst s'; injection hPair with hPeq hSfeq; subst hPeq; subst hSfeq
  have hCapNat : (freeDeb + lockDeb).toNat = freeDeb.toNat + lockDeb.toNat :=
    u64_add_toNat_noWrap (by have := loss.toNat_lt; omega)
  have hWO_notC : s4.readU64 (dData + DexOff.totalCapital) = s.readU64 (dData + DexOff.totalCapital) := by
    rw [readU64_eq_of_memEqRange (hNW_D DexOff.totalCapital (by decide)) fun x hx => hWOm x (fun ⟨_, hr⟩ => by
      rcases hr with h | h | h | h | h | h | h | h | h
      · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
      · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h
      · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
      · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
      · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
      · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h
      · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
      · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
      · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h), hS3D _ (by decide)]
  have hWO_notF : ∀ {o : UInt64}, o.toNat + 8 ≤ PflOff.size.toNat →
      s4.readU64 (fData + o) = s3.readU64 (fData + o) := fun {o} hf' =>
    readU64_eq_of_memEqRange (hNW_F o hf') fun x hx => hWOm x (fun ⟨_, hr⟩ => by
      rcases hr with h | h | h | h | h | h | h | h | h
      · exact spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hd hf' (by decide) (spansDisjoint_symm hDF) hx h
      · exact spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hd hf' (by decide) (spansDisjoint_symm hDF) hx h
      · exact spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hd hf' (by decide) (spansDisjoint_symm hDF) hx h)
  have hWO_notPnl : s4.readU64 (mData + MktOff.totalPosPnl) = s3.readU64 (mData + MktOff.totalPosPnl) :=
    readU64_eq_of_memEqRange (hNW_M MktOff.totalPosPnl (by decide)) fun x hx => hWOm x (fun ⟨_, hr⟩ => by
      rcases hr with h | h | h | h | h | h | h | h | h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h)
  have hS5 : memEqOutside s5.mem s4.mem (fun x => inSpan (dData + DexOff.totalCapital) 8 x ∨ CreditLoserFootprint dData mData x) ∧
      s5.stackSp = s4.stackSp ∧
      (s5.readU64 (dData + DexOff.totalCapital)).toNat + (freeDeb + lockDeb).toNat = (s.readU64 (dData + DexOff.totalCapital)).toNat ∧
      (s5.readU64 (dData + DexOff.totalInsurance)).toNat + (s5.readU64 (dData + DexOff.totalResidual)).toNat =
        (s4.readU64 (dData + DexOff.totalInsurance)).toNat + (s4.readU64 (dData + DexOff.totalResidual)).toNat + (freeDeb + lockDeb).toNat ∧
      (s5.readU64 (mData + MktOff.insurance)).toNat + (s5.readU64 (mData + MktOff.insFronted)).toNat =
        (s4.readU64 (mData + MktOff.insurance)).toNat + (s4.readU64 (mData + MktOff.insFronted)).toNat ∧
      (s5.readU64 (dData + DexOff.totalInsurance)).toNat + (s5.readU64 (mData + MktOff.insFronted)).toNat =
        (s4.readU64 (dData + DexOff.totalInsurance)).toNat + (s4.readU64 (mData + MktOff.insFronted)).toNat ∧
      (s5.readU64 (mData + MktOff.realizedPool)).toNat + (s4.readU64 (mData + MktOff.insFronted)).toNat =
        (s4.readU64 (mData + MktOff.realizedPool)).toNat + (s5.readU64 (mData + MktOff.insFronted)).toNat + (freeDeb + lockDeb).toNat ∧
      (s4.readU64 (mData + MktOff.insurance)).toNat ≤ (s5.readU64 (mData + MktOff.insurance)).toNat ∧
      (SvmMktMaxFrontValid mData s4 → SvmMktMaxFrontValid mData s5) ∧
      (SvmMktPotMutex mData s4 → SvmMktPotMutex mData s5) ∧
      (SvmMktFrontCounterInv mData s4 → SvmMktFrontCounterInv mData s5) := by
    change (if freeDeb + lockDeb > 0 then (Program.subU64At dData DexOff.totalCapital (freeDeb + lockDeb) >>= fun _ => Program.creditMarketFromLoser dData mData (freeDeb + lockDeb)) else pure ()) s4 = .ok () s5 at h5
    by_cases hp : freeDeb + lockDeb > 0
    · simp only [hp, ↓reduceIte, bind_ok_iff] at h5; rcases h5 with ⟨_, s4a, hSubC, hCred⟩
      have ⟨hMC, hSpC, hRC⟩ := subU64At_step hd (by decide) hSubC
      have ⟨hML, hSpL, _, _, _, _, _, hNavL, hDNavL, hMRFL, hDIRL, hILeL, hFrL, hPmL, hFCL⟩ :=
        kernel_creditMarketFromLoser_spec dData mData (freeDeb + lockDeb) s4a s5 hd hm hDM hCred
      have hC' : s5.readU64 (dData + DexOff.totalCapital) = s4a.readU64 (dData + DexOff.totalCapital) :=
        readU64_eq_of_memEqRange (hNW_D DexOff.totalCapital (by decide)) fun x hx => hML x (by
          rintro (h | h | h | h | h | h)
          · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
          · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
          · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h
          · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
          · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
          · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h)
      have hD4a : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalCapital, size := 8 } = true →
          s4a.readU64 (dData + o) = s4.readU64 (dData + o) := fun o hf' hdj =>
        readU64_eq_of_memEqRange (hNW_D o hf') fun x hx => hMC x (spanValid_field_disj hd hf' (by decide) hdj hx)
      have hM4a : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
          s4a.readU64 (mData + o) = s4.readU64 (mData + o) := fun o hf' =>
        readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => hMC x (spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx)
      have hMax4a : s4a.readU16 (mData + MktOff.maxFrontBps) = s4.readU16 (mData + MktOff.maxFrontBps) :=
        DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hMC
          (fun x hx => spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx)
      have hSt4a : s4a.readU8 (mData + MktOff.status) = s4.readU8 (mData + MktOff.status) :=
        hMC _ (spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInSt)
      rw [hWO_notC] at hRC
      rw [hD4a DexOff.totalInsurance (by decide) (by decide), hD4a DexOff.totalResidual (by decide) (by decide)] at hDIRL
      rw [hD4a DexOff.totalInsurance (by decide) (by decide), hM4a MktOff.insFronted (by decide)] at hDNavL
      rw [hM4a MktOff.insurance (by decide), hM4a MktOff.insFronted (by decide)] at hNavL
      rw [hM4a MktOff.realizedPool (by decide), hM4a MktOff.insFronted (by decide)] at hMRFL
      rw [hM4a MktOff.insurance (by decide)] at hILeL
      exact ⟨fun x hx => by rw [hML x (fun h => hx (Or.inr h)), hMC x (fun h => hx (Or.inl h))],
        hSpL.trans hSpC, by rw [hC']; exact hRC, hDIRL, hNavL, hDNavL, hMRFL, hILeL,
        fun hFr => hFrL (svmMktMaxFrontValid_of_fields_eq hMax4a (hM4a MktOff.insFronted (by decide)) hFr),
        fun hPm => hPmL (svmMktPotMutex_of_fields_eq (hM4a MktOff.realizedPool (by decide)) (hM4a MktOff.insFronted (by decide)) hPm),
        fun hFC => hFCL (svmMktFrontCounterInv_of_fields_eq hSt4a (hM4a MktOff.insFronted (by decide))
          (hM4a MktOff.cumRepaid (by decide)) (hM4a MktOff.cumFronted (by decide)) hFC)⟩
    · simp only [hp, ↓reduceIte, pure_ok_iff] at h5; rcases h5 with ⟨_, hs5⟩; subst s5
      have h0 : (freeDeb + lockDeb).toNat = 0 := by have : ¬ 0 < (freeDeb + lockDeb).toNat := fun h => hp (UInt64.lt_iff_toNat_lt.mpr h); omega
      exact ⟨memEqOutside_refl _ _, rfl, by rw [hWO_notC]; omega, by omega, rfl, rfl, by omega,
        Nat.le_refl _, id, id, id⟩
  have hS5NotF : ∀ {o : UInt64}, o.toNat + 8 ≤ PflOff.size.toNat →
      s5.readU64 (fData + o) = s4.readU64 (fData + o) := fun {o} hf' =>
    readU64_eq_of_memEqRange (hNW_F o hf') fun x hx => hS5.1 x (by
      rintro (h | h | h | h | h | h | h)
      · exact spanValid_disj_other_acct hf hd hf' (by decide) (spansDisjoint_symm hDF) hx h
      · exact spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hd hf' (by decide) (spansDisjoint_symm hDF) hx h
      · exact spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hd hf' (by decide) (spansDisjoint_symm hDF) hx h)
  have hS5NotB : s5.readU64 (mData + MktOff.buffer) = s4.readU64 (mData + MktOff.buffer) ∧
      s5.readU64 (dData + DexOff.totalBuffer) = s4.readU64 (dData + DexOff.totalBuffer) :=
    ⟨readU64_eq_of_memEqRange (hNW_M MktOff.buffer (by decide)) fun x hx => hS5.1 x (by
       rintro (h | h | h | h | h | h | h)
       · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
       · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
       · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
       · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
       · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
       · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
       · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h),
     readU64_eq_of_memEqRange (hNW_D DexOff.totalBuffer (by decide)) fun x hx => hS5.1 x (by
       rintro (h | h | h | h | h | h | h)
       · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h
       · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
       · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
       · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h
       · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
       · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
       · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h)⟩
  have hFree2 : s5.readU64 (fData + PflOff.capital) = s2.readU64 (fData + PflOff.capital) := by
    rw [hS5NotF (by decide), hWO_notF (by decide)]
    exact readU64_eq_of_memEqRange (hNW_F PflOff.capital (by decide)) fun x hx =>
      hS3.1 x (by rintro (h | h); exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by decide) hx); exact spanValid_field_disj hf (by decide) (by decide) (by decide) hx h)
  have hLock2 : s5.readU64 (fData + PflOff.totalLockedMm) = s3.readU64 (fData + PflOff.totalLockedMm) := by
    rw [hS5NotF (by decide), hWO_notF (by decide)]
  have hPnl2 : s5.readU64 (mData + MktOff.totalPosPnl) = s1.readU64 (mData + MktOff.totalPosPnl) := by
    rw [readU64_eq_of_memEqRange (hNW_M MktOff.totalPosPnl (by decide)) fun x hx => hS5.1 x (by
          rintro (h | h | h | h | h | h | h)
          · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h),
        hWO_notPnl]
    exact readU64_eq_of_memEqRange (hNW_M MktOff.totalPosPnl (by decide)) fun x hx => by
      rw [hS3.1 x (by rintro (h | h); exact spanValid_disj_other_acct hm hLpV (by decide) (by decide) hDisjMLp hx h; exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h),
          hS2.1 x (spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx)]
  have hSfNat : sf.toNat = rem2.toNat - lockDeb.toNat := by rw [hSfEq]; exact u64_sub_toNat_noWrap (by omega)
  have hF2e := hS2.2.2; have hL2e := hS3.2.2; have hP2e := hS1.2.2
  have hCapEq : ((s.readU64 (fData + PflOff.capital)).toNat - (s2.readU64 (fData + PflOff.capital)).toNat) +
      ((s.readU64 (fData + PflOff.totalLockedMm)).toNat - (s3.readU64 (fData + PflOff.totalLockedMm)).toNat) =
      (freeDeb + lockDeb).toNat := by omega
  rw [hS3M MktOff.buffer (by decide) (by decide)] at hWOmB hWOdB hWOdIR hWOmRF
  rw [hS3D DexOff.totalBuffer (by decide)] at hWOdB
  rw [hS3D DexOff.totalInsurance (by decide), hS3D DexOff.totalResidual (by decide)] at hWOdIR
  rw [hS3M MktOff.insurance (by decide) (by decide), hS3M MktOff.insFronted (by decide) (by decide)] at hWOnav
  rw [hS3D DexOff.totalInsurance (by decide), hS3M MktOff.insFronted (by decide) (by decide)] at hWOdNav
  rw [hS3M MktOff.realizedPool (by decide) (by decide), hS3M MktOff.insFronted (by decide) (by decide)] at hWOmRF
  rw [hS3M MktOff.insurance (by decide) (by decide)] at hWOiLe
  have hSfEqN : (rem2 - lockDeb).toNat = sf.toNat := by rw [hSfEq]
  rw [hSfEqN] at hWOmB hWOdB hWOdIR hWOmRF
  dsimp only at *
  rw [hFree2, hLock2, hPnl2, hS5NotB.1, hS5NotB.2]
  have hLpLockEq : (s.readU64 (lp + LegOff.lockedMm)).toNat =
      (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat := rfl
  have hPbEq : (if loss < posPnl then loss else posPnl).toNat = pnlBurned.toNat := rfl
  have ⟨hM5, hSp5, hC5, hIR5, hNav5, hDNav5, hMRF5, hILe5, hFr5, hPm5, hFC5⟩ := hS5
  refine ⟨fun x hx => ?_, by rw [hSp5, hWOsp, hS3.2.1, hS2.2.1, hS1.2.1],
    by rw [hCapEq]; exact hC5, hWOdB, hWOmB, by rw [hCapEq]; omega, by omega,
    hNav5.trans hWOnav, hDNav5.trans hWOdNav,
    by rw [← hLpLockEq]; omega, by rw [← hLpLockEq]; omega, by omega, by omega,
    by rw [← hLpLockEq]; omega,
    by omega, by rw [u64_sub_toNat_noWrap (by rw [hPbEq]; omega), hPbEq, hPB],
    fun hne => hSfNe (by rw [← hSfEq]; exact hne),
    Nat.le_trans hWOiLe hILe5,
    fun hFr => hFr5 (hWOfr (svmMktMaxFrontValid_of_fields_eq hS3Max (hS3M MktOff.insFronted (by decide) (by decide)) hFr)),
    fun hPm => hPm5 (hWOpm (svmMktPotMutex_of_fields_eq (hS3M MktOff.realizedPool (by decide) (by decide)) (hS3M MktOff.insFronted (by decide) (by decide)) hPm)),
    fun hFC => hFC5 (hWOfc (svmMktFrontCounterInv_of_fields_eq hS3St
      (hS3M MktOff.insFronted (by decide) (by decide))
      (hS3M MktOff.cumRepaid (by decide) (by decide))
      (hS3M MktOff.cumFronted (by decide) (by decide)) hFC))⟩
  rw [hM5 x (by rintro (h | h | h | h | h | h | h)
                · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
                · exact hx (Or.inr (Or.inr (Or.inl h)))
                · exact hx (Or.inr (Or.inl h))
                · exact hx (Or.inl h)
                · exact hx (Or.inr (Or.inr (Or.inr (Or.inl h))))
                · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
                · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))),
      hWOm x (fun ⟨hAb, hr⟩ => by
                rcases hr with h | h | h | h | h | h | h | h | h
                · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hAb, Or.inl h⟩)))))))))))
                · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hAb, Or.inr (Or.inl h)⟩)))))))))))
                · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hAb, Or.inr (Or.inr h)⟩)))))))))))
                · exact hx (Or.inr (Or.inr (Or.inl h)))
                · exact hx (Or.inr (Or.inl h))
                · exact hx (Or.inl h)
                · exact hx (Or.inr (Or.inr (Or.inr (Or.inl h))))
                · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
                · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))),
      hS3Out x (by rintro (h | h | h | h)
                   · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
                   · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                   · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
                   · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))]

/-- Exact per-leg `lockedMm` / `freeCap` / `posPnl` accounting for `Program.settleFirewallLoss`:
    establishes exact equality `freeCap' + legLock' + posPnl' + loss = freeCap + legLock + posPnl + sf`
    and bankruptcy zeroing `0 < sf → freeCap' = 0 ∧ legLock' = 0 ∧ posPnl' = 0`. -/
theorem kernel_settleFirewallLoss_legLock_spec (dData mData fData lp posPnl loss posPnl' sf : UInt64)
    (allowBankrupt : Bool) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData)
    (slotIdx : UInt64) (hIdx : slotIdx.toNat < 8) (hLpEq : lp = Program.legPtrAt fData slotIdx)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hok : Program.settleFirewallLoss dData mData fData lp posPnl loss allowBankrupt s = .ok (posPnl', sf) s') :
    let freeCap1 := (s.readU64 (fData + PflOff.capital)).toNat
    let legLock1 := (s.readU64 (lp + LegOff.lockedMm)).toNat
    let freeCap2 := (s'.readU64 (fData + PflOff.capital)).toNat
    let legLock2 := (s'.readU64 (lp + LegOff.lockedMm)).toNat
    freeCap2 + legLock2 + posPnl'.toNat + loss.toNat = freeCap1 + legLock1 + posPnl.toNat + sf.toNat ∧
    freeCap1 + legLock1 ≤ freeCap2 + legLock2 + loss.toNat ∧
    (0 < sf.toNat → freeCap2 = 0 ∧ legLock2 = 0 ∧ posPnl'.toNat = 0) := by
  subst hLpEq
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjDLp : spansDisjoint dData DexOff.size lp PflOff.legStride := by
    have hL : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_toNat hf hIdx
    have : PflOff.size.toNat = 976 := rfl; have : PflOff.legStride.toNat = 104 := rfl
    unfold spansDisjoint at hDF ⊢; rcases hDF with h | h <;> omega
  have hDisjMLp : spansDisjoint mData MktOff.size lp PflOff.legStride := by
    have hL : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_toNat hf hIdx
    have : PflOff.size.toNat = 976 := rfl; have : PflOff.legStride.toNat = 104 := rfl
    unfold spansDisjoint at hMF ⊢; rcases hMF with h | h <;> omega
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_L := (hLpV.off_noWrap (off := LegOff.lockedMm) (w := 8) (by decide) (by decide)).2.1
  unfold Program.settleFirewallLoss at hok
  let pnlBurned := if loss < posPnl then loss else posPnl
  have hPB : pnlBurned.toNat = min loss.toNat posPnl.toNat := by
    change (if loss < posPnl then loss else posPnl).toNat = _
    by_cases h : loss < posPnl
    · simp only [h, ↓reduceIte]; have := UInt64.lt_iff_toNat_lt.mp h; omega
    · simp only [h, ↓reduceIte]; have : ¬ loss.toNat < posPnl.toNat := fun h' => h (UInt64.lt_iff_toNat_lt.mpr h'); omega
  rcases do_if_jp_ok hok with ⟨s1, h1, hok⟩
  have hS1 : memEqOutside s1.mem s.mem (inSpan (mData + MktOff.totalPosPnl) 8) := by
    change (if pnlBurned > 0 then Program.subU64At mData MktOff.totalPosPnl pnlBurned else pure ()) s = .ok () s1 at h1
    by_cases hp : pnlBurned > 0
    · simp only [hp, ↓reduceIte] at h1; exact (subU64At_step hm (by decide) h1).1
    · simp only [hp, ↓reduceIte, pure_ok_iff] at h1; rcases h1 with ⟨_, hs1⟩; subst s1; exact memEqOutside_refl _ _
  have hok := bind_loadU64_ok hok
  have hFree1 : s1.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) :=
    readU64_eq_of_memEqRange (hNW_F PflOff.capital (by decide)) fun x hx =>
      hS1 x (spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx)
  let rem1 := loss - pnlBurned
  let freeDeb := if rem1 < s1.readU64 (fData + PflOff.capital) then rem1 else s1.readU64 (fData + PflOff.capital)
  have hRem1 : rem1.toNat = loss.toNat - pnlBurned.toNat := u64_sub_toNat_noWrap (by omega)
  have hFD : freeDeb.toNat = min rem1.toNat (s.readU64 (fData + PflOff.capital)).toNat := by
    change (if rem1 < s1.readU64 (fData + PflOff.capital) then rem1 else s1.readU64 (fData + PflOff.capital)).toNat = _
    rw [hFree1]
    split
    · next h => have := UInt64.lt_iff_toNat_lt.mp h; omega
    · next h => have : ¬ rem1.toNat < (s.readU64 (fData + PflOff.capital)).toNat := fun h' => h (UInt64.lt_iff_toNat_lt.mpr h'); omega
  rcases do_if_jp_ok hok with ⟨s2, h2, hok⟩
  have hS2 : memEqOutside s2.mem s1.mem (inSpan (fData + PflOff.capital) 8) ∧
      (s2.readU64 (fData + PflOff.capital)).toNat + freeDeb.toNat = (s.readU64 (fData + PflOff.capital)).toNat := by
    change (if freeDeb > 0 then storeU64 fData PflOff.capital (s1.readU64 (fData + PflOff.capital) - freeDeb) else pure ()) s1 = .ok () s2 at h2
    by_cases hp : freeDeb > 0
    · simp only [hp, ↓reduceIte, storeU64_ok_iff] at h2; subst h2
      exact ⟨fun x hx => mem_writeU64_outside_span s1 _ x _ (hNW_F PflOff.capital (by decide)) hx,
        by rw [SvmState.readU64_writeU64_same, hFree1, u64_sub_toNat_noWrap (by omega)]; omega⟩
    · simp only [hp, ↓reduceIte, pure_ok_iff] at h2; rcases h2 with ⟨_, hs2⟩; subst s2
      have h0 : freeDeb.toNat = 0 := by have : ¬ 0 < freeDeb.toNat := fun h => hp (UInt64.lt_iff_toNat_lt.mpr h); omega
      exact ⟨memEqOutside_refl _ _, by rw [hFree1]; omega⟩
  have hok := bind_loadU64_ok hok
  have hLock1 : s2.readU64 (lp + LegOff.lockedMm) = s.readU64 (lp + LegOff.lockedMm) :=
    readU64_eq_of_memEqRange hNW_L fun x hx => by
      rw [hS2.1 x (fun hxF => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) hxF)),
          hS1 x (spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hDisjMLp) hx)]
  let rem2 := rem1 - freeDeb
  let lockDeb := if rem2 < s2.readU64 (lp + LegOff.lockedMm) then rem2 else s2.readU64 (lp + LegOff.lockedMm)
  have hRem2 : rem2.toNat = rem1.toNat - freeDeb.toNat := u64_sub_toNat_noWrap (by omega)
  have hLD : lockDeb.toNat = min rem2.toNat (s.readU64 (lp + LegOff.lockedMm)).toNat := by
    change (if rem2 < s2.readU64 (lp + LegOff.lockedMm) then rem2 else s2.readU64 (lp + LegOff.lockedMm)).toNat = _
    rw [hLock1]
    by_cases h : rem2 < s.readU64 (lp + LegOff.lockedMm)
    · simp only [h, ↓reduceIte]; have := UInt64.lt_iff_toNat_lt.mp h; omega
    · simp only [h, ↓reduceIte]; have : ¬ rem2.toNat < (s.readU64 (lp + LegOff.lockedMm)).toNat := fun h' => h (UInt64.lt_iff_toNat_lt.mpr h'); omega
  rcases do_if2_jp_ok hok with ⟨s3, h3, hok⟩
  have hS3 : memEqOutside s3.mem s2.mem (fun x => inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x) ∧
      (s3.readU64 (lp + LegOff.lockedMm)).toNat + lockDeb.toNat = (s.readU64 (lp + LegOff.lockedMm)).toNat := by
    change (if lockDeb > 0 then (storeU64 lp LegOff.lockedMm (s2.readU64 (lp + LegOff.lockedMm) - lockDeb) >>= fun _ => Program.subU64At fData PflOff.totalLockedMm lockDeb) else pure ()) s2 = .ok () s3 at h3
    by_cases hp : lockDeb > 0
    · simp only [hp, ↓reduceIte, bind_ok_iff, storeU64_ok_iff] at h3
      rcases h3 with ⟨_, s2a, rfl, hSubT⟩
      have ⟨hMT, _, _⟩ := subU64At_step hf (by decide) hSubT
      have hReadL : s3.readU64 (lp + LegOff.lockedMm) = s2.readU64 (lp + LegOff.lockedMm) - lockDeb := by
        rw [readU64_eq_of_memEqRange hNW_L fun x hx =>
              hMT x (fun hxF => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) hxF)),
            SvmState.readU64_writeU64_same]
      refine ⟨fun x hx => by rw [hMT x (fun h => hx (Or.inr h)), mem_writeU64_outside_span s2 _ x _ hNW_L (fun h => hx (Or.inl h))],
        by rw [hReadL, hLock1, u64_sub_toNat_noWrap (by omega)]; omega⟩
    · simp only [hp, ↓reduceIte, pure_ok_iff] at h3; rcases h3 with ⟨_, hs3⟩; subst s3
      have h0 : lockDeb.toNat = 0 := by have : ¬ 0 < lockDeb.toNat := fun h => hp (UInt64.lt_iff_toNat_lt.mpr h); omega
      exact ⟨memEqOutside_refl _ _, by rw [hLock1]; omega⟩
  rw [bind_ok_iff] at hok; rcases hok with ⟨sf1, s4, hWO, hok⟩
  have ⟨hWOm, _, hSfEq, _⟩ := kernel_writeOffShortfall_spec dData mData (rem2 - lockDeb) sf1 allowBankrupt s3 s4 hd hm hDM hWO
  rcases do_if2_jp_ok hok with ⟨s5, h5, hRet⟩
  rw [pure_ok_iff] at hRet; rcases hRet with ⟨hPair, hs'⟩; subst s'; injection hPair with hPeq hSfeq; subst hPeq; subst hSfeq
  have hWO_notF : ∀ {o : UInt64}, o.toNat + 8 ≤ PflOff.size.toNat → s4.readU64 (fData + o) = s3.readU64 (fData + o) := fun {o} hf' =>
    readU64_eq_of_memEqRange (hNW_F o hf') fun x hx => hWOm x (fun ⟨_, hr⟩ => by
      rcases hr with h | h | h | h | h | h | h | h | h
      · exact spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hd hf' (by decide) (spansDisjoint_symm hDF) hx h
      · exact spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hd hf' (by decide) (spansDisjoint_symm hDF) hx h
      · exact spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hd hf' (by decide) (spansDisjoint_symm hDF) hx h)
  have hWO_notL : s4.readU64 (lp + LegOff.lockedMm) = s3.readU64 (lp + LegOff.lockedMm) :=
    readU64_eq_of_memEqRange hNW_L fun x hx => hWOm x (fun ⟨_, hr⟩ => by
      rcases hr with h | h | h | h | h | h | h | h | h
      · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hDisjMLp) hx h
      · exact spanValid_disj_other_acct hLpV hd (by decide) (by decide) (spansDisjoint_symm hDisjDLp) hx h
      · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hDisjMLp) hx h
      · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hDisjMLp) hx h
      · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hDisjMLp) hx h
      · exact spanValid_disj_other_acct hLpV hd (by decide) (by decide) (spansDisjoint_symm hDisjDLp) hx h
      · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hDisjMLp) hx h
      · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hDisjMLp) hx h
      · exact spanValid_disj_other_acct hLpV hd (by decide) (by decide) (spansDisjoint_symm hDisjDLp) hx h)
  have hS5NotF : ∀ {o : UInt64}, o.toNat + 8 ≤ PflOff.size.toNat → s5.readU64 (fData + o) = s4.readU64 (fData + o) := fun {o} hf' => by
    change (if freeDeb + lockDeb > 0 then (Program.subU64At dData DexOff.totalCapital (freeDeb + lockDeb) >>= fun _ => Program.creditMarketFromLoser dData mData (freeDeb + lockDeb)) else pure ()) s4 = .ok () s5 at h5
    by_cases hp : freeDeb + lockDeb > 0
    · simp only [hp, ↓reduceIte, bind_ok_iff] at h5; rcases h5 with ⟨_, s4a, hSubC, hCred⟩
      have ⟨hMC, _, _⟩ := subU64At_step hd (by decide) hSubC
      have hML := (kernel_creditMarketFromLoser_spec dData mData (freeDeb + lockDeb) s4a s5 hd hm hDM hCred).1
      exact readU64_eq_of_memEqRange (hNW_F o hf') fun x hx => by
        rw [hML x (by rintro (h | h | h | h | h | h)
                      · exact spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx h
                      · exact spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx h
                      · exact spanValid_disj_other_acct hf hd hf' (by decide) (spansDisjoint_symm hDF) hx h
                      · exact spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx h
                      · exact spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx h
                      · exact spanValid_disj_other_acct hf hd hf' (by decide) (spansDisjoint_symm hDF) hx h),
            hMC x (spanValid_disj_other_acct hf hd hf' (by decide) (spansDisjoint_symm hDF) hx)]
    · simp only [hp, ↓reduceIte, pure_ok_iff] at h5; rcases h5 with ⟨_, hs5⟩; subst s5; rfl
  have hS5NotL : s5.readU64 (lp + LegOff.lockedMm) = s4.readU64 (lp + LegOff.lockedMm) := by
    have hSz : PflOff.size.toNat = 976 := rfl
    have h144 : (144 : UInt64).toNat = 144 := rfl
    have hLk : LegOff.lockedMm.toNat = 96 := rfl
    have hMulLt : slotIdx.toNat * 104 < 2 ^ 64 := by have := hf.2; omega
    have h144Add : (144 + UInt64.ofNat (slotIdx.toNat * 104)).toNat = 144 + slotIdx.toNat * 104 := by
      have : (UInt64.ofNat (slotIdx.toNat * 104)).toNat = slotIdx.toNat * 104 := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hMulLt]
      rw [u64_add_toNat_noWrap (by have := hf.2; omega), h144, this]
    have hLkAdd : (144 + UInt64.ofNat (slotIdx.toNat * 104) + LegOff.lockedMm).toNat = 144 + slotIdx.toNat * 104 + 96 := by
      rw [u64_add_toNat_noWrap (by rw [h144Add, hLk]; have := hf.2; omega), h144Add, hLk]
    have hIn : (Program.legPtrAt fData slotIdx + LegOff.lockedMm).toNat = (fData + (144 + UInt64.ofNat (slotIdx.toNat * 104) + LegOff.lockedMm)).toNat := by
      have hFlAdd : (fData + (144 + UInt64.ofNat (slotIdx.toNat * 104) + LegOff.lockedMm)).toNat =
          fData.toNat + (144 + UInt64.ofNat (slotIdx.toNat * 104) + LegOff.lockedMm).toNat :=
        u64_add_toNat_noWrap (by rw [hLkAdd]; have := hf.2; omega)
      rw [u64_add_toNat_noWrap (by rw [legPtrAt_toNat hf hIdx, hLk]; have := hf.2; omega),
          legPtrAt_toNat hf hIdx, hFlAdd, hLkAdd, hLk]; omega
    have hEqP : lp + LegOff.lockedMm = fData + (144 + UInt64.ofNat (slotIdx.toNat * 104) + LegOff.lockedMm) := UInt64.toNat_inj.mp hIn
    rw [hEqP]; exact hS5NotF (by rw [hLkAdd]; omega)
  have hCapFinal : s5.readU64 (fData + PflOff.capital) = s2.readU64 (fData + PflOff.capital) := by
    rw [hS5NotF (by decide), hWO_notF (by decide)]
    exact readU64_eq_of_memEqRange (hNW_F PflOff.capital (by decide)) fun x hx =>
      hS3.1 x (by rintro (h | h); exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by decide) hx); exact spanValid_field_disj hf (by decide) (by decide) (by decide) hx h)
  have hLockFinal : s5.readU64 (lp + LegOff.lockedMm) = s3.readU64 (lp + LegOff.lockedMm) :=
    hS5NotL.trans hWO_notL
  have hSfNat : sf.toNat = rem2.toNat - lockDeb.toNat := by rw [hSfEq]; exact u64_sub_toNat_noWrap (by omega)
  have hPbEq : (if loss < posPnl then loss else posPnl).toNat = pnlBurned.toNat := rfl
  have hPosPnlNat : (posPnl - if loss < posPnl then loss else posPnl).toNat = posPnl.toNat - pnlBurned.toNat := by
    rw [u64_sub_toNat_noWrap (by rw [hPbEq]; omega), hPbEq]
  have hF2e := hS2.2; have hL2e := hS3.2
  dsimp only [lp] at hCapFinal hLockFinal hF2e hL2e hLD hLock1
  rw [hCapFinal, hLockFinal]
  refine ⟨by omega, by omega, fun hSfPos => ?_⟩
  omega

/-! #### Kernel 4a & 4b: `realizeFrontedPnl` & `realizeWinnerPnl` (U7 Escrow + Bounded Fronting + P4 + 5-Bucket + Counters) -/

def RealizeFrontedFootprint (dData mData fData : Ptr) : UInt64 → Prop :=
  fun x =>
    inSpan (dData + DexOff.totalInsurance) 8 x ∨ inSpan (mData + MktOff.insurance) 8 x ∨
    inSpan (mData + MktOff.insFronted) 8 x ∨ inSpan (mData + MktOff.cumFronted) 8 x ∨
    inSpan (dData + DexOff.totalCapital) 8 x ∨ inSpan (dData + DexOff.totalResidual) 8 x ∨
    inSpan (mData + MktOff.realizedPool) 8 x ∨ inSpan (mData + MktOff.totalPosPnl) 8 x ∨
    inSpan (fData + PflOff.capital) 8 x

theorem kernel_realizeFrontedPnl_spec (dData mData fData posPnl rPool totPnl availIns ret : UInt64)
    (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hok : Program.realizeFrontedPnl dData mData fData posPnl rPool totPnl availIns s = .ok ret s') :
    let dC1 := (s.readU64 (dData + DexOff.totalCapital)).toNat
    let dI1 := (s.readU64 (dData + DexOff.totalInsurance)).toNat
    let dR1 := (s.readU64 (dData + DexOff.totalResidual)).toNat
    let dC2 := (s'.readU64 (dData + DexOff.totalCapital)).toNat
    let dI2 := (s'.readU64 (dData + DexOff.totalInsurance)).toNat
    let dR2 := (s'.readU64 (dData + DexOff.totalResidual)).toNat
    let mR1 := (s.readU64 (mData + MktOff.realizedPool)).toNat
    let mP1 := (s.readU64 (mData + MktOff.totalPosPnl)).toNat
    let mI1 := (s.readU64 (mData + MktOff.insurance)).toNat
    let mF1 := (s.readU64 (mData + MktOff.insFronted)).toNat
    let mR2 := (s'.readU64 (mData + MktOff.realizedPool)).toNat
    let mP2 := (s'.readU64 (mData + MktOff.totalPosPnl)).toNat
    let mI2 := (s'.readU64 (mData + MktOff.insurance)).toNat
    let mF2 := (s'.readU64 (mData + MktOff.insFronted)).toNat
    let fC1 := (s.readU64 (fData + PflOff.capital)).toNat
    let fC2 := (s'.readU64 (fData + PflOff.capital)).toNat
    let pay := fC2 - fC1
    memEqOutside s'.mem s.mem (RealizeFrontedFootprint dData mData fData) ∧
    s'.stackSp = s.stackSp ∧
    (ret = 0 ∨ ret = posPnl) ∧
    fC1 ≤ fC2 ∧ pay = posPnl.toNat - ret.toNat ∧
    dC2 = dC1 + pay ∧
    dC2 + dI2 + dR2 = dC1 + dI1 + dR1 ∧
    mI2 + mF2 = mI1 + mF1 ∧
    dI2 + mF2 = dI1 + mF1 ∧
    mP2 + mR1 + mF2 = mP1 + mR2 + mF1 ∧
    mF1 ≤ mF2 ∧ mF2 ≤ mF1 + availIns.toNat ∧
    (ret ≠ 0 → s' = s) ∧
    (rPool = s.readU64 (mData + MktOff.realizedPool) →
      SvmMktPotMutex mData s → SvmMktPotMutex mData s') ∧
    (SvmMktFrontCounterInv mData s → SvmMktFrontCounterInv mData s') := by
  have hNW_D := fun o hf' => (hd.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_F := (hf.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1
  unfold Program.realizeFrontedPnl at hok
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨totAvail, hAdd, hok⟩
  rw [checkedAdd64_ok_iff] at hAdd
  rcases hAdd with ⟨hNoOv, _, hTotAvNat, _⟩
  by_cases hCond : (decide (totAvail ≥ totPnl) && decide (posPnl ≤ totPnl)) = true
  · simp only [hCond, ↓reduceIte] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    have hGeTot : totPnl.toNat ≤ totAvail.toNat := UInt64.le_iff_toNat_le.mp hCond.1
    have hLeTot : posPnl.toNat ≤ totPnl.toNat := UInt64.le_iff_toNat_le.mp hCond.2
    let fromR := if posPnl < rPool then posPnl else rPool
    let fromIns := posPnl - fromR
    have hFromRNat : fromR.toNat = min posPnl.toNat rPool.toNat := by
      change (if posPnl < rPool then posPnl else rPool).toNat = _
      by_cases h : posPnl < rPool
      · simp only [h, ↓reduceIte]; have := UInt64.lt_iff_toNat_lt.mp h; omega
      · simp only [h, ↓reduceIte]; have : ¬ posPnl.toNat < rPool.toNat := fun h' => h (UInt64.lt_iff_toNat_lt.mpr h'); omega
    have hFromInsNat : fromIns.toNat = posPnl.toNat - fromR.toNat := u64_sub_toNat_noWrap (by omega)
    have hFromInsLe : fromIns.toNat ≤ availIns.toNat := by omega
    rcases do_if2_jp_ok hok with ⟨s1, hStepR, hok⟩
    rcases do_if3_bind_jp_ok hok with ⟨s2, hStepI, hok⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3a, hAddF, hok⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hAddC, hok⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4, hSubP, hRet⟩
    rw [pure_ok_iff] at hRet; rcases hRet with ⟨rfl, hs'⟩; subst s'
    -- Step 1: fromR from mData.realizedPool & dData.totalResidual
    have hS1 : memEqOutside s1.mem s.mem (fun x =>
        inSpan (mData + MktOff.realizedPool) 8 x ∨ inSpan (dData + DexOff.totalResidual) 8 x) ∧
        s1.stackSp = s.stackSp ∧
        (s1.readU64 (mData + MktOff.realizedPool)).toNat + fromR.toNat = (s.readU64 (mData + MktOff.realizedPool)).toNat ∧
        (s1.readU64 (dData + DexOff.totalResidual)).toNat + fromR.toNat = (s.readU64 (dData + DexOff.totalResidual)).toNat := by
      change (if fromR > 0 then (Program.subU64At mData MktOff.realizedPool fromR >>= fun _ => Program.subU64At dData DexOff.totalResidual fromR) else pure ()) s = .ok () s1 at hStepR
      by_cases hp : fromR > 0
      · simp only [hp, ↓reduceIte] at hStepR
        exact pair_sub_step hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hStepR
      · simp only [hp, ↓reduceIte, pure_ok_iff] at hStepR; rcases hStepR with ⟨_, hs1⟩; subst s1
        have h0 : fromR.toNat = 0 := by have : ¬ 0 < fromR.toNat := fun h => hp (UInt64.lt_iff_toNat_lt.mpr h); omega
        exact ⟨memEqOutside_refl _ _, rfl, by omega, by omega⟩
    -- Step 2: fromIns from mData.insurance & dData.totalInsurance to mData.insFronted & mData.cumFronted
    have hS2 : memEqOutside s2.mem s1.mem (fun x =>
        inSpan (mData + MktOff.insurance) 8 x ∨ inSpan (dData + DexOff.totalInsurance) 8 x ∨
        inSpan (mData + MktOff.insFronted) 8 x ∨ inSpan (mData + MktOff.cumFronted) 8 x) ∧
        s2.stackSp = s1.stackSp ∧
        (s2.readU64 (mData + MktOff.insurance)).toNat + fromIns.toNat = (s1.readU64 (mData + MktOff.insurance)).toNat ∧
        (s2.readU64 (dData + DexOff.totalInsurance)).toNat + fromIns.toNat = (s1.readU64 (dData + DexOff.totalInsurance)).toNat ∧
        (s2.readU64 (mData + MktOff.insFronted)).toNat = (s1.readU64 (mData + MktOff.insFronted)).toNat + fromIns.toNat ∧
        s2.readU64 (mData + MktOff.insFronted) = s1.readU64 (mData + MktOff.insFronted) + fromIns ∧
        s2.readU64 (mData + MktOff.cumFronted) = s1.readU64 (mData + MktOff.cumFronted) + fromIns := by
      change (if fromIns > 0 then (Program.subU64At mData MktOff.insurance fromIns >>= fun _ =>
          Program.subU64At dData DexOff.totalInsurance fromIns >>= fun _ =>
          Program.addU64At mData MktOff.insFronted fromIns >>= fun _ =>
          loadU64 mData MktOff.cumFronted >>= fun cf =>
          storeU64 mData MktOff.cumFronted (cf + fromIns)) else pure ()) s1 = .ok () s2 at hStepI
      by_cases hp : fromIns > 0
      · simp only [hp, ↓reduceIte, bind_ok_iff] at hStepI
        rcases hStepI with ⟨_, sa, hSubMI, _, sb, hSubDI, _, sc, hAddF', cf, sc', hLdCF, hStCF⟩
        rw [loadU64_ok_iff] at hLdCF; rcases hLdCF with ⟨rfl, hsc'⟩; subst sc'
        rw [storeU64_ok_iff] at hStCF; subst s2
        have ⟨hMI, hSpI, hRI, hRDI⟩ := pair_sub_step hm hd (by decide) (by decide) (spansDisjoint_symm hDM)
          ((bind_ok_iff _ _ () s1 sb).mpr ⟨(), sa, hSubMI, hSubDI⟩)
        have ⟨hMF, hSpF, hRF⟩ := addU64At_step hm (by decide) hAddF'
        have hMSc : memEqOutside sc.mem s1.mem (fun x =>
            inSpan (mData + MktOff.insurance) 8 x ∨ inSpan (dData + DexOff.totalInsurance) 8 x ∨
            inSpan (mData + MktOff.insFronted) 8 x) := fun x hx => by
          rw [hMF x (fun h => hx (Or.inr (Or.inr h))),
              hMI x (by rintro (h | h); exact hx (Or.inl h); exact hx (Or.inr (Or.inl h)))]
        have hReadF : sb.readU64 (mData + MktOff.insFronted) = s1.readU64 (mData + MktOff.insFronted) :=
          readU64_eq_of_memEqRange (hNW_M MktOff.insFronted (by decide)) fun x hx =>
            hMI x (by rintro (h | h)
                      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                      · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h)
        have hReadCF : sc.readU64 (mData + MktOff.cumFronted) = s1.readU64 (mData + MktOff.cumFronted) :=
          readU64_eq_of_memEqRange (hNW_M MktOff.cumFronted (by decide)) fun x hx =>
            hMSc x (by rintro (h | h | h)
                       · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                       · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
                       · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h)
        have hNW_CF := hNW_M MktOff.cumFronted (by decide)
        have hReadMI2 : (sc.writeU64 (mData + MktOff.cumFronted) (sc.readU64 (mData + MktOff.cumFronted) + fromIns)).readU64 (mData + MktOff.insurance) =
            sb.readU64 (mData + MktOff.insurance) := by
          rw [readU64_eq_of_memEqRange (hNW_M MktOff.insurance (by decide)) fun x hx =>
                mem_writeU64_outside_span sc _ x _ hNW_CF (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)]
          exact readU64_eq_of_memEqRange (hNW_M MktOff.insurance (by decide)) fun x hx =>
            hMF x (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)
        have hReadDI2 : (sc.writeU64 (mData + MktOff.cumFronted) (sc.readU64 (mData + MktOff.cumFronted) + fromIns)).readU64 (dData + DexOff.totalInsurance) =
            sb.readU64 (dData + DexOff.totalInsurance) := by
          rw [readU64_eq_of_memEqRange (hNW_D DexOff.totalInsurance (by decide)) fun x hx =>
                mem_writeU64_outside_span sc _ x _ hNW_CF (spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx)]
          exact readU64_eq_of_memEqRange (hNW_D DexOff.totalInsurance (by decide)) fun x hx =>
            hMF x (spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx)
        have hReadF2 : (sc.writeU64 (mData + MktOff.cumFronted) (sc.readU64 (mData + MktOff.cumFronted) + fromIns)).readU64 (mData + MktOff.insFronted) =
            sc.readU64 (mData + MktOff.insFronted) :=
          readU64_eq_of_memEqRange (hNW_M MktOff.insFronted (by decide)) fun x hx =>
            mem_writeU64_outside_span sc _ x _ hNW_CF (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)
        rw [hReadF] at hRF
        have hF2Add : (sc.writeU64 (mData + MktOff.cumFronted) (sc.readU64 (mData + MktOff.cumFronted) + fromIns)).readU64 (mData + MktOff.insFronted) =
            s1.readU64 (mData + MktOff.insFronted) + fromIns :=
          UInt64.toNat_inj.mp (by rw [hReadF2, hRF, u64_add_toNat_noWrap (by have := (sc.readU64 (mData + MktOff.insFronted)).toNat_lt; omega)])
        refine ⟨fun x hx => ?_, hSpF.trans hSpI, by rw [hReadMI2]; exact hRI, by rw [hReadDI2]; exact hRDI,
          by rw [hReadF2]; exact hRF, hF2Add, by rw [SvmState.readU64_writeU64_same, hReadCF]⟩
        rw [mem_writeU64_outside_span sc _ x _ hNW_CF (fun h => hx (Or.inr (Or.inr (Or.inr h)))),
            hMSc x (by rintro (h | h | h); exact hx (Or.inl h); exact hx (Or.inr (Or.inl h)); exact hx (Or.inr (Or.inr (Or.inl h))))]
      · simp only [hp, ↓reduceIte, pure_ok_iff] at hStepI; rcases hStepI with ⟨_, hs2⟩; subst s2
        have h0Nat : fromIns.toNat = 0 := by have : ¬ 0 < fromIns.toNat := fun h => hp (UInt64.lt_iff_toNat_lt.mpr h); omega
        have h0Eq : fromIns = 0 := UInt64.toNat_inj.mp h0Nat
        exact ⟨memEqOutside_refl _ _, rfl, by omega, by omega, by omega,
          by rw [h0Eq, UInt64.add_zero], by rw [h0Eq, UInt64.add_zero]⟩
    -- Step 3: add posPnl to fData.capital & dData.totalCapital, sub posPnl from mData.totalPosPnl
    have ⟨hMC, hSpC, hRFC, hRDC⟩ := pair_add_step hf hd (by decide) (by decide) (spansDisjoint_symm hDF)
      ((bind_ok_iff _ _ () s2 s3).mpr ⟨(), s3a, hAddF, hAddC⟩)
    have ⟨hMP, hSpP, hRMP⟩ := subU64At_step hm (by decide) hSubP
    have hMOut : memEqOutside s4.mem s.mem (RealizeFrontedFootprint dData mData fData) := fun x hx => by
      rw [hMP x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))),
          hMC x (by rintro (h | h); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
          hS2.1 x (by rintro (h | h | h | h); exact hx (Or.inr (Or.inl h)); exact hx (Or.inl h); exact hx (Or.inr (Or.inr (Or.inl h))); exact hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
          hS1.1 x (by rintro (h | h); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))]
    -- Frame reads across the 4 disjoint stages
    have h1M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.realizedPool, size := 8 } = true →
        s1.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' hdj =>
      readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => hS1.1 x (by
        rintro (h | h); exact spanValid_field_disj hm hf' (by decide) hdj hx h
        exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h)
    have h1D : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalResidual, size := 8 } = true →
        s1.readU64 (dData + o) = s.readU64 (dData + o) := fun o hf' hdj =>
      readU64_eq_of_memEqRange (hNW_D o hf') fun x hx => hS1.1 x (by
        rintro (h | h); exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
        exact spanValid_field_disj hd hf' (by decide) hdj hx h)
    have h2M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insurance, size := 8 } = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insFronted, size := 8 } = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.cumFronted, size := 8 } = true →
        s2.readU64 (mData + o) = s1.readU64 (mData + o) := fun o hf' d1 d2 d3 =>
      readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => hS2.1 x (by
        rintro (h | h | h | h); exact spanValid_field_disj hm hf' (by decide) d1 hx h
        exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
        exact spanValid_field_disj hm hf' (by decide) d2 hx h
        exact spanValid_field_disj hm hf' (by decide) d3 hx h)
    have h2D : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalInsurance, size := 8 } = true →
        s2.readU64 (dData + o) = s1.readU64 (dData + o) := fun o hf' hdj =>
      readU64_eq_of_memEqRange (hNW_D o hf') fun x hx => hS2.1 x (by
        rintro (h | h | h | h); exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
        exact spanValid_field_disj hd hf' (by decide) hdj hx h
        exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
        exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h)
    have h2F : s2.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) :=
      readU64_eq_of_memEqRange hNW_F fun x hx => by
        rw [hS2.1 x (by rintro (h | h | h | h); exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h; exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h; exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h; exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h),
            hS1.1 x (by rintro (h | h); exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h; exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h)]
    have h3M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s3.readU64 (mData + o) = s2.readU64 (mData + o) := fun o hf' =>
      readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => hMC x (by
        rintro (h | h); exact spanValid_disj_other_acct hm hf hf' (by decide) hMF hx h
        exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h)
    have h3D : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalCapital, size := 8 } = true →
        s3.readU64 (dData + o) = s2.readU64 (dData + o) := fun o hf' hdj =>
      readU64_eq_of_memEqRange (hNW_D o hf') fun x hx => hMC x (by
        rintro (h | h); exact spanValid_disj_other_acct hd hf hf' (by decide) hDF hx h
        exact spanValid_field_disj hd hf' (by decide) hdj hx h)
    have h4M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.totalPosPnl, size := 8 } = true →
        s4.readU64 (mData + o) = s3.readU64 (mData + o) := fun o hf' hdj =>
      readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => hMP x (spanValid_field_disj hm hf' (by decide) hdj hx)
    have h4D : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → s4.readU64 (dData + o) = s3.readU64 (dData + o) := fun o hf' =>
      readU64_eq_of_memEqRange (hNW_D o hf') fun x hx => hMP x (spanValid_disj_other_acct hd hm hf' (by decide) hDM hx)
    have h4F : s4.readU64 (fData + PflOff.capital) = s3.readU64 (fData + PflOff.capital) :=
      readU64_eq_of_memEqRange hNW_F fun x hx => hMP x (spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx)
    have hStEq : s4.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) := by
      have hInSt : inSpan (mData + MktOff.status) 1 (mData + MktOff.status) :=
        ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
      exact hMOut _ (by
        rintro (h | h | h | h | h | h | h | h | h)
        · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInSt h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h
        · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInSt h
        · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInSt h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h
        · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hInSt h)
    have hCREq : s4.readU64 (mData + MktOff.cumRepaid) = s.readU64 (mData + MktOff.cumRepaid) :=
      readU64_eq_of_memEqRange (hNW_M MktOff.cumRepaid (by decide)) fun x hx => hMOut x (by
        rintro (h | h | h | h | h | h | h | h | h)
        · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
        · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h)
    have hFC4 : (s4.readU64 (fData + PflOff.capital)).toNat = (s.readU64 (fData + PflOff.capital)).toNat + posPnl.toNat := by
      rw [h4F, hRFC, h2F]
    have hDC4 : (s4.readU64 (dData + DexOff.totalCapital)).toNat = (s.readU64 (dData + DexOff.totalCapital)).toNat + posPnl.toNat := by
      rw [h4D DexOff.totalCapital (by decide), hRDC, h2D DexOff.totalCapital (by decide) (by decide), h1D DexOff.totalCapital (by decide) (by decide)]
    have hDR4 : (s4.readU64 (dData + DexOff.totalResidual)).toNat + fromR.toNat = (s.readU64 (dData + DexOff.totalResidual)).toNat := by
      rw [h4D DexOff.totalResidual (by decide), h3D DexOff.totalResidual (by decide) (by decide), h2D DexOff.totalResidual (by decide) (by decide)]; exact hS1.2.2.2
    have hDI4 : (s4.readU64 (dData + DexOff.totalInsurance)).toNat + fromIns.toNat = (s.readU64 (dData + DexOff.totalInsurance)).toNat := by
      rw [h4D DexOff.totalInsurance (by decide), h3D DexOff.totalInsurance (by decide) (by decide), hS2.2.2.2.1, h1D DexOff.totalInsurance (by decide) (by decide)]
    have hMR4 : (s4.readU64 (mData + MktOff.realizedPool)).toNat + fromR.toNat = (s.readU64 (mData + MktOff.realizedPool)).toNat := by
      rw [h4M MktOff.realizedPool (by decide) (by decide), h3M MktOff.realizedPool (by decide), h2M MktOff.realizedPool (by decide) (by decide) (by decide) (by decide)]; exact hS1.2.2.1
    have hMI4 : (s4.readU64 (mData + MktOff.insurance)).toNat + fromIns.toNat = (s.readU64 (mData + MktOff.insurance)).toNat := by
      rw [h4M MktOff.insurance (by decide) (by decide), h3M MktOff.insurance (by decide), hS2.2.2.1, h1M MktOff.insurance (by decide) (by decide)]
    have hMF4 : (s4.readU64 (mData + MktOff.insFronted)).toNat = (s.readU64 (mData + MktOff.insFronted)).toNat + fromIns.toNat := by
      rw [h4M MktOff.insFronted (by decide) (by decide), h3M MktOff.insFronted (by decide), hS2.2.2.2.2.1, h1M MktOff.insFronted (by decide) (by decide)]
    have hMF4Add : s4.readU64 (mData + MktOff.insFronted) = s.readU64 (mData + MktOff.insFronted) + fromIns := by
      rw [h4M MktOff.insFronted (by decide) (by decide), h3M MktOff.insFronted (by decide), hS2.2.2.2.2.2.1, h1M MktOff.insFronted (by decide) (by decide)]
    have hCF4Add : s4.readU64 (mData + MktOff.cumFronted) = s.readU64 (mData + MktOff.cumFronted) + fromIns := by
      rw [h4M MktOff.cumFronted (by decide) (by decide), h3M MktOff.cumFronted (by decide), hS2.2.2.2.2.2.2, h1M MktOff.cumFronted (by decide) (by decide)]
    have hMP4 : (s4.readU64 (mData + MktOff.totalPosPnl)).toNat + posPnl.toNat = (s.readU64 (mData + MktOff.totalPosPnl)).toNat := by
      rw [hRMP, h3M MktOff.totalPosPnl (by decide), h2M MktOff.totalPosPnl (by decide) (by decide) (by decide) (by decide), h1M MktOff.totalPosPnl (by decide) (by decide)]
    have h0Nat : (0 : UInt64).toNat = 0 := rfl
    have hPotMutex : rPool = s.readU64 (mData + MktOff.realizedPool) →
        SvmMktPotMutex mData s → SvmMktPotMutex mData s4 := fun hRPoolEq hPM => by
      have h0 : (0 : UInt64).toNat = 0 := rfl
      by_cases hIns0 : fromIns.toNat = 0
      · exact svmMktPotMutex_of_le (by omega) (by omega) hPM
      · left
        have hRP : rPool.toNat = (s.readU64 (mData + MktOff.realizedPool)).toNat := congrArg UInt64.toNat hRPoolEq
        exact UInt64.toNat_inj.mp (by omega)
    have hFrontCnt : SvmMktFrontCounterInv mData s → SvmMktFrontCounterInv mData s4 := fun hFC hAct => by
      rw [hMF4Add, hCREq, hCF4Add]
      exact u64_front_counter_add (hFC (by rw [← hStEq]; exact hAct))
    dsimp only
    refine ⟨hMOut, by rw [hSpP, hSpC, hS2.2.1, hS1.2.1], Or.inl rfl,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      fun hne => absurd rfl hne, hPotMutex, hFrontCnt⟩
  · simp only [hCond, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hok
    rcases hok with ⟨rfl, hs'⟩; subst s'
    exact ⟨memEqOutside_refl _ _, rfl, Or.inr rfl, Nat.le_refl _, by omega, by omega, rfl, rfl, rfl, by omega,
      Nat.le_refl _, by omega, fun _ => rfl, fun _ h => h, id⟩

abbrev RealizeWinnerFootprint (dData mData fData : Ptr) : UInt64 → Prop :=
  RealizeFrontedFootprint dData mData fData

theorem kernel_realizeWinnerPnl_spec (dData mData fData posPnl ret : UInt64)
    (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 8)
    (hok : Program.realizeWinnerPnl dData mData fData posPnl s = .ok ret s') :
    let dC1 := (s.readU64 (dData + DexOff.totalCapital)).toNat
    let dI1 := (s.readU64 (dData + DexOff.totalInsurance)).toNat
    let dR1 := (s.readU64 (dData + DexOff.totalResidual)).toNat
    let dC2 := (s'.readU64 (dData + DexOff.totalCapital)).toNat
    let dI2 := (s'.readU64 (dData + DexOff.totalInsurance)).toNat
    let dR2 := (s'.readU64 (dData + DexOff.totalResidual)).toNat
    let mR1 := (s.readU64 (mData + MktOff.realizedPool)).toNat
    let mP1 := (s.readU64 (mData + MktOff.totalPosPnl)).toNat
    let mI1 := (s.readU64 (mData + MktOff.insurance)).toNat
    let mF1 := (s.readU64 (mData + MktOff.insFronted)).toNat
    let mR2 := (s'.readU64 (mData + MktOff.realizedPool)).toNat
    let mP2 := (s'.readU64 (mData + MktOff.totalPosPnl)).toNat
    let mI2 := (s'.readU64 (mData + MktOff.insurance)).toNat
    let mF2 := (s'.readU64 (mData + MktOff.insFronted)).toNat
    let fC1 := (s.readU64 (fData + PflOff.capital)).toNat
    let fC2 := (s'.readU64 (fData + PflOff.capital)).toNat
    let pay := fC2 - fC1
    let haircut := (posPnl.toNat - ret.toNat) - pay
    memEqOutside s'.mem s.mem (MemStackOr (RealizeWinnerFootprint dData mData fData)) ∧
    StackStep s s' 8 ∧ (ret = 0 ∨ ret = posPnl) ∧
    fC1 ≤ fC2 ∧ dC2 = dC1 + pay ∧ dC2 + dI2 + dR2 = dC1 + dI1 + dR1 ∧
    mI2 + mF2 = mI1 + mF1 ∧ dI2 + mF2 = dI1 + mF1 ∧
    (s.readU8 (mData + MktOff.status) ≠ STATUS_ACTIVE →
      ret = posPnl ∧ pay = 0 ∧ AccMemUnchanged s s') ∧
    haircut + mP2 + mR1 + mF2 = mP1 + mR2 + mF1 ∧
    (ret = posPnl → pay = 0 ∧ haircut = 0 ∧ AccMemUnchanged s s') ∧
    (SvmMktMaxFrontValid mData s → SvmMktMaxFrontValid mData s') ∧
    (mI1 ≤ mI2 ∨
      mF2 * BPS_DEN.toNat ≤ (mI2 + mF2) * (s.readU16 (mData + MktOff.maxFrontBps)).toNat) ∧
    (SvmMktPotMutex mData s → SvmMktPotMutex mData s') ∧
    (SvmMktFrontCounterInv mData s → SvmMktFrontCounterInv mData s') := by
  have hNW_D := fun o hf' => (hd.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_F := (hf.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1
  -- Reusable payout + totalPosPnl debit helper (non-fronted: `I_m`, `insFronted`, `cumFronted`, `cumRepaid`, `status`, `totalInsurance`, `maxFrontBps` untouched!)
  have hPayBlk : ∀ (s1 sMid s2 : SvmState) (pay : UInt64),
      AccMemUnchanged s s1 → StackStep s s1 8 →
      (Program.subU64At mData MktOff.realizedPool pay >>= fun _ =>
       Program.subU64At dData DexOff.totalResidual pay >>= fun _ =>
       Program.addU64At fData PflOff.capital pay >>= fun _ =>
       Program.addU64At dData DexOff.totalCapital pay) s1 = .ok () sMid →
      Program.subU64At mData MktOff.totalPosPnl posPnl sMid = .ok () s2 →
      memEqOutside s2.mem s.mem (MemStackOr (RealizeWinnerFootprint dData mData fData)) ∧ StackStep s s2 8 ∧
      (s2.readU64 (mData + MktOff.realizedPool)).toNat + pay.toNat = (s.readU64 (mData + MktOff.realizedPool)).toNat ∧
      (s2.readU64 (dData + DexOff.totalResidual)).toNat + pay.toNat = (s.readU64 (dData + DexOff.totalResidual)).toNat ∧
      (s2.readU64 (fData + PflOff.capital)).toNat = (s.readU64 (fData + PflOff.capital)).toNat + pay.toNat ∧
      (s2.readU64 (dData + DexOff.totalCapital)).toNat = (s.readU64 (dData + DexOff.totalCapital)).toNat + pay.toNat ∧
      (s2.readU64 (mData + MktOff.totalPosPnl)).toNat + posPnl.toNat = (s.readU64 (mData + MktOff.totalPosPnl)).toNat ∧
      s2.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) ∧
      s2.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) ∧
      s2.readU64 (mData + MktOff.insFronted) = s.readU64 (mData + MktOff.insFronted) ∧
      s2.readU64 (mData + MktOff.cumRepaid) = s.readU64 (mData + MktOff.cumRepaid) ∧
      s2.readU64 (mData + MktOff.cumFronted) = s.readU64 (mData + MktOff.cumFronted) ∧
      s2.readU64 (dData + DexOff.totalInsurance) = s.readU64 (dData + DexOff.totalInsurance) ∧
      s2.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) := by
    intro s1 sMid s2 pay hAcc1 hSt1 hPay hSubP
    have hEq1M := fun o hf' => hm.memEqOutside_readU64 (R := fun _ => False) (off := o) hf' (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun _ _ h => h)
    have hEq1D := fun o hf' => hd.memEqOutside_readU64 (R := fun _ => False) (off := o) hf' (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun _ _ h => h)
    have hEq1F := hf.memEqOutside_readU64 (R := fun _ => False) (off := PflOff.capital) (by decide) (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun _ _ h => h)
    have hEq1St := hm.memEqOutside_readU8 (R := fun _ => False) (off := MktOff.status) (by decide) (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun h => h)
    have hEq1Max := hm.memEqOutside_readU16 (R := fun _ => False) (off := MktOff.maxFrontBps) (by decide) (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun _ _ h => h)
    have hMid : memEqOutside sMid.mem s1.mem (fun x =>
        inSpan (mData + MktOff.realizedPool) 8 x ∨ inSpan (dData + DexOff.totalResidual) 8 x ∨
        inSpan (fData + PflOff.capital) 8 x ∨ inSpan (dData + DexOff.totalCapital) 8 x) ∧ sMid.stackSp = s1.stackSp ∧
        (sMid.readU64 (mData + MktOff.realizedPool)).toNat + pay.toNat = (s.readU64 (mData + MktOff.realizedPool)).toNat ∧
        (sMid.readU64 (dData + DexOff.totalResidual)).toNat + pay.toNat = (s.readU64 (dData + DexOff.totalResidual)).toNat ∧
        (sMid.readU64 (fData + PflOff.capital)).toNat = (s.readU64 (fData + PflOff.capital)).toNat + pay.toNat ∧
        (sMid.readU64 (dData + DexOff.totalCapital)).toNat = (s.readU64 (dData + DexOff.totalCapital)).toNat + pay.toNat := by
      rw [bind_ok_iff] at hPay; rcases hPay with ⟨_, sa, hA, hRest⟩
      rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, sb, hB, hCD⟩
      have hAB : (do Program.subU64At mData MktOff.realizedPool pay; Program.subU64At dData DexOff.totalResidual pay) s1 = .ok () sb :=
        (bind_ok_iff _ _ () s1 sb).mpr ⟨(), sa, hA, hB⟩
      have ⟨hM1, hSp1, hMR1, hDR1⟩ := pair_sub_step hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hAB
      have ⟨hM2, hSp2, hFC2, hDC2⟩ := pair_add_step hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hCD
      have hF1 : sb.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) := by
        rw [readU64_eq_of_memEqRange hNW_F fun x hx => hM1 x (by rintro (h | h); exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h; exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h), hEq1F]
      have hC1 : sb.readU64 (dData + DexOff.totalCapital) = s.readU64 (dData + DexOff.totalCapital) := by
        rw [readU64_eq_of_memEqRange (hNW_D DexOff.totalCapital (by decide)) fun x hx => hM1 x (by rintro (h | h); exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h; exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h), hEq1D _ (by decide)]
      have hMR' : sMid.readU64 (mData + MktOff.realizedPool) = sb.readU64 (mData + MktOff.realizedPool) :=
        readU64_eq_of_memEqRange (hNW_M MktOff.realizedPool (by decide)) fun x hx => hM2 x (by rintro (h | h); exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h; exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h)
      have hDR' : sMid.readU64 (dData + DexOff.totalResidual) = sb.readU64 (dData + DexOff.totalResidual) :=
        readU64_eq_of_memEqRange (hNW_D DexOff.totalResidual (by decide)) fun x hx => hM2 x (by rintro (h | h); exact spanValid_disj_other_acct hd hf (by decide) (by decide) hDF hx h; exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h)
      rw [hEq1M _ (by decide)] at hMR1; rw [hEq1D _ (by decide)] at hDR1; rw [hF1] at hFC2; rw [hC1] at hDC2
      exact ⟨fun x hx => by rw [hM2 x (by rintro (h | h); exact hx (Or.inr (Or.inr (Or.inl h))); exact hx (Or.inr (Or.inr (Or.inr h)))), hM1 x (by rintro (h | h); exact hx (Or.inl h); exact hx (Or.inr (Or.inl h)))],
        hSp2.trans hSp1, by rw [hMR']; exact hMR1, by rw [hDR']; exact hDR1, hFC2, hDC2⟩
    have ⟨hMP, hSpP, hRP⟩ := subU64At_step hm (by decide) hSubP
    have hMidP : sMid.readU64 (mData + MktOff.totalPosPnl) = s.readU64 (mData + MktOff.totalPosPnl) := by
      rw [readU64_eq_of_memEqRange (hNW_M MktOff.totalPosPnl (by decide)) fun x hx => hMid.1 x (by
        rintro (h | h | h | h); exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
        exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
        exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h), hEq1M _ (by decide)]
    rw [hMidP] at hRP
    have hM2Out : memEqOutside s2.mem s1.mem (fun x =>
        inSpan (mData + MktOff.totalPosPnl) 8 x ∨ inSpan (mData + MktOff.realizedPool) 8 x ∨
        inSpan (dData + DexOff.totalResidual) 8 x ∨ inSpan (fData + PflOff.capital) 8 x ∨
        inSpan (dData + DexOff.totalCapital) 8 x) := fun x hx => by
      rw [hMP x (fun h => hx (Or.inl h)),
          hMid.1 x (by rintro (h | h | h | h); exact hx (Or.inr (Or.inl h)); exact hx (Or.inr (Or.inr (Or.inl h))); exact hx (Or.inr (Or.inr (Or.inr (Or.inl h)))); exact hx (Or.inr (Or.inr (Or.inr (Or.inr h)))))]
    have h2M_unch : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.totalPosPnl, size := 8 } = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.realizedPool, size := 8 } = true →
        s2.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' d1 d2 => by
      rw [readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => hM2Out x (by
            rintro (h | h | h | h | h)
            · exact spanValid_field_disj hm hf' (by decide) d1 hx h
            · exact spanValid_field_disj hm hf' (by decide) d2 hx h
            · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
            · exact spanValid_disj_other_acct hm hf hf' (by decide) hMF hx h
            · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h), hEq1M o hf']
    have hInSt : inSpan (mData + MktOff.status) 1 (mData + MktOff.status) :=
      ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
    refine ⟨fun x hx => ?_, by unfold StackStep at hSt1 ⊢; rw [hSpP, hMid.2.1]; exact hSt1, ?_, ?_, ?_, ?_, hRP, ?_,
      h2M_unch MktOff.insurance (by decide) (by decide) (by decide),
      h2M_unch MktOff.insFronted (by decide) (by decide) (by decide),
      h2M_unch MktOff.cumRepaid (by decide) (by decide) (by decide),
      h2M_unch MktOff.cumFronted (by decide) (by decide) (by decide), ?_, ?_⟩
    · rw [hM2Out x (by rintro (h | h | h | h | h)
                       · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
                       · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
                       · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
                       · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))
                       · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
          hAcc1 x (fun h => hx (Or.inl h))]
    · rw [readU64_eq_of_memEqRange (hNW_M MktOff.realizedPool (by decide)) fun x hx => hMP x (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)]; exact hMid.2.2.1
    · rw [readU64_eq_of_memEqRange (hNW_D DexOff.totalResidual (by decide)) fun x hx => hMP x (spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx)]; exact hMid.2.2.2.1
    · rw [readU64_eq_of_memEqRange hNW_F fun x hx => hMP x (spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx)]; exact hMid.2.2.2.2.1
    · rw [readU64_eq_of_memEqRange (hNW_D DexOff.totalCapital (by decide)) fun x hx => hMP x (spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx)]; exact hMid.2.2.2.2.2
    · unfold SvmState.readU8
      rw [hM2Out _ (by rintro (h | h | h | h | h)
                       · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h
                       · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h
                       · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInSt h
                       · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hInSt h
                       · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInSt h)]
      exact hEq1St
    · rw [readU64_eq_of_memEqRange (hNW_D DexOff.totalInsurance (by decide)) fun x hx => hM2Out x (by
            rintro (h | h | h | h | h)
            · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
            · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
            · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h
            · exact spanValid_disj_other_acct hd hf (by decide) (by decide) hDF hx h
            · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h), hEq1D _ (by decide)]
    · rw [DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hM2Out (fun x hx hr => by
            rcases hr with h | h | h | h | h
            · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
            · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
            · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
            · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
            · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h), hEq1Max]
  unfold Program.realizeWinnerPnl at hok
  by_cases hP0 : posPnl = 0
  · subst hP0; simp only [beq_self_eq_true, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨rfl, hs'⟩; subst s'
    exact ⟨memEqOutside_refl _ _, StackStep.refl s 8, Or.inl rfl, Nat.le_refl _, by omega, rfl, rfl, rfl,
      fun _ => ⟨rfl, by omega, AccMemUnchanged.refl s⟩, by omega,
      fun _ => ⟨by omega, by omega, AccMemUnchanged.refl s⟩, id, Or.inl (Nat.le_refl _), id, id⟩
  · have hP0f : (posPnl == 0) = false := beq_false_of_ne hP0
    simp only [hP0f, Bool.false_eq_true, ↓reduceIte] at hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU8_ok hok
    by_cases hEsc : (s.readU8 (mData + MktOff.status) != STATUS_ACTIVE) = true
    · simp only [hEsc, ↓reduceIte, pure_ok_iff] at hok
      rcases hok with ⟨rfl, hs'⟩; subst s'
      exact ⟨memEqOutside_refl _ _, StackStep.refl s 8, Or.inr rfl, Nat.le_refl _, by omega, rfl, rfl, rfl,
        fun _ => ⟨rfl, by omega, AccMemUnchanged.refl s⟩, by omega,
        fun _ => ⟨by omega, by omega, AccMemUnchanged.refl s⟩, id, Or.inl (Nat.le_refl _), id, id⟩
    · simp only [hEsc, Bool.false_eq_true, ↓reduceIte] at hok
      have hNotEsc : ¬ (s.readU8 (mData + MktOff.status) ≠ STATUS_ACTIVE) := fun h => hEsc (bne_iff_ne.mpr h)
      by_cases hRich : (decide (s.readU64 (mData + MktOff.realizedPool) ≥ s.readU64 (mData + MktOff.totalPosPnl)) &&
          decide (s.readU64 (mData + MktOff.totalPosPnl) > 0)) = true
      · simp only [hRich, ↓reduceIte] at hok
        rw [bind_ok_iff] at hok; rcases hok with ⟨_, sa, hA, hok⟩
        rw [bind_ok_iff] at hok; rcases hok with ⟨_, sb, hB, hok⟩
        rw [bind_ok_iff] at hok; rcases hok with ⟨_, sc, hC, hok⟩
        rw [bind_ok_iff] at hok; rcases hok with ⟨_, sMid, hD, hok⟩
        rw [bind_ok_iff] at hok; rcases hok with ⟨_, s2, hSub, hRet0⟩
        rw [pure_ok_iff] at hRet0; rcases hRet0 with ⟨rfl, hs'⟩; subst s'
        have hPay : (Program.subU64At mData MktOff.realizedPool posPnl >>= fun _ =>
            Program.subU64At dData DexOff.totalResidual posPnl >>= fun _ =>
            Program.addU64At fData PflOff.capital posPnl >>= fun _ =>
            Program.addU64At dData DexOff.totalCapital posPnl) s = .ok () sMid :=
          (bind_ok_iff _ _ () s sMid).mpr ⟨(), sa, hA,
            (bind_ok_iff _ _ () sa sMid).mpr ⟨(), sb, hB,
              (bind_ok_iff _ _ () sb sMid).mpr ⟨(), sc, hC, hD⟩⟩⟩
        have ⟨hM2, hSt2, hMR2, hDR2, hFC2, hDC2, hMP2, hStEq2, hMI2, hMF2, hCR2, hCF2, hDI2, hMax2⟩ :=
          hPayBlk s sMid s2 posPnl (AccMemUnchanged.refl s) (StackStep.refl s 8) hPay hSub
        have hFr2 := svmMktMaxFrontValid_of_fields_eq hMax2 hMF2
        have hPm2 : SvmMktPotMutex mData s → SvmMktPotMutex mData s2 :=
          svmMktPotMutex_of_le (by omega) (by rw [hMF2]; exact Nat.le_refl _)
        have hFCnt2 := svmMktFrontCounterInv_of_fields_eq hStEq2 hMF2 hCR2 hCF2
        dsimp only
        rw [hMI2, hMF2, hDI2]
        exact ⟨hM2, hSt2, Or.inl rfl, by omega, by omega, by omega, rfl, rfl,
          fun hC => absurd hC hNotEsc, by have : (0 : UInt64).toNat = 0 := rfl; omega,
          fun h => absurd h.symm hP0, hFr2, Or.inl (Nat.le_refl _), hPm2, hFCnt2⟩
      · simp only [hRich, Bool.false_eq_true, ↓reduceIte] at hok
        have hok := bind_loadU16_ok hok
        -- Unpack the fronting guard: either we return `posPnl` untouched (`s' = s`), OR we enter `realizeFrontedPnl`!
        have hBranch : (ret = posPnl ∧ s' = s) ∨
            (∃ s1 capIns, AccMemUnchanged s s1 ∧ StackStep s s1 8 ∧
              (capIns.toNat * BPS_DEN.toNat ≤
                ((s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat) *
                  (s.readU16 (mData + MktOff.maxFrontBps)).toNat) ∧
              Program.realizeFrontedPnl dData mData fData posPnl
                (s.readU64 (mData + MktOff.realizedPool)) (s.readU64 (mData + MktOff.totalPosPnl))
                (if capIns > s.readU64 (mData + MktOff.insFronted) then
                   let remCap := capIns - s.readU64 (mData + MktOff.insFronted)
                   if remCap < s.readU64 (mData + MktOff.insurance) then remCap else s.readU64 (mData + MktOff.insurance)
                 else 0) s1 = .ok ret s') := by
          split at hok
          · have hF := bind_loadU64_ok (bind_loadU64_ok hok)
            rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hF with ⟨nav, hAddNav, hF⟩
            rw [checkedAdd64_ok_iff] at hAddNav
            have hNavNat : nav.toNat = (s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat :=
              hAddNav.2.2.1
            have hMaxU64 : (s.readU16 (mData + MktOff.maxFrontBps)).toUInt64.toNat = (s.readU16 (mData + MktOff.maxFrontBps)).toNat := by
              rw [UInt16.toNat_toUInt64]
            rcases do_if_val_jp_ok hF with ⟨capIns, s1, hCap, hRF⟩
            by_cases hEqDen : ((s.readU16 (mData + MktOff.maxFrontBps)).toUInt64 == BPS_DEN) = true
            · simp only [hEqDen, ↓reduceIte, pure_ok_iff] at hCap
              rcases hCap with ⟨rfl, hs1⟩; subst s1
              have hMaxEqDen : (s.readU16 (mData + MktOff.maxFrontBps)).toNat = BPS_DEN.toNat := by
                rw [← hMaxU64]; exact congrArg UInt64.toNat (beq_iff_eq.mp hEqDen)
              exact Or.inr ⟨s, capIns, AccMemUnchanged.refl s, StackStep.refl s 8, by rw [hNavNat, hMaxEqDen]; exact Nat.le_refl _, hRF⟩
            · simp only [hEqDen, Bool.false_eq_true, ↓reduceIte] at hCap
              have ⟨_, hCapNat, _, _, hSt1, hAcc1, _, _⟩ := MathSpecs.mulDiv64_full_spec nav _ BPS_DEN capIns s s1 hSp hCap
              have hCapBound : capIns.toNat * BPS_DEN.toNat ≤
                  ((s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat) *
                    (s.readU16 (mData + MktOff.maxFrontBps)).toNat := by
                rw [hCapNat, MathSpecs.floorMulDiv_eq_mulDivNat, hNavNat, hMaxU64]
                exact mulDivNat_mul_le _ _ _
              exact Or.inr ⟨s1, capIns, hAcc1, hSt1, hCapBound, hRF⟩
          · rw [pure_ok_iff] at hok; exact Or.inl ⟨hok.1, hok.2⟩
        rcases hBranch with ⟨rfl, hs'⟩ | ⟨s1, capIns, hAcc1, hSt1, hCapBound, hRF⟩
        · subst s'
          exact ⟨memEqOutside_refl _ _, StackStep.refl s 8, Or.inr rfl, Nat.le_refl _, by omega, rfl, rfl, rfl,
            fun hC => absurd hC hNotEsc, by omega,
            fun _ => ⟨by omega, by omega, AccMemUnchanged.refl s⟩, id, Or.inl (Nat.le_refl _), id, id⟩
        · let availIns :=
            if capIns > s.readU64 (mData + MktOff.insFronted) then
              let remCap := capIns - s.readU64 (mData + MktOff.insFronted)
              if remCap < s.readU64 (mData + MktOff.insurance) then remCap else s.readU64 (mData + MktOff.insurance)
            else 0
          have hRFSpec := kernel_realizeFrontedPnl_spec dData mData fData posPnl
            (s.readU64 (mData + MktOff.realizedPool)) (s.readU64 (mData + MktOff.totalPosPnl)) availIns ret s1 s'
            hd hm hf hDM hDF hMF hRF
          rcases hRFSpec with ⟨hMRF, hSpRF, hRetCases, hFCGe, hPayEq, hDC, h3b, hNav, hDNav, hP4RF, hFGe, hFLe, hRetNe0, hPmRF, hFCRF⟩
          have hEq1M := fun o hf' => hm.memEqOutside_readU64 (R := fun _ => False) (off := o) hf' (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun _ _ h => h)
          have hEq1D := fun o hf' => hd.memEqOutside_readU64 (R := fun _ => False) (off := o) hf' (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun _ _ h => h)
          have hEq1F := hf.memEqOutside_readU64 (R := fun _ => False) (off := PflOff.capital) (by decide) (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun _ _ h => h)
          have hEq1St := hm.memEqOutside_readU8 (R := fun _ => False) (off := MktOff.status) (by decide) (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun h => h)
          have hEq1Max := hm.memEqOutside_readU16 (R := fun _ => False) (off := MktOff.maxFrontBps) (by decide) (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun _ _ h => h)
          have hMaxEq : s'.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) := by
            rw [DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hMRF (fun x hx hr => by
                  rcases hr with h | h | h | h | h | h | h | h | h
                  · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
                  · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                  · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                  · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                  · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
                  · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
                  · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                  · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                  · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h), hEq1Max]
          rw [hEq1F] at hFCGe hPayEq hDC
          rw [hEq1D DexOff.totalCapital (by decide)] at hDC h3b
          rw [hEq1D DexOff.totalInsurance (by decide)] at h3b hDNav
          rw [hEq1D DexOff.totalResidual (by decide)] at h3b
          rw [hEq1M MktOff.insurance (by decide)] at hNav
          rw [hEq1M MktOff.insFronted (by decide)] at hNav hDNav hP4RF hFGe hFLe
          rw [hEq1M MktOff.realizedPool (by decide), hEq1M MktOff.totalPosPnl (by decide)] at hP4RF
          have hInsCap :
              (s.readU64 (mData + MktOff.insurance)).toNat ≤ (s'.readU64 (mData + MktOff.insurance)).toNat ∨
              (s'.readU64 (mData + MktOff.insFronted)).toNat * BPS_DEN.toNat ≤
                ((s'.readU64 (mData + MktOff.insurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat) *
                  (s.readU16 (mData + MktOff.maxFrontBps)).toNat := by
            by_cases hGt : capIns > s.readU64 (mData + MktOff.insFronted)
            · right
              have hAvLe : availIns.toNat ≤ capIns.toNat - (s.readU64 (mData + MktOff.insFronted)).toNat := by
                dsimp only [availIns]; simp only [hGt, ↓reduceIte]
                have hGtN := UInt64.lt_iff_toNat_lt.mp hGt
                have hSub : (capIns - s.readU64 (mData + MktOff.insFronted)).toNat = capIns.toNat - (s.readU64 (mData + MktOff.insFronted)).toNat :=
                  u64_sub_toNat_noWrap (by omega)
                by_cases hLt : capIns - s.readU64 (mData + MktOff.insFronted) < s.readU64 (mData + MktOff.insurance)
                · simp only [hLt, ↓reduceIte, hSub]; exact Nat.le_refl _
                · simp only [hLt, ↓reduceIte]
                  have : ¬ (capIns - s.readU64 (mData + MktOff.insFronted)).toNat < (s.readU64 (mData + MktOff.insurance)).toNat :=
                    fun h => hLt (UInt64.lt_iff_toNat_lt.mpr h)
                  omega
              have hFLeCap : (s'.readU64 (mData + MktOff.insFronted)).toNat ≤ capIns.toNat := by
                have hGtN := UInt64.lt_iff_toNat_lt.mp hGt; omega
              rw [hNav]
              exact Nat.le_trans (Nat.mul_le_mul_right BPS_DEN.toNat hFLeCap) hCapBound
            · left
              have hAv0 : availIns.toNat = 0 := by dsimp only [availIns]; simp only [hGt, ↓reduceIte]; rfl
              omega
          have hFrPres : SvmMktMaxFrontValid mData s → SvmMktMaxFrontValid mData s' := fun hV => by
            refine ⟨by rw [hMaxEq]; exact hV.1, fun h0 => ?_⟩
            have h0s : s.readU16 (mData + MktOff.maxFrontBps) = 0 := hMaxEq.symm.trans h0
            rcases hInsCap with hILe | hCap
            · have hF0 := hV.2 h0s
              rw [hF0] at hNav
              exact UInt64.toNat_inj.mp (by have : (0 : UInt64).toNat = 0 := rfl; omega)
            · have hBps : BPS_DEN.toNat = 10_000 := rfl
              have h016 : (0 : UInt16).toNat = 0 := rfl
              rw [h0s, hBps, h016, Nat.mul_zero] at hCap
              exact UInt64.toNat_inj.mp (by have : (0 : UInt64).toNat = 0 := rfl; omega)
          have hMOut : memEqOutside s'.mem s.mem (MemStackOr (RealizeWinnerFootprint dData mData fData)) := fun x hx => by
            rw [hMRF x (fun h => hx (Or.inr h)), hAcc1 x (fun h => hx (Or.inl h))]
          have hPmPres : SvmMktPotMutex mData s → SvmMktPotMutex mData s' := fun hPm =>
            hPmRF (hEq1M MktOff.realizedPool (by decide)).symm
              (svmMktPotMutex_of_fields_eq (hEq1M MktOff.realizedPool (by decide)) (hEq1M MktOff.insFronted (by decide)) hPm)
          have hFCPres : SvmMktFrontCounterInv mData s → SvmMktFrontCounterInv mData s' := fun hFC =>
            hFCRF (svmMktFrontCounterInv_of_fields_eq hEq1St
              (hEq1M MktOff.insFronted (by decide))
              (hEq1M MktOff.cumRepaid (by decide))
              (hEq1M MktOff.cumFronted (by decide)) hFC)
          dsimp only
          refine ⟨hMOut, by unfold StackStep at hSt1 ⊢; rw [hSpRF]; exact hSt1, hRetCases,
            hFCGe, hDC, h3b, hNav, hDNav, fun hC => absurd hC hNotEsc, by omega,
            fun hEqP => ?_, hFrPres, hInsCap, hPmPres, hFCPres⟩
          have hs'1 : s' = s1 := hRetNe0 (by rw [hEqP]; exact hP0)
          subst hs'1
          exact ⟨by rw [hEq1F]; omega, by omega, hAcc1⟩

theorem kernel_realizeWinnerPnl_pay_eq (dData mData fData posPnl ret : UInt64)
    (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 8)
    (hok : Program.realizeWinnerPnl dData mData fData posPnl s = .ok ret s') :
    (s'.readU64 (fData + PflOff.capital)).toNat - (s.readU64 (fData + PflOff.capital)).toNat =
      posPnl.toNat - ret.toNat := by
  have hNW_F := (hf.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1
  unfold Program.realizeWinnerPnl at hok
  by_cases hP0 : posPnl = 0
  · subst hP0; simp only [beq_self_eq_true, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨rfl, hs'⟩; subst s'; simp
  · have hP0f : (posPnl == 0) = false := beq_false_of_ne hP0
    simp only [hP0f, Bool.false_eq_true, ↓reduceIte] at hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU8_ok hok
    by_cases hEsc : (s.readU8 (mData + MktOff.status) != STATUS_ACTIVE) = true
    · simp only [hEsc, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨rfl, hs'⟩; subst s'; simp
    · simp only [hEsc, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hRich : (decide (s.readU64 (mData + MktOff.realizedPool) ≥ s.readU64 (mData + MktOff.totalPosPnl)) &&
          decide (s.readU64 (mData + MktOff.totalPosPnl) > 0)) = true
      · simp only [hRich, ↓reduceIte] at hok
        rw [bind_ok_iff] at hok; rcases hok with ⟨_, sa, hA, hok⟩
        rw [bind_ok_iff] at hok; rcases hok with ⟨_, sb, hB, hok⟩
        rw [bind_ok_iff] at hok; rcases hok with ⟨_, sc, hC, hok⟩
        rw [bind_ok_iff] at hok; rcases hok with ⟨_, sMid, hD, hok⟩
        rw [bind_ok_iff] at hok; rcases hok with ⟨_, s2, hSub, hRet0⟩
        rw [pure_ok_iff] at hRet0; rcases hRet0 with ⟨rfl, hs'⟩; subst s'
        have ⟨hMA, _, _⟩ := subU64At_step hm (by decide) hA
        have ⟨hMB, _, _⟩ := subU64At_step hd (by decide) hB
        have ⟨hMC, _, hAddF⟩ := addU64At_step hf (by decide) hC
        have ⟨hMD, _, _⟩ := addU64At_step hd (by decide) hD
        have ⟨hMS, _, _⟩ := subU64At_step hm (by decide) hSub
        have hF1 : sa.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) :=
          readU64_eq_of_memEqRange hNW_F fun x hx => hMA x (spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx)
        have hF2 : sb.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) := by
          rw [readU64_eq_of_memEqRange hNW_F fun x hx => hMB x (spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx), hF1]
        have hF3 : sMid.readU64 (fData + PflOff.capital) = sc.readU64 (fData + PflOff.capital) :=
          readU64_eq_of_memEqRange hNW_F fun x hx => hMD x (spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx)
        have hF4 : s2.readU64 (fData + PflOff.capital) = sc.readU64 (fData + PflOff.capital) := by
          rw [readU64_eq_of_memEqRange hNW_F fun x hx => hMS x (spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx), hF3]
        rw [hF4]; rw [hF2] at hAddF
        have h0 : (0 : UInt64).toNat = 0 := rfl
        omega
      · simp only [hRich, Bool.false_eq_true, ↓reduceIte] at hok
        have hok := bind_loadU16_ok hok
        split at hok
        · have hF := bind_loadU64_ok (bind_loadU64_ok hok)
          rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hF with ⟨nav, _, hF⟩
          rcases do_if_val_jp_ok hF with ⟨capIns, s1, hCap, hRF⟩
          have hAcc1 : AccMemUnchanged s s1 := by
            by_cases hEqDen : ((s.readU16 (mData + MktOff.maxFrontBps)).toUInt64 == BPS_DEN) = true
            · simp only [hEqDen, ↓reduceIte, pure_ok_iff] at hCap; rcases hCap with ⟨_, hs1⟩; subst hs1; exact AccMemUnchanged.refl _
            · simp only [hEqDen, Bool.false_eq_true, ↓reduceIte] at hCap
              exact (MathSpecs.mulDiv64_full_spec nav _ BPS_DEN capIns s s1 hSp hCap).2.2.2.2.2.1
          have hEq1F := hf.memEqOutside_readU64 (R := fun _ => False) (off := PflOff.capital) (by decide)
            (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun _ _ h => h)
          have hRFSpec := kernel_realizeFrontedPnl_spec dData mData fData posPnl
            (s.readU64 (mData + MktOff.realizedPool)) (s.readU64 (mData + MktOff.totalPosPnl)) _ ret s1 s'
            hd hm hf hDM hDF hMF hRF
          rw [hEq1F] at hRFSpec
          exact hRFSpec.2.2.2.2.1
        · rw [pure_ok_iff] at hok; rcases hok with ⟨rfl, hs'⟩; subst s'; simp

/-! #### Kernel 5: `creditTradeFee` (100% Trade Fees to Rewards + Exact 4-Bucket Conservation) -/

def CreditTradeFeeFootprint (dData mData : Ptr) : UInt64 → Prop :=
  fun x =>
    inSpan (dData + DexOff.totalCapital) 8 x ∨
    inSpan (dData + DexOff.totalRewards) 8 x ∨
    inSpan (mData + MktOff.rewardAccrued) 8 x

theorem kernel_creditTradeFee_spec (dData mData totalFee : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hok : Program.creditTradeFee dData mData totalFee s = .ok () s') :
    memEqOutside s'.mem s.mem (CreditTradeFeeFootprint dData mData) ∧
    s'.stackSp = s.stackSp ∧
    (s'.readU64 (dData + DexOff.totalCapital)).toNat + totalFee.toNat =
      (s.readU64 (dData + DexOff.totalCapital)).toNat ∧
    s'.readU64 (dData + DexOff.totalInsurance) = s.readU64 (dData + DexOff.totalInsurance) ∧
    (s'.readU64 (dData + DexOff.totalRewards)).toNat =
      (s.readU64 (dData + DexOff.totalRewards)).toNat + totalFee.toNat ∧
    s'.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) ∧
    (s'.readU64 (mData + MktOff.rewardAccrued)).toNat =
      (s.readU64 (mData + MktOff.rewardAccrued)).toNat + totalFee.toNat ∧
    (s'.readU64 (dData + DexOff.totalCapital)).toNat + (s'.readU64 (dData + DexOff.totalInsurance)).toNat +
      (s'.readU64 (dData + DexOff.totalRewards)).toNat =
    (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
      (s.readU64 (dData + DexOff.totalRewards)).toNat := by
  have hNW_D := fun o hf' => (hd.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  unfold Program.creditTradeFee at hok
  rcases (DoStep.do_bind_ok_iff ..).mp hok with ⟨_, s1, hSubC, hAddPair⟩
  have ⟨hMC, hSpC, hRC⟩ := subU64At_step hd (by decide) hSubC
  have ⟨hMA, hSpA, hRF, hDF⟩ := pair_add_step hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hAddPair
  have hMOut : memEqOutside s'.mem s.mem (CreditTradeFeeFootprint dData mData) :=
    memEqOutside_weaken (DoStep.memEqOutside_trans_union hMC hMA) fun _ h => by
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
  have hS1mF : s1.readU64 (mData + MktOff.rewardAccrued) = s.readU64 (mData + MktOff.rewardAccrued) :=
    DoStep.readU64_eq_of_mem_eq_outside (hNW_M MktOff.rewardAccrued (by decide)) hMC fun x hx =>
      spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx
  have hS1dF : s1.readU64 (dData + DexOff.totalRewards) = s.readU64 (dData + DexOff.totalRewards) :=
    DoStep.readU64_eq_of_mem_eq_outside (hNW_D DexOff.totalRewards (by decide)) hMC fun x hx =>
      spanValid_field_disj hd (by decide) (by decide) (by decide) hx
  have hFC : s'.readU64 (dData + DexOff.totalCapital) = s1.readU64 (dData + DexOff.totalCapital) :=
    DoStep.readU64_eq_of_mem_eq_outside (hNW_D DexOff.totalCapital (by decide)) hMA fun x hx hr =>
      hr.elim (spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx)
        (spanValid_field_disj hd (by decide) (by decide) (by decide) hx)
  have hFDI : s'.readU64 (dData + DexOff.totalInsurance) = s.readU64 (dData + DexOff.totalInsurance) :=
    DoStep.readU64_eq_of_mem_eq_outside (hNW_D DexOff.totalInsurance (by decide)) hMOut fun x hx hr => by
      rcases hr with h | h | h
      · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h
      · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
  have hFMI : s'.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) :=
    DoStep.readU64_eq_of_mem_eq_outside (hNW_M MktOff.insurance (by decide)) hMOut fun x hx hr => by
      rcases hr with h | h | h
      · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
  rw [hS1mF] at hRF; rw [hS1dF] at hDF
  exact ⟨hMOut, hSpA.trans hSpC, by rw [hFC]; exact hRC, hFDI, hDF, hFMI, hRF, by rw [hFC, hFDI]; omega⟩

/-! #### Kernel 6: `sweepResolvedDust` (S2 Dust, `insFronted` Write-Off, Orphan-Insurance & Orphan-Buffer Routing + 5-Bucket) -/

def SweepDustFootprint (dData mData : Ptr) : UInt64 → Prop :=
  fun x =>
    inSpan (mData + MktOff.insFronted) 8 x ∨
    inSpan (dData + DexOff.totalResidual) 8 x ∨ inSpan (dData + DexOff.totalInsurance) 8 x ∨
    inSpan (dData + DexOff.totalRewards) 8 x ∨ inSpan (dData + DexOff.totalBuffer) 8 x ∨
    inSpan (mData + MktOff.realizedPool) 8 x ∨ inSpan (mData + MktOff.insurance) 8 x ∨
    inSpan (mData + MktOff.rewardAccrued) 8 x ∨ inSpan (mData + MktOff.buffer) 8 x

theorem kernel_sweepResolvedDust_spec (dData mData : Ptr) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hok : Program.sweepResolvedDust dData mData s = .ok () s') :
    let dI1 := (s.readU64 (dData + DexOff.totalInsurance)).toNat
    let dR1 := (s.readU64 (dData + DexOff.totalResidual)).toNat
    let dF1 := (s.readU64 (dData + DexOff.totalRewards)).toNat
    let dB1 := (s.readU64 (dData + DexOff.totalBuffer)).toNat
    let dI2 := (s'.readU64 (dData + DexOff.totalInsurance)).toNat
    let dR2 := (s'.readU64 (dData + DexOff.totalResidual)).toNat
    let dF2 := (s'.readU64 (dData + DexOff.totalRewards)).toNat
    let dB2 := (s'.readU64 (dData + DexOff.totalBuffer)).toNat
    let mR1 := (s.readU64 (mData + MktOff.realizedPool)).toNat
    let mR2 := (s'.readU64 (mData + MktOff.realizedPool)).toNat
    let mI1 := (s.readU64 (mData + MktOff.insurance)).toNat
    let mI2 := (s'.readU64 (mData + MktOff.insurance)).toNat
    let mF1 := (s.readU64 (mData + MktOff.insFronted)).toNat
    let mF2 := (s'.readU64 (mData + MktOff.insFronted)).toNat
    let mB1 := (s.readU64 (mData + MktOff.buffer)).toNat
    let mB2 := (s'.readU64 (mData + MktOff.buffer)).toNat
    let dust := mR1 - mR2
    let frontWriteOff := mF1 - mF2
    memEqOutside s'.mem s.mem (SweepDustFootprint dData mData) ∧ s'.stackSp = s.stackSp ∧
    dI2 + dR2 + dF2 + dB2 = dI1 + dR1 + dF1 + dB1 ∧
    mR2 + dust = mR1 ∧
    mF2 + frontWriteOff = mF1 ∧
    (s.readU64 (mData + MktOff.totalPosPnl) = 0 → mR2 = 0) ∧
    (s.readU64 (mData + MktOff.totalPosPnl) = 0 → s.readU8 (mData + MktOff.status) = STATUS_RESOLVED →
      mF2 = 0 ∧ frontWriteOff = mF1) ∧
    (s.readU8 (mData + MktOff.status) ≠ STATUS_RESOLVED →
      mF2 = mF1 ∧ frontWriteOff = 0 ∧ mI1 ≤ mI2 ∧ mB2 = mB1) ∧
    (s.readU64 (mData + MktOff.totalPosPnl) ≠ 0 → s' = s) ∧
    (readPubkey s (mData + MktOff.insuranceAuth) ≠ Pubkey.zero → mI1 ≤ mI2) ∧
    (readPubkey s (mData + MktOff.bufferAuth) ≠ Pubkey.zero → mB2 = mB1) ∧
    (mB2 < mB1 → s.readU8 (mData + MktOff.status) = STATUS_RESOLVED ∧
      readPubkey s (mData + MktOff.bufferAuth) = Pubkey.zero) ∧
    (SvmMktMaxFrontValid mData s → SvmMktMaxFrontValid mData s') ∧
    (SvmMktPotMutex mData s → SvmMktPotMutex mData s') ∧
    (SvmMktFrontCounterInv mData s → SvmMktFrontCounterInv mData s') := by
  have hNW_D := fun o hf' => (hd.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_MF := hNW_M MktOff.insFronted (by decide)
  have hNW_MB := hNW_M MktOff.buffer (by decide)
  -- Reusable orphan-buffer sweep tail (runs inside `status == STATUS_RESOLVED`)
  have hBufSweep : ∀ (hasInsAuth hasRewRec : Bool) (sA : SvmState),
      (do
        let hasBufAuth := !(← Program.pubkeyIsZero (mData + MktOff.bufferAuth))
        if !hasBufAuth then
          let orphanBuf ← loadU64 mData MktOff.buffer
          if orphanBuf > 0 then
            if hasRewRec then
              storeU64 mData MktOff.buffer 0
              Program.subU64At dData DexOff.totalBuffer orphanBuf
              Program.addU64At mData MktOff.rewardAccrued orphanBuf
              Program.addU64At dData DexOff.totalRewards orphanBuf
            else if hasInsAuth then
              storeU64 mData MktOff.buffer 0
              Program.subU64At dData DexOff.totalBuffer orphanBuf
              Program.addU64At mData MktOff.insurance orphanBuf
              Program.addU64At dData DexOff.totalInsurance orphanBuf) sA = .ok () s' →
      memEqOutside s'.mem sA.mem (SweepDustFootprint dData mData) ∧ s'.stackSp = sA.stackSp ∧
      (s'.readU64 (dData + DexOff.totalInsurance)).toNat + (s'.readU64 (dData + DexOff.totalResidual)).toNat +
        (s'.readU64 (dData + DexOff.totalRewards)).toNat + (s'.readU64 (dData + DexOff.totalBuffer)).toNat =
      (sA.readU64 (dData + DexOff.totalInsurance)).toNat + (sA.readU64 (dData + DexOff.totalResidual)).toNat +
        (sA.readU64 (dData + DexOff.totalRewards)).toNat + (sA.readU64 (dData + DexOff.totalBuffer)).toNat ∧
      s'.readU64 (mData + MktOff.realizedPool) = sA.readU64 (mData + MktOff.realizedPool) ∧
      (sA.readU64 (mData + MktOff.insurance)).toNat ≤ (s'.readU64 (mData + MktOff.insurance)).toNat ∧
      s'.readU64 (mData + MktOff.insFronted) = sA.readU64 (mData + MktOff.insFronted) ∧
      s'.readU16 (mData + MktOff.maxFrontBps) = sA.readU16 (mData + MktOff.maxFrontBps) ∧
      (readPubkey sA (mData + MktOff.bufferAuth) ≠ Pubkey.zero →
        s'.readU64 (mData + MktOff.buffer) = sA.readU64 (mData + MktOff.buffer)) ∧
      ((s'.readU64 (mData + MktOff.buffer)).toNat < (sA.readU64 (mData + MktOff.buffer)).toNat →
        readPubkey sA (mData + MktOff.bufferAuth) = Pubkey.zero) := by
    intro hasInsAuth hasRewRec sA hB
    rcases bind_pureM_ok (pureM_prog_pubkeyIsZero _) hB with ⟨bufZ, hBufZ, hB⟩
    have hBufZEq : bufZ = decide (readPubkey sA (mData + MktOff.bufferAuth) = Pubkey.zero) :=
      ((prog_pubkeyIsZero_ok_iff _ _ _ _).mp hBufZ).1
    by_cases hCond : (!(!bufZ)) = true
    · simp only [hCond, ↓reduceIte] at hB
      have hBufZTrue : readPubkey sA (mData + MktOff.bufferAuth) = Pubkey.zero := by
        rw [Bool.not_not, hBufZEq] at hCond
        exact of_decide_eq_true hCond
      have hB := bind_loadU64_ok hB
      by_cases hPos : sA.readU64 (mData + MktOff.buffer) > 0
      · simp only [hPos, ↓reduceIte] at hB
        rcases ite_sol_cases hB with hToRew | hNotRew
        · rw [bind_ok_iff] at hToRew; rcases hToRew with ⟨_, sa, hSt0, hB2⟩
          rw [storeU64_ok_iff] at hSt0; subst sa
          rw [bind_ok_iff] at hB2; rcases hB2 with ⟨_, sb, hSubB, hAddF⟩
          have ⟨hMS, hSpS, hRS⟩ := subU64At_step hd (by decide) hSubB
          have ⟨hMA, hSpA, _, hRA⟩ := pair_add_step hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hAddF
          have hM2Out : memEqOutside s'.mem sA.mem (fun x =>
              inSpan (mData + MktOff.buffer) 8 x ∨ inSpan (dData + DexOff.totalBuffer) 8 x ∨
              inSpan (mData + MktOff.rewardAccrued) 8 x ∨ inSpan (dData + DexOff.totalRewards) 8 x) := fun x hx => by
            rw [hMA x (by rintro (h | h); exact hx (Or.inr (Or.inr (Or.inl h))); exact hx (Or.inr (Or.inr (Or.inr h)))),
                hMS x (fun h => hx (Or.inr (Or.inl h))),
                mem_writeU64_outside_span sA _ x _ hNW_MB (fun h => hx (Or.inl h))]
          have hB1 : (sA.writeU64 (mData + MktOff.buffer) 0).readU64 (dData + DexOff.totalBuffer) = sA.readU64 (dData + DexOff.totalBuffer) :=
            readU64_eq_of_memEqRange (hNW_D DexOff.totalBuffer (by decide)) fun x hx =>
              mem_writeU64_outside_span sA _ x _ hNW_MB (spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx)
          have hF1 : sb.readU64 (dData + DexOff.totalRewards) = sA.readU64 (dData + DexOff.totalRewards) :=
            readU64_eq_of_memEqRange (hNW_D DexOff.totalRewards (by decide)) fun x hx => by
              rw [hMS x (spanValid_field_disj hd (by decide) (by decide) (by decide) hx),
                  mem_writeU64_outside_span sA _ x _ hNW_MB (spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx)]
          have hB' : s'.readU64 (dData + DexOff.totalBuffer) = sb.readU64 (dData + DexOff.totalBuffer) :=
            readU64_eq_of_memEqRange (hNW_D DexOff.totalBuffer (by decide)) fun x hx => hMA x (by rintro (h | h); exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h; exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h)
          have hDUnch : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat →
              ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalBuffer, size := 8 } = true →
              ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalRewards, size := 8 } = true →
              s'.readU64 (dData + o) = sA.readU64 (dData + o) := fun o hf' d1 d2 =>
            readU64_eq_of_memEqRange (hNW_D o hf') fun x hx => hM2Out x (by
              rintro (h | h | h | h)
              · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
              · exact spanValid_field_disj hd hf' (by decide) d1 hx h
              · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
              · exact spanValid_field_disj hd hf' (by decide) d2 hx h)
          have hMUnch : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
              ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.buffer, size := 8 } = true →
              ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true →
              s'.readU64 (mData + o) = sA.readU64 (mData + o) := fun o hf' d1 d2 =>
            readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => hM2Out x (by
              rintro (h | h | h | h)
              · exact spanValid_field_disj hm hf' (by decide) d1 hx h
              · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
              · exact spanValid_field_disj hm hf' (by decide) d2 hx h
              · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h)
          have hMax' : s'.readU16 (mData + MktOff.maxFrontBps) = sA.readU16 (mData + MktOff.maxFrontBps) :=
            DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hM2Out fun x hx hr => by
              rcases hr with h | h | h | h
              · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
              · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
              · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
              · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
          rw [hB1] at hRS; rw [hF1] at hRA
          refine ⟨fun x hx => hM2Out x (by rintro (h | h | h | h)
                                           · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
                                           · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                                           · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
                                           · exact hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
            hSpA.trans hSpS,
            by rw [hDUnch DexOff.totalInsurance (by decide) (by decide) (by decide),
                   hDUnch DexOff.totalResidual (by decide) (by decide) (by decide), hB']; omega,
            hMUnch MktOff.realizedPool (by decide) (by decide) (by decide),
            by rw [hMUnch MktOff.insurance (by decide) (by decide) (by decide)]; exact Nat.le_refl _,
            hMUnch MktOff.insFronted (by decide) (by decide) (by decide),
            hMax', fun hNZ => absurd hBufZTrue hNZ, fun _ => hBufZTrue⟩
        · rcases ite_sol_cases hNotRew with hToIns | hNoOp
          · rw [bind_ok_iff] at hToIns; rcases hToIns with ⟨_, sa, hSt0, hB2⟩
            rw [storeU64_ok_iff] at hSt0; subst sa
            rw [bind_ok_iff] at hB2; rcases hB2 with ⟨_, sb, hSubB, hAddI⟩
            have ⟨hMS, hSpS, hRS⟩ := subU64At_step hd (by decide) hSubB
            have ⟨hMA, hSpA, hMI, hDI⟩ := pair_add_step hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hAddI
            have hM2Out : memEqOutside s'.mem sA.mem (fun x =>
                inSpan (mData + MktOff.buffer) 8 x ∨ inSpan (dData + DexOff.totalBuffer) 8 x ∨
                inSpan (mData + MktOff.insurance) 8 x ∨ inSpan (dData + DexOff.totalInsurance) 8 x) := fun x hx => by
              rw [hMA x (by rintro (h | h); exact hx (Or.inr (Or.inr (Or.inl h))); exact hx (Or.inr (Or.inr (Or.inr h)))),
                  hMS x (fun h => hx (Or.inr (Or.inl h))),
                  mem_writeU64_outside_span sA _ x _ hNW_MB (fun h => hx (Or.inl h))]
            have hB1 : (sA.writeU64 (mData + MktOff.buffer) 0).readU64 (dData + DexOff.totalBuffer) = sA.readU64 (dData + DexOff.totalBuffer) :=
              readU64_eq_of_memEqRange (hNW_D DexOff.totalBuffer (by decide)) fun x hx =>
                mem_writeU64_outside_span sA _ x _ hNW_MB (spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx)
            have hI1M : sb.readU64 (mData + MktOff.insurance) = sA.readU64 (mData + MktOff.insurance) :=
              readU64_eq_of_memEqRange (hNW_M MktOff.insurance (by decide)) fun x hx => by
                rw [hMS x (spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx),
                    mem_writeU64_outside_span sA _ x _ hNW_MB (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)]
            have hI1D : sb.readU64 (dData + DexOff.totalInsurance) = sA.readU64 (dData + DexOff.totalInsurance) :=
              readU64_eq_of_memEqRange (hNW_D DexOff.totalInsurance (by decide)) fun x hx => by
                rw [hMS x (spanValid_field_disj hd (by decide) (by decide) (by decide) hx),
                    mem_writeU64_outside_span sA _ x _ hNW_MB (spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx)]
            have hB' : s'.readU64 (dData + DexOff.totalBuffer) = sb.readU64 (dData + DexOff.totalBuffer) :=
              readU64_eq_of_memEqRange (hNW_D DexOff.totalBuffer (by decide)) fun x hx => hMA x (by rintro (h | h); exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h; exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h)
            have hDUnch : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat →
                ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalBuffer, size := 8 } = true →
                ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalInsurance, size := 8 } = true →
                s'.readU64 (dData + o) = sA.readU64 (dData + o) := fun o hf' d1 d2 =>
              readU64_eq_of_memEqRange (hNW_D o hf') fun x hx => hM2Out x (by
                rintro (h | h | h | h)
                · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
                · exact spanValid_field_disj hd hf' (by decide) d1 hx h
                · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
                · exact spanValid_field_disj hd hf' (by decide) d2 hx h)
            have hMUnch : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
                ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.buffer, size := 8 } = true →
                ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insurance, size := 8 } = true →
                s'.readU64 (mData + o) = sA.readU64 (mData + o) := fun o hf' d1 d2 =>
              readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => hM2Out x (by
                rintro (h | h | h | h)
                · exact spanValid_field_disj hm hf' (by decide) d1 hx h
                · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
                · exact spanValid_field_disj hm hf' (by decide) d2 hx h
                · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h)
            have hMax' : s'.readU16 (mData + MktOff.maxFrontBps) = sA.readU16 (mData + MktOff.maxFrontBps) :=
              DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hM2Out fun x hx hr => by
                rcases hr with h | h | h | h
                · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
                · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
            rw [hB1] at hRS; rw [hI1M] at hMI; rw [hI1D] at hDI
            refine ⟨fun x hx => hM2Out x (by rintro (h | h | h | h)
                                             · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
                                             · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                                             · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
                                             · exact hx (Or.inr (Or.inr (Or.inl h)))),
              hSpA.trans hSpS,
              by rw [hDUnch DexOff.totalResidual (by decide) (by decide) (by decide),
                     hDUnch DexOff.totalRewards (by decide) (by decide) (by decide), hB']; omega,
              hMUnch MktOff.realizedPool (by decide) (by decide) (by decide),
              by omega,
              hMUnch MktOff.insFronted (by decide) (by decide) (by decide),
              hMax', fun hNZ => absurd hBufZTrue hNZ, fun _ => hBufZTrue⟩
          · rw [pure_ok_iff] at hNoOp; rcases hNoOp with ⟨_, hs'⟩; subst s'
            exact ⟨memEqOutside_refl _ _, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, fun _ => rfl, fun hLt => absurd hLt (Nat.lt_irrefl _)⟩
      · simp only [hPos, ↓reduceIte, pure_ok_iff] at hB; rcases hB with ⟨_, hs'⟩; subst s'
        exact ⟨memEqOutside_refl _ _, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, fun _ => rfl, fun hLt => absurd hLt (Nat.lt_irrefl _)⟩
    · simp only [hCond, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hB; rcases hB with ⟨_, hs'⟩; subst s'
      exact ⟨memEqOutside_refl _ _, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, fun _ => rfl, fun hLt => absurd hLt (Nat.lt_irrefl _)⟩
  -- Reusable join-point spec for the resolved `insFronted := 0` + orphan-insurance + orphan-buffer sweep
  have hOrphanJp : ∀ (hasInsAuth hasRewRec : Bool) (s1 : SvmState),
      (do
        if (← loadU8 mData MktOff.status) == STATUS_RESOLVED then
          storeU64 mData MktOff.insFronted 0
          if !hasInsAuth && hasRewRec then
            let orphanIns ← loadU64 mData MktOff.insurance
            if orphanIns > 0 then
              storeU64 mData MktOff.insurance 0
              Program.subU64At dData DexOff.totalInsurance orphanIns
              Program.addU64At mData MktOff.rewardAccrued orphanIns
              Program.addU64At dData DexOff.totalRewards orphanIns
          let hasBufAuth := !(← Program.pubkeyIsZero (mData + MktOff.bufferAuth))
          if !hasBufAuth then
            let orphanBuf ← loadU64 mData MktOff.buffer
            if orphanBuf > 0 then
              if hasRewRec then
                storeU64 mData MktOff.buffer 0
                Program.subU64At dData DexOff.totalBuffer orphanBuf
                Program.addU64At mData MktOff.rewardAccrued orphanBuf
                Program.addU64At dData DexOff.totalRewards orphanBuf
              else if hasInsAuth then
                storeU64 mData MktOff.buffer 0
                Program.subU64At dData DexOff.totalBuffer orphanBuf
                Program.addU64At mData MktOff.insurance orphanBuf
                Program.addU64At dData DexOff.totalInsurance orphanBuf) s1 = .ok () s' →
      memEqOutside s'.mem s1.mem (SweepDustFootprint dData mData) ∧ s'.stackSp = s1.stackSp ∧
      (s'.readU64 (dData + DexOff.totalInsurance)).toNat + (s'.readU64 (dData + DexOff.totalResidual)).toNat +
        (s'.readU64 (dData + DexOff.totalRewards)).toNat + (s'.readU64 (dData + DexOff.totalBuffer)).toNat =
      (s1.readU64 (dData + DexOff.totalInsurance)).toNat + (s1.readU64 (dData + DexOff.totalResidual)).toNat +
        (s1.readU64 (dData + DexOff.totalRewards)).toNat + (s1.readU64 (dData + DexOff.totalBuffer)).toNat ∧
      s'.readU64 (mData + MktOff.realizedPool) = s1.readU64 (mData + MktOff.realizedPool) ∧
      (hasInsAuth = true → (s1.readU64 (mData + MktOff.insurance)).toNat ≤ (s'.readU64 (mData + MktOff.insurance)).toNat) ∧
      (s1.readU8 (mData + MktOff.status) = STATUS_RESOLVED → s'.readU64 (mData + MktOff.insFronted) = 0) ∧
      (s1.readU8 (mData + MktOff.status) ≠ STATUS_RESOLVED → s' = s1) ∧
      s'.readU16 (mData + MktOff.maxFrontBps) = s1.readU16 (mData + MktOff.maxFrontBps) ∧
      (readPubkey s1 (mData + MktOff.bufferAuth) ≠ Pubkey.zero →
        s'.readU64 (mData + MktOff.buffer) = s1.readU64 (mData + MktOff.buffer)) ∧
      ((s'.readU64 (mData + MktOff.buffer)).toNat < (s1.readU64 (mData + MktOff.buffer)).toNat →
        s1.readU8 (mData + MktOff.status) = STATUS_RESOLVED ∧
        readPubkey s1 (mData + MktOff.bufferAuth) = Pubkey.zero) := by
    intro hasInsAuth hasRewRec s1 hO
    have hO := bind_loadU8_ok hO
    by_cases hRes : s1.readU8 (mData + MktOff.status) == STATUS_RESOLVED
    · have hResEq : s1.readU8 (mData + MktOff.status) = STATUS_RESOLVED := beq_iff_eq.mp hRes
      simp only [hRes, ↓reduceIte] at hO
      rw [bind_ok_iff] at hO; rcases hO with ⟨_, sF, hStF, hO⟩
      rw [storeU64_ok_iff] at hStF
      have hSF_D : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → sF.readU64 (dData + o) = s1.readU64 (dData + o) := fun o hf' => by
        rw [hStF]
        exact readU64_eq_of_memEqRange (hNW_D o hf') fun x hx =>
          mem_writeU64_outside_span s1 _ x 0 hNW_MF (spanValid_disj_other_acct hd hm hf' (by decide) hDM hx)
      have hSF_M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insFronted, size := 8 } = true →
          sF.readU64 (mData + o) = s1.readU64 (mData + o) := fun o hf' hdj => by
        rw [hStF]
        exact readU64_eq_of_memEqRange (hNW_M o hf') fun x hx =>
          mem_writeU64_outside_span s1 _ x 0 hNW_MF (spanValid_field_disj hm hf' (by decide) hdj hx)
      have hSF_F0 : sF.readU64 (mData + MktOff.insFronted) = 0 := by rw [hStF]; exact SvmState.readU64_writeU64_same s1 _ 0
      have hSF_Max : sF.readU16 (mData + MktOff.maxFrontBps) = s1.readU16 (mData + MktOff.maxFrontBps) := by
        rw [hStF]
        exact DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1
          (fun x hx => mem_writeU64_outside_span s1 _ x 0 hNW_MF hx)
          (fun x hx => spanValid_field_disj hm (by decide) (by decide) (by decide) hx)
      have hSF_BA : readPubkey sF (mData + MktOff.bufferAuth) = readPubkey s1 (mData + MktOff.bufferAuth) := by
        rw [hStF]
        exact DoStep.readPubkey_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.bufferAuth) (w := 32) (by decide) (by decide)).2.1
          (fun x hx => mem_writeU64_outside_span s1 _ x 0 hNW_MF hx)
          (fun x hx => spanValid_field_disj hm (by decide) (by decide) (by decide) hx)
      have hSF_Out : memEqOutside sF.mem s1.mem (SweepDustFootprint dData mData) := fun x hx => by
        rw [hStF]
        exact mem_writeU64_outside_span s1 _ x 0 hNW_MF (fun h => hx (Or.inl h))
      have hSF_Sp : sF.stackSp = s1.stackSp := by rw [hStF]; rfl
      -- Split optional orphan-insurance step `sF → sA`, then apply `hBufSweep` on `sA → s'`
      have hInsMid : ∃ sA,
          memEqOutside sA.mem sF.mem (SweepDustFootprint dData mData) ∧ sA.stackSp = sF.stackSp ∧
          (sA.readU64 (dData + DexOff.totalInsurance)).toNat + (sA.readU64 (dData + DexOff.totalResidual)).toNat +
            (sA.readU64 (dData + DexOff.totalRewards)).toNat + (sA.readU64 (dData + DexOff.totalBuffer)).toNat =
          (sF.readU64 (dData + DexOff.totalInsurance)).toNat + (sF.readU64 (dData + DexOff.totalResidual)).toNat +
            (sF.readU64 (dData + DexOff.totalRewards)).toNat + (sF.readU64 (dData + DexOff.totalBuffer)).toNat ∧
          sA.readU64 (mData + MktOff.realizedPool) = sF.readU64 (mData + MktOff.realizedPool) ∧
          (hasInsAuth = true → sA.readU64 (mData + MktOff.insurance) = sF.readU64 (mData + MktOff.insurance)) ∧
          sA.readU64 (mData + MktOff.insFronted) = 0 ∧
          sA.readU16 (mData + MktOff.maxFrontBps) = sF.readU16 (mData + MktOff.maxFrontBps) ∧
          sA.readU64 (mData + MktOff.buffer) = sF.readU64 (mData + MktOff.buffer) ∧
          readPubkey sA (mData + MktOff.bufferAuth) = readPubkey sF (mData + MktOff.bufferAuth) ∧
          (do
            let hasBufAuth := !(← Program.pubkeyIsZero (mData + MktOff.bufferAuth))
            if !hasBufAuth then
              let orphanBuf ← loadU64 mData MktOff.buffer
              if orphanBuf > 0 then
                if hasRewRec then
                  storeU64 mData MktOff.buffer 0
                  Program.subU64At dData DexOff.totalBuffer orphanBuf
                  Program.addU64At mData MktOff.rewardAccrued orphanBuf
                  Program.addU64At dData DexOff.totalRewards orphanBuf
                else if hasInsAuth then
                  storeU64 mData MktOff.buffer 0
                  Program.subU64At dData DexOff.totalBuffer orphanBuf
                  Program.addU64At mData MktOff.insurance orphanBuf
                  Program.addU64At dData DexOff.totalInsurance orphanBuf) sA = .ok () s' := by
        by_cases hCond : (!hasInsAuth && hasRewRec) = true
        · simp only [hCond, ↓reduceIte] at hO
          have hNoAuth : hasInsAuth = false := by
            have h1 := (Bool.and_eq_true _ _ |>.mp hCond).1
            cases hasInsAuth <;> simp at h1 ⊢
          have hO := bind_loadU64_ok hO
          by_cases hPos : sF.readU64 (mData + MktOff.insurance) > 0
          · simp only [hPos, ↓reduceIte] at hO
            rw [bind_ok_iff] at hO; rcases hO with ⟨_, sa, hSt0, hO2⟩
            rw [storeU64_ok_iff] at hSt0; subst sa
            rw [bind_ok_iff] at hO2; rcases hO2 with ⟨_, sb, hSubI, hO3⟩
            rw [bind_ok_iff] at hO3; rcases hO3 with ⟨_, sc, hAddMF, hO4⟩
            rw [bind_ok_iff] at hO4; rcases hO4 with ⟨_, sA, hAddDF, hTailB⟩
            have ⟨hMS, hSpS, hRS⟩ := subU64At_step hd (by decide) hSubI
            have ⟨hMA, hSpA, _, hRA⟩ := pair_add_step hm hd (by decide) (by decide) (spansDisjoint_symm hDM)
              ((bind_ok_iff _ _ () sb sA).mpr ⟨(), sc, hAddMF, hAddDF⟩)
            have hMI := hNW_M MktOff.insurance (by decide)
            have hM2Out : memEqOutside sA.mem sF.mem (fun x =>
                inSpan (mData + MktOff.insurance) 8 x ∨ inSpan (dData + DexOff.totalInsurance) 8 x ∨
                inSpan (mData + MktOff.rewardAccrued) 8 x ∨ inSpan (dData + DexOff.totalRewards) 8 x) := fun x hx => by
              rw [hMA x (by rintro (h | h); exact hx (Or.inr (Or.inr (Or.inl h))); exact hx (Or.inr (Or.inr (Or.inr h)))),
                  hMS x (fun h => hx (Or.inr (Or.inl h))),
                  mem_writeU64_outside_span sF _ x _ hMI (fun h => hx (Or.inl h))]
            have hI1 : (sF.writeU64 (mData + MktOff.insurance) 0).readU64 (dData + DexOff.totalInsurance) = sF.readU64 (dData + DexOff.totalInsurance) :=
              readU64_eq_of_memEqRange (hNW_D DexOff.totalInsurance (by decide)) fun x hx =>
                mem_writeU64_outside_span sF _ x _ hMI (spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx)
            have hF1 : sb.readU64 (dData + DexOff.totalRewards) = sF.readU64 (dData + DexOff.totalRewards) :=
              readU64_eq_of_memEqRange (hNW_D DexOff.totalRewards (by decide)) fun x hx => by
                rw [hMS x (spanValid_field_disj hd (by decide) (by decide) (by decide) hx),
                    mem_writeU64_outside_span sF _ x _ hMI (spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx)]
            have hI' : sA.readU64 (dData + DexOff.totalInsurance) = sb.readU64 (dData + DexOff.totalInsurance) :=
              readU64_eq_of_memEqRange (hNW_D DexOff.totalInsurance (by decide)) fun x hx => hMA x (by rintro (h | h); exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h; exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h)
            have hDUnch : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat →
                ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalInsurance, size := 8 } = true →
                ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalRewards, size := 8 } = true →
                sA.readU64 (dData + o) = sF.readU64 (dData + o) := fun o hf' d1 d2 =>
              readU64_eq_of_memEqRange (hNW_D o hf') fun x hx => hM2Out x (by
                rintro (h | h | h | h); exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
                exact spanValid_field_disj hd hf' (by decide) d1 hx h
                exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
                exact spanValid_field_disj hd hf' (by decide) d2 hx h)
            have hMUnch : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
                ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insurance, size := 8 } = true →
                ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true →
                sA.readU64 (mData + o) = sF.readU64 (mData + o) := fun o hf' d1 d2 =>
              readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => hM2Out x (by
                rintro (h | h | h | h); exact spanValid_field_disj hm hf' (by decide) d1 hx h
                exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
                exact spanValid_field_disj hm hf' (by decide) d2 hx h
                exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h)
            have hMaxA : sA.readU16 (mData + MktOff.maxFrontBps) = sF.readU16 (mData + MktOff.maxFrontBps) :=
              DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hM2Out fun x hx hr => by
                rcases hr with h | h | h | h; exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
                exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
            have hBAA : readPubkey sA (mData + MktOff.bufferAuth) = readPubkey sF (mData + MktOff.bufferAuth) :=
              DoStep.readPubkey_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.bufferAuth) (w := 32) (by decide) (by decide)).2.1 hM2Out fun x hx hr => by
                rcases hr with h | h | h | h; exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
                exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
            rw [hI1] at hRS; rw [hF1] at hRA
            exact ⟨sA,
              fun x hx => hM2Out x (by rintro (h | h | h | h)
                                       · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
                                       · exact hx (Or.inr (Or.inr (Or.inl h)))
                                       · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
                                       · exact hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
              hSpA.trans hSpS,
              by rw [hI', hDUnch DexOff.totalResidual (by decide) (by decide) (by decide),
                     hDUnch DexOff.totalBuffer (by decide) (by decide) (by decide)]; omega,
              hMUnch MktOff.realizedPool (by decide) (by decide) (by decide),
              fun hT => by rw [hNoAuth] at hT; exact Bool.noConfusion hT,
              (hMUnch MktOff.insFronted (by decide) (by decide) (by decide)).trans hSF_F0,
              hMaxA, hMUnch MktOff.buffer (by decide) (by decide) (by decide), hBAA, hTailB⟩
          · simp only [hPos, ↓reduceIte] at hO
            exact ⟨sF, memEqOutside_refl _ _, rfl, rfl, rfl,
              fun hT => Bool.noConfusion (hNoAuth.symm.trans hT),
              hSF_F0, rfl, rfl, rfl, hO⟩
        · simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hO
          exact ⟨sF, memEqOutside_refl _ _, rfl, rfl, rfl, fun _ => rfl, hSF_F0, rfl, rfl, rfl, hO⟩
      rcases hInsMid with ⟨sA, hAM, hASp, hABal, hAMR, hAIns, hAF0, hAMax, hABuf, hABA, hTailB⟩
      have ⟨hBM, hBSp, hBBal, hBMR, hBIns, hBF, hBMax, hBBufNZ, hBBufDrop⟩ := hBufSweep hasInsAuth hasRewRec sA hTailB
      have hBuf1 : sA.readU64 (mData + MktOff.buffer) = s1.readU64 (mData + MktOff.buffer) :=
        hABuf.trans (hSF_M MktOff.buffer (by decide) (by decide))
      have hBA1 : readPubkey sA (mData + MktOff.bufferAuth) = readPubkey s1 (mData + MktOff.bufferAuth) :=
        hABA.trans hSF_BA
      refine ⟨memEqOutside_trans hBM (memEqOutside_trans hAM hSF_Out), hBSp.trans (hASp.trans hSF_Sp),
        hBBal.trans (hABal.trans (by rw [hSF_D DexOff.totalInsurance (by decide), hSF_D DexOff.totalResidual (by decide),
                                         hSF_D DexOff.totalRewards (by decide), hSF_D DexOff.totalBuffer (by decide)])),
        hBMR.trans (hAMR.trans (hSF_M MktOff.realizedPool (by decide) (by decide))),
        fun hT => by rw [(hAIns hT).trans (hSF_M MktOff.insurance (by decide) (by decide))] at hBIns; exact hBIns,
        fun _ => hBF.trans hAF0,
        fun hne => absurd hResEq hne,
        hBMax.trans (hAMax.trans hSF_Max),
        fun hNZ => (hBBufNZ (by rw [hBA1]; exact hNZ)).trans hBuf1,
        fun hLt => ⟨hResEq, by rw [← hBA1]; exact hBBufDrop (by rw [hBuf1]; exact hLt)⟩⟩
    · simp only [hRes, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hO; rcases hO with ⟨_, hs'⟩; subst s'
      have hNotRes : s1.readU8 (mData + MktOff.status) ≠ STATUS_RESOLVED := fun h => hRes (beq_iff_eq.mpr h)
      exact ⟨memEqOutside_refl _ _, rfl, rfl, rfl, fun _ => Nat.le_refl _, fun h => absurd h hNotRes, fun _ => rfl,
        rfl, fun _ => rfl, fun hLt => absurd hLt (Nat.lt_irrefl _)⟩
  unfold Program.sweepResolvedDust at hok
  have hok := bind_loadU64_ok hok
  by_cases hP0 : s.readU64 (mData + MktOff.totalPosPnl) = 0
  · simp only [hP0, beq_self_eq_true, ↓reduceIte] at hok
    rcases bind_pureM_ok (pureM_prog_pubkeyIsZero _) hok with ⟨insZ, hInsZ, hok⟩
    rcases bind_pureM_ok (pureM_prog_pubkeyIsZero _) hok with ⟨rewZ, _, hok⟩
    have hInsZEq : insZ = decide (readPubkey s (mData + MktOff.insuranceAuth) = Pubkey.zero) :=
      ((prog_pubkeyIsZero_ok_iff _ _ _ _).mp hInsZ).1
    have hok := bind_loadU64_ok hok
    let hasInsAuth := !insZ
    let hasRewRec  := !rewZ
    have hAuthTrue : readPubkey s (mData + MktOff.insuranceAuth) ≠ Pubkey.zero → hasInsAuth = true := fun hNe => by
      dsimp only [hasInsAuth]; rw [hInsZEq, decide_eq_false hNe]; rfl
    -- Finish helper combining any dust-step `s → s1` with `hOrphanJp`
    have hCombine : ∀ (s1 : SvmState),
        memEqOutside s1.mem s.mem (SweepDustFootprint dData mData) → s1.stackSp = s.stackSp →
        (s1.readU64 (dData + DexOff.totalInsurance)).toNat + (s1.readU64 (dData + DexOff.totalResidual)).toNat +
          (s1.readU64 (dData + DexOff.totalRewards)).toNat + (s1.readU64 (dData + DexOff.totalBuffer)).toNat =
        (s.readU64 (dData + DexOff.totalInsurance)).toNat + (s.readU64 (dData + DexOff.totalResidual)).toNat +
          (s.readU64 (dData + DexOff.totalRewards)).toNat + (s.readU64 (dData + DexOff.totalBuffer)).toNat →
        s1.readU64 (mData + MktOff.realizedPool) = 0 →
        (s.readU64 (mData + MktOff.insurance)).toNat ≤ (s1.readU64 (mData + MktOff.insurance)).toNat →
        s1.readU64 (mData + MktOff.insFronted) = s.readU64 (mData + MktOff.insFronted) →
        s1.readU64 (mData + MktOff.buffer) = s.readU64 (mData + MktOff.buffer) →
        readPubkey s1 (mData + MktOff.bufferAuth) = readPubkey s (mData + MktOff.bufferAuth) →
        s1.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) →
        s1.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) →
        (do
          if (← loadU8 mData MktOff.status) == STATUS_RESOLVED then
            storeU64 mData MktOff.insFronted 0
            if !hasInsAuth && hasRewRec then
              let orphanIns ← loadU64 mData MktOff.insurance
              if orphanIns > 0 then
                storeU64 mData MktOff.insurance 0
                Program.subU64At dData DexOff.totalInsurance orphanIns
                Program.addU64At mData MktOff.rewardAccrued orphanIns
                Program.addU64At dData DexOff.totalRewards orphanIns
            let hasBufAuth := !(← Program.pubkeyIsZero (mData + MktOff.bufferAuth))
            if !hasBufAuth then
              let orphanBuf ← loadU64 mData MktOff.buffer
              if orphanBuf > 0 then
                if hasRewRec then
                  storeU64 mData MktOff.buffer 0
                  Program.subU64At dData DexOff.totalBuffer orphanBuf
                  Program.addU64At mData MktOff.rewardAccrued orphanBuf
                  Program.addU64At dData DexOff.totalRewards orphanBuf
                else if hasInsAuth then
                  storeU64 mData MktOff.buffer 0
                  Program.subU64At dData DexOff.totalBuffer orphanBuf
                  Program.addU64At mData MktOff.insurance orphanBuf
                  Program.addU64At dData DexOff.totalInsurance orphanBuf) s1 = .ok () s' →
        memEqOutside s'.mem s.mem (SweepDustFootprint dData mData) ∧ s'.stackSp = s.stackSp ∧
        (s'.readU64 (dData + DexOff.totalInsurance)).toNat + (s'.readU64 (dData + DexOff.totalResidual)).toNat +
          (s'.readU64 (dData + DexOff.totalRewards)).toNat + (s'.readU64 (dData + DexOff.totalBuffer)).toNat =
        (s.readU64 (dData + DexOff.totalInsurance)).toNat + (s.readU64 (dData + DexOff.totalResidual)).toNat +
          (s.readU64 (dData + DexOff.totalRewards)).toNat + (s.readU64 (dData + DexOff.totalBuffer)).toNat ∧
        (s'.readU64 (mData + MktOff.realizedPool)).toNat + ((s.readU64 (mData + MktOff.realizedPool)).toNat - (s'.readU64 (mData + MktOff.realizedPool)).toNat) =
          (s.readU64 (mData + MktOff.realizedPool)).toNat ∧
        (s'.readU64 (mData + MktOff.insFronted)).toNat + ((s.readU64 (mData + MktOff.insFronted)).toNat - (s'.readU64 (mData + MktOff.insFronted)).toNat) =
          (s.readU64 (mData + MktOff.insFronted)).toNat ∧
        (s.readU64 (mData + MktOff.totalPosPnl) = 0 → (s'.readU64 (mData + MktOff.realizedPool)).toNat = 0) ∧
        (s.readU64 (mData + MktOff.totalPosPnl) = 0 → s.readU8 (mData + MktOff.status) = STATUS_RESOLVED →
          (s'.readU64 (mData + MktOff.insFronted)).toNat = 0 ∧
          (s.readU64 (mData + MktOff.insFronted)).toNat - (s'.readU64 (mData + MktOff.insFronted)).toNat =
            (s.readU64 (mData + MktOff.insFronted)).toNat) ∧
        (s.readU8 (mData + MktOff.status) ≠ STATUS_RESOLVED →
          (s'.readU64 (mData + MktOff.insFronted)).toNat = (s.readU64 (mData + MktOff.insFronted)).toNat ∧
          (s.readU64 (mData + MktOff.insFronted)).toNat - (s'.readU64 (mData + MktOff.insFronted)).toNat = 0 ∧
          (s.readU64 (mData + MktOff.insurance)).toNat ≤ (s'.readU64 (mData + MktOff.insurance)).toNat ∧
          (s'.readU64 (mData + MktOff.buffer)).toNat = (s.readU64 (mData + MktOff.buffer)).toNat) ∧
        (s.readU64 (mData + MktOff.totalPosPnl) ≠ 0 → s' = s) ∧
        (readPubkey s (mData + MktOff.insuranceAuth) ≠ Pubkey.zero →
          (s.readU64 (mData + MktOff.insurance)).toNat ≤ (s'.readU64 (mData + MktOff.insurance)).toNat) ∧
        (readPubkey s (mData + MktOff.bufferAuth) ≠ Pubkey.zero →
          (s'.readU64 (mData + MktOff.buffer)).toNat = (s.readU64 (mData + MktOff.buffer)).toNat) ∧
        ((s'.readU64 (mData + MktOff.buffer)).toNat < (s.readU64 (mData + MktOff.buffer)).toNat →
          s.readU8 (mData + MktOff.status) = STATUS_RESOLVED ∧
          readPubkey s (mData + MktOff.bufferAuth) = Pubkey.zero) ∧
        (SvmMktMaxFrontValid mData s → SvmMktMaxFrontValid mData s') ∧
        (SvmMktPotMutex mData s → SvmMktPotMutex mData s') ∧
        (SvmMktFrontCounterInv mData s → SvmMktFrontCounterInv mData s') :=
      fun s1 hM1 hSp1 hBal1 hMR1 hIns1 hF1 hBuf1 hBA1 hSt1 hMax1 hTail => by
      have ⟨hM2, hSp2, hBal2, hMR2, hAuth2, hRes2, hNotRes2, hMax2, hBufNZ2, hBufDrop2⟩ :=
        hOrphanJp hasInsAuth hasRewRec s1 hTail
      have hMAll : memEqOutside s'.mem s.mem (SweepDustFootprint dData mData) := memEqOutside_trans hM2 hM1
      have hFLe : (s'.readU64 (mData + MktOff.insFronted)).toNat ≤ (s.readU64 (mData + MktOff.insFronted)).toNat := by
        by_cases hR : s.readU8 (mData + MktOff.status) = STATUS_RESOLVED
        · rw [hRes2 (hSt1.trans hR)]; exact Nat.zero_le _
        · rw [hNotRes2 (by rw [hSt1]; exact hR), hF1]; exact Nat.le_refl _
      have hStEqAll : s'.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) := by
        have hInSt : inSpan (mData + MktOff.status) 1 (mData + MktOff.status) :=
          ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
        exact hMAll _ (by rintro (h | h | h | h | h | h | h | h | h)
                          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h
                          · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInSt h
                          · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInSt h
                          · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInSt h
                          · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInSt h
                          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h
                          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h
                          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h
                          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h)
      have hCREqAll : s'.readU64 (mData + MktOff.cumRepaid) = s.readU64 (mData + MktOff.cumRepaid) :=
        readU64_eq_of_memEqRange (hNW_M MktOff.cumRepaid (by decide)) fun x hx => hMAll x (by
          rintro (h | h | h | h | h | h | h | h | h)
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
          · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
          · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
          · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h)
      have hCFEqAll : s'.readU64 (mData + MktOff.cumFronted) = s.readU64 (mData + MktOff.cumFronted) :=
        readU64_eq_of_memEqRange (hNW_M MktOff.cumFronted (by decide)) fun x hx => hMAll x (by
          rintro (h | h | h | h | h | h | h | h | h)
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
          · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
          · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
          · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h)
      have hFCntPres : SvmMktFrontCounterInv mData s → SvmMktFrontCounterInv mData s' := fun hFC hAct => by
        have hAct1 : s.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∨ s.readU8 (mData + MktOff.status) = STATUS_WINDDOWN := by
          rw [← hStEqAll]; exact hAct
        have hNotRes : s1.readU8 (mData + MktOff.status) ≠ STATUS_RESOLVED := by
          rw [hSt1]; rcases hAct1 with hA | hW
          · rw [hA]; decide
          · rw [hW]; decide
        have hF' : s'.readU64 (mData + MktOff.insFronted) = s.readU64 (mData + MktOff.insFronted) := by
          rw [hNotRes2 hNotRes, hF1]
        rw [hF', hCREqAll, hCFEqAll]; exact hFC hAct1
      refine ⟨hMAll, hSp2.trans hSp1, hBal2.trans hBal1, ?_, by omega, ?_, ?_, ?_,
        fun hne => absurd hP0 hne, ?_, ?_, ?_,
        svmMktMaxFrontValid_of_le (hMax2.trans hMax1) hFLe,
        fun _ => Or.inl (hMR2.trans hMR1),
        hFCntPres⟩
      · rw [hMR2, hMR1]; have : (0 : UInt64).toNat = 0 := rfl; omega
      · intro _; rw [hMR2, hMR1]; rfl
      · intro _ hR; rw [hRes2 (hSt1.trans hR)]; have : (0 : UInt64).toNat = 0 := rfl; omega
      · intro hNR; rw [hNotRes2 (by rw [hSt1]; exact hNR), hF1, hBuf1]; exact ⟨rfl, by omega, hIns1, rfl⟩
      · intro hNZ; exact Nat.le_trans hIns1 (hAuth2 (hAuthTrue hNZ))
      · intro hNZ; rw [hBufNZ2 (by rw [hBA1]; exact hNZ), hBuf1]
      · intro hLt; have ⟨hR, hZ⟩ := hBufDrop2 (by rw [hBuf1]; exact hLt)
        exact ⟨hSt1.symm.trans hR, hBA1.symm.trans hZ⟩
    by_cases hDpos : s.readU64 (mData + MktOff.realizedPool) > 0
    · simp only [hDpos, ↓reduceIte] at hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, sa, hSt0, hok⟩
      rw [storeU64_ok_iff] at hSt0; subst sa
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, sb, hSubR, hDest⟩
      have ⟨hMS, hSpS, hRS⟩ := subU64At_step hd (by decide) hSubR
      have hMR := hNW_M MktOff.realizedPool (by decide)
      have hSbOut : memEqOutside sb.mem s.mem (fun x => inSpan (mData + MktOff.realizedPool) 8 x ∨ inSpan (dData + DexOff.totalResidual) 8 x) :=
        fun x hx => by rw [hMS x (fun h => hx (Or.inr h)), mem_writeU64_outside_span s _ x _ hMR (fun h => hx (Or.inl h))]
      have hR0 : (s.writeU64 (mData + MktOff.realizedPool) 0).readU64 (dData + DexOff.totalResidual) = s.readU64 (dData + DexOff.totalResidual) :=
        readU64_eq_of_memEqRange (hNW_D DexOff.totalResidual (by decide)) fun x hx =>
          mem_writeU64_outside_span s _ x _ hMR (spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx)
      rw [hR0] at hRS
      have hSbMR : sb.readU64 (mData + MktOff.realizedPool) = 0 := by
        rw [readU64_eq_of_memEqRange hMR fun x hx => hMS x (spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx),
            SvmState.readU64_writeU64_same]
      have hSbD := fun o hf' hdj => readU64_eq_of_memEqRange (hNW_D o hf') fun x hx => hSbOut x (by rintro (h | h); exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h; exact spanValid_field_disj hd hf' (by decide) hdj hx h)
      have hSbM := fun o hf' hdj => readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => hSbOut x (by rintro (h | h); exact spanValid_field_disj hm hf' (by decide) hdj hx h; exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h)
      have hInSt : inSpan (mData + MktOff.status) 1 (mData + MktOff.status) :=
        ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
      have hSbSt : sb.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) :=
        hSbOut _ (by rintro (h | h); exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h; exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInSt h)
      have hSbMax : sb.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) :=
        DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hSbOut fun x hx hr => by
          rcases hr with h | h; exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h; exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
      have hSbBA : readPubkey sb (mData + MktOff.bufferAuth) = readPubkey s (mData + MktOff.bufferAuth) :=
        DoStep.readPubkey_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.bufferAuth) (w := 32) (by decide) (by decide)).2.1 hSbOut fun x hx hr => by
          rcases hr with h | h; exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h; exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
      -- Split `if hasInsAuth / else if hasRewRec / else` dust-credit step `sb → s1`, then call `hCombine`
      have hDustStep : ∃ s1,
          memEqOutside s1.mem s.mem (SweepDustFootprint dData mData) ∧ s1.stackSp = s.stackSp ∧
          (s1.readU64 (dData + DexOff.totalInsurance)).toNat + (s1.readU64 (dData + DexOff.totalResidual)).toNat +
            (s1.readU64 (dData + DexOff.totalRewards)).toNat + (s1.readU64 (dData + DexOff.totalBuffer)).toNat =
          (s.readU64 (dData + DexOff.totalInsurance)).toNat + (s.readU64 (dData + DexOff.totalResidual)).toNat +
            (s.readU64 (dData + DexOff.totalRewards)).toNat + (s.readU64 (dData + DexOff.totalBuffer)).toNat ∧
          s1.readU64 (mData + MktOff.realizedPool) = 0 ∧
          (s.readU64 (mData + MktOff.insurance)).toNat ≤ (s1.readU64 (mData + MktOff.insurance)).toNat ∧
          s1.readU64 (mData + MktOff.insFronted) = s.readU64 (mData + MktOff.insFronted) ∧
          s1.readU64 (mData + MktOff.buffer) = s.readU64 (mData + MktOff.buffer) ∧
          readPubkey s1 (mData + MktOff.bufferAuth) = readPubkey s (mData + MktOff.bufferAuth) ∧
          s1.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) ∧
          s1.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) ∧
          (do
            if (← loadU8 mData MktOff.status) == STATUS_RESOLVED then
              storeU64 mData MktOff.insFronted 0
              if !hasInsAuth && hasRewRec then
                let orphanIns ← loadU64 mData MktOff.insurance
                if orphanIns > 0 then
                  storeU64 mData MktOff.insurance 0
                  Program.subU64At dData DexOff.totalInsurance orphanIns
                  Program.addU64At mData MktOff.rewardAccrued orphanIns
                  Program.addU64At dData DexOff.totalRewards orphanIns
              let hasBufAuth := !(← Program.pubkeyIsZero (mData + MktOff.bufferAuth))
              if !hasBufAuth then
                let orphanBuf ← loadU64 mData MktOff.buffer
                if orphanBuf > 0 then
                  if hasRewRec then
                    storeU64 mData MktOff.buffer 0
                    Program.subU64At dData DexOff.totalBuffer orphanBuf
                    Program.addU64At mData MktOff.rewardAccrued orphanBuf
                    Program.addU64At dData DexOff.totalRewards orphanBuf
                  else if hasInsAuth then
                    storeU64 mData MktOff.buffer 0
                    Program.subU64At dData DexOff.totalBuffer orphanBuf
                    Program.addU64At mData MktOff.insurance orphanBuf
                    Program.addU64At dData DexOff.totalInsurance orphanBuf) s1 = .ok () s' := by
        have hRouteIns : ∀ (hRI : (do
            Program.addU64At mData MktOff.insurance (s.readU64 (mData + MktOff.realizedPool))
            Program.addU64At dData DexOff.totalInsurance (s.readU64 (mData + MktOff.realizedPool))
            if (← loadU8 mData MktOff.status) == STATUS_RESOLVED then
              storeU64 mData MktOff.insFronted 0
              if !hasInsAuth && hasRewRec then
                let orphanIns ← loadU64 mData MktOff.insurance
                if orphanIns > 0 then
                  storeU64 mData MktOff.insurance 0
                  Program.subU64At dData DexOff.totalInsurance orphanIns
                  Program.addU64At mData MktOff.rewardAccrued orphanIns
                  Program.addU64At dData DexOff.totalRewards orphanIns
              let hasBufAuth := !(← Program.pubkeyIsZero (mData + MktOff.bufferAuth))
              if !hasBufAuth then
                let orphanBuf ← loadU64 mData MktOff.buffer
                if orphanBuf > 0 then
                  if hasRewRec then
                    storeU64 mData MktOff.buffer 0
                    Program.subU64At dData DexOff.totalBuffer orphanBuf
                    Program.addU64At mData MktOff.rewardAccrued orphanBuf
                    Program.addU64At dData DexOff.totalRewards orphanBuf
                  else if hasInsAuth then
                    storeU64 mData MktOff.buffer 0
                    Program.subU64At dData DexOff.totalBuffer orphanBuf
                    Program.addU64At mData MktOff.insurance orphanBuf
                    Program.addU64At dData DexOff.totalInsurance orphanBuf) sb = .ok () s'),
            ∃ s1, memEqOutside s1.mem s.mem (SweepDustFootprint dData mData) ∧ s1.stackSp = s.stackSp ∧
              (s1.readU64 (dData + DexOff.totalInsurance)).toNat + (s1.readU64 (dData + DexOff.totalResidual)).toNat +
                (s1.readU64 (dData + DexOff.totalRewards)).toNat + (s1.readU64 (dData + DexOff.totalBuffer)).toNat =
              (s.readU64 (dData + DexOff.totalInsurance)).toNat + (s.readU64 (dData + DexOff.totalResidual)).toNat +
                (s.readU64 (dData + DexOff.totalRewards)).toNat + (s.readU64 (dData + DexOff.totalBuffer)).toNat ∧
              s1.readU64 (mData + MktOff.realizedPool) = 0 ∧
              (s.readU64 (mData + MktOff.insurance)).toNat ≤ (s1.readU64 (mData + MktOff.insurance)).toNat ∧
              s1.readU64 (mData + MktOff.insFronted) = s.readU64 (mData + MktOff.insFronted) ∧
              s1.readU64 (mData + MktOff.buffer) = s.readU64 (mData + MktOff.buffer) ∧
              readPubkey s1 (mData + MktOff.bufferAuth) = readPubkey s (mData + MktOff.bufferAuth) ∧
              s1.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) ∧
              s1.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) ∧
              (do
                if (← loadU8 mData MktOff.status) == STATUS_RESOLVED then
                  storeU64 mData MktOff.insFronted 0
                  if !hasInsAuth && hasRewRec then
                    let orphanIns ← loadU64 mData MktOff.insurance
                    if orphanIns > 0 then
                      storeU64 mData MktOff.insurance 0
                      Program.subU64At dData DexOff.totalInsurance orphanIns
                      Program.addU64At mData MktOff.rewardAccrued orphanIns
                      Program.addU64At dData DexOff.totalRewards orphanIns
                  let hasBufAuth := !(← Program.pubkeyIsZero (mData + MktOff.bufferAuth))
                  if !hasBufAuth then
                    let orphanBuf ← loadU64 mData MktOff.buffer
                    if orphanBuf > 0 then
                      if hasRewRec then
                        storeU64 mData MktOff.buffer 0
                        Program.subU64At dData DexOff.totalBuffer orphanBuf
                        Program.addU64At mData MktOff.rewardAccrued orphanBuf
                        Program.addU64At dData DexOff.totalRewards orphanBuf
                      else if hasInsAuth then
                        storeU64 mData MktOff.buffer 0
                        Program.subU64At dData DexOff.totalBuffer orphanBuf
                        Program.addU64At mData MktOff.insurance orphanBuf
                        Program.addU64At dData DexOff.totalInsurance orphanBuf) s1 = .ok () s' := fun hRI => by
          rw [bind_ok_iff] at hRI; rcases hRI with ⟨_, sc, h1, hRI2⟩
          rw [bind_ok_iff] at hRI2; rcases hRI2 with ⟨_, s1, h2, hTail⟩
          have ⟨hMA, hSpA, hMI, hDI⟩ := pair_add_step hm hd (by decide) (by decide) (spansDisjoint_symm hDM)
            ((bind_ok_iff _ _ () sb s1).mpr ⟨(), sc, h1, h2⟩)
          rw [hSbM MktOff.insurance (by decide) (by decide)] at hMI
          rw [hSbD DexOff.totalInsurance (by decide) (by decide)] at hDI
          have h1D := fun o hf' hdj => readU64_eq_of_memEqRange (hNW_D o hf') fun x hx => hMA x (by rintro (h | h); exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h; exact spanValid_field_disj hd hf' (by decide) hdj hx h)
          have h1M := fun o hf' hdj => readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => hMA x (by rintro (h | h); exact spanValid_field_disj hm hf' (by decide) hdj hx h; exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h)
          have h1St : s1.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) := by
            rw [show s1.readU8 (mData + MktOff.status) = sb.readU8 (mData + MktOff.status) from
                  hMA _ (by rintro (h | h); exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h; exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInSt h), hSbSt]
          have h1Max : s1.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) := by
            rw [DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hMA (fun x hx hr => by
                  rcases hr with h | h; exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h; exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h), hSbMax]
          have h1BA : readPubkey s1 (mData + MktOff.bufferAuth) = readPubkey s (mData + MktOff.bufferAuth) := by
            rw [DoStep.readPubkey_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.bufferAuth) (w := 32) (by decide) (by decide)).2.1 hMA (fun x hx hr => by
                  rcases hr with h | h; exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h; exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h), hSbBA]
          exact ⟨s1,
            fun x hx => by rw [hMA x (by rintro (h | h); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))); exact hx (Or.inr (Or.inr (Or.inl h)))),
                               hSbOut x (by rintro (h | h); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))); exact hx (Or.inr (Or.inl h)))],
            hSpA.trans hSpS,
            by rw [h1D DexOff.totalResidual (by decide) (by decide),
                   h1D DexOff.totalRewards (by decide) (by decide), hSbD DexOff.totalRewards (by decide) (by decide),
                   h1D DexOff.totalBuffer (by decide) (by decide), hSbD DexOff.totalBuffer (by decide) (by decide)]; omega,
            (h1M MktOff.realizedPool (by decide) (by decide)).trans hSbMR, by omega,
            (h1M MktOff.insFronted (by decide) (by decide)).trans (hSbM MktOff.insFronted (by decide) (by decide)),
            (h1M MktOff.buffer (by decide) (by decide)).trans (hSbM MktOff.buffer (by decide) (by decide)),
            h1BA, h1St, h1Max, hTail⟩
        rcases ite_sol_cases hDest with hDestIns | hDestNoIns
        · exact hRouteIns hDestIns
        · rcases ite_sol_cases hDestNoIns with hDest | hDestElse
          · rw [bind_ok_iff] at hDest; rcases hDest with ⟨_, sc, h1, hDest2⟩
            rw [bind_ok_iff] at hDest2; rcases hDest2 with ⟨_, s1, h2, hTail⟩
            have ⟨hMA, hSpA, _, hDF⟩ := pair_add_step hm hd (by decide) (by decide) (spansDisjoint_symm hDM)
              ((bind_ok_iff _ _ () sb s1).mpr ⟨(), sc, h1, h2⟩)
            rw [hSbD DexOff.totalRewards (by decide) (by decide)] at hDF
            have h1D := fun o hf' hdj => readU64_eq_of_memEqRange (hNW_D o hf') fun x hx => hMA x (by rintro (h | h); exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h; exact spanValid_field_disj hd hf' (by decide) hdj hx h)
            have h1M := fun o hf' hdj => readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => hMA x (by rintro (h | h); exact spanValid_field_disj hm hf' (by decide) hdj hx h; exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h)
            have h1St : s1.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) := by
              rw [show s1.readU8 (mData + MktOff.status) = sb.readU8 (mData + MktOff.status) from
                    hMA _ (by rintro (h | h); exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h; exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInSt h), hSbSt]
            have h1Max : s1.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) := by
              rw [DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hMA (fun x hx hr => by
                    rcases hr with h | h; exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h; exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h), hSbMax]
            have h1BA : readPubkey s1 (mData + MktOff.bufferAuth) = readPubkey s (mData + MktOff.bufferAuth) := by
              rw [DoStep.readPubkey_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.bufferAuth) (w := 32) (by decide) (by decide)).2.1 hMA (fun x hx hr => by
                    rcases hr with h | h; exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h; exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h), hSbBA]
            exact ⟨s1,
              fun x hx => by rw [hMA x (by rintro (h | h); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))); exact hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
                                 hSbOut x (by rintro (h | h); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))); exact hx (Or.inr (Or.inl h)))],
              hSpA.trans hSpS,
              by rw [h1D DexOff.totalResidual (by decide) (by decide),
                     h1D DexOff.totalInsurance (by decide) (by decide), hSbD DexOff.totalInsurance (by decide) (by decide),
                     h1D DexOff.totalBuffer (by decide) (by decide), hSbD DexOff.totalBuffer (by decide) (by decide)]; omega,
              (h1M MktOff.realizedPool (by decide) (by decide)).trans hSbMR,
              by rw [(h1M MktOff.insurance (by decide) (by decide)).trans (hSbM MktOff.insurance (by decide) (by decide))]; exact Nat.le_refl _,
              (h1M MktOff.insFronted (by decide) (by decide)).trans (hSbM MktOff.insFronted (by decide) (by decide)),
              (h1M MktOff.buffer (by decide) (by decide)).trans (hSbM MktOff.buffer (by decide) (by decide)),
              h1BA, h1St, h1Max, hTail⟩
          · exact hRouteIns hDestElse
      rcases hDustStep with ⟨s1, hM1, hSp1, hBal1, hMR1, hIns1, hF1, hBuf1, hBA1, hSt1, hMax1, hTail⟩
      exact hCombine s1 hM1 hSp1 hBal1 hMR1 hIns1 hF1 hBuf1 hBA1 hSt1 hMax1 hTail
    · simp only [hDpos, ↓reduceIte] at hok
      have hR0 : s.readU64 (mData + MktOff.realizedPool) = 0 := UInt64.toNat_inj.mp (by
        have : ¬ 0 < (s.readU64 (mData + MktOff.realizedPool)).toNat := fun h => hDpos (UInt64.lt_iff_toNat_lt.mpr h)
        have : (0 : UInt64).toNat = 0 := rfl; omega)
      exact hCombine s (memEqOutside_refl _ _) rfl rfl hR0 (Nat.le_refl _) rfl rfl rfl rfl rfl hok
  · have hP0f : (s.readU64 (mData + MktOff.totalPosPnl) == 0) = false := beq_false_of_ne hP0
    simp only [hP0f, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
    exact ⟨memEqOutside_refl _ _, rfl, rfl, by omega, by omega,
      fun h => absurd h hP0, fun h _ => absurd h hP0, fun _ => ⟨rfl, by omega, Nat.le_refl _, rfl⟩,
      fun _ => rfl, fun _ => Nat.le_refl _, fun _ => rfl, fun hLt => absurd hLt (Nat.lt_irrefl _), id, id, id⟩

end Percolator.Verify.KernelSpecs
