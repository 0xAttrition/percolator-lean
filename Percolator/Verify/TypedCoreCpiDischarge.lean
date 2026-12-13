import Percolator.Core.Dispatch
import Percolator.Verify.TypedInsWithdrawPayment
import Percolator.Verify.TypedVaultWithdrawFinal
import Percolator.Verify.TypedVaultSpecs
import Percolator.Verify.TypedChainComposition
import LeanSVM.Verify.CpiCommitted
import LeanSVM.Verify.CpiStaging
import LeanSVM.Verify.SplTransport
import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.ConstructiveAuto

/-!
# End-to-End Core CPI Discharge (#101)

Part 1 constructively discharges #82-A Insurance/Buffer pool withdraw CPIs (Ref #101):
`CalleeOk` and `PayContract` against compiled `Percolator.Core.dispatch`
(`VaultOps.handleWithdrawInsurance` and `VaultOps.handleWithdrawBuffer`) under
`calleeLinkedProgramCpiHandler` and `defaultCpiHandler` SPL Token `TransferChecked`, composing with
`TypedInsWithdrawPayment` to obtain end-to-end module-to-Core-to-SPL pool withdrawal theorems.
Part 2 (`TypedVaultCpiDischarge`) discharges #82-B (`CoreVaultWithdrawPaymentContract`)
and adds concrete positive-payout insurance, buffer, and vault regression witnesses.
-/

namespace Percolator.Verify.TypedCoreCpiDischarge

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe
  getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiCommitted LeanSVM.Verify.SplTransport
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.TxForward
open Percolator Percolator.Core Percolator.Core.VaultOps Percolator.InsuranceModule
open Percolator.Verify.TypedInsCpiForward Percolator.Verify.TypedInsWithdrawExists
open Percolator.Verify.TypedInsWithdrawPayment
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawCpi
open Percolator.Verify.TypedVaultWithdrawFinal

/-! ### Section 1: Generic `commitCpiCalleeWritable` Readback & Agave CPI Validation -/

/-- Disjointness & bounds of a resolved `CpiAccountInfo` against a caller `AccountView`. -/
structure InfoSlotShape (info : CpiAccountInfo) (a : AccountView) : Prop where
  keyEq : info.keyPtr = a + ABI.accKeyOffset
  ownEq : info.ownerPtr = a + ABI.accOwnerOffset
  lamEq : info.lamportsPtr = a + ABI.accLamportsOffset
  dataEq : info.dataPtr = AccountView.dataPtr a
  infoHi : info.infoPtr.toNat + 56 ≤ STACK_MEM_HI.toNat
  accLo : STACK_MEM_HI.toNat ≤ a.toNat
  accNW : a.toNat + 88 + info.dataLen.toNat < 2 ^ 64

theorem infoSlotShape_of_expected {s : SvmState} {p : Ptr} {a : AccountView}
    (hp : p.toNat + 56 ≤ STACK_MEM_HI.toNat) (ma : inAccMem a 88)
    (hnw : a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat < 2 ^ 64) :
    InfoSlotShape (expectedCpiInfo s p a) a := by
  have dp : a.dataPtr.toNat = a.toNat + 88 := by
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    have := ma.2
    exact u64_add_toNat_noWrap (by omega)
  exact ⟨rfl, rfl, rfl, rfl, hp, ma.1, by
    change a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat < 2 ^ 64
    omega⟩

theorem expectedCpiInfosList_shape {s : SvmState} (p : Ptr) (views : List AccountView)
    (hp : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ views, inAccMem a 88)
    (nws : ∀ a ∈ views, a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat < 2 ^ 64) :
    ∀ (i : Nat) (hi : i < (expectedCpiInfosList s p views).length),
      ∃ (hiV : i < views.length),
        InfoSlotShape ((expectedCpiInfosList s p views)[i]'hi) (views[i]'hiV) := by
  induction views generalizing p with
  | nil =>
    intro i hi
    simp [expectedCpiInfosList] at hi
  | cons a rest ih =>
    intro i hi
    simp only [List.length_cons, Nat.mul_succ] at hp
    have hLim : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have h56 : (56 : UInt64).toNat = 56 := rfl
    have p56 : (p + 56).toNat = p.toNat + 56 := u64_add_toNat_noWrap (by omega)
    cases i with
    | zero =>
      refine ⟨Nat.zero_lt_succ _, infoSlotShape_of_expected (by omega)
        (mems a List.mem_cons_self) (nws a List.mem_cons_self)⟩
    | succ i' =>
      have hi' : i' < (expectedCpiInfosList s (p + 56) rest).length := by
        simpa [expectedCpiInfosList] using hi
      obtain ⟨hiV, hSh⟩ := ih (p + 56) (by omega)
        (fun b hb => mems b (List.mem_cons_of_mem _ hb))
        (fun b hb => nws b (List.mem_cons_of_mem _ hb)) i' hi'
      exact ⟨Nat.succ_lt_succ hiV, hSh⟩

theorem expectedCpiInfosList_disjoint_ptrs {s : SvmState} (p : Ptr) (views : List AccountView)
    (hp : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat) :
    ∀ (j1 j2 : Nat) (h1 : j1 < (expectedCpiInfosList s p views).length)
      (h2 : j2 < (expectedCpiInfosList s p views).length), j1 ≠ j2 →
      ((expectedCpiInfosList s p views)[j1]'h1).infoPtr.toNat + 24 ≤
        ((expectedCpiInfosList s p views)[j2]'h2).infoPtr.toNat ∨
      ((expectedCpiInfosList s p views)[j2]'h2).infoPtr.toNat + 24 ≤
        ((expectedCpiInfosList s p views)[j1]'h1).infoPtr.toNat := by
  have hAt : ∀ (q : Ptr) (vs : List AccountView), q.toNat + 56 * vs.length ≤ STACK_MEM_HI.toNat →
      ∀ (j : Nat) (hj : j < (expectedCpiInfosList s q vs).length),
        ((expectedCpiInfosList s q vs)[j]'hj).infoPtr.toNat = q.toNat + 56 * j := by
    intro q vs
    induction vs generalizing q with
    | nil =>
      intro _ j hj
      simp [expectedCpiInfosList] at hj
    | cons a rest ih =>
      intro hq j hj
      simp only [List.length_cons, Nat.mul_succ] at hq
      have hLim : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      have h56 : (56 : UInt64).toNat = 56 := rfl
      have q56 : (q + 56).toNat = q.toNat + 56 := u64_add_toNat_noWrap (by omega)
      cases j with
      | zero => simp [expectedCpiInfosList, expectedCpiInfo]
      | succ j' =>
        have hj' : j' < (expectedCpiInfosList s (q + 56) rest).length := by
          simpa [expectedCpiInfosList] using hj
        have hr := ih (q + 56) (by omega) j' hj'
        simp only [expectedCpiInfosList, List.getElem_cons_succ, q56] at hr ⊢
        rw [hr, Nat.mul_succ]
        omega
  intro j1 j2 h1 h2 hne
  rw [hAt p views hp j1 h1, hAt p views hp j2 h2]
  omega

private theorem commitOne_outside_of_shape {origMem : UInt64 → UInt8} {inv : CpiInvocation}
    {cs' : SvmState} {slotPtr : Ptr} {info : CpiAccountInfo} {a : AccountView}
    {curMem : UInt64 → UInt8} {x : UInt64}
    (sh : InfoSlotShape info a)
    (hDisjAcc : x.toNat < a.toNat ∨ a.toNat + 88 + info.dataLen.toNat ≤ x.toNat)
    (hDisjInfo : x.toNat < info.infoPtr.toNat + 16 ∨ info.infoPtr.toNat + 24 ≤ x.toNat) :
    commitOneCpiAccount origMem inv cs' slotPtr info curMem x = curMem x := by
  unfold commitOneCpiAccount
  cases hW : cpiMetaAllowsWrite origMem inv info with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
    have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have aNW := sh.accNW
    have iHi := sh.infoHi
    have sLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have owNW : (info.ownerPtr).toNat = a.toNat + 40 := by
      rw [sh.ownEq, u64_add_toNat_noWrap (by omega), h40]
    have lmNW : (info.lamportsPtr).toNat = a.toNat + 72 := by
      rw [sh.lamEq, u64_add_toNat_noWrap (by omega), h72]
    have lnNW : (info.lamportsPtr + 8).toNat = a.toNat + 80 := by
      rw [u64_add_toNat_noWrap (by omega), lmNW, h8]
    have dtNW : (info.dataPtr).toNat = a.toNat + 88 := by
      rw [sh.dataEq, AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
    have ipNW : (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 := by
      have h16 : (16 : UInt64).toNat = 16 := rfl
      exact u64_add_toNat_noWrap (by omega)
    have outOwn : ¬ inSpanNat info.ownerPtr 32 x := fun hx => by
      unfold inSpanNat at hx
      omega
    have outInf : ¬ inSpanNat (info.infoPtr + 16) 8 x := fun hx => by
      unfold inSpanNat at hx
      omega
    have outLen : ¬ inSpanNat (info.lamportsPtr + 8) 8 x := fun hx => by
      unfold inSpanNat at hx
      omega
    have outDat : ¬ inSpanNat info.dataPtr info.dataLen.toNat x := fun hx => by
      unfold inSpanNat at hx
      omega
    have outLam : ¬ inSpan info.lamportsPtr 8 x := fun hx => by
      unfold inSpan at hx
      omega
    split
    · rename_i hNW
      rw [memWriteU64_outside _ info.lamportsPtr x _ (of_decide_eq_true hNW) outLam,
        memPatchRange_outside _ _ _ _ _ _ outDat,
        memPatchRange_outside _ _ _ _ _ _ outLen,
        memPatchRange_outside _ _ _ _ _ _ outInf,
        memPatchRange_outside _ _ _ _ _ _ outOwn]
    · rw [memPatchRange_outside _ _ _ _ _ _ outDat,
        memPatchRange_outside _ _ _ _ _ _ outLen,
        memPatchRange_outside _ _ _ _ _ _ outInf,
        memPatchRange_outside _ _ _ _ _ _ outOwn]

private theorem add_ofNat_eq {b : UInt64} {k n : Nat} (hb : b.toNat + n ≤ 2 ^ 64) (hk : k < n) :
    (b + UInt64.ofNat k).toNat = b.toNat + k :=
  u64_add_ofNat_toNat_noWrap (by omega)

private theorem commitCpiCalleeWritableGo_tail_outside {origMem : UInt64 → UInt8} {inv : CpiInvocation}
    {cs' : SvmState} {resolved : List CpiAccountInfo} {views : List AccountView}
    (hLenV : resolved.length = views.length)
    (hSh : ∀ (j : Nat) (hj : j < resolved.length),
      InfoSlotShape (resolved[j]'hj) (views[j]'(by omega)))
    (hDisj : ∀ (j1 j2 : Nat) (h1 : j1 < resolved.length) (h2 : j2 < resolved.length), j1 ≠ j2 →
      ((views[j1]'(by omega)).toNat + 88 + (resolved[j1]'h1).dataLen.toNat ≤ (views[j2]'(by omega)).toNat ∨
       (views[j2]'(by omega)).toNat + 88 + (resolved[j2]'h2).dataLen.toNat ≤ (views[j1]'(by omega)).toNat) ∧
      ((resolved[j1]'h1).infoPtr.toNat + 24 ≤ (resolved[j2]'(by omega)).infoPtr.toNat ∨
       (resolved[j2]'h2).infoPtr.toNat + 24 ≤ (resolved[j1]'h1).infoPtr.toNat))
    {i : Nat} (hi : i < resolved.length) {x : UInt64}
    (hxSelf : x.toNat < (views[i]'(by omega)).toNat + 88 + (resolved[i]'hi).dataLen.toNat ∧
      (views[i]'(by omega)).toNat ≤ x.toNat ∨
      ((resolved[i]'hi).infoPtr.toNat + 16 ≤ x.toNat ∧ x.toNat < (resolved[i]'hi).infoPtr.toNat + 24)) :
    ∀ (idx : Nat) (rs : List CpiAccountInfo) (ss : List SerializedAccSpec) (cm : UInt64 → UInt8),
      (∀ u (hu : u < rs.length), ∃ (huR : idx + u < resolved.length),
        rs[u]'hu = resolved[idx + u]'huR ∧ i < idx + u) →
      (∀ u (hu : u < ss.length), (ss[u]'hu).isDup = false) →
      commitCpiCalleeWritableGo origMem inv (cpiCalleeAccSpecsOf origMem inv resolved) cs' idx rs
        ss cm x = cm x := by
  intro idx rs
  induction rs generalizing idx with
  | nil =>
    intro ss cm _ _
    cases ss
    · rfl
    · rfl
  | cons r0 rs' ih =>
    intro ss cm hRs hSs
    cases ss with
    | nil => rfl
    | cons s0 ss' =>
      obtain ⟨huR, hREq, hLt⟩ := hRs 0 (Nat.zero_lt_succ _)
      have hs0 : s0.isDup = false := hSs 0 (Nat.zero_lt_succ _)
      unfold commitCpiCalleeWritableGo
      dsimp only
      simp only [hs0, Bool.false_eq_true, ↓reduceIte]
      rw [ih (idx + 1) ss' _ (fun u hu => by
        obtain ⟨h1, h2, h3⟩ := hRs (u + 1) (Nat.succ_lt_succ hu)
        exact ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 u] using h2, by omega⟩)
        (fun u hu => hSs (u + 1) (Nat.succ_lt_succ hu))]
      have hShR := hSh (idx + 0) huR
      have hShI := hSh i hi
      obtain ⟨dA, dI⟩ := hDisj i (idx + 0) hi huR (by omega)
      have hREq' : r0 = resolved[idx + 0]'huR := by simpa using hREq
      rw [hREq']
      refine commitOne_outside_of_shape hShR ?_ ?_
      · rcases hxSelf with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
        · rcases dA with dA | dA
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
        · have := hShR.accLo
          have := hShI.infoHi
          exact Or.inl (by omega)
      · rcases hxSelf with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
        · have := hShI.accLo
          have := hShR.infoHi
          exact Or.inr (by omega)
        · rcases dI with dI | dI
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)

private theorem commitCpiCalleeWritableGo_at {origMem : UInt64 → UInt8} {inv : CpiInvocation}
    {cs' : SvmState} {resolved : List CpiAccountInfo} {views : List AccountView}
    (hLenV : resolved.length = views.length)
    (hSh : ∀ (j : Nat) (hj : j < resolved.length),
      InfoSlotShape (resolved[j]'hj) (views[j]'(by omega)))
    (hDisj : ∀ (j1 j2 : Nat) (h1 : j1 < resolved.length) (h2 : j2 < resolved.length), j1 ≠ j2 →
      ((views[j1]'(by omega)).toNat + 88 + (resolved[j1]'h1).dataLen.toNat ≤ (views[j2]'(by omega)).toNat ∨
       (views[j2]'(by omega)).toNat + 88 + (resolved[j2]'h2).dataLen.toNat ≤ (views[j1]'(by omega)).toNat) ∧
      ((resolved[j1]'h1).infoPtr.toNat + 24 ≤ (resolved[j2]'(by omega)).infoPtr.toNat ∨
       (resolved[j2]'h2).infoPtr.toNat + 24 ≤ (resolved[j1]'h1).infoPtr.toNat)) :
    ∀ (idx : Nat) (infos : List CpiAccountInfo) (specsTail : List SerializedAccSpec)
      (curMem : UInt64 → UInt8) (t : Nat) (ht : t < infos.length), t < specsTail.length →
      ∀ (hOff : idx + t < resolved.length) (hLenI : idx + infos.length ≤ resolved.length),
      (∀ u (hu : u < infos.length), infos[u]'hu = resolved[idx + u]'(by omega)) →
      (∀ u (hu : u < specsTail.length), (specsTail[u]'hu).isDup = false) →
      ∀ (x : UInt64),
        (x.toNat < (views[idx + t]'(by omega)).toNat + 88 + (resolved[idx + t]'hOff).dataLen.toNat ∧
          (views[idx + t]'(by omega)).toNat ≤ x.toNat ∨
          ((resolved[idx + t]'hOff).infoPtr.toNat + 16 ≤ x.toNat ∧
            x.toNat < (resolved[idx + t]'hOff).infoPtr.toNat + 24)) →
        commitCpiCalleeWritableGo origMem inv (cpiCalleeAccSpecsOf origMem inv resolved) cs' idx infos
          specsTail curMem x =
        commitOneCpiAccount origMem inv cs'
          (accPtr ACC_MEM_LO (cpiCalleeAccSpecsOf origMem inv resolved) (idx + t)) (infos[t]'ht)
          (commitCpiCalleeWritableGo origMem inv (cpiCalleeAccSpecsOf origMem inv resolved) cs' idx
            (infos.take t) (specsTail.take t) curMem) x := by
  intro idx infos
  induction infos generalizing idx with
  | nil =>
    intro _ _ t ht
    simp at ht
  | cons info0 rest ih =>
    intro specsTail curMem t ht hst hOff hLenI hEqI hNonD
    cases specsTail with
    | nil => simp at hst
    | cons s0 ss =>
      cases t with
      | zero =>
        have hs0 : s0.isDup = false := hNonD 0 (Nat.zero_lt_succ _)
        intro x hxSelf
        unfold commitCpiCalleeWritableGo
        dsimp only
        simp only [hs0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, List.getElem_cons_zero,
          List.take_zero]
        exact commitCpiCalleeWritableGo_tail_outside hLenV hSh hDisj hOff hxSelf (idx + 1) rest ss _
          (fun u hu => ⟨by
            simp only [List.length_cons] at hLenI
            omega, by
            have h1 := hEqI (u + 1) (Nat.succ_lt_succ hu)
            simpa [Nat.add_assoc, Nat.add_comm 1 u] using h1, by omega⟩)
          (fun u hu => hNonD (u + 1) (Nat.succ_lt_succ hu))
      | succ t' =>
        have hs0 : s0.isDup = false := hNonD 0 (Nat.zero_lt_succ _)
        have hRec := ih (idx + 1) ss (commitOneCpiAccount origMem inv cs'
          (accPtr ACC_MEM_LO (cpiCalleeAccSpecsOf origMem inv resolved) idx) info0 curMem) t'
          (Nat.lt_of_succ_lt_succ ht) (Nat.lt_of_succ_lt_succ hst) (by omega)
          (by
              simp only [List.length_cons] at hLenI
              omega)
          (fun u hu => by
            have h1 := hEqI (u + 1) (Nat.succ_lt_succ hu)
            simpa [Nat.add_assoc, Nat.add_comm 1 u] using h1)
          (fun u hu => hNonD (u + 1) (Nat.succ_lt_succ hu))
        intro x hxSelf
        unfold commitCpiCalleeWritableGo
        dsimp only
        simp only [hs0, Bool.false_eq_true, ↓reduceIte, List.take_succ_cons]
        have hx' := hRec x (by simpa [Nat.add_assoc, Nat.add_comm 1 t'] using hxSelf)
        simpa [Nat.add_assoc, Nat.add_comm 1 t'] using hx'

theorem memReadU64_eq_of_8bytes_ptrs {m1 m2 : UInt64 → UInt8} {p1 p2 : UInt64}
    (hb : ∀ k : Nat, k < 8 → m1 (p1 + UInt64.ofNat k) = m2 (p2 + UInt64.ofNat k)) :
    memReadU64 m1 p1 = memReadU64 m2 p2 := by
  have h0 : m1 p1 = m2 p2 := by simpa [u64_add_0] using hb 0 (by decide)
  have h1 : m1 (p1 + 1) = m2 (p2 + 1) := hb 1 (by decide)
  have h2 : m1 (p1 + 2) = m2 (p2 + 2) := hb 2 (by decide)
  have h3 : m1 (p1 + 3) = m2 (p2 + 3) := hb 3 (by decide)
  have h4 : m1 (p1 + 4) = m2 (p2 + 4) := hb 4 (by decide)
  have h5 : m1 (p1 + 4 + 1) = m2 (p2 + 4 + 1) := by
    rw [u64_add_assoc p1 4 1, u64_add_assoc p2 4 1]
    exact hb 5 (by decide)
  have h6 : m1 (p1 + 4 + 2) = m2 (p2 + 4 + 2) := by
    rw [u64_add_assoc p1 4 2, u64_add_assoc p2 4 2]
    exact hb 6 (by decide)
  have h7 : m1 (p1 + 4 + 3) = m2 (p2 + 4 + 3) := by
    rw [u64_add_assoc p1 4 3, u64_add_assoc p2 4 3]
    exact hb 7 (by decide)
  unfold memReadU64 memReadU32
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem memReadU64_eq_of_8bytes {m1 m2 : UInt64 → UInt8} {p : UInt64}
    (hb : ∀ k : Nat, k < 8 → m1 (p + UInt64.ofNat k) = m2 (p + UInt64.ofNat k)) :
    memReadU64 m1 p = memReadU64 m2 p :=
  memReadU64_eq_of_8bytes_ptrs hb

/-- Exact readback of `commitCpiCalleeWritable` on any writable non-duplicate slot `i`, regardless of owner. -/
theorem commitCpiCalleeWritable_slot_readback {calleeProgId : Pubkey} {origMem : UInt64 → UInt8}
    {inv : CpiInvocation} {cs cs' : SvmState} {resolved : List CpiAccountInfo} {views : List AccountView}
    (hM : marshalCpiCalleeState calleeProgId origMem inv = some cs)
    (hRes : resolveCpiInfos origMem inv = some resolved)
    (hLenV : resolved.length = views.length)
    (hNd : (resolved.map (cpiInfoKey origMem)).Nodup)
    (hSh : ∀ (j : Nat) (hj : j < resolved.length),
      InfoSlotShape (resolved[j]'hj) (views[j]'(by omega)))
    (hDisj : ∀ (j1 j2 : Nat) (h1 : j1 < resolved.length) (h2 : j2 < resolved.length), j1 ≠ j2 →
      ((views[j1]'(by omega)).toNat + 88 + (resolved[j1]'h1).dataLen.toNat ≤ (views[j2]'(by omega)).toNat ∨
       (views[j2]'(by omega)).toNat + 88 + (resolved[j2]'h2).dataLen.toNat ≤ (views[j1]'(by omega)).toNat) ∧
      ((resolved[j1]'h1).infoPtr.toNat + 24 ≤ (resolved[j2]'(by omega)).infoPtr.toNat ∨
       (resolved[j2]'h2).infoPtr.toNat + 24 ≤ (resolved[j1]'h1).infoPtr.toNat))
    {i : Nat} (hi : i < resolved.length)
    (hW : cpiMetaAllowsWrite origMem inv (resolved[i]'hi) = true) :
    let prop := commitCpiCalleeWritable origMem inv cs'
    let specs := cpiCalleeAccSpecs origMem inv
    let slot := accPtr ACC_MEM_LO specs i
    let info := resolved[i]'hi
    memReadU64 prop info.lamportsPtr = cs'.readU64 (slot + ABI.accLamportsOffset) ∧
    memReadU64 prop (info.infoPtr + 16) = cs'.readU64 (slot + ABI.accDataLenOffset) ∧
    memReadU64 prop (info.lamportsPtr + 8) = cs'.readU64 (slot + ABI.accDataLenOffset) ∧
    (∀ k : Nat, k < 32 → prop (info.ownerPtr + UInt64.ofNat k) =
      cs'.mem (slot + ABI.accOwnerOffset + UInt64.ofNat k)) ∧
    (∀ off : Nat, off < info.dataLen.toNat →
      prop (info.dataPtr + UInt64.ofNat off) = cs'.mem (AccountView.dataPtr slot + UInt64.ofNat off)) := by
  have hB := (marshalCpiCalleeState_fields hM).1
  simp only [CpiCalleeMarshalBounds, hRes] at hB
  obtain ⟨_, hDataSmall, _⟩ := hB
  have hv := marshalCpiCalleeState_valid_input hM
  have hSpecOf : cpiCalleeAccSpecs origMem inv = cpiCalleeAccSpecsOf origMem inv resolved := by
    simp [cpiCalleeAccSpecs, hRes]
  have hLenS : resolved.length = (cpiCalleeAccSpecs origMem inv).length :=
    (cpiCalleeAccSpecs_length hRes).symm
  have hMap : cpiCalleeAccSpecsOf origMem inv resolved = resolved.map (cpiCalleeAccSpec origMem inv) :=
    cpiCalleeAccSpecsOf_eq_map_of_nodup origMem inv resolved hNd
  have hAllNonDup : ∀ (k : Nat) (hk : k < resolved.length),
      ((cpiCalleeAccSpecsOf origMem inv resolved)[k]'(by
        rw [cpiCalleeAccSpecsOf_length]
        exact hk)).isDup = false := by
    intro k hk
    have hEq : (cpiCalleeAccSpecsOf origMem inv resolved)[k]'(by
        rw [cpiCalleeAccSpecsOf_length]
        exact hk) = (resolved.map (cpiCalleeAccSpec origMem inv))[k]'(by simp [hk]) := by
      congr 1
    rw [hEq, List.getElem_map]
    rfl
  have shI := hSh i hi
  have aNW := shI.accNW
  have iHi := shI.infoHi
  have aLo := shI.accLo
  have sLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have hiS : i < (cpiCalleeAccSpecs origMem inv).length := by omega
  have hSlotSpec : (cpiCalleeAccSpecs origMem inv)[i]'hiS = cpiCalleeAccSpec origMem inv (resolved[i]'hi) := by
    have hEq1 : (cpiCalleeAccSpecs origMem inv)[i]'hiS =
        (cpiCalleeAccSpecsOf origMem inv resolved)[i]'(by
          rw [cpiCalleeAccSpecsOf_length]
          exact hi) := by
      congr 1
    have hEq2 : (cpiCalleeAccSpecsOf origMem inv resolved)[i]'(by
          rw [cpiCalleeAccSpecsOf_length]
          exact hi) = (resolved.map (cpiCalleeAccSpec origMem inv))[i]'(by simp [hi]) := by
      congr 1
    rw [hEq1, hEq2, List.getElem_map]
  have hSmall : (resolved[i]'hi).dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    hDataSmall (resolved[i]'hi) (List.getElem_mem hi)
  have hSlotStr : 88 + (resolved[i]'hi).dataLen.toNat ≤ ((cpiCalleeAccSpecs origMem inv)[i]'hiS).stride.toNat := by
    have hStrideEq : (cpiCalleeAccSpec origMem inv (resolved[i]'hi)).stride =
        ((resolved[i]'hi).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := rfl
    rw [hSlotSpec, hStrideEq]
    have h1 := (accStride_bounds (resolved[i]'hi).dataLen hSmall).1
    omega
  have hSlotPk := hv.accPtr_toNat (Nat.le_of_lt hiS)
  have hTotLe := accOffsetNat_add_stride_le_total hiS
  have hNoW := hv.noWrap
  let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i
  have hSlotNW : slot.toNat + 88 + (resolved[i]'hi).dataLen.toNat < 2 ^ 64 := by
    dsimp only [slot]
    omega
  have owNW : (resolved[i]'hi).ownerPtr.toNat = (views[i]'(by omega)).toNat + 40 := by
    rw [shI.ownEq, u64_add_toNat_noWrap (by omega), h40]
  have lmNW : (resolved[i]'hi).lamportsPtr.toNat = (views[i]'(by omega)).toNat + 72 := by
    rw [shI.lamEq, u64_add_toNat_noWrap (by omega), h72]
  have lnNW : ((resolved[i]'hi).lamportsPtr + 8).toNat = (views[i]'(by omega)).toNat + 80 := by
    rw [u64_add_toNat_noWrap (by omega), lmNW, h8]
  have dtNW : (resolved[i]'hi).dataPtr.toNat = (views[i]'(by omega)).toNat + 88 := by
    rw [shI.dataEq, AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
  have ipNW : ((resolved[i]'hi).infoPtr + 16).toNat = (resolved[i]'hi).infoPtr.toNat + 16 :=
    u64_add_toNat_noWrap (by omega)
  have sOwNW : (slot + ABI.accOwnerOffset).toNat = slot.toNat + 40 :=
    u64_add_toNat_noWrap (by
        rw [h40]
        omega)
  have sLmNW : (slot + ABI.accLamportsOffset).toNat = slot.toNat + 72 :=
    u64_add_toNat_noWrap (by
        rw [h72]
        omega)
  have sLnNW : (slot + ABI.accDataLenOffset).toNat = slot.toNat + 80 :=
    u64_add_toNat_noWrap (by
        rw [h80]
        omega)
  have sDtNW : (AccountView.dataPtr slot).toNat = slot.toNat + 88 := by
    rw [AccountView.dataPtr]
    exact u64_add_toNat_noWrap (by
        rw [h88]
        omega)
  let cm := commitCpiCalleeWritableGo origMem inv (cpiCalleeAccSpecsOf origMem inv resolved) cs' 0
    (resolved.take i) ((cpiCalleeAccSpecsOf origMem inv resolved).take i) origMem
  have hCm := commitCpiCalleeWritableGo_at (origMem := origMem) (inv := inv) (cs' := cs') hLenV hSh hDisj
    0 resolved (cpiCalleeAccSpecsOf origMem inv resolved) origMem i hi
    (by
        rw [cpiCalleeAccSpecsOf_length]
        exact hi) (by omega) (by omega)
    (fun u hu => by simp) (fun u hu => hAllNonDup u (by
        rw [cpiCalleeAccSpecsOf_length] at hu
        exact hu))
  have runAt : ∀ (x : UInt64),
      (x.toNat < (views[i]'(by omega)).toNat + 88 + (resolved[i]'hi).dataLen.toNat ∧
        (views[i]'(by omega)).toNat ≤ x.toNat ∨
        ((resolved[i]'hi).infoPtr.toNat + 16 ≤ x.toNat ∧ x.toNat < (resolved[i]'hi).infoPtr.toNat + 24)) →
      commitCpiCalleeWritable origMem inv cs' x = commitOneCpiAccount origMem inv cs' slot (resolved[i]'hi) cm x := by
    intro x hxSelf
    unfold commitCpiCalleeWritable
    rw [hRes]
    dsimp only
    simpa [slot, hSpecOf, Nat.zero_add] using hCm x (by simpa using hxSelf)
  have readWord : ∀ (dstBase srcBase : UInt64),
      dstBase.toNat + 8 ≤ 2 ^ 64 → srcBase.toNat + 8 ≤ 2 ^ 64 →
      (∀ k : Nat, k < 8 →
        commitCpiCalleeWritable origMem inv cs' (dstBase + UInt64.ofNat k) =
          cs'.mem (srcBase + UInt64.ofNat k)) →
      memReadU64 (commitCpiCalleeWritable origMem inv cs') dstBase = cs'.readU64 srcBase := by
    intro dstBase srcBase hd hs hByte
    rw [← memReadU64_eq_readU64]
    exact memReadU64_eq_of_8bytes_ptrs hByte
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hEq : memReadU64 (commitCpiCalleeWritable origMem inv cs') (resolved[i]'hi).lamportsPtr =
        memReadU64 (commitOneCpiAccount origMem inv cs' slot (resolved[i]'hi) cm) (resolved[i]'hi).lamportsPtr := by
      refine memReadU64_eq_of_8bytes fun k hk => ?_
      have a1 := add_ofNat_eq (b := (resolved[i]'hi).lamportsPtr) (n := 8) (by omega) hk
      exact runAt _ (Or.inl ⟨by omega, by omega⟩)
    rw [hEq]
    unfold commitOneCpiAccount
    simp only [hW, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      show ((resolved[i]'hi).lamportsPtr.toNat + 8 ≤ 2 ^ 64) by omega, decide_true]
    exact memReadU64_writeU64_same _ (resolved[i]'hi).lamportsPtr (cs'.readU64 (slot + ABI.accLamportsOffset))
  · refine readWord _ _ (by
      rw [ipNW]
      omega) (by
      rw [sLnNW]
      omega) fun k hk => ?_
    have a1 := add_ofNat_eq (b := (resolved[i]'hi).infoPtr + 16) (n := 8) (by
        rw [ipNW]
        omega) hk
    have b1 := add_ofNat_eq (b := slot + ABI.accDataLenOffset) (n := 8) (by
        rw [sLnNW]
        omega) hk
    rw [runAt _ (Or.inr ⟨by
        rw [a1, ipNW]
        omega, by
        rw [a1, ipNW]
        omega⟩)]
    unfold commitOneCpiAccount
    simp only [hW, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      show ((resolved[i]'hi).lamportsPtr.toNat + 8 ≤ 2 ^ 64) by omega, decide_true]
    have oLam : ¬ inSpan (resolved[i]'hi).lamportsPtr 8 ((resolved[i]'hi).infoPtr + 16 + UInt64.ofNat k) := by
      intro hx
      unfold inSpan at hx
      omega
    have oDat : ¬ inSpanNat (resolved[i]'hi).dataPtr (resolved[i]'hi).dataLen.toNat
        ((resolved[i]'hi).infoPtr + 16 + UInt64.ofNat k) := by
      intro hx
      unfold inSpanNat at hx
      omega
    have oLen : ¬ inSpanNat ((resolved[i]'hi).lamportsPtr + 8) 8
        ((resolved[i]'hi).infoPtr + 16 + UInt64.ofNat k) := by
      intro hx
      unfold inSpanNat at hx
      omega
    rw [memWriteU64_outside _ _ _ _ (by omega) oLam,
      memPatchRange_outside _ _ _ _ _ _ oDat,
      memPatchRange_outside _ _ _ _ _ _ oLen]
    exact memPatchRange_inside_of_lt _ cs'.mem ((resolved[i]'hi).infoPtr + 16)
      (slot + ABI.accDataLenOffset) 8 k (by
          rw [ipNW]
          omega) hk
  · refine readWord _ _ (by
      rw [lnNW]
      omega) (by
      rw [sLnNW]
      omega) fun k hk => ?_
    have a1 := add_ofNat_eq (b := (resolved[i]'hi).lamportsPtr + 8) (n := 8) (by
        rw [lnNW]
        omega) hk
    have b1 := add_ofNat_eq (b := slot + ABI.accDataLenOffset) (n := 8) (by
        rw [sLnNW]
        omega) hk
    rw [runAt _ (Or.inl ⟨by omega, by omega⟩)]
    unfold commitOneCpiAccount
    simp only [hW, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      show ((resolved[i]'hi).lamportsPtr.toNat + 8 ≤ 2 ^ 64) by omega, decide_true]
    have oLam : ¬ inSpan (resolved[i]'hi).lamportsPtr 8 ((resolved[i]'hi).lamportsPtr + 8 + UInt64.ofNat k) := by
      intro hx
      unfold inSpan at hx
      omega
    have oDat : ¬ inSpanNat (resolved[i]'hi).dataPtr (resolved[i]'hi).dataLen.toNat
        ((resolved[i]'hi).lamportsPtr + 8 + UInt64.ofNat k) := by
      intro hx
      unfold inSpanNat at hx
      omega
    rw [memWriteU64_outside _ _ _ _ (by omega) oLam,
      memPatchRange_outside _ _ _ _ _ _ oDat]
    exact memPatchRange_inside_of_lt _ cs'.mem ((resolved[i]'hi).lamportsPtr + 8)
      (slot + ABI.accDataLenOffset) 8 k (by
          rw [lnNW]
          omega) hk
  · intro k hk
    have a1 := add_ofNat_eq (b := (resolved[i]'hi).ownerPtr) (n := 32) (by omega) hk
    have b1 := add_ofNat_eq (b := slot + ABI.accOwnerOffset) (n := 32) (by
        rw [sOwNW]
        omega) hk
    rw [runAt _ (Or.inl ⟨by omega, by omega⟩)]
    unfold commitOneCpiAccount
    simp only [hW, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      show ((resolved[i]'hi).lamportsPtr.toNat + 8 ≤ 2 ^ 64) by omega, decide_true]
    have oLam : ¬ inSpan (resolved[i]'hi).lamportsPtr 8 ((resolved[i]'hi).ownerPtr + UInt64.ofNat k) := by
      intro hx
      unfold inSpan at hx
      omega
    have oDat : ¬ inSpanNat (resolved[i]'hi).dataPtr (resolved[i]'hi).dataLen.toNat
        ((resolved[i]'hi).ownerPtr + UInt64.ofNat k) := by
      intro hx
      unfold inSpanNat at hx
      omega
    have oLen2 : ¬ inSpanNat ((resolved[i]'hi).lamportsPtr + 8) 8 ((resolved[i]'hi).ownerPtr + UInt64.ofNat k) := by
      intro hx
      unfold inSpanNat at hx
      omega
    have oLen1 : ¬ inSpanNat ((resolved[i]'hi).infoPtr + 16) 8 ((resolved[i]'hi).ownerPtr + UInt64.ofNat k) := by
      intro hx
      unfold inSpanNat at hx
      omega
    rw [memWriteU64_outside _ _ _ _ (by omega) oLam,
      memPatchRange_outside _ _ _ _ _ _ oDat,
      memPatchRange_outside _ _ _ _ _ _ oLen2,
      memPatchRange_outside _ _ _ _ _ _ oLen1]
    exact memPatchRange_inside_of_lt _ cs'.mem (resolved[i]'hi).ownerPtr
      (slot + ABI.accOwnerOffset) 32 k (by omega) hk
  · intro off hoff
    have a1 := add_ofNat_eq (b := (resolved[i]'hi).dataPtr) (n := (resolved[i]'hi).dataLen.toNat)
      (by omega) hoff
    have b1 := add_ofNat_eq (b := AccountView.dataPtr slot) (n := (resolved[i]'hi).dataLen.toNat)
      (by
          rw [sDtNW]
          omega) hoff
    rw [runAt _ (Or.inl ⟨by omega, by omega⟩)]
    unfold commitOneCpiAccount
    simp only [hW, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      show ((resolved[i]'hi).lamportsPtr.toNat + 8 ≤ 2 ^ 64) by omega, decide_true]
    have oLam : ¬ inSpan (resolved[i]'hi).lamportsPtr 8 ((resolved[i]'hi).dataPtr + UInt64.ofNat off) := by
      intro hx
      unfold inSpan at hx
      omega
    rw [memWriteU64_outside _ _ _ _ (by omega) oLam]
    exact memPatchRange_inside_of_lt _ cs'.mem (resolved[i]'hi).dataPtr
      (AccountView.dataPtr slot) (resolved[i]'hi).dataLen.toNat off (by omega) hoff

private theorem memEqRangeBool_refl (m : UInt64 → UInt8) (p : UInt64) (len : Nat) :
    memEqRangeBool m m p len = true := by
  induction len generalizing p with
  | zero => simp [memEqRangeBool]
  | succ n ih => simp [memEqRangeBool, ih (p + 1)]

theorem cpiDirectDiffValid_refl (m : UInt64 → UInt8) (progId : List UInt8)
    (slots : List (UInt64 × Bool))
    (hLen : ∀ sl ∈ slots, (memReadU64 m (sl.1 + 80)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) :
    cpiDirectDiffValid m m progId slots = true := by
  unfold cpiDirectDiffValid
  rw [List.all_eq_true]
  intro sl hsl
  have hL := hLen sl hsl
  have hLe : memReadU64 m (sl.1 + 80) ≤ memReadU64 m (sl.1 + 80) + MAX_PERMITTED_DATA_INCREASE := by
    refine UInt64.le_iff_toNat_le.mpr ?_
    rw [u64_add_toNat_noWrap hL]
    omega
  simp only [memEqRangeBool_refl, beq_self_eq_true, Bool.and_self, hLe, decide_true, UInt64.le_refl]
  cases (!sl.2)
  · cases (!(memReadBytes m (sl.1 + 40) 32 == progId))
    · rfl
    · rfl
  · cases (!(memReadBytes m (sl.1 + 40) 32 == progId))
    · rfl
    · rfl

/-- Exact slot-range evaluation of `commitCpiCalleeWritable`: at any address inside slot `i`'s account
    window or `infoPtr + [16, 24)`, the result equals `commitOneCpiAccount` for slot `i` over some `cm`. -/
theorem commitCpiCalleeWritable_ro_slot {origMem : UInt64 → UInt8}
    {inv : CpiInvocation} {cs' : SvmState} {resolved : List CpiAccountInfo} {views : List AccountView}
    (hRes : resolveCpiInfos origMem inv = some resolved)
    (hLenV : resolved.length = views.length)
    (hNd : (resolved.map (cpiInfoKey origMem)).Nodup)
    (hSh : ∀ (j : Nat) (hj : j < resolved.length),
      InfoSlotShape (resolved[j]'hj) (views[j]'(by omega)))
    (hDisj : ∀ (j1 j2 : Nat) (h1 : j1 < resolved.length) (h2 : j2 < resolved.length), j1 ≠ j2 →
      ((views[j1]'(by omega)).toNat + 88 + (resolved[j1]'h1).dataLen.toNat ≤ (views[j2]'(by omega)).toNat ∨
       (views[j2]'(by omega)).toNat + 88 + (resolved[j2]'h2).dataLen.toNat ≤ (views[j1]'(by omega)).toNat) ∧
      ((resolved[j1]'h1).infoPtr.toNat + 24 ≤ (resolved[j2]'(by omega)).infoPtr.toNat ∨
       (resolved[j2]'h2).infoPtr.toNat + 24 ≤ (resolved[j1]'h1).infoPtr.toNat))
    {i : Nat} (hi : i < resolved.length)
    (hRO : cpiMetaAllowsWrite origMem inv (resolved[i]'hi) = false) :
    ∀ x : UInt64,
      (x.toNat < (views[i]'(by omega)).toNat + 88 + (resolved[i]'hi).dataLen.toNat ∧
        (views[i]'(by omega)).toNat ≤ x.toNat ∨
        ((resolved[i]'hi).infoPtr.toNat + 16 ≤ x.toNat ∧ x.toNat < (resolved[i]'hi).infoPtr.toNat + 24)) →
      commitCpiCalleeWritable origMem inv cs' x = origMem x := by
  have hMap : cpiCalleeAccSpecsOf origMem inv resolved = resolved.map (cpiCalleeAccSpec origMem inv) :=
    cpiCalleeAccSpecsOf_eq_map_of_nodup origMem inv resolved hNd
  have hAllNonDup : ∀ (k : Nat) (hk : k < resolved.length),
      ((cpiCalleeAccSpecsOf origMem inv resolved)[k]'(by
        rw [cpiCalleeAccSpecsOf_length]
        exact hk)).isDup = false := by
    intro k hk
    have hEq : (cpiCalleeAccSpecsOf origMem inv resolved)[k]'(by
        rw [cpiCalleeAccSpecsOf_length]
        exact hk) = (resolved.map (cpiCalleeAccSpec origMem inv))[k]'(by simp [hk]) := by
      congr 1
    rw [hEq, List.getElem_map]
    rfl
  intro x hxSelf
  have hTail : ∀ (idx : Nat) (rs : List CpiAccountInfo) (ss : List SerializedAccSpec) (cm : UInt64 → UInt8),
      idx ≤ resolved.length →
      (∀ u (hu : u < rs.length), ∃ (huR : idx + u < resolved.length), rs[u]'hu = resolved[idx + u]'huR) →
      (∀ u (hu : u < ss.length), (ss[u]'hu).isDup = false) →
      (∀ j, j < idx → j = i → True) →
      commitCpiCalleeWritableGo origMem inv (cpiCalleeAccSpecsOf origMem inv resolved) cs' idx rs ss cm x =
        cm x := by
    intro idx rs
    induction rs generalizing idx with
    | nil =>
      intro ss cm _ _ _ _
      cases ss
      · rfl
      · rfl
    | cons r0 rs' ih =>
      intro ss cm hIdx hRs hSs _
      cases ss with
      | nil => rfl
      | cons s0 ss' =>
        obtain ⟨huR, hREq⟩ := hRs 0 (Nat.zero_lt_succ _)
        have hs0 : s0.isDup = false := hSs 0 (Nat.zero_lt_succ _)
        unfold commitCpiCalleeWritableGo
        dsimp only
        simp only [hs0, Bool.false_eq_true, ↓reduceIte]
        rw [ih (idx + 1) ss' _ (by omega) (fun u hu => by
          obtain ⟨h1, h2⟩ := hRs (u + 1) (Nat.succ_lt_succ hu)
          exact ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 u] using h2⟩)
          (fun u hu => hSs (u + 1) (Nat.succ_lt_succ hu)) (fun _ _ _ => trivial)]
        have hREq' : r0 = resolved[idx + 0]'huR := by simpa using hREq
        rw [hREq']
        by_cases hEqI : idx + 0 = i
        · have hRO' : cpiMetaAllowsWrite origMem inv (resolved[idx]'(by omega)) = false := by
            have hiEq : idx = i := by omega
            subst hiEq
            exact hRO
          unfold commitOneCpiAccount
          simp [hRO']
        · have hShR := hSh (idx + 0) huR
          have hShI := hSh i hi
          obtain ⟨dA, dI⟩ := hDisj i (idx + 0) hi huR (fun h => hEqI h.symm)
          refine commitOne_outside_of_shape hShR ?_ ?_
          · rcases hxSelf with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
            · rcases dA with dA | dA
              · exact Or.inl (by omega)
              · exact Or.inr (by omega)
            · have := hShR.accLo
              have := hShI.infoHi
              exact Or.inl (by omega)
          · rcases hxSelf with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
            · have := hShI.accLo
              have := hShR.infoHi
              exact Or.inr (by omega)
            · rcases dI with dI | dI
              · exact Or.inl (by omega)
              · exact Or.inr (by omega)
  unfold commitCpiCalleeWritable
  rw [hRes]
  dsimp only
  exact hTail 0 resolved (cpiCalleeAccSpecsOf origMem inv resolved) origMem (Nat.zero_le _)
    (fun u hu => ⟨by omega, by simp⟩)
    (fun u hu => hAllNonDup u (by
        rw [cpiCalleeAccSpecsOf_length] at hu
        exact hu))
    (fun _ h _ => absurd h (Nat.not_lt_zero _))

private theorem cpiLamportsSumDedup_eq_of_pointwise {origMem prop : UInt64 → UInt8}
    {inv : CpiInvocation} (l : List CpiAccountInfo)
    (hLam : ∀ info ∈ l, cpiMetaAllowsWrite origMem inv info = true →
      memReadU64 prop info.lamportsPtr = memReadU64 origMem info.lamportsPtr) :
    cpiLamportsSumDedup origMem prop inv origMem l =
      cpiLamportsSumDedup origMem prop inv prop l := by
  induction l with
  | nil => rfl
  | cons info rest ih =>
    have ih' := ih (fun x hx hw => hLam x (List.mem_cons_of_mem _ hx) hw)
    unfold cpiLamportsSumDedup
    cases hW : cpiMetaAllowsWrite origMem inv info
    · simpa [hW] using ih'
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split
      · exact ih'
      · rw [hLam info List.mem_cons_self hW, ih']

/-- Under `commitCpiCalleeWritable` with unchanged slot metadata (lamports, dataLen, owner), Agave's
    `cpiDataLensValid`, `cpiCommittedWritebackOk`, and `cpiTotalDataIncrease = 0` all hold. -/
theorem agave_commit_checks_ok {calleeProgId : Pubkey} {origMem : UInt64 → UInt8}
    {inv : CpiInvocation} {cs cs' : SvmState} {resolved : List CpiAccountInfo} {views : List AccountView}
    (hM : marshalCpiCalleeState calleeProgId origMem inv = some cs)
    (hRes : resolveCpiInfos origMem inv = some resolved)
    (hInvInfos : inv.infos = resolved)
    (hLenV : resolved.length = views.length)
    (hNd : (resolved.map (cpiInfoKey origMem)).Nodup)
    (hSh : ∀ (j : Nat) (hj : j < resolved.length),
      InfoSlotShape (resolved[j]'hj) (views[j]'(by omega)))
    (hDisj : ∀ (j1 j2 : Nat) (h1 : j1 < resolved.length) (h2 : j2 < resolved.length), j1 ≠ j2 →
      ((views[j1]'(by omega)).toNat + 88 + (resolved[j1]'h1).dataLen.toNat ≤ (views[j2]'(by omega)).toNat ∨
       (views[j2]'(by omega)).toNat + 88 + (resolved[j2]'h2).dataLen.toNat ≤ (views[j1]'(by omega)).toNat) ∧
      ((resolved[j1]'h1).infoPtr.toNat + 24 ≤ (resolved[j2]'(by omega)).infoPtr.toNat ∨
       (resolved[j2]'h2).infoPtr.toNat + 24 ≤ (resolved[j1]'h1).infoPtr.toNat))
    (hOrigLen : ∀ i (hi : i < resolved.length),
      (resolved[i]'hi).dataLen = memReadU64 origMem ((resolved[i]'hi).lamportsPtr + 8) ∧
      (resolved[i]'hi).dataLen ≤ MAX_ACCOUNT_DATA_LEN)
    (hUnch : ∀ i (hi : i < resolved.length), cpiMetaAllowsWrite origMem inv (resolved[i]'hi) = true →
      let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i
      cs'.readU64 (slot + ABI.accLamportsOffset) = memReadU64 origMem (resolved[i]'hi).lamportsPtr ∧
      cs'.readU64 (slot + ABI.accDataLenOffset) = (resolved[i]'hi).dataLen ∧
      (∀ k : Nat, k < 32 → cs'.mem (slot + ABI.accOwnerOffset + UInt64.ofNat k) =
        origMem ((resolved[i]'hi).ownerPtr + UInt64.ofNat k))) :
    let prop := commitCpiCalleeWritable origMem inv cs'
    cpiDataLensValid origMem prop inv inv.infos = true ∧
    cpiCommittedWritebackOk origMem prop inv = true ∧
    cpiTotalDataIncrease origMem prop inv inv.infos = 0 := by
  have hRB : ∀ i (hi : i < resolved.length), cpiMetaAllowsWrite origMem inv (resolved[i]'hi) = true →
      let prop := commitCpiCalleeWritable origMem inv cs'
      let info := resolved[i]'hi
      memReadU64 prop info.lamportsPtr = memReadU64 origMem info.lamportsPtr ∧
      memReadU64 prop (info.infoPtr + 16) = info.dataLen ∧
      memReadU64 prop (info.lamportsPtr + 8) = info.dataLen ∧
      (∀ k : Nat, k < 32 → prop (info.ownerPtr + UInt64.ofNat k) = origMem (info.ownerPtr + UInt64.ofNat k)) := by
    intro i hi hW
    obtain ⟨rb1, rb2, rb3, rb4, -⟩ :=
      commitCpiCalleeWritable_slot_readback hM hRes hLenV hNd hSh hDisj hi hW
    obtain ⟨u1, u2, u3⟩ := hUnch i hi hW
    refine ⟨rb1.trans u1, rb2.trans u2, rb3.trans u2, fun k hk => (rb4 k hk).trans (u3 k hk)⟩
  have hInfoPt : ∀ info ∈ inv.infos, cpiMetaAllowsWrite origMem inv info = true →
      memReadU64 (commitCpiCalleeWritable origMem inv cs') info.lamportsPtr =
        memReadU64 origMem info.lamportsPtr ∧
      memReadU64 (commitCpiCalleeWritable origMem inv cs') (info.infoPtr + 16) = info.dataLen ∧
      memReadU64 (commitCpiCalleeWritable origMem inv cs') (info.lamportsPtr + 8) = info.dataLen ∧
      (∀ k : Nat, k < 32 → commitCpiCalleeWritable origMem inv cs' (info.ownerPtr + UInt64.ofNat k) =
        origMem (info.ownerPtr + UInt64.ofNat k)) ∧
      info.dataLen = memReadU64 origMem (info.lamportsPtr + 8) ∧
      info.dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
    intro info hMem hW
    rw [hInvInfos] at hMem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hMem
    obtain ⟨a, b, c, d⟩ := hRB i hi hW
    obtain ⟨e, f⟩ := hOrigLen i hi
    exact ⟨a, b, c, d, e, f⟩
  have hB := (marshalCpiCalleeState_fields hM).1
  simp only [CpiCalleeMarshalBounds, hRes] at hB
  obtain ⟨_, hDataSmall, _⟩ := hB
  refine ⟨?_, ?_, ?_⟩
  · unfold cpiDataLensValid
    rw [List.all_eq_true]
    intro info hMem
    cases hW : cpiMetaAllowsWrite origMem inv info
    · simp
    · cases hOwn : memEq32 origMem info.ownerPtr inv.progKeyPtr
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, Bool.or_self, ↓reduceIte]
        obtain ⟨-, r2, r3, -, r5, r6⟩ := hInfoPt info hMem hW
        have hSmall : info.dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
          hDataSmall info (by rwa [← hInvInfos])
        have hMax : MAX_PERMITTED_DATA_INCREASE.toNat ≤ ABI.accStrideRoundAdd.toNat := by decide
        have hLe : info.dataLen.toNat ≤ info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by omega
        have h6 : decide (info.dataLen ≤ MAX_ACCOUNT_DATA_LEN) = true := decide_eq_true r6
        have h7 : decide (info.dataLen.toNat ≤ info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) = true :=
          decide_eq_true hLe
        simp [r2, r3, ← r5, h6]
  · unfold cpiCommittedWritebackOk
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    refine ⟨cpiLamportsSumDedup_eq_of_pointwise inv.infos (fun info hMem hW => (hInfoPt info hMem hW).1), ?_⟩
    intro info hMem
    cases hW : cpiMetaAllowsWrite origMem inv info
    · simp
    · simp only [Bool.not_true, Bool.false_or]
      obtain ⟨-, -, -, r4, -⟩ := hInfoPt info hMem hW
      have hWord : ∀ off : Nat, off + 8 ≤ 32 →
          memReadU64 (commitCpiCalleeWritable origMem inv cs') (info.ownerPtr + UInt64.ofNat off) =
            memReadU64 origMem (info.ownerPtr + UInt64.ofNat off) := fun off hoff =>
        memReadU64_eq_of_8bytes fun k hk => by
          rw [u64_add_assoc info.ownerPtr (UInt64.ofNat off) (UInt64.ofNat k)]
          simpa [UInt64.ofNat_add] using r4 (off + k) (by omega)
      have h0 : memReadU64 (commitCpiCalleeWritable origMem inv cs') info.ownerPtr =
          memReadU64 origMem info.ownerPtr := by
        simpa [u64_add_0] using hWord 0 (by decide)
      have h8 : memReadU64 (commitCpiCalleeWritable origMem inv cs') (info.ownerPtr + 8) =
          memReadU64 origMem (info.ownerPtr + 8) := by
        simpa using hWord 8 (by decide)
      have h16 : memReadU64 (commitCpiCalleeWritable origMem inv cs') (info.ownerPtr + 16) =
          memReadU64 origMem (info.ownerPtr + 16) := by
        simpa using hWord 16 (by decide)
      have h24 : memReadU64 (commitCpiCalleeWritable origMem inv cs') (info.ownerPtr + 24) =
          memReadU64 origMem (info.ownerPtr + 24) := by
        simpa using hWord 24 (by decide)
      have hEqOwn : memEq32Across (commitCpiCalleeWritable origMem inv cs') origMem
          info.ownerPtr info.ownerPtr = true := by
        unfold memEq32Across
        simp [h0, h8, h16, h24]
      simp [hEqOwn]
  · have hZero : ∀ (l : List CpiAccountInfo),
        (∀ info ∈ l, cpiMetaAllowsWrite origMem inv info = true →
          memReadU64 (commitCpiCalleeWritable origMem inv cs') (info.infoPtr + 16) = info.dataLen) →
        cpiTotalDataIncrease origMem (commitCpiCalleeWritable origMem inv cs') inv l = 0 := by
      intro l hl
      induction l with
      | nil => rfl
      | cons info rest ih =>
        have ih' := ih (fun x hx hw => hl x (List.mem_cons_of_mem _ hx) hw)
        unfold cpiTotalDataIncrease
        rw [ih', UInt64.add_zero]
        cases hW : cpiMetaAllowsWrite origMem inv info
        · simp
        · have hLenEq := hl info List.mem_cons_self hW
          simp [hLenEq]
    exact hZero inv.infos (fun info hMem hW => (hInfoPt info hMem hW).2.1)

/-! ### Section 2: Shared SPL Tail & Compiled Core `WithdrawInsurance` / `WithdrawBuffer` -/

/-- Footprint of Core's balance/bucket updates on `dex` (`88..136`) and `subj` (`88..408` of market/portfolio data). -/
def coreWriteFoot (dex subj : AccountView) (x : Ptr) : Prop :=
  inSpan (AccountView.dataPtr dex + 88) 48 x ∨ inSpan (AccountView.dataPtr subj + 88) 320 x

/-- Baseline invariant preserved from Core entry `s` through Core writes to `tokenTransferCheckedSigned`. -/
def CoreBaselineOk (s : SvmState) (dex subj : AccountView) (subjLen : UInt64) : Prop :=
  s.cpiBaselineMem.isSome = true →
    ∃ bmem, s.cpiBaselineMem = some bmem ∧
      cpiDirectDiffValid bmem s.mem s.callerProgramId s.cpiBaselineSlots = true ∧
      (∀ sl ∈ s.cpiBaselineSlots,
        STACK_MEM_HI.toNat ≤ sl.1.toNat ∧
        sl.1.toNat + 88 + (memReadU64 bmem (sl.1 + 80)).toNat < 2 ^ 64 ∧
        ((sl.2 = true ∧ memReadBytes bmem (sl.1 + 40) 32 == s.callerProgramId ∧
            Avoids (sl.1 + 80) 8 (coreWriteFoot dex subj)) ∨
          (spansDisjoint sl.1 (88 + memReadU64 bmem (sl.1 + 80)) dex 224 ∧
           spansDisjoint sl.1 (88 + memReadU64 bmem (sl.1 + 80)) subj (88 + subjLen))))

/-- SPL Token, DEX-vault, and slot disjointness premises for Core's `tokenTransferCheckedSigned` tail. -/
structure CoreSplFacts (s : SvmState) (dex tokProg vaultPda mint destTok : AccountView)
    (amount : UInt64) : Prop where
  handler : s.cpiHandler = defaultCpiHandler
  budget : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC
  directMode : ¬ s.linkedCalleeProgs.contains (pubkeyToBytes splTokenProgId)
  callerLen : s.callerProgramId.length = 32
  dexSpan : inAccMem dex 224
  tokSpan : inAccMem tokProg 88
  vaultSpan : inAccMem vaultPda 253
  mintSpan : inAccMem mint 170
  destSpan : inAccMem destTok 253
  disjDV : spansDisjoint dex 224 vaultPda 253
  disjDM : spansDisjoint dex 224 mint 170
  disjDD : spansDisjoint dex 224 destTok 253
  disjDT : spansDisjoint dex 224 tokProg 88
  disjVD : spansDisjoint vaultPda 253 destTok 253
  disjVM : spansDisjoint vaultPda 253 mint 170
  disjDMt : spansDisjoint destTok 253 mint 170
  disjBal : spansDisjoint (AccountView.dataPtr vaultPda + 64) 8 (AccountView.dataPtr destTok + 64) 8
  tokNonDup : s.mem tokProg = ABI.nonDupMarker
  mintNonDup : s.mem mint = ABI.nonDupMarker
  vaultNonDup : s.mem vaultPda = ABI.nonDupMarker
  tokKey : accKey s tokProg = splTokenProgId
  dexMint : accKey s mint = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint)
  dexVault : accKey s vaultPda = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda)
  destNeVault : accKey s destTok ≠ accKey s vaultPda
  mintNeDest : accKey s mint ≠ accKey s destTok
  vaultNeMint : accKey s vaultPda ≠ accKey s mint
  vaultOwn : accOwner s vaultPda = splTokenProgId
  mintOwn : accOwner s mint = splTokenProgId
  destOwn : accOwner s destTok = splTokenProgId
  vaultSz : s.readU64 (vaultPda + ABI.accDataLenOffset) = 165
  mintSz : s.readU64 (mint + ABI.accDataLenOffset) = 82
  destSz : s.readU64 (destTok + ABI.accDataLenOffset) = 165
  vaultWritable : SplTokenSpecs.accCallerWritable s vaultPda = true
  destWritable : SplTokenSpecs.accCallerWritable s destTok = true
  mintInit : s.mem (AccountView.dataPtr mint + 45) = 1
  mintDec : s.mem (AccountView.dataPtr mint + 44) = s.mem (AccountView.dataPtr dex + DexOff.decimals)
  vaultInit : s.mem (AccountView.dataPtr vaultPda + 108) = 1
  destInit : s.mem (AccountView.dataPtr destTok + 108) = 1
  vaultMint : readPubkey s (AccountView.dataPtr vaultPda) = accKey s mint
  destMint : readPubkey s (AccountView.dataPtr destTok) = accKey s mint
  vaultNN : s.readU32 (AccountView.dataPtr vaultPda + 109) = 0
  destNN : s.readU32 (AccountView.dataPtr destTok + 109) = 0
  vaultAuth : readPubkey s (AccountView.dataPtr vaultPda + 32) = accKey s vaultPda
  noDel : s.readU32 (AccountView.dataPtr vaultPda + 72) ≠ 1 ∨
    readPubkey s (AccountView.dataPtr vaultPda + 76) ≠ accKey s vaultPda
  debit : amount.toNat ≤ (splBalance s vaultPda).toNat
  credit : (splBalance s destTok).toNat + amount.toNat < 2 ^ 64
  slots : ∀ a ∈ [vaultPda, mint, destTok], CallerAccount s a
  pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey s dex) (s.mem (AccountView.dataPtr dex + DexOff.vaultBump)))
    s.callerProgramId = pubkeyToBytes (accKey s vaultPda)
  offCurve : ConcreteIsOffCurvePda (accKey s vaultPda)

private theorem invoke_baseline {s t : SvmState} {ix infos n seeds ns rc : UInt64}
    (run : sysInvokeSignedC ix infos n seeds ns s = .ok rc t) :
    t.cpiBaselineMem = (if s.cpiBaselineMem.isSome then some t.mem else s.cpiBaselineMem) := by
  unfold sysInvokeSignedC at run
  dsimp only at run
  repeat first | split at run | contradiction
  all_goals cases run
  all_goals simp_all

private theorem tokenTransferCheckedSigned_ok_baseline {s t : SvmState} {tok src mint dst auth : AccountView}
    {amt : UInt64} {dec bump : UInt8} {tag : UInt32} {seed : Ptr}
    (h : CPI.tokenTransferCheckedSigned tok src mint dst auth amt dec tag seed bump s = .ok () t)
    (hB : s.cpiBaselineMem.isSome = true) :
    t.cpiBaselineMem = some t.mem := by
  have hDef : CPI.tokenTransferCheckedSigned tok src mint dst auth amt dec tag seed bump s =
      (do
        let sbuf ← stackAlloc 104
        storeU64 sbuf 0 src
        storeU64 sbuf 8 mint
        storeU64 sbuf 16 dst
        storeU64 sbuf 24 auth
        let seedBuf := sbuf + 32
        let seedsArr := sbuf + 40
        let signersArr := sbuf + 88
        storeU32 seedBuf 0 tag
        storeU8 seedBuf 4 bump
        storeU64 seedsArr 0 seedBuf
        storeU64 seedsArr 8 4
        storeU64 seedsArr 16 seed
        storeU64 seedsArr 24 32
        storeU64 seedsArr 32 (seedBuf + 4)
        storeU64 seedsArr 40 1
        storeU64 signersArr 0 seedsArr
        storeU64 signersArr 8 3
        SplTokenSpecs.mirrorExecTransferChecked tok sbuf amt dec signersArr) s := rfl
  rw [hDef] at h
  unfold SplTokenSpecs.mirrorExecTransferChecked at h
  have hWm : ∀ {p a : Ptr} {w sg : UInt8} {u v : SvmState},
      CPI.writeMeta p a w sg u = .ok () v → v.cpiBaselineMem = u.cpiBaselineMem := by
    intro p a w sg u v hm
    unfold CPI.writeMeta storeU64 rawStoreU64 storeU8 rawStoreU8 at hm
    cases hm
    rfl
  have hWi : ∀ {p a : Ptr} {u v : SvmState},
      CPI.writeAccountInfo p a u = .ok () v → v.cpiBaselineMem = u.cpiBaselineMem := by
    intro p a u v hi
    unfold CPI.writeAccountInfo AccountView.dataLen rawLoadU64 rawLoadU8 storeU64 rawStoreU64 storeU8 rawStoreU8 at hi
    cases hi
    rfl
  have hWx : ∀ {p pk mp nm dp dl : UInt64} {u v : SvmState},
      CPI.writeInstruction p pk mp nm dp dl u = .ok () v → v.cpiBaselineMem = u.cpiBaselineMem := by
    intro p pk mp nm dp dl u v hx
    unfold CPI.writeInstruction storeU64 rawStoreU64 at hx
    cases hx
    rfl
  have hSa : ∀ {n : UInt64} {a : Ptr} {u v : SvmState},
      stackAlloc n u = .ok a v → v.cpiBaselineMem = u.cpiBaselineMem := fun h => by
    obtain ⟨-, rfl⟩ := (stackAlloc_ok_iff ..).mp h
    rfl
  have hS64 : ∀ {p o v : UInt64} {u t' : SvmState},
      storeU64 p o v u = .ok () t' → t'.cpiBaselineMem = u.cpiBaselineMem := fun h => by
    obtain rfl := (storeU64_ok_iff ..).mp h
    rfl
  have hS32 : ∀ {p o : UInt64} {v : UInt32} {u t' : SvmState},
      storeU32 p o v u = .ok () t' → t'.cpiBaselineMem = u.cpiBaselineMem := fun h => by
    obtain rfl := (storeU32_ok_iff ..).mp h
    rfl
  have hS8 : ∀ {p o : UInt64} {v : UInt8} {u t' : SvmState},
      storeU8 p o v u = .ok () t' → t'.cpiBaselineMem = u.cpiBaselineMem := fun h => by
    obtain rfl := (storeU8_ok_iff ..).mp h
    rfl
  have hL64 : ∀ {p o r : UInt64} {u t' : SvmState},
      loadU64 p o u = .ok r t' → t'.cpiBaselineMem = u.cpiBaselineMem := fun h => by
    obtain ⟨-, rfl⟩ := (loadU64_ok_iff ..).mp h
    rfl
  simp only [bind_ok_iff, require_ok_iff] at h
  rcases h with ⟨sbuf, s1, h1, _, s2, h2, _, s3, h3, _, s4, h4, _, s5, h5,
    _, s6, h6, _, s7, h7, _, s8, h8, _, s9, h9, _, s10, h10, _, s11, h11,
    _, s12, h12, _, s13, h13, _, s14, h14, _, s15, h15, _, s16, h16, _, s17, h17,
    _, s18, h18, _, s19, h19, buf, s20, h20, _, s21, h21, _, s22, h22, _, s23, h23,
    _, s24, h24, _, s25, h25, _, s26, h26, _, s27, h27,
    _, s28, h28, _, s29, h29, _, s30, h30, _, s31, h31,
    _, s32, h32, rc, s33, h33, -, rfl⟩
  have hPreBase : s32.cpiBaselineMem = s.cpiBaselineMem := by
    rw [hWx h32, hWi h31, hWi h30, hWi h29, hWi h28, hWm h27, hWm h26, hWm h25, hWm h24,
      hS8 h23, hS64 h22, hS8 h21, hSa h20, hL64 h19, hL64 h18, hL64 h17, hL64 h16,
      hS64 h15, hS64 h14, hS64 h13, hS64 h12, hS64 h11, hS64 h10, hS64 h9, hS64 h8,
      hS8 h7, hS32 h6, hS64 h5, hS64 h4, hS64 h3, hS64 h2, hSa h1]
  rw [invoke_baseline h33, hPreBase, hB]
  rfl

private theorem memEqRangeBool_congr_right (len : Nat) (base : UInt64) {bmem m1 m2 : UInt64 → UInt8}
    (hNW : base.toNat + len ≤ 2 ^ 64)
    (hEq : ∀ x : UInt64, base.toNat ≤ x.toNat → x.toNat < base.toNat + len → m1 x = m2 x) :
    memEqRangeBool bmem m1 base len = memEqRangeBool bmem m2 base len := by
  induction len generalizing base with
  | zero => simp [memEqRangeBool]
  | succ n ih =>
    have hCur : m1 base = m2 base := hEq base (Nat.le_refl _) (by omega)
    cases n with
    | zero => simp [memEqRangeBool, hCur]
    | succ m =>
      have hOne : (1 : UInt64).toNat = 1 := rfl
      have h1 : (base + 1).toNat = base.toNat + 1 := by
        refine u64_add_toNat_noWrap ?_
        rw [hOne]
        omega
      have hRec := ih (base + 1) (by omega) fun x hx1 hx2 => hEq x (by omega) (by omega)
      change (bmem base == m1 base && memEqRangeBool bmem m1 (base + 1) (m + 1)) =
        (bmem base == m2 base && memEqRangeBool bmem m2 (base + 1) (m + 1))
      rw [hCur, hRec]

private theorem memStackOr_writeU64_in_dex {s : SvmState} {dex subj : AccountView} {p v : UInt64}
    (hp : p.toNat + 8 ≤ (AccountView.dataPtr dex + 88).toNat + 48)
    (hl : (AccountView.dataPtr dex + 88).toNat ≤ p.toNat)
    (hNW : (AccountView.dataPtr dex + 88).toNat + 48 ≤ 2 ^ 64) :
    MemStackOr s (s.writeU64 p v) (coreWriteFoot dex subj) := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h48 : (48 : UInt64).toNat = 48 := rfl
  intro x hx
  refine mem_writeU64_outside_span _ p x v (by omega) fun hs => hx (.inr ?_)
  unfold coreWriteFoot inSpan at hs ⊢
  exact .inl ⟨by omega, by omega⟩

private theorem memStackOr_writeU64_in_subj {s : SvmState} {dex subj : AccountView} {p v : UInt64}
    (hp : p.toNat + 8 ≤ (AccountView.dataPtr subj + 88).toNat + 320)
    (hl : (AccountView.dataPtr subj + 88).toNat ≤ p.toNat)
    (hNW : (AccountView.dataPtr subj + 88).toNat + 320 ≤ 2 ^ 64) :
    MemStackOr s (s.writeU64 p v) (coreWriteFoot dex subj) := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h320 : (320 : UInt64).toNat = 320 := rfl
  intro x hx
  refine mem_writeU64_outside_span _ p x v (by omega) fun hs => hx (.inr ?_)
  unfold coreWriteFoot inSpan at hs ⊢
  exact .inr ⟨by omega, by omega⟩

private theorem coreWriteFoot_avoids_sub {dex subj a : AccountView} {sz : UInt64} {subjLen : UInt64}
    (_ha : STACK_MEM_HI.toNat ≤ a.toNat)
    (_haNW : a.toNat + sz.toNat < 2 ^ 64)
    (hDex : inAccMem dex 224) (hSubj : inAccMem subj (88 + subjLen.toNat)) (hSubjGe : 408 ≤ subjLen.toNat)
    (dD : spansDisjoint dex 224 a sz) (dS : spansDisjoint subj (88 + subjLen) a sz) :
    Avoids a sz (coreWriteFoot dex subj) := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h48 : (48 : UInt64).toNat = 48 := rfl
  have h224 : (224 : UInt64).toNat = 224 := rfl
  have h320 : (320 : UInt64).toNat = 320 := rfl
  have hD2 := hDex.2
  have hS2 := hSubj.2
  have hDD : (AccountView.dataPtr dex + 88).toNat = dex.toNat + 176 := by
    have hD := dataPtr_toNat_of_lt (a := dex) (by omega)
    rw [u64_add_toNat_noWrap (by
        rw [hD, h88]
        omega), hD, h88]
  have hSD : (AccountView.dataPtr subj + 88).toNat = subj.toNat + 176 := by
    have hS := dataPtr_toNat_of_lt (a := subj) (by omega)
    rw [u64_add_toNat_noWrap (by
        rw [hS, h88]
        omega), hS, h88]
  have hEq : (88 + subjLen).toNat = 88 + subjLen.toNat :=
    u64_add_toNat_noWrap (by
        rw [h88]
        omega)
  intro x hx hw
  unfold inSpan at hx
  rcases hw with hw | hw
  · unfold inSpan at hw
    rcases dD with h | h
    · omega
    · omega
  · unfold inSpan at hw
    rcases dS with h | h
    · omega
    · omega

private theorem coreWriteFoot_avoids_dexPrefix {dex subj base sz : UInt64} {subjLen : UInt64}
    (hDex : inAccMem dex 224) (hLo : dex.toNat ≤ base.toNat) (hHi : base.toNat + sz.toNat ≤ dex.toNat + 176)
    (hSubj : inAccMem subj (88 + subjLen.toNat)) (hSubjGe : 408 ≤ subjLen.toNat)
    (dDS : spansDisjoint dex 224 subj (88 + subjLen)) :
    Avoids base sz (coreWriteFoot dex subj) := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h48 : (48 : UInt64).toNat = 48 := rfl
  have h224 : (224 : UInt64).toNat = 224 := rfl
  have h320 : (320 : UInt64).toNat = 320 := rfl
  have hD2 := hDex.2
  have hS2 := hSubj.2
  have hDD : (AccountView.dataPtr dex + 88).toNat = dex.toNat + 176 := by
    have hD := dataPtr_toNat_of_lt (a := dex) (by omega)
    rw [u64_add_toNat_noWrap (by
        rw [hD, h88]
        omega), hD, h88]
  have hSD : (AccountView.dataPtr subj + 88).toNat = subj.toNat + 176 := by
    have hS := dataPtr_toNat_of_lt (a := subj) (by omega)
    rw [u64_add_toNat_noWrap (by
        rw [hS, h88]
        omega), hS, h88]
  have hEq : (88 + subjLen).toNat = 88 + subjLen.toNat :=
    u64_add_toNat_noWrap (by
        rw [h88]
        omega)
  intro x hx hw
  unfold inSpan at hx
  rcases hw with hw | hw
  · unfold inSpan at hw
    omega
  · unfold inSpan at hw
    rcases dDS with h | h
    · omega
    · omega

private theorem core_spl_tail_succeeds {s sW : SvmState} {dex subj tokProg vaultPda mint destTok : AccountView}
    {amount : UInt64} {subjLen : UInt64}
    (spl : CoreSplFacts s dex tokProg vaultPda mint destTok amount)
    (hSubjSpan : inAccMem subj (88 + subjLen.toNat)) (hSubjGe : 408 ≤ subjLen.toNat)
    (hDisjSD : spansDisjoint subj (88 + subjLen) dex 224)
    (hDisjSV : spansDisjoint subj (88 + subjLen) vaultPda 253)
    (hDisjSM : spansDisjoint subj (88 + subjLen) mint 170)
    (hDisjSDt : spansDisjoint subj (88 + subjLen) destTok 253)
    (hDisjST : spansDisjoint subj (88 + subjLen) tokProg 88)
    (hFrame : MemStackOr s sW (coreWriteFoot dex subj))
    (hCpi : sW.cpiHandler = s.cpiHandler) (hAlloc : sW.txDataAllocated = s.txDataAllocated)
    (hCid : sW.callerProgramId = s.callerProgramId)
    (hPriv : sW.callerSlotPrivileges = s.callerSlotPrivileges)
    (hBase : sW.cpiBaselineMem = s.cpiBaselineMem)
    (hSlots : sW.cpiBaselineSlots = s.cpiBaselineSlots)
    (hLinked : sW.linkedCalleeProgs = s.linkedCalleeProgs)
    (hBaseOk : CoreBaselineOk s dex subj subjLen)
    (hRoom : StackRoom sW 449) :
    ∃ s', CPI.tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda amount
        (s.mem (AccountView.dataPtr dex + DexOff.decimals))
        TAG_DEX_VAULT (AccountView.keyPtr dex) (s.mem (AccountView.dataPtr dex + DexOff.vaultBump)) sW = .ok () s' ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      MemStackOr sW s' (transferBalanceWrites vaultPda destTok) ∧
      (s.cpiBaselineMem.isSome = true → s'.cpiBaselineMem = some s'.mem) := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h170 : (170 : UInt64).toNat = 170 := rfl
  have h176 : (176 : UInt64).toNat = 176 := rfl
  have h253 : (253 : UInt64).toNat = 253 := rfl
  have avA : ∀ a ∈ [vaultPda, mint, destTok, tokProg], ∀ sz : UInt64,
      (a = vaultPda ∧ sz = 253 ∨ a = mint ∧ sz = 170 ∨ a = destTok ∧ sz = 253 ∨ a = tokProg ∧ sz = 88) →
      Avoids a sz (coreWriteFoot dex subj) := by
    intro a _ sz hsz
    rcases hsz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact coreWriteFoot_avoids_sub spl.vaultSpan.1 spl.vaultSpan.2 spl.dexSpan hSubjSpan hSubjGe
        spl.disjDV (by simpa only [spansDisjoint, or_comm] using hDisjSV)
    · exact coreWriteFoot_avoids_sub spl.mintSpan.1 spl.mintSpan.2 spl.dexSpan hSubjSpan hSubjGe
        spl.disjDM (by simpa only [spansDisjoint, or_comm] using hDisjSM)
    · exact coreWriteFoot_avoids_sub spl.destSpan.1 spl.destSpan.2 spl.dexSpan hSubjSpan hSubjGe
        spl.disjDD (by simpa only [spansDisjoint, or_comm] using hDisjSDt)
    · exact coreWriteFoot_avoids_sub spl.tokSpan.1 spl.tokSpan.2 spl.dexSpan hSubjSpan hSubjGe
        spl.disjDT (by simpa only [spansDisjoint, or_comm] using hDisjST)
  have keepV : AccMemUnchanged sW s vaultPda 253 := fun x hx =>
    (hFrame.accMemUnchanged ⟨spl.vaultSpan.1, by
        have := spl.vaultSpan.2
        omega⟩
      (avA vaultPda (by simp) 253 (Or.inl ⟨rfl, rfl⟩)) x hx).symm
  have keepM : AccMemUnchanged sW s mint 170 := fun x hx =>
    (hFrame.accMemUnchanged ⟨spl.mintSpan.1, by
        have := spl.mintSpan.2
        omega⟩
      (avA mint (by simp) 170 (Or.inr (Or.inl ⟨rfl, rfl⟩))) x hx).symm
  have keepD : AccMemUnchanged sW s destTok 253 := fun x hx =>
    (hFrame.accMemUnchanged ⟨spl.destSpan.1, by
        have := spl.destSpan.2
        omega⟩
      (avA destTok (by simp) 253 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) x hx).symm
  have keepT : AccMemUnchanged sW s tokProg 88 := fun x hx =>
    (hFrame.accMemUnchanged ⟨spl.tokSpan.1, by
        have := spl.tokSpan.2
        omega⟩
      (avA tokProg (by simp) 88 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) x hx).symm
  have keepA : AccMemUnchanged sW s vaultPda 88 := fun x hx => by
    unfold inSpan at hx
    exact keepV x ⟨hx.1, by omega⟩
  have keepDex176 : AccMemUnchanged sW s dex 176 := fun x hx =>
    (hFrame.accMemUnchanged ⟨spl.dexSpan.1, by
        have := spl.dexSpan.2
        omega⟩
      (coreWriteFoot_avoids_dexPrefix (base := dex) (sz := 176) spl.dexSpan (Nat.le_refl _) (Nat.le_refl _)
        hSubjSpan hSubjGe (by simpa only [spansDisjoint, or_comm] using hDisjSD)) x hx).symm
  obtain ⟨kT, kV, kM, kD, kA, oV, oM, oD, zV, zM, zD, wV, wD, mI, mDec, vS, dS, vM, dM, vA, vP, vN, dN,
      vDel, bV, bD⟩ :=
    SplTransport.acct_reads keepT keepV keepM keepD keepA
      spl.tokSpan spl.vaultSpan spl.mintSpan spl.destSpan ⟨spl.vaultSpan.1, by
          have := spl.vaultSpan.2
          omega⟩
  have hDD := dataPtr_toNat_of_lt (a := dex) (by
      have := spl.dexSpan.2
      omega)
  have hKeyOff : ABI.accKeyOffset.toNat = 8 := rfl
  have hKeyDex : accKey sW dex = accKey s dex := by
    have hD8 : (AccountView.keyPtr dex).toNat = dex.toNat + 8 :=
      u64_add_toNat_noWrap (by
          have := spl.dexSpan.2
          omega)
    refine readPubkey_eq_of_memEqRange (by
        have := spl.dexSpan.2
        omega) fun x hx => ?_
    unfold inSpan at hx
    exact keepDex176 x ⟨by omega, by omega⟩
  have dexByte : ∀ off : UInt64, off.toNat < 88 →
      sW.mem (AccountView.dataPtr dex + off) = s.mem (AccountView.dataPtr dex + off) := fun off hoff =>
    keepDex176 (AccountView.dataPtr dex + off) (by
      have := u64_add_toNat_noWrap (a := AccountView.dataPtr dex) (b := off) (by
          have := spl.dexSpan.2
          omega)
      exact ⟨by omega, by omega⟩)
  have hWrEq : ∀ a ∈ [vaultPda, destTok], SplTokenSpecs.accCallerWritable sW a =
      SplTokenSpecs.accCallerWritable s a := by
    intro a ha
    unfold SplTokenSpecs.accCallerWritable
    rw [hPriv]
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [wV]
    · rw [List.mem_singleton.mp ha, wD]
  have hBaseW : sW.cpiBaselineMem.isSome = true →
      cpiDirectDiffValid (sW.cpiBaselineMem.getD sW.mem) sW.mem sW.callerProgramId sW.cpiBaselineSlots = true ∧
      ∀ sl ∈ sW.cpiBaselineSlots, STACK_MEM_HI.toNat ≤ sl.1.toNat ∧
        sl.1.toNat + 88 + (memReadU64 (sW.cpiBaselineMem.getD sW.mem) (sl.1 + 80)).toNat < 2 ^ 64 := by
    intro hSome
    rw [hBase] at hSome
    obtain ⟨bmem, hbEq, hValidS, hAllSl⟩ := hBaseOk hSome
    rw [hBase, hbEq]
    dsimp only [Option.getD]
    rw [hCid, hSlots]
    refine ⟨?_, fun sl hsl => ⟨(hAllSl sl hsl).1, (hAllSl sl hsl).2.1⟩⟩
    unfold cpiDirectDiffValid at hValidS ⊢
    rw [List.all_eq_true] at hValidS ⊢
    intro sl hsl
    have hsOk := hValidS sl hsl
    obtain ⟨hSlLo, hSlNW, hCase⟩ := hAllSl sl hsl
    have h80c : (80 : UInt64).toNat = 80 := rfl
    rcases hCase with ⟨hWTrue, hOwnEq, hAv80⟩ | ⟨hDjD, hDjS⟩
    · have hSl80 : (sl.1 + 80).toNat = sl.1.toNat + 80 := by
        refine u64_add_toNat_noWrap ?_
        rw [h80c]
        omega
      have hLenEq : memReadU64 sW.mem (sl.1 + 80) = memReadU64 s.mem (sl.1 + 80) := by
        refine memReadU64_eq_of_8bytes fun k _ => ?_
        have hkNat : (UInt64.ofNat k).toNat = k := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hk8 : (sl.1 + 80 + UInt64.ofNat k).toNat = sl.1.toNat + 80 + k := by
          refine u64_add_toNat_noWrap ?_ |>.trans ?_
          · rw [hSl80, hkNat]
            omega
          · rw [hSl80, hkNat]
        exact (hFrame.accMemUnchanged ⟨by
            rw [hSl80]
            omega, by
            rw [hSl80, h8]
            omega⟩
          hAv80 _ ⟨by omega, by omega⟩).symm
      dsimp only at hsOk ⊢
      simp only [hWTrue, Bool.not_true, Bool.false_eq_true, hOwnEq, ↓reduceIte, hLenEq] at hsOk ⊢
      exact hsOk
    · have hEqS : (88 + memReadU64 bmem (sl.1 + 80)).toNat = 88 + (memReadU64 bmem (sl.1 + 80)).toNat := by
        refine u64_add_toNat_noWrap ?_
        rw [h88]
        omega
      have hAv : Avoids sl.1 (88 + memReadU64 bmem (sl.1 + 80)) (coreWriteFoot dex subj) := by
        have hAv0 := coreWriteFoot_avoids_sub hSlLo (by
            rw [hEqS]
            omega) spl.dexSpan hSubjSpan hSubjGe
          (by simpa only [spansDisjoint, or_comm] using hDjD)
          (by simpa only [spansDisjoint, or_comm] using hDjS)
        intro x hx hw
        unfold inSpan at hx
        exact hAv0 x ⟨hx.1, by omega⟩ hw
      have hKeepSl : AccMemUnchanged sW s sl.1 (88 + memReadU64 bmem (sl.1 + 80)) := fun x hx =>
        (hFrame.accMemUnchanged ⟨hSlLo, by
            rw [hEqS]
            omega⟩ hAv x hx).symm
      have h40c : (40 : UInt64).toNat = 40 := rfl
      have h72c : (72 : UInt64).toNat = 72 := rfl
      have h40 : memEqRangeBool bmem sW.mem (sl.1 + 40) 32 = memEqRangeBool bmem s.mem (sl.1 + 40) 32 := by
        have h40NW : (sl.1 + 40).toNat = sl.1.toNat + 40 := by
          refine u64_add_toNat_noWrap ?_
          rw [h40c]
          omega
        exact memEqRangeBool_congr_right 32 (sl.1 + 40) (by omega) fun x hx1 hx2 =>
          hKeepSl x ⟨by omega, by omega⟩
      have h72 : memReadU64 sW.mem (sl.1 + 72) = memReadU64 s.mem (sl.1 + 72) := by
        have h72NW : (sl.1 + 72).toNat = sl.1.toNat + 72 := by
          refine u64_add_toNat_noWrap ?_
          rw [h72c]
          omega
        exact memReadU64_eq_of_8bytes fun k _ => by
          have hkNat : (UInt64.ofNat k).toNat = k := by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          have hkNW : (sl.1 + 72 + UInt64.ofNat k).toNat = sl.1.toNat + 72 + k := by
            refine (u64_add_toNat_noWrap ?_).trans ?_
            · rw [h72NW, hkNat]
              omega
            · rw [h72NW, hkNat]
          exact hKeepSl _ ⟨by omega, by omega⟩
      have h80 : memReadU64 sW.mem (sl.1 + 80) = memReadU64 s.mem (sl.1 + 80) := by
        have h80NW : (sl.1 + 80).toNat = sl.1.toNat + 80 := by
          refine u64_add_toNat_noWrap ?_
          rw [h80c]
          omega
        exact memReadU64_eq_of_8bytes fun k _ => by
          have hkNat : (UInt64.ofNat k).toNat = k := by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          have hkNW : (sl.1 + 80 + UInt64.ofNat k).toNat = sl.1.toNat + 80 + k := by
            refine (u64_add_toNat_noWrap ?_).trans ?_
            · rw [h80NW, hkNat]
              omega
            · rw [h80NW, hkNat]
          exact hKeepSl _ ⟨by omega, by omega⟩
      have h88b : memEqRangeBool bmem sW.mem (sl.1 + 88) (memReadU64 bmem (sl.1 + 80)).toNat =
          memEqRangeBool bmem s.mem (sl.1 + 88) (memReadU64 bmem (sl.1 + 80)).toNat := by
        have h88NW : (sl.1 + 88).toNat = sl.1.toNat + 88 := by
          refine u64_add_toNat_noWrap ?_
          rw [h88]
          omega
        exact memEqRangeBool_congr_right _ (sl.1 + 88) (by omega) fun x hx1 hx2 =>
          hKeepSl x ⟨by omega, by omega⟩
      dsimp only at hsOk ⊢
      rw [h40, h72, h80, h88b]
      exact hsOk
  have hInp : TransferInputsGeneral sW tokProg vaultPda mint destTok vaultPda amount
      (s.mem (AccountView.dataPtr dex + DexOff.decimals)) :=
    { handler := hCpi.trans spl.handler
      budget := hAlloc.symm ▸ spl.budget
      tokenSpan := spl.tokSpan, sourceSpan := spl.vaultSpan, mintSpan := spl.mintSpan
      destSpan := spl.destSpan, authoritySpan := ⟨spl.vaultSpan.1, by
          have := spl.vaultSpan.2
          omega⟩
      tokenKey := kT.trans spl.tokKey
      sourceOwner := oV.trans spl.vaultOwn
      mintOwner := oM.trans spl.mintOwn
      destOwner := oD.trans spl.destOwn
      sourceSize := zV.trans spl.vaultSz
      mintSize := zM.trans spl.mintSz
      destSize := zD.trans spl.destSz
      sourceWritable := (hWrEq vaultPda (by simp)).trans spl.vaultWritable
      destWritable := (hWrEq destTok (by simp)).trans spl.destWritable
      mintInitialized := mI.trans spl.mintInit
      mintDecimals := mDec.trans spl.mintDec
      sourceInitialized := vS.trans spl.vaultInit
      destInitialized := dS.trans spl.destInit
      sourceMint := vM.trans (spl.vaultMint.trans kM.symm)
      destMint := dM.trans (spl.destMint.trans kM.symm)
      sourceNonNative := vN.trans spl.vaultNN
      destNonNative := dN.trans spl.destNN
      sourceAuthority := vA.trans (spl.vaultAuth.trans kA.symm)
      noMatchingDelegate := by
        rw [vDel, vP, kA]
        exact spl.noDel
      distinct := by
          rw [kV, kD]
          exact spl.destNeVault.symm
      mintDistinct := by
          rw [kM, kD]
          exact spl.mintNeDest
      srcMintDistinct := by
          rw [kV, kM]
          exact spl.vaultNeMint
      authCanonical := ⟨fun _ => rfl, fun h => absurd ((kA.symm.trans h).trans kD) spl.destNeVault.symm,
        fun h => absurd ((kA.symm.trans h).trans kM) spl.vaultNeMint⟩
      balanceDisjoint := spl.disjBal, srcDstDisjoint := spl.disjVD
      srcMintDisjoint := spl.disjVM, dstMintDisjoint := spl.disjDMt
      debit := bV.symm ▸ spl.debit
      credit := bD.symm ▸ spl.credit
      baseline := hBaseW
      directMode := hLinked ▸ spl.directMode
      callerSlots := fun a ha => by
        have hIn3 : a ∈ [vaultPda, mint, destTok] := by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha ⊢
          rcases ha with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact Or.inl h
        have hCa := spl.slots a hIn3
        unfold CallerAccount at hCa ⊢
        rw [hPriv]
        exact hCa }
  have hSeedSpan : inAccMem (AccountView.keyPtr dex) 32 := by
    have hD8 : (AccountView.keyPtr dex).toNat = dex.toNat + 8 :=
      u64_add_toNat_noWrap (by
          have := spl.dexSpan.2
          omega)
    exact ⟨by
        have := spl.dexSpan.1
        omega, by
        have := spl.dexSpan.2
        omega⟩
  have hPdaW : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (readPubkey sW (AccountView.keyPtr dex))
        (s.mem (AccountView.dataPtr dex + DexOff.vaultBump))) sW.callerProgramId =
      pubkeyToBytes (accKey sW vaultPda) := by
    rw [hCid, kV]
    exact (congrArg (fun k => pdaDerive (pda3SeedsBytes TAG_DEX_VAULT k _) s.callerProgramId)
      hKeyDex).trans spl.pda
  obtain ⟨s', hRun, hPost⟩ := tokenTransferCheckedSigned_exec_ok_general hInp hRoom hSeedSpan
    (hCid ▸ spl.callerLen) hPdaW (kV.symm ▸ spl.offCurve)
  refine ⟨s', hRun, hPost.sourceBalance.trans (congrArg (· - amount) bV),
    hPost.destBalance.trans (congrArg (· + amount) bD), hPost.memory,
    fun hSome => tokenTransferCheckedSigned_ok_baseline hRun (hBase ▸ hSome)⟩

private theorem core_checkOwnedMagic_ok {acc : AccountView} {progId : Ptr} {exactLen : UInt64} {magic : UInt32}
    {err : UInt64} {s : SvmState} (hO : accOwner s acc = readPubkey s progId)
    (hL : s.readU64 (acc + ABI.accDataLenOffset) = exactLen) (hM : s.readU32 (AccountView.dataPtr acc + 0) = magic) :
    LeanSVM.Verify.checkOwnedMagic acc progId exactLen magic err s = .ok () s :=
  bind_step (fwd_checkOwned acc progId exactLen s hO hL).run
    (fwd_checkMagic acc magic err s (by simpa only [u64_add_0] using! hM)).run

private theorem core_checkDexVaultAndMint_ok {dex mint vaultPda tokProg : AccountView} {s : SvmState}
    (hT : s.mem tokProg = ABI.nonDupMarker) (hM : s.mem mint = ABI.nonDupMarker)
    (hV : s.mem vaultPda = ABI.nonDupMarker) (hTok : accKey s tokProg = splTokenProgId)
    (hMint : accKey s mint = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint))
    (hVault : accKey s vaultPda = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda))
    (hMintOwn : accOwner s mint = accKey s tokProg)
    (hVaultOwn : accOwner s vaultPda = accKey s tokProg) :
    Core.Kernels.checkDexVaultAndMint (AccountView.dataPtr dex) mint vaultPda tokProg s = .ok () s :=
  bind_step ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hT, rfl⟩)
    (bind_step ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hM, rfl⟩)
    (bind_step ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hV, rfl⟩)
    (bind_step ((TypedVaultSpecs.kernel_checkToken_iff _ _ _).mpr ⟨Or.inl hTok, rfl⟩)
    (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hMint, rfl⟩)
    (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hVault, rfl⟩)
    (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hMintOwn, rfl⟩)
      ((requireKeyEq_ok_iff ..).mpr ⟨hVaultOwn, rfl⟩)))))))

private theorem core_pubkeyIsZero_false {p : Ptr} {s : SvmState} (h : readPubkey s p ≠ Pubkey.zero) :
    Core.Kernels.pubkeyIsZero p s = .ok false s :=
  (fwd_pubkeyIsZero_false p s h).run

private theorem core_dex_spl_tail {s s1 : SvmState} {dex subj tokProg vaultPda mint destTok : AccountView}
    {subjOff subjLen dTotOff amount err1 err2 : UInt64}
    (spl : CoreSplFacts s dex tokProg vaultPda mint destTok amount)
    (hSubjSpan : inAccMem subj (88 + subjLen.toNat)) (hSubjGe : 408 ≤ subjLen.toNat)
    (hSubjOff : 88 ≤ subjOff.toNat ∧ subjOff.toNat + 8 ≤ 408)
    (hDTotOff : 96 ≤ dTotOff.toNat ∧ dTotOff.toNat + 8 ≤ 136)
    (hDisjSD : spansDisjoint subj (88 + subjLen) dex 224)
    (hDisjSV : spansDisjoint subj (88 + subjLen) vaultPda 253)
    (hDisjSM : spansDisjoint subj (88 + subjLen) mint 170)
    (hDisjSDt : spansDisjoint subj (88 + subjLen) destTok 253)
    (hDisjST : spansDisjoint subj (88 + subjLen) tokProg 88)
    (hFrame1 : MemStackOr s s1 (inSpan (AccountView.dataPtr subj + subjOff) 8))
    (hCpi1 : s1.cpiHandler = s.cpiHandler) (hAlloc1 : s1.txDataAllocated = s.txDataAllocated)
    (hCid1 : s1.callerProgramId = s.callerProgramId)
    (hPriv1 : s1.callerSlotPrivileges = s.callerSlotPrivileges)
    (hBase1 : s1.cpiBaselineMem = s.cpiBaselineMem)
    (hSlots1 : s1.cpiBaselineSlots = s.cpiBaselineSlots)
    (hLinked1 : s1.linkedCalleeProgs = s.linkedCalleeProgs)
    (hBaseOk : CoreBaselineOk s dex subj subjLen)
    (hDTotGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + dTotOff)).toNat)
    (hVBalGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat)
    (hRoom1 : StackRoom s1 449) :
    ∃ s',
      (do
        let _ ← LeanSVM.subU64At (AccountView.dataPtr dex) dTotOff amount err1
        let _ ← LeanSVM.subU64At (AccountView.dataPtr dex) DexOff.vaultBalance amount err2
        let dec ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
        let bump ← loadU8 (AccountView.dataPtr dex) DexOff.vaultBump
        CPI.tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda amount dec
          TAG_DEX_VAULT (AccountView.keyPtr dex) bump) s1 = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr subj + subjOff) = s1.readU64 (AccountView.dataPtr subj + subjOff) ∧
      s'.readU64 (AccountView.dataPtr dex + dTotOff) = s.readU64 (AccountView.dataPtr dex + dTotOff) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      MemStackOr s s' (fun x => inSpan (AccountView.dataPtr subj + subjOff) 8 x ∨
        inSpan (AccountView.dataPtr dex + dTotOff) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x ∨
        transferBalanceWrites vaultPda destTok x) ∧
      (s.cpiBaselineMem.isSome = true → s'.cpiBaselineMem = some s'.mem) := by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h48 : (48 : UInt64).toNat = 48 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h136 : (136 : UInt64).toNat = 136 := rfl
  have hVb8 : DexOff.vaultBalance.toNat = 88 := rfl
  have h224 : (224 : UInt64).toNat = 224 := rfl
  have h253 : (253 : UInt64).toNat = 253 := rfl
  have h320 : (320 : UInt64).toNat = 320 := rfl
  have hDx1 := spl.dexSpan.1
  have hDx2 := spl.dexSpan.2
  have hSb1 := hSubjSpan.1
  have hSb2 := hSubjSpan.2
  have hDD := dataPtr_toNat_of_lt (a := dex) (by omega)
  have hSD := dataPtr_toNat_of_lt (a := subj) (by omega)
  have hSubjPt : (AccountView.dataPtr subj + subjOff).toNat = (AccountView.dataPtr subj).toNat + subjOff.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hDTotPt : (AccountView.dataPtr dex + dTotOff).toNat = (AccountView.dataPtr dex).toNat + dTotOff.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hDVBPt : (AccountView.dataPtr dex + DexOff.vaultBalance).toNat =
      (AccountView.dataPtr dex).toNat + DexOff.vaultBalance.toNat :=
    u64_add_toNat_noWrap (by
        rw [hVb8]
        omega)
  have hEqS : (88 + subjLen).toNat = 88 + subjLen.toNat := u64_add_toNat_noWrap (by
      rw [h88]
      omega)
  have hDisjSD' := hDisjSD
  have hDisjSV' := hDisjSV
  have hDisjSDt' := hDisjSDt
  have hDisjDV' := spl.disjDV
  have hDisjDD' := spl.disjDD
  unfold spansDisjoint at hDisjSD' hDisjSV' hDisjSDt' hDisjDV' hDisjDD'
  have hSubjAvoidDex : ∀ (p sz : UInt64), (AccountView.dataPtr dex).toNat ≤ p.toNat →
      p.toNat + sz.toNat ≤ dex.toNat + 224 →
      Avoids p sz (inSpan (AccountView.dataPtr subj + subjOff) 8) := by
    intro p sz hp1 hp2 x hx hw
    unfold inSpan at hx hw
    rcases hDisjSD' with hd | hd
    · omega
    · omega
  have hDTot1 : s1.readU64 (AccountView.dataPtr dex + dTotOff) = s.readU64 (AccountView.dataPtr dex + dTotOff) :=
    readU64_outside_writes hFrame1 ⟨by omega, by omega⟩
      (hSubjAvoidDex _ 8 (by omega) (by omega))
  have hDVB1 : s1.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
      s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) :=
    readU64_outside_writes hFrame1 ⟨by omega, by omega⟩
      (hSubjAvoidDex _ 8 (by omega) (by omega))
  let s2 := s1.writeU64 (AccountView.dataPtr dex + dTotOff) (s.readU64 (AccountView.dataPtr dex + dTotOff) - amount)
  have hStep2 : LeanSVM.subU64At (AccountView.dataPtr dex) dTotOff amount err1 s1 =
      .ok (s.readU64 (AccountView.dataPtr dex + dTotOff) - amount) s2 := by
    have h := (fwd_subU64AtErr (AccountView.dataPtr dex) dTotOff amount err1 s1
      (hDTot1.symm ▸ hDTotGe) (by omega)).run
    simpa only [hDTot1] using h
  have hDisjDTotVb : spansDisjoint (AccountView.dataPtr dex + dTotOff) 8
      (AccountView.dataPtr dex + DexOff.vaultBalance) 8 := by
    unfold spansDisjoint
    right
    rw [hDVBPt, hDTotPt, hVb8, h8]
    omega
  have hDVB2 : s2.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
      s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) := by
    rw [← hDVB1]
    exact readU64_writeU64_disjoint_span s1 (AccountView.dataPtr dex + dTotOff)
      (AccountView.dataPtr dex + DexOff.vaultBalance) _ (by omega) (by omega) hDisjDTotVb
  let s3 := s2.writeU64 (AccountView.dataPtr dex + DexOff.vaultBalance)
    (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount)
  have hStep3 : LeanSVM.subU64At (AccountView.dataPtr dex) DexOff.vaultBalance amount err2 s2 =
      .ok (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount) s3 := by
    have h := (fwd_subU64AtErr (AccountView.dataPtr dex) DexOff.vaultBalance amount err2 s2
      (hDVB2.symm ▸ hVBalGe) (by omega)).run
    simpa only [hDVB2] using h
  have hFr12 : MemStackOr s1 s2 (inSpan (AccountView.dataPtr dex + dTotOff) 8) :=
    memStackOr_writeU64 _ (by omega)
  have hFr23 : MemStackOr s2 s3 (inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8) :=
    memStackOr_writeU64 _ (by omega)
  have hExactPre : MemStackOr s s3 (fun x => inSpan (AccountView.dataPtr subj + subjOff) 8 x ∨
      inSpan (AccountView.dataPtr dex + dTotOff) 8 x ∨
      inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x) :=
    (hFrame1.trans (hFr12.trans hFr23)).weaken fun x hx => by
      rcases hx with h | (h | h)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
  have hCorePre : MemStackOr s s3 (coreWriteFoot dex subj) :=
    hExactPre.weaken fun x hx => by
      unfold coreWriteFoot inSpan
      unfold inSpan at hx
      rcases hx with h | h | h
      · exact .inr ⟨by
          rw [u64_add_toNat_noWrap (by
              rw [h88]
              omega)]
          omega,
          by
              rw [u64_add_toNat_noWrap (by
                  rw [h88]
                  omega), h320]
              omega⟩
      · exact .inl ⟨by
          rw [u64_add_toNat_noWrap (by
              rw [h88]
              omega)]
          omega,
          by
              rw [u64_add_toNat_noWrap (by
                  rw [h88]
                  omega), h48]
              omega⟩
      · exact .inl ⟨by
          rw [u64_add_toNat_noWrap (by
              rw [h88]
              omega)]
          omega,
          by
              rw [u64_add_toNat_noWrap (by
                  rw [h88]
                  omega), h48]
              omega⟩
  have hDecNW : (AccountView.dataPtr dex + DexOff.decimals).toNat = (AccountView.dataPtr dex).toNat + 6 :=
    u64_add_toNat_noWrap (by
        have : DexOff.decimals.toNat = 6 := rfl
        omega)
  have hBmpNW : (AccountView.dataPtr dex + DexOff.vaultBump).toNat = (AccountView.dataPtr dex).toNat + 5 :=
    u64_add_toNat_noWrap (by
        have : DexOff.vaultBump.toNat = 5 := rfl
        omega)
  have hDec : s3.mem (AccountView.dataPtr dex + DexOff.decimals) = s.mem (AccountView.dataPtr dex + DexOff.decimals) :=
    readU8_outside_writes hCorePre ⟨by omega, by omega⟩
      (coreWriteFoot_avoids_dexPrefix spl.dexSpan (by omega) (by omega) hSubjSpan hSubjGe
        (spansDisjoint_symm hDisjSD))
  have hBmp : s3.mem (AccountView.dataPtr dex + DexOff.vaultBump) =
      s.mem (AccountView.dataPtr dex + DexOff.vaultBump) :=
    readU8_outside_writes hCorePre ⟨by omega, by omega⟩
      (coreWriteFoot_avoids_dexPrefix spl.dexSpan (by omega) (by omega) hSubjSpan hSubjGe
        (spansDisjoint_symm hDisjSD))
  obtain ⟨s', hSplRun, hVBal', hDBal', hTailFr, hBase'⟩ :=
    core_spl_tail_succeeds spl hSubjSpan hSubjGe
      hDisjSD hDisjSV hDisjSM hDisjSDt hDisjST hCorePre
      hCpi1 hAlloc1 hCid1 hPriv1 hBase1 hSlots1 hLinked1 hBaseOk hRoom1
  have hRunAll :
      (do
        let _ ← LeanSVM.subU64At (AccountView.dataPtr dex) dTotOff amount err1
        let _ ← LeanSVM.subU64At (AccountView.dataPtr dex) DexOff.vaultBalance amount err2
        let dec ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
        let bump ← loadU8 (AccountView.dataPtr dex) DexOff.vaultBump
        CPI.tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda amount dec
          TAG_DEX_VAULT (AccountView.keyPtr dex) bump) s1 = .ok () s' := by
    refine bind_step hStep2 (bind_step hStep3 ?_)
    refine bind_step ((loadU8_ok_iff ..).mpr ⟨rfl, rfl⟩) (bind_step ((loadU8_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_)
    dsimp only [SvmState.readU8]
    rw [hDec, hBmp]
    exact hSplRun
  have hAvTailDex : Avoids (AccountView.dataPtr dex) 136 (transferBalanceWrites vaultPda destTok) := by
    intro x hx hw
    unfold inSpan at hx
    unfold transferBalanceWrites inSpan at hw
    have hV64 : (AccountView.dataPtr vaultPda + 64).toNat = vaultPda.toNat + 152 := by
      have hV2 := spl.vaultSpan.2
      have hVD := dataPtr_toNat_of_lt (a := vaultPda) (by omega)
      have h64 : (64 : UInt64).toNat = 64 := rfl
      rw [u64_add_toNat_noWrap (by omega), hVD, h64]
    have hD64 : (AccountView.dataPtr destTok + 64).toNat = destTok.toNat + 152 := by
      have hD2 := spl.destSpan.2
      have hDD2 := dataPtr_toNat_of_lt (a := destTok) (by omega)
      have h64 : (64 : UInt64).toNat = 64 := rfl
      rw [u64_add_toNat_noWrap (by omega), hDD2, h64]
    rcases hw with hw | hw
    · rcases hDisjDV' with h | h
      · exact absurd hx (by omega)
      · exact absurd hx (by omega)
    · rcases hDisjDD' with h | h
      · exact absurd hx (by omega)
      · exact absurd hx (by omega)
  have hAvTailSubj : Avoids (AccountView.dataPtr subj + subjOff) 8 (transferBalanceWrites vaultPda destTok) := by
    intro x hx hw
    unfold inSpan at hx
    unfold transferBalanceWrites inSpan at hw
    have hV64 : (AccountView.dataPtr vaultPda + 64).toNat = vaultPda.toNat + 152 := by
      have hV2 := spl.vaultSpan.2
      have hVD := dataPtr_toNat_of_lt (a := vaultPda) (by omega)
      have h64 : (64 : UInt64).toNat = 64 := rfl
      rw [u64_add_toNat_noWrap (by omega), hVD, h64]
    have hD64 : (AccountView.dataPtr destTok + 64).toNat = destTok.toNat + 152 := by
      have hD2 := spl.destSpan.2
      have hDD2 := dataPtr_toNat_of_lt (a := destTok) (by omega)
      have h64 : (64 : UInt64).toNat = 64 := rfl
      rw [u64_add_toNat_noWrap (by omega), hDD2, h64]
    rcases hw with hw | hw
    · rcases hDisjSV' with h | h
      · exact absurd hx (by omega)
      · exact absurd hx (by omega)
    · rcases hDisjSDt' with h | h
      · exact absurd hx (by omega)
      · exact absurd hx (by omega)
  have hSubjKeep : s'.readU64 (AccountView.dataPtr subj + subjOff) =
      s1.readU64 (AccountView.dataPtr subj + subjOff) := by
    have hSubj2 : s2.readU64 (AccountView.dataPtr subj + subjOff) =
        s1.readU64 (AccountView.dataPtr subj + subjOff) :=
      readU64_outside_writes hFr12 ⟨by omega, by omega⟩ fun x hx hw => by
        unfold inSpan at hx hw
        rcases hDisjSD' with h | h
        · exact absurd hx (by omega)
        · exact absurd hx (by omega)
    have hSubj3 : s3.readU64 (AccountView.dataPtr subj + subjOff) =
        s2.readU64 (AccountView.dataPtr subj + subjOff) :=
      readU64_outside_writes hFr23 ⟨by omega, by omega⟩ fun x hx hw => by
        unfold inSpan at hx hw
        rcases hDisjSD' with h | h
        · exact absurd hx (by omega)
        · exact absurd hx (by omega)
    have hSubjF : s'.readU64 (AccountView.dataPtr subj + subjOff) =
        s3.readU64 (AccountView.dataPtr subj + subjOff) :=
      readU64_outside_writes hTailFr ⟨by omega, by omega⟩ hAvTailSubj
    rw [hSubjF, hSubj3, hSubj2]
  have hDTotKeep : s'.readU64 (AccountView.dataPtr dex + dTotOff) =
      s.readU64 (AccountView.dataPtr dex + dTotOff) - amount := by
    have h1 : s'.readU64 (AccountView.dataPtr dex + dTotOff) =
        s3.readU64 (AccountView.dataPtr dex + dTotOff) :=
      readU64_outside_writes hTailFr ⟨by omega, by omega⟩ fun x hx hw =>
        hAvTailDex x (by
            unfold inSpan at hx ⊢
            omega) hw
    have h2 : s3.readU64 (AccountView.dataPtr dex + dTotOff) =
        s2.readU64 (AccountView.dataPtr dex + dTotOff) :=
      readU64_writeU64_disjoint_span s2 (AccountView.dataPtr dex + DexOff.vaultBalance)
        (AccountView.dataPtr dex + dTotOff) _ (by omega) (by omega) (spansDisjoint_symm hDisjDTotVb)
    rw [h1, h2]
    exact SvmState.readU64_writeU64_same s1 (AccountView.dataPtr dex + dTotOff) _
  have hVBalKeep : s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
      s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount := by
    have h1 : s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
        s3.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) :=
      readU64_outside_writes hTailFr ⟨by omega, by omega⟩ fun x hx hw =>
        hAvTailDex x (by
            unfold inSpan at hx ⊢
            omega) hw
    rw [h1]
    exact SvmState.readU64_writeU64_same s2 (AccountView.dataPtr dex + DexOff.vaultBalance) _
  refine ⟨s', hRunAll, hSubjKeep, hDTotKeep, hVBalKeep, hVBal', hDBal', ?_, hBase'⟩
  exact (hExactPre.trans hTailFr).weaken fun x hx => by
    rcases hx with (h | h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))

/-- Core-side premises for `VaultOps.handleWithdrawInsurance` and `VaultOps.handleWithdrawBuffer`. -/
structure CorePoolWithdrawHyps (s : SvmState) (input : Ptr)
    (dex mkt auth destTok mint vaultPda tokProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (mAuthOff mCashOff dTotOff amount : UInt64) : Prop where
  spl : CoreSplFacts s dex tokProg vaultPda mint destTok amount
  unpack : VaultOps.VaultTransferAccs.unpack input s =
    .ok (dex, mkt, auth, destTok, mint, vaultPda, tokProg, ix, progId) s
  mktSpan : inAccMem mkt (88 + MktOff.size.toNat)
  disjDM : spansDisjoint dex 224 mkt (88 + MktOff.size)
  disjMV : spansDisjoint mkt (88 + MktOff.size) vaultPda 253
  disjMM : spansDisjoint mkt (88 + MktOff.size) mint 170
  disjMD : spansDisjoint mkt (88 + MktOff.size) destTok 253
  disjMT : spansDisjoint mkt (88 + MktOff.size) tokProg 88
  ixLen : ix.len ≥ 9
  amtLoad : s.readU64 (ix.ptr + 1) = amount
  amtPos : amount > 0
  authSig : s.mem (auth + ABI.accIsSignerOffset) ≠ 0
  dexWr : s.mem (dex + ABI.accIsWritableOffset) ≠ 0
  mktWr : s.mem (mkt + ABI.accIsWritableOffset) ≠ 0
  destWr : s.mem (destTok + ABI.accIsWritableOffset) ≠ 0
  vaultWr : s.mem (vaultPda + ABI.accIsWritableOffset) ≠ 0
  dexOwn : accOwner s dex = readPubkey s progId
  dexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size
  dexMagic : s.readU32 (AccountView.dataPtr dex + DexOff.magic) = MAGIC_DEX
  mktOwn : accOwner s mkt = readPubkey s progId
  mktLen : s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size
  mktMagic : s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET
  mktDex : accKey s dex = readPubkey s (AccountView.dataPtr mkt + MktOff.dex)
  authNZ : readPubkey s (AccountView.dataPtr mkt + mAuthOff) ≠ Pubkey.zero
  authEq : accKey s auth = readPubkey s (AccountView.dataPtr mkt + mAuthOff)
  tokND : s.mem tokProg = ABI.nonDupMarker
  mintND : s.mem mint = ABI.nonDupMarker
  vaultND : s.mem vaultPda = ABI.nonDupMarker
  tokId : accKey s tokProg = splTokenProgId
  dexMint : accKey s mint = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint)
  dexVault : accKey s vaultPda = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda)
  destNeVault : accKey s destTok ≠ accKey s vaultPda
  cashGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr mkt + mCashOff)).toNat
  totGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + dTotOff)).toNat
  vBalGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat
  room : StackRoom s 449
  baseOk : CoreBaselineOk s dex mkt MktOff.size

private theorem core_pool_withdraw_body {s : SvmState} {input : Ptr}
    {dex mkt auth destTok mint vaultPda tokProg : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    {mAuthOff mCashOff dTotOff amount err1 err2 err3 : UInt64}
    (hmCash : 88 ≤ mCashOff.toNat ∧ mCashOff.toNat + 8 ≤ 408)
    (hdTot : 96 ≤ dTotOff.toNat ∧ dTotOff.toNat + 8 ≤ 136)
    (h : CorePoolWithdrawHyps s input dex mkt auth destTok mint vaultPda tokProg ix progId
      mAuthOff mCashOff dTotOff amount) :
    ∃ s',
      (do
        let (dex, mkt, pAuth, destTok, mint, vaultPda, tokProg, ix, progId) ←
          VaultOps.VaultTransferAccs.unpack input
        SolanaM.require (ix.len >= 9) Err.invalidInstructionData
        LeanSVM.AccountView.requireSigner pAuth
        LeanSVM.AccountView.requireWritable dex
        LeanSVM.AccountView.requireWritable mkt
        LeanSVM.AccountView.requireWritable destTok
        LeanSVM.AccountView.requireWritable vaultPda
        LeanSVM.Verify.checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
        LeanSVM.Verify.checkOwnedMagic mkt progId Market.size MAGIC_MARKET PErr.invalidMagic
        let dData := AccountView.dataPtr dex
        let mData := AccountView.dataPtr mkt
        LeanSVM.requireKeyEq (AccountView.keyPtr dex) (Market.ptr_dex mData) PErr.dexMismatch
        SolanaM.require (!(← Core.Kernels.pubkeyIsZero (mData + mAuthOff))) PErr.unauthorized
        LeanSVM.requireKeyEq (AccountView.keyPtr pAuth) (mData + mAuthOff) PErr.unauthorized
        Core.Kernels.checkDexVaultAndMint dData mint vaultPda tokProg
        LeanSVM.requireKeyNe (AccountView.keyPtr destTok) (AccountView.keyPtr vaultPda) PErr.aliasedAccounts
        let amt ← loadU64 ix.ptr 1
        SolanaM.require (amt > 0) PErr.invalidParams
        let avail ← loadU64 mData mCashOff
        SolanaM.require (amt <= avail) PErr.insufficientFunds
        let _ ← LeanSVM.subU64At mData mCashOff amt err1
        let _ ← LeanSVM.subU64At dData dTotOff amt err2
        let _ ← LeanSVM.subU64At dData DexOff.vaultBalance amt err3
        let dec ← loadU8 dData DexOff.decimals
        let bump ← loadU8 dData DexOff.vaultBump
        CPI.tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda amt dec
          TAG_DEX_VAULT (AccountView.keyPtr dex) bump) s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr mkt + mCashOff) = s.readU64 (AccountView.dataPtr mkt + mCashOff) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + dTotOff) = s.readU64 (AccountView.dataPtr dex + dTotOff) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      MemStackOr s s' (fun x => inSpan (AccountView.dataPtr mkt + mCashOff) 8 x ∨
        inSpan (AccountView.dataPtr dex + dTotOff) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x ∨
        transferBalanceWrites vaultPda destTok x) ∧
      (s.cpiBaselineMem.isSome = true → s'.cpiBaselineMem = some s'.mem) := by
  have hMsz : MktOff.size.toNat = 464 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hMS2 := h.mktSpan.2
  have hMD := dataPtr_toNat_of_lt (a := mkt) (by omega)
  have hMCashNW : (AccountView.dataPtr mkt + mCashOff).toNat + 8 ≤ 2 ^ 64 := by
    have := u64_add_toNat_noWrap (a := AccountView.dataPtr mkt) (b := mCashOff) (by omega)
    omega
  let s1 := s.writeU64 (AccountView.dataPtr mkt + mCashOff)
    (s.readU64 (AccountView.dataPtr mkt + mCashOff) - amount)
  have hSubM : LeanSVM.subU64At (AccountView.dataPtr mkt) mCashOff amount err1 s =
      .ok (s.readU64 (AccountView.dataPtr mkt + mCashOff) - amount) s1 :=
    (fwd_subU64AtErr (AccountView.dataPtr mkt) mCashOff amount err1 s h.cashGe hMCashNW).run
  have hFr1 : MemStackOr s s1 (inSpan (AccountView.dataPtr mkt + mCashOff) 8) :=
    memStackOr_writeU64 _ hMCashNW
  obtain ⟨s', hTail, hM', hD', hV', hSpV, hSpD, hFr, hBs⟩ :=
    core_dex_spl_tail h.spl h.mktSpan (by omega) hmCash hdTot
      (spansDisjoint_symm h.disjDM) h.disjMV h.disjMM h.disjMD h.disjMT hFr1
      rfl rfl rfl rfl rfl rfl rfl h.baseOk h.totGe h.vBalGe h.room
  have hM'2 : s'.readU64 (AccountView.dataPtr mkt + mCashOff) =
      s.readU64 (AccountView.dataPtr mkt + mCashOff) - amount := by
    refine hM'.trans ?_
    exact SvmState.readU64_writeU64_same s (AccountView.dataPtr mkt + mCashOff) _
  refine ⟨s', ?_, hM'2, hD', hV', hSpV, hSpD, hFr, hBs⟩
  refine bind_step h.unpack ?_
  dsimp only
  refine bind_step (guard (decide_eq_true h.ixLen)) ?_
  refine bind_step ((requireSigner_ok_iff ..).mpr ⟨h.authSig, rfl⟩) ?_
  refine bind_step ((requireWritable_ok_iff ..).mpr ⟨h.dexWr, rfl⟩) ?_
  refine bind_step ((requireWritable_ok_iff ..).mpr ⟨h.mktWr, rfl⟩) ?_
  refine bind_step ((requireWritable_ok_iff ..).mpr ⟨h.destWr, rfl⟩) ?_
  refine bind_step ((requireWritable_ok_iff ..).mpr ⟨h.vaultWr, rfl⟩) ?_
  refine bind_step (core_checkOwnedMagic_ok h.dexOwn h.dexLen h.dexMagic) ?_
  refine bind_step (core_checkOwnedMagic_ok h.mktOwn h.mktLen h.mktMagic) ?_
  refine bind_step ((requireKeyEq_ok_iff ..).mpr ⟨h.mktDex, rfl⟩) ?_
  refine bind_step (core_pubkeyIsZero_false h.authNZ) ?_
  refine bind_step (guard rfl) ?_
  refine bind_step ((requireKeyEq_ok_iff ..).mpr ⟨h.authEq, rfl⟩) ?_
  refine bind_step (core_checkDexVaultAndMint_ok h.tokND h.mintND h.vaultND h.tokId h.dexMint h.dexVault
    (h.spl.mintOwn.trans h.tokId.symm) (h.spl.vaultOwn.trans h.tokId.symm)) ?_
  refine bind_step ((requireKeyNe_ok_iff ..).mpr ⟨h.destNeVault, rfl⟩) ?_
  refine bind_step ((fwd_loadU64 ix.ptr 1 s).run) ?_
  rw [h.amtLoad]
  refine bind_step (guard (decide_eq_true h.amtPos)) ?_
  refine bind_step ((fwd_loadU64 (AccountView.dataPtr mkt) mCashOff s).run) ?_
  refine bind_step (guard (decide_eq_true (UInt64.le_iff_toNat_le.mpr h.cashGe))) ?_
  exact bind_step hSubM hTail

/-- Constructive existence and exact payment for compiled `Core.VaultOps.handleWithdrawInsurance`. -/
theorem core_handleWithdrawInsurance_exists {s : SvmState} {input : Ptr}
    {dex mkt insAuth destTok mint vaultPda tokProg : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    {amount : UInt64}
    (h : CorePoolWithdrawHyps s input dex mkt insAuth destTok mint vaultPda tokProg ix progId
      MktOff.insuranceAuth MktOff.insurance DexOff.totalInsurance amount) :
    ∃ s', VaultOps.handleWithdrawInsurance input s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance) =
        s.readU64 (AccountView.dataPtr mkt + MktOff.insurance) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      MemStackOr s s' (fun x => inSpan (AccountView.dataPtr mkt + MktOff.insurance) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.totalInsurance) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x ∨
        transferBalanceWrites vaultPda destTok x) ∧
      (s.cpiBaselineMem.isSome = true → s'.cpiBaselineMem = some s'.mem) := by
  unfold VaultOps.handleWithdrawInsurance Market.ptr_insuranceAuth Market.get_insurance
    Market.sub_insurance Dex.sub_totalInsurance Dex.sub_vaultBalance Dex.get_decimals Dex.get_vaultBump
  exact core_pool_withdraw_body (by decide) (by decide) h

/-- Constructive existence and exact payment for compiled `Core.VaultOps.handleWithdrawBuffer`. -/
theorem core_handleWithdrawBuffer_exists {s : SvmState} {input : Ptr}
    {dex mkt bufAuth destTok mint vaultPda tokProg : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    {amount : UInt64}
    (h : CorePoolWithdrawHyps s input dex mkt bufAuth destTok mint vaultPda tokProg ix progId
      MktOff.bufferAuth MktOff.buffer DexOff.totalBuffer amount) :
    ∃ s', VaultOps.handleWithdrawBuffer input s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr mkt + MktOff.buffer) =
        s.readU64 (AccountView.dataPtr mkt + MktOff.buffer) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.totalBuffer) =
        s.readU64 (AccountView.dataPtr dex + DexOff.totalBuffer) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      MemStackOr s s' (fun x => inSpan (AccountView.dataPtr mkt + MktOff.buffer) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.totalBuffer) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x ∨
        transferBalanceWrites vaultPda destTok x) ∧
      (s.cpiBaselineMem.isSome = true → s'.cpiBaselineMem = some s'.mem) := by
  unfold VaultOps.handleWithdrawBuffer Market.ptr_bufferAuth Market.get_buffer
    Market.sub_buffer Dex.sub_totalBuffer Dex.sub_vaultBalance Dex.get_decimals Dex.get_vaultBump
  exact core_pool_withdraw_body (by decide) (by decide) h

private theorem route_withdrawInsurance (input : Ptr) :
    TypedChainComposition.route IxOp.withdrawInsurance input = VaultOps.handleWithdrawInsurance input := by
  unfold TypedChainComposition.route
  repeat (rw [ite_eq_right (by decide)])
  simp only [beq_self_eq_true, ↓reduceIte]

private theorem route_withdrawBuffer (input : Ptr) :
    TypedChainComposition.route IxOp.withdrawBuffer input = VaultOps.handleWithdrawBuffer input := by
  unfold TypedChainComposition.route
  repeat (rw [ite_eq_right (by decide)])
  simp only [beq_self_eq_true, ↓reduceIte]

private theorem route_withdrawCollateral (input : Ptr) :
    TypedChainComposition.route IxOp.withdrawCollateral input = VaultOps.handleWithdrawCollateral input := by
  unfold TypedChainComposition.route
  repeat (rw [ite_eq_right (by decide)])
  simp only [beq_self_eq_true, ↓reduceIte]

/-- Compiled `Core.dispatch` existence & exact payment for Op 9 (`WithdrawInsurance`). -/
theorem core_dispatch_withdrawInsurance {s : SvmState} {input : Ptr}
    {n : UInt64} {acc0 dex mkt insAuth destTok mint vaultPda tokProg : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64}
    (hParseIx : Input.parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    (hOp : s.readU8 ix.ptr = IxOp.withdrawInsurance)
    (h : CorePoolWithdrawHyps s input dex mkt insAuth destTok mint vaultPda tokProg ix progId
      MktOff.insuranceAuth MktOff.insurance DexOff.totalInsurance amount) :
    ∃ s', Core.dispatch input s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance) =
        s.readU64 (AccountView.dataPtr mkt + MktOff.insurance) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      MemStackOr s s' (fun x => inSpan (AccountView.dataPtr mkt + MktOff.insurance) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.totalInsurance) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x ∨
        transferBalanceWrites vaultPda destTok x) ∧
      (s.cpiBaselineMem.isSome = true → s'.cpiBaselineMem = some s'.mem) := by
  have h9 : (9 : UInt64).toNat = 9 := rfl
  have h1 : 1 ≤ ix.len.toNat := by
    have := UInt64.le_iff_toNat_le.mp h.ixLen
    omega
  rw [TypedChainComposition.dispatch_eq_route hParseIx h1, hOp, route_withdrawInsurance]
  exact core_handleWithdrawInsurance_exists h

/-- Compiled `Core.dispatch` existence & exact payment for Op 25 (`WithdrawBuffer`). -/
theorem core_dispatch_withdrawBuffer {s : SvmState} {input : Ptr}
    {n : UInt64} {acc0 dex mkt bufAuth destTok mint vaultPda tokProg : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64}
    (hParseIx : Input.parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    (hOp : s.readU8 ix.ptr = IxOp.withdrawBuffer)
    (h : CorePoolWithdrawHyps s input dex mkt bufAuth destTok mint vaultPda tokProg ix progId
      MktOff.bufferAuth MktOff.buffer DexOff.totalBuffer amount) :
    ∃ s', Core.dispatch input s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr mkt + MktOff.buffer) =
        s.readU64 (AccountView.dataPtr mkt + MktOff.buffer) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.totalBuffer) =
        s.readU64 (AccountView.dataPtr dex + DexOff.totalBuffer) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      MemStackOr s s' (fun x => inSpan (AccountView.dataPtr mkt + MktOff.buffer) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.totalBuffer) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x ∨
        transferBalanceWrites vaultPda destTok x) ∧
      (s.cpiBaselineMem.isSome = true → s'.cpiBaselineMem = some s'.mem) := by
  have h9 : (9 : UInt64).toNat = 9 := rfl
  have h1 : 1 ≤ ix.len.toNat := by
    have := UInt64.le_iff_toNat_le.mp h.ixLen
    omega
  rw [TypedChainComposition.dispatch_eq_route hParseIx h1, hOp, route_withdrawBuffer]
  exact core_handleWithdrawBuffer_exists h

/-! ### Section 3: Compiled Core `handleWithdrawCollateral` & `Core.dispatch` -/

private theorem core_getClockSlot_ok (s : SvmState) (hSpLo : 48 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hAlign : s.stackSp.toNat % 8 = 0) :
    ∃ s', Core.Kernels.getClockSlot s = .ok s.slot s' ∧
      s'.stackSp = s.stackSp - 40 ∧ s'.cpiHandler = s.cpiHandler ∧
      s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated ∧
      s'.callerSlotPrivileges = s.callerSlotPrivileges ∧ s'.cpiBaselineMem = s.cpiBaselineMem ∧
      s'.cpiBaselineSlots = s.cpiBaselineSlots ∧ s'.linkedCalleeProgs = s.linkedCalleeProgs ∧
      s'.slot = s.slot ∧ MemStackOr s s' (fun _ => False) := by
  obtain ⟨r, t, clock, rfl, sp⟩ := fwd_getClockSlot s ⟨by omega, hSpHi⟩ hAlign
  have hLim : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have iff (e : UInt64) :=
    getClockSlotWithErr_ok_iff e s.slot s t (by omega) (Nat.lt_of_le_of_lt hSpHi hLim) hAlign
  have same := (iff Err.unsupportedSysvar).mp clock.run
  have hCore : Core.Kernels.getClockSlot s = .ok s.slot t := by
    have h1 := (iff Err.invalidAccountData).mpr same
    simpa only [Core.Kernels.getClockSlot, getClockSlotWithErr, getClock, loadU64, u64_add_0] using h1
  refine ⟨t, hCore, sp, same.2 ▸ rfl, same.2 ▸ rfl, same.2 ▸ rfl, same.2 ▸ rfl,
    same.2 ▸ rfl, same.2 ▸ rfl, same.2 ▸ rfl, same.2 ▸ rfl, ?_⟩
  intro x hx
  unfold stackOrRegion at hx
  exact clock.mem x (by simp [stackOrRegion, not_or.mp hx |>.1])

private theorem core_freshCtx_ok (s : SvmState) (progId trailStart trailCnt : UInt64)
    (hSpLo : 40 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    ∃ t,
      (do
        let freshCtx ← stackAlloc Core.Kernels.FreshCtx.size
        Core.Kernels.FreshCtx.set_progId freshCtx progId
        Core.Kernels.FreshCtx.set_mktArr freshCtx 0
        Core.Kernels.FreshCtx.set_nArr freshCtx 0
        Core.Kernels.FreshCtx.set_trailStart freshCtx (if trailCnt > 0 then trailStart else 0)
        Core.Kernels.FreshCtx.set_trailCnt freshCtx trailCnt
        pure freshCtx) s = .ok (s.stackSp - 40) t ∧
      t.stackSp = s.stackSp - 40 ∧ t.cpiHandler = s.cpiHandler ∧
      t.callerProgramId = s.callerProgramId ∧ t.txDataAllocated = s.txDataAllocated ∧
      t.callerSlotPrivileges = s.callerSlotPrivileges ∧ t.cpiBaselineMem = s.cpiBaselineMem ∧
      t.cpiBaselineSlots = s.cpiBaselineSlots ∧ t.linkedCalleeProgs = s.linkedCalleeProgs ∧
      t.slot = s.slot ∧ MemStackOr s t (fun _ => False) ∧
      t.readU64 (t.stackSp + 0) = progId ∧ t.readU64 (t.stackSp + 8) = 0 ∧
      t.readU64 (t.stackSp + 16) = 0 ∧
      t.readU64 (t.stackSp + 24) = (if trailCnt > 0 then trailStart else 0) ∧
      t.readU64 (t.stackSp + 32) = trailCnt := by
  have hSz : Core.Kernels.FreshCtx.size = 40 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hLim : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  let p := s.stackSp - 40
  have hpNat : p.toNat = s.stackSp.toNat - 40 := u64_sub_toNat_noWrap (by
      rw [h40]
      omega)
  have hA : stackAlloc Core.Kernels.FreshCtx.size s = .ok p { s with stackSp := p } :=
    (stackAlloc_ok_iff ..).mpr ⟨rfl, rfl⟩
  let s1 := { s with stackSp := p }.writeU64 (p + 0) progId
  let s2 := s1.writeU64 (p + 8) 0
  let s3 := s2.writeU64 (p + 16) 0
  let tc := if trailCnt > 0 then trailStart else 0
  let s4 := s3.writeU64 (p + 24) tc
  let s5 := s4.writeU64 (p + 32) trailCnt
  have hWr : ∀ (st : SvmState) (off v : UInt64), off.toNat + 8 ≤ 40 →
      MemStackOr st (st.writeU64 (p + off) v) (fun _ => False) := fun st off v ho x hx => by
    have hOff : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact mem_writeU64_outside_span _ (p + off) x v (by omega) fun hs => by
      unfold inSpan at hs
      unfold stackOrRegion at hx
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hxLo := (not_or.mp hx).1
      omega
  have hFr : MemStackOr s s5 (fun _ => False) := by
    have h0 : MemStackOr s { s with stackSp := p } (fun _ => False) := fun _ _ => rfl
    have c1 := h0.trans_same (hWr { s with stackSp := p } 0 progId (by decide))
    have c2 := c1.trans_same (hWr s1 8 0 (by decide))
    have c3 := c2.trans_same (hWr s2 16 0 (by decide))
    have c4 := c3.trans_same (hWr s3 24 tc (by decide))
    exact c4.trans_same (hWr s4 32 trailCnt (by decide))
  have rdOth : ∀ (st : SvmState) (k j v : UInt64), k.toNat + 8 ≤ 40 → j.toNat + 8 ≤ 40 →
      (k.toNat + 8 ≤ j.toNat ∨ j.toNat + 8 ≤ k.toNat) →
      (st.writeU64 (p + k) v).readU64 (p + j) = st.readU64 (p + j) := fun st k j v hk hj hdj => by
    have e1 := u64_add_toNat_noWrap (a := p) (b := k) (by omega)
    have e2 := u64_add_toNat_noWrap (a := p) (b := j) (by omega)
    have e8 : (8 : UInt64).toNat = 8 := rfl
    refine readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) ?_
    unfold spansDisjoint
    omega
  have hp40 : p.toNat + 40 ≤ 2 ^ 64 := by omega
  have hRun : (do
        let freshCtx ← stackAlloc Core.Kernels.FreshCtx.size
        Core.Kernels.FreshCtx.set_progId freshCtx progId
        Core.Kernels.FreshCtx.set_mktArr freshCtx 0
        Core.Kernels.FreshCtx.set_nArr freshCtx 0
        Core.Kernels.FreshCtx.set_trailStart freshCtx (if trailCnt > 0 then trailStart else 0)
        Core.Kernels.FreshCtx.set_trailCnt freshCtx trailCnt
        pure freshCtx) s = .ok p s5 := by
    unfold Core.Kernels.FreshCtx.set_progId Core.Kernels.FreshCtx.set_mktArr
      Core.Kernels.FreshCtx.set_nArr Core.Kernels.FreshCtx.set_trailStart
      Core.Kernels.FreshCtx.set_trailCnt
    refine bind_step hA ?_
    refine bind_step ((storeU64_ok_iff p 0 progId () _ _).mpr rfl) ?_
    refine bind_step ((storeU64_ok_iff p 8 0 () _ _).mpr rfl) ?_
    refine bind_step ((storeU64_ok_iff p 16 0 () _ _).mpr rfl) ?_
    refine bind_step ((storeU64_ok_iff p 24 tc () _ _).mpr rfl) ?_
    refine bind_step ((storeU64_ok_iff p 32 trailCnt () _ _).mpr rfl) ?_
    rfl
  refine ⟨s5, hRun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hFr, ?_, ?_, ?_, ?_, ?_⟩
  · change s5.readU64 (p + 0) = progId
    simp (disch := first | assumption | decide) only [s5, s4, s3, s2, s1, rdOth, SvmState.readU64_writeU64_same]
  · change s5.readU64 (p + 8) = 0
    simp (disch := first | assumption | decide) only [s5, s4, s3, s2, rdOth, SvmState.readU64_writeU64_same]
  · change s5.readU64 (p + 16) = 0
    simp (disch := first | assumption | decide) only [s5, s4, s3, rdOth, SvmState.readU64_writeU64_same]
  · change s5.readU64 (p + 24) = tc
    simp (disch := first | assumption | decide) only [s5, s4, rdOth, SvmState.readU64_writeU64_same]
  · change s5.readU64 (p + 32) = trailCnt
    simp only [s5, SvmState.readU64_writeU64_same]

/-- Every all-flat portfolio passes `Core.Kernels.checkAllLegsFreshLoop` without altering state. -/
theorem flatFreshLoop_ok {p ctx slot : UInt64} {t : SvmState}
    (_hpw : p.toNat + 976 ≤ 2 ^ 64)
    (flat : ∀ j : UInt64, j.toNat < 8 → t.mem (Core.Kernels.legPtrAt p j + LegOff.active) = 0 ∨
      t.mem (Core.Kernels.legPtrAt p j + LegOff.side) = SIDE_FLAT) :
    ∀ (k : Nat) (idx : UInt64), idx.toNat + k = 8 →
      Core.Kernels.checkAllLegsFreshLoop p ctx slot idx true t = .ok () t := by
  intro k
  induction k with
  | zero =>
    intro idx hk
    rw [Core.Kernels.checkAllLegsFreshLoop,
      dite_eq_left (c := idx ≥ MAX_LEGS) (UInt64.le_iff_toNat_le.mpr (Nat.le_of_eq hk.symm))]
    rfl
  | succ k ih =>
    intro idx hk
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hMax : MAX_LEGS.toNat = 8 := rfl
    have step : (idx + 1).toNat = idx.toNat + 1 :=
      u64_add_toNat_noWrap (by
          rw [h1]
          exact Nat.lt_of_lt_of_le (by omega) (by decide : 9 < 2 ^ 64))
    have next := ih (idx + 1) (by omega)
    rw [Core.Kernels.checkAllLegsFreshLoop, dite_eq_right (c := idx ≥ MAX_LEGS) fun h =>
      absurd (UInt64.le_iff_toNat_le.mp h) (Nat.not_le.mpr (by
          rw [hMax]
          omega))]
    refine bind_step ((loadU8_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    dsimp only [SvmState.readU8]
    rcases flat idx (by omega) with hAct | hSide
    · have hFalse : (t.mem (Core.Kernels.legPtrAt p idx + Leg.activeOff) != 0) = false := by
        change (t.mem (Core.Kernels.legPtrAt p idx + LegOff.active) != 0) = false
        rw [hAct]
        rfl
      rw [hFalse]
      exact next
    · by_cases hAct : (t.mem (Core.Kernels.legPtrAt p idx + Leg.activeOff) != 0) = true
      · rw [hAct]
        refine bind_step ((loadU8_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
        dsimp only [SvmState.readU8]
        have hFalse : (t.mem (Core.Kernels.legPtrAt p idx + Leg.sideOff) != SIDE_FLAT) = false := by
          change (t.mem (Core.Kernels.legPtrAt p idx + LegOff.side) != SIDE_FLAT) = false
          rw [hSide]
          rfl
        rw [hFalse]
        exact next
      · have hFalse : (t.mem (Core.Kernels.legPtrAt p idx + Leg.activeOff) != 0) = false :=
          Bool.eq_false_iff.mpr hAct
        rw [hFalse]
        exact next

/-- Core-side premises for `VaultOps.handleWithdrawCollateral` (general solvent or flat portfolio). -/
structure CoreCollateralHyps (s : SvmState) (input : Ptr)
    (dex pfl owner destTok mint vaultPda tokProg : AccountView)
    (trailStart trailCnt : UInt64) (ix : LeanSVM.ByteSlice) (progId : Ptr) (amount : UInt64) : Prop where
  spl : CoreSplFacts s dex tokProg vaultPda mint destTok amount
  parse : parseStrict7Trail input PErr.aliasedAccounts s =
    .ok (dex, pfl, owner, destTok, mint, vaultPda, tokProg, trailStart, trailCnt, ix, progId) s
  pflSpan : inAccMem pfl (88 + PflOff.size.toNat)
  disjDP : spansDisjoint dex 224 pfl (88 + PflOff.size)
  disjPV : spansDisjoint pfl (88 + PflOff.size) vaultPda 253
  disjPM : spansDisjoint pfl (88 + PflOff.size) mint 170
  disjPD : spansDisjoint pfl (88 + PflOff.size) destTok 253
  disjPT : spansDisjoint pfl (88 + PflOff.size) tokProg 88
  ixLen : ix.len ≥ 9
  amtLoad : s.readU64 (ix.ptr + 1) = amount
  amtPos : amount > 0
  ownerSig : s.mem (owner + ABI.accIsSignerOffset) ≠ 0
  dexWr : s.mem (dex + ABI.accIsWritableOffset) ≠ 0
  pflWr : s.mem (pfl + ABI.accIsWritableOffset) ≠ 0
  dexOwn : accOwner s dex = readPubkey s progId
  dexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size
  dexMagic : s.readU32 (AccountView.dataPtr dex + DexOff.magic) = MAGIC_DEX
  pflOwn : accOwner s pfl = readPubkey s progId
  pflLen : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size
  pflMagic : s.readU32 (AccountView.dataPtr pfl + PflOff.magic) = MAGIC_PORTFOLIO
  pflDex : accKey s dex = readPubkey s (AccountView.dataPtr pfl + PflOff.dex)
  pflOwner : accKey s owner = readPubkey s (AccountView.dataPtr pfl + PflOff.owner)
  tokND : s.mem tokProg = ABI.nonDupMarker
  mintND : s.mem mint = ABI.nonDupMarker
  vaultND : s.mem vaultPda = ABI.nonDupMarker
  tokId : accKey s tokProg = splTokenProgId
  dexMint : accKey s mint = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint)
  dexVault : accKey s vaultPda = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda)
  destNeVault : accKey s destTok ≠ accKey s vaultPda
  capGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat
  noOvTot : ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat) +
    (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat < 2 ^ 64
  imOk : (s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm)).toNat ≤
    ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat) +
    (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat
  totCapGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat
  vBalGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat
  room : StackRoom s 529
  align : s.stackSp.toNat % 8 = 0
  baseOk : CoreBaselineOk s dex pfl PflOff.size

/-- General solvent-portfolio existence & exact payment for compiled `Core.VaultOps.handleWithdrawCollateral`. -/
theorem core_handleWithdrawCollateral_exists {s : SvmState} {input : Ptr}
    {dex pfl owner destTok mint vaultPda tokProg : AccountView}
    {trailStart trailCnt : UInt64} {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64}
    (h : CoreCollateralHyps s input dex pfl owner destTok mint vaultPda tokProg trailStart trailCnt ix progId amount)
    (hLoop : ∀ (t : SvmState), MemStackOr s t (fun _ => False) → t.slot = s.slot →
      t.stackSp = s.stackSp - 80 →
      t.readU64 (t.stackSp + 0) = progId →
      t.readU64 (t.stackSp + 8) = 0 → t.readU64 (t.stackSp + 16) = 0 →
      t.readU64 (t.stackSp + 24) = (if trailCnt > 0 then trailStart else 0) →
      t.readU64 (t.stackSp + 32) = trailCnt →
      ∃ t', Core.Kernels.checkAllLegsFreshLoop (AccountView.dataPtr pfl) t.stackSp s.slot 0 true t = .ok () t' ∧
        MemStackOr t t' (fun _ => False) ∧ t'.cpiHandler = t.cpiHandler ∧
        t'.txDataAllocated = t.txDataAllocated ∧ t'.callerProgramId = t.callerProgramId ∧
        t'.callerSlotPrivileges = t.callerSlotPrivileges ∧ t'.cpiBaselineMem = t.cpiBaselineMem ∧
        t'.cpiBaselineSlots = t.cpiBaselineSlots ∧ t'.linkedCalleeProgs = t.linkedCalleeProgs ∧
        StackRoom t' 449) :
    ∃ s', VaultOps.handleWithdrawCollateral input s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr pfl + PflOff.capital) =
        s.readU64 (AccountView.dataPtr pfl + PflOff.capital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) =
        s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      MemStackOr s s' (fun x => inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.totalCapital) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x ∨
        transferBalanceWrites vaultPda destTok x) ∧
      (s.cpiBaselineMem.isSome = true → s'.cpiBaselineMem = some s'.mem) := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h80 : (80 : UInt64).toNat = 80 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hPsz : PflOff.size.toNat = 976 := rfl
  have hS1 := h.room.1
  have hS2 := h.room.2
  have hLim : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  obtain ⟨sClk, hClkOk, hClkSp, hClkCpi, hClkCid, hClkAl, hClkPriv, hClkBase, hClkSlots, hClkLinked,
    hClkSlot, hClkFr⟩ := core_getClockSlot_ok s (by omega) hS2 h.align
  have hClkN : sClk.stackSp.toNat = s.stackSp.toNat - 40 := by
    rw [hClkSp, u64_sub_toNat_noWrap (by
        rw [h40]
        omega), h40]
  obtain ⟨sF, hFRun, hFSp, hFCpi, hFCid, hFAl, hFPriv, hFBase, hFSlots, hFLinked, hFSlot, hFFr,
    hF0, hF8, hF16, hF24, hF32⟩ := core_freshCtx_ok sClk progId trailStart trailCnt (by omega) (by omega)
  have hFrF : MemStackOr s sF (fun _ => False) :=
    (hClkFr.trans hFFr).weaken fun _ h => h.elim id id
  have hSp80 : sF.stackSp = s.stackSp - 80 := by
    rw [hFSp, hClkSp]
    exact UInt64.toNat_inj.mp (by
      rw [u64_sub_toNat_noWrap (by
          rw [h40]
          rw [u64_sub_toNat_noWrap (by
              rw [h40]
              omega)]
          omega),
          u64_sub_toNat_noWrap (by
              rw [h40]
              omega), u64_sub_toNat_noWrap (by
              rw [h80]
              omega), h40, h80]
      omega)
  obtain ⟨sL, hLRun, hLFr, hLCpi, hLAl, hLCid, hLPriv, hLBase, hLSlots, hLLinked, hLRoom⟩ :=
    hLoop sF hFrF (hFSlot.trans hClkSlot) hSp80 hF0 hF8 hF16 hF24 hF32
  have hFrL : MemStackOr s sL (fun _ => False) := (hFrF.trans hLFr).weaken fun _ h => h.elim id id
  have hPS1 := h.pflSpan.1
  have hPS2 := h.pflSpan.2
  have hPD := dataPtr_toNat_of_lt (a := pfl) (by omega)
  have hPDataMem : inAccMem (AccountView.dataPtr pfl) 976 := ⟨by omega, by omega⟩
  have hCapM : inAccMem (AccountView.dataPtr pfl + PflOff.capital) 8 :=
    inAccMem_sub hPDataMem (by decide)
  have hLmmM : inAccMem (AccountView.dataPtr pfl + PflOff.totalLockedMm) 8 :=
    inAccMem_sub hPDataMem (by decide)
  have hImM : inAccMem (AccountView.dataPtr pfl + PflOff.totalIm) 8 :=
    inAccMem_sub hPDataMem (by decide)
  have hCapEq : sL.readU64 (AccountView.dataPtr pfl + PflOff.capital) =
      s.readU64 (AccountView.dataPtr pfl + PflOff.capital) :=
    readU64_outside_writes hFrL hCapM fun _ _ h => h
  have hLmmEq : sL.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm) =
      s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm) :=
    readU64_outside_writes hFrL hLmmM fun _ _ h => h
  have hImEq : sL.readU64 (AccountView.dataPtr pfl + PflOff.totalIm) =
      s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm) :=
    readU64_outside_writes hFrL hImM fun _ _ h => h
  let remFree := s.readU64 (AccountView.dataPtr pfl + PflOff.capital) - amount
  have hRemNat : remFree.toNat = (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat :=
    u64_sub_toNat_noWrap h.capGe
  let s1 := sL.writeU64 (AccountView.dataPtr pfl + PflOff.capital) remFree
  have hWrCap : MemStackOr sL s1 (inSpan (AccountView.dataPtr pfl + PflOff.capital) 8) :=
    memStackOr_writeU64 _ (Nat.le_of_lt hCapM.2)
  have hFrS1 : MemStackOr s s1 (inSpan (AccountView.dataPtr pfl + PflOff.capital) 8) :=
    (hFrL.trans hWrCap).weaken fun _ hx => hx.elim False.elim id
  obtain ⟨s', hTail, hCap', hTot', hVBal', hSpV, hSpD, hFr, hBs⟩ :=
    core_dex_spl_tail h.spl h.pflSpan (by
        rw [hPsz]
        omega) (by decide) (by decide)
      (spansDisjoint_symm h.disjDP) h.disjPV h.disjPM h.disjPD h.disjPT hFrS1
      (hLCpi.trans (hFCpi.trans hClkCpi)) (hLAl.trans (hFAl.trans hClkAl))
      (hLCid.trans (hFCid.trans hClkCid)) (hLPriv.trans (hFPriv.trans hClkPriv))
      (hLBase.trans (hFBase.trans hClkBase)) (hLSlots.trans (hFSlots.trans hClkSlots))
      (hLLinked.trans (hFLinked.trans hClkLinked)) h.baseOk h.totCapGe h.vBalGe hLRoom
  have hCap'2 : s'.readU64 (AccountView.dataPtr pfl + PflOff.capital) = remFree :=
    hCap'.trans (SvmState.readU64_writeU64_same sL (AccountView.dataPtr pfl + PflOff.capital) remFree)
  refine ⟨s', ?_, hCap'2, hTot', hVBal', hSpV, hSpD, hFr, hBs⟩
  unfold VaultOps.handleWithdrawCollateral
  refine bind_step h.parse ?_
  dsimp only
  refine bind_step (guard (decide_eq_true h.ixLen)) ?_
  refine bind_step ((requireSigner_ok_iff ..).mpr ⟨h.ownerSig, rfl⟩) ?_
  refine bind_step ((requireWritable_ok_iff ..).mpr ⟨h.dexWr, rfl⟩) ?_
  refine bind_step ((requireWritable_ok_iff ..).mpr ⟨h.pflWr, rfl⟩) ?_
  refine bind_step (core_checkOwnedMagic_ok h.dexOwn h.dexLen h.dexMagic) ?_
  refine bind_step (core_checkOwnedMagic_ok h.pflOwn h.pflLen h.pflMagic) ?_
  refine bind_step ((requireKeyEq_ok_iff ..).mpr ⟨h.pflDex, rfl⟩) ?_
  refine bind_step ((requireKeyEq_ok_iff ..).mpr ⟨h.pflOwner, rfl⟩) ?_
  refine bind_step (core_checkDexVaultAndMint_ok h.tokND h.mintND h.vaultND h.tokId h.dexMint h.dexVault
    (h.spl.mintOwn.trans h.tokId.symm) (h.spl.vaultOwn.trans h.tokId.symm)) ?_
  refine bind_step ((requireKeyNe_ok_iff ..).mpr ⟨h.destNeVault, rfl⟩) ?_
  refine bind_step ((fwd_loadU64 ix.ptr 1 s).run) ?_
  rw [h.amtLoad]
  refine bind_step (guard (decide_eq_true h.amtPos)) ?_
  refine bind_step hClkOk ?_
  have hSetCtx : (do
        let freshCtx ← stackAlloc Core.Kernels.FreshCtx.size
        Core.Kernels.FreshCtx.set_progId freshCtx progId
        Core.Kernels.FreshCtx.set_mktArr freshCtx 0
        Core.Kernels.FreshCtx.set_nArr freshCtx 0
        Core.Kernels.FreshCtx.set_trailStart freshCtx (if trailCnt > 0 then trailStart else 0)
        Core.Kernels.FreshCtx.set_trailCnt freshCtx trailCnt
        Core.Kernels.checkAllLegsFreshLoop (AccountView.dataPtr pfl) freshCtx s.slot 0 true) sClk =
      .ok () sL := by
    have hLRun2 : Core.Kernels.checkAllLegsFreshLoop (AccountView.dataPtr pfl) (sClk.stackSp - 40) s.slot 0 true sF =
        .ok () sL := by
      rw [← hFSp]
      exact hLRun
    simpa only [bind_assoc, pure_bind] using bind_step hFRun hLRun2
  have hTailAll : (do
      let freeCap ← PortfolioHeader.get_capital (AccountView.dataPtr pfl)
      let remFree ← checkedSub64 freeCap amount PErr.insufficientFunds
      let totCap ← checkedAdd64 remFree (← PortfolioHeader.get_totalLockedMm (AccountView.dataPtr pfl))
      SolanaM.require (totCap >= (← PortfolioHeader.get_totalIm (AccountView.dataPtr pfl))) PErr.insufficientMargin
      PortfolioHeader.set_capital (AccountView.dataPtr pfl) remFree
      let _ ← Dex.sub_totalCapital (AccountView.dataPtr dex) amount
      let _ ← Dex.sub_vaultBalance (AccountView.dataPtr dex) amount
      let dec ← Dex.get_decimals (AccountView.dataPtr dex)
      let bump ← Dex.get_vaultBump (AccountView.dataPtr dex)
      CPI.tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda amount dec
        TAG_DEX_VAULT (AccountView.keyPtr dex) bump) sL = .ok () s' := by
    have hCap_step : PortfolioHeader.get_capital (AccountView.dataPtr pfl) sL =
        .ok (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)) sL := by
      unfold PortfolioHeader.get_capital
      rw [← hCapEq]
      exact (loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩
    have hLmm_step : PortfolioHeader.get_totalLockedMm (AccountView.dataPtr pfl) sL =
        .ok (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)) sL := by
      unfold PortfolioHeader.get_totalLockedMm
      rw [← hLmmEq]
      exact (loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩
    have hIm_step : PortfolioHeader.get_totalIm (AccountView.dataPtr pfl) sL =
        .ok (s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm)) sL := by
      unfold PortfolioHeader.get_totalIm
      rw [← hImEq]
      exact (loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩
    have hImB : remFree + s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm) ≥
        s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm) := by
      refine UInt64.le_iff_toNat_le.mpr ?_
      rw [u64_add_toNat_noWrap (by
          rw [hRemNat]
          exact h.noOvTot), hRemNat]
      exact h.imOk
    refine bind_step hCap_step ?_
    refine bind_step (fwd_checkedSub64 _ amount PErr.insufficientFunds sL h.capGe).run ?_
    refine bind_step hLmm_step ?_
    refine bind_step (fwd_checkedAdd64 remFree _ sL (by
        rw [hRemNat]
        exact h.noOvTot)).run ?_
    refine bind_step hIm_step ?_
    refine bind_step (guard (decide_eq_true hImB)) ?_
    unfold PortfolioHeader.set_capital
    refine bind_step ((storeU64_ok_iff _ _ _ () _ _).mpr rfl) ?_
    unfold Dex.sub_totalCapital Dex.sub_vaultBalance Dex.get_decimals Dex.get_vaultBump
    exact hTail
  simpa only [bind_assoc, pure_bind] using bind_step hSetCtx hTailAll

/-- Flat-portfolio specialization of `core_handleWithdrawCollateral_exists` (no `hLoop` assumption). -/
theorem core_handleWithdrawCollateral_flat_exists {s : SvmState} {input : Ptr}
    {dex pfl owner destTok mint vaultPda tokProg : AccountView}
    {trailStart trailCnt : UInt64} {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64}
    (h : CoreCollateralHyps s input dex pfl owner destTok mint vaultPda tokProg trailStart trailCnt ix progId amount)
    (hFlat : ∀ j : UInt64, j.toNat < 8 →
      s.mem (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j + LegOff.active) = 0 ∨
      s.mem (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j + LegOff.side) = SIDE_FLAT) :
    ∃ s', VaultOps.handleWithdrawCollateral input s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr pfl + PflOff.capital) =
        s.readU64 (AccountView.dataPtr pfl + PflOff.capital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) =
        s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      MemStackOr s s' (fun x => inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.totalCapital) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x ∨
        transferBalanceWrites vaultPda destTok x) ∧
      (s.cpiBaselineMem.isSome = true → s'.cpiBaselineMem = some s'.mem) := by
  refine core_handleWithdrawCollateral_exists h fun t hFr _ hSp _ _ _ _ _ => ?_
  have h80 : (80 : UInt64).toNat = 80 := rfl
  have hPsz : PflOff.size.toNat = 976 := rfl
  have hP1 := h.pflSpan.1
  have hP2 := h.pflSpan.2
  have hPD := dataPtr_toNat_of_lt (a := pfl) (by omega)
  have hS1 := h.room.1
  have hS2 := h.room.2
  have hSpNat : t.stackSp.toNat = s.stackSp.toNat - 80 := by
    rw [hSp, u64_sub_toNat_noWrap (by
        rw [h80]
        omega), h80]
  have hLim : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hFlatT : ∀ j : UInt64, j.toNat < 8 →
      t.mem (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j + LegOff.active) = 0 ∨
      t.mem (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j + LegOff.side) = SIDE_FLAT := by
    intro j hj
    have hLeg : (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j).toNat =
        (AccountView.dataPtr pfl).toNat + 144 + j.toNat * 104 := by
      change (AccountView.dataPtr pfl + 144 + j * 104).toNat = _
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]
      omega
    have hActOff : LegOff.active.toNat = 0 := rfl
    have hSideOff : LegOff.side.toNat = 1 := rfl
    have hUn : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x := fun x hx =>
      hFr x (by simp [stackOrRegion, Nat.not_lt.mpr hx])
    rcases hFlat j hj with h0 | h1
    · left
      rw [hUn _ (by
          rw [u64_add_toNat_noWrap (by
              rw [hLeg, hActOff]
              omega), hLeg, hActOff]
          omega)]
      exact h0
    · right
      rw [hUn _ (by
          rw [u64_add_toNat_noWrap (by
              rw [hLeg, hSideOff]
              omega), hLeg, hSideOff]
          omega)]
      exact h1
  exact ⟨t, flatFreshLoop_ok (by omega) hFlatT 8 0 rfl, MemStackOr.refl t _,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨by omega, by omega⟩⟩

/-- Compiled `Core.dispatch` existence & exact payment for Op 7 (`WithdrawCollateral`, flat portfolio). -/
theorem core_dispatch_withdrawCollateral_flat {s : SvmState} {input : Ptr}
    {n : UInt64} {acc0 dex pfl owner destTok mint vaultPda tokProg : AccountView}
    {trailStart trailCnt : UInt64} {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64}
    (hParseIx : Input.parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    (hOp : s.readU8 ix.ptr = IxOp.withdrawCollateral)
    (h : CoreCollateralHyps s input dex pfl owner destTok mint vaultPda tokProg trailStart trailCnt ix progId amount)
    (hFlat : ∀ j : UInt64, j.toNat < 8 →
      s.mem (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j + LegOff.active) = 0 ∨
      s.mem (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j + LegOff.side) = SIDE_FLAT) :
    ∃ s', Core.dispatch input s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr pfl + PflOff.capital) =
        s.readU64 (AccountView.dataPtr pfl + PflOff.capital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) =
        s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      MemStackOr s s' (fun x => inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.totalCapital) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x ∨
        transferBalanceWrites vaultPda destTok x) ∧
      (s.cpiBaselineMem.isSome = true → s'.cpiBaselineMem = some s'.mem) := by
  have h9 : (9 : UInt64).toNat = 9 := rfl
  have h1 : 1 ≤ ix.len.toNat := by
    have := UInt64.le_iff_toNat_le.mp h.ixLen
    omega
  rw [TypedChainComposition.dispatch_eq_route hParseIx h1, hOp, route_withdrawCollateral]
  exact core_handleWithdrawCollateral_flat_exists h hFlat

/-- Compiled `Core.dispatch` existence & exact payment for Op 7 (`WithdrawCollateral`, general solvent portfolio). -/
theorem core_dispatch_withdrawCollateral {s : SvmState} {input : Ptr}
    {n : UInt64} {acc0 dex pfl owner destTok mint vaultPda tokProg : AccountView}
    {trailStart trailCnt : UInt64} {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64}
    (hParseIx : Input.parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    (hOp : s.readU8 ix.ptr = IxOp.withdrawCollateral)
    (h : CoreCollateralHyps s input dex pfl owner destTok mint vaultPda tokProg trailStart trailCnt ix progId amount)
    (hLoop : ∀ (t : SvmState), MemStackOr s t (fun _ => False) → t.slot = s.slot →
      t.stackSp = s.stackSp - 80 →
      t.readU64 (t.stackSp + 0) = progId →
      t.readU64 (t.stackSp + 8) = 0 → t.readU64 (t.stackSp + 16) = 0 →
      t.readU64 (t.stackSp + 24) = (if trailCnt > 0 then trailStart else 0) →
      t.readU64 (t.stackSp + 32) = trailCnt →
      ∃ t', Core.Kernels.checkAllLegsFreshLoop (AccountView.dataPtr pfl) t.stackSp s.slot 0 true t = .ok () t' ∧
        MemStackOr t t' (fun _ => False) ∧ t'.cpiHandler = t.cpiHandler ∧
        t'.txDataAllocated = t.txDataAllocated ∧ t'.callerProgramId = t.callerProgramId ∧
        t'.callerSlotPrivileges = t.callerSlotPrivileges ∧ t'.cpiBaselineMem = t.cpiBaselineMem ∧
        t'.cpiBaselineSlots = t.cpiBaselineSlots ∧ t'.linkedCalleeProgs = t.linkedCalleeProgs ∧
        StackRoom t' 449) :
    ∃ s', Core.dispatch input s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr pfl + PflOff.capital) =
        s.readU64 (AccountView.dataPtr pfl + PflOff.capital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) =
        s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      MemStackOr s s' (fun x => inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.totalCapital) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x ∨
        transferBalanceWrites vaultPda destTok x) ∧
      (s.cpiBaselineMem.isSome = true → s'.cpiBaselineMem = some s'.mem) := by
  have h9 : (9 : UInt64).toNat = 9 := rfl
  have h1 : 1 ≤ ix.len.toNat := by
    have := UInt64.le_iff_toNat_le.mp h.ixLen
    omega
  rw [TypedChainComposition.dispatch_eq_route hParseIx h1, hOp, route_withdrawCollateral]
  exact core_handleWithdrawCollateral_exists h hLoop

/-! ### Section 4: Part 1 #82-A Insurance/Buffer CPI Discharge (Ref #101): `CalleeOk` and `PayContract`

Part 2 (`TypedVaultCpiDischarge`) discharges #82-B (`CoreVaultWithdrawPaymentContract`)
and adds concrete positive-payout insurance, buffer, and vault regression witnesses. -/

/-- Exact 7-slot CPI geometry & Core/SPL invariants for compiled Core withdrawal discharge. -/
private theorem cpi7_expectedInfo_key_eq {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {a : AccountView} (wa : AccWindow a) (p : Ptr) :
    cpiInfoKey u.mem (expectedCpiInfo s p a) = accKey s a := by
  have h8 : ABI.accKeyOffset.toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hw := wa.1
  have hnw := wa.2
  have hk : (a + ABI.accKeyOffset).toNat = a.toNat + 8 := u64_add_toNat_noWrap (by omega)
  unfold cpiInfoKey expectedCpiInfo
  dsimp only
  unfold AccountView.keyPtr
  rw [memReadPubkey_eq_readPubkey u]
  exact readPubkey_eq_of_memEqRange (by omega) fun x hx => by
    unfold inSpan at hx
    exact wire.above x (by omega)

private theorem cpi7_expectedMeta_key_eq {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {a : AccountView} (wa : AccWindow a) (w sg : UInt8) :
    cpiMetaKey u.mem (expectedCpiMeta a w sg) = accKey s a := by
  have h8 : ABI.accKeyOffset.toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hw := wa.1
  have hnw := wa.2
  have hk : (a + ABI.accKeyOffset).toNat = a.toNat + 8 := u64_add_toNat_noWrap (by omega)
  unfold cpiMetaKey expectedCpiMeta
  dsimp only
  unfold AccountView.keyPtr
  rw [memReadPubkey_eq_readPubkey u]
  exact readPubkey_eq_of_memEqRange (by omega) fun x hx => by
    unfold inSpan at hx
    exact wire.above x (by omega)

theorem cpi7_resolve_positional {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {dex subj auth destTok mint vaultPda tokProg : AccountView}
    (wire : CpiInvokeSpec s u call program ix
      [(dex, 1, 0), (subj, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]
      [dex, subj, auth, destTok, mint, vaultPda, tokProg])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wins : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg], AccWindow a)
    (nodup : ([dex, subj, auth, destTok, mint, vaultPda, tokProg].map (accKey s)).Nodup) :
    let inv := call.inv u
    resolveCpiInfos u.mem inv = some inv.infos ∧
    inv.infos.length = 7 ∧
    cpiCalleeAccSpecs u.mem inv = inv.infos.map (cpiCalleeAccSpec u.mem inv) ∧
    (inv.infos.map (cpiInfoKey u.mem)).Nodup ∧
    inv.infos = expectedCpiInfosList s call.infosPtr [dex, subj, auth, destTok, mint, vaultPda, tokProg] := by
  intro inv
  have hInfos : inv.infos = expectedCpiInfosList s call.infosPtr [dex, subj, auth, destTok, mint, vaultPda, tokProg] :=
    wire.infos
  have hLenI : inv.infos.length = 7 := by
    rw [hInfos]
    rfl
  have hMapI : inv.infos.map (cpiInfoKey u.mem) =
      [dex, subj, auth, destTok, mint, vaultPda, tokProg].map (accKey s) := by
    rw [hInfos]
    have h8 : (56 : UInt64).toNat = 56 := rfl
    simp only [expectedCpiInfosList, List.map_cons, List.map_nil]
    rw [cpi7_expectedInfo_key_eq wire hi (wins _ (by simp)),
        cpi7_expectedInfo_key_eq wire hi (wins _ (by simp)),
        cpi7_expectedInfo_key_eq wire hi (wins _ (by simp)),
        cpi7_expectedInfo_key_eq wire hi (wins _ (by simp)),
        cpi7_expectedInfo_key_eq wire hi (wins _ (by simp)),
        cpi7_expectedInfo_key_eq wire hi (wins _ (by simp)),
        cpi7_expectedInfo_key_eq wire hi (wins _ (by simp))]
  have hNdI : (inv.infos.map (cpiInfoKey u.mem)).Nodup := by
    rw [hMapI]
    exact nodup
  have hMapM : (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).map (cpiMetaKey u.mem) =
      inv.infos.map (cpiInfoKey u.mem) := by
    rw [wire.metas, hMapI]
    simp only [expectedCpiMetasList, List.map_cons, List.map_nil]
    rw [cpi7_expectedMeta_key_eq wire hi (wins _ (by simp)),
        cpi7_expectedMeta_key_eq wire hi (wins _ (by simp)),
        cpi7_expectedMeta_key_eq wire hi (wins _ (by simp)),
        cpi7_expectedMeta_key_eq wire hi (wins _ (by simp)),
        cpi7_expectedMeta_key_eq wire hi (wins _ (by simp)),
        cpi7_expectedMeta_key_eq wire hi (wins _ (by simp)),
        cpi7_expectedMeta_key_eq wire hi (wins _ (by simp))]
  have hRes : resolveCpiInfos u.mem inv = some inv.infos := by
    unfold resolveCpiInfos
    rw [hMapM]
    exact cpi_resolveKeys_positional_of_nodup (cpiInfoKey u.mem) inv.infos hNdI
  have hSpecs : cpiCalleeAccSpecs u.mem inv = inv.infos.map (cpiCalleeAccSpec u.mem inv) := by
    unfold cpiCalleeAccSpecs
    rw [hRes]
    exact cpiCalleeAccSpecsOf_eq_map_of_nodup u.mem inv inv.infos hNdI
  exact ⟨hRes, hLenI, hSpecs, hNdI, hInfos⟩

private theorem totalAccsBytes_map_le {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (infos : List CpiAccountInfo)
    (hLenMax : ∀ info ∈ infos, info.dataLen ≤ MAX_ACCOUNT_DATA_LEN) :
    totalAccsBytes (infos.map (cpiCalleeAccSpec mem inv)) ≤ infos.length * 10_496_104 ∧
    ∀ info ∈ infos, info.dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  induction infos with
  | nil => exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | cons a rest ih =>
    have ha : a.dataLen ≤ MAX_ACCOUNT_DATA_LEN := hLenMax a List.mem_cons_self
    have hMax : MAX_ACCOUNT_DATA_LEN.toNat = 10_485_760 := rfl
    have hRound : ABI.accStrideRoundAdd.toNat = 10343 := by decide
    have hDsz : a.dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
      have := UInt64.le_iff_toNat_le.mp ha
      omega
    have hStr := accStride_bounds a.dataLen hDsz
    have hRec := ih fun x hx => hLenMax x (List.mem_cons_of_mem a hx)
    refine ⟨?_, fun x hx => ?_⟩
    · simp only [List.map_cons, List.length_cons, Nat.succ_mul]
      have hCons : totalAccsBytes (cpiCalleeAccSpec mem inv a :: rest.map (cpiCalleeAccSpec mem inv)) =
          (cpiCalleeAccSpec mem inv a).stride.toNat + totalAccsBytes (rest.map (cpiCalleeAccSpec mem inv)) := by
        simp only [totalAccsBytes, List.length_cons]
        rfl
      rw [hCons]
      have hStrEq : (cpiCalleeAccSpec mem inv a).stride = (a.dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := rfl
      rw [hStrEq]
      have := UInt64.le_iff_toNat_le.mp ha
      omega
    · rcases List.mem_cons.mp hx with rfl | htl
      · exact hDsz
      · exact hRec.2 x htl

theorem cpi7_marshal_some {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {dex subj auth destTok mint vaultPda tokProg : AccountView}
    (wire : CpiInvokeSpec s u call program ix
      [(dex, 1, 0), (subj, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]
      [dex, subj, auth, destTok, mint, vaultPda, tokProg])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wins : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg], AccWindow a)
    (nodup : ([dex, subj, auth, destTok, mint, vaultPda, tokProg].map (accKey s)).Nodup)
    (hLenMax : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg],
      s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (hIx9 : ix.len = 9) (calleeId : Pubkey) :
    ∃ cs, marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs := by
  obtain ⟨hRes, hLenI, hSpecs, -, hInfos⟩ := cpi7_resolve_positional wire hi wins nodup
  have hInfoMax : ∀ info ∈ (call.inv u).infos, info.dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
    intro info hMem
    rw [hInfos] at hMem
    simp only [expectedCpiInfosList, List.mem_cons, List.mem_nil_iff, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hLenMax dex (by simp)
    · exact hLenMax subj (by simp)
    · exact hLenMax auth (by simp)
    · exact hLenMax destTok (by simp)
    · exact hLenMax mint (by simp)
    · exact hLenMax vaultPda (by simp)
    · exact hLenMax tokProg (by simp)
  obtain ⟨hTotLe, hDataSmall⟩ := totalAccsBytes_map_le (mem := u.mem) (inv := call.inv u) (call.inv u).infos hInfoMax
  have hBnd : CpiCalleeMarshalBounds u.mem (call.inv u) := by
    unfold CpiCalleeMarshalBounds
    rw [hRes]
    dsimp only
    rw [hLenI, hSpecs]
    refine ⟨by omega, hDataSmall, ?_⟩
    have hAccLo : ACC_MEM_LO.toNat = 0x4_0000_0000 := rfl
    have hDl : (call.inv u).dataLen.toNat = 9 := by
        rw [wire.dataLen, hIx9]
        rfl
    omega
  unfold marshalCpiCalleeState marshalCpiCalleeStateWith
  rw [(cpiCalleeMarshalBoundsBool_eq_true_iff u.mem (call.inv u)).mpr hBnd]
  exact ⟨_, rfl⟩

theorem expectedInfos_get {s : SvmState} {p : Ptr}
    {dex subj auth destTok mint vaultPda tokProg : AccountView} :
    let infos := expectedCpiInfosList s p [dex, subj, auth, destTok, mint, vaultPda, tokProg]
    infos[0]? = some (expectedCpiInfo s p dex) ∧
    infos[1]? = some (expectedCpiInfo s (p + 56) subj) ∧
    infos[2]? = some (expectedCpiInfo s (p + 56 + 56) auth) ∧
    infos[3]? = some (expectedCpiInfo s (p + 56 + 56 + 56) destTok) ∧
    infos[4]? = some (expectedCpiInfo s (p + 56 + 56 + 56 + 56) mint) ∧
    infos[5]? = some (expectedCpiInfo s (p + 56 + 56 + 56 + 56 + 56) vaultPda) ∧
    infos[6]? = some (expectedCpiInfo s (p + 56 + 56 + 56 + 56 + 56 + 56) tokProg) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem u64ToLeBytes_word_of_memReadBytes {mem : UInt64 → UInt8} {p : Ptr} {op : UInt8} {amt : UInt64}
    (h : memReadBytes mem p 9 = [op] ++ u64ToLeBytes amt) :
    mem p = op ∧ (∀ i : Nat, i < 8 → mem (p + 1 + UInt64.ofNat i) = u64Byte amt i) := by
  have h1 := memReadBytes_add mem p 1 8
  rw [show (1 + 8 : Nat) = 9 from rfl, h] at h1
  simp only [memReadBytes, List.singleton_append] at h1
  have hOp : mem p = op := ((List.cons.inj h1).1).symm
  have hTail : memReadBytes mem (p + 1) 8 = u64ToLeBytes amt := by
    have hR := ((List.cons.inj h1).2).symm
    exact hR
  rw [memReadBytes_8_eq_u64ToLeBytes] at hTail
  have hAmt : memReadU64 mem (p + 1) = amt := u64ToLeBytes_injective hTail
  refine ⟨hOp, fun i hi => ?_⟩
  rw [← hAmt]
  have hBytes := memReadBytes_8_eq_u64ToLeBytes mem (p + 1)
  have hIdx := congrArg (·[i]?) hBytes
  have hByteAt : (memReadBytes mem (p + 1) 8)[i]? = some (mem (p + 1 + UInt64.ofNat i)) := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [memReadBytes]
    · simp [memReadBytes, u64_add_assoc]
    · simp [memReadBytes, u64_add_assoc]
    · simp [memReadBytes, u64_add_assoc]
    · simp [memReadBytes, u64_add_assoc]
    · simp [memReadBytes, u64_add_assoc]
    · simp [memReadBytes, u64_add_assoc]
    · simp [memReadBytes, u64_add_assoc]
  have hU64At : (u64ToLeBytes (memReadU64 mem (p + 1)))[i]? = some (u64Byte (memReadU64 mem (p + 1)) i) := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rfl
  rw [hByteAt, hU64At] at hIdx
  exact Option.some.inj hIdx

private theorem cpi7_readU64_of_u64Byte (cs : SvmState) (p v : UInt64)
    (hb : ∀ i : Nat, i < 8 → cs.mem (p + UInt64.ofNat i) = u64Byte v i) :
    cs.readU64 p = v := by
  rw [← memReadU64_eq_readU64 cs]
  apply u64ToLeBytes_injective
  rw [← memReadBytes_8_eq_u64ToLeBytes]
  have h0 : cs.mem p = u64Byte v 0 := by simpa [u64_add_0] using hb 0 (by decide)
  have h1 : cs.mem (p + 1) = u64Byte v 1 := hb 1 (by decide)
  have h2 : cs.mem (p + 2) = u64Byte v 2 := hb 2 (by decide)
  have h3 : cs.mem (p + 3) = u64Byte v 3 := hb 3 (by decide)
  have h4 : cs.mem (p + 4) = u64Byte v 4 := hb 4 (by decide)
  have h5 : cs.mem (p + 5) = u64Byte v 5 := hb 5 (by decide)
  have h6 : cs.mem (p + 6) = u64Byte v 6 := hb 6 (by decide)
  have h7 : cs.mem (p + 7) = u64Byte v 7 := hb 7 (by decide)
  simp [memReadBytes, u64ToLeBytes, u64_add_assoc, u64Byte, h0, h1, h2, h3, h4, h5, h6, h7]

theorem cpi7_readU64_data {calleeId : Pubkey} {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {dex subj auth destTok mint vaultPda tokProg : AccountView}
    {cs : SvmState}
    (wire : CpiInvokeSpec s u call program ix
      [(dex, 1, 0), (subj, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]
      [dex, subj, auth, destTok, mint, vaultPda, tokProg])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg], inAccMem a 88)
    (nodup : ([dex, subj, auth, destTok, mint, vaultPda, tokProg].map (accKey s)).Nodup)
    (hM : marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs)
    (k : Nat) (hk : k < 7) {v : AccountView} {pInfo : Ptr}
    (hVk : [dex, subj, auth, destTok, mint, vaultPda, tokProg][k]? = some v)
    (hIk : (call.inv u).infos[k]? = some (expectedCpiInfo s pInfo v))
    {off : UInt64} (hFit : off.toNat + 8 ≤ (s.readU64 (v + ABI.accDataLenOffset)).toNat)
    (hSrcNW : v.dataPtr.toNat + off.toNat + 8 ≤ 2 ^ 64) :
    cs.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + off) =
      s.readU64 (v.dataPtr + off) := by
  have wins : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg], AccWindow a := fun a ha =>
    AccWindow.of_inAccMem88 (mems a ha)
  obtain ⟨hRes, hLenI, hSpecs, _, _⟩ := cpi7_resolve_positional wire hi wins nodup
  obtain ⟨_, hInfoK⟩ := List.getElem_of_getElem? hIk
  have hkLen : k < (call.inv u).infos.length := by
      rw [hLenI]
      exact hk
  have hNonDup : ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'(by
      rw [cpiCalleeAccSpecs_length hRes]
      exact hkLen)).isDup =
      false := by
    simp only [hSpecs, List.getElem_map]
    rfl
  have hDataLen : ((call.inv u).infos[k]'hkLen).dataLen = s.readU64 (v + ABI.accDataLenOffset) := by
    rw [hInfoK]
    rfl
  have hDataPtr : ((call.inv u).infos[k]'hkLen).dataPtr = v.dataPtr := by
    rw [hInfoK]
    rfl
  have hOffU : UInt64.ofNat off.toNat = off := UInt64.ofNat_toNat
  have h1 := marshalCpiCalleeState_data_u64 hM hRes hkLen hNonDup
    (hoff := by
        rw [hDataLen]
        exact hFit) (hSrcNW := by
        rw [hDataPtr]
        exact hSrcNW)
  rw [hOffU, hDataPtr] at h1
  have hW := mems v (List.mem_of_getElem? hVk)
  have hv1 := hW.1
  have hv2 := hW.2
  have hVData : v.dataPtr.toNat = v.toNat + 88 := dataPtr_toNat_of_lt (a := v) (by omega)
  have hVAbv : STACK_MEM_HI.toNat ≤ v.dataPtr.toNat := by omega
  have hRdU : memReadU64 u.mem (v.dataPtr + off) = s.readU64 (v.dataPtr + off) := by
    rw [memReadU64_eq_readU64 u]
    have hOffNW : (v.dataPtr + off).toNat = v.dataPtr.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    refine readU64_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      have h8 : (8 : UInt64).toNat = 8 := rfl
      exact wire.above x (by omega)
  exact h1.trans hRdU

theorem cpi7_data_byte {calleeId : Pubkey} {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {dex subj auth destTok mint vaultPda tokProg : AccountView}
    {cs : SvmState}
    (wire : CpiInvokeSpec s u call program ix
      [(dex, 1, 0), (subj, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]
      [dex, subj, auth, destTok, mint, vaultPda, tokProg])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg], inAccMem a 88)
    (nodup : ([dex, subj, auth, destTok, mint, vaultPda, tokProg].map (accKey s)).Nodup)
    (hM : marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs)
    (k : Nat) (hk : k < 7) {v : AccountView} {pInfo : Ptr}
    (hVk : [dex, subj, auth, destTok, mint, vaultPda, tokProg][k]? = some v)
    (hIk : (call.inv u).infos[k]? = some (expectedCpiInfo s pInfo v))
    {off : UInt64} (hFit : off.toNat < (s.readU64 (v + ABI.accDataLenOffset)).toNat)
    (hSrcNW : v.dataPtr.toNat + off.toNat < 2 ^ 64) :
    cs.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + off) =
      s.mem (v.dataPtr + off) := by
  have wins : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg], AccWindow a := fun a ha =>
    AccWindow.of_inAccMem88 (mems a ha)
  obtain ⟨hRes, hLenI, hSpecs, _, _⟩ := cpi7_resolve_positional wire hi wins nodup
  obtain ⟨_, hInfoK⟩ := List.getElem_of_getElem? hIk
  have hkLen : k < (call.inv u).infos.length := by
      rw [hLenI]
      exact hk
  have hNonDup : ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'(by
      rw [cpiCalleeAccSpecs_length hRes]
      exact hkLen)).isDup =
      false := by
    simp only [hSpecs, List.getElem_map]
    rfl
  have hDataLen : ((call.inv u).infos[k]'hkLen).dataLen = s.readU64 (v + ABI.accDataLenOffset) := by
    rw [hInfoK]
    rfl
  have hDataPtr : ((call.inv u).infos[k]'hkLen).dataPtr = v.dataPtr := by
    rw [hInfoK]
    rfl
  have hOffU : UInt64.ofNat off.toNat = off := UInt64.ofNat_toNat
  have h1 := marshalCpiCalleeState_data_byte hM hRes hkLen hNonDup
    (hoff := by
        rw [hDataLen]
        exact hFit)
  rw [hOffU, hDataPtr] at h1
  have hW := mems v (List.mem_of_getElem? hVk)
  have hv1 := hW.1
  have hv2 := hW.2
  have hVData : v.dataPtr.toNat = v.toNat + 88 := dataPtr_toNat_of_lt (a := v) (by omega)
  have hOffNW : (v.dataPtr + off).toNat = v.dataPtr.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  exact h1.trans (wire.above (v.dataPtr + off) (by omega))

theorem cpi7_readPubkey_data {calleeId : Pubkey} {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {dex subj auth destTok mint vaultPda tokProg : AccountView}
    {cs : SvmState}
    (wire : CpiInvokeSpec s u call program ix
      [(dex, 1, 0), (subj, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]
      [dex, subj, auth, destTok, mint, vaultPda, tokProg])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg], inAccMem a 88)
    (nodup : ([dex, subj, auth, destTok, mint, vaultPda, tokProg].map (accKey s)).Nodup)
    (hM : marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs)
    (k : Nat) (hk : k < 7) {v : AccountView} {pInfo : Ptr}
    (hVk : [dex, subj, auth, destTok, mint, vaultPda, tokProg][k]? = some v)
    (hIk : (call.inv u).infos[k]? = some (expectedCpiInfo s pInfo v))
    {off : UInt64} (hFit : off.toNat + 32 ≤ (s.readU64 (v + ABI.accDataLenOffset)).toNat)
    (hSrcNW : v.dataPtr.toNat + off.toNat + 32 ≤ 2 ^ 64) :
    readPubkey cs (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + off) =
      readPubkey s (v.dataPtr + off) := by
  have wins : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg], AccWindow a := fun a ha =>
    AccWindow.of_inAccMem88 (mems a ha)
  have hv := marshalCpiCalleeState_valid_input hM
  obtain ⟨hRes, hLenI, hSpecs, _, _⟩ := cpi7_resolve_positional wire hi wins nodup
  have hkS : k < (cpiCalleeAccSpecs u.mem (call.inv u)).length := by
    rw [cpiCalleeAccSpecs_length hRes, hLenI]
    exact hk
  obtain ⟨_, hInfoK⟩ := List.getElem_of_getElem? hIk
  have hkLen : k < (call.inv u).infos.length := by
      rw [hLenI]
      exact hk
  have hSpecEq : (cpiCalleeAccSpecs u.mem (call.inv u))[k]'hkS =
      cpiCalleeAccSpec u.mem (call.inv u) ((call.inv u).infos[k]'hkLen) := by
    simp only [hSpecs, List.getElem_map]
  have hDL : ((call.inv u).infos[k]'hkLen).dataLen = s.readU64 (v + ABI.accDataLenOffset) := by
    rw [hInfoK]
    rfl
  have hP := hv.accPtr_toNat (Nat.le_of_lt hkS)
  have hStr : accOffsetNat (cpiCalleeAccSpecs u.mem (call.inv u)) k +
      ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'hkS).stride.toNat ≤
      totalAccsBytes (cpiCalleeAccSpecs u.mem (call.inv u)) :=
    accOffsetNat_add_stride_le_total hkS
  have hBnd := (marshalCpiCalleeState_fields hM).1
  simp only [CpiCalleeMarshalBounds, hRes] at hBnd
  have hDsmall := hBnd.2.1 ((call.inv u).infos[k]'hkLen) (List.getElem_mem hkLen)
  have hStrB := accStride_bounds ((call.inv u).infos[k]'hkLen).dataLen hDsmall
  have hNoW := hv.noWrap
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := by decide
  have hStrEq : ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'hkS).stride =
      (((call.inv u).infos[k]'hkLen).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    rw [hSpecEq]
    rfl
  have h88Len : 88 + (s.readU64 (v + ABI.accDataLenOffset)).toNat ≤
      ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'hkS).stride.toNat := by
    have h1 := hStrB.1
    rw [hStrEq, ← hDL]
    omega
  have hCData : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k)).toNat =
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k).toNat + 88 :=
    dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) (by omega)
  have hDstNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + off).toNat +
      32 ≤ 2 ^ 64 := by
    have := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k))
      (b := off) (by omega)
    omega
  have hw0 := cpi7_readU64_data wire hi mems nodup hM k hk hVk hIk (off := off) (by omega) (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have hS8 : (v.dataPtr + off).toNat = v.dataPtr.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have hOff8 : (off + 8).toNat = off.toNat + 8 := u64_add_toNat_noWrap (by omega)
  have hOff16 : (off + 16).toNat = off.toNat + 16 := u64_add_toNat_noWrap (by omega)
  have hOff24 : (off + 24).toNat = off.toNat + 24 := u64_add_toNat_noWrap (by omega)
  have hw8 := cpi7_readU64_data wire hi mems nodup hM k hk hVk hIk (off := off + 8) (by omega) (by omega)
  have hw16 := cpi7_readU64_data wire hi mems nodup hM k hk hVk hIk (off := off + 16) (by omega) (by omega)
  have hw24 := cpi7_readU64_data wire hi mems nodup hM k hk hVk hIk (off := off + 24) (by omega) (by omega)
  rw [← u64_add_assoc] at hw8 hw16 hw24
  unfold readPubkey
  rw [hw0, hw8, hw16, hw24, ← u64_add_assoc v.dataPtr, ← u64_add_assoc v.dataPtr, ← u64_add_assoc v.dataPtr]

theorem cpi7_readU32_data {calleeId : Pubkey} {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {dex subj auth destTok mint vaultPda tokProg : AccountView}
    {cs : SvmState}
    (wire : CpiInvokeSpec s u call program ix
      [(dex, 1, 0), (subj, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]
      [dex, subj, auth, destTok, mint, vaultPda, tokProg])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg], inAccMem a 88)
    (nodup : ([dex, subj, auth, destTok, mint, vaultPda, tokProg].map (accKey s)).Nodup)
    (hM : marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs)
    (k : Nat) (hk : k < 7) {v : AccountView} {pInfo : Ptr}
    (hVk : [dex, subj, auth, destTok, mint, vaultPda, tokProg][k]? = some v)
    (hIk : (call.inv u).infos[k]? = some (expectedCpiInfo s pInfo v))
    {off : UInt64} (hFit : off.toNat + 4 ≤ (s.readU64 (v + ABI.accDataLenOffset)).toNat)
    (hSrcNW : v.dataPtr.toNat + off.toNat + 4 ≤ 2 ^ 64) :
    cs.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + off) =
      s.readU32 (v.dataPtr + off) := by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have h2 : (2 : UInt64).toNat = 2 := rfl
  have h3 : (3 : UInt64).toNat = 3 := rfl
  have b0 := cpi7_data_byte wire hi mems nodup hM k hk hVk hIk (off := off) (by omega) (by omega)
  have b1 := cpi7_data_byte wire hi mems nodup hM k hk hVk hIk (off := off + 1)
    (by
        rw [u64_add_toNat_noWrap (by
            rw [h1]
            omega), h1]
        omega)
    (by
        rw [u64_add_toNat_noWrap (by
            rw [h1]
            omega), h1]
        omega)
  have b2 := cpi7_data_byte wire hi mems nodup hM k hk hVk hIk (off := off + 2)
    (by
        rw [u64_add_toNat_noWrap (by
            rw [h2]
            omega), h2]
        omega)
    (by
        rw [u64_add_toNat_noWrap (by
            rw [h2]
            omega), h2]
        omega)
  have b3 := cpi7_data_byte wire hi mems nodup hM k hk hVk hIk (off := off + 3)
    (by
        rw [u64_add_toNat_noWrap (by
            rw [h3]
            omega), h3]
        omega)
    (by
        rw [u64_add_toNat_noWrap (by
            rw [h3]
            omega), h3]
        omega)
  unfold SvmState.readU32
  rw [← u64_add_assoc] at b1 b2 b3
  rw [b0, b1, b2, b3,
    ← u64_add_assoc v.dataPtr, ← u64_add_assoc v.dataPtr, ← u64_add_assoc v.dataPtr]

theorem cpi7_valid_slot_meta {calleeId : Pubkey} {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {dex subj auth destTok mint vaultPda tokProg : AccountView}
    {cs : SvmState}
    (wire : CpiInvokeSpec s u call program ix
      [(dex, 1, 0), (subj, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]
      [dex, subj, auth, destTok, mint, vaultPda, tokProg])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wins : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg], AccWindow a)
    (nodup : ([dex, subj, auth, destTok, mint, vaultPda, tokProg].map (accKey s)).Nodup)
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hM : marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs) :
    let specs := cpiCalleeAccSpecs u.mem (call.inv u)
    let c0 := accPtr ACC_MEM_LO specs 0
    let c1 := accPtr ACC_MEM_LO specs 1
    let c2 := accPtr ACC_MEM_LO specs 2
    let c3 := accPtr ACC_MEM_LO specs 3
    let c4 := accPtr ACC_MEM_LO specs 4
    let c5 := accPtr ACC_MEM_LO specs 5
    let c6 := accPtr ACC_MEM_LO specs 6
    (∀ k : Fin 7, cs.mem (accPtr ACC_MEM_LO specs k.1) = ABI.nonDupMarker ∧
      (specs[k.1]'(by
        rw [cpiCalleeAccSpecs_length (cpi7_resolve_positional wire hi wins nodup).1,
          (cpi7_resolve_positional wire hi wins nodup).2.1]
        exact k.2)).isDup = false) ∧
    (accKey cs c0 = accKey s dex ∧ accKey cs c1 = accKey s subj ∧ accKey cs c2 = accKey s auth ∧
     accKey cs c3 = accKey s destTok ∧ accKey cs c4 = accKey s mint ∧ accKey cs c5 = accKey s vaultPda ∧
     accKey cs c6 = accKey s tokProg) ∧
    (accOwner cs c0 = accOwner s dex ∧ accOwner cs c1 = accOwner s subj ∧
     accOwner cs c3 = accOwner s destTok ∧ accOwner cs c4 = accOwner s mint ∧
     accOwner cs c5 = accOwner s vaultPda) ∧
    (cs.readU64 (c0 + ABI.accDataLenOffset) = s.readU64 (dex + ABI.accDataLenOffset) ∧
     cs.readU64 (c1 + ABI.accDataLenOffset) = s.readU64 (subj + ABI.accDataLenOffset) ∧
     cs.readU64 (c3 + ABI.accDataLenOffset) = s.readU64 (destTok + ABI.accDataLenOffset) ∧
     cs.readU64 (c4 + ABI.accDataLenOffset) = s.readU64 (mint + ABI.accDataLenOffset) ∧
     cs.readU64 (c5 + ABI.accDataLenOffset) = s.readU64 (vaultPda + ABI.accDataLenOffset)) ∧
    cs.mem (c0 + ABI.accIsWritableOffset) ≠ 0 ∧ cs.mem (c1 + ABI.accIsWritableOffset) ≠ 0 ∧
    cs.mem (c3 + ABI.accIsWritableOffset) ≠ 0 ∧ cs.mem (c5 + ABI.accIsWritableOffset) ≠ 0 ∧
    cs.mem (c2 + ABI.accIsSignerOffset) ≠ 0 ∧
    SplTokenSpecs.accCallerWritable cs c3 = true ∧ SplTokenSpecs.accCallerWritable cs c5 = true ∧
    (∀ k : Fin 7, CallerAccount cs (accPtr ACC_MEM_LO specs k.1)) := by
  intro specs c0 c1 c2 c3 c4 c5 c6
  have hv := marshalCpiCalleeState_valid_input hM
  obtain ⟨hRes, hLenI, hSpecs, _, hInfos⟩ := cpi7_resolve_positional wire hi wins nodup
  have hSLen : specs.length = 7 := by
    change (cpiCalleeAccSpecs u.mem (call.inv u)).length = 7
    rw [cpiCalleeAccSpecs_length hRes, hLenI]
  have hNonDup : ∀ k : Fin 7, (specs[k.1]'(by
      rw [hSLen]
      exact k.2)).isDup = false := by
    intro k
    change ((cpiCalleeAccSpecs u.mem (call.inv u))[k.1]'(by
        rw [hSLen]
        exact k.2)).isDup = false
    simp only [hSpecs, List.getElem_map]
    rfl
  have hNDM : ∀ k : Fin 7, cs.mem (accPtr ACC_MEM_LO specs k.1) = ABI.nonDupMarker := by
    intro k
    have hsl := hv.slotsValid k.1 (by
        rw [hSLen]
        exact k.2)
    unfold ValidAccSlot at hsl
    have hD : (specs[k.1]'(by
        rw [hSLen]
        exact k.2)).isDup = false := hNonDup k
    rw [hD] at hsl
    exact hsl.1
  have hPrivRes := (cpiMetasResolveOk_eq_true_iff u.mem (call.inv u)).mp hPriv
  obtain ⟨_, _, _, hMLZ, resP, hResP, hCheck⟩ := hPrivRes
  have hResEq : resP = (call.inv u).infos := Option.some.inj (hResP.symm.trans hRes)
  subst hResEq
  have hMetasLen : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat).length = 7 := by
    rw [wire.metas]
    rfl
  have hMLne : (call.inv u).metasLen ≠ 0 := fun h0 => by
    have hL0 : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat).length = 0 := by
      rw [h0]
      rfl
    omega
  have hMPne : (call.inv u).metasPtr ≠ 0 := hMLZ hMLne
  have hKeyU : ∀ {a : AccountView}, AccWindow a → accKey u a = accKey s a := fun {a} wa => by
    have hw := wa.1
    have hnw := wa.2
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hk : (AccountView.keyPtr a).toNat = a.toNat + 8 := by
      unfold AccountView.keyPtr
      exact u64_add_toNat_noWrap (by omega)
    exact readPubkey_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      exact wire.above x (by omega)
  have hOwnU : ∀ {a : AccountView}, AccWindow a → accOwner u a = accOwner s a := fun {a} wa => by
    have hw := wa.1
    have hnw := wa.2
    have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have ho : (AccountView.ownerPtr a).toNat = a.toNat + 40 := by
      unfold AccountView.ownerPtr
      exact u64_add_toNat_noWrap (by omega)
    exact readPubkey_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      exact wire.above x (by omega)
  have hLenU : ∀ {a : AccountView}, AccWindow a →
      u.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) := fun {a} wa => by
    have hw := wa.1
    have hnw := wa.2
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hl : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      exact wire.above x (by omega)
  have hSpecFields : ∀ (k : Nat) (hk : k < 7) (v : AccountView) (pInfo : Ptr),
      (call.inv u).infos[k]? = some (expectedCpiInfo s pInfo v) → AccWindow v →
      accKey cs (accPtr ACC_MEM_LO specs k) = accKey s v ∧
      accOwner cs (accPtr ACC_MEM_LO specs k) = accOwner s v ∧
      cs.readU64 (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset) = s.readU64 (v + ABI.accDataLenOffset) := by
    intro k hk v pInfo hIk wv
    obtain ⟨_, hInfo⟩ := List.getElem_of_getElem? hIk
    have hk' : k < specs.length := by
        rw [hSLen]
        exact hk
    have hsp := hv.slotsValid k hk'
    unfold ValidAccSlot at hsp
    have hD : (specs[k]'hk').isDup = false := hNonDup ⟨k, hk⟩
    rw [hD] at hsp
    have hSpecK : specs[k]'hk' = cpiCalleeAccSpec u.mem (call.inv u) ((call.inv u).infos[k]'(by
        rw [hLenI]
        exact hk)) := by
      change (cpiCalleeAccSpecs u.mem (call.inv u))[k]'hk' = _
      simp only [hSpecs, List.getElem_map]
    rw [hSpecK, hInfo] at hsp
    have hKeyEq : memReadPubkey u.mem (expectedCpiInfo s pInfo v).keyPtr = accKey s v := by
      change memReadPubkey u.mem (v + ABI.accKeyOffset) = accKey s v
      rw [memReadPubkey_eq_readPubkey u]
      exact hKeyU wv
    have hOwnEq : memReadPubkey u.mem (expectedCpiInfo s pInfo v).ownerPtr = accOwner s v := by
      change memReadPubkey u.mem (v + ABI.accOwnerOffset) = accOwner s v
      rw [memReadPubkey_eq_readPubkey u]
      exact hOwnU wv
    exact ⟨hsp.2.2.2.2.1.trans hKeyEq, hsp.2.2.2.2.2.1.trans hOwnEq, hsp.2.2.2.2.2.2.2.1⟩
  have hWrAllow : ∀ (k : Nat) (hk : k < 7) (v : AccountView) (pInfo : Ptr) (sg : UInt8),
      (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[k]? = some (expectedCpiMeta v 1 sg) →
      (call.inv u).infos[k]? = some (expectedCpiInfo s pInfo v) →
      cs.mem (accPtr ACC_MEM_LO specs k + ABI.accIsWritableOffset) ≠ 0 ∧
      SplTokenSpecs.accCallerWritable cs (accPtr ACC_MEM_LO specs k) = true := by
    intro k hk v pInfo sg hMk hIk
    have hkM : k < (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat).length := by
      rw [hMetasLen]
      exact hk
    have hkI : k < (call.inv u).infos.length := by
        rw [hLenI]
        exact hk
    obtain ⟨_, hmEl⟩ := List.getElem_of_getElem? hMk
    obtain ⟨_, hiEl⟩ := List.getElem_of_getElem? hIk
    have hc := (hCheck k hkM hkI).1
    rw [hmEl] at hc
    have hCw : (cpiCallerPrivileges (call.inv u).callerSlotPrivileges u.mem ((call.inv u).infos[k]'hkI)).2 = true := by
      simp only [expectedCpiMeta, Bool.or_eq_true, Bool.not_eq_true'] at hc
      rcases hc with hF | hT
      · exact absurd hF (by decide)
      · exact hT
    have hCalWr : cpiCalleeIsWritable u.mem (call.inv u) k ((call.inv u).infos[k]'hkI) = true := by
      unfold cpiCalleeIsWritable
      have hNeg : (!(cpiCallerPrivileges (call.inv u).callerSlotPrivileges u.mem ((call.inv u).infos[k]'hkI)).2 ||
          (call.inv u).metasLen == 0 || (call.inv u).metasPtr == 0) = false := by
        simp [hCw, hMLne, hMPne]
      have hEq32 : memEq32 u.mem ((call.inv u).infos[k]'hkI).keyPtr (expectedCpiMeta v 1 sg).pubkeyPtr = true := by
        rw [hiEl]
        exact (memEq32_iff_memReadPubkey u.mem _ _).mpr rfl
      have hWrtTrue : (expectedCpiMeta v 1 sg).isWritable = true := rfl
      simp only [hNeg, Bool.false_eq_true, ↓reduceIte, hMk, hWrtTrue, hEq32]
      rfl
    have hAllow := cpiMetaAllowsWrite_of_calleeWritable u.mem (call.inv u) k ((call.inv u).infos[k]'hkI) hCalWr
    have hk' : k < specs.length := by
        rw [hSLen]
        exact hk
    have hSpecK : specs[k]'hk' = cpiCalleeAccSpec u.mem (call.inv u) ((call.inv u).infos[k]'hkI) := by
      change (cpiCalleeAccSpecs u.mem (call.inv u))[k]'hk' = _
      simp only [hSpecs, List.getElem_map]
    have hW1 : (specs[k]'hk').isWritable = 1 := by
      rw [hSpecK]
      unfold cpiCalleeAccSpec
      simp only [hAllow, ↓reduceIte]
    have hsp := hv.slotsValid k hk'
    unfold ValidAccSlot at hsp
    have hDk : ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'hk').isDup = false := hNonDup ⟨k, hk⟩
    simp only [hDk, Bool.false_eq_true, ↓reduceIte] at hsp
    have hW1' : ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'hk').isWritable = 1 := hW1
    rw [hW1'] at hsp
    have hMemWr : cs.mem (accPtr ACC_MEM_LO specs k + ABI.accIsWritableOffset) ≠ 0 := by
      change cs.readU8 (accPtr ACC_MEM_LO specs k + ABI.accIsWritableOffset) ≠ 0
      rw [hsp.2.2.1]
      decide
    refine ⟨hMemWr, ?_⟩
    have hCsp : cs.callerSlotPrivileges = pinCpiCallerSlots fun p =>
        let idxs := List.range specs.length
        (idxs.find? fun i => p == accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset).bind fun i =>
          match specs[i]? with
          | some spec => if spec.isDup then none else some (spec.isSigner != 0, spec.isWritable != 0)
          | none => none := by
      unfold marshalCpiCalleeState marshalCpiCalleeStateWith at hM
      split at hM
      · cases hM
        rfl
      · cases hM
    have hLim : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs k).toNat := by
      have hP : (accPtr ACC_MEM_LO specs k).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs k :=
        hv.accPtr_toNat (Nat.le_of_lt hk')
      omega
    have hNoW : ACC_MEM_LO.toNat + 8 + totalAccsBytes specs + 8 + (call.inv u).dataLen.toNat + 32 < 2 ^ 64 := hv.noWrap
    have hPkNat : (accPtr ACC_MEM_LO specs k).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs k :=
      hv.accPtr_toNat (Nat.le_of_lt hk')
    have hTotK : accOffsetNat specs k + (specs[k]'hk').stride.toNat ≤ totalAccsBytes specs :=
      accOffsetNat_add_stride_le_total hk'
    have hBnd := (marshalCpiCalleeState_fields hM).1
    simp only [CpiCalleeMarshalBounds, hRes] at hBnd
    have hStr88 : ∀ j (hj : j < specs.length), 88 ≤ (specs[j]'hj).stride.toNat := fun j hj => by
      have hjI : j < (call.inv u).infos.length := by
          rw [cpiCalleeAccSpecs_length hRes] at hj
          exact hj
      have hSpecJ : specs[j]'hj = cpiCalleeAccSpec u.mem (call.inv u) ((call.inv u).infos[j]'hjI) := by
        change (cpiCalleeAccSpecs u.mem (call.inv u))[j]'hj = _
        simp only [hSpecs, List.getElem_map]
      have hDs := hBnd.2.1 ((call.inv u).infos[j]'hjI) (List.getElem_mem hjI)
      have hSb := accStride_bounds ((call.inv u).infos[j]'hjI).dataLen hDs
      have hStrEq : (specs[j]'hj).stride =
          (((call.inv u).infos[j]'hjI).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
        rw [hSpecJ]
        rfl
      rw [hStrEq]
      omega
    have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
    have hSk := hStr88 k hk'
    have hK72 : (accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset).toNat =
        (accPtr ACC_MEM_LO specs k).toNat + 72 :=
      u64_add_toNat_noWrap (by omega)
    have hNz : accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset ≠ 0 := fun hz => by
      have h0 := congrArg UInt64.toNat hz
      have hLo : 0 < ACC_MEM_LO.toNat := by decide
      rw [hK72] at h0
      simp only [UInt64.toNat_zero] at h0
      omega
    have hEqIdxs : ∀ i : Nat, i < 7 →
        (accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset ==
          accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset) = decide (i = k) := by
      intro i hi7
      have hi' : i < specs.length := by
          rw [hSLen]
          exact hi7
      have hPi : (accPtr ACC_MEM_LO specs i).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs i :=
        hv.accPtr_toNat (Nat.le_of_lt hi')
      have hTi : accOffsetNat specs i + (specs[i]'hi').stride.toNat ≤ totalAccsBytes specs :=
        accOffsetNat_add_stride_le_total hi'
      have hSi := hStr88 i hi'
      have hI72 : (accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset).toNat =
          (accPtr ACC_MEM_LO specs i).toNat + 72 :=
        u64_add_toNat_noWrap (by omega)
      by_cases hik : i = k
      · subst hik
        simp
      · have hDj : spansDisjoint (accPtr ACC_MEM_LO specs i) (specs[i]'hi').stride
            (accPtr ACC_MEM_LO specs k) (specs[k]'hk').stride := hv.slots_disjoint hi' hk' hik
        unfold spansDisjoint at hDj
        have hNe : accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset ≠
            accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset := fun he => by
          have hNat := congrArg UInt64.toNat he
          rw [hK72, hI72] at hNat
          rcases hDj with hl | hr
          · omega
          · omega
        rw [beq_false_of_ne hNe, decide_eq_false hik]
    have hFind : (List.range specs.length).find?
        (fun i => accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset ==
          accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset) = some k := by
      rw [hSLen]
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [List.range_succ, List.range_zero, List.nil_append,
        List.cons_append, List.find?]
      all_goals rw [hEqIdxs 0 (by decide), hEqIdxs 1 (by decide), hEqIdxs 2 (by decide),
        hEqIdxs 3 (by decide), hEqIdxs 4 (by decide), hEqIdxs 5 (by decide), hEqIdxs 6 (by decide)]
      all_goals decide
    unfold SplTokenSpecs.accCallerWritable
    rw [hCsp]
    unfold pinCpiCallerSlots
    rw [beq_false_of_ne hNz]
    dsimp only
    rw [hFind]
    simp only [Option.bind_some, List.getElem?_eq_getElem hk', hNonDup ⟨k, hk⟩, Bool.false_eq_true, ↓reduceIte, hW1]
    decide
  have hSg2 : cs.mem (c2 + ABI.accIsSignerOffset) ≠ 0 := by
    have hkM : 2 < (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat).length := by
      rw [hMetasLen]
      decide
    have hkI : 2 < (call.inv u).infos.length := by
        rw [hLenI]
        decide
    have hM2 : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[2]? =
        some (expectedCpiMeta auth 0 1) := by
      rw [wire.metas]
      rfl
    have hI2 : (call.inv u).infos[2]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56) auth) := by
      rw [hInfos]
      rfl
    obtain ⟨_, hmEl⟩ := List.getElem_of_getElem? hM2
    obtain ⟨_, hiEl⟩ := List.getElem_of_getElem? hI2
    have hc := (hCheck 2 hkM hkI).2
    rw [hmEl] at hc
    have hAuthSg : ((cpiCallerPrivileges (call.inv u).callerSlotPrivileges u.mem ((call.inv u).infos[2]'hkI)).1 ||
        cpiSignedBySeeds u.mem (call.inv u).callerProgramId ((call.inv u).infos[2]'hkI).keyPtr
          (call.inv u).seedsPtr (call.inv u).seedsLen) = true := by
      simp only [expectedCpiMeta, Bool.or_eq_true, Bool.not_eq_true'] at hc
      rcases hc with hF | hT
      · rcases hF with hFalse | hFst
        · have hT1 : ((1 : UInt8) != 0) = true := rfl
          simp only [hT1] at hFalse
          cases hFalse
        · exact (Bool.or_eq_true _ _).mpr (Or.inl hFst)
      · exact (Bool.or_eq_true _ _).mpr (Or.inr hT)
    have hCalSg : cpiCalleeIsSigner u.mem (call.inv u) 2 ((call.inv u).infos[2]'hkI) = true := by
      unfold cpiCalleeIsSigner
      have hNeg : ((call.inv u).metasLen == 0 || (call.inv u).metasPtr == 0) = false := by
        simp [hMLne, hMPne]
      have hEq32 : memEq32 u.mem ((call.inv u).infos[2]'hkI).keyPtr (expectedCpiMeta auth 0 1).pubkeyPtr = true := by
        rw [hiEl]
        exact (memEq32_iff_memReadPubkey u.mem _ _).mpr rfl
      have hSgTrue : (expectedCpiMeta auth 0 1).isSigner = true := rfl
      simp only [hNeg, Bool.false_eq_true, ↓reduceIte, hM2, hSgTrue, hEq32, hAuthSg]
      rfl
    have hAllow := cpiCalleeIsSigner_implies_cpiMetaAllowsSign u.mem (call.inv u) 2 ((call.inv u).infos[2]'hkI) hCalSg
    have hk' : 2 < specs.length := by
        rw [hSLen]
        decide
    have hSpec2 : specs[2]'hk' = cpiCalleeAccSpec u.mem (call.inv u) ((call.inv u).infos[2]'hkI) := by
      change (cpiCalleeAccSpecs u.mem (call.inv u))[2]'hk' = _
      simp only [hSpecs, List.getElem_map]
    have hS1 : (specs[2]'hk').isSigner = 1 := by
      rw [hSpec2]
      unfold cpiCalleeAccSpec
      simp only [hAllow, ↓reduceIte]
    have hsp := hv.slotsValid 2 hk'
    unfold ValidAccSlot at hsp
    have hD2 : ((cpiCalleeAccSpecs u.mem (call.inv u))[2]'hk').isDup = false := hNonDup ⟨2, by decide⟩
    simp only [hD2, Bool.false_eq_true, ↓reduceIte] at hsp
    have hS1' : ((cpiCalleeAccSpecs u.mem (call.inv u))[2]'hk').isSigner = 1 := hS1
    rw [hS1'] at hsp
    change cs.readU8 (c2 + ABI.accIsSignerOffset) ≠ 0
    rw [hsp.2.1]
    decide
  have hSlotCaller : ∀ k : Fin 7, CallerAccount cs (accPtr ACC_MEM_LO specs k.1) := fun ⟨k, hk⟩ => by
    dsimp only
    have hk' : k < specs.length := by
        rw [hSLen]
        exact hk
    have hCsp : cs.callerSlotPrivileges = pinCpiCallerSlots fun p =>
        let idxs := List.range specs.length
        (idxs.find? fun i => p == accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset).bind fun i =>
          match specs[i]? with
          | some spec => if spec.isDup then none else some (spec.isSigner != 0, spec.isWritable != 0)
          | none => none := by
      unfold marshalCpiCalleeState marshalCpiCalleeStateWith at hM
      split at hM
      · cases hM
        rfl
      · cases hM
    have hNoW : ACC_MEM_LO.toNat + 8 + totalAccsBytes specs + 8 + (call.inv u).dataLen.toNat + 32 < 2 ^ 64 := hv.noWrap
    have hPkNat : (accPtr ACC_MEM_LO specs k).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs k :=
      hv.accPtr_toNat (Nat.le_of_lt hk')
    have hTotK : accOffsetNat specs k + (specs[k]'hk').stride.toNat ≤ totalAccsBytes specs :=
      accOffsetNat_add_stride_le_total hk'
    have hBnd := (marshalCpiCalleeState_fields hM).1
    simp only [CpiCalleeMarshalBounds, hRes] at hBnd
    have hStr88 : ∀ j (hj : j < specs.length), 88 ≤ (specs[j]'hj).stride.toNat := fun j hj => by
      have hjI : j < (call.inv u).infos.length := by
          rw [cpiCalleeAccSpecs_length hRes] at hj
          exact hj
      have hSpecJ : specs[j]'hj = cpiCalleeAccSpec u.mem (call.inv u) ((call.inv u).infos[j]'hjI) := by
        change (cpiCalleeAccSpecs u.mem (call.inv u))[j]'hj = _
        simp only [hSpecs, List.getElem_map]
      have hDs := hBnd.2.1 ((call.inv u).infos[j]'hjI) (List.getElem_mem hjI)
      have hSb := accStride_bounds ((call.inv u).infos[j]'hjI).dataLen hDs
      have hStrEq : (specs[j]'hj).stride =
          (((call.inv u).infos[j]'hjI).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
        rw [hSpecJ]
        rfl
      rw [hStrEq]
      omega
    have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
    have hSk := hStr88 k hk'
    have hK72 : (accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset).toNat =
        (accPtr ACC_MEM_LO specs k).toNat + 72 := u64_add_toNat_noWrap (by omega)
    have hNz : accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset ≠ 0 := fun hz => by
      have h0 := congrArg UInt64.toNat hz
      have hLo : 0 < ACC_MEM_LO.toNat := by decide
      rw [hK72] at h0
      simp only [UInt64.toNat_zero] at h0
      omega
    have hEqIdxs : ∀ i : Nat, i < 7 →
        (accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset ==
          accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset) = decide (i = k) := by
      intro i hi7
      have hi' : i < specs.length := by
          rw [hSLen]
          exact hi7
      have hPi : (accPtr ACC_MEM_LO specs i).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs i :=
        hv.accPtr_toNat (Nat.le_of_lt hi')
      have hTi : accOffsetNat specs i + (specs[i]'hi').stride.toNat ≤ totalAccsBytes specs :=
        accOffsetNat_add_stride_le_total hi'
      have hSi := hStr88 i hi'
      have hI72 : (accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset).toNat =
          (accPtr ACC_MEM_LO specs i).toNat + 72 :=
        u64_add_toNat_noWrap (by omega)
      by_cases hik : i = k
      · subst hik
        simp
      · have hDj : spansDisjoint (accPtr ACC_MEM_LO specs i) (specs[i]'hi').stride
            (accPtr ACC_MEM_LO specs k) (specs[k]'hk').stride := hv.slots_disjoint hi' hk' hik
        unfold spansDisjoint at hDj
        have hNe : accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset ≠
            accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset := fun he => by
          have hNat := congrArg UInt64.toNat he
          rw [hK72, hI72] at hNat
          rcases hDj with hl | hr
          · omega
          · omega
        rw [beq_false_of_ne hNe, decide_eq_false hik]
    have hFind : (List.range specs.length).find?
        (fun i => accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset ==
          accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset) = some k := by
      rw [hSLen]
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [List.range_succ, List.range_zero, List.nil_append,
        List.cons_append, List.find?]
      all_goals rw [hEqIdxs 0 (by decide), hEqIdxs 1 (by decide), hEqIdxs 2 (by decide),
        hEqIdxs 3 (by decide), hEqIdxs 4 (by decide), hEqIdxs 5 (by decide), hEqIdxs 6 (by decide)]
      all_goals decide
    have hPrivSome : (cs.callerSlotPrivileges (accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset)).isSome = true := by
      rw [hCsp]
      unfold pinCpiCallerSlots
      rw [beq_false_of_ne hNz]
      dsimp only
      rw [hFind]
      simp only [Option.bind_some, List.getElem?_eq_getElem hk', hNonDup ⟨k, hk⟩, Bool.false_eq_true, ↓reduceIte]
      rfl
    exact ⟨by omega, by omega, by simp [hPrivSome]⟩
  have hIAll : (call.inv u).infos[0]? = some (expectedCpiInfo s call.infosPtr dex) ∧
      (call.inv u).infos[1]? = some (expectedCpiInfo s (call.infosPtr + 56) subj) ∧
      (call.inv u).infos[2]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56) auth) ∧
      (call.inv u).infos[3]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56) destTok) ∧
      (call.inv u).infos[4]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56 + 56) mint) ∧
      (call.inv u).infos[5]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56 + 56 + 56) vaultPda) ∧
      (call.inv u).infos[6]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56 + 56 + 56 + 56) tokProg) := by
    rw [hInfos]
    exact expectedInfos_get
  have hMAll :
      (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[0]? = some (expectedCpiMeta dex 1 0) ∧
      (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[1]? = some (expectedCpiMeta subj 1 0) ∧
      (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[3]? =
        some (expectedCpiMeta destTok 1 0) ∧
      (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[5]? =
        some (expectedCpiMeta vaultPda 1 0) := by
    rw [wire.metas]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have f0 := hSpecFields 0 (by decide) dex call.infosPtr hIAll.1 (wins dex (by simp))
  have f1 := hSpecFields 1 (by decide) subj (call.infosPtr + 56) hIAll.2.1 (wins subj (by simp))
  have f2 := hSpecFields 2 (by decide) auth (call.infosPtr + 56 + 56) hIAll.2.2.1 (wins auth (by simp))
  have f3 := hSpecFields 3 (by decide) destTok (call.infosPtr + 56 + 56 + 56) hIAll.2.2.2.1 (wins destTok (by simp))
  have f4 := hSpecFields 4 (by decide) mint (call.infosPtr + 56 + 56 + 56 + 56) hIAll.2.2.2.2.1 (wins mint (by simp))
  have f5 := hSpecFields 5 (by decide) vaultPda (call.infosPtr + 56 + 56 + 56 + 56 + 56) hIAll.2.2.2.2.2.1
    (wins vaultPda (by simp))
  have f6 := hSpecFields 6 (by decide) tokProg (call.infosPtr + 56 + 56 + 56 + 56 + 56 + 56) hIAll.2.2.2.2.2.2
    (wins tokProg (by simp))
  have w0 := hWrAllow 0 (by decide) dex call.infosPtr 0 hMAll.1 hIAll.1
  have w1 := hWrAllow 1 (by decide) subj (call.infosPtr + 56) 0 hMAll.2.1 hIAll.2.1
  have w3 := hWrAllow 3 (by decide) destTok (call.infosPtr + 56 + 56 + 56) 0 hMAll.2.2.1 hIAll.2.2.2.1
  have w5 := hWrAllow 5 (by decide) vaultPda (call.infosPtr + 56 + 56 + 56 + 56 + 56) 0 hMAll.2.2.2 hIAll.2.2.2.2.2.1
  exact ⟨fun k => ⟨hNDM k, hNonDup k⟩, ⟨f0.1, f1.1, f2.1, f3.1, f4.1, f5.1, f6.1⟩,
    ⟨f0.2.1, f1.2.1, f3.2.1, f4.2.1, f5.2.1⟩, ⟨f0.2.2, f1.2.2, f3.2.2, f4.2.2, f5.2.2⟩,
    w0.1, w1.1, w3.1, w5.1, hSg2, w3.2, w5.2, hSlotCaller⟩

theorem valid7_parse_and_unpack {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : specs.length = 7)
    (hNonDup : ∀ k : Fin 7, (specs[k.1]'(by omega)).isDup = false) :
    let c0 := accPtr ACC_MEM_LO specs 0
    let c1 := accPtr ACC_MEM_LO specs 1
    let c2 := accPtr ACC_MEM_LO specs 2
    let c3 := accPtr ACC_MEM_LO specs 3
    let c4 := accPtr ACC_MEM_LO specs 4
    let c5 := accPtr ACC_MEM_LO specs 5
    let c6 := accPtr ACC_MEM_LO specs 6
    let ix : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO specs + 8, ixLen⟩
    let pid : Ptr := afterAccsPtr ACC_MEM_LO specs + 8 + ixLen
    Input.parseIxOnly ACC_MEM_LO cs = .ok (7, c0, ix, pid) cs ∧
    VaultOps.VaultTransferAccs.unpack ACC_MEM_LO cs = .ok (c0, c1, c2, c3, c4, c5, c6, ix, pid) cs ∧
    parseStrict7Trail ACC_MEM_LO PErr.aliasedAccounts cs =
      .ok (c0, c1, c2, c3, c4, c5, c6, accPtr ACC_MEM_LO specs 7, 0, ix, pid) cs := by
  have hP7 := hv.parse7_valid (by omega)
  have hPix := hv.parseIxOnly_valid
  rw [hLen] at hPix
  have hNdNat : ∀ (k : Nat) (hk : k < 7),
      AccountView.requireNonDup (accPtr ACC_MEM_LO specs k) PErr.aliasedAccounts cs = .ok () cs := fun k hk => by
    have hsl := hv.slotsValid k (by omega)
    unfold ValidAccSlot at hsl
    have hDk := hNonDup ⟨k, hk⟩
    change (specs[k]'(by omega)).isDup = false at hDk
    rw [hDk] at hsl
    exact (AccountView.requireNonDup_ok_iff ..).mpr ⟨hsl.1, rfl⟩
  have hUnp : VaultOps.VaultTransferAccs.unpack ACC_MEM_LO cs = .ok
      (accPtr ACC_MEM_LO specs 0, accPtr ACC_MEM_LO specs 1, accPtr ACC_MEM_LO specs 2,
       accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs 5,
       accPtr ACC_MEM_LO specs 6, ⟨afterAccsPtr ACC_MEM_LO specs + 8, ixLen⟩,
       afterAccsPtr ACC_MEM_LO specs + 8 + ixLen) cs := by
    unfold VaultOps.VaultTransferAccs.unpack unpack7
    rw [bind_ok_iff]
    refine ⟨(accPtr ACC_MEM_LO specs 0, accPtr ACC_MEM_LO specs 1, accPtr ACC_MEM_LO specs 2,
      accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs 5,
      accPtr ACC_MEM_LO specs 6, ⟨afterAccsPtr ACC_MEM_LO specs + 8, ixLen⟩,
      afterAccsPtr ACC_MEM_LO specs + 8 + ixLen), cs, ?_, rfl⟩
    unfold Input.parseStrict7
    exact bind_step hP7 (bind_step (hNdNat 0 (by decide)) (bind_step (hNdNat 1 (by decide))
      (bind_step (hNdNat 2 (by decide)) (bind_step (hNdNat 3 (by decide))
      (bind_step (hNdNat 4 (by decide)) (bind_step (hNdNat 5 (by decide))
      (bind_step (hNdNat 6 (by decide)) rfl)))))))
  have hTrl : parseStrict7Trail ACC_MEM_LO PErr.aliasedAccounts cs = .ok
      (accPtr ACC_MEM_LO specs 0, accPtr ACC_MEM_LO specs 1, accPtr ACC_MEM_LO specs 2,
       accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs 5,
       accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7, 0,
       ⟨afterAccsPtr ACC_MEM_LO specs + 8, ixLen⟩,
       afterAccsPtr ACC_MEM_LO specs + 8 + ixLen) cs := by
    unfold parseStrict7Trail Input.numAccounts
    have hGe : decide (UInt64.ofNat specs.length ≥ 7) = true := by
      rw [hLen]
      decide
    have hAccLt : ACC_MEM_LO.toNat + 8 < 2 ^ 64 := by decide
    have h0 : Input.firstAccount ACC_MEM_LO = accPtr ACC_MEM_LO specs 0 := by
      have hP0 := hv.accPtr_toNat (k := 0) (by omega)
      have hZ0 : accOffsetNat specs 0 = 0 := by
        cases specs
        · rfl
        · rfl
      unfold Input.firstAccount accPtr at hP0 ⊢
      rw [hZ0] at hP0 ⊢
      refine UInt64.toNat_inj.mp ?_
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rw [u64_add_toNat_noWrap (by omega), h8, hP0]
    have hSub : UInt64.ofNat specs.length - 7 = 0 := by
      rw [hLen]
      rfl
    have hAfter : accPtr ACC_MEM_LO specs 7 = afterAccsPtr ACC_MEM_LO specs := by
      unfold afterAccsPtr
      rw [hLen]
    refine bind_step ((rawLoadU64_ok_iff ..).mpr ⟨hv.numAccsEq.symm, rfl⟩) ?_
    refine bind_step (TypedInsWithdrawExists.guard hGe) ?_
    rw [h0]
    refine bind_step (hv.nextCursor_at (by omega)) ?_
    refine bind_step (hv.nextCursor_at (by omega)) ?_
    refine bind_step (hv.nextCursor_at (by omega)) ?_
    refine bind_step (hv.nextCursor_at (by omega)) ?_
    refine bind_step (hv.nextCursor_at (by omega)) ?_
    refine bind_step (hv.nextCursor_at (by omega)) ?_
    refine bind_step (hv.nextCursor_at (by omega)) ?_
    rw [hSub, hAfter]
    refine bind_step (by
        unfold Input.skipAccounts
        rfl :
      Input.skipAccounts (afterAccsPtr ACC_MEM_LO specs) 0 cs = .ok (afterAccsPtr ACC_MEM_LO specs) cs) ?_
    refine bind_step ((rawLoadU64_ok_iff ..).mpr ⟨hv.ixLenEq.symm, rfl⟩) ?_
    refine bind_step (hNdNat 0 (by decide)) ?_
    refine bind_step (hNdNat 1 (by decide)) ?_
    refine bind_step (hNdNat 2 (by decide)) ?_
    refine bind_step (hNdNat 3 (by decide)) ?_
    refine bind_step (hNdNat 4 (by decide)) ?_
    refine bind_step (hNdNat 5 (by decide)) ?_
    refine bind_step (hNdNat 6 (by decide)) ?_
    rw [← hAfter]
    rfl
  exact ⟨hPix, hUnp, hTrl⟩

theorem cpi7_ix_read {calleeId : Pubkey} {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {dex subj auth destTok mint vaultPda tokProg : AccountView}
    {cs : SvmState} {op : UInt8} {amount : UInt64}
    (_wire : CpiInvokeSpec s u call program ix
      [(dex, 1, 0), (subj, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]
      [dex, subj, auth, destTok, mint, vaultPda, tokProg])
    (hIx9 : (call.inv u).dataLen = 9)
    (hBytes : memReadBytes u.mem (call.inv u).dataPtr 9 = [op] ++ u64ToLeBytes amount)
    (hM : marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs) :
    let cIxPtr := afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) + 8
    cs.readU8 cIxPtr = op ∧ cs.readU64 (cIxPtr + 1) = amount := by
  intro cIxPtr
  obtain ⟨hOp, hAmtB⟩ := u64ToLeBytes_word_of_memReadBytes hBytes
  have hB0 : cs.mem cIxPtr = op := by
    have h := marshalCpiCalleeState_ix_byte hM (off := 0) (by
        rw [hIx9]
        decide)
    have hZ : (UInt64.ofNat 0) = 0 := rfl
    simp only [hZ, u64_add_0] at h
    exact h.trans hOp
  have hHv := marshalCpiCalleeState_valid_input hM
  have hAfter : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u))).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs u.mem (call.inv u)) :=
    hHv.accPtr_toNat (Nat.le_refl _)
  have hNoW := hHv.noWrap
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hCIxNW : cIxPtr.toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs u.mem (call.inv u)) + 8 := by
    change (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) + 8).toNat = _
    rw [u64_add_toNat_noWrap (a := afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u))) (b := 8)
      (by
          rw [hAfter, h8]
          omega), hAfter, h8]
  have hCIx1NW : (cIxPtr + 1).toNat = cIxPtr.toNat + 1 := u64_add_toNat_noWrap (by
      rw [hCIxNW, h1]
      omega)
  have h9 : (9 : UInt64).toNat = 9 := rfl
  rw [hIx9, h9] at hNoW
  have hByteAmt : ∀ i : Nat, i < 8 → cs.mem (cIxPtr + 1 + UInt64.ofNat i) = u64Byte amount i := by
    intro i hi
    have hD : cIxPtr + 1 + UInt64.ofNat i = cIxPtr + UInt64.ofNat (1 + i) := by
      refine UInt64.toNat_inj.mp ?_
      rw [u64_add_ofNat_toNat_noWrap (by
          rw [hCIx1NW, hCIxNW]
          omega), hCIx1NW,
        u64_add_ofNat_toNat_noWrap (by
            rw [hCIxNW]
            omega)]
      omega
    rw [hD]
    have hB := marshalCpiCalleeState_ix_byte hM (off := 1 + i) (by
        rw [hIx9]
        omega)
    have hS : (call.inv u).dataPtr + UInt64.ofNat (1 + i) = (call.inv u).dataPtr + 1 + UInt64.ofNat i := by
      refine UInt64.toNat_inj.mp ?_
      have hU0 : (1 : UInt64) + UInt64.ofNat i = UInt64.ofNat (1 + i) := by
        refine UInt64.toNat_inj.mp ?_
        simp [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 1 + i < 2 ^ 64)]
      rw [← hU0, u64_add_assoc]
    rw [hS] at hB
    exact hB.trans (hAmtB i hi)
  exact ⟨hB0, cpi7_readU64_of_u64Byte cs (cIxPtr + 1) amount hByteAmt⟩

theorem cpi7_baseline_ok {calleeId : Pubkey} {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {dex subj auth destTok mint vaultPda tokProg : AccountView}
    {cs : SvmState} {subjLen : UInt64}
    (wire : CpiInvokeSpec s u call program ix
      [(dex, 1, 0), (subj, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]
      [dex, subj, auth, destTok, mint, vaultPda, tokProg])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wins : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg], AccWindow a)
    (nodup : ([dex, subj, auth, destTok, mint, vaultPda, tokProg].map (accKey s)).Nodup)
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hM : marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs)
    (hDexOwn : accOwner s dex = calleeId) (hSubjOwn : accOwner s subj = calleeId)
    (hDexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size)
    (hSubjLen : s.readU64 (subj + ABI.accDataLenOffset) = subjLen)
    (hSubjGe : 408 ≤ subjLen.toNat) :
    CoreBaselineOk cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1) subjLen := by
  have hv := marshalCpiCalleeState_valid_input hM
  obtain ⟨hRes, hLenI, hSpecs, _, _⟩ := cpi7_resolve_positional wire hi wins nodup
  have hBase := marshalCpiCalleeStateWith_baseline hM
  have hFields := marshalCpiCalleeState_fields hM
  obtain ⟨hND, _, hOwns, hLens, _, _, _, _, _, _, _, _⟩ := cpi7_valid_slot_meta wire hi wins nodup hPriv hM
  have hSLen : (cpiCalleeAccSpecs u.mem (call.inv u)).length = 7 := by
    rw [cpiCalleeAccSpecs_length hRes, hLenI]
  have hBnd := hFields.1
  simp only [CpiCalleeMarshalBounds, hRes] at hBnd
  have hNoW := hv.noWrap
  have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := by decide
  have hStr88 : ∀ k : Nat, (hk : k < (cpiCalleeAccSpecs u.mem (call.inv u)).length) →
      88 ≤ ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'hk).stride.toNat := fun k hk => by
    have hkI : k < (call.inv u).infos.length := by
        rw [cpiCalleeAccSpecs_length hRes] at hk
        exact hk
    have hSpecK : (cpiCalleeAccSpecs u.mem (call.inv u))[k]'hk =
        cpiCalleeAccSpec u.mem (call.inv u) ((call.inv u).infos[k]'hkI) := by
      simp only [hSpecs, List.getElem_map]
    have hDs := hBnd.2.1 ((call.inv u).infos[k]'hkI) (List.getElem_mem hkI)
    have hSb := accStride_bounds ((call.inv u).infos[k]'hkI).dataLen hDs
    have hStrEq : ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'hk).stride =
        (((call.inv u).infos[k]'hkI).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
      rw [hSpecK]
      rfl
    rw [hStrEq]
    omega
  have hSlotData : ∀ k (hk : k < 7),
      STACK_MEM_HI.toNat ≤ (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k).toNat ∧
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k).toNat + 88 +
        (memReadU64 cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k + 80)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k).toNat + 88 +
        (memReadU64 cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k + 80)).toNat ≤
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k).toNat +
          ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'(by
              rw [hSLen]
              exact hk)).stride.toNat := by
    intro k hk
    have hkS : k < (cpiCalleeAccSpecs u.mem (call.inv u)).length := by
        rw [hSLen]
        exact hk
    have hkI : k < (call.inv u).infos.length := by
        rw [hLenI]
        exact hk
    have hP := hv.accPtr_toNat (Nat.le_of_lt hkS)
    have hTot := accOffsetNat_add_stride_le_total hkS
    have hV := hv.slotsValid k hkS
    unfold ValidAccSlot at hV
    have hDk : ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'hkS).isDup = false := (hND ⟨k, hk⟩).2
    simp only [hDk, Bool.false_eq_true, ↓reduceIte] at hV
    have hRd80 : memReadU64 cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k + 80) =
        ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'hkS).dataLen := by
      rw [memReadU64_eq_readU64 cs]
      exact hV.2.2.2.2.2.2.2.1
    have hDs := hBnd.2.1 ((call.inv u).infos[k]'hkI) (List.getElem_mem hkI)
    have hSb := accStride_bounds ((call.inv u).infos[k]'hkI).dataLen hDs
    have hSpecK : (cpiCalleeAccSpecs u.mem (call.inv u))[k]'hkS =
        cpiCalleeAccSpec u.mem (call.inv u) ((call.inv u).infos[k]'hkI) := by
      simp only [hSpecs, List.getElem_map]
    have hStrEq : ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'hkS).stride =
        (((call.inv u).infos[k]'hkI).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
      rw [hSpecK]
      rfl
    have hDlEq : ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'hkS).dataLen = ((call.inv u).infos[k]'hkI).dataLen := by
      rw [hSpecK]
      rfl
    have hLimLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hMPeq : MAX_PERMITTED_DATA_INCREASE.toNat = ABI.maxPermittedDataIncrease.toNat := rfl
    have hLeStr : 88 + ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'hkS).dataLen.toNat ≤
        ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'hkS).stride.toNat := by
      rw [hStrEq, hDlEq]
      omega
    have hMpiFit : 88 + ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'hkS).dataLen.toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat ≤ ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'hkS).stride.toNat := by
      rw [hStrEq, hDlEq, hMPeq]
      omega
    rw [hRd80]
    refine ⟨by omega, by omega, by omega⟩
  intro _
  refine ⟨cs.mem, hBase.1, ?_, ?_⟩
  · rw [hFields.2.2.2.1]
    refine cpiDirectDiffValid_refl cs.mem (pubkeyToBytes calleeId) cs.cpiBaselineSlots fun sl hsl => ?_
    rw [hBase.2] at hsl
    unfold cpiBaselineSlotsOf at hsl
    rw [List.mem_filterMap] at hsl
    obtain ⟨⟨sp, k⟩, hkIn, hEqSl⟩ := hsl
    have hkLen : k < (cpiCalleeAccSpecs u.mem (call.inv u)).length := by
      have := List.mem_zipIdx hkIn
      omega
    have hSpEq : sp = (cpiCalleeAccSpecs u.mem (call.inv u))[k]'hkLen := by
      have hTmp := (List.mem_zipIdx hkIn).2.2
      simp only [Nat.sub_zero] at hTmp
      exact hTmp
    have hK7 : k < 7 := by omega
    cases hDup : sp.isDup
    · simp only [hDup, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hEqSl
      rw [← hEqSl]
      dsimp only
      obtain ⟨_, hNW, _⟩ := hSlotData k hK7
      omega
    · simp only [hDup, ↓reduceIte] at hEqSl
      cases hEqSl
  · intro sl hsl
    rw [hBase.2] at hsl
    unfold cpiBaselineSlotsOf at hsl
    rw [List.mem_filterMap] at hsl
    obtain ⟨⟨sp, k⟩, hkIn, hEqSl⟩ := hsl
    have hkLen : k < (cpiCalleeAccSpecs u.mem (call.inv u)).length := by
      have := List.mem_zipIdx hkIn
      omega
    have hSpEq : sp = (cpiCalleeAccSpecs u.mem (call.inv u))[k]'hkLen := by
      have hTmp := (List.mem_zipIdx hkIn).2.2
      simp only [Nat.sub_zero] at hTmp
      exact hTmp
    have hK7 : k < 7 := by omega
    have hNotDup : sp.isDup = false := by
      rw [hSpEq]
      exact (hND ⟨k, hK7⟩).2
    simp only [hNotDup, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hEqSl
    rw [← hEqSl]
    dsimp only
    obtain ⟨hLo, hNW, hLeStr⟩ := hSlotData k hK7
    refine ⟨hLo, by omega, ?_⟩
    have h0D : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0).toNat + 224 ≤
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0).toNat +
          ((cpiCalleeAccSpecs u.mem (call.inv u))[0]'(by
              rw [hSLen]
              decide)).stride.toNat := by
      have h0L : memReadU64 cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0 + 80) = DexOff.size := by
        rw [memReadU64_eq_readU64 cs]
        exact hLens.1.trans hDexLen
      have h0Data := (hSlotData 0 (by decide)).2.2
      rw [h0L] at h0Data
      have hDsz : DexOff.size.toNat = 136 := rfl
      omega
    have h1S : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1).toNat + (88 + subjLen.toNat) ≤
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1).toNat +
          ((cpiCalleeAccSpecs u.mem (call.inv u))[1]'(by
              rw [hSLen]
              decide)).stride.toNat := by
      have h1L : memReadU64 cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1 + 80) = subjLen := by
        rw [memReadU64_eq_readU64 cs]
        exact hLens.2.1.trans hSubjLen
      have h1Data := (hSlotData 1 (by decide)).2.2
      rw [h1L] at h1Data
      omega
    rcases (show k = 0 ∨ k = 1 ∨ (k ≠ 0 ∧ k ≠ 1) by omega) with rfl | rfl | ⟨hk0, hk1⟩
    · left
      have hIsWr : sp.isWritable != 0 := by
        have hV := hv.slotsValid 0 hkLen
        unfold ValidAccSlot at hV
        have hD0' : ((cpiCalleeAccSpecs u.mem (call.inv u))[0]'hkLen).isDup = false := (hND ⟨0, by decide⟩).2
        simp only [hD0', Bool.false_eq_true, ↓reduceIte] at hV
        rw [← hSpEq] at hV
        have hW : cs.readU8 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0 +
            ABI.accIsWritableOffset) ≠ 0 :=
          (cpi7_valid_slot_meta wire hi wins nodup hPriv hM).2.2.2.2.1
        rw [hV.2.2.1] at hW
        exact bne_iff_ne.mpr hW
      have hOwnB : (memReadBytes cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0 + 40) 32 ==
          cs.callerProgramId) = true := by
        rw [hFields.2.2.2.1, memReadBytes_32_eq_pubkeyToBytes]
        change (pubkeyToBytes (accOwner cs _) == _) = true
        rw [hOwns.1, hDexOwn]
        exact beq_self_eq_true _
      have hAv80 : Avoids (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0 + 80) 8
          (coreWriteFoot (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0)
            (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1)) := by
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have h80 : (80 : UInt64).toNat = 80 := rfl
        have h88 : (88 : UInt64).toNat = 88 := rfl
        have h48 : (48 : UInt64).toNat = 48 := rfl
        have h320 : (320 : UInt64).toNat = 320 := rfl
        have hMP10240 : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
        have hD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0) (by omega)
        have hDj01 := hv.slots_disjoint (by
            rw [hSLen]
            decide) (by
            rw [hSLen]
            decide) (by decide : 0 ≠ 1)
        unfold spansDisjoint at hDj01
        have h1Lo := (hSlotData 1 (by decide)).1
        have h1NW := (hSlotData 1 (by decide)).2.1
        have hD1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1) (by omega)
        intro x hx hw
        unfold inSpan at hx
        unfold coreWriteFoot inSpan at hw
        have hP80 : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0 + 80).toNat =
            (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0).toNat + 80 :=
          u64_add_toNat_noWrap (by omega)
        have hD088 : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0) + 88).toNat =
            (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0).toNat + 176 := by
          rw [u64_add_toNat_noWrap (by
              rw [hD0, h88]
              omega), hD0, h88]
        have hD188 : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1) + 88).toNat =
            (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1).toNat + 176 := by
          rw [u64_add_toNat_noWrap (by
              rw [hD1, h88]
              omega), hD1, h88]
        rcases hw with hw | hw
        · omega
        · rcases hDj01 with hdl | hdr
          · omega
          · omega
      exact ⟨hIsWr, hOwnB, hAv80⟩
    · left
      have hIsWr : sp.isWritable != 0 := by
        have hV := hv.slotsValid 1 hkLen
        unfold ValidAccSlot at hV
        have hD1' : ((cpiCalleeAccSpecs u.mem (call.inv u))[1]'hkLen).isDup = false := (hND ⟨1, by decide⟩).2
        simp only [hD1', Bool.false_eq_true, ↓reduceIte] at hV
        rw [← hSpEq] at hV
        have hW : cs.readU8 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1 +
            ABI.accIsWritableOffset) ≠ 0 :=
          (cpi7_valid_slot_meta wire hi wins nodup hPriv hM).2.2.2.2.2.1
        rw [hV.2.2.1] at hW
        exact bne_iff_ne.mpr hW
      have hOwnB : (memReadBytes cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1 + 40) 32 ==
          cs.callerProgramId) = true := by
        rw [hFields.2.2.2.1, memReadBytes_32_eq_pubkeyToBytes]
        change (pubkeyToBytes (accOwner cs _) == _) = true
        rw [hOwns.2.1, hSubjOwn]
        exact beq_self_eq_true _
      have hAv80 : Avoids (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1 + 80) 8
          (coreWriteFoot (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0)
            (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1)) := by
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have h80 : (80 : UInt64).toNat = 80 := rfl
        have h88 : (88 : UInt64).toNat = 88 := rfl
        have h48 : (48 : UInt64).toNat = 48 := rfl
        have h320 : (320 : UInt64).toNat = 320 := rfl
        have hMP10240 : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
        have hD1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1) (by omega)
        have hDj01 := hv.slots_disjoint (by
            rw [hSLen]
            decide) (by
            rw [hSLen]
            decide) (by decide : 0 ≠ 1)
        unfold spansDisjoint at hDj01
        have h0Lo := (hSlotData 0 (by decide)).1
        have h0NW := (hSlotData 0 (by decide)).2.1
        have hD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0) (by omega)
        intro x hx hw
        unfold inSpan at hx
        unfold coreWriteFoot inSpan at hw
        have hP80 : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1 + 80).toNat =
            (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1).toNat + 80 :=
          u64_add_toNat_noWrap (by omega)
        have hD088 : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0) + 88).toNat =
            (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0).toNat + 176 := by
          rw [u64_add_toNat_noWrap (by
              rw [hD0, h88]
              omega), hD0, h88]
        have hD188 : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1) + 88).toNat =
            (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1).toNat + 176 := by
          rw [u64_add_toNat_noWrap (by
              rw [hD1, h88]
              omega), hD1, h88]
        rcases hw with hw | hw
        · rcases hDj01 with hdl | hdr
          · omega
          · omega
        · omega
      exact ⟨hIsWr, hOwnB, hAv80⟩
    · right
      have h88 : (88 : UInt64).toNat = 88 := rfl
      have h224 : (224 : UInt64).toNat = 224 := rfl
      have h1S' : 88 + subjLen.toNat ≤ ((cpiCalleeAccSpecs u.mem (call.inv u))[1]'(by
          rw [hSLen]
          decide)).stride.toNat := by
        omega
      have hTot1 := accOffsetNat_add_stride_le_total (by
          rw [hSLen]
          decide : 1 < (cpiCalleeAccSpecs u.mem (call.inv u)).length)
      have hP1 := hv.accPtr_toNat (k := 1) (by
          rw [hSLen]
          decide)
      have hEqS : (88 + subjLen).toNat = 88 + subjLen.toNat := u64_add_toNat_noWrap (by
          rw [h88]
          omega)
      have hEqK : (88 + memReadU64 cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k + 80)).toNat =
          88 + (memReadU64 cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k + 80)).toNat :=
        u64_add_toNat_noWrap (by
            rw [h88]
            omega)
      have hDj0 := hv.slots_disjoint hkLen (by
          rw [hSLen]
          decide) hk0
      have hDj1 := hv.slots_disjoint hkLen (by
          rw [hSLen]
          decide) hk1
      unfold spansDisjoint at hDj0 hDj1 ⊢
      rw [← hSpEq] at hDj0 hDj1 hLeStr
      rw [hEqS, hEqK]
      refine ⟨?_, ?_⟩
      · rcases hDj0 with hl | hr
        · left
          omega
        · right
          omega
      · rcases hDj1 with hl | hr
        · left
          omega
        · right
          omega

private theorem pairwise_ne_of_symm {α : Type} {R : α → α → Prop} (hSymm : ∀ a b, R a b → R b a)
    {l : List α} (hP : l.Pairwise R) :
    ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length), i ≠ j → R (l[i]'hi) (l[j]'hj) := by
  intro i j hi hj hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact (List.pairwise_iff_getElem.mp hP) i j hi hj hlt
  · exact hSymm _ _ ((List.pairwise_iff_getElem.mp hP) j i hj hi hgt)

theorem cpi7_slot_allows_write {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {dex subj auth destTok mint vaultPda tokProg : AccountView}
    (wire : CpiInvokeSpec s u call program ix
      [(dex, 1, 0), (subj, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]
      [dex, subj, auth, destTok, mint, vaultPda, tokProg])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wins : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg], AccWindow a)
    (nodup : ([dex, subj, auth, destTok, mint, vaultPda, tokProg].map (accKey s)).Nodup)
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    {k : Nat} (hk : k < 7) {v : AccountView} {pInfo : Ptr} {sg : UInt8}
    (hMk : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[k]? = some (expectedCpiMeta v 1 sg))
    (hIk : (call.inv u).infos[k]? = some (expectedCpiInfo s pInfo v)) :
    ∀ (hkI : k < (call.inv u).infos.length),
      cpiMetaAllowsWrite u.mem (call.inv u) ((call.inv u).infos[k]'hkI) = true := by
  intro hkI
  obtain ⟨hRes, hLenI, _, _, _⟩ := cpi7_resolve_positional wire hi wins nodup
  have hPrivRes := (cpiMetasResolveOk_eq_true_iff u.mem (call.inv u)).mp hPriv
  obtain ⟨_, _, _, hMLZ, resP, hResP, hCheck⟩ := hPrivRes
  have hResEq : resP = (call.inv u).infos := Option.some.inj (hResP.symm.trans hRes)
  subst hResEq
  have hMetasLen : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat).length = 7 := by
    rw [wire.metas]
    rfl
  have hMLne : (call.inv u).metasLen ≠ 0 := fun h0 => by
    have hL0 : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat).length = 0 := by
      rw [h0]
      rfl
    omega
  have hMPne : (call.inv u).metasPtr ≠ 0 := hMLZ hMLne
  have hkM : k < (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat).length := by
    rw [hMetasLen]
    exact hk
  obtain ⟨_, hmEl⟩ := List.getElem_of_getElem? hMk
  obtain ⟨_, hiEl⟩ := List.getElem_of_getElem? hIk
  have hc := (hCheck k hkM hkI).1
  rw [hmEl] at hc
  have hCw : (cpiCallerPrivileges (call.inv u).callerSlotPrivileges u.mem ((call.inv u).infos[k]'hkI)).2 = true := by
    simp only [expectedCpiMeta, Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hF | hT
    · exact absurd hF (by decide)
    · exact hT
  have hCalWr : cpiCalleeIsWritable u.mem (call.inv u) k ((call.inv u).infos[k]'hkI) = true := by
    unfold cpiCalleeIsWritable
    have hNeg : (!(cpiCallerPrivileges (call.inv u).callerSlotPrivileges u.mem ((call.inv u).infos[k]'hkI)).2 ||
        (call.inv u).metasLen == 0 || (call.inv u).metasPtr == 0) = false := by
      simp [hCw, hMLne, hMPne]
    have hEq32 : memEq32 u.mem ((call.inv u).infos[k]'hkI).keyPtr (expectedCpiMeta v 1 sg).pubkeyPtr = true := by
      rw [hiEl]
      exact (memEq32_iff_memReadPubkey u.mem _ _).mpr rfl
    have hWrtTrue : (expectedCpiMeta v 1 sg).isWritable = true := rfl
    simp only [hNeg, Bool.false_eq_true, ↓reduceIte, hMk, hWrtTrue, hEq32]
    rfl
  exact cpiMetaAllowsWrite_of_calleeWritable u.mem (call.inv u) k ((call.inv u).infos[k]'hkI) hCalWr

/-- Core/SPL invariants at caller state `s` required to discharge `CalleeOk` (#82-A Insurance/Buffer). -/
structure CorePoolCpiPremises (kind : UInt8) (s : SvmState)
    (percProg dex mkt pool destTok mint vault tokProg : AccountView) (amount : UInt64) : Prop where
  txAlloc : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC
  mems : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], inAccMem a 88
  nodup : ([dex, mkt, pool, destTok, mint, vault, tokProg].map (accKey s)).Nodup
  lens : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
    a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
    s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN
  slotsDisj : ([dex, mkt, pool, destTok, mint, vault, tokProg]).Pairwise fun a b =>
    a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
    b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat
  dexOwn : accOwner s dex = accKey s percProg
  dexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size
  dexMagic : s.readU32 (AccountView.dataPtr dex + DexOff.magic) = MAGIC_DEX
  dexMint : accKey s mint = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint)
  dexVault : accKey s vault = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda)
  mktOwn : accOwner s mkt = accKey s percProg
  mktLen : s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size
  mktMagic : s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET
  mktDex : accKey s dex = readPubkey s (AccountView.dataPtr mkt + MktOff.dex)
  authNZ : readPubkey s (AccountView.dataPtr mkt + poolAuthOff kind) ≠ Pubkey.zero
  authEq : accKey s pool = readPubkey s (AccountView.dataPtr mkt + poolAuthOff kind)
  amtPos : amount > 0
  cashGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr mkt + poolCashOff kind)).toNat
  totGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex +
    (if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer))).toNat
  vBalGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat
  tokId : accKey s tokProg = splTokenProgId
  vaultSz : s.readU64 (vault + ABI.accDataLenOffset) = 165
  mintSz : s.readU64 (mint + ABI.accDataLenOffset) = 82
  destSz : s.readU64 (destTok + ABI.accDataLenOffset) = 165
  vaultOwn : accOwner s vault = splTokenProgId
  mintOwn : accOwner s mint = splTokenProgId
  destOwn : accOwner s destTok = splTokenProgId
  mintInit : s.mem (AccountView.dataPtr mint + 45) = 1
  mintDec : s.mem (AccountView.dataPtr mint + 44) = s.mem (AccountView.dataPtr dex + DexOff.decimals)
  vaultInit : s.mem (AccountView.dataPtr vault + 108) = 1
  destInit : s.mem (AccountView.dataPtr destTok + 108) = 1
  vaultMint : readPubkey s (AccountView.dataPtr vault) = accKey s mint
  destMint : readPubkey s (AccountView.dataPtr destTok) = accKey s mint
  vaultNN : s.readU32 (AccountView.dataPtr vault + 109) = 0
  destNN : s.readU32 (AccountView.dataPtr destTok + 109) = 0
  vaultAuth : readPubkey s (AccountView.dataPtr vault + 32) = accKey s vault
  noDel : s.readU32 (AccountView.dataPtr vault + 72) ≠ 1 ∨
    readPubkey s (AccountView.dataPtr vault + 76) ≠ accKey s vault
  debit : amount.toNat ≤ (splBalance s vault).toNat
  credit : (splBalance s destTok).toNat + amount.toNat < 2 ^ 64
  pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey s dex) (s.mem (AccountView.dataPtr dex + DexOff.vaultBump)))
    (pubkeyToBytes (accKey s percProg)) = pubkeyToBytes (accKey s vault)
  offCurve : ConcreteIsOffCurvePda (accKey s vault)

private theorem cpi7_pool_hdr_keep {calleeId : Pubkey} {u : SvmState} {inv : CpiInvocation}
    {cs cs' : SvmState} {mCashOff dTotOff : UInt64}
    (hM : marshalCpiCalleeState calleeId u.mem inv = some cs)
    (hSLen : (cpiCalleeAccSpecs u.mem inv).length = 7)
    (hStr88 : ∀ k (hk : k < 7),
      88 ≤ ((cpiCalleeAccSpecs u.mem inv)[k]'(by
          rw [hSLen]
          exact hk)).stride.toNat)
    (hDisjSlot : ∀ {i j : Nat} (hi : i < 7) (hj : j < 7) (_hne : i ≠ j) {lenI lenJ : UInt64},
      88 + lenI.toNat ≤ ((cpiCalleeAccSpecs u.mem inv)[i]'(by
          rw [hSLen]
          exact hi)).stride.toNat →
      88 + lenJ.toNat ≤ ((cpiCalleeAccSpecs u.mem inv)[j]'(by
          rw [hSLen]
          exact hj)).stride.toNat →
      spansDisjoint (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) i) (88 + lenI)
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) j) (88 + lenJ))
    (hS0 : 88 + DexOff.size.toNat ≤ ((cpiCalleeAccSpecs u.mem inv)[0]'(by
        rw [hSLen]
        decide)).stride.toNat)
    (hS1 : 88 + MktOff.size.toNat ≤ ((cpiCalleeAccSpecs u.mem inv)[1]'(by
        rw [hSLen]
        decide)).stride.toNat)
    (hS3 : 88 + (165 : UInt64).toNat ≤ ((cpiCalleeAccSpecs u.mem inv)[3]'(by
        rw [hSLen]
        decide)).stride.toNat)
    (hS5 : 88 + (165 : UInt64).toNat ≤ ((cpiCalleeAccSpecs u.mem inv)[5]'(by
        rw [hSLen]
        decide)).stride.toNat)
    (hm1 : 88 ≤ mCashOff.toNat) (hm2 : mCashOff.toNat + 8 ≤ MktOff.size.toNat)
    (hd1 : 88 ≤ dTotOff.toNat) (hd2 : dTotOff.toNat + 8 ≤ DexOff.size.toNat)
    (hFr : MemStackOr cs cs' (fun x =>
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 1) + mCashOff) 8 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0) + dTotOff) 8 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0) + DexOff.vaultBalance) 8 x ∨
      transferBalanceWrites (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 5)
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 3) x)) :
    ∀ k, k < 7 →
      let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k
      cs'.readU64 (slot + ABI.accLamportsOffset) = cs.readU64 (slot + ABI.accLamportsOffset) ∧
      cs'.readU64 (slot + ABI.accDataLenOffset) = cs.readU64 (slot + ABI.accDataLenOffset) ∧
      (∀ m : Nat, m < 32 → cs'.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m) =
        cs.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m)) := by
  intro k hk slot
  have hv := marshalCpiCalleeState_valid_input hM
  have hNoW := hv.noWrap
  have hSlotSpan : ∀ (j : Nat) (hj : j < 7) (len : UInt64),
      88 + len.toNat ≤ ((cpiCalleeAccSpecs u.mem inv)[j]'(by
          rw [hSLen]
          exact hj)).stride.toNat →
      inAccMem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) j) (88 + len.toNat) := fun j hj len hLe => by
    have hjS : j < (cpiCalleeAccSpecs u.mem inv).length := by
        rw [hSLen]
        exact hj
    have hP : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) j).toNat =
        ACC_MEM_LO.toNat + 8 + accOffsetNat (cpiCalleeAccSpecs u.mem inv) j :=
      hv.accPtr_toNat (Nat.le_of_lt hjS)
    have hTot := accOffsetNat_add_stride_le_total hjS
    have hLim : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    exact ⟨by omega, by omega⟩
  have hkS : k < (cpiCalleeAccSpecs u.mem inv).length := by
      rw [hSLen]
      exact hk
  have hPk : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k).toNat =
      ACC_MEM_LO.toNat + 8 + accOffsetNat (cpiCalleeAccSpecs u.mem inv) k :=
    hv.accPtr_toNat (Nat.le_of_lt hkS)
  have hTk : accOffsetNat (cpiCalleeAccSpecs u.mem inv) k +
      ((cpiCalleeAccSpecs u.mem inv)[k]'hkS).stride.toNat ≤ totalAccsBytes (cpiCalleeAccSpecs u.mem inv) :=
    accOffsetNat_add_stride_le_total hkS
  have hSk := hStr88 k hk
  have hLimLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSlotNW : slot.toNat + 88 < 2 ^ 64 := by
    dsimp only [slot]
    omega
  have hSlotLo : STACK_MEM_HI.toNat ≤ slot.toNat := by
    dsimp only [slot]
    omega
  have h0Sp : inAccMem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0) 224 :=
    hSlotSpan 0 (by decide) DexOff.size hS0
  have h1Sp : inAccMem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 1) 552 :=
    hSlotSpan 1 (by decide) MktOff.size hS1
  have h3Sp : inAccMem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 3) 253 :=
    hSlotSpan 3 (by decide) 165 hS3
  have h5Sp : inAccMem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 5) 253 :=
    hSlotSpan 5 (by decide) 165 hS5
  have hD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0) (by
      have := h0Sp.2
      omega)
  have hD1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 1) (by
      have := h1Sp.2
      omega)
  have hD3 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 3) (by
      have := h3Sp.2
      omega)
  have hD5 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 5) (by
      have := h5Sp.2
      omega)
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hVb : DexOff.vaultBalance.toNat = 88 := rfl
  have hDsz : DexOff.size.toNat = 136 := rfl
  have hMsz : MktOff.size.toNat = 464 := rfl
  have hP53 : (253 : UInt64).toNat = 253 := rfl
  have hP24 : (224 : UInt64).toNat = 224 := rfl
  have hMcNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 1) + mCashOff).toNat =
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 1).toNat + 88 + mCashOff.toNat := by
    rw [u64_add_toNat_noWrap (by
        have := h1Sp.2
        omega), hD1]
  have hDtNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0) + dTotOff).toNat =
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0).toNat + 88 + dTotOff.toNat := by
    rw [u64_add_toNat_noWrap (by
        have := h0Sp.2
        omega), hD0]
  have hVbNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0) + DexOff.vaultBalance).toNat =
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0).toNat + 176 := by
    rw [u64_add_toNat_noWrap (by
        have := h0Sp.2
        omega), hD0, hVb]
  have h5NW : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 5) + 64).toNat =
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 5).toNat + 152 := by
    rw [u64_add_toNat_noWrap (by
        have := h5Sp.2
        omega), hD5, h64]
  have h3NW : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 3) + 64).toNat =
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 3).toNat + 152 := by
    rw [u64_add_toNat_noWrap (by
        have := h3Sp.2
        omega), hD3, h64]
  have h88_0 : (88 + (0 : UInt64)).toNat = 88 := rfl
  have hDj0 : k = 0 ∨ spansDisjoint slot 88 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0) 224 := by
    by_cases h0 : k = 0
    · exact Or.inl h0
    · right
      have hd := hDisjSlot hk (by decide : 0 < 7) h0 (show 88 + (0 : UInt64).toNat ≤ _ from hStr88 k hk) hS0
      unfold spansDisjoint at hd ⊢
      rw [h88_0, show (88 + DexOff.size).toNat = 224 from by decide] at hd
      dsimp only [slot]
      rcases hd with hl | hr
      · left
        omega
      · right
        omega
  have hDj1 : k = 1 ∨ spansDisjoint slot 88 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 1) (88 + MktOff.size) := by
    by_cases h1 : k = 1
    · exact Or.inl h1
    · right
      have hd := hDisjSlot hk (by decide : 1 < 7) h1 (show 88 + (0 : UInt64).toNat ≤ _ from hStr88 k hk) hS1
      unfold spansDisjoint at hd ⊢
      rw [h88_0] at hd
      have h552 : (88 + MktOff.size).toNat = 552 := by decide
      rw [h552]
      dsimp only [slot]
      rcases hd with hl | hr
      · left
        omega
      · right
        omega
  have hDj3 : k = 3 ∨ spansDisjoint slot 88 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 3) 253 := by
    by_cases h3 : k = 3
    · exact Or.inl h3
    · right
      have hd := hDisjSlot hk (by decide : 3 < 7) h3 (show 88 + (0 : UInt64).toNat ≤ _ from hStr88 k hk) hS3
      unfold spansDisjoint at hd ⊢
      rw [h88_0, show (88 + (165 : UInt64)).toNat = 253 from by decide] at hd
      dsimp only [slot]
      rcases hd with hl | hr
      · left
        omega
      · right
        omega
  have hDj5 : k = 5 ∨ spansDisjoint slot 88 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 5) 253 := by
    by_cases h5 : k = 5
    · exact Or.inl h5
    · right
      have hd := hDisjSlot hk (by decide : 5 < 7) h5 (show 88 + (0 : UInt64).toNat ≤ _ from hStr88 k hk) hS5
      unfold spansDisjoint at hd ⊢
      rw [h88_0, show (88 + (165 : UInt64)).toNat = 253 from by decide] at hd
      dsimp only [slot]
      rcases hd with hl | hr
      · left
        omega
      · right
        omega
  have hAvHdr : ∀ x : Ptr, slot.toNat ≤ x.toNat → x.toNat < slot.toNat + 88 →
      cs'.mem x = cs.mem x := fun x hx1 hx2 => by
    dsimp only [slot] at hx1 hx2
    refine hFr x fun hSR => ?_
    unfold stackOrRegion at hSR
    rcases hSR with hStk | hW
    · omega
    · rcases hW with hw | hw | hw | hw
      · unfold inSpan at hw
        rcases hDj1 with rfl | hd
        · omega
        · unfold spansDisjoint at hd
          have h552 : (88 + MktOff.size).toNat = 552 := by decide
          rw [h552] at hd
          dsimp only [slot] at hd
          rcases hd with hl | hr
          · omega
          · omega
      · unfold inSpan at hw
        rcases hDj0 with rfl | hd
        · omega
        · unfold spansDisjoint at hd
          dsimp only [slot] at hd
          rcases hd with hl | hr
          · omega
          · omega
      · unfold inSpan at hw
        rcases hDj0 with rfl | hd
        · omega
        · unfold spansDisjoint at hd
          dsimp only [slot] at hd
          rcases hd with hl | hr
          · omega
          · omega
      · unfold transferBalanceWrites inSpan at hw
        rcases hw with hw | hw
        · rcases hDj5 with rfl | hd
          · omega
          · unfold spansDisjoint at hd
            dsimp only [slot] at hd
            rcases hd with hl | hr
            · omega
            · omega
        · rcases hDj3 with rfl | hd
          · omega
          · unfold spansDisjoint at hd
            dsimp only [slot] at hd
            rcases hd with hl | hr
            · omega
            · omega
  have hS72 : (slot + ABI.accLamportsOffset).toNat = slot.toNat + 72 :=
    u64_add_toNat_noWrap (by omega)
  have hS80 : (slot + ABI.accDataLenOffset).toNat = slot.toNat + 80 :=
    u64_add_toNat_noWrap (by omega)
  have hS40 : (slot + ABI.accOwnerOffset).toNat = slot.toNat + 40 :=
    u64_add_toNat_noWrap (by omega)
  refine ⟨?_, ?_, fun m hm => ?_⟩
  · refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
    unfold inSpan at hx
    exact hAvHdr x (by omega) (by omega)
  · refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
    unfold inSpan at hx
    exact hAvHdr x (by omega) (by omega)
  · have hSm : (slot + ABI.accOwnerOffset + UInt64.ofNat m).toNat = slot.toNat + 40 + m := by
      rw [u64_add_ofNat_toNat_noWrap (by omega), hS40]
    exact hAvHdr _ (by omega) (by omega)

private theorem cpi7_byte_at : ∀ (n : Nat) (_hn : n ≤ 32) {m : Nat} {m1 m2 : UInt64 → UInt8} {p1 p2 : UInt64},
    m < n → memReadBytes m1 p1 n = memReadBytes m2 p2 n →
    m1 (p1 + UInt64.ofNat m) = m2 (p2 + UInt64.ofNat m)
  | 0, _, _, _, _, _, _, hm, _ => absurd hm (Nat.not_lt_zero _)
  | n + 1, hn, 0, m1, m2, p1, p2, _, hEq => by
    simp only [memReadBytes, List.cons.injEq] at hEq
    have hp1 : p1 + UInt64.ofNat 0 = p1 := UInt64.add_zero p1
    have hp2 : p2 + UInt64.ofNat 0 = p2 := UInt64.add_zero p2
    rw [hp1, hp2]
    exact hEq.1
  | n + 1, hn, m + 1, m1, m2, p1, p2, hm, hEq => by
    simp only [memReadBytes, List.cons.injEq] at hEq
    have ih := cpi7_byte_at n (by omega) (m := m) (p1 := p1 + 1) (p2 := p2 + 1) (by omega) hEq.2
    have hStep : ∀ p : UInt64, p + 1 + UInt64.ofNat m = p + UInt64.ofNat (m + 1) := fun p => by
      rw [UInt64.add_assoc]
      congr 1
      apply UInt64.toNat_inj.mp
      have hSz : UInt64.size = 2 ^ 64 := rfl
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hM : (UInt64.ofNat m).toNat = m := UInt64.toNat_ofNat_of_lt (by omega)
      have hM1 : (UInt64.ofNat (m + 1)).toNat = m + 1 := UInt64.toNat_ofNat_of_lt (by omega)
      rw [UInt64.toNat_add, h1, hM, hM1, Nat.mod_eq_of_lt (by omega)]
      exact Nat.add_comm 1 m
    rw [← hStep p1, ← hStep p2]
    exact ih

theorem cpi7_diff_ok {calleeId : Pubkey} {u : SvmState} {inv : CpiInvocation} {cs cs' : SvmState}
    (hM : marshalCpiCalleeState calleeId u.mem inv = some cs)
    (hRes : resolveCpiInfos u.mem inv = some inv.infos)
    (hLenI : inv.infos.length = 7)
    (hSpecs : cpiCalleeAccSpecs u.mem inv = List.map (cpiCalleeAccSpec u.mem inv) inv.infos)
    (hND : ∀ k : Fin 7, ((cpiCalleeAccSpecs u.mem inv)[k.1]'(by
      rw [cpiCalleeAccSpecs_length hRes, hLenI]
      exact k.2)).isDup = false)
    (hInfoMax : ∀ info ∈ inv.infos, info.dataLen ≤ MAX_ACCOUNT_DATA_LEN)
    (hBs : cs.cpiBaselineMem.isSome = true → cs'.cpiBaselineMem = some cs'.mem)
    (hUnch : ∀ k, k < 7 →
      cs'.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k + ABI.accDataLenOffset) =
        cs.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k + ABI.accDataLenOffset)) :
    cpiDirectDiffValid (cs'.cpiBaselineMem.getD cs.mem) cs'.mem
      (pubkeyToBytes calleeId) cs.cpiBaselineSlots = true := by
  have hv := marshalCpiCalleeState_valid_input hM
  have hBase := marshalCpiCalleeStateWith_baseline hM
  have hBaseSome : cs.cpiBaselineMem.isSome = true := by
    rw [hBase.1]
    rfl
  rw [hBs hBaseSome]
  refine cpiDirectDiffValid_refl cs'.mem (pubkeyToBytes calleeId) cs.cpiBaselineSlots fun sl hsl => by
    rw [hBase.2] at hsl
    unfold cpiBaselineSlotsOf at hsl
    rw [List.mem_filterMap] at hsl
    obtain ⟨⟨sp, k⟩, hkIn, hEqSl⟩ := hsl
    have hkLen : k < (cpiCalleeAccSpecs u.mem inv).length := by
      have := List.mem_zipIdx hkIn
      omega
    have hSpEq : sp = (cpiCalleeAccSpecs u.mem inv)[k]'hkLen := by
      have hTmp := (List.mem_zipIdx hkIn).2.2
      simp only [Nat.sub_zero] at hTmp
      exact hTmp
    have hSLen : (cpiCalleeAccSpecs u.mem inv).length = 7 := by
      rw [cpiCalleeAccSpecs_length hRes, hLenI]
    have hK7 : k < 7 := by omega
    have hNotDup : sp.isDup = false := by
      rw [hSpEq]
      exact hND ⟨k, hK7⟩
    simp only [hNotDup, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hEqSl
    rw [← hEqSl]
    dsimp only
    have hkI : k < inv.infos.length := by
        rw [hLenI]
        exact hK7
    have hVSp := hv.slotsValid k hkLen
    unfold ValidAccSlot at hVSp
    have hDk : ((cpiCalleeAccSpecs u.mem inv)[k]'hkLen).isDup = false := hND ⟨k, hK7⟩
    simp only [hDk, Bool.false_eq_true, ↓reduceIte] at hVSp
    have hSpecK : (cpiCalleeAccSpecs u.mem inv)[k]'hkLen =
        cpiCalleeAccSpec u.mem inv (inv.infos[k]'hkI) := by
      simp only [hSpecs, List.getElem_map]
    rw [hSpecK] at hVSp
    have hCsLen : cs.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k + ABI.accDataLenOffset) =
        (inv.infos[k]'hkI).dataLen :=
      hVSp.2.2.2.2.2.2.2.1
    have hCs'Len := hUnch k hK7
    have hLen80 : ABI.accDataLenOffset = 80 := rfl
    have hMaxLe := UInt64.le_iff_toNat_le.mp (hInfoMax _ (List.getElem_mem hkI))
    have hMaxNat : MAX_ACCOUNT_DATA_LEN.toNat = 10_485_760 := rfl
    have hMpiNat : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    rw [memReadU64_eq_readU64 cs', ← hLen80, hCs'Len, hCsLen]
    omega

theorem cpi7_unch_adapt {calleeId : Pubkey} {u : SvmState} {inv : CpiInvocation} {cs cs' : SvmState}
    (hM : marshalCpiCalleeState calleeId u.mem inv = some cs)
    (hRes : resolveCpiInfos u.mem inv = some inv.infos)
    (hLenI : inv.infos.length = 7)
    (hSpecs : cpiCalleeAccSpecs u.mem inv = List.map (cpiCalleeAccSpec u.mem inv) inv.infos)
    (hND : ∀ k : Fin 7, ((cpiCalleeAccSpecs u.mem inv)[k.1]'(by
      rw [cpiCalleeAccSpecs_length hRes, hLenI]
      exact k.2)).isDup = false)
    (hUnch : ∀ k, k < 7 →
      let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k
      cs'.readU64 (slot + ABI.accLamportsOffset) = cs.readU64 (slot + ABI.accLamportsOffset) ∧
      cs'.readU64 (slot + ABI.accDataLenOffset) = cs.readU64 (slot + ABI.accDataLenOffset) ∧
      (∀ m : Nat, m < 32 → cs'.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m) =
        cs.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m))) :
    ∀ i (hi : i < inv.infos.length), cpiMetaAllowsWrite u.mem inv (inv.infos[i]'hi) = true →
      let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) i
      cs'.readU64 (slot + ABI.accLamportsOffset) = memReadU64 u.mem (inv.infos[i]'hi).lamportsPtr ∧
      cs'.readU64 (slot + ABI.accDataLenOffset) = (inv.infos[i]'hi).dataLen ∧
      (∀ m : Nat, m < 32 → cs'.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m) =
        u.mem ((inv.infos[i]'hi).ownerPtr + UInt64.ofNat m)) := by
  intro i hi _
  have hv := marshalCpiCalleeState_valid_input hM
  have hSLen : (cpiCalleeAccSpecs u.mem inv).length = 7 := by
    rw [cpiCalleeAccSpecs_length hRes, hLenI]
  have hiS : i < (cpiCalleeAccSpecs u.mem inv).length := by
      rw [hSLen, ← hLenI]
      exact hi
  obtain ⟨u1, u2, u3⟩ := hUnch i (by
      rw [← hLenI]
      exact hi)
  have hVSp := hv.slotsValid i hiS
  unfold ValidAccSlot at hVSp
  have hDk : ((cpiCalleeAccSpecs u.mem inv)[i]'hiS).isDup = false :=
    hND ⟨i, by
        rw [← hLenI]
        exact hi⟩
  simp only [hDk, Bool.false_eq_true, ↓reduceIte] at hVSp
  have hSpecI : (cpiCalleeAccSpecs u.mem inv)[i]'hiS = cpiCalleeAccSpec u.mem inv (inv.infos[i]'hi) := by
    simp only [hSpecs, List.getElem_map]
  rw [hSpecI] at hVSp
  have hCsLam : cs.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) i + ABI.accLamportsOffset) =
      memReadU64 u.mem (inv.infos[i]'hi).lamportsPtr :=
    hVSp.2.2.2.2.2.2.1
  have hCsLen : cs.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) i + ABI.accDataLenOffset) =
      (inv.infos[i]'hi).dataLen :=
    hVSp.2.2.2.2.2.2.2.1
  have hCsOwn : ∀ m : Nat, m < 32 →
      cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) i + ABI.accOwnerOffset + UInt64.ofNat m) =
      u.mem ((inv.infos[i]'hi).ownerPtr + UInt64.ofNat m) := fun m hm => by
    have hOwEq : memReadPubkey u.mem (inv.infos[i]'hi).ownerPtr =
        accOwner cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) i) :=
      hVSp.2.2.2.2.2.1.symm
    unfold accOwner AccountView.ownerPtr at hOwEq
    have hOwBytes : memReadBytes u.mem (inv.infos[i]'hi).ownerPtr 32 =
        memReadBytes cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) i + ABI.accOwnerOffset) 32 := by
      rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadBytes_32_eq_pubkeyToBytes_mem,
        memReadPubkey_eq_readPubkey cs]
      exact congrArg pubkeyToBytes hOwEq
    exact (cpi7_byte_at 32 (by decide) hm hOwBytes).symm
  exact ⟨u1.trans hCsLam, u2.trans hCsLen, fun m hm => (u3 m hm).trans (hCsOwn m hm)⟩

theorem cpi7_callee_succeeds {s u : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {fallback : VerifyCpiHandler}
    {cs cs' : SvmState}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hProgMem : inAccMem percProg 88)
    (hHandler : s.cpiHandler = calleeLinkedProgramCpiHandler (accKey s percProg) Core.dispatch fallback)
    (wire : CpiInvokeSpec s u call percProg ix
      [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, mkt, pool, destTok, mint, vault, tokProg])
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hM : marshalCpiCalleeState (accKey s percProg) u.mem (call.inv u) = some cs)
    (hDisp : Core.dispatch ACC_MEM_LO cs = .ok () cs')
    (hDiff : cpiDirectDiffValid (cs'.cpiBaselineMem.getD cs.mem) cs'.mem
      (pubkeyToBytes (accKey s percProg)) cs.cpiBaselineSlots = true) :
    s.cpiHandler u.mem (call.inv u) = (0, commitCpiCalleeWritable u.mem (call.inv u) cs') := by
  have hProg : isProgInv (accKey s percProg) u.mem (call.inv u) := by
    rw [isProgInv_iff_readPubkey (accKey s percProg) u (call.inv u), wire.programPtr]
    have hPw := hProgMem
    have hP8 : (AccountView.keyPtr percProg).toNat = percProg.toNat + 8 := by
      have h8 : ABI.accKeyOffset.toNat = 8 := rfl
      have := hPw.2
      unfold AccountView.keyPtr
      exact u64_add_toNat_noWrap (by omega)
    exact readPubkey_eq_of_memEqRange (by
      have := hPw.2
      omega) fun x hx => by
      unfold inSpan at hx
      have := hPw.1
      have : (32 : UInt64).toNat = 32 := rfl
      exact wire.above x (by omega)
  rw [hHandler]
  exact calleeLinkedCpiHandler_callee_succeeds (accKey s percProg)
    (calleeEntryOfProgram Core.dispatch) fallback u.mem (call.inv u) cs cs' hProg hPriv hM
    ((calleeEntryOfProgram_ok0_iff Core.dispatch cs cs').mpr hDisp) hDiff

theorem cpi7_views_geom {s u : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMems : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], inAccMem a 88)
    (hLens : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (hSlotsDisj : ([dex, mkt, pool, destTok, mint, vault, tokProg]).Pairwise fun a b =>
      a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
      b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat)
    (wire : CpiInvokeSpec s u call percProg ix
      [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, mkt, pool, destTok, mint, vault, tokProg])
    (hLenI : (call.inv u).infos.length = 7)
    (hInfos : (call.inv u).infos = expectedCpiInfosList s call.infosPtr
      [dex, mkt, pool, destTok, mint, vault, tokProg]) :
    let views := [dex, mkt, pool, destTok, mint, vault, tokProg]
    (∀ (j : Nat) (hj : j < (call.inv u).infos.length),
      InfoSlotShape ((call.inv u).infos[j]'hj) (views[j]'(by
          change j < 7
          rw [← hLenI]
          exact hj))) ∧
    (∀ (j1 j2 : Nat) (h1 : j1 < (call.inv u).infos.length) (h2 : j2 < (call.inv u).infos.length),
      j1 ≠ j2 →
      ((views[j1]'(by
          change j1 < 7
          rw [← hLenI]
          exact h1)).toNat + 88 + ((call.inv u).infos[j1]'h1).dataLen.toNat ≤
        (views[j2]'(by
            change j2 < 7
            rw [← hLenI]
            exact h2)).toNat ∨
       (views[j2]'(by
           change j2 < 7
           rw [← hLenI]
           exact h2)).toNat + 88 + ((call.inv u).infos[j2]'h2).dataLen.toNat ≤
        (views[j1]'(by
            change j1 < 7
            rw [← hLenI]
            exact h1)).toNat) ∧
      (((call.inv u).infos[j1]'h1).infoPtr.toNat + 24 ≤ ((call.inv u).infos[j2]'h2).infoPtr.toNat ∨
       ((call.inv u).infos[j2]'h2).infoPtr.toNat + 24 ≤ ((call.inv u).infos[j1]'h1).infoPtr.toNat)) ∧
    (∀ i (hi : i < (call.inv u).infos.length),
      ((call.inv u).infos[i]'hi).dataLen = memReadU64 u.mem (((call.inv u).infos[i]'hi).lamportsPtr + 8) ∧
      ((call.inv u).infos[i]'hi).dataLen ≤ MAX_ACCOUNT_DATA_LEN) := by
  intro views
  have hLenMax : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN := fun a ha => (hLens a ha).2
  have hNws : ∀ a ∈ views, a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat < 2 ^ 64 := fun a ha => by
    have := (hLens a ha).1
    omega
  have hSh : ∀ (j : Nat) (hj : j < (call.inv u).infos.length),
      InfoSlotShape ((call.inv u).infos[j]'hj) (views[j]'(by
          change j < 7
          rw [← hLenI]
          exact hj)) := fun j hj => by
    have hInfoEq : (call.inv u).infos = expectedCpiInfosList s call.infosPtr views := hInfos
    have hjE : j < (expectedCpiInfosList s call.infosPtr views).length := by
      rw [← hInfoEq]
      exact hj
    obtain ⟨_, hShJ⟩ := expectedCpiInfosList_shape call.infosPtr views wire.infosEnd hMems hNws j hjE
    simpa only [← hInfoEq] using hShJ
  have hDisjViews : ∀ (j1 j2 : Nat) (h1 : j1 < (call.inv u).infos.length) (h2 : j2 < (call.inv u).infos.length),
      j1 ≠ j2 →
      ((views[j1]'(by
          change j1 < 7
          rw [← hLenI]
          exact h1)).toNat + 88 + ((call.inv u).infos[j1]'h1).dataLen.toNat ≤
        (views[j2]'(by
            change j2 < 7
            rw [← hLenI]
            exact h2)).toNat ∨
       (views[j2]'(by
           change j2 < 7
           rw [← hLenI]
           exact h2)).toNat + 88 + ((call.inv u).infos[j2]'h2).dataLen.toNat ≤
        (views[j1]'(by
            change j1 < 7
            rw [← hLenI]
            exact h1)).toNat) ∧
      (((call.inv u).infos[j1]'h1).infoPtr.toNat + 24 ≤ ((call.inv u).infos[j2]'h2).infoPtr.toNat ∨
       ((call.inv u).infos[j2]'h2).infoPtr.toNat + 24 ≤
         ((call.inv u).infos[j1]'h1).infoPtr.toNat) := fun j1 j2 h1 h2 hne => by
    have hSym : ∀ a b : AccountView,
        (a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
         b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat) →
        (b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat ∨
         a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat) := fun _ _ h => h.symm
    have hD := pairwise_ne_of_symm hSym hSlotsDisj (i := j1) (j := j2)
      (by
          change j1 < 7
          rw [← hLenI]
          exact h1) (by
          change j2 < 7
          rw [← hLenI]
          exact h2) hne
    have hDlEq : ∀ (k : Nat) (hk : k < (call.inv u).infos.length),
        ((call.inv u).infos[k]'hk).dataLen =
          s.readU64 ((views[k]'(by
              change k < 7
              rw [← hLenI]
              exact hk)) + ABI.accDataLenOffset) := by
      intro k hk
      have hGet : some ((call.inv u).infos[k]'hk) =
          (expectedCpiInfosList s call.infosPtr [dex, mkt, pool, destTok, mint, vault, tokProg])[k]? :=
        (List.getElem?_eq_getElem hk).symm.trans (congrArg (·[k]?) hInfos)
      dsimp only [views]
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by
          rw [hLenI] at hk
          omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [Option.some.inj hGet]
        rfl
      · rw [Option.some.inj hGet]
        rfl
      · rw [Option.some.inj hGet]
        rfl
      · rw [Option.some.inj hGet]
        rfl
      · rw [Option.some.inj hGet]
        rfl
      · rw [Option.some.inj hGet]
        rfl
      · rw [Option.some.inj hGet]
        rfl
    have hP := expectedCpiInfosList_disjoint_ptrs (s := s) call.infosPtr
      [dex, mkt, pool, destTok, mint, vault, tokProg] wire.infosEnd j1 j2
      (by
          rw [← hInfos]
          exact h1) (by
          rw [← hInfos]
          exact h2) hne
    refine ⟨?_, ?_⟩
    · rw [hDlEq j1 h1, hDlEq j2 h2]
      exact hD
    · simp only [← hInfos] at hP
      exact hP
  have hOrigLen : ∀ i (hi : i < (call.inv u).infos.length),
      ((call.inv u).infos[i]'hi).dataLen = memReadU64 u.mem (((call.inv u).infos[i]'hi).lamportsPtr + 8) ∧
      ((call.inv u).infos[i]'hi).dataLen ≤ MAX_ACCOUNT_DATA_LEN := fun i hi => by
    have h7 : i < 7 := by omega
    have hIn : views[i]'(by
        change i < 7
        rw [← hLenI]
        exact hi) ∈ views := List.getElem_mem _
    have hVi := hMems _ hIn
    have hV1 := hVi.1
    have hV2 := hVi.2
    have hLamEq : ((call.inv u).infos[i]'hi).lamportsPtr =
        (views[i]'(by
            change i < 7
            rw [← hLenI]
            exact hi)) + ABI.accLamportsOffset :=
      (hSh i hi).lamEq
    have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hPtr80 : (((call.inv u).infos[i]'hi).lamportsPtr + 8).toNat =
        (views[i]'(by
            change i < 7
            rw [← hLenI]
            exact hi)).toNat + 80 := by
      rw [hLamEq, u64_add_toNat_noWrap (by
          rw [u64_add_toNat_noWrap (by omega), h72, h8]
          omega),
        u64_add_toNat_noWrap (by omega), h72, h8]
    have hEq80 : ((call.inv u).infos[i]'hi).lamportsPtr + 8 =
        (views[i]'(by
            change i < 7
            rw [← hLenI]
            exact hi)) + ABI.accDataLenOffset := by
      refine UInt64.toNat_inj.mp ?_
      rw [hPtr80, u64_add_toNat_noWrap (by omega), h80]
    have hDlEq : ((call.inv u).infos[i]'hi).dataLen =
        s.readU64 ((views[i]'(by
            change i < 7
            rw [← hLenI]
            exact hi)) + ABI.accDataLenOffset) := by
      have hGet : some ((call.inv u).infos[i]'hi) =
          (expectedCpiInfosList s call.infosPtr [dex, mkt, pool, destTok, mint, vault, tokProg])[i]? :=
        (List.getElem?_eq_getElem hi).symm.trans (congrArg (·[i]?) hInfos)
      dsimp only [views]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [Option.some.inj hGet]
        rfl
      · rw [Option.some.inj hGet]
        rfl
      · rw [Option.some.inj hGet]
        rfl
      · rw [Option.some.inj hGet]
        rfl
      · rw [Option.some.inj hGet]
        rfl
      · rw [Option.some.inj hGet]
        rfl
      · rw [Option.some.inj hGet]
        rfl
    have hMem80 : memReadU64 u.mem (((call.inv u).infos[i]'hi).lamportsPtr + 8) =
        s.readU64 ((views[i]'(by
            change i < 7
            rw [← hLenI]
            exact hi)) + ABI.accDataLenOffset) := by
      rw [hEq80, memReadU64_eq_readU64 u]
      refine readU64_eq_of_memEqRange (by
        rw [u64_add_toNat_noWrap (by omega), h80]
        omega) fun x hx => by
        unfold inSpan at hx
        rw [u64_add_toNat_noWrap (by omega), h80] at hx
        exact wire.above x (by omega)
    rw [hDlEq, hMem80]
    exact ⟨rfl, hLenMax _ hIn⟩
  exact ⟨hSh, hDisjViews, hOrigLen⟩

private theorem cpi7_agave_commit_tail {s u : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView}
    {fallback : VerifyCpiHandler}
    {cs cs' : SvmState}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hProgMem : inAccMem percProg 88)
    (hHandler : s.cpiHandler = calleeLinkedProgramCpiHandler (accKey s percProg) Core.dispatch fallback)
    (hTxAlloc : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hMems : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], inAccMem a 88)
    (hNodup : ([dex, mkt, pool, destTok, mint, vault, tokProg].map (accKey s)).Nodup)
    (hLens : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (hSlotsDisj : ([dex, mkt, pool, destTok, mint, vault, tokProg]).Pairwise fun a b =>
      a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
      b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat)
    (wire : CpiInvokeSpec s u call percProg ix
      [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, mkt, pool, destTok, mint, vault, tokProg])
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hM : marshalCpiCalleeState (accKey s percProg) u.mem (call.inv u) = some cs)
    (hDisp : Core.dispatch ACC_MEM_LO cs = .ok () cs')
    (hBs : cs.cpiBaselineMem.isSome = true → cs'.cpiBaselineMem = some cs'.mem)
    (hUnch : ∀ k, k < 7 →
      let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k
      cs'.readU64 (slot + ABI.accLamportsOffset) = cs.readU64 (slot + ABI.accLamportsOffset) ∧
      cs'.readU64 (slot + ABI.accDataLenOffset) = cs.readU64 (slot + ABI.accDataLenOffset) ∧
      (∀ m : Nat, m < 32 → cs'.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m) =
        cs.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m))) :
    ∃ prop, cpiDataLensValid u.mem prop (call.inv u) (call.inv u).infos = true ∧
      s.cpiHandler u.mem (call.inv u) = (0, prop) ∧
      (cpiModeOf u (call.inv u) == .committed → cpiCommittedWritebackOk u.mem prop (call.inv u) = true) ∧
      s.txDataAllocated ≤ s.txDataAllocated + cpiTotalDataIncrease u.mem prop (call.inv u) (call.inv u).infos ∧
      s.txDataAllocated + cpiTotalDataIncrease u.mem prop (call.inv u) (call.inv u).infos ≤ MAX_TX_DATA_ALLOC := by
  have hWins : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], AccWindow a := fun a ha =>
    AccWindow.of_inAccMem88 (hMems a ha)
  have hLenMax : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN := fun a ha => (hLens a ha).2
  obtain ⟨hRes, hLenI, hSpecs, hNdI, hInfos⟩ := cpi7_resolve_positional wire hHi hWins hNodup
  obtain ⟨hND, _, _, _, _, _, _, _, _, _, _, _⟩ := cpi7_valid_slot_meta wire hHi hWins hNodup hPriv hM
  have hInfoMax : ∀ info ∈ (call.inv u).infos, info.dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
    intro info hMem
    have hIn : info ∈ expectedCpiInfosList s call.infosPtr
        [dex, mkt, pool, destTok, mint, vault, tokProg] := hInfos ▸ hMem
    simp only [expectedCpiInfosList, List.mem_cons, List.mem_nil_iff, or_false] at hIn
    rcases hIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hLenMax dex (by simp)
    · exact hLenMax mkt (by simp)
    · exact hLenMax pool (by simp)
    · exact hLenMax destTok (by simp)
    · exact hLenMax mint (by simp)
    · exact hLenMax vault (by simp)
    · exact hLenMax tokProg (by simp)
  have hDiff : cpiDirectDiffValid (cs'.cpiBaselineMem.getD cs.mem) cs'.mem
      (pubkeyToBytes (accKey s percProg)) cs.cpiBaselineSlots = true :=
    cpi7_diff_ok hM hRes hLenI hSpecs (fun k => (hND k).2) hInfoMax hBs fun k hk => (hUnch k hk).2.1
  have hCalOk := cpi7_callee_succeeds hHi hProgMem hHandler wire hPriv hM hDisp hDiff
  obtain ⟨hSh, hDisjViews, hOrigLen⟩ := cpi7_views_geom hHi hMems hLens hSlotsDisj wire hLenI hInfos
  have hUnch' := cpi7_unch_adapt hM hRes hLenI hSpecs (fun k => (hND k).2) hUnch
  let views := [dex, mkt, pool, destTok, mint, vault, tokProg]
  let prop := commitCpiCalleeWritable u.mem (call.inv u) cs'
  obtain ⟨hDataLens, hWbOk, hZeroInc⟩ :=
    agave_commit_checks_ok (views := views) hM hRes rfl (by
        change (call.inv u).infos.length = 7
        exact hLenI)
      hNdI hSh hDisjViews hOrigLen hUnch'
  refine ⟨prop, hDataLens, hCalOk, fun _ => hWbOk, ?_, ?_⟩
  · rw [hZeroInc, UInt64.add_zero]
    exact UInt64.le_refl _
  · rw [hZeroInc, UInt64.add_zero]
    exact hTxAlloc

/-- **Direct Discharge (`CalleeOk`, #82-A)**: compiled `Percolator.Core.dispatch` linked via
    `calleeLinkedProgramCpiHandler` satisfies `TypedInsWithdrawExists.CalleeOk` constructively! -/
theorem cpi7_slot_str_disj {s u : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {cs : SvmState} {calleeId : Pubkey}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWins : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], AccWindow a)
    (hNodup : ([dex, mkt, pool, destTok, mint, vault, tokProg].map (accKey s)).Nodup)
    (hM : marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs)
    (wire : CpiInvokeSpec s u call percProg ix
      [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, mkt, pool, destTok, mint, vault, tokProg]) :
    let inv := call.inv u
    let specs := cpiCalleeAccSpecs u.mem inv
    ∃ (hSLen : specs.length = 7),
      (inv.infos[0]? = some (expectedCpiInfo s call.infosPtr dex) ∧
       inv.infos[1]? = some (expectedCpiInfo s (call.infosPtr + 56) mkt) ∧
       inv.infos[2]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56) pool) ∧
       inv.infos[3]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56) destTok) ∧
       inv.infos[4]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56 + 56) mint) ∧
       inv.infos[5]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56 + 56 + 56) vault) ∧
       inv.infos[6]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56 + 56 + 56 + 56) tokProg)) ∧
      (∀ (k : Nat) (hk : k < 7) (len : UInt64),
        88 + len.toNat ≤ (specs[k]'(by
            rw [hSLen]
            exact hk)).stride.toNat →
        inAccMem (accPtr ACC_MEM_LO specs k) (88 + len.toNat)) ∧
      (∀ (k : Nat) (hk : k < 7) (v : AccountView) (len : UInt64),
        [dex, mkt, pool, destTok, mint, vault, tokProg][k]? = some v →
        s.readU64 (v + ABI.accDataLenOffset) = len →
        88 + len.toNat ≤ (specs[k]'(by
            rw [hSLen]
            exact hk)).stride.toNat) ∧
      (∀ {i j : Nat} (hi : i < 7) (hj : j < 7), i ≠ j → ∀ {lenI lenJ : UInt64},
        88 + lenI.toNat ≤ (specs[i]'(by
            rw [hSLen]
            exact hi)).stride.toNat →
        88 + lenJ.toNat ≤ (specs[j]'(by
            rw [hSLen]
            exact hj)).stride.toNat →
        spansDisjoint (accPtr ACC_MEM_LO specs i) (88 + lenI) (accPtr ACC_MEM_LO specs j) (88 + lenJ)) ∧
      (∀ k (hk : k < 7), 88 ≤ (specs[k]'(by
          rw [hSLen]
          exact hk)).stride.toNat) := by
  intro inv specs
  have hv := marshalCpiCalleeState_valid_input hM
  obtain ⟨hRes, hLenI, hSpecs, _, hInfos⟩ := cpi7_resolve_positional wire hHi hWins hNodup
  have hSLen : specs.length = 7 := by
    change (cpiCalleeAccSpecs u.mem inv).length = 7
    rw [cpiCalleeAccSpecs_length hRes, hLenI]
  have hFields := marshalCpiCalleeState_fields hM
  have hBnd := hFields.1
  simp only [CpiCalleeMarshalBounds, hRes] at hBnd
  have hNoW : ACC_MEM_LO.toNat + 8 + totalAccsBytes specs + 8 + inv.dataLen.toNat + 32 < 2 ^ 64 := hv.noWrap
  have hLim : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSlotSpan : ∀ (k : Nat) (hk : k < 7) (len : UInt64),
      88 + len.toNat ≤ (specs[k]'(by
          rw [hSLen]
          exact hk)).stride.toNat →
      inAccMem (accPtr ACC_MEM_LO specs k) (88 + len.toNat) := fun k hk len hLe => by
    have hkS : k < specs.length := by
        rw [hSLen]
        exact hk
    have hP : (accPtr ACC_MEM_LO specs k).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs k :=
      hv.accPtr_toNat (Nat.le_of_lt hkS)
    have hTot := accOffsetNat_add_stride_le_total hkS
    exact ⟨by omega, by omega⟩
  have hIAll : inv.infos[0]? = some (expectedCpiInfo s call.infosPtr dex) ∧
      inv.infos[1]? = some (expectedCpiInfo s (call.infosPtr + 56) mkt) ∧
      inv.infos[2]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56) pool) ∧
      inv.infos[3]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56) destTok) ∧
      inv.infos[4]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56 + 56) mint) ∧
      inv.infos[5]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56 + 56 + 56) vault) ∧
      inv.infos[6]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56 + 56 + 56 + 56) tokProg) := by
    rw [hInfos]
    exact expectedInfos_get
  have hSpecs' : cpiCalleeAccSpecs u.mem inv = List.map (cpiCalleeAccSpec u.mem inv) inv.infos := hSpecs
  have hSlotStr : ∀ (k : Nat) (hk : k < 7) (v : AccountView) (len : UInt64),
      [dex, mkt, pool, destTok, mint, vault, tokProg][k]? = some v →
      s.readU64 (v + ABI.accDataLenOffset) = len →
      88 + len.toNat ≤ (specs[k]'(by
          rw [hSLen]
          exact hk)).stride.toNat := fun k hk v len hVk hLenV => by
    have hkS : k < specs.length := by
        rw [hSLen]
        exact hk
    have hkI : k < inv.infos.length := by
        rw [hLenI]
        exact hk
    have hSpecK : specs[k]'hkS = cpiCalleeAccSpec u.mem inv (inv.infos[k]'hkI) := by
      change (cpiCalleeAccSpecs u.mem inv)[k]'hkS = _
      simp only [hSpecs', List.getElem_map]
    have hDs := hBnd.2.1 (inv.infos[k]'hkI) (List.getElem_mem hkI)
    have hSb := accStride_bounds (inv.infos[k]'hkI).dataLen hDs
    have hDlEq : (inv.infos[k]'hkI).dataLen = len := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hVk
        subst hVk
        rw [Option.some.inj ((List.getElem?_eq_getElem hkI).symm.trans hIAll.1)]
        exact hLenV
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hVk
        subst hVk
        rw [Option.some.inj ((List.getElem?_eq_getElem hkI).symm.trans hIAll.2.1)]
        exact hLenV
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hVk
        subst hVk
        rw [Option.some.inj ((List.getElem?_eq_getElem hkI).symm.trans hIAll.2.2.1)]
        exact hLenV
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hVk
        subst hVk
        rw [Option.some.inj ((List.getElem?_eq_getElem hkI).symm.trans hIAll.2.2.2.1)]
        exact hLenV
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hVk
        subst hVk
        rw [Option.some.inj ((List.getElem?_eq_getElem hkI).symm.trans hIAll.2.2.2.2.1)]
        exact hLenV
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hVk
        subst hVk
        rw [Option.some.inj ((List.getElem?_eq_getElem hkI).symm.trans hIAll.2.2.2.2.2.1)]
        exact hLenV
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hVk
        subst hVk
        rw [Option.some.inj ((List.getElem?_eq_getElem hkI).symm.trans hIAll.2.2.2.2.2.2)]
        exact hLenV
    have hStrEq : (specs[k]'hkS).stride = ((inv.infos[k]'hkI).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
      rw [hSpecK]
      rfl
    rw [hDlEq] at hDs hSb
    have h1 := hSb.1
    rw [hStrEq, hDlEq]
    omega
  have hDisjSlot : ∀ {i j : Nat} (hi : i < 7) (hj : j < 7), i ≠ j → ∀ {lenI lenJ : UInt64},
      88 + lenI.toNat ≤ (specs[i]'(by
          rw [hSLen]
          exact hi)).stride.toNat →
      88 + lenJ.toNat ≤ (specs[j]'(by
          rw [hSLen]
          exact hj)).stride.toNat →
      spansDisjoint (accPtr ACC_MEM_LO specs i) (88 + lenI) (accPtr ACC_MEM_LO specs j) (88 + lenJ) := by
    intro i j hi hj hne lenI lenJ hLI hLJ
    have hiS : i < specs.length := by
        rw [hSLen]
        exact hi
    have hjS : j < specs.length := by
        rw [hSLen]
        exact hj
    have hDj : spansDisjoint (accPtr ACC_MEM_LO specs i) (specs[i]'hiS).stride
        (accPtr ACC_MEM_LO specs j) (specs[j]'hjS).stride := hv.slots_disjoint hiS hjS hne
    have hPi : (accPtr ACC_MEM_LO specs i).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs i :=
      hv.accPtr_toNat (Nat.le_of_lt hiS)
    have hPj : (accPtr ACC_MEM_LO specs j).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs j :=
      hv.accPtr_toNat (Nat.le_of_lt hjS)
    have hTi := accOffsetNat_add_stride_le_total hiS
    have hTj := accOffsetNat_add_stride_le_total hjS
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have hE1 : (88 + lenI).toNat = 88 + lenI.toNat := u64_add_toNat_noWrap (by
        rw [h88]
        omega)
    have hE2 : (88 + lenJ).toNat = 88 + lenJ.toNat := u64_add_toNat_noWrap (by
        rw [h88]
        omega)
    unfold spansDisjoint at hDj ⊢
    rw [hE1, hE2]
    rcases hDj with hl | hr
    · left
      omega
    · right
      omega
  have hStr88 : ∀ k (hk : k < 7), 88 ≤ (specs[k]'(by
      rw [hSLen]
      exact hk)).stride.toNat := fun k hk => by
    have hkS : k < specs.length := by
        rw [hSLen]
        exact hk
    have hkI : k < inv.infos.length := by
        rw [hLenI]
        exact hk
    have hSpecK : specs[k]'hkS = cpiCalleeAccSpec u.mem inv (inv.infos[k]'hkI) := by
      change (cpiCalleeAccSpecs u.mem inv)[k]'hkS = _
      simp only [hSpecs', List.getElem_map]
    have hDs := hBnd.2.1 (inv.infos[k]'hkI) (List.getElem_mem hkI)
    have hSb := accStride_bounds (inv.infos[k]'hkI).dataLen hDs
    have hStrEq : (specs[k]'hkS).stride = ((inv.infos[k]'hkI).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
      rw [hSpecK]
      rfl
    rw [hStrEq]
    omega
  exact ⟨hSLen, hIAll, hSlotSpan, hSlotStr, hDisjSlot, hStr88⟩

private theorem cpi7_pool_spl_token_data {kind : UInt8} {s u : SvmState}
    {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {amount : UInt64} {cs : SvmState}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (P : CorePoolCpiPremises kind s percProg dex mkt pool destTok mint vault tokProg amount)
    (wire : CpiInvokeSpec s u call percProg ix
      [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, mkt, pool, destTok, mint, vault, tokProg])
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hM : marshalCpiCalleeState (accKey s percProg) u.mem (call.inv u) = some cs) :
    let specs := cpiCalleeAccSpecs u.mem (call.inv u)
    let c0 := accPtr ACC_MEM_LO specs 0
    let c3 := accPtr ACC_MEM_LO specs 3
    let c4 := accPtr ACC_MEM_LO specs 4
    let c5 := accPtr ACC_MEM_LO specs 5
    cs.mem (AccountView.dataPtr c4 + 45) = 1 ∧
    cs.mem (AccountView.dataPtr c4 + 44) = cs.mem (AccountView.dataPtr c0 + DexOff.decimals) ∧
    cs.mem (AccountView.dataPtr c5 + 108) = 1 ∧
    cs.mem (AccountView.dataPtr c3 + 108) = 1 ∧
    readPubkey cs (AccountView.dataPtr c5) = accKey cs c4 ∧
    readPubkey cs (AccountView.dataPtr c3) = accKey cs c4 ∧
    cs.readU32 (AccountView.dataPtr c5 + 109) = 0 ∧
    cs.readU32 (AccountView.dataPtr c3 + 109) = 0 ∧
    readPubkey cs (AccountView.dataPtr c5 + 32) = accKey cs c5 ∧
    (cs.readU32 (AccountView.dataPtr c5 + 72) ≠ 1 ∨
      readPubkey cs (AccountView.dataPtr c5 + 76) ≠ accKey cs c5) ∧
    amount.toNat ≤ (cs.readU64 (AccountView.dataPtr c5 + SPL_TOKEN_AMOUNT_OFF)).toNat ∧
    (cs.readU64 (AccountView.dataPtr c3 + SPL_TOKEN_AMOUNT_OFF)).toNat + amount.toNat < 2 ^ 64 := by
  intro specs c0 c3 c4 c5
  have hWins : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], AccWindow a := fun a ha =>
    AccWindow.of_inAccMem88 (P.mems a ha)
  obtain ⟨_, _, _, _, hInfos⟩ := cpi7_resolve_positional wire hHi hWins P.nodup
  have hIAll : (call.inv u).infos[0]? = some (expectedCpiInfo s call.infosPtr dex) ∧
      (call.inv u).infos[1]? = some (expectedCpiInfo s (call.infosPtr + 56) mkt) ∧
      (call.inv u).infos[2]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56) pool) ∧
      (call.inv u).infos[3]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56) destTok) ∧
      (call.inv u).infos[4]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56 + 56) mint) ∧
      (call.inv u).infos[5]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56 + 56 + 56) vault) ∧
      (call.inv u).infos[6]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56 + 56 + 56 + 56) tokProg) := by
    rw [hInfos]
    exact expectedInfos_get
  obtain ⟨_, hKeys, _, _, _, _, _, _, _, _, _, _⟩ := cpi7_valid_slot_meta wire hHi hWins P.nodup hPriv hM
  have hDsz : DexOff.size.toNat = 136 := rfl
  have hDM : dex.dataPtr.toNat + 136 ≤ 2 ^ 64 := by
    have := (P.lens dex (by simp)).1
    have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    rw [P.dexLen] at this
    omega
  have hMV : vault.dataPtr.toNat + 165 ≤ 2 ^ 64 := by
    have := (P.lens vault (by simp)).1
    have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    rw [P.vaultSz] at this
    omega
  have hMMt : mint.dataPtr.toNat + 82 ≤ 2 ^ 64 := by
    have := (P.lens mint (by simp)).1
    have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    rw [P.mintSz] at this
    omega
  have hMD : destTok.dataPtr.toNat + 165 ≤ 2 ^ 64 := by
    have := (P.lens destTok (by simp)).1
    have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    rw [P.destSz] at this
    omega
  have hDexDec1 : DexOff.decimals.toNat + 1 ≤ 136 := by decide
  have hSplAmt : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ 165 := by decide
  have h45 : (45 : UInt64).toNat = 45 := rfl
  have h44 : (44 : UInt64).toNat = 44 := rfl
  have h108 : (108 : UInt64).toNat = 108 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl
  have h76 : (76 : UInt64).toNat = 76 := rfl
  have h109 : (109 : UInt64).toNat = 109 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h0 : (0 : UInt64).toNat = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (cpi7_data_byte wire hHi P.mems P.nodup hM 4 (by decide) rfl hIAll.2.2.2.2.1
      (by
          rw [P.mintSz]
          decide) (by omega)).trans P.mintInit
  · exact (cpi7_data_byte wire hHi P.mems P.nodup hM 4 (by decide) rfl hIAll.2.2.2.2.1
      (by
          rw [P.mintSz]
          decide) (by omega)).trans (P.mintDec.trans
      (cpi7_data_byte wire hHi P.mems P.nodup hM 0 (by decide) rfl hIAll.1
        (by
            rw [P.dexLen]
            decide) (by omega)).symm)
  · exact (cpi7_data_byte wire hHi P.mems P.nodup hM 5 (by decide) rfl hIAll.2.2.2.2.2.1
      (by
          rw [P.vaultSz]
          decide) (by omega)).trans P.vaultInit
  · exact (cpi7_data_byte wire hHi P.mems P.nodup hM 3 (by decide) rfl hIAll.2.2.2.1
      (by
          rw [P.destSz]
          decide) (by omega)).trans P.destInit
  · have hVM := cpi7_readPubkey_data wire hHi P.mems P.nodup hM 5 (by decide) rfl hIAll.2.2.2.2.2.1
      (off := 0) (by
          rw [P.vaultSz]
          decide) (by omega)
    rw [UInt64.add_zero, UInt64.add_zero] at hVM
    exact hVM.trans (P.vaultMint.trans hKeys.2.2.2.2.1.symm)
  · have hDMt := cpi7_readPubkey_data wire hHi P.mems P.nodup hM 3 (by decide) rfl hIAll.2.2.2.1
      (off := 0) (by
          rw [P.destSz]
          decide) (by omega)
    rw [UInt64.add_zero, UInt64.add_zero] at hDMt
    exact hDMt.trans (P.destMint.trans hKeys.2.2.2.2.1.symm)
  · exact (cpi7_readU32_data wire hHi P.mems P.nodup hM 5 (by decide) rfl hIAll.2.2.2.2.2.1
      (by
          rw [P.vaultSz]
          decide) (by omega)).trans P.vaultNN
  · exact (cpi7_readU32_data wire hHi P.mems P.nodup hM 3 (by decide) rfl hIAll.2.2.2.1
      (by
          rw [P.destSz]
          decide) (by omega)).trans P.destNN
  · exact (cpi7_readPubkey_data wire hHi P.mems P.nodup hM 5 (by decide) rfl hIAll.2.2.2.2.2.1
      (by
          rw [P.vaultSz]
          decide) (by omega)).trans (P.vaultAuth.trans hKeys.2.2.2.2.2.1.symm)
  · rw [cpi7_readU32_data wire hHi P.mems P.nodup hM 5 (by decide) rfl hIAll.2.2.2.2.2.1
      (by
          rw [P.vaultSz]
          decide) (by omega),
      cpi7_readPubkey_data wire hHi P.mems P.nodup hM 5 (by decide) rfl hIAll.2.2.2.2.2.1
      (by
          rw [P.vaultSz]
          decide) (by omega), hKeys.2.2.2.2.2.1]
    exact P.noDel
  · change amount.toNat ≤ (cs.readU64 (AccountView.dataPtr c5 + SPL_TOKEN_AMOUNT_OFF)).toNat
    rw [cpi7_readU64_data wire hHi P.mems P.nodup hM 5 (by decide) rfl hIAll.2.2.2.2.2.1
      (by
          rw [P.vaultSz]
          decide) (by omega)]
    exact P.debit
  · change (cs.readU64 (AccountView.dataPtr c3 + SPL_TOKEN_AMOUNT_OFF)).toNat + amount.toNat < 2 ^ 64
    rw [cpi7_readU64_data wire hHi P.mems P.nodup hM 3 (by decide) rfl hIAll.2.2.2.1
      (by
          rw [P.destSz]
          decide) (by omega)]
    exact P.credit

private theorem cpi7_pool_spl_facts {kind : UInt8} {s u : SvmState}
    {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {amount : UInt64} {cs : SvmState}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (P : CorePoolCpiPremises kind s percProg dex mkt pool destTok mint vault tokProg amount)
    (hInvTx : (call.inv u).txDataAllocated = s.txDataAllocated)
    (wire : CpiInvokeSpec s u call percProg ix
      [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, mkt, pool, destTok, mint, vault, tokProg])
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hM : marshalCpiCalleeState (accKey s percProg) u.mem (call.inv u) = some cs) :
    let specs := cpiCalleeAccSpecs u.mem (call.inv u)
    CoreSplFacts cs (accPtr ACC_MEM_LO specs 0) (accPtr ACC_MEM_LO specs 6)
      (accPtr ACC_MEM_LO specs 5) (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 3) amount := by
  intro specs
  have hWins : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], AccWindow a := fun a ha =>
    AccWindow.of_inAccMem88 (P.mems a ha)
  obtain ⟨hSLen, hIAll, hSlotSpan, hSlotStr, hDisjSlot, hStr88⟩ :=
    cpi7_slot_str_disj hHi hWins P.nodup hM wire
  obtain ⟨hND, hKeys, hOwns, hLens, _, _, _, _, _, hCW3, hCW5, hSlotCaller⟩ :=
    cpi7_valid_slot_meta wire hHi hWins P.nodup hPriv hM
  have hFields := marshalCpiCalleeState_fields hM
  let c0 := accPtr ACC_MEM_LO specs 0
  let c3 := accPtr ACC_MEM_LO specs 3
  let c4 := accPtr ACC_MEM_LO specs 4
  let c5 := accPtr ACC_MEM_LO specs 5
  let c6 := accPtr ACC_MEM_LO specs 6
  have hZero88 : ∀ (k : Nat) (hk : k < 7), (88 + (0 : UInt64).toNat) ≤ (specs[k]'(by
      rw [hSLen]
      exact hk)).stride.toNat :=
    fun k hk => hStr88 k hk
  have hS0 : 88 + DexOff.size.toNat ≤ (specs[0]'(by
      rw [hSLen]
      decide)).stride.toNat :=
    hSlotStr 0 (by decide) dex DexOff.size rfl P.dexLen
  have hS3 : 88 + (165 : UInt64).toNat ≤ (specs[3]'(by
      rw [hSLen]
      decide)).stride.toNat :=
    hSlotStr 3 (by decide) destTok 165 rfl P.destSz
  have hS4 : 88 + (82 : UInt64).toNat ≤ (specs[4]'(by
      rw [hSLen]
      decide)).stride.toNat :=
    hSlotStr 4 (by decide) mint 82 rfl P.mintSz
  have hS5 : 88 + (165 : UInt64).toNat ≤ (specs[5]'(by
      rw [hSLen]
      decide)).stride.toNat :=
    hSlotStr 5 (by decide) vault 165 rfl P.vaultSz
  have hSp0 : inAccMem c0 224 := hSlotSpan 0 (by decide) DexOff.size hS0
  have hSp3 : inAccMem c3 253 := hSlotSpan 3 (by decide) 165 hS3
  have hSp4 : inAccMem c4 170 := hSlotSpan 4 (by decide) 82 hS4
  have hSp5 : inAccMem c5 253 := hSlotSpan 5 (by decide) 165 hS5
  have hSp6 : inAccMem c6 88 := hSlotSpan 6 (by decide) 0 (hZero88 6 (by decide))
  have hDjBal : spansDisjoint (AccountView.dataPtr c5 + 64) 8 (AccountView.dataPtr c3 + 64) 8 := by
    have hV2 := hSp5.2
    have hD2 := hSp3.2
    have hVD := dataPtr_toNat_of_lt (a := c5) (by omega)
    have hDD := dataPtr_toNat_of_lt (a := c3) (by omega)
    have h64 : (64 : UInt64).toNat = 64 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hV64 : (AccountView.dataPtr c5 + 64).toNat = c5.toNat + 152 := by
      rw [u64_add_toNat_noWrap (by
          rw [hVD, h64]
          omega), hVD, h64]
    have hD64 : (AccountView.dataPtr c3 + 64).toNat = c3.toNat + 152 := by
      rw [u64_add_toNat_noWrap (by
          rw [hDD, h64]
          omega), hDD, h64]
    have hDj53 := hDisjSlot (by decide : 5 < 7) (by decide : 3 < 7) (by decide) hS5 hS3
    unfold spansDisjoint at hDj53 ⊢
    have h88_165 : (88 + (165 : UInt64)).toNat = 253 := rfl
    rw [h88_165] at hDj53
    rw [hV64, hD64, h8]
    dsimp only [c5, c3, specs] at hV64 hD64 hVD hDD hDj53
    dsimp only [c5, c3, specs]
    rcases hDj53 with hl | hr
    · left
      omega
    · right
      omega
  have hNodupS := P.nodup
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNodupS
  have hDsz : DexOff.size.toNat = 136 := rfl
  have hDM : dex.dataPtr.toNat + 136 ≤ 2 ^ 64 := by
    have := (P.lens dex (by simp)).1
    have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    rw [P.dexLen] at this
    omega
  have hDexQm32 : DexOff.quoteMint.toNat + 32 ≤ 136 := by decide
  have hDexVp32 : DexOff.vaultPda.toNat + 32 ≤ 136 := by decide
  have hDexDec1 : DexOff.decimals.toNat + 1 ≤ 136 := by decide
  have hDexVb1 : DexOff.vaultBump.toNat + 1 ≤ 136 := by decide
  have hSplAmt : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ 165 := by decide
  have hMV : vault.dataPtr.toNat + 165 ≤ 2 ^ 64 := by
    have := (P.lens vault (by simp)).1
    have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    rw [P.vaultSz] at this
    omega
  have hMMt : mint.dataPtr.toNat + 82 ≤ 2 ^ 64 := by
    have := (P.lens mint (by simp)).1
    have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    rw [P.mintSz] at this
    omega
  have hMD : destTok.dataPtr.toNat + 165 ≤ 2 ^ 64 := by
    have := (P.lens destTok (by simp)).1
    have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    rw [P.destSz] at this
    omega
  have hTkData := cpi7_pool_spl_token_data hHi P wire hPriv hM
  exact
    { handler := hFields.2.2.2.2.2
      budget := by
        rw [hFields.2.2.2.2.1, hInvTx]
        exact P.txAlloc
      directMode := by
        have : cs.linkedCalleeProgs = [] := by
          unfold marshalCpiCalleeState marshalCpiCalleeStateWith at hM
          split at hM
          · cases hM
            rfl
          · cases hM
        rw [this]
        decide
      callerLen := by
          rw [hFields.2.2.2.1]
          simp [pubkeyToBytes, u64ToLeBytes]
      dexSpan := hSp0, tokSpan := hSp6, vaultSpan := hSp5, mintSpan := hSp4, destSpan := hSp3
      disjDV := hDisjSlot (by decide) (by decide) (by decide) hS0 hS5
      disjDM := hDisjSlot (by decide) (by decide) (by decide) hS0 hS4
      disjDD := hDisjSlot (by decide) (by decide) (by decide) hS0 hS3
      disjDT := hDisjSlot (by decide) (by decide) (by decide) hS0 (hZero88 6 (by decide))
      disjVD := hDisjSlot (by decide) (by decide) (by decide) hS5 hS3
      disjVM := hDisjSlot (by decide) (by decide) (by decide) hS5 hS4
      disjDMt := hDisjSlot (by decide) (by decide) (by decide) hS3 hS4
      disjBal := hDjBal
      tokNonDup := (hND 6).1
      mintNonDup := (hND 4).1
      vaultNonDup := (hND 5).1
      tokKey := hKeys.2.2.2.2.2.2.trans P.tokId
      dexMint := (hKeys.2.2.2.2.1.trans P.dexMint).trans
        (cpi7_readPubkey_data wire hHi P.mems P.nodup hM 0 (by decide) rfl hIAll.1
          (by
              rw [P.dexLen]
              decide) (by omega)).symm
      dexVault := (hKeys.2.2.2.2.2.1.trans P.dexVault).trans
        (cpi7_readPubkey_data wire hHi P.mems P.nodup hM 0 (by decide) rfl hIAll.1
          (by
              rw [P.dexLen]
              decide) (by omega)).symm
      destNeVault := fun he => by
        rw [hKeys.2.2.2.1, hKeys.2.2.2.2.2.1] at he
        exact hNodupS.2.2.2.1.2.1 he
      mintNeDest := fun he => by
        rw [hKeys.2.2.2.2.1, hKeys.2.2.2.1] at he
        exact hNodupS.2.2.2.1.1 he.symm
      vaultNeMint := fun he => by
        rw [hKeys.2.2.2.2.2.1, hKeys.2.2.2.2.1] at he
        exact hNodupS.2.2.2.2.1.1 he.symm
      vaultOwn := hOwns.2.2.2.2.trans P.vaultOwn
      mintOwn := hOwns.2.2.2.1.trans P.mintOwn
      destOwn := hOwns.2.2.1.trans P.destOwn
      vaultSz := hLens.2.2.2.2.trans P.vaultSz
      mintSz := hLens.2.2.2.1.trans P.mintSz
      destSz := hLens.2.2.1.trans P.destSz
      vaultWritable := hCW5
      destWritable := hCW3
      mintInit := hTkData.1
      mintDec := hTkData.2.1
      vaultInit := hTkData.2.2.1
      destInit := hTkData.2.2.2.1
      vaultMint := hTkData.2.2.2.2.1
      destMint := hTkData.2.2.2.2.2.1
      vaultNN := hTkData.2.2.2.2.2.2.1
      destNN := hTkData.2.2.2.2.2.2.2.1
      vaultAuth := hTkData.2.2.2.2.2.2.2.2.1
      noDel := hTkData.2.2.2.2.2.2.2.2.2.1
      debit := hTkData.2.2.2.2.2.2.2.2.2.2.1
      credit := hTkData.2.2.2.2.2.2.2.2.2.2.2
      slots := fun a ha => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · exact hSlotCaller ⟨5, by decide⟩
        · exact hSlotCaller ⟨4, by decide⟩
        · exact hSlotCaller ⟨3, by decide⟩
      pda := by
        rw [hFields.2.2.2.1, hKeys.1, hKeys.2.2.2.2.2.1,
          cpi7_data_byte wire hHi P.mems P.nodup hM 0 (by decide) rfl hIAll.1
            (by
                rw [P.dexLen]
                decide) (by omega)]
        exact P.pda
      offCurve := by
        rw [hKeys.2.2.2.2.2.1]
        exact P.offCurve }

private theorem cpi7_pool_dispatch {kind : UInt8} {s u : SvmState}
    {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {amount : UInt64} {cs : SvmState}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (P : CorePoolCpiPremises kind s percProg dex mkt pool destTok mint vault tokProg amount)
    (hIxLen : ix.len = 9)
    (wire : CpiInvokeSpec s u call percProg ix
      [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, mkt, pool, destTok, mint, vault, tokProg])
    (hBytes : memReadBytes u.mem (call.inv u).dataPtr 9 = [poolWithdrawOp kind] ++ u64ToLeBytes amount)
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hM : marshalCpiCalleeState (accKey s percProg) u.mem (call.inv u) = some cs)
    (hSpl : CoreSplFacts cs
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 6)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 5)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 4)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 3) amount) :
    ∃ cs', Core.dispatch ACC_MEM_LO cs = .ok () cs' ∧
      (cs.cpiBaselineMem.isSome = true → cs'.cpiBaselineMem = some cs'.mem) ∧
      (∀ k, k < 7 →
        let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k
        cs'.readU64 (slot + ABI.accLamportsOffset) = cs.readU64 (slot + ABI.accLamportsOffset) ∧
        cs'.readU64 (slot + ABI.accDataLenOffset) = cs.readU64 (slot + ABI.accDataLenOffset) ∧
        (∀ m : Nat, m < 32 → cs'.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m) =
          cs.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m))) := by
  let inv := call.inv u
  let specs := cpiCalleeAccSpecs u.mem inv
  let c0 := accPtr ACC_MEM_LO specs 0
  let c1 := accPtr ACC_MEM_LO specs 1
  let c2 := accPtr ACC_MEM_LO specs 2
  let c3 := accPtr ACC_MEM_LO specs 3
  let c4 := accPtr ACC_MEM_LO specs 4
  let c5 := accPtr ACC_MEM_LO specs 5
  let c6 := accPtr ACC_MEM_LO specs 6
  have hWins : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], AccWindow a := fun a ha =>
    AccWindow.of_inAccMem88 (P.mems a ha)
  have hv := marshalCpiCalleeState_valid_input hM
  obtain ⟨hSLen, hIAll, hSlotSpan, hSlotStr, hDisjSlot, hStr88⟩ :=
    cpi7_slot_str_disj hHi hWins P.nodup hM wire
  obtain ⟨hND, hKeys, hOwns, hLens, hW0, hW1, hW3, hW5, hSg2, _, _, _⟩ :=
    cpi7_valid_slot_meta wire hHi hWins P.nodup hPriv hM
  obtain ⟨hPix, hUnp, _⟩ := valid7_parse_and_unpack hv hSLen (fun k => (hND k).2)
  have hInvLen : (call.inv u).dataLen = 9 := wire.dataLen.trans hIxLen
  rw [hInvLen] at hPix hUnp
  obtain ⟨hOp, hAmt⟩ := cpi7_ix_read wire (by rw [wire.dataLen, hIxLen]) hBytes hM
  have hFields := marshalCpiCalleeState_fields hM
  have hDM : dex.dataPtr.toNat + 136 ≤ 2 ^ 64 := by
    have := (P.lens dex (by simp)).1
    have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    have hDsz : DexOff.size.toNat = 136 := rfl
    rw [P.dexLen] at this
    omega
  have hMM : mkt.dataPtr.toNat + 464 ≤ 2 ^ 64 := by
    have := (P.lens mkt (by simp)).1
    have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    have hMsz : MktOff.size.toNat = 464 := rfl
    rw [P.mktLen] at this
    omega
  have hDexMag4 : DexOff.magic.toNat + 4 ≤ 136 := by decide
  have hDexQm32 : DexOff.quoteMint.toNat + 32 ≤ 136 := by decide
  have hDexVp32 : DexOff.vaultPda.toNat + 32 ≤ 136 := by decide
  have hDexVb8 : DexOff.vaultBalance.toNat + 8 ≤ 136 := by decide
  have hMktMag4 : MktOff.magic.toNat + 4 ≤ 464 := by decide
  have hMktDx32 : MktOff.dex.toNat + 32 ≤ 464 := by decide
  have hPidEq : readPubkey cs (afterAccsPtr ACC_MEM_LO specs + 8 + 9) = accKey s percProg := by
    have h := marshalCpiCalleeState_progId hM
    rwa [wire.dataLen, hIxLen] at h
  have hS0 : 88 + DexOff.size.toNat ≤ (specs[0]'(by
      rw [hSLen]
      decide)).stride.toNat :=
    hSlotStr 0 (by decide) dex DexOff.size rfl P.dexLen
  have hS1 : 88 + MktOff.size.toNat ≤ (specs[1]'(by
      rw [hSLen]
      decide)).stride.toNat :=
    hSlotStr 1 (by decide) mkt MktOff.size rfl P.mktLen
  have hS3 : 88 + (165 : UInt64).toNat ≤ (specs[3]'(by
      rw [hSLen]
      decide)).stride.toNat :=
    hSlotStr 3 (by decide) destTok 165 rfl P.destSz
  have hS4 : 88 + (82 : UInt64).toNat ≤ (specs[4]'(by
      rw [hSLen]
      decide)).stride.toNat :=
    hSlotStr 4 (by decide) mint 82 rfl P.mintSz
  have hS5 : 88 + (165 : UInt64).toNat ≤ (specs[5]'(by
      rw [hSLen]
      decide)).stride.toNat :=
    hSlotStr 5 (by decide) vault 165 rfl P.vaultSz
  have hZero88 : ∀ (k : Nat) (hk : k < 7), (88 + (0 : UInt64).toNat) ≤ (specs[k]'(by
      rw [hSLen]
      exact hk)).stride.toNat :=
    fun k hk => hStr88 k hk
  have hSp1 : inAccMem c1 (88 + MktOff.size.toNat) := hSlotSpan 1 (by decide) MktOff.size hS1
  have hBaseOk : CoreBaselineOk cs c0 c1 MktOff.size :=
    cpi7_baseline_ok wire hHi hWins P.nodup hPriv hM P.dexOwn P.mktOwn P.dexLen P.mktLen (by decide)
  have hMkHyps : ∀ {mAuthOff mCashOff dTotOff : UInt64},
      mAuthOff = poolAuthOff kind → mCashOff = poolCashOff kind →
      dTotOff = (if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer) →
      CorePoolWithdrawHyps cs ACC_MEM_LO c0 c1 c2 c3 c4 c5 c6
        ⟨afterAccsPtr ACC_MEM_LO specs + 8, 9⟩ (afterAccsPtr ACC_MEM_LO specs + 8 + 9)
        mAuthOff mCashOff dTotOff amount := by
    intro mAuthOff mCashOff dTotOff hAO hCO hTO
    subst hAO hCO hTO
    have hAFit : (poolAuthOff kind).toNat + 32 ≤ MktOff.size.toNat := by
      unfold poolAuthOff
      split
      · decide
      · decide
    have hCFit : (poolCashOff kind).toNat + 8 ≤ MktOff.size.toNat := by
      unfold poolCashOff
      split
      · decide
      · decide
    have hTFit : (if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer).toNat + 8 ≤ DexOff.size.toNat := by
      split
      · decide
      · decide
    have hDsz : DexOff.size.toNat = 136 := rfl
    have hMsz : MktOff.size.toNat = 464 := rfl
    exact
      { spl := hSpl
        unpack := hUnp
        mktSpan := hSp1
        disjDM := hDisjSlot (by decide) (by decide) (by decide) hS0 hS1
        disjMV := hDisjSlot (by decide) (by decide) (by decide) hS1 hS5
        disjMM := hDisjSlot (by decide) (by decide) (by decide) hS1 hS4
        disjMD := hDisjSlot (by decide) (by decide) (by decide) hS1 hS3
        disjMT := hDisjSlot (by decide) (by decide) (by decide) hS1 (hZero88 6 (by decide))
        ixLen := UInt64.le_refl 9
        amtLoad := hAmt
        amtPos := P.amtPos
        authSig := hSg2
        dexWr := hW0
        mktWr := hW1
        destWr := hW3
        vaultWr := hW5
        dexOwn := (hOwns.1.trans P.dexOwn).trans hPidEq.symm
        dexLen := hLens.1.trans P.dexLen
        dexMagic := (cpi7_readU32_data wire hHi P.mems P.nodup hM 0 (by decide) rfl hIAll.1
          (by
              rw [P.dexLen]
              decide) (by omega)).trans P.dexMagic
        mktOwn := (hOwns.2.1.trans P.mktOwn).trans hPidEq.symm
        mktLen := hLens.2.1.trans P.mktLen
        mktMagic := (cpi7_readU32_data wire hHi P.mems P.nodup hM 1 (by decide) rfl hIAll.2.1
          (by
              rw [P.mktLen]
              decide) (by omega)).trans P.mktMagic
        mktDex := (hKeys.1.trans P.mktDex).trans
          (cpi7_readPubkey_data wire hHi P.mems P.nodup hM 1 (by decide) rfl hIAll.2.1
            (by
                rw [P.mktLen]
                decide) (by omega)).symm
        authNZ := by
          rw [cpi7_readPubkey_data wire hHi P.mems P.nodup hM 1 (by decide) rfl hIAll.2.1
            (by
                rw [P.mktLen]
                omega) (by omega)]
          exact P.authNZ
        authEq := (hKeys.2.2.1.trans P.authEq).trans
          (cpi7_readPubkey_data wire hHi P.mems P.nodup hM 1 (by decide) rfl hIAll.2.1
            (by
                rw [P.mktLen]
                omega) (by omega)).symm
        tokND := (hND 6).1, mintND := (hND 4).1, vaultND := (hND 5).1
        tokId := hKeys.2.2.2.2.2.2.trans P.tokId
        dexMint := (hKeys.2.2.2.2.1.trans P.dexMint).trans
          (cpi7_readPubkey_data wire hHi P.mems P.nodup hM 0 (by decide) rfl hIAll.1
            (by
                rw [P.dexLen]
                decide) (by omega)).symm
        dexVault := (hKeys.2.2.2.2.2.1.trans P.dexVault).trans
          (cpi7_readPubkey_data wire hHi P.mems P.nodup hM 0 (by decide) rfl hIAll.1
            (by
                rw [P.dexLen]
                decide) (by omega)).symm
        destNeVault := hSpl.destNeVault
        cashGe := by
          rw [cpi7_readU64_data wire hHi P.mems P.nodup hM 1 (by decide) rfl hIAll.2.1
            (by
                rw [P.mktLen]
                omega) (by omega)]
          exact P.cashGe
        totGe := by
          rw [cpi7_readU64_data wire hHi P.mems P.nodup hM 0 (by decide) rfl hIAll.1
            (by
                rw [P.dexLen]
                omega) (by omega)]
          exact P.totGe
        vBalGe := by
          rw [cpi7_readU64_data wire hHi P.mems P.nodup hM 0 (by decide) rfl hIAll.1
            (by
                rw [P.dexLen]
                decide) (by omega)]
          exact P.vBalGe
        room := ⟨by
            rw [hFields.2.2.1]
            decide, by
            rw [hFields.2.2.1]
            exact Nat.le_refl _⟩
        baseOk := hBaseOk }
  by_cases hk0 : kind = 0
  · subst hk0
    have hW0 : poolAuthOff 0 = MktOff.insuranceAuth := rfl
    have hC0 : poolCashOff 0 = MktOff.insurance := rfl
    have hOp0 : cs.readU8 (afterAccsPtr ACC_MEM_LO specs + 8) = IxOp.withdrawInsurance := hOp
    obtain ⟨cs', hRun, _, _, _, _, _, hFr, hBs⟩ :=
      core_dispatch_withdrawInsurance hPix hOp0 (hMkHyps hW0 hC0 rfl)
    exact ⟨cs', hRun, hBs, cpi7_pool_hdr_keep hM hSLen hStr88
      (fun {_ _} hi hj hne {_ _} hLI hLJ => hDisjSlot hi hj hne hLI hLJ)
      hS0 hS1 hS3 hS5 (by decide) (by decide) (by decide) (by decide) hFr⟩
  · have hKB : (kind == 0) = false := beq_false_of_ne hk0
    have hOpB : poolWithdrawOp kind = IxOp.withdrawBuffer := by
      unfold poolWithdrawOp
      simp [hKB]
    have hA1 : poolAuthOff kind = MktOff.bufferAuth := by
      unfold poolAuthOff
      simp [hKB]
    have hC1 : poolCashOff kind = MktOff.buffer := by
      unfold poolCashOff
      simp [hKB]
    have hT1 : (if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer) = DexOff.totalBuffer := by
      simp [hKB]
    have hOp2 : cs.readU8 (afterAccsPtr ACC_MEM_LO specs + 8) = IxOp.withdrawBuffer := hOp.trans hOpB
    obtain ⟨cs', hRun, _, _, _, _, _, hFr, hBs⟩ :=
      core_dispatch_withdrawBuffer hPix hOp2 (hMkHyps hA1.symm hC1.symm hT1.symm)
    exact ⟨cs', hRun, hBs, cpi7_pool_hdr_keep hM hSLen hStr88
      (fun {_ _} hi hj hne {_ _} hLI hLJ => hDisjSlot hi hj hne hLI hLJ)
      hS0 hS1 hS3 hS5 (by decide) (by decide) (by decide) (by decide) hFr⟩

private theorem core_discharges_CalleeOk_gen {kind : UInt8} {s u : SvmState}
    {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {amount : UInt64}
    {fallback : VerifyCpiHandler}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hProgMem : inAccMem percProg 88)
    (hHandler : s.cpiHandler = calleeLinkedProgramCpiHandler (accKey s percProg) Core.dispatch fallback)
    (P : CorePoolCpiPremises kind s percProg dex mkt pool destTok mint vault tokProg amount)
    (hInvTx : (call.inv u).txDataAllocated = s.txDataAllocated)
    (hIxLen : ix.len = 9)
    (wire : CpiInvokeSpec s u call percProg ix
      [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, mkt, pool, destTok, mint, vault, tokProg])
    (hBytes : memReadBytes u.mem (call.inv u).dataPtr 9 = [poolWithdrawOp kind] ++ u64ToLeBytes amount)
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true) :
    ∃ prop, cpiDataLensValid u.mem prop (call.inv u) (call.inv u).infos = true ∧
      s.cpiHandler u.mem (call.inv u) = (0, prop) ∧
      (cpiModeOf u (call.inv u) == .committed → cpiCommittedWritebackOk u.mem prop (call.inv u) = true) ∧
      s.txDataAllocated ≤ s.txDataAllocated + cpiTotalDataIncrease u.mem prop (call.inv u) (call.inv u).infos ∧
      s.txDataAllocated + cpiTotalDataIncrease u.mem prop (call.inv u) (call.inv u).infos ≤ MAX_TX_DATA_ALLOC := by
  have hWins : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], AccWindow a := fun a ha =>
    AccWindow.of_inAccMem88 (P.mems a ha)
  have hLenMax : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN := fun a ha => (P.lens a ha).2
  obtain ⟨cs, hM⟩ := cpi7_marshal_some wire hHi hWins P.nodup hLenMax hIxLen (accKey s percProg)
  have hSpl := cpi7_pool_spl_facts hHi P hInvTx wire hPriv hM
  obtain ⟨cs', hDisp, hBs, hUnch⟩ := cpi7_pool_dispatch hHi P hIxLen wire hBytes hPriv hM hSpl
  exact cpi7_agave_commit_tail hHi hProgMem hHandler P.txAlloc P.mems P.nodup P.lens P.slotsDisj wire
    hPriv hM hDisp hBs hUnch

/-- **Direct Discharge (`CalleeOk`, #82-A)**: compiled `Percolator.Core.dispatch` linked via
    `calleeLinkedProgramCpiHandler` satisfies `TypedInsWithdrawExists.CalleeOk` constructively! -/
theorem core_discharges_CalleeOk {kind : UInt8} {s : SvmState}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {amount : UInt64}
    {fallback : VerifyCpiHandler}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hProgMem : inAccMem percProg 88)
    (hHandler : s.cpiHandler = calleeLinkedProgramCpiHandler (accKey s percProg) Core.dispatch fallback)
    (P : CorePoolCpiPremises kind s percProg dex mkt pool destTok mint vault tokProg amount) :
    CalleeOk s percProg dex mkt pool destTok mint vault tokProg (poolWithdrawOp kind) amount := by
  intro u hTx wire hBytes _ hPriv
  exact core_discharges_CalleeOk_gen hHi hProgMem hHandler P hTx rfl wire hBytes hPriv

/-- SPL token identity and geometric premises for `PayContract` (#82-A). -/
structure CorePoolPayGeom (kind : UInt8) (P : SvmState)
    (dex mkt pool destTok mint vault tokProg : AccountView) : Prop where
  tokId : accKey P tokProg = splTokenProgId
  mems : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], inAccMem a 88
  nodup : ([dex, mkt, pool, destTok, mint, vault, tokProg].map (accKey P)).Nodup
  lens : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
    a.dataPtr.toNat + (P.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
    P.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN
  slotsDisj : ([dex, mkt, pool, destTok, mint, vault, tokProg]).Pairwise fun a b =>
    a.toNat + 88 + (P.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
    b.toNat + 88 + (P.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat
  vFit : 165 ≤ (P.readU64 (vault + ABI.accDataLenOffset)).toNat
  dFit : 165 ≤ (P.readU64 (destTok + ABI.accDataLenOffset)).toNat
  mFit : (poolCashOff kind).toNat + 8 ≤ (P.readU64 (mkt + ABI.accDataLenOffset)).toNat

private theorem core_pubkeyIsZero_pure {p : Ptr} {b : Bool} {s t : SvmState}
    (h : Core.Kernels.pubkeyIsZero p s = .ok b t) : t = s := by
  unfold Core.Kernels.pubkeyIsZero at h
  simp only [bind_ok_iff, loadU64_ok_iff, pure_ok_iff] at h
  rcases h with ⟨_, _, ⟨_, rfl⟩, _, _, ⟨_, rfl⟩, _, _, ⟨_, rfl⟩, _, _, ⟨_, rfl⟩, _, rfl⟩
  rfl

private theorem core_checkDexVaultAndMint_pure {dData : Ptr} {mint vaultPda tokProg : AccountView}
    {s t : SvmState}
    (h : Core.Kernels.checkDexVaultAndMint dData mint vaultPda tokProg s = .ok () t) :
    (accKey s tokProg = splTokenProgId ∨ accKey s tokProg = splToken2022ProgId) ∧ t = s := by
  unfold Core.Kernels.checkDexVaultAndMint at h
  obtain ⟨⟨⟩, s1, h1, h2⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, rfl⟩ := (AccountView.requireNonDup_ok_iff ..).mp h1
  obtain ⟨⟨⟩, s2, h3, h4⟩ := (bind_ok_iff ..).mp h2
  obtain ⟨_, rfl⟩ := (AccountView.requireNonDup_ok_iff ..).mp h3
  obtain ⟨⟨⟩, s3, h5, h6⟩ := (bind_ok_iff ..).mp h4
  obtain ⟨_, rfl⟩ := (AccountView.requireNonDup_ok_iff ..).mp h5
  obtain ⟨⟨⟩, s4, h7, h8⟩ := (bind_ok_iff ..).mp h6
  obtain ⟨hTok, rfl⟩ := (TypedVaultSpecs.kernel_checkToken_iff ..).mp h7
  obtain ⟨⟨⟩, s5, h9, h10⟩ := (bind_ok_iff ..).mp h8
  obtain ⟨_, rfl⟩ := (requireKeyEq_ok_iff ..).mp h9
  obtain ⟨⟨⟩, s6, h11, h12⟩ := (bind_ok_iff ..).mp h10
  obtain ⟨_, rfl⟩ := (requireKeyEq_ok_iff ..).mp h11
  obtain ⟨⟨⟩, s7, h13, h14⟩ := (bind_ok_iff ..).mp h12
  obtain ⟨_, rfl⟩ := (requireKeyEq_ok_iff ..).mp h13
  obtain ⟨_, rfl⟩ := (requireKeyEq_ok_iff ..).mp h14
  exact ⟨hTok, rfl⟩

private theorem core_pool_peel {cs cs' : SvmState}
    {c0 c1 c2 c3 c4 c5 c6 : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    {mAuthOff mCashOff dTotOff payout err1 err2 err3 : UInt64}
    (hTokId : accKey cs c6 = splTokenProgId)
    (hUnp : VaultOps.VaultTransferAccs.unpack ACC_MEM_LO cs = .ok (c0, c1, c2, c3, c4, c5, c6, ix, pid) cs)
    (hAmt : cs.readU64 (ix.ptr + 1) = payout)
    (hBody :
      (do
        let (dex, mkt, pAuth, destTok, mint, vaultPda, tokProg, ix, progId) ←
          VaultOps.VaultTransferAccs.unpack ACC_MEM_LO
        SolanaM.require (ix.len >= 9) Err.invalidInstructionData
        LeanSVM.AccountView.requireSigner pAuth
        LeanSVM.AccountView.requireWritable dex
        LeanSVM.AccountView.requireWritable mkt
        LeanSVM.AccountView.requireWritable destTok
        LeanSVM.AccountView.requireWritable vaultPda
        LeanSVM.Verify.checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
        LeanSVM.Verify.checkOwnedMagic mkt progId Market.size MAGIC_MARKET PErr.invalidMagic
        let dData := AccountView.dataPtr dex
        let mData := AccountView.dataPtr mkt
        LeanSVM.requireKeyEq (AccountView.keyPtr dex) (Market.ptr_dex mData) PErr.dexMismatch
        SolanaM.require (!(← Core.Kernels.pubkeyIsZero (mData + mAuthOff))) PErr.unauthorized
        LeanSVM.requireKeyEq (AccountView.keyPtr pAuth) (mData + mAuthOff) PErr.unauthorized
        Core.Kernels.checkDexVaultAndMint dData mint vaultPda tokProg
        LeanSVM.requireKeyNe (AccountView.keyPtr destTok) (AccountView.keyPtr vaultPda) PErr.aliasedAccounts
        let amt ← loadU64 ix.ptr 1
        SolanaM.require (amt > 0) PErr.invalidParams
        let avail ← loadU64 mData mCashOff
        SolanaM.require (amt <= avail) PErr.insufficientFunds
        let _ ← LeanSVM.subU64At mData mCashOff amt err1
        let _ ← LeanSVM.subU64At dData dTotOff amt err2
        let _ ← LeanSVM.subU64At dData DexOff.vaultBalance amt err3
        let dec ← loadU8 dData DexOff.decimals
        let bump ← loadU8 dData DexOff.vaultBump
        CPI.tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda amt dec
          TAG_DEX_VAULT (AccountView.keyPtr dex) bump) cs = .ok () cs') :
    ∃ cs3 : SvmState,
      cs3 = ((cs.writeU64 (AccountView.dataPtr c1 + mCashOff)
          (cs.readU64 (AccountView.dataPtr c1 + mCashOff) - payout)).writeU64
          (AccountView.dataPtr c0 + dTotOff)
          ((cs.writeU64 (AccountView.dataPtr c1 + mCashOff)
            (cs.readU64 (AccountView.dataPtr c1 + mCashOff) - payout)).readU64
            (AccountView.dataPtr c0 + dTotOff) - payout)).writeU64
          (AccountView.dataPtr c0 + DexOff.vaultBalance)
          (((cs.writeU64 (AccountView.dataPtr c1 + mCashOff)
            (cs.readU64 (AccountView.dataPtr c1 + mCashOff) - payout)).writeU64
            (AccountView.dataPtr c0 + dTotOff)
            ((cs.writeU64 (AccountView.dataPtr c1 + mCashOff)
              (cs.readU64 (AccountView.dataPtr c1 + mCashOff) - payout)).readU64
              (AccountView.dataPtr c0 + dTotOff) - payout)).readU64
            (AccountView.dataPtr c0 + DexOff.vaultBalance) - payout) ∧
      CPI.tokenTransferCheckedSigned c6 c5 c4 c3 c5 payout
        (cs3.mem (AccountView.dataPtr c0 + DexOff.decimals))
        TAG_DEX_VAULT (AccountView.keyPtr c0)
        (cs3.mem (AccountView.dataPtr c0 + DexOff.vaultBump)) cs3 = .ok () cs' ∧
      accKey cs c5 ≠ accKey cs c3 ∧ accKey cs c6 = splTokenProgId ∧
      cs.readU64 (c0 + ABI.accDataLenOffset) = DexOff.size ∧
      cs.readU64 (c1 + ABI.accDataLenOffset) = MktOff.size := by
  obtain ⟨⟨dex, mkt, pAuth, destTok, mint, vaultPda, tokProg, ix', progId⟩, s1, hU, hR0⟩ :=
    (bind_ok_iff ..).mp hBody
  rw [hUnp] at hU
  cases hU
  dsimp only at hR0
  obtain ⟨⟨⟩, s2, hReq1, hR1⟩ := (bind_ok_iff ..).mp hR0
  obtain ⟨_, rfl⟩ := (require_ok_iff ..).mp hReq1
  obtain ⟨⟨⟩, s3, hSig, hR2⟩ := (bind_ok_iff ..).mp hR1
  obtain ⟨_, rfl⟩ := (requireSigner_ok_iff ..).mp hSig
  obtain ⟨⟨⟩, s4, hW0, hR3⟩ := (bind_ok_iff ..).mp hR2
  obtain ⟨_, rfl⟩ := (requireWritable_ok_iff ..).mp hW0
  obtain ⟨⟨⟩, s5, hW1, hR4⟩ := (bind_ok_iff ..).mp hR3
  obtain ⟨_, rfl⟩ := (requireWritable_ok_iff ..).mp hW1
  obtain ⟨⟨⟩, s6, hW3, hR5⟩ := (bind_ok_iff ..).mp hR4
  obtain ⟨_, rfl⟩ := (requireWritable_ok_iff ..).mp hW3
  obtain ⟨⟨⟩, s7, hW5, hR6⟩ := (bind_ok_iff ..).mp hR5
  obtain ⟨_, rfl⟩ := (requireWritable_ok_iff ..).mp hW5
  obtain ⟨⟨_, hDexLen, _⟩, hR7⟩ := PeelFrameAuto.bind_checkOwnedMagic_ok hR6
  obtain ⟨⟨_, hMktLen, _⟩, hR8⟩ := PeelFrameAuto.bind_checkOwnedMagic_ok hR7
  obtain ⟨⟨⟩, s8, hKD, hR9⟩ := (bind_ok_iff ..).mp hR8
  obtain ⟨_, rfl⟩ := (requireKeyEq_ok_iff ..).mp hKD
  obtain ⟨bZ, s9, hZ, hR10⟩ := (bind_ok_iff ..).mp hR9
  obtain rfl := core_pubkeyIsZero_pure hZ
  obtain ⟨⟨⟩, s10, hReqZ, hR11⟩ := (bind_ok_iff ..).mp hR10
  obtain ⟨_, rfl⟩ := (require_ok_iff ..).mp hReqZ
  obtain ⟨⟨⟩, s11, hKA, hR12⟩ := (bind_ok_iff ..).mp hR11
  obtain ⟨_, rfl⟩ := (requireKeyEq_ok_iff ..).mp hKA
  obtain ⟨⟨⟩, s12, hVM, hR13⟩ := (bind_ok_iff ..).mp hR12
  obtain ⟨_, rfl⟩ := core_checkDexVaultAndMint_pure hVM
  obtain ⟨⟨⟩, s13, hNe, hR14⟩ := (bind_ok_iff ..).mp hR13
  obtain ⟨hDstNeV, rfl⟩ := (requireKeyNe_ok_iff ..).mp hNe
  obtain ⟨amt, s14, hLdA, hR15⟩ := (bind_ok_iff ..).mp hR14
  obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff ..).mp hLdA
  obtain ⟨⟨⟩, s15, hReqA, hR16⟩ := (bind_ok_iff ..).mp hR15
  obtain ⟨_, rfl⟩ := (require_ok_iff ..).mp hReqA
  obtain ⟨avail, s16, hLdAv, hR17⟩ := (bind_ok_iff ..).mp hR16
  obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff ..).mp hLdAv
  obtain ⟨⟨⟩, s17, hReqAv, hR18⟩ := (bind_ok_iff ..).mp hR17
  obtain ⟨_, rfl⟩ := (require_ok_iff ..).mp hReqAv
  obtain ⟨r1, cs1, hSub1, hR19⟩ := (bind_ok_iff ..).mp hR18
  obtain ⟨_, rfl, _, rfl⟩ := (subU64At_ok_iff ..).mp hSub1
  obtain ⟨r2, cs2, hSub2, hR20⟩ := (bind_ok_iff ..).mp hR19
  obtain ⟨_, rfl, _, rfl⟩ := (subU64At_ok_iff ..).mp hSub2
  obtain ⟨r3, cs3, hSub3, hR21⟩ := (bind_ok_iff ..).mp hR20
  obtain ⟨_, rfl, _, rfl⟩ := (subU64At_ok_iff ..).mp hSub3
  obtain ⟨dec, s18, hLdDec, hR22⟩ := (bind_ok_iff ..).mp hR21
  obtain ⟨rfl, rfl⟩ := (loadU8_ok_iff ..).mp hLdDec
  obtain ⟨bump, s19, hLdBmp, hSpl⟩ := (bind_ok_iff ..).mp hR22
  obtain ⟨rfl, rfl⟩ := (loadU8_ok_iff ..).mp hLdBmp
  rw [hAmt] at hSpl
  exact ⟨_, rfl, hSpl, hDstNeV.symm, hTokId, hDexLen, hMktLen⟩

private theorem cpi7_pool_pay_readback {kind : UInt8} {P u : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView}
    {payout : UInt64} {cs cs' : SvmState} {calleeId : Pubkey}
    (hHi : P.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (G : CorePoolPayGeom kind P dex mkt pool destTok mint vault tokProg)
    (wire : CpiInvokeSpec P u call percProg ix
      [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, mkt, pool, destTok, mint, vault, tokProg])
    (hM : marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs)
    (hResOk : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hVaultPay : splBalance cs' (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 5) =
      splBalance cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 5) - payout)
    (hDestPay : splBalance cs' (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 3) =
      splBalance cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 3) + payout)
    (hCashPay : cs'.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1) +
        poolCashOff kind) =
      cs.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1) +
        poolCashOff kind) - payout) :
    memReadU64 (commitCpiCalleeWritable u.mem (call.inv u) cs') (AccountView.dataPtr vault + SPL_TOKEN_AMOUNT_OFF) =
      memReadU64 u.mem (AccountView.dataPtr vault + SPL_TOKEN_AMOUNT_OFF) - payout ∧
    memReadU64 (commitCpiCalleeWritable u.mem (call.inv u) cs') (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF) =
      memReadU64 u.mem (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF) + payout ∧
    memReadU64 (commitCpiCalleeWritable u.mem (call.inv u) cs') (AccountView.dataPtr mkt + poolCashOff kind) =
      memReadU64 u.mem (AccountView.dataPtr mkt + poolCashOff kind) - payout := by
  have hWins : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], AccWindow a := fun a ha =>
    AccWindow.of_inAccMem88 (G.mems a ha)
  have hv := marshalCpiCalleeState_valid_input hM
  obtain ⟨hRes, hLenI, hSpecs, hNdI, hInfos⟩ := cpi7_resolve_positional wire hHi hWins G.nodup
  have hSLen : (cpiCalleeAccSpecs u.mem (call.inv u)).length = 7 := by
    rw [cpiCalleeAccSpecs_length hRes, hLenI]
  have hFields := marshalCpiCalleeState_fields hM
  have hBnd := hFields.1
  simp only [CpiCalleeMarshalBounds, hRes] at hBnd
  let specs := cpiCalleeAccSpecs u.mem (call.inv u)
  have hInfoMax : ∀ info ∈ (call.inv u).infos, info.dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
    intro info hMem
    rw [hInfos] at hMem
    simp only [expectedCpiInfosList, List.mem_cons, List.mem_nil_iff, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (G.lens dex (by simp)).2
    · exact (G.lens mkt (by simp)).2
    · exact (G.lens pool (by simp)).2
    · exact (G.lens destTok (by simp)).2
    · exact (G.lens mint (by simp)).2
    · exact (G.lens vault (by simp)).2
    · exact (G.lens tokProg (by simp)).2
  obtain ⟨hTotLe, _⟩ := totalAccsBytes_map_le (mem := u.mem) (inv := call.inv u) (call.inv u).infos hInfoMax
  have hTotBytesLe : totalAccsBytes specs ≤ 7 * 10_496_104 := by
    change totalAccsBytes (cpiCalleeAccSpecs u.mem (call.inv u)) ≤ 7 * 10_496_104
    rw [hSpecs, ← hLenI]
    exact hTotLe
  have hAccLoNat : ACC_MEM_LO.toNat = 0x4_0000_0000 := rfl
  have hIAll : (call.inv u).infos[0]? = some (expectedCpiInfo P call.infosPtr dex) ∧
      (call.inv u).infos[1]? = some (expectedCpiInfo P (call.infosPtr + 56) mkt) ∧
      (call.inv u).infos[2]? = some (expectedCpiInfo P (call.infosPtr + 56 + 56) pool) ∧
      (call.inv u).infos[3]? = some (expectedCpiInfo P (call.infosPtr + 56 + 56 + 56) destTok) ∧
      (call.inv u).infos[4]? = some (expectedCpiInfo P (call.infosPtr + 56 + 56 + 56 + 56) mint) ∧
      (call.inv u).infos[5]? = some (expectedCpiInfo P (call.infosPtr + 56 + 56 + 56 + 56 + 56) vault) ∧
      (call.inv u).infos[6]? = some (expectedCpiInfo P (call.infosPtr + 56 + 56 + 56 + 56 + 56 + 56) tokProg) := by
    rw [hInfos]
    exact expectedInfos_get
  have hSpecs' :
      cpiCalleeAccSpecs u.mem (call.inv u) = List.map (cpiCalleeAccSpec u.mem (call.inv u)) (call.inv u).infos :=
    hSpecs
  have hSlotBnd : ∀ (k : Nat) (hk : k < 7),
      ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs k).toNat ∧
      (accPtr ACC_MEM_LO specs k).toNat + (specs[k]'(by
          rw [hSLen]
          exact hk)).stride.toNat ≤
        ACC_MEM_LO.toNat + 8 + 7 * 10_496_104 ∧
      88 ≤ (specs[k]'(by
          rw [hSLen]
          exact hk)).stride.toNat := by
    intro k hk
    have hkS : k < specs.length := by
        rw [hSLen]
        exact hk
    have hkI : k < (call.inv u).infos.length := by
        rw [hLenI]
        exact hk
    have hP : (accPtr ACC_MEM_LO specs k).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs k :=
      hv.accPtr_toNat (Nat.le_of_lt hkS)
    have hTot : accOffsetNat specs k + (specs[k]'hkS).stride.toNat ≤ totalAccsBytes specs :=
      accOffsetNat_add_stride_le_total hkS
    have hSpecK : (specs[k]'hkS) = cpiCalleeAccSpec u.mem (call.inv u) ((call.inv u).infos[k]'hkI) := by
      change (cpiCalleeAccSpecs u.mem (call.inv u))[k]'hkS = _
      simp only [hSpecs', List.getElem_map]
    have hDs := hBnd.2.1 ((call.inv u).infos[k]'hkI) (List.getElem_mem hkI)
    have hSb := accStride_bounds ((call.inv u).infos[k]'hkI).dataLen hDs
    have hStrEq :
        (specs[k]'hkS).stride = (((call.inv u).infos[k]'hkI).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
      rw [hSpecK]
      rfl
    have hLeStr88 : 88 ≤ (specs[k]'hkS).stride.toNat := by
      rw [hStrEq]
      omega
    refine ⟨by omega, by omega, hLeStr88⟩
  let views := [dex, mkt, pool, destTok, mint, vault, tokProg]
  have hNws : ∀ a ∈ views, a.dataPtr.toNat + (P.readU64 (a + ABI.accDataLenOffset)).toNat < 2 ^ 64 := fun a ha => by
    have := (G.lens a ha).1
    omega
  have hSh : ∀ (j : Nat) (hj : j < (call.inv u).infos.length),
      InfoSlotShape ((call.inv u).infos[j]'hj) (views[j]'(by
          change j < 7
          rw [← hLenI]
          exact hj)) := fun j hj => by
    have hInfoEq : (call.inv u).infos = expectedCpiInfosList P call.infosPtr views := hInfos
    have hjE : j < (expectedCpiInfosList P call.infosPtr views).length := by
      rw [← hInfoEq]
      exact hj
    obtain ⟨_, hShJ⟩ := expectedCpiInfosList_shape call.infosPtr views wire.infosEnd G.mems hNws j hjE
    simpa only [← hInfoEq] using hShJ
  have hDisjViews : ∀ (j1 j2 : Nat) (h1 : j1 < (call.inv u).infos.length) (h2 : j2 < (call.inv u).infos.length),
      j1 ≠ j2 →
      ((views[j1]'(by
          change j1 < 7
          rw [← hLenI]
          exact h1)).toNat + 88 + ((call.inv u).infos[j1]'h1).dataLen.toNat ≤
        (views[j2]'(by
            change j2 < 7
            rw [← hLenI]
            exact h2)).toNat ∨
       (views[j2]'(by
           change j2 < 7
           rw [← hLenI]
           exact h2)).toNat + 88 + ((call.inv u).infos[j2]'h2).dataLen.toNat ≤
        (views[j1]'(by
            change j1 < 7
            rw [← hLenI]
            exact h1)).toNat) ∧
      (((call.inv u).infos[j1]'h1).infoPtr.toNat + 24 ≤ ((call.inv u).infos[j2]'h2).infoPtr.toNat ∨
       ((call.inv u).infos[j2]'h2).infoPtr.toNat + 24 ≤
         ((call.inv u).infos[j1]'h1).infoPtr.toNat) := fun j1 j2 h1 h2 hne => by
    have hSym : ∀ a b : AccountView,
        (a.toNat + 88 + (P.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
         b.toNat + 88 + (P.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat) →
        (b.toNat + 88 + (P.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat ∨
         a.toNat + 88 + (P.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat) := fun _ _ h => h.symm
    have hD := pairwise_ne_of_symm hSym G.slotsDisj (i := j1) (j := j2)
      (by
          change j1 < 7
          rw [← hLenI]
          exact h1) (by
          change j2 < 7
          rw [← hLenI]
          exact h2) hne
    have hDlEq : ∀ (k : Nat) (hk : k < (call.inv u).infos.length),
        ((call.inv u).infos[k]'hk).dataLen =
          P.readU64 ((views[k]'(by
              change k < 7
              rw [← hLenI]
              exact hk)) + ABI.accDataLenOffset) := by
      intro k hk
      have hGet : some ((call.inv u).infos[k]'hk) =
          (expectedCpiInfosList P call.infosPtr [dex, mkt, pool, destTok, mint, vault, tokProg])[k]? :=
        (List.getElem?_eq_getElem hk).symm.trans (congrArg (·[k]?) hInfos)
      dsimp only [views]
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by
          rw [hLenI] at hk
          omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [Option.some.inj hGet]
        rfl
      · rw [Option.some.inj hGet]
        rfl
      · rw [Option.some.inj hGet]
        rfl
      · rw [Option.some.inj hGet]
        rfl
      · rw [Option.some.inj hGet]
        rfl
      · rw [Option.some.inj hGet]
        rfl
      · rw [Option.some.inj hGet]
        rfl
    have hP := expectedCpiInfosList_disjoint_ptrs (s := P)
      call.infosPtr [dex, mkt, pool, destTok, mint, vault, tokProg]
      wire.infosEnd j1 j2 (by
          rw [← hInfos]
          exact h1) (by
          rw [← hInfos]
          exact h2) hne
    refine ⟨?_, ?_⟩
    · rw [hDlEq j1 h1, hDlEq j2 h2]
      exact hD
    · simp only [← hInfos] at hP
      exact hP
  have hMAll :
      (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[1]? = some (expectedCpiMeta mkt 1 0) ∧
      (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[3]? =
        some (expectedCpiMeta destTok 1 0) ∧
      (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[5]? =
        some (expectedCpiMeta vault 1 0) := by
    rw [wire.metas]
    exact ⟨rfl, rfl, rfl⟩
  have hW1Allow : cpiMetaAllowsWrite u.mem (call.inv u) ((call.inv u).infos[1]'(by
      rw [hLenI]
      decide)) = true :=
    cpi7_slot_allows_write wire hHi hWins G.nodup hResOk (by decide) hMAll.1 hIAll.2.1 (by
        rw [hLenI]
        decide)
  have hW3Allow : cpiMetaAllowsWrite u.mem (call.inv u) ((call.inv u).infos[3]'(by
      rw [hLenI]
      decide)) = true :=
    cpi7_slot_allows_write wire hHi hWins G.nodup hResOk (by decide) hMAll.2.1 hIAll.2.2.2.1 (by
        rw [hLenI]
        decide)
  have hW5Allow : cpiMetaAllowsWrite u.mem (call.inv u) ((call.inv u).infos[5]'(by
      rw [hLenI]
      decide)) = true :=
    cpi7_slot_allows_write wire hHi hWins G.nodup hResOk (by decide) hMAll.2.2 hIAll.2.2.2.2.2.1 (by
        rw [hLenI]
        decide)
  have hRB : ∀ {k : Nat} (hk : k < 7) {v : AccountView} (hV : views[k]'(by omega) = v)
      (hW : cpiMetaAllowsWrite u.mem (call.inv u) ((call.inv u).infos[k]'(by
          rw [hLenI]
          exact hk)) = true)
      (hvM : inAccMem v 88) (off : UInt64)
      (hFit : off.toNat + 8 ≤ (P.readU64 (v + ABI.accDataLenOffset)).toNat)
      (hVnw : v.dataPtr.toNat + off.toNat + 8 ≤ 2 ^ 64),
      memReadU64 (commitCpiCalleeWritable u.mem (call.inv u) cs') (v.dataPtr + off) =
        cs'.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs k) + off) :=
      fun {k} hk {v} hV hW hvM off hFit hVnw => by
    have hkI : k < (call.inv u).infos.length := by
        rw [hLenI]
        exact hk
    have hRb := (commitCpiCalleeWritable_slot_readback (cs' := cs') (views := views) hM hRes
      (by
          change (call.inv u).infos.length = 7
          exact hLenI) hNdI hSh hDisjViews hkI hW).2.2.2.2
    have hShK := hSh k hkI
    have hBk := hSlotBnd k hk
    have hSdata : ((call.inv u).infos[k]'hkI).dataPtr = v.dataPtr := by
      rw [hShK.dataEq, hV]
    have hSlen : ((call.inv u).infos[k]'hkI).dataLen = P.readU64 (v + ABI.accDataLenOffset) := by
      have hGet : some ((call.inv u).infos[k]'hkI) =
          (expectedCpiInfosList P call.infosPtr [dex, mkt, pool, destTok, mint, vault, tokProg])[k]? :=
        (List.getElem?_eq_getElem hkI).symm.trans (congrArg (·[k]?) hInfos)
      dsimp only [views] at hV
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [List.getElem_cons_zero] at hV
        subst hV
        rw [Option.some.inj hGet]
        rfl
      · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hV
        subst hV
        rw [Option.some.inj hGet]
        rfl
      · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hV
        subst hV
        rw [Option.some.inj hGet]
        rfl
      · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hV
        subst hV
        rw [Option.some.inj hGet]
        rfl
      · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hV
        subst hV
        rw [Option.some.inj hGet]
        rfl
      · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hV
        subst hV
        rw [Option.some.inj hGet]
        rfl
      · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hV
        subst hV
        rw [Option.some.inj hGet]
        rfl
    have hOffNW : (v.dataPtr + off).toNat = v.dataPtr.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    have hCkD : (AccountView.dataPtr (accPtr ACC_MEM_LO specs k)).toNat = (accPtr ACC_MEM_LO specs k).toNat + 88 :=
      dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs k) (by omega)
    have hSdataFit : 88 + off.toNat + 8 ≤ (specs[k]'(by
        rw [hSLen]
        exact hk)).stride.toNat := by
      have hkS : k < specs.length := by
          rw [hSLen]
          exact hk
      have hSpecK : specs[k]'hkS = cpiCalleeAccSpec u.mem (call.inv u) ((call.inv u).infos[k]'hkI) := by
        change (cpiCalleeAccSpecs u.mem (call.inv u))[k]'hkS = _
        simp only [hSpecs', List.getElem_map]
      have hDs := hBnd.2.1 ((call.inv u).infos[k]'hkI) (List.getElem_mem hkI)
      have hSb := accStride_bounds ((call.inv u).infos[k]'hkI).dataLen hDs
      have hStrEq :
        (specs[k]'hkS).stride = (((call.inv u).infos[k]'hkI).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
        rw [hSpecK]
        rfl
      have h1 := hSb.1
      rw [hSlen] at h1
      rw [hStrEq, hSlen]
      omega
    have hCOffNW : (AccountView.dataPtr (accPtr ACC_MEM_LO specs k) + off).toNat + 8 ≤ 2 ^ 64 := by
      have := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO specs k)) (b := off) (by omega)
      omega
    exact memReadU64_eq_of_8bytes_ptrs fun j hj => by
      have hjLt : (UInt64.ofNat j).toNat = j := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hj1 : v.dataPtr + off + UInt64.ofNat j = v.dataPtr + UInt64.ofNat (off.toNat + j) := by
        refine UInt64.toNat_inj.mp ?_
        rw [u64_add_ofNat_toNat_noWrap (by omega), hOffNW,
          u64_add_ofNat_toNat_noWrap (by omega)]
        omega
      have hj2 : AccountView.dataPtr (accPtr ACC_MEM_LO specs k) + off + UInt64.ofNat j =
          AccountView.dataPtr (accPtr ACC_MEM_LO specs k) + UInt64.ofNat (off.toNat + j) := by
        refine UInt64.toNat_inj.mp ?_
        rw [u64_add_ofNat_toNat_noWrap (by omega),
          u64_add_toNat_noWrap (by omega),
          u64_add_ofNat_toNat_noWrap (by omega)]
        omega
      rw [hj1, hj2, ← hSdata]
      exact hRb (off.toNat + j) (by
          rw [hSlen]
          omega)
  have hRdU : ∀ (v : AccountView) (hvM : inAccMem v 88) (off : UInt64)
      (hVnw : v.dataPtr.toNat + off.toNat + 8 ≤ 2 ^ 64),
      memReadU64 u.mem (v.dataPtr + off) = P.readU64 (v.dataPtr + off) := fun v hvM off hVnw => by
    have hV1 := hvM.1
    have hV2 := hvM.2
    have hVD := dataPtr_toNat_of_lt (a := v) (by omega)
    have hOffNW : (v.dataPtr + off).toNat = v.dataPtr.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    rw [memReadU64_eq_readU64 u]
    exact readU64_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      exact wire.above x (by omega)
  have hVnw5 : vault.dataPtr.toNat + SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ 2 ^ 64 := by
    have := (G.lens vault (by simp)).1
    have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    have hSp : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
    have := G.vFit
    omega
  have hVnw3 : destTok.dataPtr.toNat + SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ 2 ^ 64 := by
    have := (G.lens destTok (by simp)).1
    have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    have hSp : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
    have := G.dFit
    omega
  have hVnw1 : mkt.dataPtr.toNat + (poolCashOff kind).toNat + 8 ≤ 2 ^ 64 := by
    have := (G.lens mkt (by simp)).1
    have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    have := G.mFit
    omega
  have hRb5 := hRB (by decide : 5 < 7) (v := vault) rfl hW5Allow (G.mems vault (by simp)) SPL_TOKEN_AMOUNT_OFF
    (by
        have := G.vFit
        have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
        omega) hVnw5
  have hRb3 := hRB (by decide : 3 < 7) (v := destTok) rfl hW3Allow (G.mems destTok (by simp)) SPL_TOKEN_AMOUNT_OFF
    (by
        have := G.dFit
        have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
        omega) hVnw3
  have hRb1 := hRB (by decide : 1 < 7) (v := mkt) rfl hW1Allow (G.mems mkt (by simp)) (poolCashOff kind)
    G.mFit hVnw1
  have hCs5 : cs.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + SPL_TOKEN_AMOUNT_OFF) =
      P.readU64 (AccountView.dataPtr vault + SPL_TOKEN_AMOUNT_OFF) :=
    cpi7_readU64_data wire hHi G.mems G.nodup hM 5 (by decide) rfl hIAll.2.2.2.2.2.1
      (by
          have := G.vFit
          have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
          omega) hVnw5
  have hCs3 : cs.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + SPL_TOKEN_AMOUNT_OFF) =
      P.readU64 (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF) :=
    cpi7_readU64_data wire hHi G.mems G.nodup hM 3 (by decide) rfl hIAll.2.2.2.1
      (by
          have := G.dFit
          have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
          omega) hVnw3
  have hCs1 : cs.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + poolCashOff kind) =
      P.readU64 (AccountView.dataPtr mkt + poolCashOff kind) :=
    cpi7_readU64_data wire hHi G.mems G.nodup hM 1 (by decide) rfl hIAll.2.1 G.mFit hVnw1
  refine ⟨?_, ?_, ?_⟩
  · change memReadU64 (commitCpiCalleeWritable u.mem (call.inv u) cs') (vault.dataPtr + SPL_TOKEN_AMOUNT_OFF) = _
    rw [hRb5]
    change splBalance cs' (accPtr ACC_MEM_LO specs 5) = _
    rw [hVaultPay]
    change cs.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + SPL_TOKEN_AMOUNT_OFF) - payout = _
    rw [hCs5, hRdU vault (G.mems vault (by simp)) SPL_TOKEN_AMOUNT_OFF hVnw5]
  · change memReadU64 (commitCpiCalleeWritable u.mem (call.inv u) cs') (destTok.dataPtr + SPL_TOKEN_AMOUNT_OFF) = _
    rw [hRb3]
    change splBalance cs' (accPtr ACC_MEM_LO specs 3) = _
    rw [hDestPay]
    change cs.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + SPL_TOKEN_AMOUNT_OFF) + payout = _
    rw [hCs3, hRdU destTok (G.mems destTok (by simp)) SPL_TOKEN_AMOUNT_OFF hVnw3]
  · change memReadU64 (commitCpiCalleeWritable u.mem (call.inv u) cs') (mkt.dataPtr + poolCashOff kind) = _
    rw [hRb1, hCashPay, hCs1, hRdU mkt (G.mems mkt (by simp)) (poolCashOff kind) hVnw1]

/-- **Direct Discharge (`TypedInsWithdrawPayment.PayContract`, #82-A)**: any successful Core CPI via
    `calleeLinkedProgramCpiHandler (accKey P percProg) Core.dispatch fallback` satisfies exact vault
    debit, destination credit, and market cash bucket debit! -/
theorem core_discharges_PayContract {kind : UInt8} {P : SvmState}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {payout : UInt64}
    {fallback : VerifyCpiHandler}
    (hHi : P.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hProgMem : inAccMem percProg 88)
    (hHandler : P.cpiHandler = calleeLinkedProgramCpiHandler (accKey P percProg) Core.dispatch fallback)
    (G : CorePoolPayGeom kind P dex mkt pool destTok mint vault tokProg) :
    TypedInsWithdrawPayment.PayContract kind P percProg dex mkt pool destTok mint vault tokProg payout := by
  intro u prop wire hBytes hCall
  rw [hHandler] at hCall
  have hProg : isProgInv (accKey P percProg) u.mem ((WL P dex mkt pool destTok mint vault tokProg).call.inv u) := by
    rw [isProgInv_iff_readPubkey (accKey P percProg) u _, wire.programPtr]
    have hPw := hProgMem
    have hP8 : (AccountView.keyPtr percProg).toNat = percProg.toNat + 8 := by
      have h8 : ABI.accKeyOffset.toNat = 8 := rfl
      have := hPw.2
      unfold AccountView.keyPtr
      exact u64_add_toNat_noWrap (by omega)
    exact readPubkey_eq_of_memEqRange (by
        have := hPw.2
        omega) fun x hx => by
      unfold inSpan at hx
      have := hPw.1
      have : (32 : UInt64).toNat = 32 := rfl
      exact wire.above x (by omega)
  obtain ⟨cs, cs', hM, hv, hDisp, rfl⟩ :=
    calleeLinkedProgramCpiHandler_callee_ok (accKey P percProg) Core.dispatch fallback u.mem prop _ hProg hCall
  obtain ⟨hResOk, _, _, _, _⟩ :=
    calleeLinkedProgramCpiHandler_callee_ok_resolved (accKey P percProg) Core.dispatch fallback u.mem
      (commitCpiCalleeWritable u.mem _ cs') _ hProg hCall
  have hWins : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], AccWindow a := fun a ha =>
    AccWindow.of_inAccMem88 (G.mems a ha)
  have wire' : CpiInvokeSpec P u (WL P dex mkt pool destTok mint vault tokProg).call percProg
      ⟨P.stackSp - 736 + 544, 9⟩
      [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, mkt, pool, destTok, mint, vault, tokProg] := wire
  obtain ⟨hRes, hLenI, hSpecs, hNdI, hInfos⟩ := cpi7_resolve_positional wire' hHi hWins G.nodup
  have hSLen : (cpiCalleeAccSpecs u.mem ((WL P dex mkt pool destTok mint vault tokProg).call.inv u)).length = 7 := by
    rw [cpiCalleeAccSpecs_length hRes, hLenI]
  obtain ⟨hND, hKeys, _, hLens, _, _, _, _, _, _, _, _⟩ :=
    cpi7_valid_slot_meta wire' hHi hWins G.nodup hResOk hM
  obtain ⟨hPix, hUnp, _⟩ := valid7_parse_and_unpack hv hSLen (fun k => (hND k).2)
  obtain ⟨hOp, hAmt⟩ := cpi7_ix_read wire' (by rw [wire.dataLen]) hBytes hM
  have hFields := marshalCpiCalleeState_fields hM
  have hBnd := hFields.1
  simp only [CpiCalleeMarshalBounds, hRes] at hBnd
  have hNoW := hv.noWrap
  let inv := (WL P dex mkt pool destTok mint vault tokProg).call.inv u
  let specs := cpiCalleeAccSpecs u.mem inv
  let c0 := accPtr ACC_MEM_LO specs 0
  let c1 := accPtr ACC_MEM_LO specs 1
  let c3 := accPtr ACC_MEM_LO specs 3
  let c4 := accPtr ACC_MEM_LO specs 4
  let c5 := accPtr ACC_MEM_LO specs 5
  let c6 := accPtr ACC_MEM_LO specs 6
  have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := by decide
  have hInfoMax : ∀ info ∈ inv.infos, info.dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
    intro info hMem
    rw [hInfos] at hMem
    simp only [expectedCpiInfosList, List.mem_cons, List.mem_nil_iff, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (G.lens dex (by simp)).2
    · exact (G.lens mkt (by simp)).2
    · exact (G.lens pool (by simp)).2
    · exact (G.lens destTok (by simp)).2
    · exact (G.lens mint (by simp)).2
    · exact (G.lens vault (by simp)).2
    · exact (G.lens tokProg (by simp)).2
  obtain ⟨hTotLe, _⟩ := totalAccsBytes_map_le (mem := u.mem) (inv := inv) inv.infos hInfoMax
  have hTotBytesLe : totalAccsBytes specs ≤ 7 * 10_496_104 := by
    change totalAccsBytes (cpiCalleeAccSpecs u.mem inv) ≤ 7 * 10_496_104
    rw [hSpecs, ← hLenI]
    exact hTotLe
  have hAccLoNat : ACC_MEM_LO.toNat = 0x4_0000_0000 := rfl
  have hIAll :
      inv.infos[0]? = some (expectedCpiInfo P (WL P dex mkt pool destTok mint vault tokProg).call.infosPtr dex) ∧
      inv.infos[1]? =
        some (expectedCpiInfo P ((WL P dex mkt pool destTok mint vault tokProg).call.infosPtr + 56) mkt) ∧
      inv.infos[2]? =
        some (expectedCpiInfo P ((WL P dex mkt pool destTok mint vault tokProg).call.infosPtr + 56 + 56) pool) ∧
      inv.infos[3]? =
        some (expectedCpiInfo P
          ((WL P dex mkt pool destTok mint vault tokProg).call.infosPtr + 56 + 56 + 56) destTok) ∧
      inv.infos[4]? =
        some (expectedCpiInfo P
          ((WL P dex mkt pool destTok mint vault tokProg).call.infosPtr + 56 + 56 + 56 + 56) mint) ∧
      inv.infos[5]? =
        some (expectedCpiInfo P
          ((WL P dex mkt pool destTok mint vault tokProg).call.infosPtr + 56 + 56 + 56 + 56 + 56) vault) ∧
      inv.infos[6]? =
        some (expectedCpiInfo P
          ((WL P dex mkt pool destTok mint vault tokProg).call.infosPtr + 56 + 56 + 56 + 56 + 56 + 56) tokProg) := by
    rw [hInfos]
    exact expectedInfos_get
  have hSpecs' : cpiCalleeAccSpecs u.mem inv = List.map (cpiCalleeAccSpec u.mem inv) inv.infos := hSpecs
  have hSlotBnd : ∀ (k : Nat) (hk : k < 7),
      ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs k).toNat ∧
      (accPtr ACC_MEM_LO specs k).toNat + (specs[k]'(by
          rw [hSLen]
          exact hk)).stride.toNat ≤
        ACC_MEM_LO.toNat + 8 + 7 * 10_496_104 ∧
      88 ≤ (specs[k]'(by
          rw [hSLen]
          exact hk)).stride.toNat := by
    intro k hk
    have hkS : k < specs.length := by
        rw [hSLen]
        exact hk
    have hkI : k < inv.infos.length := by
        rw [hLenI]
        exact hk
    have hP : (accPtr ACC_MEM_LO specs k).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs k :=
      hv.accPtr_toNat (Nat.le_of_lt hkS)
    have hTot : accOffsetNat specs k + (specs[k]'hkS).stride.toNat ≤ totalAccsBytes specs :=
      accOffsetNat_add_stride_le_total hkS
    have hSpecK : (specs[k]'hkS) = cpiCalleeAccSpec u.mem inv (inv.infos[k]'hkI) := by
      change (cpiCalleeAccSpecs u.mem inv)[k]'hkS = _
      simp only [hSpecs', List.getElem_map]
    have hDs := hBnd.2.1 (inv.infos[k]'hkI) (List.getElem_mem hkI)
    have hSb := accStride_bounds (inv.infos[k]'hkI).dataLen hDs
    have hStrEq : (specs[k]'hkS).stride = ((inv.infos[k]'hkI).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
      rw [hSpecK]
      rfl
    have hLeStr88 : 88 ≤ (specs[k]'hkS).stride.toNat := by
      rw [hStrEq]
      omega
    refine ⟨by omega, by omega, hLeStr88⟩
  have hSlotStr : ∀ (k : Nat) (hk : k < 7) (v : AccountView) (len : UInt64),
      [dex, mkt, pool, destTok, mint, vault, tokProg][k]? = some v →
      P.readU64 (v + ABI.accDataLenOffset) = len →
      88 + len.toNat ≤ (specs[k]'(by
          rw [hSLen]
          exact hk)).stride.toNat := fun k hk v len hVk hLenV => by
    have hkS : k < specs.length := by
        rw [hSLen]
        exact hk
    have hkI : k < inv.infos.length := by
        rw [hLenI]
        exact hk
    have hSpecK : specs[k]'hkS = cpiCalleeAccSpec u.mem inv (inv.infos[k]'hkI) := by
      change (cpiCalleeAccSpecs u.mem inv)[k]'hkS = _
      simp only [hSpecs', List.getElem_map]
    have hDs := hBnd.2.1 (inv.infos[k]'hkI) (List.getElem_mem hkI)
    have hSb := accStride_bounds (inv.infos[k]'hkI).dataLen hDs
    have hDlEq : (inv.infos[k]'hkI).dataLen = len := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hVk
        subst hVk
        rw [Option.some.inj ((List.getElem?_eq_getElem hkI).symm.trans hIAll.1)]
        exact hLenV
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hVk
        subst hVk
        rw [Option.some.inj ((List.getElem?_eq_getElem hkI).symm.trans hIAll.2.1)]
        exact hLenV
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hVk
        subst hVk
        rw [Option.some.inj ((List.getElem?_eq_getElem hkI).symm.trans hIAll.2.2.1)]
        exact hLenV
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hVk
        subst hVk
        rw [Option.some.inj ((List.getElem?_eq_getElem hkI).symm.trans hIAll.2.2.2.1)]
        exact hLenV
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hVk
        subst hVk
        rw [Option.some.inj ((List.getElem?_eq_getElem hkI).symm.trans hIAll.2.2.2.2.1)]
        exact hLenV
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hVk
        subst hVk
        rw [Option.some.inj ((List.getElem?_eq_getElem hkI).symm.trans hIAll.2.2.2.2.2.1)]
        exact hLenV
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hVk
        subst hVk
        rw [Option.some.inj ((List.getElem?_eq_getElem hkI).symm.trans hIAll.2.2.2.2.2.2)]
        exact hLenV
    have hStrEq : (specs[k]'hkS).stride = ((inv.infos[k]'hkI).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
      rw [hSpecK]
      rfl
    rw [hDlEq] at hDs hSb
    have h1 := hSb.1
    rw [hStrEq, hDlEq]
    omega
  have hS1 : 88 + (P.readU64 (mkt + ABI.accDataLenOffset)).toNat ≤
      (specs[1]'(by
          rw [hSLen]
          decide)).stride.toNat :=
    hSlotStr 1 (by decide) mkt _ rfl rfl
  have hS3 : 88 + (P.readU64 (destTok + ABI.accDataLenOffset)).toNat ≤
      (specs[3]'(by
          rw [hSLen]
          decide)).stride.toNat :=
    hSlotStr 3 (by decide) destTok _ rfl rfl
  have hS5 : 88 + (P.readU64 (vault + ABI.accDataLenOffset)).toNat ≤
      (specs[5]'(by
          rw [hSLen]
          decide)).stride.toNat :=
    hSlotStr 5 (by decide) vault _ rfl rfl
  have hPeel : ∃ cs3 : SvmState,
      cs3 = ((cs.writeU64 (AccountView.dataPtr c1 + poolCashOff kind)
          (cs.readU64 (AccountView.dataPtr c1 + poolCashOff kind) - payout)).writeU64
          (AccountView.dataPtr c0 + (if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer))
          ((cs.writeU64 (AccountView.dataPtr c1 + poolCashOff kind)
            (cs.readU64 (AccountView.dataPtr c1 + poolCashOff kind) - payout)).readU64
            (AccountView.dataPtr c0 +
              (if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer)) - payout)).writeU64
          (AccountView.dataPtr c0 + DexOff.vaultBalance)
          (((cs.writeU64 (AccountView.dataPtr c1 + poolCashOff kind)
            (cs.readU64 (AccountView.dataPtr c1 + poolCashOff kind) - payout)).writeU64
            (AccountView.dataPtr c0 + (if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer))
            ((cs.writeU64 (AccountView.dataPtr c1 + poolCashOff kind)
              (cs.readU64 (AccountView.dataPtr c1 + poolCashOff kind) - payout)).readU64
              (AccountView.dataPtr c0 +
                (if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer)) - payout)).readU64
            (AccountView.dataPtr c0 + DexOff.vaultBalance) - payout) ∧
      CPI.tokenTransferCheckedSigned c6 c5 c4 c3 c5 payout
        (cs3.mem (AccountView.dataPtr c0 + DexOff.decimals))
        TAG_DEX_VAULT (AccountView.keyPtr c0)
        (cs3.mem (AccountView.dataPtr c0 + DexOff.vaultBump)) cs3 = .ok () cs' ∧
      accKey cs c5 ≠ accKey cs c3 ∧ accKey cs c6 = splTokenProgId ∧
      cs.readU64 (c0 + ABI.accDataLenOffset) = DexOff.size ∧
      cs.readU64 (c1 + ABI.accDataLenOffset) = MktOff.size := by
    have hNine : (1 : Nat) ≤ (9 : UInt64).toNat := by decide
    have hIx1 : 1 ≤ (⟨afterAccsPtr ACC_MEM_LO specs + 8, inv.dataLen⟩ : LeanSVM.ByteSlice).len.toNat := by
      change 1 ≤ inv.dataLen.toNat
      rw [wire.dataLen]
      exact hNine
    rw [TypedChainComposition.dispatch_eq_route hPix hIx1, hOp] at hDisp
    by_cases hk0 : kind = 0
    · subst hk0
      have hW0 : poolWithdrawOp 0 = IxOp.withdrawInsurance := rfl
      rw [hW0, route_withdrawInsurance] at hDisp
      unfold VaultOps.handleWithdrawInsurance Market.ptr_insuranceAuth Market.get_insurance
        Market.sub_insurance Dex.sub_totalInsurance Dex.sub_vaultBalance Dex.get_decimals Dex.get_vaultBump at hDisp
      exact core_pool_peel (hKeys.2.2.2.2.2.2.trans G.tokId) hUnp hAmt hDisp
    · have hKB : (kind == 0) = false := beq_false_of_ne hk0
      have hOpB : poolWithdrawOp kind = IxOp.withdrawBuffer := by
        unfold poolWithdrawOp
        simp [hKB]
      have hA1 : poolAuthOff kind = MktOff.bufferAuth := by
        unfold poolAuthOff
        simp [hKB]
      have hC1 : poolCashOff kind = MktOff.buffer := by
        unfold poolCashOff
        simp [hKB]
      have hT1 : (if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer) = DexOff.totalBuffer := by
        simp [hKB]
      rw [hOpB, route_withdrawBuffer] at hDisp
      unfold VaultOps.handleWithdrawBuffer Market.ptr_bufferAuth Market.get_buffer
        Market.sub_buffer Dex.sub_totalBuffer Dex.sub_vaultBalance Dex.get_decimals Dex.get_vaultBump at hDisp
      rw [hC1, hT1]
      exact core_pool_peel (hKeys.2.2.2.2.2.2.trans G.tokId) hUnp hAmt hDisp
  obtain ⟨cs3, hCs3Eq, hSpl, hNe53, hTok6, hDexLenCs, hMktLenCs⟩ := hPeel
  have hS0 : 88 + DexOff.size.toNat ≤ (specs[0]'(by
      rw [hSLen]
      decide)).stride.toNat :=
    hSlotStr 0 (by decide) dex DexOff.size rfl (hLens.1.symm.trans hDexLenCs)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hDisjSlotNat : ∀ {i j : Nat} (hi : i < 7) (hj : j < 7), i ≠ j →
      (accPtr ACC_MEM_LO specs i).toNat + (specs[i]'(by
          rw [hSLen]
          exact hi)).stride.toNat ≤
        (accPtr ACC_MEM_LO specs j).toNat ∨
      (accPtr ACC_MEM_LO specs j).toNat + (specs[j]'(by
          rw [hSLen]
          exact hj)).stride.toNat ≤
        (accPtr ACC_MEM_LO specs i).toNat := fun {i j} hi hj hne => by
    have hiS : i < specs.length := by
        rw [hSLen]
        exact hi
    have hjS : j < specs.length := by
        rw [hSLen]
        exact hj
    have hDj : spansDisjoint (accPtr ACC_MEM_LO specs i) (specs[i]'hiS).stride
        (accPtr ACC_MEM_LO specs j) (specs[j]'hjS).stride := hv.slots_disjoint hiS hjS hne
    have hPi : (accPtr ACC_MEM_LO specs i).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs i :=
      hv.accPtr_toNat (Nat.le_of_lt hiS)
    have hPj : (accPtr ACC_MEM_LO specs j).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs j :=
      hv.accPtr_toNat (Nat.le_of_lt hjS)
    have hTi : accOffsetNat specs i + (specs[i]'hiS).stride.toNat ≤ totalAccsBytes specs :=
      accOffsetNat_add_stride_le_total hiS
    have hTj : accOffsetNat specs j + (specs[j]'hjS).stride.toNat ≤ totalAccsBytes specs :=
      accOffsetNat_add_stride_le_total hjS
    unfold spansDisjoint at hDj
    have hBi := hSlotBnd i hi
    have hBj := hSlotBnd j hj
    rcases hDj with hl | hr
    · left
      omega
    · right
      omega
  have hCs1Sub : MemStackOr cs cs3 (fun x =>
      inSpan (AccountView.dataPtr c1 + poolCashOff kind) 8 x ∨
      inSpan (AccountView.dataPtr c0 + (if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer)) 8 x ∨
      inSpan (AccountView.dataPtr c0 + DexOff.vaultBalance) 8 x) := by
    have hB0 : ACC_MEM_LO.toNat ≤ c0.toNat ∧
        c0.toNat + (specs[0]'(by
            rw [hSLen]
            decide)).stride.toNat ≤ ACC_MEM_LO.toNat + 8 + 7 * 10_496_104 ∧
        88 ≤ (specs[0]'(by
            rw [hSLen]
            decide)).stride.toNat := hSlotBnd 0 (by decide)
    have hB1 : ACC_MEM_LO.toNat ≤ c1.toNat ∧
        c1.toNat + (specs[1]'(by
            rw [hSLen]
            decide)).stride.toNat ≤ ACC_MEM_LO.toNat + 8 + 7 * 10_496_104 ∧
        88 ≤ (specs[1]'(by
            rw [hSLen]
            decide)).stride.toNat := hSlotBnd 1 (by decide)
    have hD0 := dataPtr_toNat_of_lt (a := c0) (by omega)
    have hD1 := dataPtr_toNat_of_lt (a := c1) (by omega)
    have hC0T : (if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer).toNat + 8 ≤ 136 := by
      split
      · decide
      · decide
    have hC1T : (poolCashOff kind).toNat + 8 ≤ 464 := by
      unfold poolCashOff
      split
      · decide
      · decide
    have hMcNW : (AccountView.dataPtr c1 + poolCashOff kind).toNat + 8 ≤ 2 ^ 64 := by
      rw [u64_add_toNat_noWrap (by omega), hD1]
      have := G.mFit
      omega
    have hDtNW : (AccountView.dataPtr c0 +
        (if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer)).toNat + 8 ≤
        2 ^ 64 := by
      rw [u64_add_toNat_noWrap (by omega), hD0]
      omega
    have hVbNW : (AccountView.dataPtr c0 + DexOff.vaultBalance).toNat + 8 ≤ 2 ^ 64 := by
      have hVb : DexOff.vaultBalance.toNat = 88 := rfl
      rw [u64_add_toNat_noWrap (by omega), hD0, hVb]
      omega
    rw [hCs3Eq]
    refine ((memStackOr_writeU64 _ hMcNW).trans_union
      ((memStackOr_writeU64 _ hDtNW).trans_union (memStackOr_writeU64 _ hVbNW))).weaken fun x hx => ?_
    rcases hx with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hOutside01 : ∀ {k : Nat} (hk : k < 7), k ≠ 0 → k ≠ 1 → ∀ x : Ptr,
      (accPtr ACC_MEM_LO specs k).toNat ≤ x.toNat →
      x.toNat < (accPtr ACC_MEM_LO specs k).toNat + (specs[k]'(by
          rw [hSLen]
          exact hk)).stride.toNat →
      cs3.mem x = cs.mem x := by
    intro k hk hk0 hk1 x hx1 hx2
    have hB0 : ACC_MEM_LO.toNat ≤ c0.toNat ∧
        c0.toNat + (specs[0]'(by
            rw [hSLen]
            decide)).stride.toNat ≤ ACC_MEM_LO.toNat + 8 + 7 * 10_496_104 ∧
        88 ≤ (specs[0]'(by
            rw [hSLen]
            decide)).stride.toNat := hSlotBnd 0 (by decide)
    have hB1 : ACC_MEM_LO.toNat ≤ c1.toNat ∧
        c1.toNat + (specs[1]'(by
            rw [hSLen]
            decide)).stride.toNat ≤ ACC_MEM_LO.toNat + 8 + 7 * 10_496_104 ∧
        88 ≤ (specs[1]'(by
            rw [hSLen]
            decide)).stride.toNat := hSlotBnd 1 (by decide)
    have hD0 := dataPtr_toNat_of_lt (a := c0) (by omega)
    have hD1 := dataPtr_toNat_of_lt (a := c1) (by omega)
    have hDj0 : (accPtr ACC_MEM_LO specs k).toNat + (specs[k]'(by
        rw [hSLen]
        exact hk)).stride.toNat ≤ c0.toNat ∨
        c0.toNat + (specs[0]'(by
            rw [hSLen]
            decide)).stride.toNat ≤ (accPtr ACC_MEM_LO specs k).toNat :=
      hDisjSlotNat hk (by decide : 0 < 7) hk0
    have hDj1 : (accPtr ACC_MEM_LO specs k).toNat + (specs[k]'(by
        rw [hSLen]
        exact hk)).stride.toNat ≤ c1.toNat ∨
        c1.toNat + (specs[1]'(by
            rw [hSLen]
            decide)).stride.toNat ≤ (accPtr ACC_MEM_LO specs k).toNat :=
      hDisjSlotNat hk (by decide : 1 < 7) hk1
    have hC0T : (if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer).toNat + 8 ≤ 136 := by
      split
      · decide
      · decide
    have hC1T : (poolCashOff kind).toNat + 8 ≤ 464 := by
      unfold poolCashOff
      split
      · decide
      · decide
    have hDsz : DexOff.size.toNat = 136 := rfl
    have hMsz : MktOff.size.toNat = 464 := rfl
    have hVb : DexOff.vaultBalance.toNat = 88 := rfl
    have hMktLe : 88 + 464 ≤ (specs[1]'(by
        rw [hSLen]
        decide)).stride.toNat := by
      rw [← hMsz, ← hMktLenCs, hLens.2.1]
      exact hS1
    have hDexLe : 88 + 136 ≤ (specs[0]'(by
        rw [hSLen]
        decide)).stride.toNat := by
      rw [← hDsz]
      exact hS0
    have hMcNW : (AccountView.dataPtr c1 + poolCashOff kind).toNat = c1.toNat + 88 + (poolCashOff kind).toNat :=
      u64_add_toNat_noWrap (by omega) |>.trans (by rw [hD1])
    have hDtNW : (AccountView.dataPtr c0 + (if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer)).toNat =
        c0.toNat + 88 + (if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer).toNat :=
      u64_add_toNat_noWrap (by omega) |>.trans (by rw [hD0])
    have hVbNW : (AccountView.dataPtr c0 + DexOff.vaultBalance).toNat = c0.toNat + 176 :=
      u64_add_toNat_noWrap (by omega) |>.trans (by rw [hD0, hVb])
    have hxLo : STACK_MEM_HI.toNat ≤ x.toNat := by
      have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have := (hSlotBnd k hk).1
      omega
    refine hCs1Sub x fun hSR => ?_
    unfold stackOrRegion at hSR
    rcases hSR with hStk | hW
    · omega
    · rcases hW with hw | hw | hw
      · unfold inSpan at hw
        rcases hDj1 with hl | hr
        · omega
        · omega
      · unfold inSpan at hw
        rcases hDj0 with hl | hr
        · omega
        · omega
      · unfold inSpan at hw
        rcases hDj0 with hl | hr
        · omega
        · omega
  have hCs3Fields : cs3.cpiHandler = defaultCpiHandler ∧ cs3.stackSp = STACK_MEM_HI ∧
      cs3.readU64 (c5 + ABI.accDataLenOffset) = P.readU64 (vault + ABI.accDataLenOffset) ∧
      cs3.readU64 (c3 + ABI.accDataLenOffset) = P.readU64 (destTok + ABI.accDataLenOffset) ∧
      accKey cs3 c6 = splTokenProgId ∧ accKey cs3 c5 ≠ accKey cs3 c3 := by
    have hB3 : ACC_MEM_LO.toNat ≤ c3.toNat ∧
        c3.toNat + (specs[3]'(by
            rw [hSLen]
            decide)).stride.toNat ≤ ACC_MEM_LO.toNat + 8 + 7 * 10_496_104 ∧
        88 ≤ (specs[3]'(by
            rw [hSLen]
            decide)).stride.toNat := hSlotBnd 3 (by decide)
    have hB5 : ACC_MEM_LO.toNat ≤ c5.toNat ∧
        c5.toNat + (specs[5]'(by
            rw [hSLen]
            decide)).stride.toNat ≤ ACC_MEM_LO.toNat + 8 + 7 * 10_496_104 ∧
        88 ≤ (specs[5]'(by
            rw [hSLen]
            decide)).stride.toNat := hSlotBnd 5 (by decide)
    have hB6 : ACC_MEM_LO.toNat ≤ c6.toNat ∧
        c6.toNat + (specs[6]'(by
            rw [hSLen]
            decide)).stride.toNat ≤ ACC_MEM_LO.toNat + 8 + 7 * 10_496_104 ∧
        88 ≤ (specs[6]'(by
            rw [hSLen]
            decide)).stride.toNat := hSlotBnd 6 (by decide)
    have hKeepK : ∀ (k : Nat) (hk : k < 7), k ≠ 0 → k ≠ 1 → ∀ (p sz : UInt64),
        (accPtr ACC_MEM_LO specs k).toNat ≤ p.toNat →
        p.toNat + sz.toNat ≤ (accPtr ACC_MEM_LO specs k).toNat + (specs[k]'(by
            rw [hSLen]
            exact hk)).stride.toNat →
        p.toNat + sz.toNat ≤ 2 ^ 64 ∧
        memEqRange cs.mem cs3.mem p sz := fun k hk hk0 hk1 p sz hp1 hp2 => by
      have hBk := hSlotBnd k hk
      refine ⟨by omega, fun x hx => ?_⟩
      unfold inSpan at hx
      exact (hOutside01 hk hk0 hk1 x (by omega) (by omega)).symm
    have hLen5 : cs3.readU64 (c5 + ABI.accDataLenOffset) = cs.readU64 (c5 + ABI.accDataLenOffset) := by
      have hP80 : (c5 + ABI.accDataLenOffset).toNat = c5.toNat + 80 := u64_add_toNat_noWrap (by omega)
      dsimp only [c5] at hP80 hB5
      have hK := hKeepK 5 (by decide) (by decide) (by decide) (c5 + ABI.accDataLenOffset) 8
        (by
            dsimp only [c5]
            omega) (by
            dsimp only [c5]
            omega)
      exact (readU64_eq_of_memEqRange hK.1 hK.2).symm
    have hLen3 : cs3.readU64 (c3 + ABI.accDataLenOffset) = cs.readU64 (c3 + ABI.accDataLenOffset) := by
      have hP80 : (c3 + ABI.accDataLenOffset).toNat = c3.toNat + 80 := u64_add_toNat_noWrap (by omega)
      dsimp only [c3] at hP80 hB3
      have hK := hKeepK 3 (by decide) (by decide) (by decide) (c3 + ABI.accDataLenOffset) 8
        (by
            dsimp only [c3]
            omega) (by
            dsimp only [c3]
            omega)
      exact (readU64_eq_of_memEqRange hK.1 hK.2).symm
    have hKeyKeep : ∀ (k : Nat) (hk : k < 7), k ≠ 0 → k ≠ 1 →
        accKey cs3 (accPtr ACC_MEM_LO specs k) = accKey cs (accPtr ACC_MEM_LO specs k) := fun k hk hk0 hk1 => by
      have hBk := hSlotBnd k hk
      have hP8 : (AccountView.keyPtr (accPtr ACC_MEM_LO specs k)).toNat =
          (accPtr ACC_MEM_LO specs k).toNat + 8 := by
        unfold AccountView.keyPtr
        have : ABI.accKeyOffset.toNat = 8 := rfl
        exact u64_add_toNat_noWrap (by omega)
      have hK := hKeepK k hk hk0 hk1 (AccountView.keyPtr (accPtr ACC_MEM_LO specs k)) 32 (by omega) (by omega)
      exact (readPubkey_eq_of_memEqRange hK.1 hK.2).symm
    refine ⟨?_, ?_, hLen5.trans hLens.2.2.2.2, hLen3.trans hLens.2.2.1, ?_, ?_⟩
    · rw [hCs3Eq]
      exact hFields.2.2.2.2.2
    · rw [hCs3Eq]
      exact hFields.2.2.1
    · rw [hKeyKeep 6 (by decide) (by decide) (by decide)]
      exact hTok6
    · rw [hKeyKeep 5 (by decide) (by decide) (by decide), hKeyKeep 3 (by decide) (by decide) (by decide)]
      exact hNe53
  have hB0 : ACC_MEM_LO.toNat ≤ c0.toNat ∧
      c0.toNat + (specs[0]'(by
          rw [hSLen]
          decide)).stride.toNat ≤ ACC_MEM_LO.toNat + 8 + 7 * 10_496_104 ∧
      88 ≤ (specs[0]'(by
          rw [hSLen]
          decide)).stride.toNat := hSlotBnd 0 (by decide)
  have hB3 : ACC_MEM_LO.toNat ≤ c3.toNat ∧
      c3.toNat + (specs[3]'(by
          rw [hSLen]
          decide)).stride.toNat ≤ ACC_MEM_LO.toNat + 8 + 7 * 10_496_104 ∧
      88 ≤ (specs[3]'(by
          rw [hSLen]
          decide)).stride.toNat := hSlotBnd 3 (by decide)
  have hB4 : ACC_MEM_LO.toNat ≤ c4.toNat ∧
      c4.toNat + (specs[4]'(by
          rw [hSLen]
          decide)).stride.toNat ≤ ACC_MEM_LO.toNat + 8 + 7 * 10_496_104 ∧
      88 ≤ (specs[4]'(by
          rw [hSLen]
          decide)).stride.toNat := hSlotBnd 4 (by decide)
  have hB5 : ACC_MEM_LO.toNat ≤ c5.toNat ∧
      c5.toNat + (specs[5]'(by
          rw [hSLen]
          decide)).stride.toNat ≤ ACC_MEM_LO.toNat + 8 + 7 * 10_496_104 ∧
      88 ≤ (specs[5]'(by
          rw [hSLen]
          decide)).stride.toNat := hSlotBnd 5 (by decide)
  have hB6 : ACC_MEM_LO.toNat ≤ c6.toNat ∧
      c6.toNat + (specs[6]'(by
          rw [hSLen]
          decide)).stride.toNat ≤ ACC_MEM_LO.toNat + 8 + 7 * 10_496_104 ∧
      88 ≤ (specs[6]'(by
          rw [hSLen]
          decide)).stride.toNat := hSlotBnd 6 (by decide)
  have hSeedLo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr c0).toNat := by
    unfold AccountView.keyPtr
    have : ABI.accKeyOffset.toNat = 8 := rfl
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have hSeedNW : (AccountView.keyPtr c0).toNat + 32 < 2 ^ 64 := by
    unfold AccountView.keyPtr
    have : ABI.accKeyOffset.toNat = 8 := rfl
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have hVMax := (G.lens vault (by simp)).2
  have hDMax := (G.lens destTok (by simp)).2
  have hMaxNat : MAX_ACCOUNT_DATA_LEN.toNat = 10_485_760 := rfl
  have hDj53 : spansDisjoint c5 253 c3 253 := by
    have hVFit := G.vFit
    have hDFit := G.dFit
    have hDj : c5.toNat + (specs[5]'(by
        rw [hSLen]
        decide)).stride.toNat ≤ c3.toNat ∨
        c3.toNat + (specs[3]'(by
            rw [hSLen]
            decide)).stride.toNat ≤ c5.toNat :=
      hDisjSlotNat (by decide : 5 < 7) (by decide : 3 < 7) (by decide)
    unfold spansDisjoint
    have h253 : (253 : UInt64).toNat = 253 := rfl
    rw [h253]
    rcases hDj with hl | hr
    · left
      omega
    · right
      omega
  have hSplOut := SplTokenSpecs.tokenTransferCheckedSigned_general_ok
    (defaultCpiHandler_satisfies_cpiPolicyAgave (accKey P percProg))
    hCs3Fields.1 (by
        rw [hCs3Fields.2.1]
        decide) (by
        rw [hCs3Fields.2.1]
        exact Nat.le_refl _)
    hB6.1 (by omega) hCs3Fields.2.2.2.2.1
    hB5.1 (by
        rw [hCs3Fields.2.2.1]
        have := UInt64.le_iff_toNat_le.mp hVMax
        omega)
    hB3.1 (by
        rw [hCs3Fields.2.2.2.1]
        have := UInt64.le_iff_toNat_le.mp hDMax
        omega)
    hB4.1 (by omega) hB5.1 (by omega) hSeedLo hSeedNW hCs3Fields.2.2.2.2.2 hDj53 hSpl
  obtain ⟨_, _, _, _, _, _, hVBal', hDBal', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hGenFrame,
    _, _, _, _, _, _, _⟩ := hSplOut
  have hB1 : ACC_MEM_LO.toNat ≤ c1.toNat ∧
      c1.toNat + (specs[1]'(by
          rw [hSLen]
          decide)).stride.toNat ≤ ACC_MEM_LO.toNat + 8 + 7 * 10_496_104 ∧
      88 ≤ (specs[1]'(by
          rw [hSLen]
          decide)).stride.toNat := hSlotBnd 1 (by decide)
  have hD5 := dataPtr_toNat_of_lt (a := c5) (by omega)
  have hD3 := dataPtr_toNat_of_lt (a := c3) (by omega)
  have hD1 := dataPtr_toNat_of_lt (a := c1) (by omega)
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have hCashC1' : cs'.readU64 (AccountView.dataPtr c1 + poolCashOff kind) =
      cs.readU64 (AccountView.dataPtr c1 + poolCashOff kind) - payout := by
    have hCFit := G.mFit
    have hMcPt : (AccountView.dataPtr c1 + poolCashOff kind).toNat = c1.toNat + 88 + (poolCashOff kind).toNat :=
      u64_add_toNat_noWrap (by omega) |>.trans (by rw [hD1])
    have hC1Eq : cs'.readU64 (AccountView.dataPtr c1 + poolCashOff kind) =
        cs3.readU64 (AccountView.dataPtr c1 + poolCashOff kind) := by
      refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
      unfold inSpan at hx
      refine hGenFrame x (by omega) fun hFt => ?_
      have hDj15 : c1.toNat + (specs[1]'(by
          rw [hSLen]
          decide)).stride.toNat ≤ c5.toNat ∨
          c5.toNat + (specs[5]'(by
              rw [hSLen]
              decide)).stride.toNat ≤ c1.toNat :=
        hDisjSlotNat (by decide : 1 < 7) (by decide : 5 < 7) (by decide)
      have hDj13 : c1.toNat + (specs[1]'(by
          rw [hSLen]
          decide)).stride.toNat ≤ c3.toNat ∨
          c3.toNat + (specs[3]'(by
              rw [hSLen]
              decide)).stride.toNat ≤ c1.toNat :=
        hDisjSlotNat (by decide : 1 < 7) (by decide : 3 < 7) (by decide)
      have h5_64 : (AccountView.dataPtr c5 + 64).toNat = c5.toNat + 152 := by
        rw [u64_add_toNat_noWrap (by
            rw [hD5, h64]
            omega), hD5, h64]
      have h3_64 : (AccountView.dataPtr c3 + 64).toNat = c3.toNat + 152 := by
        rw [u64_add_toNat_noWrap (by
            rw [hD3, h64]
            omega), hD3, h64]
      have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
      have h5_L : (c5 + ABI.accLamportsOffset).toNat = c5.toNat + 72 :=
        u64_add_toNat_noWrap (by omega)
      have h3_L : (c3 + ABI.accLamportsOffset).toNat = c3.toNat + 72 :=
        u64_add_toNat_noWrap (by omega)
      have h65 : (65 : UInt64).toNat = 65 := rfl
      have hVFit := G.vFit
      have hDFit := G.dFit
      unfold SplTokenSpecs.SplTransferFootprintGen inSpan at hFt
      rcases hFt with hFt | hFt | hFt | hFt
      · rcases hDj15 with hl | hr
        · omega
        · omega
      · rcases hDj13 with hl | hr
        · omega
        · omega
      · rcases hDj15 with hl | hr
        · omega
        · omega
      · rcases hDj13 with hl | hr
        · omega
        · omega
    have hC3Eq : cs3.readU64 (AccountView.dataPtr c1 + poolCashOff kind) =
        cs.readU64 (AccountView.dataPtr c1 + poolCashOff kind) - payout := by
      have hC0T : (if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer).toNat + 8 ≤ 136 := by
        split
        · decide
        · decide
      have hD0 := dataPtr_toNat_of_lt (a := c0) (by omega)
      have hDtNW : (AccountView.dataPtr c0 + (if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer)).toNat =
          c0.toNat + 88 + (if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer).toNat :=
        u64_add_toNat_noWrap (by omega) |>.trans (by rw [hD0])
      have hVb : DexOff.vaultBalance.toNat = 88 := rfl
      have hVbNW : (AccountView.dataPtr c0 + DexOff.vaultBalance).toNat = c0.toNat + 176 :=
        u64_add_toNat_noWrap (by omega) |>.trans (by rw [hD0, hVb])
      have hDsz : DexOff.size.toNat = 136 := rfl
      have hDj10 : c1.toNat + (specs[1]'(by
          rw [hSLen]
          decide)).stride.toNat ≤ c0.toNat ∨
          c0.toNat + (specs[0]'(by
              rw [hSLen]
              decide)).stride.toNat ≤ c1.toNat :=
        hDisjSlotNat (by decide : 1 < 7) (by decide : 0 < 7) (by decide)
      have hS0' : 88 + 136 ≤ (specs[0]'(by
          rw [hSLen]
          decide)).stride.toNat := by
        rw [← hDsz]
        exact hS0
      have hDisjA : spansDisjoint (AccountView.dataPtr c0 + DexOff.vaultBalance) 8
          (AccountView.dataPtr c1 + poolCashOff kind) 8 := by
        unfold spansDisjoint
        rcases hDj10 with hl | hr
        · right
          omega
        · left
          omega
      have hDisjB : spansDisjoint
          (AccountView.dataPtr c0 + (if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer)) 8
          (AccountView.dataPtr c1 + poolCashOff kind) 8 := by
        unfold spansDisjoint
        rcases hDj10 with hl | hr
        · right
          omega
        · left
          omega
      rw [hCs3Eq,
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hDisjA,
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hDisjB,
        SvmState.readU64_writeU64_same]
    exact hC1Eq.trans hC3Eq
  have hBalV3 : splBalance cs3 c5 = splBalance cs c5 := by
    have hFit5 := G.vFit
    have h5_64 : (AccountView.dataPtr c5 + SPL_TOKEN_AMOUNT_OFF).toNat = c5.toNat + 152 := by
      have hSpl64 : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
      rw [u64_add_toNat_noWrap (by
          rw [hD5, hSpl64]
          omega), hD5, hSpl64]
    unfold splBalance
    refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
    unfold inSpan at hx
    dsimp only [c5] at h5_64 hx
    exact hOutside01 (by decide : 5 < 7) (by decide) (by decide) x (by omega) (by omega)
  have hBalD3 : splBalance cs3 c3 = splBalance cs c3 := by
    have hFit3 := G.dFit
    have h3_64 : (AccountView.dataPtr c3 + SPL_TOKEN_AMOUNT_OFF).toNat = c3.toNat + 152 := by
      have hSpl64 : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
      rw [u64_add_toNat_noWrap (by
          rw [hD3, hSpl64]
          omega), hD3, hSpl64]
    unfold splBalance
    refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
    unfold inSpan at hx
    dsimp only [c3] at h3_64 hx
    exact hOutside01 (by decide : 3 < 7) (by decide) (by decide) x (by omega) (by omega)
  exact cpi7_pool_pay_readback hHi G wire' hM hResOk (hVBal'.trans (congrArg (· - payout) hBalV3))
    (hDBal'.trans (congrArg (· + payout) hBalD3)) hCashC1'

/-! ### Section 5: End-to-End #82-A Composition (`handleWithdrawK` / `Insurance` / `Buffer`) -/

private theorem rd32 {s t : SvmState} {W : Ptr → Prop} {p : Ptr}
    (h : MemStackOr s t W) (c : Clear W p 4) : t.readU32 p = s.readU32 p :=
  readU32_eq_of_mem_eq_outside (Nat.le_of_lt c.1.2) h fun _ hx hR => c.notStack hx hR

private theorem clear_of_disj {rData pData p : Ptr} {n : Nat}
    (hp : inAccMem p n)
    (hRec : p.toNat + n ≤ rData.toNat ∨ rData.toNat + 136 ≤ p.toNat)
    (hPool : p.toNat + n ≤ (pData + InsPoolOff.totalShares).toNat ∨
      (pData + InsPoolOff.totalShares).toNat + 8 ≤ p.toNat) :
    Clear (Wfoot rData pData) p n := by
  refine ⟨hp, fun x hx hw => ?_⟩
  unfold inSpanNat at hx
  rcases hw with hr | hpo
  · unfold inSpanNat at hr
    omega
  · unfold inSpan at hpo
    have h8 : (8 : UInt64).toNat = 8 := rfl
    omega

private theorem clear_accData {W : Ptr → Prop} {a : AccountView} {s : SvmState} {len : Nat}
    (ha : Clear W a (88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat))
    (hLen : len ≤ (s.readU64 (a + ABI.accDataLenOffset)).toNat)
    {off : UInt64} {m : Nat} (ho : off.toNat + m ≤ len) :
    Clear W (AccountView.dataPtr a + off) m := by
  have hD : AccountView.dataPtr a = a + ABI.accDataOffset := rfl
  rw [hD]
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  exact (ha.sub ABI.accDataOffset len (by omega)).sub off m ho

private theorem clear7_and_acc {kind : UInt8} {s : SvmState}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {amount : UInt64}
    {rData : Ptr}
    (C : CorePoolCpiPremises kind s percProg dex mkt pool destTok mint vault tokProg amount)
    (hPoolMem : inAccMem (AccountView.dataPtr pool) 168)
    (hPoolLen : InsPoolOff.size ≤ s.readU64 (pool + ABI.accDataLenOffset))
    (hRecOut : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      rData.toNat + 136 ≤ a.toNat ∨
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat ≤ rData.toNat)
    (hPoolOut : ∀ a ∈ [dex, mkt, destTok, mint, vault, tokProg],
      (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8 ≤ a.toNat ∨
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat ≤ (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat) :
    (∀ a ∈ [dex, mkt, destTok, mint, vault, tokProg],
      Clear (Wfoot rData (AccountView.dataPtr pool)) a
        (88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat)) ∧
    (∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      Clear (Wfoot rData (AccountView.dataPtr pool)) a 88) ∧
    Clear (Wfoot rData (AccountView.dataPtr pool))
      (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) 8 ∧
    Clear (Wfoot rData (AccountView.dataPtr pool))
      (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) 8 ∧
    Clear (Wfoot rData (AccountView.dataPtr pool))
      (AccountView.dataPtr pool + InsPoolOff.bump) 1 := by
  have hP0 := C.mems pool (by simp)
  have hDpPool : (AccountView.dataPtr pool).toNat = pool.toNat + 88 :=
    dataPtr_toNat_of_lt (a := pool) hP0.2
  have hTotNW : (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat = pool.toNat + 104 := by
    have h16 : InsPoolOff.totalShares.toNat = 16 := rfl
    have hP2 := hPoolMem.2
    rw [u64_add_toNat_noWrap (by omega), hDpPool, h16]
  have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have hAcc6 : ∀ a ∈ [dex, mkt, destTok, mint, vault, tokProg],
      Clear (Wfoot rData (AccountView.dataPtr pool)) a
        (88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat) := fun a ha => by
    have ha7 : a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg] := by
      rcases List.mem_cons.mp ha with rfl | ha
      · simp
      · rcases List.mem_cons.mp ha with rfl | ha
        · simp
        · rcases List.mem_cons.mp ha with rfl | ha
          · simp
          · rcases List.mem_cons.mp ha with rfl | ha
            · simp
            · rcases List.mem_cons.mp ha with rfl | ha
              · simp
              · rw [List.mem_singleton.mp ha]
                simp
    have hMa := C.mems a ha7
    have hDa : a.dataPtr.toNat = a.toNat + 88 := dataPtr_toNat_of_lt (a := a) hMa.2
    have hLa := (C.lens a ha7).1
    have hRo := hRecOut a ha7
    have hPo := hPoolOut a ha
    refine clear_of_disj ⟨hMa.1, by omega⟩ ?_ ?_
    · rcases hRo with hl | hr
      · right
        exact hl
      · left
        omega
    · rcases hPo with hl | hr
      · right
        exact hl
      · left
        omega
  have hPClr : Clear (Wfoot rData (AccountView.dataPtr pool)) pool 88 := by
    have hRo := hRecOut pool (by simp)
    refine clear_of_disj hP0 ?_ (Or.inl (by omega))
    rcases hRo with hl | hr
    · right
      exact hl
    · left
      omega
  have hZeroNat : (0 : UInt64).toNat = 0 := rfl
  have hAcc7 : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      Clear (Wfoot rData (AccountView.dataPtr pool)) a 88 := fun a ha => by
    have ha' := ha
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha'
    have hZ : ∀ n : Nat, (0 : UInt64).toNat + 88 ≤ 88 + n := fun n => by
      rw [hZeroNat]
      exact Nat.le_add_right 88 n
    rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hC := (hAcc6 a (by simp)).sub 0 88 (hZ _)
      rwa [UInt64.add_zero] at hC
    · have hC := (hAcc6 a (by simp)).sub 0 88 (hZ _)
      rwa [UInt64.add_zero] at hC
    · exact hPClr
    · have hC := (hAcc6 a (by simp)).sub 0 88 (hZ _)
      rwa [UInt64.add_zero] at hC
    · have hC := (hAcc6 a (by simp)).sub 0 88 (hZ _)
      rwa [UInt64.add_zero] at hC
    · have hC := (hAcc6 a (by simp)).sub 0 88 (hZ _)
      rwa [UInt64.add_zero] at hC
    · have hC := (hAcc6 a (by simp)).sub 0 88 (hZ _)
      rwa [UInt64.add_zero] at hC
  have hPoolLenNat : 168 ≤ (s.readU64 (pool + ABI.accDataLenOffset)).toNat :=
    UInt64.le_iff_toNat_le.mp hPoolLen
  have hPoolSub : ∀ (off : UInt64) (sz : Nat),
      off.toNat + sz ≤ 168 →
      (off.toNat + sz ≤ 16 ∨ 24 ≤ off.toNat) →
      Clear (Wfoot rData (AccountView.dataPtr pool)) (AccountView.dataPtr pool + off) sz :=
    fun off sz hFit hDis => by
      have hMem := inAcc_sub hPoolMem off sz hFit
      have hNW : (AccountView.dataPtr pool + off).toNat = pool.toNat + 88 + off.toNat := by
        have hP2 := hPoolMem.2
        rw [u64_add_toNat_noWrap (by omega), hDpPool]
      have hRo := hRecOut pool (by simp)
      refine clear_of_disj hMem ?_ (by omega)
      rcases hRo with hl | hr
      · right
        omega
      · left
        omega
  exact ⟨hAcc6, hAcc7,
    hPoolSub InsPoolOff.cooldownSlots 8 (by decide) (by decide),
    hPoolSub InsPoolOff.withdrawDelaySlots 8 (by decide) (by decide),
    hPoolSub InsPoolOff.bump 1 (by decide) (by decide)⟩

private theorem pairwise_disj_cong {s P : SvmState} {l : List AccountView}
    (hLen : ∀ a ∈ l, P.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset))
    (hPw : l.Pairwise fun a b =>
      a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
      b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat) :
    l.Pairwise fun a b =>
      a.toNat + 88 + (P.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
      b.toNat + 88 + (P.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    rcases List.pairwise_cons.mp hPw with ⟨hx, hxs⟩
    refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih (fun a ha => hLen a (List.mem_cons_of_mem _ ha)) hxs⟩
    rw [hLen x List.mem_cons_self, hLen y (List.mem_cons_of_mem _ hy)]
    exact hx y hy

private theorem corePoolCpiPremises_mono {kind : UInt8} {s P : SvmState}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {amount : UInt64}
    {rData : Ptr}
    (hCfg : SameCfg s P)
    (hMem : MemStackOr s P (Wfoot rData (AccountView.dataPtr pool)))
    (C : CorePoolCpiPremises kind s percProg dex mkt pool destTok mint vault tokProg amount)
    (hPoolMem : inAccMem (AccountView.dataPtr pool) 168)
    (hPoolLen : InsPoolOff.size ≤ s.readU64 (pool + ABI.accDataLenOffset))
    (hPercClr : Clear (Wfoot rData (AccountView.dataPtr pool)) percProg.keyPtr 32)
    (hRecOut : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      rData.toNat + 136 ≤ a.toNat ∨
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat ≤ rData.toNat)
    (hPoolOut : ∀ a ∈ [dex, mkt, destTok, mint, vault, tokProg],
      (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8 ≤ a.toNat ∨
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat ≤ (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat) :
    CorePoolCpiPremises kind P percProg dex mkt pool destTok mint vault tokProg amount := by
  obtain ⟨hAcc6, hAcc7, _, _, _⟩ := clear7_and_acc C hPoolMem hPoolLen hRecOut hPoolOut
  have hKey7 : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], accKey P a = accKey s a :=
    fun a ha => rdPk hMem ((hAcc7 a ha).sub ABI.accKeyOffset 32 (by decide))
  have hOwn7 : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], accOwner P a = accOwner s a :=
    fun a ha => rdPk hMem ((hAcc7 a ha).sub ABI.accOwnerOffset 32 (by decide))
  have hLen7 : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      P.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) :=
    fun a ha => rd64 hMem ((hAcc7 a ha).sub ABI.accDataLenOffset 8 (by decide))
  have hPercKey : accKey P percProg = accKey s percProg := rdPk hMem hPercClr
  have hCaDex := hAcc6 dex (by simp)
  have hCaMkt := hAcc6 mkt (by simp)
  have hCaMint := hAcc6 mint (by simp)
  have hCaVault := hAcc6 vault (by simp)
  have hCaDest := hAcc6 destTok (by simp)
  have hDxSz : DexOff.size.toNat = 136 := rfl
  have hMkSz : MktOff.size.toNat = 464 := rfl
  have hDexFit : 136 ≤ (s.readU64 (dex + ABI.accDataLenOffset)).toNat := by
    rw [C.dexLen, hDxSz]
    exact Nat.le_refl _
  have hMktFit : 464 ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat := by
    rw [C.mktLen, hMkSz]
    exact Nat.le_refl _
  have hMintFit : 82 ≤ (s.readU64 (mint + ABI.accDataLenOffset)).toNat := by
    rw [C.mintSz]
    decide
  have hVaultFit : 165 ≤ (s.readU64 (vault + ABI.accDataLenOffset)).toNat := by
    rw [C.vaultSz]
    decide
  have hDestFit : 165 ≤ (s.readU64 (destTok + ABI.accDataLenOffset)).toNat := by
    rw [C.destSz]
    decide
  have hPdaBytes : pdaDerive
      (pda3SeedsBytes TAG_DEX_VAULT (accKey P dex) (P.mem (AccountView.dataPtr dex + DexOff.vaultBump)))
      (pubkeyToBytes (accKey P percProg)) = pubkeyToBytes (accKey P vault) := by
    have hBump : P.mem (AccountView.dataPtr dex + DexOff.vaultBump) =
        s.mem (AccountView.dataPtr dex + DexOff.vaultBump) :=
      rd8 hMem (clear_accData hCaDex hDexFit (by decide))
    rw [hBump, hKey7 dex (by simp), hKey7 vault (by simp), hPercKey]
    exact C.pda
  refine
    { txAlloc := by
        rw [hCfg.alloc]
        exact C.txAlloc
      mems := C.mems
      nodup := by
          rw [List.map_congr_left hKey7]
          exact C.nodup
      lens := fun a ha => by
          rw [hLen7 a ha]
          exact C.lens a ha
      slotsDisj := pairwise_disj_cong hLen7 C.slotsDisj
      dexOwn := by
          rw [hOwn7 dex (by simp), hPercKey]
          exact C.dexOwn
      dexLen := by
          rw [hLen7 dex (by simp)]
          exact C.dexLen
      dexMagic := by
        rw [rd32 hMem (clear_accData hCaDex hDexFit (by decide))]
        exact C.dexMagic
      dexMint := by
        rw [hKey7 mint (by simp), rdPk hMem (clear_accData hCaDex hDexFit (by decide))]
        exact C.dexMint
      dexVault := by
        rw [hKey7 vault (by simp), rdPk hMem (clear_accData hCaDex hDexFit (by decide))]
        exact C.dexVault
      mktOwn := by
          rw [hOwn7 mkt (by simp), hPercKey]
          exact C.mktOwn
      mktLen := by
          rw [hLen7 mkt (by simp)]
          exact C.mktLen
      mktMagic := by
        rw [rd32 hMem (clear_accData hCaMkt hMktFit (by decide))]
        exact C.mktMagic
      mktDex := by
        rw [hKey7 dex (by simp), rdPk hMem (clear_accData hCaMkt hMktFit (by decide))]
        exact C.mktDex
      authNZ := by
        have hAuFit : (poolAuthOff kind).toNat + 32 ≤ 464 := by
          unfold poolAuthOff
          split
          · decide
          · decide
        rw [rdPk hMem (clear_accData hCaMkt hMktFit hAuFit)]
        exact C.authNZ
      authEq := by
        have hAuFit : (poolAuthOff kind).toNat + 32 ≤ 464 := by
          unfold poolAuthOff
          split
          · decide
          · decide
        rw [hKey7 pool (by simp), rdPk hMem (clear_accData hCaMkt hMktFit hAuFit)]
        exact C.authEq
      amtPos := C.amtPos
      cashGe := by
        have hCaFit : (poolCashOff kind).toNat + 8 ≤ 464 := by
          unfold poolCashOff
          split
          · decide
          · decide
        rw [rd64 hMem (clear_accData hCaMkt hMktFit hCaFit)]
        exact C.cashGe
      totGe := by
        have hTotFit : (if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer).toNat + 8 ≤ 136 := by
          split
          · decide
          · decide
        rw [rd64 hMem (clear_accData hCaDex hDexFit hTotFit)]
        exact C.totGe
      vBalGe := by
        rw [rd64 hMem (clear_accData hCaDex hDexFit (by decide))]
        exact C.vBalGe
      tokId := by
          rw [hKey7 tokProg (by simp)]
          exact C.tokId
      vaultSz := by
          rw [hLen7 vault (by simp)]
          exact C.vaultSz
      mintSz := by
          rw [hLen7 mint (by simp)]
          exact C.mintSz
      destSz := by
          rw [hLen7 destTok (by simp)]
          exact C.destSz
      vaultOwn := by
          rw [hOwn7 vault (by simp)]
          exact C.vaultOwn
      mintOwn := by
          rw [hOwn7 mint (by simp)]
          exact C.mintOwn
      destOwn := by
          rw [hOwn7 destTok (by simp)]
          exact C.destOwn
      mintInit := by
        have hR : P.mem (AccountView.dataPtr mint + 45) = s.mem (AccountView.dataPtr mint + 45) :=
          rd8 hMem (clear_accData hCaMint hMintFit (by decide))
        exact hR.trans C.mintInit
      mintDec := by
        have hR1 : P.mem (AccountView.dataPtr mint + 44) = s.mem (AccountView.dataPtr mint + 44) :=
          rd8 hMem (clear_accData hCaMint hMintFit (by decide))
        have hR2 : P.mem (AccountView.dataPtr dex + DexOff.decimals) =
            s.mem (AccountView.dataPtr dex + DexOff.decimals) :=
          rd8 hMem (clear_accData hCaDex hDexFit (by decide))
        exact hR1.trans (C.mintDec.trans hR2.symm)
      vaultInit := by
        have hR : P.mem (AccountView.dataPtr vault + 108) = s.mem (AccountView.dataPtr vault + 108) :=
          rd8 hMem (clear_accData hCaVault hVaultFit (by decide))
        exact hR.trans C.vaultInit
      destInit := by
        have hR : P.mem (AccountView.dataPtr destTok + 108) = s.mem (AccountView.dataPtr destTok + 108) :=
          rd8 hMem (clear_accData hCaDest hDestFit (by decide))
        exact hR.trans C.destInit
      vaultMint := by
        have hR := rdPk hMem (clear_accData hCaVault hVaultFit (off := 0) (by decide))
        rw [UInt64.add_zero] at hR
        rw [hR, hKey7 mint (by simp)]
        exact C.vaultMint
      destMint := by
        have hR := rdPk hMem (clear_accData hCaDest hDestFit (off := 0) (by decide))
        rw [UInt64.add_zero] at hR
        rw [hR, hKey7 mint (by simp)]
        exact C.destMint
      vaultNN := by
        rw [rd32 hMem (clear_accData hCaVault hVaultFit (by decide))]
        exact C.vaultNN
      destNN := by
        rw [rd32 hMem (clear_accData hCaDest hDestFit (by decide))]
        exact C.destNN
      vaultAuth := by
        rw [rdPk hMem (clear_accData hCaVault hVaultFit (by decide)), hKey7 vault (by simp)]
        exact C.vaultAuth
      noDel := by
        rw [rd32 hMem (clear_accData hCaVault hVaultFit (by decide)),
          rdPk hMem (clear_accData hCaVault hVaultFit (by decide)), hKey7 vault (by simp)]
        exact C.noDel
      debit := by
        unfold splBalance
        rw [rd64 hMem (clear_accData hCaVault hVaultFit (by decide))]
        exact C.debit
      credit := by
        unfold splBalance
        rw [rd64 hMem (clear_accData hCaDest hDestFit (by decide))]
        exact C.credit
      pda := hPdaBytes
      offCurve := by
          rw [hKey7 vault (by simp)]
          exact C.offCurve}

private theorem corePoolPayGeom_of_cpiPremises {kind : UInt8} {P : SvmState}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {amount : UInt64}
    (C : CorePoolCpiPremises kind P percProg dex mkt pool destTok mint vault tokProg amount) :
    CorePoolPayGeom kind P dex mkt pool destTok mint vault tokProg :=
  { tokId := C.tokId
    mems := C.mems
    nodup := C.nodup
    lens := C.lens
    slotsDisj := C.slotsDisj
    vFit := by
        rw [C.vaultSz]
        exact Nat.le_refl _
    dFit := by
        rw [C.destSz]
        exact Nat.le_refl _
    mFit := by
      rw [C.mktLen]
      unfold poolCashOff
      split
      · decide
      · decide }

private theorem payFacts_of_cpiPremises {kind : UInt8} {P s : SvmState}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {amount : UInt64}
    (C : CorePoolCpiPremises kind P percProg dex mkt pool destTok mint vault tokProg amount)
    (hLen : ∀ a ∈ [dex, mkt, destTok, mint, vault, tokProg],
      P.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset))
    (hPoolOut : ∀ a ∈ [dex, mkt, destTok, mint, vault, tokProg],
      (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8 ≤ a.toNat ∨
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat ≤ (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat) :
    PayFacts kind P dex mkt pool destTok mint vault tokProg := by
  have hMem7 : ∀ a ∈ [dex, mkt, destTok, mint, vault, tokProg],
      a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg] := fun a ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · simp
    · rcases List.mem_cons.mp ha with rfl | ha
      · simp
      · rcases List.mem_cons.mp ha with rfl | ha
        · simp
        · rcases List.mem_cons.mp ha with rfl | ha
          · simp
          · rcases List.mem_cons.mp ha with rfl | ha
            · simp
            · rw [List.mem_singleton.mp ha]
              simp
  refine
    { lens := fun b hb => by
        have hb7 : b ∈ [dex, mkt, pool, destTok, mint, vault, tokProg] := by
          rcases List.mem_cons.mp hb with rfl | hb
          · simp
          · rcases List.mem_cons.mp hb with rfl | hb
            · simp
            · rw [List.mem_singleton.mp hb]
              simp
        exact C.lens b hb7
      vFit := by
          rw [C.vaultSz]
          decide
      dFit := by
          rw [C.destSz]
          decide
      mFit := by
        rw [C.mktLen]
        unfold poolCashOff
        split
        · decide
        · decide
      poolOut := fun a ha => by
        refine Or.inr ⟨(C.lens a (hMem7 a ha)).1, ?_⟩
        rw [hLen a ha]
        exact hPoolOut a ha }

/-- Complete concrete initial-state hypotheses for an end-to-end #82-A `InsuranceModule.handleWithdrawK`
    execution (zero `CalleeOk`, `PayContract`, `PayPre`, or `PayExtra` hypotheses). -/
structure EndToEndPoolHyps (kind : UInt8) (s : SvmState) (input : Ptr) (n : UInt64)
    (pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView)
    (progId : Ptr) (ix : LeanSVM.ByteSlice) (ins : UInt64) : Prop where
  parsed : Parsed10 s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix
  guards : WdGuards s pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix
  minOk : (if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0).toNat ≤
    wdPayNat s ix pool.dataPtr receipt.dataPtr ins
  room : StackRoom s (96 + 56 + 736 + 1)
  align : s.stackSp.toNat % 8 = 0
  receiptMem : inAccMem (AccountView.dataPtr receipt) 136
  poolHdr : inAccMem pool 88
  poolMem : inAccMem (AccountView.dataPtr pool) 168
  cooled : s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) > 0 →
    (s.readU64 (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot)).toNat +
      (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)).toNat < 2 ^ 64 ∧
    s.readU64 (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot) +
      s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) ≤ s.slot
  delayed : s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) > 0 →
    0 < s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) ∧
    s.readU64 (ix.ptr + 1) ≤ s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) ∧
    s.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot) ≤ s.slot
  mktHdr : inAccMem mkt 88
  mktMem : inAccMem (AccountView.dataPtr mkt) MktOff.size.toNat
  mktPoolDisj : spansDisjoint mkt (88 + MktOff.size) pool (88 + InsPoolOff.size)
  mktOwn : readPubkey s (AccountView.ownerPtr mkt) = readPubkey s percProg.keyPtr
  mktLen : MktOff.size ≤ s.readU64 (mkt + ABI.accDataLenOffset)
  mktMagic : s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET
  mktId : s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) =
    s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId)
  mktCash : s.readU64 (AccountView.dataPtr mkt + poolCashOff kind) = ins
  percMem : inAccMem percProg 88
  handler : ∃ fallback, s.cpiHandler = calleeLinkedProgramCpiHandler (accKey s percProg) Core.dispatch fallback
  link : s.linkedCalleeProgs.contains (pubkeyToBytes (accKey s percProg)) = true
  callerLen : s.callerProgramId.length = 32
  noBase : s.cpiBaselineMem = none
  callerSlots : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], CallerAccount s a
  wDex : (s.readU8 (dex + ABI.accIsWritableOffset) != 0) = true
  wMkt : (s.readU8 (mkt + ABI.accIsWritableOffset) != 0) = true
  wDest : (s.readU8 (destTok + ABI.accIsWritableOffset) != 0) = true
  wVault : (s.readU8 (vault + ABI.accIsWritableOffset) != 0) = true
  wCallerDex : SplTokenSpecs.accCallerWritable s dex = true
  wCallerMkt : SplTokenSpecs.accCallerWritable s mkt = true
  wCallerDest : SplTokenSpecs.accCallerWritable s destTok = true
  wCallerVault : SplTokenSpecs.accCallerWritable s vault = true
  poolPda : pdaDerive (insSeedBytes (poolTag kind) (readPubkey s (AccountView.keyPtr mkt))
      (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots))
      (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots))
      (s.readU8 (AccountView.dataPtr pool + InsPoolOff.bump)))
    s.callerProgramId = pubkeyToBytes (accKey s pool)
  poolOffCurve : ConcreteIsOffCurvePda (accKey s pool)
  recOut : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
    (AccountView.dataPtr receipt).toNat + 136 ≤ a.toNat ∨
    a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat ≤ (AccountView.dataPtr receipt).toNat
  poolOut : ∀ a ∈ [dex, mkt, destTok, mint, vault, tokProg],
    (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8 ≤ a.toNat ∨
    a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat ≤ (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat
  percClear : ((AccountView.dataPtr receipt).toNat + 136 ≤ percProg.keyPtr.toNat ∨
      percProg.keyPtr.toNat + 32 ≤ (AccountView.dataPtr receipt).toNat) ∧
    ((AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8 ≤ percProg.keyPtr.toNat ∨
      percProg.keyPtr.toNat + 32 ≤ (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat)
  coreCpi : ∀ payout : UInt64,
    payout.toNat = wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins →
    payout > 0 →
    CorePoolCpiPremises kind s percProg dex mkt pool destTok mint vault tokProg payout

/-- Initial market facts remain valid across every stack-only frame used before payout. -/
private theorem endToEnd_market {kind : UInt8} {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : EndToEndPoolHyps kind s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins)
    (t : SvmState) (mem : MemStackOr s t (fun _ => False)) :
    wdIns kind percProg mkt (AccountView.dataPtr pool) t = .ok ins t := by
  have cm : Clear (fun _ => False) mkt 88 := ⟨H.mktHdr, fun _ _ h => h⟩
  have cd : Clear (fun _ => False) (AccountView.dataPtr mkt) MktOff.size.toNat :=
    ⟨H.mktMem, fun _ _ h => h⟩
  have cp : Clear (fun _ => False) (AccountView.dataPtr pool) 168 :=
    ⟨H.poolMem, fun _ _ h => h⟩
  have ck : Clear (fun _ => False) percProg 88 := ⟨H.percMem, fun _ _ h => h⟩
  have own : readPubkey t (AccountView.ownerPtr mkt) = readPubkey t percProg.keyPtr := by
    change readPubkey t (mkt + ABI.accOwnerOffset) = readPubkey t (percProg + ABI.accKeyOffset)
    rw [rdPk mem (cm.sub ABI.accOwnerOffset 32 (by decide)),
      rdPk mem (ck.sub ABI.accKeyOffset 32 (by decide))]
    exact H.mktOwn
  have hOwn : pubkeyEq (AccountView.ownerPtr mkt) percProg.keyPtr t = .ok true t :=
    (pubkeyEq_ok_iff ..).mpr ⟨by simp [own], rfl⟩
  have len := rd64 mem (cm.sub ABI.accDataLenOffset 8 (by decide))
  have magic := rd32 mem (cd.sub MktOff.magic 4 (by decide))
  have mid := rd64 mem (cd.sub MktOff.marketId 8 (by decide))
  have pid := rd64 mem (cp.sub InsPoolOff.marketId 8 (by decide))
  have fit : (poolCashOff kind).toNat + 8 ≤ MktOff.size.toNat := by
    unfold poolCashOff
    split
    · decide
    · decide
  have cash := rd64 mem (cd.sub (poolCashOff kind) 8 fit)
  unfold wdIns
  rw [bind_run hOwn]
  simp only [AccountView.dataLen, loadU32, loadU64, rawLoadU32, rawLoadU64,
    bind, SolanaM.bind, pure, len, magic, mid, pid, H.mktMagic, H.mktId]
  simp [H.mktLen, cash, H.mktCash]

private theorem endToEnd_percKeyClear {kind : UInt8} {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : EndToEndPoolHyps kind s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins) :
    Clear (Wfoot (AccountView.dataPtr receipt) (AccountView.dataPtr pool)) percProg.keyPtr 32 := by
  have hKm : inAccMem percProg.keyPtr 32 := by
    have hPm := H.percMem
    have hK8 : percProg.keyPtr = percProg + ABI.accKeyOffset := rfl
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl
    have hKnw : percProg.keyPtr.toNat = percProg.toNat + 8 := by
      rw [hK8]
      exact u64_add_toNat_noWrap (by
          have := hPm.2
          omega)
    exact ⟨by
        have := hPm.1
        omega, by
        have := hPm.2
        omega⟩
  exact clear_of_disj hKm H.percClear.1.symm H.percClear.2.symm

private theorem endToEnd_wdDisjoint {kind : UInt8} {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : EndToEndPoolHyps kind s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins) :
    (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8 ≤ (AccountView.dataPtr receipt).toNat ∨
    (AccountView.dataPtr receipt).toNat + 136 ≤ (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat := by
  have hRo := H.recOut pool (by simp)
  have hPoolLen : 168 ≤ (s.readU64 (pool + ABI.accDataLenOffset)).toNat :=
    UInt64.le_iff_toNat_le.mp H.guards.poolLen
  have hPh := H.poolHdr
  have hPm := H.poolMem
  have h16 : InsPoolOff.totalShares.toNat = 16 := rfl
  have hTotNW : (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat =
      (AccountView.dataPtr pool).toNat + 16 := u64_add_toNat_noWrap (by
          have := hPm.2
          omega)
  have hD0 : pool.toNat + 88 = (AccountView.dataPtr pool).toNat :=
    (dataPtr_toNat_of_lt (a := pool) hPh.2).symm
  rcases hRo with hl | hr
  · right
    omega
  · left
    omega

private theorem endToEnd_payPre {kind : UInt8} {s tE : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : EndToEndPoolHyps kind s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins)
    (K : WdKept (Wfoot (AccountView.dataPtr receipt) (AccountView.dataPtr pool)) 96 s tE)
    (pos : 0 < wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins) :
    PayPre tE kind pool dex mkt destTok mint vault tokProg percProg (AccountView.dataPtr pool)
      (AccountView.dataPtr receipt) (wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins) := by
  have hPayLt : wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _)
      (mulDiv_bound (UInt64.le_iff_toNat_le.mpr (Nat.le_trans
        (UInt64.le_iff_toNat_le.mp H.guards.burnLeCur)
        (UInt64.le_iff_toNat_le.mp H.guards.curLeTot))))
  have h0Nat : (0 : UInt64).toNat = 0 := rfl
  let p0 : UInt64 := UInt64.ofNat (wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins)
  have hp0Nat : p0.toNat = wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins := by
    dsimp only [p0]
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hPayLt]
  have hp0Pos : p0 > 0 := UInt64.lt_iff_toNat_lt.mpr (by omega)
  have Cs := H.coreCpi p0 hp0Nat hp0Pos
  obtain ⟨_, hAcc7, hCd, hDl, hBump⟩ := clear7_and_acc Cs H.poolMem H.guards.poolLen H.recOut H.poolOut
  have hMkKey : Clear (Wfoot (AccountView.dataPtr receipt) (AccountView.dataPtr pool)) (AccountView.keyPtr mkt) 32 :=
    (hAcc7 mkt (by simp)).sub ABI.accKeyOffset 32 (by decide)
  have hRoomE : StackRoom tE (56 + 736 + 1) := by
    have hR : StackRoom s ((56 + 736 + 1) + 96) := H.room.mono (by omega)
    exact K.2.2.room_after hR
  have hBumpEq : tE.readU8 (AccountView.dataPtr pool + InsPoolOff.bump) =
      s.readU8 (AccountView.dataPtr pool + InsPoolOff.bump) := rd8 K.2.1 hBump
  have hStatS : CpiStatic s dex mkt pool destTok mint vault tokProg (AccountView.keyPtr mkt)
      (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)
      (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)
      (s.readU8 (AccountView.dataPtr pool + InsPoolOff.bump)) (poolTag kind) :=
    { mems := Cs.mems
      callerSlots := H.callerSlots
      nodup := Cs.nodup
      wDex := H.wCallerDex
      wMkt := H.wCallerMkt
      wDest := H.wCallerDest
      wVault := H.wCallerVault
      hMk := hMkKey.1
      hCd := hCd.1
      hDl := hDl.1
      callerLen := H.callerLen
      pda := H.poolPda
      offCurve := H.poolOffCurve
      noBase := H.noBase }
  have hStatE : CpiStatic tE dex mkt pool destTok mint vault tokProg (AccountView.keyPtr mkt)
      (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)
      (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)
      (tE.readU8 (AccountView.dataPtr pool + InsPoolOff.bump)) (poolTag kind) := by
    rw [hBumpEq]
    exact hStatS.mono K.1 K.2.1 hAcc7 hMkKey hCd hDl
  have hWrE : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      tE.readU8 (a + ABI.accIsWritableOffset) = s.readU8 (a + ABI.accIsWritableOffset) :=
    fun a ha => rd8 K.2.1 ((hAcc7 a ha).sub ABI.accIsWritableOffset 1 (by decide))
  have hTokE : readPubkey tE (AccountView.keyPtr tokProg) =
      ⟨CPI.TOKEN_PROG_W0, CPI.TOKEN_PROG_W1, CPI.TOKEN_PROG_W2, CPI.TOKEN_PROG_W3⟩ := by
    have hK : accKey tE tokProg = accKey s tokProg :=
      rdPk K.2.1 ((hAcc7 tokProg (by simp)).sub ABI.accKeyOffset 32 (by decide))
    change accKey tE tokProg = _
    rw [hK]
    exact Cs.tokId
  let P := payPre tE dex mkt pool destTok mint vault tokProg
  obtain ⟨cfgP, memP⟩ := payPre_frame tE dex mkt pool destTok mint vault tokProg (hRoomE.mono (by omega))
  have cfgSP : SameCfg s P := cfgP.trans K.1
  have memSP : MemStackOr s P (Wfoot (AccountView.dataPtr receipt) (AccountView.dataPtr pool)) :=
    (K.2.1.trans_union memP).weaken fun _ hx => hx.elim id fun f => f.elim
  have hLenP : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      P.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) :=
    fun a ha => rd64 memSP ((hAcc7 a ha).sub ABI.accDataLenOffset 8 (by decide))
  have hPercClr := endToEnd_percKeyClear H
  have hPercKey : accKey P percProg = accKey s percProg := rdPk memSP hPercClr
  have hSPHi : P.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have h56 : (56 : UInt64).toNat = 56 := rfl
    have hR1 := hRoomE.1
    have hR2 := hRoomE.2
    have hSub : (tE.stackSp - 56).toNat = tE.stackSp.toNat - 56 := u64_sub_toNat_noWrap (by omega)
    change (tE.stackSp - 56).toNat ≤ _
    omega
  obtain ⟨fallback, hHandS⟩ := H.handler
  have hHandP : P.cpiHandler = calleeLinkedProgramCpiHandler (accKey P percProg) Core.dispatch fallback := by
    rw [cfgSP.handler, hHandS, hPercKey]
  refine
    { wDx := by
        rw [hWrE dex (by simp)]
        exact H.wDex
      wMk := by
          rw [hWrE mkt (by simp)]
          exact H.wMkt
      wDt := by
          rw [hWrE destTok (by simp)]
          exact H.wDest
      wVl := by
          rw [hWrE vault (by simp)]
          exact H.wVault
      tok := hTokE
      room := hRoomE
      bump := hBump.1
      static := hStatE
      recOut := fun a ha => by
        refine Or.inr ⟨?_, ?_⟩
        · rw [hLenP a ha]
          exact (Cs.lens a ha).1
        · rw [hLenP a ha]
          exact H.recOut a ha
      callee := fun payout hp => by
        have hPayPos : payout > 0 := UInt64.lt_iff_toNat_lt.mpr (by omega)
        have CsP := H.coreCpi payout hp hPayPos
        have CP := corePoolCpiPremises_mono cfgSP memSP CsP H.poolMem H.guards.poolLen hPercClr H.recOut H.poolOut
        exact core_discharges_CalleeOk hSPHi H.percMem hHandP CP }

private theorem endToEnd_payExtra {kind : UInt8} {s tE : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : EndToEndPoolHyps kind s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins)
    (K : WdKept (Wfoot (AccountView.dataPtr receipt) (AccountView.dataPtr pool)) 96 s tE)
    (pos : 0 < wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins) :
    PayExtra kind tE percProg dex mkt pool destTok mint vault tokProg (AccountView.dataPtr receipt)
      (AccountView.dataPtr pool) (wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins) := by
  have hPayLt : wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _)
      (mulDiv_bound (UInt64.le_iff_toNat_le.mpr (Nat.le_trans
        (UInt64.le_iff_toNat_le.mp H.guards.burnLeCur)
        (UInt64.le_iff_toNat_le.mp H.guards.curLeTot))))
  have h0Nat : (0 : UInt64).toNat = 0 := rfl
  let p0 : UInt64 := UInt64.ofNat (wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins)
  have hp0Nat : p0.toNat = wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins := by
    dsimp only [p0]
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hPayLt]
  have hp0Pos : p0 > 0 := UInt64.lt_iff_toNat_lt.mpr (by omega)
  have Cs := H.coreCpi p0 hp0Nat hp0Pos
  obtain ⟨hAcc6, hAcc7, _, _, _⟩ := clear7_and_acc Cs H.poolMem H.guards.poolLen H.recOut H.poolOut
  have hRoomE : StackRoom tE (56 + 736 + 1) := K.2.2.room_after (H.room.mono (by omega))
  let P := payPre tE dex mkt pool destTok mint vault tokProg
  obtain ⟨cfgP, memP⟩ := payPre_frame tE dex mkt pool destTok mint vault tokProg (hRoomE.mono (by omega))
  have cfgSP : SameCfg s P := cfgP.trans K.1
  have memSP : MemStackOr s P (Wfoot (AccountView.dataPtr receipt) (AccountView.dataPtr pool)) :=
    (K.2.1.trans_union memP).weaken fun _ hx => hx.elim id fun f => f.elim
  have hPercClr := endToEnd_percKeyClear H
  have hPercKey : accKey P percProg = accKey s percProg := rdPk memSP hPercClr
  have hLenP6 : ∀ a ∈ [dex, mkt, destTok, mint, vault, tokProg],
      P.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) := fun a ha => by
    have ha7 : a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg] := by
      rcases List.mem_cons.mp ha with rfl | ha
      · simp
      · rcases List.mem_cons.mp ha with rfl | ha
        · simp
        · rcases List.mem_cons.mp ha with rfl | ha
          · simp
          · rcases List.mem_cons.mp ha with rfl | ha
            · simp
            · rcases List.mem_cons.mp ha with rfl | ha
              · simp
              · rw [List.mem_singleton.mp ha]
                simp
    exact rd64 memSP ((hAcc7 a ha7).sub ABI.accDataLenOffset 8 (by decide))
  have hSPHi : P.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have h56 : (56 : UInt64).toNat = 56 := rfl
    have hR1 := hRoomE.1
    have hR2 := hRoomE.2
    have hSub : (tE.stackSp - 56).toNat = tE.stackSp.toNat - 56 := u64_sub_toNat_noWrap (by omega)
    change (tE.stackSp - 56).toNat ≤ _
    omega
  obtain ⟨fallback, hHandS⟩ := H.handler
  have hHandP : P.cpiHandler = calleeLinkedProgramCpiHandler (accKey P percProg) Core.dispatch fallback := by
    rw [cfgSP.handler, hHandS, hPercKey]
  have CP0 := corePoolCpiPremises_mono cfgSP memSP Cs H.poolMem H.guards.poolLen hPercClr H.recOut H.poolOut
  have hCaVault := hAcc6 vault (by simp)
  have hCaDest := hAcc6 destTok (by simp)
  have hCaMkt := hAcc6 mkt (by simp)
  have hVFit : 165 ≤ (s.readU64 (vault + ABI.accDataLenOffset)).toNat := by
    rw [Cs.vaultSz]
    decide
  have hDFit : 165 ≤ (s.readU64 (destTok + ABI.accDataLenOffset)).toNat := by
    rw [Cs.destSz]
    decide
  have hMFit : 464 ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat := by
    rw [Cs.mktLen]
    decide
  have hCashFit : (poolCashOff kind).toNat + 8 ≤ 464 := by
    unfold poolCashOff
    split
    · decide
    · decide
  refine
    { facts := payFacts_of_cpiPremises CP0 hLenP6 H.poolOut
      contract := fun payout _ =>
        core_discharges_PayContract hSPHi H.percMem hHandP (corePoolPayGeom_of_cpiPremises CP0)
      vBal := clear_accData hCaVault hVFit (by decide)
      dBal := clear_accData hCaDest hDFit (by decide)
      cash := clear_accData hCaMkt hMFit hCashFit
      prog := hPercClr }

/-- **End-to-End Composition (#82-A, generic pool kind)**: under concrete module-level and Core/SPL
    preconditions `EndToEndPoolHyps` (with zero `CalleeOk`, `PayContract`, `PayPre`, or `PayExtra`
    hypotheses), `InsuranceModule.handleWithdrawK` executes constructively, burns receipt & pool shares,
    and when `wdPayNat > 0` dispatches compiled `Percolator.Core.dispatch` → SPL `TransferChecked`, debiting
    vault & market cash and crediting destination by exact `payout`. -/
theorem handleWithdrawK_end_to_end {kind : UInt8} {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : EndToEndPoolHyps kind s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins) :
    WdPayConcl kind s input pool receipt mkt destTok vault ix ins := by
  have hWd : WdHyps kind s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins :=
    { parsed := H.parsed
      guards := H.guards
      minOk := H.minOk
      room := H.room.mono (by omega)
      align := H.align
      receiptMem := H.receiptMem
      poolMem := H.poolMem
      disjoint := endToEnd_wdDisjoint H
      cooled := H.cooled
      delayed := H.delayed
      market := endToEnd_market H
      pay := fun tE K pos => endToEnd_payPre H K pos }
  exact handleWithdrawK_payment_exists hWd (fun tE K pos => endToEnd_payExtra H K pos) H.link

/-- **End-to-End Composition (#82-A Insurance Pool, `kind = 0`)**: zero assumed CPI contracts. -/
theorem handleWithdrawInsurance_end_to_end {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : EndToEndPoolHyps 0 s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins) :
    WdPayConcl 0 s input pool receipt mkt destTok vault ix ins :=
  handleWithdrawK_end_to_end H

/-- **End-to-End Composition (#82-A Buffer Pool, `kind = 1`)**: zero assumed CPI contracts. -/
theorem handleWithdrawBuffer_end_to_end {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : EndToEndPoolHyps 1 s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins) :
    WdPayConcl 1 s input pool receipt mkt destTok vault ix ins :=
  handleWithdrawK_end_to_end H


/-- The module's pool-kind selector composes with the discharged generic withdrawal. -/
theorem handleWithdraw_end_to_end {kind : UInt8} {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : EndToEndPoolHyps kind s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins)
    (kindByte : s.readU8 (pool.dataPtr + InsPoolOff.poolKind) = kind) :
  ∃ sPost, handleWithdraw input s = .ok () sPost ∧
    sPost.readU64 (pool.dataPtr + InsPoolOff.totalShares) =
      s.readU64 (pool.dataPtr + InsPoolOff.totalShares) - s.readU64 (ix.ptr + 1) ∧
    sPost.readU64 (receipt.dataPtr + InsRecOff.shares) =
      s.readU64 (receipt.dataPtr + InsRecOff.shares) - s.readU64 (ix.ptr + 1) ∧
    (0 < wdPayNat s ix pool.dataPtr receipt.dataPtr ins → ∃ payout : UInt64,
      payout.toNat = wdPayNat s ix pool.dataPtr receipt.dataPtr ins ∧
      splBalance sPost destTok = splBalance s destTok + payout ∧
      splBalance sPost vault = splBalance s vault - payout ∧
      sPost.readU64 (mkt.dataPtr + poolCashOff kind) = s.readU64 (mkt.dataPtr + poolCashOff kind) - payout) := by
  obtain ⟨t, run, post⟩ := handleWithdrawK_end_to_end H
  have hn : n ≥ 1 := by
    have h := H.parsed.ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact UInt64.le_trans (by decide : (1 : UInt64) ≤ 10) h.1
  have hl : s.readU64 (pool + ABI.accDataLenOffset) > InsPoolOff.poolKind := by
    have := UInt64.le_iff_toNat_le.mp H.guards.poolLen
    apply UInt64.lt_iff_toNat_lt.mpr
    have e1 : InsPoolOff.size.toNat = 168 := rfl
    have e2 : InsPoolOff.poolKind.toNat = 5 := rfl
    omega
  have peek : peekPoolKind input s = .ok kind s := by
    unfold peekPoolKind
    rw [bind_run H.parsed.parse]
    simp only [AccountView.dataLen, rawLoadU64, bind, SolanaM.bind, hn, hl, decide_true,
      Bool.true_and, ↓reduceIte, loadU8, rawLoadU8, kindByte]
  refine ⟨t, ?_, post⟩
  unfold handleWithdraw
  exact bind_step peek run

end Percolator.Verify.TypedCoreCpiDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCoreCpiDischarge."
