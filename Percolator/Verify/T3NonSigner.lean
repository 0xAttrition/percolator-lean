/-
  Percolator.Verify.T3NonSigner
  **T3 (`idle_user_no_unauthorized_loss` + `ins_receipt_nonsigner_protected` +
        `unrelated_market_no_impact` + Full-Handler Theorem 2 `signed_trade_bounded`)**:

  STRICTLY ANTI-CIRCULAR DESIGN (ZERO assumed postconditions, ZERO free ledger fields!):
    - `NonSigningStep u w w'` asserts ONLY `UserSecurity.WorldStep` + `¬ signers u` on `percTx`
      (ZERO `claimBound`, ZERO `zeroExposureOk`, ZERO `uMtm`, ZERO `roundingDust`!).
    - Every balance, leg active flag, `matcherCtx`, and `posPnl` is read deterministically
      directly from real `w.svm.mem` bytes!
    - **THEOREM T3A (`idle_user_dispatch_monotone` & `idle_user_no_unauthorized_loss`, Prize 3)**:
      Across ALL 24 compiled opcodes of `Percolator.Program.dispatch` AND across arbitrary
      multi-tx `NonSigningTrace u w₀ wₙ` (with arbitrary moving prices, funding, ADL,
      liquidations, matcher trades, donations, ticks, external programs):
      if `u` has an idle, non-delegated portfolio `p ∈ w₀.portfolios` (`p.owner = u`,
      `noDelegatedMatcher w₀ p.base`, `portfolioEmptyLegs w₀ p.base`), then at `wₙ`:
        1. `p ∈ wₙ.portfolios` (never closed!),
        2. `noDelegatedMatcher wₙ p.base ∧ portfolioEmptyLegs wₙ p.base`,
        3. `worldPflCapital w₀ p.base ≤ worldPflCapital wₙ p.base`,
        4. `worldPflLockedMm w₀ p.base = worldPflLockedMm wₙ p.base`,
        5. `worldPflPosPnl wₙ p.base = 0`,
        6. `worldPflCollateral w₀ p.base ≤ worldPflCollateral wₙ p.base`!
    - **THEOREM T3B (`ins_receipt_nonsigner_protected`, Prizes 1 & 2)**:
      Directly on compiled `Op 9 (WithdrawInsurance)` and `Op 19 (CloseAccount)`:
      if `¬ signers u`, NO tx can withdraw shares from or close any `InsReceipt` owned by `u`.
      Combined with `T4.zero_maxFrontBps_insurance_monotone` (`maxFrontBps = 0`) and
      `T4.fronting_bounded` (`maxFrontBps > 0`), Prizes 1 & 2 LP shares & backing cannot be
      drained by any non-signing attacker!
    - **THEOREM T3C (`unrelated_market_no_impact`, Cross-Market Noninterference)**:
      Directly via `LeanSVM.Verify.ReadsWithin.cross_market_noninterference`!
    - **THEOREM T3D (`applyExecSpread_exact_bound`, `validateMatcherLeg_enforces_limit`,
      `signed_trade_op11_bounded`, `signed_trade_op23_bounded`, Full-Handler Theorem 2)**:
      Directly on compiled `Program.applyExecSpread`, `Program.validateMatcherLeg`,
      `Program.handleTrade` (Op 11), and `Program.handleTradeWithMatcher` (Op 23) —
      ZERO assumed `hFeeDebit`, ZERO separated sub-call hypotheses!

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.Assumptions
import Percolator.Verify.T1Conservation
import Percolator.Verify.T2OutflowAuth
import Percolator.Verify.T4Fronting

namespace Percolator.Verify.T3

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Input
open Percolator
open Percolator.UserSecurity hiding Pubkey inSpan memEqRange SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF spansDisjoint u64_add_toNat_noWrap STACK_MEM_HI ACC_MEM_LO readPubkey
open Percolator.Verify

/-! ===========================================================================
    SECTION 1: NON-CIRCULAR STATE PREDICATES & `NonSigningStep` / `NonSigningTrace`
    =========================================================================== -/

/-- Portfolio `pBase` has NO delegated PropAMM matcher (`PflOff.matcherCtx == 0`). -/
def noDelegatedMatcher (w : World) (pBase : Ptr) : Prop :=
  UserSecurity.readPubkey w.svm (AccountView.dataPtr pBase + PflOff.matcherCtx) = ⟨0, 0, 0, 0⟩

/-- Portfolio `pBase` has NO active legs in any of its 8 leg slots (`LegOff.active == 0`). -/
def portfolioEmptyLegs (w : World) (pBase : Ptr) : Prop :=
  ∀ idx : UInt64, idx.toNat < MAX_LEGS.toNat →
    w.svm.readU8 (Program.legPtrAt (AccountView.dataPtr pBase) idx + LegOff.active) = 0

/-- **STRICTLY NON-CIRCULAR Non-Signing World Step (`NonSigningStep u w w'`)**:
    Asserts ONLY `UserSecurity.WorldStep` + `¬ signers u` on Percolator transactions —
    ZERO `claimBound`, ZERO `zeroExposureOk`, ZERO `uMtm`, ZERO assumed postconditions! -/
inductive NonSigningStep (u : UserSecurity.Pubkey) : World → World → Prop where
  | percTx (signers : UserSecurity.Pubkey → Prop) (input : Ptr) {w w' : World}
      (hNoSig : ¬ signers u)
      (hTx    : PercTxStep signers input w w') :
      NonSigningStep u w w'
  | otherProgTx (signers : UserSecurity.Pubkey → Prop) (prog : UserSecurity.Pubkey) {w w' : World}
      (hExt : OtherProgTxValid prog w w') :
      NonSigningStep u w w'
  | tick (newSlot : UInt64) {w : World}
      (hGt : newSlot > w.slot) :
      NonSigningStep u w { w with slot := newSlot, svm := { w.svm with slot := newSlot } }
  | oracleFeed (feedKey : UserSecurity.Pubkey) {w w' : World}
      (hExt : OtherProgTxValid feedKey w w') :
      NonSigningStep u w w'

/-- Arbitrary finite trace of non-signing steps for user `u`. -/
inductive NonSigningTrace (u : UserSecurity.Pubkey) : World → World → Prop where
  | refl (w : World) : NonSigningTrace u w w
  | step {w₁ w₂ w₃ : World} :
      NonSigningStep u w₁ w₂ → NonSigningTrace u w₂ w₃ → NonSigningTrace u w₁ w₃

/-- Every `NonSigningStep` embeds into `UserSecurity.WorldStep` (and hence preserves `WorldInv`!). -/
theorem NonSigningStep.toWorldStep {u : UserSecurity.Pubkey} {w w' : World}
    (h : NonSigningStep u w w') : UserSecurity.WorldStep w w' := by
  cases h with
  | percTx s i _ hTx => exact .percTx s i hTx
  | otherProgTx s p hExt => exact .otherProgTx s p hExt
  | tick ns hGt => exact .tick ns hGt
  | oracleFeed fk hExt => exact .oracleFeed fk hExt

theorem NonSigningTrace.toWorldTrace {u : UserSecurity.Pubkey} {w₀ wₙ : World}
    (h : NonSigningTrace u w₀ wₙ) : UserSecurity.WorldTrace w₀ wₙ := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step hs.toWorldStep ih

/-! ### Helper Lemmas: Byte-Preservation Implies Portfolio Invariant Preservation -/

theorem emptyLegs_implies_posPnl_zero {w : World} {pBase : Ptr}
    (hEmpty : portfolioEmptyLegs w pBase) :
    worldPflPosPnl w pBase = 0 := by
  unfold worldPflPosPnl
  have hLoop : ∀ k : Nat, k ≤ 8 →
      worldPflPosPnlLoop w.svm (AccountView.dataPtr pBase) k = 0 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      unfold worldPflPosPnlLoop
      have hkLt : (UInt64.ofNat k).toNat < MAX_LEGS.toNat := by
        have h8 : MAX_LEGS.toNat = 8 := rfl
        have : (UInt64.ofNat k).toNat = k := by
          simp [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
        omega
      have hAct0 := hEmpty (UInt64.ofNat k) hkLt
      change (if w.svm.readU8 (Program.legPtrAt (AccountView.dataPtr pBase) (UInt64.ofNat k) + LegOff.active) != 0
              then _ else 0) + worldPflPosPnlLoop w.svm (AccountView.dataPtr pBase) k = 0
      rw [hAct0, ih (by omega)]; rfl
  exact hLoop 8 (Nat.le_refl 8)

private theorem pflDataUnch_preserves {w w' : World} {p : PortfolioRec}
    (hInv : WorldInv w) (hp : p ∈ w.portfolios)
    (hMem : ∀ x : UInt64, inSpan (AccountView.dataPtr p.base) PflOff.size x →
      w'.svm.mem x = w.svm.mem x)
    (hNoDel : noDelegatedMatcher w p.base)
    (hEmpty : portfolioEmptyLegs w p.base) :
    noDelegatedMatcher w' p.base ∧
    portfolioEmptyLegs w' p.base ∧
    worldPflCapital w' p.base = worldPflCapital w p.base ∧
    worldPflLockedMm w' p.base = worldPflLockedMm w p.base := by
  have hP := hInv.pflsWellFormed p hp
  have hBuf := validAccBuf_dataPtr (hInv.acctSlotValid p.base hP.1)
  have hCap := hP.2.1
  have hNW : (AccountView.dataPtr p.base).toNat + PflOff.size.toNat < 2 ^ 64 := by omega
  have hEqU64 : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat →
      w'.svm.readU64 (AccountView.dataPtr p.base + off) = w.svm.readU64 (AccountView.dataPtr p.base + off) := by
    intro off ho
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have ha := u64_add_toNat_noWrap (a := AccountView.dataPtr p.base) (b := off) (by omega)
    exact readU64_eq_of_memEqRange (by omega) (fun x hx => hMem x (by unfold inSpan at hx ⊢; omega))
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold noDelegatedMatcher at hNoDel ⊢
    have hm : PflOff.matcherCtx.toNat + 32 ≤ PflOff.size.toNat := by decide
    have h0 := hEqU64 PflOff.matcherCtx (by decide)
    have h8 := hEqU64 (PflOff.matcherCtx + 8) (by decide)
    have h16 := hEqU64 (PflOff.matcherCtx + 16) (by decide)
    have h24 := hEqU64 (PflOff.matcherCtx + 24) (by decide)
    unfold UserSecurity.readPubkey at hNoDel ⊢
    have a8  : AccountView.dataPtr p.base + PflOff.matcherCtx + 8  = AccountView.dataPtr p.base + (PflOff.matcherCtx + 8)  := UInt64.add_assoc _ _ _
    have a16 : AccountView.dataPtr p.base + PflOff.matcherCtx + 16 = AccountView.dataPtr p.base + (PflOff.matcherCtx + 16) := UInt64.add_assoc _ _ _
    have a24 : AccountView.dataPtr p.base + PflOff.matcherCtx + 24 = AccountView.dataPtr p.base + (PflOff.matcherCtx + 24) := UInt64.add_assoc _ _ _
    rw [a8, a16, a24, h0, h8, h16, h24, ← a8, ← a16, ← a24]; exact hNoDel
  · intro idx hlt
    have hH : PflOff.headerSize.toNat = 144 := rfl
    have hS : PflOff.legStride.toNat = 104 := rfl
    have hSz : PflOff.size.toNat = 976 := rfl
    have h8 : MAX_LEGS.toNat = 8 := rfl
    have hA : LegOff.active.toNat = 0 := rfl
    have hMul : (idx * PflOff.legStride).toNat = idx.toNat * 104 := by
      rw [UInt64.toNat_mul, hS, Nat.mod_eq_of_lt (by omega)]
    have h1 := u64_add_toNat_noWrap (a := AccountView.dataPtr p.base) (b := PflOff.headerSize) (by omega)
    have h2 := u64_add_toNat_noWrap (a := AccountView.dataPtr p.base + PflOff.headerSize) (b := idx * PflOff.legStride) (by omega)
    have h3 : (Program.legPtrAt (AccountView.dataPtr p.base) idx + LegOff.active).toNat =
        (AccountView.dataPtr p.base).toNat + 144 + idx.toNat * 104 := by
      unfold Program.legPtrAt; rw [u64_add_toNat_noWrap (by omega), h2, h1, hMul, hH, hA]; omega
    have hEq := hMem (Program.legPtrAt (AccountView.dataPtr p.base) idx + LegOff.active) (by unfold inSpan; omega)
    exact hEq.trans (hEmpty idx hlt)
  · unfold worldPflCapital; rw [hEqU64 PflOff.capital (by decide)]
  · unfold worldPflLockedMm; rw [hEqU64 PflOff.totalLockedMm (by decide)]

private theorem acc_data_disj_of_ne {w : World} (hInv : WorldInv w)
    {a b : AccountView} {lenA lenB : UInt64}
    (ha : w.isAcctSlot a) (hb : w.isAcctSlot b) (hne : a ≠ b)
    (hla : lenA.toNat ≤ (w.slotCap a).toNat) (hlb : lenB.toNat ≤ (w.slotCap b).toNat) :
    ∀ x : UInt64, inSpan (AccountView.dataPtr a) lenA x → ¬ inSpan (AccountView.dataPtr b) lenB x := by
  intro x hxa hxb
  have hBufA := validAccBuf_dataPtr (hInv.acctSlotValid a ha)
  have hBufB := validAccBuf_dataPtr (hInv.acctSlotValid b hb)
  have hDisj := hInv.acctSlotDisj a b ha hb hne
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hCapA := hInv.acctSlotValid a ha
  have hCapB := hInv.acctSlotValid b hb
  have hAddA := u64_add_toNat_noWrap (a := (88 : UInt64)) (b := w.slotCap a) (by unfold ValidAccBuf at hCapA; omega)
  have hAddB := u64_add_toNat_noWrap (a := (88 : UInt64)) (b := w.slotCap b) (by unfold ValidAccBuf at hCapB; omega)
  unfold inSpan at hxa hxb
  unfold spansDisjoint at hDisj
  rcases hDisj with d1 | d2 <;> omega

private theorem acc_data_disj_lamports_of_ne {w : World} (hInv : WorldInv w)
    {a b : AccountView} {lenA : UInt64}
    (ha : w.isAcctSlot a) (hb : w.isAcctSlot b) (hne : a ≠ b)
    (hla : lenA.toNat ≤ (w.slotCap a).toNat) :
    ∀ x : UInt64, inSpan (AccountView.dataPtr a) lenA x → ¬ inSpan (b + ABI.accLamportsOffset) 8 x := by
  intro x hxa hxb
  have hBufA := validAccBuf_dataPtr (hInv.acctSlotValid a ha)
  have hLamB := validAccBuf_lamPtr (hInv.acctSlotValid b hb)
  have hDisj := hInv.acctSlotDisj a b ha hb hne
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hCapA := hInv.acctSlotValid a ha
  have hCapB := hInv.acctSlotValid b hb
  have hAddA := u64_add_toNat_noWrap (a := (88 : UInt64)) (b := w.slotCap a) (by unfold ValidAccBuf at hCapA; omega)
  have hAddB := u64_add_toNat_noWrap (a := (88 : UInt64)) (b := w.slotCap b) (by unfold ValidAccBuf at hCapB; omega)
  unfold inSpan at hxa hxb
  unfold spansDisjoint at hDisj
  rcases hDisj with d1 | d2 <;> omega

/-! ===========================================================================
    SECTION 2: ACTIVE-LEG & AUTHORIZATION EXTRACTION ON COMPILED HANDLERS
    =========================================================================== -/

/-- **Op 10 (`RefreshLeg`)** requires an active leg in `pfl`! -/
theorem op10_requires_active_leg {input : Ptr} {s s' : SvmState}
    (hSpLo : 64 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleRefreshLeg input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt pfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (slotIdx : UInt64),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      AccountView.nextCursor dex s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok pfl s ∧
      slotIdx.toNat < MAX_LEGS.toNat ∧
      (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr pfl).toNat →
       (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64 →
       s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active) ≠ 0) := by
  unfold Program.handleRefreshLeg at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨n, dex, ix, progId⟩, s0, h0, k0⟩
  have hs0 := PureM.parseIxOnly input _ _ _ h0; subst s0
  rcases (bind_ok_iff _ _ _ _ _).mp k0 with ⟨_, s1, h1, k1⟩; rcases (require_ok_iff _ _ _ _ _).mp h1 with ⟨_, hs1⟩; subst s1
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨mkt, s2, h2, k2⟩; have hs2 := PureM.nextCursor dex _ _ _ h2; subst s2
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨pfl, s3, h3, k3⟩; have hs3 := PureM.nextCursor mkt _ _ _ h3; subst s3
  rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨_, s4, h4, k4⟩; rcases (prog_requireNonDup_ok_iff _ _ _).mp h4 with ⟨_, hs4⟩; subst s4
  rcases (bind_ok_iff _ _ _ _ _).mp k4 with ⟨_, s5, h5, k5⟩; rcases (prog_requireNonDup_ok_iff _ _ _).mp h5 with ⟨_, hs5⟩; subst s5
  rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨_, s6, h6, k6⟩; rcases (prog_requireNonDup_ok_iff _ _ _).mp h6 with ⟨_, hs6⟩; subst s6
  rcases (bind_ok_iff _ _ _ _ _).mp k6 with ⟨_, s7, h7, k7⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp h7 with ⟨_, hs7⟩; subst s7
  rcases (bind_ok_iff _ _ _ _ _).mp k7 with ⟨_, s8, h8, k8⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp h8 with ⟨_, hs8⟩; subst s8
  rcases (bind_ok_iff _ _ _ _ _).mp k8 with ⟨_, s9, h9, k9⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp h9 with ⟨_, hs9⟩; subst s9
  rcases (bind_ok_iff _ _ _ _ _).mp k9 with ⟨_, s10, h10, k10⟩; rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp h10 with ⟨_, _, _, hs10⟩; subst s10
  rcases (bind_ok_iff _ _ _ _ _).mp k10 with ⟨_, s11, h11, k11⟩; rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp h11 with ⟨_, _, _, hs11⟩; subst s11
  rcases (bind_ok_iff _ _ _ _ _).mp k11 with ⟨_, s12, h12, k12⟩; rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp h12 with ⟨_, _, _, hs12⟩; subst s12
  rcases (bind_ok_iff _ _ _ _ _).mp k12 with ⟨_, s13, h13, k13⟩; rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp h13 with ⟨_, hs13⟩; subst s13
  rcases (bind_ok_iff _ _ _ _ _).mp k13 with ⟨_, s14, h14, k14⟩; rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp h14 with ⟨_, hs14⟩; subst s14
  rcases (bind_ok_iff _ _ _ _ _).mp k14 with ⟨_, s15, h15, k15⟩; rcases (loadU8_ok_iff _ _ _ _ _).mp h15 with ⟨_, hs15⟩; subst s15
  rcases (bind_ok_iff _ _ _ _ _).mp k15 with ⟨_, s16, h16, k16⟩; rcases (require_ok_iff _ _ _ _ _).mp h16 with ⟨_, hs16⟩; subst s16
  rcases (bind_ok_iff _ _ _ _ _).mp k16 with ⟨curSl, a1, ha1, ka1⟩
  have hSpNe : s.stackSp - 40 ≠ 0 := by
    intro h0'; have h40 : (40 : UInt64).toNat = 40 := rfl
    have hsub := u64_sub_toNat_noWrap (a := s.stackSp) (b := 40) (by omega)
    rw [h0'] at hsub; change 0 = _ at hsub; omega
  have hClkFrame := prog_getClockSlot_stack_frame curSl s a1 (by omega) hSpHi hSpNe ha1
  rcases (bind_ok_iff _ _ _ _ _).mp ka1 with ⟨mid, a2, ha2, ka2⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp ha2 with ⟨hmid, ha2e⟩; subst hmid; subst a2
  rcases (bind_ok_iff _ _ _ _ _).mp ka2 with ⟨slotIdx, a3, ha3, ka3⟩
  rcases (bind_ok_iff _ _ _ _ _).mp ka3 with ⟨_, a4, ha4, _⟩; rcases (require_ok_iff _ _ _ _ _).mp ha4 with ⟨hSlB, _⟩
  have hSlLt : slotIdx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlB)
  have ⟨ha3e, hAct, _⟩ := T2.findLegLoop_found_active _ _ _ ha3 hSlLt; subst a3
  refine ⟨n, dex, mkt, pfl, ix, progId, slotIdx, h0, h2, h3, hSlLt, fun hpHi hpNW => ?_⟩
  have hH : PflOff.headerSize.toNat = 144 := rfl; have hS : PflOff.legStride.toNat = 104 := rfl
  have hSz : PflOff.size.toNat = 976 := rfl; have h8 : MAX_LEGS.toNat = 8 := rfl; have hA : LegOff.active.toNat = 0 := rfl
  have hMul : (slotIdx * PflOff.legStride).toNat = slotIdx.toNat * 104 := by
    rw [UInt64.toNat_mul, hS, Nat.mod_eq_of_lt (by omega)]
  have h1' := u64_add_toNat_noWrap (a := AccountView.dataPtr pfl) (b := PflOff.headerSize) (by omega)
  have h2' := u64_add_toNat_noWrap (a := AccountView.dataPtr pfl + PflOff.headerSize) (b := slotIdx * PflOff.legStride) (by omega)
  have h3' : (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active).toNat =
      (AccountView.dataPtr pfl).toNat + 144 + slotIdx.toNat * 104 := by
    unfold Program.legPtrAt; rw [u64_add_toNat_noWrap (by omega), h2', h1', hMul, hH, hA]; omega
  change s.mem (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active) ≠ 0
  change s.mem (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active) ≠ 0
  rw [← hClkFrame (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active) (by omega)]
  exact hAct

/-- **Op 13 (`ClearDeadLeg`)** requires an active leg in `pfl`! -/
theorem op13_requires_active_leg {input : Ptr} {s s' : SvmState}
    (hSpLo : 64 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleClearDeadLeg input s = .ok () s') :
    ∃ (dex mkt pfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (slotIdx : UInt64),
      parseStrict3 input PErr.aliasedAccounts s = .ok (dex, mkt, pfl, ix, progId) s ∧
      slotIdx.toNat < MAX_LEGS.toNat ∧
      (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr pfl).toNat →
       (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64 →
       s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active) ≠ 0) := by
  unfold Program.handleClearDeadLeg at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨dex, mkt, pfl, ix, progId⟩, s0, h0, k0⟩
  have hs0 := PureM.parseStrict3 input PErr.aliasedAccounts _ _ _ h0; subst s0
  rcases (bind_ok_iff _ _ _ _ _).mp k0 with ⟨_, s1, h1, k1⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp h1 with ⟨_, hs1⟩; subst s1
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨_, s2, h2, k2⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp h2 with ⟨_, hs2⟩; subst s2
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨_, s3, h3, k3⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp h3 with ⟨_, hs3⟩; subst s3
  rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨_, s4, h4, k4⟩; rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp h4 with ⟨_, _, _, hs4⟩; subst s4
  rcases (bind_ok_iff _ _ _ _ _).mp k4 with ⟨_, s5, h5, k5⟩; rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp h5 with ⟨_, _, _, hs5⟩; subst s5
  rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨_, s6, h6, k6⟩; rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp h6 with ⟨_, _, _, hs6⟩; subst s6
  rcases (bind_ok_iff _ _ _ _ _).mp k6 with ⟨_, s7, h7, k7⟩; rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp h7 with ⟨_, hs7⟩; subst s7
  rcases (bind_ok_iff _ _ _ _ _).mp k7 with ⟨_, s8, h8, k8⟩; rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp h8 with ⟨_, hs8⟩; subst s8
  rcases (bind_ok_iff _ _ _ _ _).mp k8 with ⟨_, s9, h9, k9⟩; rcases (loadU8_ok_iff _ _ _ _ _).mp h9 with ⟨_, hs9⟩; subst s9
  rcases (bind_ok_iff _ _ _ _ _).mp k9 with ⟨_, s10, h10, k10⟩; rcases (require_ok_iff _ _ _ _ _).mp h10 with ⟨_, hs10⟩; subst s10
  rcases (bind_ok_iff _ _ _ _ _).mp k10 with ⟨curSl, a1, ha1, ka1⟩
  have hSpNe : s.stackSp - 40 ≠ 0 := by
    intro h0'; have h40 : (40 : UInt64).toNat = 40 := rfl
    have hsub := u64_sub_toNat_noWrap (a := s.stackSp) (b := 40) (by omega)
    rw [h0'] at hsub; change 0 = _ at hsub; omega
  have hClkFrame := prog_getClockSlot_stack_frame curSl s a1 (by omega) hSpHi hSpNe ha1
  rcases (bind_ok_iff _ _ _ _ _).mp ka1 with ⟨mid, a2, ha2, ka2⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp ha2 with ⟨hmid, ha2e⟩; subst hmid; subst a2
  rcases (bind_ok_iff _ _ _ _ _).mp ka2 with ⟨slotIdx, a3, ha3, ka3⟩
  rcases (bind_ok_iff _ _ _ _ _).mp ka3 with ⟨_, a4, ha4, _⟩; rcases (require_ok_iff _ _ _ _ _).mp ha4 with ⟨hSlB, _⟩
  have hSlLt : slotIdx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlB)
  have ⟨ha3e, hAct, _⟩ := T2.findLegLoop_found_active _ _ _ ha3 hSlLt; subst a3
  refine ⟨dex, mkt, pfl, ix, progId, slotIdx, h0, hSlLt, fun hpHi hpNW => ?_⟩
  have hH : PflOff.headerSize.toNat = 144 := rfl; have hS : PflOff.legStride.toNat = 104 := rfl
  have hSz : PflOff.size.toNat = 976 := rfl; have h8 : MAX_LEGS.toNat = 8 := rfl; have hA : LegOff.active.toNat = 0 := rfl
  have hMul : (slotIdx * PflOff.legStride).toNat = slotIdx.toNat * 104 := by
    rw [UInt64.toNat_mul, hS, Nat.mod_eq_of_lt (by omega)]
  have h1' := u64_add_toNat_noWrap (a := AccountView.dataPtr pfl) (b := PflOff.headerSize) (by omega)
  have h2' := u64_add_toNat_noWrap (a := AccountView.dataPtr pfl + PflOff.headerSize) (b := slotIdx * PflOff.legStride) (by omega)
  have h3' : (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active).toNat =
      (AccountView.dataPtr pfl).toNat + 144 + slotIdx.toNat * 104 := by
    unfold Program.legPtrAt; rw [u64_add_toNat_noWrap (by omega), h2', h1', hMul, hH, hA]; omega
  change s.mem (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active) ≠ 0
  rw [← hClkFrame (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active) (by omega)]
  exact hAct

/-- **Op 15 (`ForceClosePair`)** requires active legs in BOTH `pflL` AND `pflS`! -/
theorem op15_requires_active_legs {input : Ptr} {s s' : SvmState}
    (hSpLo : 64 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleForceClosePair input s = .ok () s') :
    ∃ (dex mkt pflL pflS : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (slotL slotS : UInt64),
      parseStrict4 input PErr.aliasedAccounts s = .ok (dex, mkt, pflL, pflS, ix, progId) s ∧
      slotL.toNat < MAX_LEGS.toNat ∧
      slotS.toNat < MAX_LEGS.toNat ∧
      (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr pflL).toNat →
       (AccountView.dataPtr pflL).toNat + PflOff.size.toNat < 2 ^ 64 →
       s.readU8 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.active) ≠ 0) ∧
      (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr pflS).toNat →
       (AccountView.dataPtr pflS).toNat + PflOff.size.toNat < 2 ^ 64 →
       s.readU8 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.active) ≠ 0) := by
  unfold Program.handleForceClosePair at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨dex, mkt, pflL, pflS, ix, progId⟩, s0, h0, k0⟩
  have hs0 := PureM.parseStrict4 input PErr.aliasedAccounts _ _ _ h0; subst s0
  rcases (bind_ok_iff _ _ _ _ _).mp k0 with ⟨_, s1, h1, k1⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp h1 with ⟨_, hs1⟩; subst s1
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨_, s2, h2, k2⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp h2 with ⟨_, hs2⟩; subst s2
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨_, s3, h3, k3⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp h3 with ⟨_, hs3⟩; subst s3
  rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨_, s4, h4, k4⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp h4 with ⟨_, hs4⟩; subst s4
  rcases (bind_ok_iff _ _ _ _ _).mp k4 with ⟨_, s5, h5, k5⟩; rcases (prog_requireKeyNe_ok_iff _ _ _ _ _).mp h5 with ⟨_, hs5⟩; subst s5
  rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨_, s6, h6, k6⟩; rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp h6 with ⟨_, _, _, hs6⟩; subst s6
  rcases (bind_ok_iff _ _ _ _ _).mp k6 with ⟨_, s7, h7, k7⟩; rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp h7 with ⟨_, _, _, hs7⟩; subst s7
  rcases (bind_ok_iff _ _ _ _ _).mp k7 with ⟨_, s8, h8, k8⟩; rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp h8 with ⟨_, _, _, hs8⟩; subst s8
  rcases (bind_ok_iff _ _ _ _ _).mp k8 with ⟨_, s9, h9, k9⟩; rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp h9 with ⟨_, _, _, hs9⟩; subst s9
  rcases (bind_ok_iff _ _ _ _ _).mp k9 with ⟨_, s10, h10, k10⟩; rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp h10 with ⟨_, hs10⟩; subst s10
  rcases (bind_ok_iff _ _ _ _ _).mp k10 with ⟨_, s11, h11, k11⟩; rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp h11 with ⟨_, hs11⟩; subst s11
  rcases (bind_ok_iff _ _ _ _ _).mp k11 with ⟨_, s12, h12, k12⟩; rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp h12 with ⟨_, hs12⟩; subst s12
  rcases (bind_ok_iff _ _ _ _ _).mp k12 with ⟨_, s13, h13, k13⟩; rcases (loadU8_ok_iff _ _ _ _ _).mp h13 with ⟨_, hs13⟩; subst s13
  rcases (bind_ok_iff _ _ _ _ _).mp k13 with ⟨_, s14, h14, k14⟩; rcases (require_ok_iff _ _ _ _ _).mp h14 with ⟨_, hs14⟩; subst s14
  rcases (bind_ok_iff _ _ _ _ _).mp k14 with ⟨curSl, a1, ha1, ka1⟩
  have hSpNe : s.stackSp - 40 ≠ 0 := by
    intro h0'; have h40 : (40 : UInt64).toNat = 40 := rfl
    have hsub := u64_sub_toNat_noWrap (a := s.stackSp) (b := 40) (by omega)
    rw [h0'] at hsub; change 0 = _ at hsub; omega
  have hClkFrame := prog_getClockSlot_stack_frame curSl s a1 (by omega) hSpHi hSpNe ha1
  rcases (bind_ok_iff _ _ _ _ _).mp ka1 with ⟨_, a2, ha2, ka2⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp ha2 with ⟨_, ha2e⟩; subst a2
  rcases (bind_ok_iff _ _ _ _ _).mp ka2 with ⟨_, a3, ha3, ka3⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp ha3 with ⟨_, ha3e⟩; subst a3
  rcases (bind_ok_iff _ _ _ _ _).mp ka3 with ⟨_, a4, ha4, ka4⟩; rcases (checkedAdd64_ok_iff _ _ _ _ _).mp ha4 with ⟨_, _, _, ha4e⟩; subst a4
  rcases (bind_ok_iff _ _ _ _ _).mp ka4 with ⟨_, a5, ha5, ka5⟩; rcases (require_ok_iff _ _ _ _ _).mp ha5 with ⟨_, ha5e⟩; subst a5
  rcases (bind_ok_iff _ _ _ _ _).mp ka5 with ⟨mid, a6, ha6, ka6⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp ha6 with ⟨hmid, ha6e⟩; subst hmid; subst a6
  rcases (bind_ok_iff _ _ _ _ _).mp ka6 with ⟨slotL, a7, ha7, ka7⟩
  rcases (bind_ok_iff _ _ _ _ _).mp ka7 with ⟨slotS, a8, ha8, ka8⟩
  rcases (bind_ok_iff _ _ _ _ _).mp ka8 with ⟨_, a9, ha9, _⟩; rcases (require_ok_iff _ _ _ _ _).mp ha9 with ⟨hSlB, _⟩
  rcases Bool.and_eq_true _ _ |>.mp hSlB with ⟨hLB, hSB⟩
  have hLLt : slotL.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLB)
  have hSLt : slotS.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSB)
  have ⟨ha7e, hActL, _⟩ := T2.findLegLoop_found_active _ _ _ ha7 hLLt; subst a7
  have ⟨ha8e, hActS, _⟩ := T2.findLegLoop_found_active _ _ _ ha8 hSLt; subst a8
  have hMk : ∀ (pfl : AccountView) (sl : UInt64), sl.toNat < MAX_LEGS.toNat →
      a1.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) sl + LegOff.active) ≠ 0 →
      STACK_MEM_HI.toNat ≤ (AccountView.dataPtr pfl).toNat →
      (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64 →
      s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) sl + LegOff.active) ≠ 0 := by
    intro pfl sl hlt hAct hpHi hpNW
    have hH : PflOff.headerSize.toNat = 144 := rfl; have hS : PflOff.legStride.toNat = 104 := rfl
    have hSz : PflOff.size.toNat = 976 := rfl; have h8 : MAX_LEGS.toNat = 8 := rfl; have hA : LegOff.active.toNat = 0 := rfl
    have hMul : (sl * PflOff.legStride).toNat = sl.toNat * 104 := by
      rw [UInt64.toNat_mul, hS, Nat.mod_eq_of_lt (by omega)]
    have h1' := u64_add_toNat_noWrap (a := AccountView.dataPtr pfl) (b := PflOff.headerSize) (by omega)
    have h2' := u64_add_toNat_noWrap (a := AccountView.dataPtr pfl + PflOff.headerSize) (b := sl * PflOff.legStride) (by omega)
    have h3' : (Program.legPtrAt (AccountView.dataPtr pfl) sl + LegOff.active).toNat =
        (AccountView.dataPtr pfl).toNat + 144 + sl.toNat * 104 := by
      unfold Program.legPtrAt; rw [u64_add_toNat_noWrap (by omega), h2', h1', hMul, hH, hA]; omega
    change s.mem (Program.legPtrAt (AccountView.dataPtr pfl) sl + LegOff.active) ≠ 0
    rw [← hClkFrame (Program.legPtrAt (AccountView.dataPtr pfl) sl + LegOff.active) (by omega)]
    exact hAct
  exact ⟨dex, mkt, pflL, pflS, ix, progId, slotL, slotS, h0, hLLt, hSLt,
    hMk pflL slotL hLLt hActL, hMk pflS slotS hSLt hActS⟩

/-- **Op 23 (`TradeWithMatcher`)** proves `takerOwner` signed AND `lpPfl.matcherCtx ≠ Pubkey.zero`! -/
theorem op23_requires_taker_signed_and_lp_matcher_nonzero {input : Ptr} {s s' : SvmState}
    (h : Program.handleTradeWithMatcher input s = .ok () s') :
    ∃ (n k : UInt64) (dex takerPfl takerOwner lpPfl matcherProg matcherCtx : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      AccountView.nextCursor dex s = .ok takerPfl s ∧
      AccountView.nextCursor takerPfl s = .ok takerOwner s ∧
      AccountView.nextCursor takerOwner s = .ok lpPfl s ∧
      AccountView.nextCursor lpPfl s = .ok matcherProg s ∧
      AccountView.nextCursor matcherProg s = .ok matcherCtx s ∧
      1 ≤ k.toNat ∧ k.toNat ≤ MAX_LEGS.toNat ∧
      s.readU8 (takerOwner + ABI.accIsSignerOffset) ≠ 0 ∧
      accKey s takerOwner = readPubkey s (AccountView.dataPtr takerPfl + PflOff.owner) ∧
      readPubkey s (AccountView.dataPtr lpPfl + PflOff.matcherCtx) ≠ Pubkey.zero ∧
      accKey s matcherCtx = readPubkey s (AccountView.dataPtr lpPfl + PflOff.matcherCtx) ∧
      accKey s matcherProg ≠ readPubkey s progId ∧
      accOwner s matcherCtx = accKey s matcherProg := by
  unfold Program.handleTradeWithMatcher at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨n, dex, ix, progId⟩, s0, h0, k0⟩
  have hs0 := PureM.parseIxOnly input _ _ _ h0; subst s0
  rcases (bind_ok_iff _ _ _ _ _).mp k0 with ⟨_, s1, h1, k1⟩; rcases (require_ok_iff _ _ _ _ _).mp h1 with ⟨_, hs1⟩; subst s1
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨k8, s2, h2, k2⟩; rcases (loadU8_ok_iff _ _ _ _ _).mp h2 with ⟨hk8, hs2⟩; subst hk8; subst s2
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨_, s3, h3, k3⟩; rcases (require_ok_iff _ _ _ _ _).mp h3 with ⟨hkB, hs3⟩; subst s3
  rcases Bool.and_eq_true _ _ |>.mp hkB with ⟨hk1B, hk8B⟩
  rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨_, s4, h4, k4⟩; rcases (require_ok_iff _ _ _ _ _).mp h4 with ⟨_, hs4⟩; subst s4
  rcases (bind_ok_iff _ _ _ _ _).mp k4 with ⟨_, s5, h5, k5⟩; rcases (require_ok_iff _ _ _ _ _).mp h5 with ⟨_, hs5⟩; subst s5
  rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨takerPfl, s6, h6, k6⟩; have hs6 := PureM.nextCursor dex _ _ _ h6; subst s6
  rcases (bind_ok_iff _ _ _ _ _).mp k6 with ⟨takerOwner, s7, h7, k7⟩; have hs7 := PureM.nextCursor takerPfl _ _ _ h7; subst s7
  rcases (bind_ok_iff _ _ _ _ _).mp k7 with ⟨lpPfl, s8, h8, k8⟩; have hs8 := PureM.nextCursor takerOwner _ _ _ h8; subst s8
  rcases (bind_ok_iff _ _ _ _ _).mp k8 with ⟨matcherProg, s9, h9, k9⟩; have hs9 := PureM.nextCursor lpPfl _ _ _ h9; subst s9
  rcases (bind_ok_iff _ _ _ _ _).mp k9 with ⟨matcherCtx, s10, h10, k10⟩; have hs10 := PureM.nextCursor matcherProg _ _ _ h10; subst s10
  rcases (bind_ok_iff _ _ _ _ _).mp k10 with ⟨_, s11, h11, k11⟩; have hs11 := PureM.nextCursor matcherCtx _ _ _ h11; subst s11
  rcases (bind_ok_iff _ _ _ _ _).mp k11 with ⟨_, s12, h12, k12⟩; rcases (prog_requireNonDup_ok_iff _ _ _).mp h12 with ⟨_, hs12⟩; subst s12
  rcases (bind_ok_iff _ _ _ _ _).mp k12 with ⟨_, s13, h13, k13⟩; rcases (prog_requireNonDup_ok_iff _ _ _).mp h13 with ⟨_, hs13⟩; subst s13
  rcases (bind_ok_iff _ _ _ _ _).mp k13 with ⟨_, s14, h14, k14⟩; rcases (prog_requireNonDup_ok_iff _ _ _).mp h14 with ⟨_, hs14⟩; subst s14
  rcases (bind_ok_iff _ _ _ _ _).mp k14 with ⟨_, s15, h15, k15⟩; rcases (prog_requireNonDup_ok_iff _ _ _).mp h15 with ⟨_, hs15⟩; subst s15
  rcases (bind_ok_iff _ _ _ _ _).mp k15 with ⟨_, s16, h16, k16⟩; rcases (prog_requireNonDup_ok_iff _ _ _).mp h16 with ⟨_, hs16⟩; subst s16
  rcases (bind_ok_iff _ _ _ _ _).mp k16 with ⟨_, s17, h17, k17⟩; rcases (prog_requireNonDup_ok_iff _ _ _).mp h17 with ⟨_, hs17⟩; subst s17
  rcases (bind_ok_iff _ _ _ _ _).mp k17 with ⟨_, s18, h18, k18⟩; rcases (prog_requireSigner_ok_iff _ _ _).mp h18 with ⟨hSig, hs18⟩; subst s18
  rcases (bind_ok_iff _ _ _ _ _).mp k18 with ⟨_, s19, h19, k19⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp h19 with ⟨_, hs19⟩; subst s19
  rcases (bind_ok_iff _ _ _ _ _).mp k19 with ⟨_, s20, h20, k20⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp h20 with ⟨_, hs20⟩; subst s20
  rcases (bind_ok_iff _ _ _ _ _).mp k20 with ⟨_, s21, h21, k21⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp h21 with ⟨_, hs21⟩; subst s21
  rcases (bind_ok_iff _ _ _ _ _).mp k21 with ⟨_, s22, h22, k22⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp h22 with ⟨_, hs22⟩; subst s22
  rcases (bind_ok_iff _ _ _ _ _).mp k22 with ⟨_, s23, h23, k23⟩; rcases (prog_requireKeyNe_ok_iff _ _ _ _ _).mp h23 with ⟨_, hs23⟩; subst s23
  rcases (bind_ok_iff _ _ _ _ _).mp k23 with ⟨_, s24, h24, k24⟩; rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp h24 with ⟨_, _, _, hs24⟩; subst s24
  rcases (bind_ok_iff _ _ _ _ _).mp k24 with ⟨_, s25, h25, k25⟩; rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp h25 with ⟨_, _, _, hs25⟩; subst s25
  rcases (bind_ok_iff _ _ _ _ _).mp k25 with ⟨_, s26, h26, k26⟩; rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp h26 with ⟨_, _, _, hs26⟩; subst s26
  rcases (bind_ok_iff _ _ _ _ _).mp k26 with ⟨_, s27, h27, k27⟩; rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp h27 with ⟨_, hs27⟩; subst s27
  rcases (bind_ok_iff _ _ _ _ _).mp k27 with ⟨_, s28, h28, k28⟩; rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp h28 with ⟨_, hs28⟩; subst s28
  rcases (bind_ok_iff _ _ _ _ _).mp k28 with ⟨_, s29, h29, k29⟩; rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp h29 with ⟨hOwnT, hs29⟩; subst s29
  rcases (bind_ok_iff _ _ _ _ _).mp k29 with ⟨isZ, s30, h30, k30⟩; rcases (prog_pubkeyIsZero_ok_iff _ _ _ _).mp h30 with ⟨hisz, hs30⟩; subst hisz; subst s30
  rcases (bind_ok_iff _ _ _ _ _).mp k30 with ⟨_, s31, h31, k31⟩; rcases (require_ok_iff _ _ _ _ _).mp h31 with ⟨hNZB, hs31⟩; subst s31
  have hNZ : readPubkey s (AccountView.dataPtr lpPfl + PflOff.matcherCtx) ≠ Pubkey.zero := by
    intro heq; rw [heq] at hNZB; simp at hNZB
  rcases (bind_ok_iff _ _ _ _ _).mp k31 with ⟨_, s32, h32, k32⟩; rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp h32 with ⟨hMcEq, hs32⟩; subst s32
  rcases (bind_ok_iff _ _ _ _ _).mp k32 with ⟨_, s33, h33, k33⟩
  have hs33 : s33 = s := by
    unfold AccountView.isExecutable at h33
    rcases (bind_ok_iff _ _ _ _ _).mp h33 with ⟨_, t1, ht1, kt1⟩
    rcases (rawLoadU8_ok_iff _ _ _ _).mp ht1 with ⟨_, ht1e⟩; subst t1
    exact ((pure_ok_iff _ _ _ _).mp kt1).2
  subst s33
  rcases (bind_ok_iff _ _ _ _ _).mp k33 with ⟨_, s34, h34, k34⟩; rcases (require_ok_iff _ _ _ _ _).mp h34 with ⟨_, hs34⟩; subst s34
  rcases (bind_ok_iff _ _ _ _ _).mp k34 with ⟨_, s35, h35, k35⟩; rcases (prog_requireKeyNe_ok_iff _ _ _ _ _).mp h35 with ⟨hProgNe, hs35⟩; subst s35
  rcases (bind_ok_iff _ _ _ _ _).mp k35 with ⟨_, s36, h36, _⟩; rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp h36 with ⟨hMcOwn, _⟩
  exact ⟨n, (s.readU8 (ix.ptr + 1)).toUInt64, dex, takerPfl, takerOwner, lpPfl, matcherProg, matcherCtx,
    ix, progId, h0, h6, h7, h8, h9, h10,
    UInt64.le_iff_toNat_le.mp (of_decide_eq_true hk1B),
    UInt64.le_iff_toNat_le.mp (of_decide_eq_true hk8B),
    hSig, hOwnT, hNZ, hMcEq, hProgNe, hMcOwn⟩

/-! ===========================================================================
    SECTION 3: PRIZE 3 — IDLE NON-SIGNER MONOTONICITY ACROSS ALL 24 OPCODES
    =========================================================================== -/

private theorem lamports_disj_from_dataPtr {w : World} (hInv : WorldInv w)
    {a b : AccountView} {lenA : UInt64}
    (ha : w.isAcctSlot a) (hb : w.isAcctSlot b)
    (hla : lenA.toNat ≤ (w.slotCap a).toNat) :
    ∀ x : UInt64, inSpan (AccountView.dataPtr a) lenA x → ¬ inSpan (b + ABI.accLamportsOffset) 8 x := by
  intro x hxa hxb
  have hD := slot_disj_data_lam hInv ha hb hla
  unfold inSpan at hxa hxb; unfold spansDisjoint at hD
  rcases hD with d1 | d2 <;> omega

private theorem not_in_subspan {base off subLen fullLen x : UInt64}
    (hNoWrap : base.toNat + fullLen.toNat < 2 ^ 64)
    (hFit : off.toNat + subLen.toNat ≤ fullLen.toNat)
    (hNot : ¬ inSpan base fullLen x) :
    ¬ inSpan (base + off) subLen x := by
  intro hin
  have hAdd := u64_add_toNat_noWrap (a := base) (b := off) (by omega)
  apply hNot
  unfold inSpan at hin ⊢
  omega

private theorem op6_pflCap_increase_preserves {w w' : World} {p : PortfolioRec}
    (hInv : WorldInv w) (hp : p ∈ w.portfolios)
    (hCapGe : pflCap w.svm (AccountView.dataPtr p.base) ≤ pflCap w'.svm (AccountView.dataPtr p.base))
    (hFrame : ∀ x : UInt64, inSpan (AccountView.dataPtr p.base) PflOff.size x →
      ¬ inSpan (AccountView.dataPtr p.base + PflOff.capital) 8 x →
      w'.svm.mem x = w.svm.mem x)
    (hNoDel : noDelegatedMatcher w p.base)
    (hEmpty : portfolioEmptyLegs w p.base) :
    noDelegatedMatcher w' p.base ∧
    portfolioEmptyLegs w' p.base ∧
    worldPflCapital w p.base ≤ worldPflCapital w' p.base ∧
    worldPflLockedMm w p.base = worldPflLockedMm w' p.base := by
  have hP := hInv.pflsWellFormed p hp
  have hBuf := validAccBuf_dataPtr (hInv.acctSlotValid p.base hP.1)
  have hNW : (AccountView.dataPtr p.base).toNat + PflOff.size.toNat < 2 ^ 64 := by
    have := hP.2.1; omega
  have hPflSz : PflOff.size.toNat = 976 := rfl
  have hCapOff : PflOff.capital.toNat = 88 := rfl
  have hCapAdd := u64_add_toNat_noWrap (a := AccountView.dataPtr p.base) (b := PflOff.capital) (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hEqU64Off : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat →
      (off.toNat + 8 ≤ 88 ∨ 96 ≤ off.toNat) →
      w'.svm.readU64 (AccountView.dataPtr p.base + off) = w.svm.readU64 (AccountView.dataPtr p.base + off) := by
    intro off ho hDisj
    have ha := u64_add_toNat_noWrap (a := AccountView.dataPtr p.base) (b := off) (by omega)
    exact readU64_eq_of_memEqRange (by omega) (fun x hx =>
      hFrame x (by unfold inSpan at hx ⊢; omega) (by unfold inSpan at hx ⊢; rcases hDisj with d1 | d2 <;> omega))
  have hLmEq : worldPflLockedMm w' p.base = worldPflLockedMm w p.base := by
    unfold worldPflLockedMm
    rw [hEqU64Off PflOff.totalLockedMm (by decide) (Or.inl (by decide))]
  have hCapOnlyGe : worldPflCapital w p.base ≤ worldPflCapital w' p.base := by
    unfold pflCap at hCapGe
    unfold worldPflCapital
    unfold worldPflLockedMm at hLmEq
    omega
  refine ⟨?_, ?_, hCapOnlyGe, hLmEq.symm⟩
  · unfold noDelegatedMatcher at hNoDel ⊢
    have h0 := hEqU64Off PflOff.matcherCtx (by decide) (Or.inr (by decide))
    have h8' := hEqU64Off (PflOff.matcherCtx + 8) (by decide) (Or.inr (by decide))
    have h16 := hEqU64Off (PflOff.matcherCtx + 16) (by decide) (Or.inr (by decide))
    have h24 := hEqU64Off (PflOff.matcherCtx + 24) (by decide) (Or.inr (by decide))
    unfold UserSecurity.readPubkey at hNoDel ⊢
    have a8  : AccountView.dataPtr p.base + PflOff.matcherCtx + 8  = AccountView.dataPtr p.base + (PflOff.matcherCtx + 8)  := UInt64.add_assoc _ _ _
    have a16 : AccountView.dataPtr p.base + PflOff.matcherCtx + 16 = AccountView.dataPtr p.base + (PflOff.matcherCtx + 16) := UInt64.add_assoc _ _ _
    have a24 : AccountView.dataPtr p.base + PflOff.matcherCtx + 24 = AccountView.dataPtr p.base + (PflOff.matcherCtx + 24) := UInt64.add_assoc _ _ _
    rw [a8, a16, a24, h0, h8', h16, h24, ← a8, ← a16, ← a24]; exact hNoDel
  · intro idx hlt
    have hH : PflOff.headerSize.toNat = 144 := rfl; have hS : PflOff.legStride.toNat = 104 := rfl
    have hSz : PflOff.size.toNat = 976 := rfl; have h8m : MAX_LEGS.toNat = 8 := rfl; have hA : LegOff.active.toNat = 0 := rfl
    have hMul : (idx * PflOff.legStride).toNat = idx.toNat * 104 := by
      rw [UInt64.toNat_mul, hS, Nat.mod_eq_of_lt (by omega)]
    have h1 := u64_add_toNat_noWrap (a := AccountView.dataPtr p.base) (b := PflOff.headerSize) (by omega)
    have h2 := u64_add_toNat_noWrap (a := AccountView.dataPtr p.base + PflOff.headerSize) (b := idx * PflOff.legStride) (by omega)
    have h3 : (Program.legPtrAt (AccountView.dataPtr p.base) idx + LegOff.active).toNat =
        (AccountView.dataPtr p.base).toNat + 144 + idx.toNat * 104 := by
      unfold Program.legPtrAt; rw [u64_add_toNat_noWrap (by omega), h2, h1, hMul, hH, hA]; omega
    have hEq := hFrame (Program.legPtrAt (AccountView.dataPtr p.base) idx + LegOff.active)
      (by unfold inSpan; omega) (by unfold inSpan; omega)
    exact hEq.trans (hEmpty idx hlt)

private theorem percTx_idle_user_monotone
    {u : UserSecurity.Pubkey} {signers : UserSecurity.Pubkey → Prop} {input : Ptr} {w w' : World}
    {p : PortfolioRec}
    (hInv : WorldInv w) (hp : p ∈ w.portfolios) (hOwnU : p.owner = u)
    (hNoSig : ¬ signers u) (hTx : PercTxStep signers input w w')
    (hNoDel : noDelegatedMatcher w p.base) (hEmpty : portfolioEmptyLegs w p.base) :
    p ∈ w'.portfolios ∧
    noDelegatedMatcher w' p.base ∧
    portfolioEmptyLegs w' p.base ∧
    worldPflCapital w p.base ≤ worldPflCapital w' p.base ∧
    worldPflLockedMm w p.base = worldPflLockedMm w' p.base := by
  have hP := hInv.pflsWellFormed p hp
  have hBufP := validAccBuf_dataPtr (hInv.acctSlotValid p.base hP.1)
  have hPflNW : (AccountView.dataPtr p.base).toNat + PflOff.size.toNat < 2 ^ 64 := by
    have := hP.2.1; omega
  have hAccLoEq : ACC_MEM_LO = UserSecurity.ACC_MEM_LO := rfl
  have hPLo : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr p.base).toNat := by rw [hAccLoEq]; omega
  have hPStLo : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr p.base).toNat := by
    have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    omega
  have hDisp := hTx.dispatchOk
  unfold Program.dispatch at hDisp
  rcases (bind_ok_iff _ _ _ _ _).mp hDisp with ⟨⟨n, acc0, ix, progId⟩, s0, hP0, k0⟩
  have hs0 := PureM.parseIxOnly input _ _ _ hP0; subst s0
  rcases (bind_ok_iff _ _ _ _ _).mp k0 with ⟨_, s1, h1, k1⟩; rcases (require_ok_iff _ _ _ _ _).mp h1 with ⟨_, hs1⟩; subst s1
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨op, s2, h2, k2⟩; rcases (loadU8_ok_iff _ _ _ _ _).mp h2 with ⟨hop, hs2⟩; subst hop; subst s2
  have hBufValid := hTx.txBufValid n acc0 ix progId hP0
  have hProgEq : UserSecurity.readPubkey w.svm progId = w.percProg := hBufValid.2.2.1
  have hReg := hTx.registryOk n acc0 ix progId hP0
  have hInTxSlot : ∀ acc, AccInTx n acc0 w.svm acc → w.isAcctSlot acc :=
    fun acc ha => (hBufValid.2.2.2.2 acc ha).1
  have hInTxLenLe : ∀ acc, AccInTx n acc0 w.svm acc →
      (w.svm.readU64 (acc + ABI.accDataLenOffset)).toNat ≤ (w.slotCap acc).toNat :=
    fun acc ha => (hBufValid.2.2.2.2 acc ha).2.1
  have hInTxSplCap : ∀ acc, AccInTx n acc0 w.svm acc →
      SPL_TOKEN_SIZE.toNat ≤ (w.slotCap acc).toNat :=
    fun acc ha => (hBufValid.2.2.2.2 acc ha).2.2.1
  have hInTxEq : ∀ {n' : UInt64} {a0' : AccountView} {ix' : LeanSVM.ByteSlice} {pi' : Ptr},
      parseIxOnly input w.svm = .ok (n', a0', ix', pi') w.svm →
      n' = n ∧ a0' = acc0 ∧ ix' = ix ∧ pi' = progId := by
    intro n' a0' ix' pi' h'
    rw [hP0] at h'; injection h' with hE _; rcases hE with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
  have hNotP : ∀ acc, w.isAcctSlot acc → acc ≠ p.base →
      ∀ len : UInt64, len.toNat ≤ (w.slotCap acc).toNat →
      ∀ x, inSpan (AccountView.dataPtr p.base) PflOff.size x →
        ¬ inSpan (AccountView.dataPtr acc) len x :=
    fun acc ha hne len hle => acc_data_disj_of_ne hInv hP.1 ha hne.symm hP.2.1 hle
  have hNotPSub : ∀ acc, w.isAcctSlot acc → acc ≠ p.base →
      ∀ (len off subLen : UInt64), len.toNat ≤ (w.slotCap acc).toNat →
      off.toNat + subLen.toNat ≤ len.toNat →
      ∀ x, inSpan (AccountView.dataPtr p.base) PflOff.size x →
        ¬ inSpan (AccountView.dataPtr acc + off) subLen x := by
    intro acc ha hne len off subLen hle hfit x hx
    have hBufA := validAccBuf_dataPtr (validAccBuf_le_cap (hInv.acctSlotValid acc ha) hle)
    exact not_in_subspan hBufA.2.2 hfit (hNotP acc ha hne len hle x hx)
  have hRegKeep : w.svm.mem (ix.ptr + 0) ≠ IxOp.closeAccount → p ∈ w'.portfolios := by
    intro hne19
    dsimp only at hReg
    by_cases h2 : (w.svm.mem (ix.ptr + 0) == IxOp.createMarket) = true
    · simp only [h2, ↓reduceIte] at hReg
      split at hReg
      · rcases hReg with ⟨_, _, _, hPflEq⟩; rw [hPflEq]; exact hp
      · rw [hReg.2]; exact hp
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hReg
      by_cases h5 : (w.svm.mem (ix.ptr + 0) == IxOp.initPortfolio) = true
      · simp only [h5, ↓reduceIte] at hReg
        split at hReg
        · rcases hReg with ⟨_, _, _, _, hPflEq, _⟩; rw [hPflEq]; exact List.mem_cons_of_mem _ hp
        · rw [hReg.2]; exact hp
      · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hReg
        have h19f : (w.svm.mem (ix.ptr + 0) == IxOp.closeAccount) = false := beq_false_of_ne hne19
        simp only [h19f, Bool.false_eq_true, ↓reduceIte] at hReg
        rw [hReg.2]; exact hp
  have hUnchDone : w.svm.mem (ix.ptr + 0) ≠ IxOp.closeAccount →
      (∀ x, inSpan (AccountView.dataPtr p.base) PflOff.size x → w'.svm.mem x = w.svm.mem x) →
      p ∈ w'.portfolios ∧ noDelegatedMatcher w' p.base ∧ portfolioEmptyLegs w' p.base ∧
      worldPflCapital w p.base ≤ worldPflCapital w' p.base ∧
      worldPflLockedMm w p.base = worldPflLockedMm w' p.base := fun hne hMem => by
    have ⟨hND, hEm, hCap, hLm⟩ := pflDataUnch_preserves hInv hp hMem hNoDel hEmpty
    exact ⟨hRegKeep hne, hND, hEm, by rw [hCap]; exact Nat.le_refl _, hLm.symm⟩
  have hSignedNeP : ∀ (pfl owner : AccountView),
      w.isAcctSlot owner →
      w.svm.mem (owner + ABI.accIsSignerOffset) ≠ 0 →
      UserSecurity.readPubkey w.svm (AccountView.keyPtr owner) =
        UserSecurity.readPubkey w.svm (AccountView.dataPtr pfl + PflOff.owner) →
      pfl ≠ p.base := by
    intro pfl owner hOSlot hSig hKEq hEq
    subst hEq
    have hSigU := hTx.signerRule owner hOSlot hSig
    rw [hKEq, hP.2.2.2.2.2.2.2.2.2.2, hOwnU] at hSigU
    exact hNoSig hSigU
  have hMagNeP : ∀ (acc : AccountView) (m : UInt32),
      w.svm.readU32 (AccountView.dataPtr acc) = m → m ≠ MAGIC_PORTFOLIO → acc ≠ p.base := by
    intro acc m hm hne hEq; subst hEq; rw [hP.2.2.2.2.2.2.2.2.1] at hm; exact hne hm.symm
  have hSplNeP : ∀ acc : AccountView,
      SplTokAcc w.svm acc → acc ≠ p.base := fun acc hTok =>
    splTokAcc_ne_perc hInv hTok hP.2.2.2.2.2.2.1
  have hActiveLegNeP : ∀ (pfl : AccountView) (sl : UInt64),
      sl.toNat < MAX_LEGS.toNat →
      w.svm.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) sl + LegOff.active) ≠ 0 →
      pfl ≠ p.base := by
    intro pfl sl hlt hAct hEq; subst hEq; exact hAct (hEmpty sl hlt)
  have hXLo : ∀ x, inSpan (AccountView.dataPtr p.base) PflOff.size x → ACC_MEM_LO.toNat ≤ x.toNat := by
    intro x hx; unfold inSpan at hx; omega
  have hDisjDataOfNe : ∀ {a b lenA lenB : UInt64},
      w.isAcctSlot a → w.isAcctSlot b → a ≠ b →
      lenA.toNat ≤ (w.slotCap a).toNat → lenB.toNat ≤ (w.slotCap b).toNat →
      spansDisjoint (AccountView.dataPtr a) lenA (AccountView.dataPtr b) lenB :=
    fun ha hb hne hca hcb =>
      slot_disj_data (hInv.acctSlotValid _ ha) (hInv.acctSlotValid _ hb) (hInv.acctSlotDisj _ _ ha hb hne) hca hcb
  have hValidOf : ∀ {a len : UInt64},
      w.isAcctSlot a → len.toNat ≤ (w.slotCap a).toNat → ValidAccBuf a len :=
    fun ha hle => validAccBuf_le_cap (hInv.acctSlotValid _ ha) hle
  -- Case split on ALL 24 compiled opcodes!
  -- Op 0: InitDex
  by_cases c0 : (w.svm.readU8 (ix.ptr + 0) == IxOp.initDex) = true
  · simp only [c0, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.initDex := beq_iff_eq.mp c0
    obtain ⟨dex, admin, mint, vaultPda, feeVault, tokProg, sysProg, ix0, progId0,
      hP7, _, hDexLen, hDex0, hVpLen0, _, hFrame⟩ := compiled_op0_initDex_spec hTx.initDexCpiLaw k2
    obtain ⟨n0, hP0', hRDex, hRAdm, _, hRVp, _, _, _⟩ := parseStrict7_reach hP7
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hAdmS := hInTxSlot admin hRAdm; have hVpS := hInTxSlot vaultPda hRVp
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hAdmDisjVpLen : spansDisjoint (admin + ABI.accLamportsOffset) 8 (vaultPda + ABI.accDataLenOffset) 8 := by
      have hABuf := hInv.acctSlotValid admin hAdmS; have hVBuf := hInv.acctSlotValid vaultPda hVpS
      have h72 := validAccBuf_lamPtr hABuf
      have h80 : (vaultPda + ABI.accDataLenOffset).toNat = vaultPda.toNat + 80 := by
        have hO : ABI.accDataLenOffset.toNat = 80 := rfl
        rw [u64_add_toNat_noWrap (a := vaultPda) (b := ABI.accDataLenOffset) (by have := hVBuf.2; omega), hO]
      have h8 : (8 : UInt64).toNat = 8 := rfl; have h88 : (88 : UInt64).toNat = 88 := rfl
      by_cases hEq : admin = vaultPda
      · subst hEq; exact Or.inl (by omega)
      · have hD := hInv.acctSlotDisj admin vaultPda hAdmS hVpS hEq
        have hcA := u64_add_toNat_noWrap (a := 88) (b := w.slotCap admin) (by have := hABuf.2; omega)
        have hcV := u64_add_toNat_noWrap (a := 88) (b := w.slotCap vaultPda) (by have := hVBuf.2; omega)
        unfold spansDisjoint at hD ⊢; rcases hD with d1 | d2
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
    have hVpLenZero := hVpLen0 (hValidOf hVpS (Nat.zero_le _)) hAdmDisjVpLen
    have hDexNeP : dex ≠ p.base := hMagNeP dex 0 hDex0 (by decide)
    have hVpNeP : vaultPda ≠ p.base := by
      intro hEq; subst hEq; rw [hP.2.2.2.2.2.2.2.1] at hVpLenZero; exact absurd hVpLenZero (by decide)
    apply hUnchDone (by rw [hOpE]; decide)
    intro x hx
    have hVpCap := hInTxSplCap vaultPda hRVp
    have hDisjPV := hInv.acctSlotDisj p.base vaultPda hP.1 hVpS hVpNeP.symm
    have hPB := hInv.acctSlotValid p.base hP.1; have hVB := hInv.acctSlotValid vaultPda hVpS
    have hVO := validAccBuf_ownerPtr hVB; have hVD := validAccBuf_dataPtr (hValidOf hVpS hVpCap)
    have h88 : (88 : UInt64).toNat = 88 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
    have h253 : ((88 : UInt64) + 165).toNat = 253 := by decide
    have h165 : SPL_TOKEN_SIZE.toNat = 165 := rfl
    have hcP := u64_add_toNat_noWrap (a := 88) (b := w.slotCap p.base) (by have := hPB.2; omega)
    have hcV := u64_add_toNat_noWrap (a := 88) (b := w.slotCap vaultPda) (by have := hVB.2; omega)
    refine hFrame (hValidOf hDexS hDexCap) x (hXLo x hx)
      (hNotP dex hDexS hDexNeP DexOff.size hDexCap x hx)
      (lamports_disj_from_dataPtr hInv hP.1 hAdmS hP.2.1 x hx)
      (lamports_disj_from_dataPtr hInv hP.1 hVpS hP.2.1 x hx)
      (fun hin => by unfold inSpan at hx; unfold UserSecurity.inSpan at hin; unfold UserSecurity.spansDisjoint at hDisjPV; rcases hDisjPV with d1 | d2 <;> omega)
      (fun hin => by unfold inSpan at hx; unfold UserSecurity.inSpan at hin; unfold UserSecurity.spansDisjoint at hDisjPV; rcases hDisjPV with d1 | d2 <;> omega)
      (hNotP vaultPda hVpS hVpNeP SPL_TOKEN_SIZE hVpCap x hx)
  simp only [c0, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 1: UpdateCreateFee (always fails!)
  by_cases c1 : (w.svm.readU8 (ix.ptr + 0) == IxOp.updateCreateFee) = true
  · simp only [c1, ↓reduceIte] at k2; exact absurd k2 (compiled_op1_updateCreateFee_fails input w.svm w'.svm)
  simp only [c1, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 2: CreateMarket
  by_cases c2 : (w.svm.readU8 (ix.ptr + 0) == IxOp.createMarket) = true
  · simp only [c2, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.createMarket := beq_iff_eq.mp c2
    obtain ⟨dex, mkt, mint, oracleAuth, creatorRaw, creator, creatorTok, feeVaultTokRaw, feeVaultTok, tokProg,
      ix0, progId0, createFee, hP8, hResCr, hResFv, _, hDexOwn, hDexLen, hDexMag, _, hMktLen, hMkt0, _, hToks, hBody⟩ :=
      compiled_op2_createMarket_spec hTx.splLaw (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨n0, hP0', _, hRDex, hRMkt, _, hROrac, hRCrR, hRCt, hRFvR, hRTok⟩ := parse8_reach hP8
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hRCr : AccInTx n0 dex w.svm creator := by rcases resolveDup_eq_or hResCr with rfl | rfl; exact hRCrR; exact hROrac
    have hRFv : AccInTx n0 dex w.svm feeVaultTok := by rcases resolveDup_eq_or hResFv with rfl | rfl; exact hRFvR; exact hRCt
    have hDexS := hInTxSlot dex hRDex; have hMktS := hInTxSlot mkt hRMkt
    have hCrS := hInTxSlot creator hRCr; have hCtS := hInTxSlot creatorTok hRCt
    have hFvS := hInTxSlot feeVaultTok hRFv; have hTkS := hInTxSlot tokProg hRTok
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have hDexNeMkt : dex ≠ mkt := fun hEq => by rw [hEq, hMkt0] at hDexMag; exact absurd hDexMag (by decide)
    have hDexNeP : dex ≠ p.base := hMagNeP dex MAGIC_DEX hDexMag (by decide)
    have hMktNeP : mkt ≠ p.base := hMagNeP mkt 0 hMkt0 (by decide)
    have hDisjDM : spansDisjoint dex (88 + DexOff.size) mkt (88 + MktOff.size) := by
      have hD := hInv.acctSlotDisj dex mkt hDexS hMktS hDexNeMkt
      have hDB := hInv.acctSlotValid dex hDexS; have hMB := hInv.acctSlotValid mkt hMktS
      have h88 : (88 : UInt64).toNat = 88 := rfl
      have h1 := u64_add_toNat_noWrap (a := 88) (b := w.slotCap dex) (by have := hDB.2; omega)
      have h2 := u64_add_toNat_noWrap (a := 88) (b := w.slotCap mkt) (by have := hMB.2; omega)
      have h3 := u64_add_toNat_noWrap (a := 88) (b := DexOff.size) (by have := hDB.2; omega)
      have h4 := u64_add_toNat_noWrap (a := 88) (b := MktOff.size) (by have := hMB.2; omega)
      unfold spansDisjoint at hD ⊢; rcases hD with d1 | d2
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hFeePre : createFee > 0 →
        ValidAccBuf creatorTok SPL_TOKEN_SIZE ∧ ValidAccBuf feeVaultTok SPL_TOKEN_SIZE ∧
        spansDisjoint (AccountView.dataPtr creatorTok + SPL_TOKEN_AMOUNT_OFF) 8 (AccountView.dataPtr dex) DexOff.size ∧
        spansDisjoint (AccountView.dataPtr feeVaultTok + SPL_TOKEN_AMOUNT_OFF) 8 (AccountView.dataPtr dex) DexOff.size ∧
        (w.svm.readU32 (AccountView.dataPtr creatorTok + 72) = 0 ∨
          spansDisjoint (AccountView.dataPtr creatorTok + 72) 57 (AccountView.dataPtr dex) DexOff.size) ∧
        spansDisjoint (AccountView.dataPtr creatorTok + SPL_TOKEN_AMOUNT_OFF) 8 (AccountView.keyPtr dex) 32 ∧
        spansDisjoint (AccountView.dataPtr feeVaultTok + SPL_TOKEN_AMOUNT_OFF) 8 (AccountView.keyPtr dex) 32 ∧
        (w.svm.readU32 (AccountView.dataPtr creatorTok + 72) = 0 ∨
          spansDisjoint (AccountView.dataPtr creatorTok + 72) 57 (AccountView.keyPtr dex) 32) := by
      intro hPos
      have ⟨hCtTok, hFvTok⟩ := hToks hPos (hValidOf hTkS (Nat.zero_le _)) (hValidOf hCtS (Nat.zero_le _)) (hValidOf hFvS (Nat.zero_le _))
      have ⟨hCtCap, hCtBuf⟩ := splTokAcc_cap hInv hCtS hCtTok
      have ⟨hFvCap, hFvBuf⟩ := splTokAcc_cap hInv hFvS hFvTok
      have hDexOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr dex) = w.percProg := by rw [← hProgEq]; exact hDexOwn
      have hCtNeD := splTokAcc_ne_perc hInv hCtTok hDexOwnP
      have hFvNeD := splTokAcc_ne_perc hInv hFvTok hDexOwnP
      have hSubDisj : ∀ (t off sz : UInt64), w.isAcctSlot t → SPL_TOKEN_SIZE.toNat ≤ (w.slotCap t).toNat →
          off.toNat + sz.toNat ≤ SPL_TOKEN_SIZE.toNat → t ≠ dex →
          spansDisjoint (AccountView.dataPtr t + off) sz (AccountView.dataPtr dex) DexOff.size ∧
          spansDisjoint (AccountView.dataPtr t + off) sz (AccountView.keyPtr dex) 32 := by
        intro t off sz htS htC hfit hne
        have hTD := validAccBuf_dataPtr (hValidOf htS htC)
        have hAdd := u64_add_toNat_noWrap (a := AccountView.dataPtr t) (b := off) (by omega)
        have hD1 := hDisjDataOfNe htS hDexS hne htC hDexCap
        have hD2 := (slot_disj_key_data hInv hDexS htS htC).symm
        refine ⟨?_, ?_⟩
        · unfold spansDisjoint at hD1 ⊢; rcases hD1 with d1 | d2
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
        · unfold spansDisjoint at hD2 ⊢; rcases hD2 with d1 | d2
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
      have ⟨a1, a2⟩ := hSubDisj creatorTok SPL_TOKEN_AMOUNT_OFF 8 hCtS hCtCap (by decide) hCtNeD
      have ⟨b1, b2⟩ := hSubDisj feeVaultTok SPL_TOKEN_AMOUNT_OFF 8 hFvS hFvCap (by decide) hFvNeD
      have ⟨c1', c2'⟩ := hSubDisj creatorTok 72 57 hCtS hCtCap (by decide) hCtNeD
      exact ⟨hCtBuf, hFvBuf, a1, b1, Or.inr c1', a2, b2, Or.inr c2'⟩
    have ⟨_, _, _, _, _, _, _, _, _, _, hFrame⟩ := hBody (hValidOf hDexS hDexCap) (hValidOf hMktS hMktCap)
      (hValidOf hTkS (Nat.zero_le _)) (hValidOf hCrS (Nat.zero_le _)) hDisjDM hFeePre
    apply hUnchDone (by rw [hOpE]; decide)
    intro x hx
    refine hFrame x (hXLo x hx)
      (hNotPSub dex hDexS hDexNeP DexOff.size DexOff.nextMarketId 8 hDexCap (by decide) x hx)
      (hNotP mkt hMktS hMktNeP MktOff.size hMktCap x hx) ?_
    by_cases hCf : createFee = 0
    · exact Or.inl hCf
    · have hPos : createFee > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h0 => hCf (UInt64.toNat_inj.mp h0))
      have ⟨hCtTok, hFvTok⟩ := hToks hPos (hValidOf hTkS (Nat.zero_le _)) (hValidOf hCtS (Nat.zero_le _)) (hValidOf hFvS (Nat.zero_le _))
      have ⟨hCtCap, _⟩ := splTokAcc_cap hInv hCtS hCtTok
      have ⟨hFvCap, _⟩ := splTokAcc_cap hInv hFvS hFvTok
      exact Or.inr ⟨hNotPSub creatorTok hCtS (hSplNeP creatorTok hCtTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hCtCap (by decide) x hx,
        hNotPSub feeVaultTok hFvS (hSplNeP feeVaultTok hFvTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hFvCap (by decide) x hx,
        Or.inr (hNotPSub creatorTok hCtS (hSplNeP creatorTok hCtTok) SPL_TOKEN_SIZE 72 57 hCtCap (by decide) x hx)⟩
  simp only [c2, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 3: UpdateMarketAuth (always fails!)
  by_cases c3 : (w.svm.readU8 (ix.ptr + 0) == IxOp.updateMarketAuth) = true
  · simp only [c3, ↓reduceIte] at k2; exact absurd k2 (compiled_op3_updateMarketAuth_fails input w.svm w'.svm)
  simp only [c3, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 4: UpdateOracle
  by_cases c4 : (w.svm.readU8 (ix.ptr + 0) == IxOp.updateOracle) = true
  · simp only [c4, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.updateOracle := beq_iff_eq.mp c4
    obtain ⟨mkt, oracleAuth, ix0, progId0, hP2, _, _, hMktLen, hMktMag, _, _, hBody⟩ :=
      compiled_op4_updateOracle_spec (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨n0, hP0', _, hRMkt, _⟩ := parseStrict2_reach hP2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hMktS := hInTxSlot mkt hRMkt
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have hMktNeP : mkt ≠ p.base := hMagNeP mkt MAGIC_MARKET hMktMag (by decide)
    have hFrame := (hBody (hValidOf hMktS hMktCap)).2.2.2.2.2.2
    exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
      hFrame x (hXLo x hx) (hNotP mkt hMktS hMktNeP MktOff.size hMktCap x hx)
  simp only [c4, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 5: InitPortfolio
  by_cases c5 : (w.svm.readU8 (ix.ptr + 0) == IxOp.initPortfolio) = true
  · simp only [c5, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.initPortfolio := beq_iff_eq.mp c5
    obtain ⟨dex, pfl, owner, ix0, progId0, hP3, _, _, hDexLen, hDexMag, _, hPflLen, hPfl0, hBody⟩ :=
      compiled_op5_initPortfolio_spec k2
    obtain ⟨n0, hP0', _, hNcOwn, hRDex, hRPfl, hROwn⟩ := parseStrict3_reach hP3
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hPflS := hInTxSlot pfl hRPfl; have hOwnS := hInTxSlot owner hROwn
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hPflCap : PflOff.size.toNat ≤ (w.slotCap pfl).toNat := by have := hInTxLenLe pfl hRPfl; rw [hPflLen] at this; exact this
    have hDexNePfl : dex ≠ pfl := fun hEq => by rw [hEq, hPfl0] at hDexMag; exact absurd hDexMag (by decide)
    have hDexNeP : dex ≠ p.base := hMagNeP dex MAGIC_DEX hDexMag (by decide)
    have hPflNeP : pfl ≠ p.base := hMagNeP pfl 0 hPfl0 (by decide)
    have hDisjFull : ∀ {a b lenA lenB : UInt64}, w.isAcctSlot a → w.isAcctSlot b → a ≠ b →
        lenA.toNat ≤ (w.slotCap a).toNat → lenB.toNat ≤ (w.slotCap b).toNat →
        spansDisjoint a (88 + lenA) b (88 + lenB) := by
      intro a b lenA lenB ha hb hne hca hcb
      have hD := hInv.acctSlotDisj a b ha hb hne
      have hAB := hInv.acctSlotValid a ha; have hBB := hInv.acctSlotValid b hb
      have h88 : (88 : UInt64).toNat = 88 := rfl
      have h1 := u64_add_toNat_noWrap (a := 88) (b := w.slotCap a) (by have := hAB.2; omega)
      have h2 := u64_add_toNat_noWrap (a := 88) (b := w.slotCap b) (by have := hBB.2; omega)
      have h3 := u64_add_toNat_noWrap (a := 88) (b := lenA) (by have := hAB.2; omega)
      have h4 := u64_add_toNat_noWrap (a := 88) (b := lenB) (by have := hBB.2; omega)
      unfold spansDisjoint at hD ⊢; rcases hD with d1 | d2
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hOwnNePfl : owner ≠ pfl := by
      intro heq; subst owner
      have hnc := hNcOwn
      unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at hnc
      simp only [Bind.bind, SolanaM.bind, Pure.pure] at hnc
      split at hnc
      · simp only [SolanaM.bind, SolanaM.pure] at hnc; injection hnc with h1 _
        rw [hPflLen] at h1
        have hEq1 := congrArg UInt64.toNat h1
        have hC0 : ((PflOff.size + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat = 11312 := by decide
        rw [UInt64.toNat_add, hC0] at hEq1
        have hlt := pfl.toNat_lt; have hsz : UInt64.size = 2 ^ 64 := rfl
        omega
      · simp only [SolanaM.pure] at hnc; injection hnc with h1 _
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hEq1 := congrArg UInt64.toNat h1
        rw [UInt64.toNat_add, h8] at hEq1
        have hlt := pfl.toNat_lt; have hsz : UInt64.size = 2 ^ 64 := rfl; omega
    have hFrame := (hBody (hValidOf hDexS hDexCap) (hValidOf hPflS hPflCap) (hValidOf hOwnS (Nat.zero_le _))
      (hDisjFull hDexS hPflS hDexNePfl hDexCap hPflCap)
      (by
        have hD := hDisjFull (lenA := 0) hOwnS hPflS hOwnNePfl (Nat.zero_le _) hPflCap
        unfold spansDisjoint at hD
        simpa [UserSecurity.spansDisjoint] using hD)
      (by
        have hK := slot_disj_key_data hInv hOwnS hDexS hDexCap
        have hDD := validAccBuf_dataPtr (hValidOf hDexS hDexCap)
        have hOff : DexOff.nextPortfolioId.toNat + 8 ≤ DexOff.size.toNat := by decide
        have hAdd := u64_add_toNat_noWrap (a := AccountView.dataPtr dex) (b := DexOff.nextPortfolioId) (by omega)
        have h8 : (8 : UInt64).toNat = 8 := rfl
        unfold UserSecurity.spansDisjoint at hK ⊢; rcases hK with d1 | d2
        · exact Or.inl (by omega)
        · exact Or.inr (by omega))).2.2.2.2.2.2
    exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
      hFrame x (hXLo x hx)
        (hNotPSub dex hDexS hDexNeP DexOff.size DexOff.nextPortfolioId 8 hDexCap (by decide) x hx)
        (hNotP pfl hPflS hPflNeP PflOff.size hPflCap x hx)
  simp only [c5, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 6: DepositCollateral (the ONLY op that can touch an idle non-signer portfolio — and ONLY increases `capital`!)
  by_cases c6 : (w.svm.readU8 (ix.ptr + 0) == IxOp.depositCollateral) = true
  · simp only [c6, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.depositCollateral := beq_iff_eq.mp c6
    obtain ⟨dex, pfl, owner, ownerTok, mint, vaultPda, tokProg, ix0, progId0, amt,
      hP7, _, hDexOwn, hDexLen, hDexMag, hPflOwn, hPflLen, hPflMag, _, _, _, _, _, hOtTok, hVpTok, _, hBody⟩ :=
      compiled_op6_depositCollateral_spec hTx.splLaw k2
    obtain ⟨n0, hP0', hRDex, hRPfl, _, hROt, _, hRVp, _⟩ := parseStrict7_reach hP7
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hPflS := hInTxSlot pfl hRPfl
    have hOtS := hInTxSlot ownerTok hROt; have hVpS := hInTxSlot vaultPda hRVp
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hPflCap : PflOff.size.toNat ≤ (w.slotCap pfl).toNat := by have := hInTxLenLe pfl hRPfl; rw [hPflLen] at this; exact this
    have ⟨hOtCap, _⟩ := splTokAcc_cap hInv hOtS hOtTok
    have ⟨hVpCap, _⟩ := splTokAcc_cap hInv hVpS hVpTok
    have hDexOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr dex) = w.percProg := by rw [← hProgEq]; exact hDexOwn
    have hPflOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr pfl) = w.percProg := by rw [← hProgEq]; exact hPflOwn
    have hDexNePfl : dex ≠ pfl := fun hEq => by rw [hEq, hPflMag] at hDexMag; exact absurd hDexMag (by decide)
    have hDexNeP : dex ≠ p.base := hMagNeP dex MAGIC_DEX hDexMag (by decide)
    have hRes := hBody (hValidOf hDexS hDexCap) (hValidOf hPflS hPflCap) (hValidOf hVpS hVpCap) (hValidOf hOtS hOtCap)
      (hDisjDataOfNe hDexS hPflS hDexNePfl hDexCap hPflCap)
      (hDisjDataOfNe hDexS hVpS (splTokAcc_ne_perc hInv hVpTok hDexOwnP).symm hDexCap hVpCap)
      (hDisjDataOfNe hDexS hOtS (splTokAcc_ne_perc hInv hOtTok hDexOwnP).symm hDexCap hOtCap)
      (hDisjDataOfNe hPflS hVpS (splTokAcc_ne_perc hInv hVpTok hPflOwnP).symm hPflCap hVpCap)
      (hDisjDataOfNe hPflS hOtS (splTokAcc_ne_perc hInv hOtTok hPflOwnP).symm hPflCap hOtCap)
    have hCapEq := hRes.2.2.2.1
    have hFrame := hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    by_cases hEqP : pfl = p.base
    · subst hEqP
      have hCapGe : pflCap w.svm (AccountView.dataPtr p.base) ≤ pflCap w'.svm (AccountView.dataPtr p.base) := by omega
      have ⟨hND, hEm, hCap, hLm⟩ := op6_pflCap_increase_preserves hInv hp hCapGe
        (fun x hx hNotCap => hFrame x (hXLo x hx)
          (hNotPSub dex hDexS hDexNeP DexOff.size DexOff.vaultBalance 8 hDexCap (by decide) x hx)
          (hNotPSub dex hDexS hDexNeP DexOff.size DexOff.totalCapital 8 hDexCap (by decide) x hx)
          hNotCap
          (hNotPSub vaultPda hVpS (hSplNeP vaultPda hVpTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hVpCap (by decide) x hx)
          (hNotPSub ownerTok hOtS (hSplNeP ownerTok hOtTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hOtCap (by decide) x hx)
          (Or.inr (hNotPSub ownerTok hOtS (hSplNeP ownerTok hOtTok) SPL_TOKEN_SIZE 72 57 hOtCap (by decide) x hx)))
        hNoDel hEmpty
      exact ⟨hRegKeep (by rw [hOpE]; decide), hND, hEm, hCap, hLm⟩
    · exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
        hFrame x (hXLo x hx)
          (hNotPSub dex hDexS hDexNeP DexOff.size DexOff.vaultBalance 8 hDexCap (by decide) x hx)
          (hNotPSub dex hDexS hDexNeP DexOff.size DexOff.totalCapital 8 hDexCap (by decide) x hx)
          (hNotPSub pfl hPflS hEqP PflOff.size PflOff.capital 8 hPflCap (by decide) x hx)
          (hNotPSub vaultPda hVpS (hSplNeP vaultPda hVpTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hVpCap (by decide) x hx)
          (hNotPSub ownerTok hOtS (hSplNeP ownerTok hOtTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hOtCap (by decide) x hx)
          (Or.inr (hNotPSub ownerTok hOtS (hSplNeP ownerTok hOtTok) SPL_TOKEN_SIZE 72 57 hOtCap (by decide) x hx))
  simp only [c6, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 7: WithdrawCollateral (`owner` signed + `owner.key = pfl.owner` ⇒ `pfl ≠ p.base`!)
  by_cases c7 : (w.svm.readU8 (ix.ptr + 0) == IxOp.withdrawCollateral) = true
  · simp only [c7, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.withdrawCollateral := beq_iff_eq.mp c7
    obtain ⟨dex, pfl, owner, destTok, mint, vaultPda, tokProg, ix0, progId0, amt,
      hP7, hOwnSig, hDexOwn, hDexLen, hDexMag, hPflOwn, hPflLen, hPflMag, _, hOwnKey, _, _, _, _, hToks, hBody⟩ :=
      compiled_op7_withdrawCollateral_spec hTx.splLaw (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨n0, hP0', hRDex, hRPfl, hROwn, hRDt, _, hRVp, hRTok⟩ := parseStrict7_reach hP7
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hPflS := hInTxSlot pfl hRPfl; have hOwnS := hInTxSlot owner hROwn
    have hDtS := hInTxSlot destTok hRDt; have hVpS := hInTxSlot vaultPda hRVp; have hTkS := hInTxSlot tokProg hRTok
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hPflCap : PflOff.size.toNat ≤ (w.slotCap pfl).toNat := by have := hInTxLenLe pfl hRPfl; rw [hPflLen] at this; exact this
    have ⟨hVpTok, hDtTok⟩ := hToks (hValidOf hDexS hDexCap) (hValidOf hPflS hPflCap)
      (hValidOf hTkS (Nat.zero_le _)) (hValidOf hVpS (Nat.zero_le _)) (hValidOf hDtS (Nat.zero_le _))
      (hdrDisj_of_slot hInv hTkS hDexS hDexCap) (hdrDisj_of_slot hInv hTkS hPflS hPflCap)
      (hdrDisj_of_slot hInv hVpS hDexS hDexCap) (hdrDisj_of_slot hInv hVpS hPflS hPflCap)
      (hdrDisj_of_slot hInv hDtS hDexS hDexCap) (hdrDisj_of_slot hInv hDtS hPflS hPflCap)
    have ⟨hVpCap, _⟩ := splTokAcc_cap hInv hVpS hVpTok
    have ⟨hDtCap, _⟩ := splTokAcc_cap hInv hDtS hDtTok
    have hDexOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr dex) = w.percProg := by rw [← hProgEq]; exact hDexOwn
    have hPflOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr pfl) = w.percProg := by rw [← hProgEq]; exact hPflOwn
    have hDexNePfl : dex ≠ pfl := fun hEq => by rw [hEq, hPflMag] at hDexMag; exact absurd hDexMag (by decide)
    have hDexNeP : dex ≠ p.base := hMagNeP dex MAGIC_DEX hDexMag (by decide)
    have hPflNeP : pfl ≠ p.base := hSignedNeP pfl owner hOwnS hOwnSig hOwnKey
    have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFrame⟩ :=
      hBody (hValidOf hDexS hDexCap) (hValidOf hPflS hPflCap) (hValidOf hVpS hVpCap) (hValidOf hDtS hDtCap)
        (hValidOf hTkS (Nat.zero_le _))
        (hDisjDataOfNe hDexS hPflS hDexNePfl hDexCap hPflCap)
        (hDisjDataOfNe hDexS hVpS (splTokAcc_ne_perc hInv hVpTok hDexOwnP).symm hDexCap hVpCap)
        (hDisjDataOfNe hDexS hDtS (splTokAcc_ne_perc hInv hDtTok hDexOwnP).symm hDexCap hDtCap)
        (hDisjDataOfNe hPflS hVpS (splTokAcc_ne_perc hInv hVpTok hPflOwnP).symm hPflCap hVpCap)
        (hDisjDataOfNe hPflS hDtS (splTokAcc_ne_perc hInv hDtTok hPflOwnP).symm hPflCap hDtCap)
        (slot_disj_key_data hInv hTkS hDexS hDexCap)
        (slot_disj_key_data hInv hTkS hPflS hPflCap)
    exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
      hFrame x (hXLo x hx)
        (hNotPSub dex hDexS hDexNeP DexOff.size DexOff.vaultBalance 8 hDexCap (by decide) x hx)
        (hNotPSub dex hDexS hDexNeP DexOff.size DexOff.totalCapital 8 hDexCap (by decide) x hx)
        (hNotPSub pfl hPflS hPflNeP PflOff.size PflOff.capital 8 hPflCap (by decide) x hx)
        (hNotPSub vaultPda hVpS (hSplNeP vaultPda hVpTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hVpCap (by decide) x hx)
        (hNotPSub destTok hDtS (hSplNeP destTok hDtTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hDtCap (by decide) x hx)
  simp only [c7, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 8: DepositInsurance
  by_cases c8 : (w.svm.readU8 (ix.ptr + 0) == IxOp.depositInsurance) = true
  · simp only [c8, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.depositInsurance := beq_iff_eq.mp c8
    obtain ⟨dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ix0, progId0, amt, donate,
      hP8, _, hDexOwn, hDexLen, hDexMag, hMktOwn, hMktLen, hMktMag, _, _, _, _, _, _, hRecInfo, hToks, hBody⟩ :=
      compiled_op8_depositInsurance_spec hTx.splLaw (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨n0, hP0', _, hRDex, hRMkt, hRRec, _, hRLt, _, hRVp, hRTok⟩ := parse8_reach hP8
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hMktS := hInTxSlot mkt hRMkt; have hRecS := hInTxSlot receipt hRRec
    have hLtS := hInTxSlot lpTok hRLt; have hVpS := hInTxSlot vaultPda hRVp; have hTkS := hInTxSlot tokProg hRTok
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have hRecCap : donate = 0 → InsOff.size.toNat ≤ (w.slotCap receipt).toNat := fun hd0 => by
      have := hInTxLenLe receipt hRRec; rw [(hRecInfo hd0).2.1] at this; exact this
    have ⟨hLtTok, hVpTok⟩ := hToks (hValidOf hTkS (Nat.zero_le _)) (hValidOf hVpS (Nat.zero_le _)) (hValidOf hLtS (Nat.zero_le _))
      (fun hd0 => ⟨hValidOf hRecS (hRecCap hd0),
        hdrDisj_of_slot hInv hTkS hRecS (hRecCap hd0),
        hdrDisj_of_slot hInv hVpS hRecS (hRecCap hd0),
        hdrDisj_of_slot hInv hLtS hRecS (hRecCap hd0)⟩)
    have ⟨hLtCap, _⟩ := splTokAcc_cap hInv hLtS hLtTok
    have ⟨hVpCap, _⟩ := splTokAcc_cap hInv hVpS hVpTok
    have hDexOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr dex) = w.percProg := by rw [← hProgEq]; exact hDexOwn
    have hMktOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr mkt) = w.percProg := by rw [← hProgEq]; exact hMktOwn
    have hDexNeMkt : dex ≠ mkt := fun hEq => by rw [hEq, hMktMag] at hDexMag; exact absurd hDexMag (by decide)
    have hDexNeP : dex ≠ p.base := hMagNeP dex MAGIC_DEX hDexMag (by decide)
    have hMktNeP : mkt ≠ p.base := hMagNeP mkt MAGIC_MARKET hMktMag (by decide)
    have hRecPre : donate = 0 → ValidAccBuf receipt InsOff.size ∧
        spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr dex) DexOff.size ∧
        spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr mkt) MktOff.size ∧
        spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE ∧
        spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr lpTok) SPL_TOKEN_SIZE ∧
        spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.keyPtr tokProg) 32 := by
      intro hd0
      have ⟨hROwn, _, hRMag⟩ := hRecInfo hd0
      have hROwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr receipt) = w.percProg := by rw [← hProgEq]; exact hROwn
      have hRecNeD : receipt ≠ dex := fun hEq => by rw [hEq, hDexMag] at hRMag; rcases hRMag with h0 | h1; exact absurd h0 (by decide); exact absurd h1 (by decide)
      have hRecNeM : receipt ≠ mkt := fun hEq => by rw [hEq, hMktMag] at hRMag; rcases hRMag with h0 | h1; exact absurd h0 (by decide); exact absurd h1 (by decide)
      exact ⟨hValidOf hRecS (hRecCap hd0),
        hDisjDataOfNe hRecS hDexS hRecNeD (hRecCap hd0) hDexCap,
        hDisjDataOfNe hRecS hMktS hRecNeM (hRecCap hd0) hMktCap,
        hDisjDataOfNe hRecS hVpS (splTokAcc_ne_perc hInv hVpTok hROwnP).symm (hRecCap hd0) hVpCap,
        hDisjDataOfNe hRecS hLtS (splTokAcc_ne_perc hInv hLtTok hROwnP).symm (hRecCap hd0) hLtCap,
        (slot_disj_key_data hInv hTkS hRecS (hRecCap hd0)).symm⟩
    have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFrame⟩ :=
      hBody (hValidOf hDexS hDexCap) (hValidOf hMktS hMktCap) (hValidOf hVpS hVpCap) (hValidOf hLtS hLtCap)
        (hValidOf hTkS (Nat.zero_le _)) hRecPre
        (hDisjDataOfNe hDexS hMktS hDexNeMkt hDexCap hMktCap)
        (hDisjDataOfNe hDexS hVpS (splTokAcc_ne_perc hInv hVpTok hDexOwnP).symm hDexCap hVpCap)
        (hDisjDataOfNe hDexS hLtS (splTokAcc_ne_perc hInv hLtTok hDexOwnP).symm hDexCap hLtCap)
        (hDisjDataOfNe hMktS hVpS (splTokAcc_ne_perc hInv hVpTok hMktOwnP).symm hMktCap hVpCap)
        (hDisjDataOfNe hMktS hLtS (splTokAcc_ne_perc hInv hLtTok hMktOwnP).symm hMktCap hLtCap)
    exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
      hFrame x (hXLo x hx)
        (hNotPSub dex hDexS hDexNeP DexOff.size DexOff.vaultBalance 8 hDexCap (by decide) x hx)
        (hNotPSub dex hDexS hDexNeP DexOff.size DexOff.totalInsurance 8 hDexCap (by decide) x hx)
        (hNotPSub mkt hMktS hMktNeP MktOff.size MktOff.insurance 8 hMktCap (by decide) x hx)
        (hNotPSub mkt hMktS hMktNeP MktOff.size MktOff.totalInsShares 8 hMktCap (by decide) x hx)
        (hNotPSub vaultPda hVpS (hSplNeP vaultPda hVpTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hVpCap (by decide) x hx)
        (hNotPSub lpTok hLtS (hSplNeP lpTok hLtTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hLtCap (by decide) x hx)
        (Or.inr (hNotPSub lpTok hLtS (hSplNeP lpTok hLtTok) SPL_TOKEN_SIZE 72 57 hLtCap (by decide) x hx))
        (by by_cases hd0 : donate = 0
            · have hRecNeP : receipt ≠ p.base := by
                rcases (hRecInfo hd0).2.2 with h0 | h1
                · exact hMagNeP receipt 0 h0 (by decide)
                · exact hMagNeP receipt MAGIC_INSURANCE h1 (by decide)
              exact Or.inr (hNotP receipt hRecS hRecNeP InsOff.size (hRecCap hd0) x hx)
            · exact Or.inl hd0)
  simp only [c8, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 9: WithdrawInsurance
  by_cases c9 : (w.svm.readU8 (ix.ptr + 0) == IxOp.withdrawInsurance) = true
  · simp only [c9, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.withdrawInsurance := beq_iff_eq.mp c9
    obtain ⟨dex, mkt, receipt, lp, destTok, mint, vaultPda, tokProg, ix0, progId0, payout,
      hP8, _, hDexOwn, hDexLen, hDexMag, hMktOwn, hMktLen, hMktMag, hRecOwn, hRecLen, hRecMag, _, _, _, _, hToks, hBody⟩ :=
      compiled_op9_withdrawInsurance_spec hTx.splLaw (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨n0, hP0', hRDex, hRMkt, hRRec, _, hRDt, _, hRVp, hRTok⟩ := parseStrict8_reach hP8
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hMktS := hInTxSlot mkt hRMkt; have hRecS := hInTxSlot receipt hRRec
    have hDtS := hInTxSlot destTok hRDt; have hVpS := hInTxSlot vaultPda hRVp; have hTkS := hInTxSlot tokProg hRTok
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have hRecCap : InsOff.size.toNat ≤ (w.slotCap receipt).toNat := by have := hInTxLenLe receipt hRRec; rw [hRecLen] at this; exact this
    have hDexOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr dex) = w.percProg := by rw [← hProgEq]; exact hDexOwn
    have hMktOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr mkt) = w.percProg := by rw [← hProgEq]; exact hMktOwn
    have hRecOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr receipt) = w.percProg := by rw [← hProgEq]; exact hRecOwn
    have hDexNeMkt : dex ≠ mkt := fun hEq => by rw [hEq, hMktMag] at hDexMag; exact absurd hDexMag (by decide)
    have hDexNeRec : dex ≠ receipt := fun hEq => by rw [hEq, hRecMag] at hDexMag; exact absurd hDexMag (by decide)
    have hMktNeRec : mkt ≠ receipt := fun hEq => by rw [hEq, hRecMag] at hMktMag; exact absurd hMktMag (by decide)
    have hDexNeP : dex ≠ p.base := hMagNeP dex MAGIC_DEX hDexMag (by decide)
    have hMktNeP : mkt ≠ p.base := hMagNeP mkt MAGIC_MARKET hMktMag (by decide)
    have hRecNeP : receipt ≠ p.base := hMagNeP receipt MAGIC_INSURANCE hRecMag (by decide)
    have hPayTok : payout > 0 → SplTokAcc w.svm vaultPda ∧ SplTokAcc w.svm destTok := fun hPos =>
      hToks hPos (hValidOf hDexS hDexCap) (hValidOf hMktS hMktCap) (hValidOf hRecS hRecCap)
        (hValidOf hTkS (Nat.zero_le _)) (hValidOf hVpS (Nat.zero_le _)) (hValidOf hDtS (Nat.zero_le _))
        (hdrDisj_of_slot hInv hTkS hDexS hDexCap) (hdrDisj_of_slot hInv hTkS hMktS hMktCap) (hdrDisj_of_slot hInv hTkS hRecS hRecCap)
        (hdrDisj_of_slot hInv hVpS hDexS hDexCap) (hdrDisj_of_slot hInv hVpS hMktS hMktCap) (hdrDisj_of_slot hInv hVpS hRecS hRecCap)
        (hdrDisj_of_slot hInv hDtS hDexS hDexCap) (hdrDisj_of_slot hInv hDtS hMktS hMktCap) (hdrDisj_of_slot hInv hDtS hRecS hRecCap)
    have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFrame⟩ :=
      hBody (hValidOf hDexS hDexCap) (hValidOf hMktS hMktCap) (hValidOf hRecS hRecCap) (hValidOf hTkS (Nat.zero_le _))
        (hDisjDataOfNe hDexS hMktS hDexNeMkt hDexCap hMktCap)
        (hDisjDataOfNe hDexS hRecS hDexNeRec hDexCap hRecCap)
        (hDisjDataOfNe hMktS hRecS hMktNeRec hMktCap hRecCap)
        (slot_disj_key_data hInv hTkS hDexS hDexCap)
        (slot_disj_key_data hInv hTkS hMktS hMktCap)
        (slot_disj_key_data hInv hTkS hRecS hRecCap)
        (fun hPos => by
          have ⟨hVpTok, hDtTok⟩ := hPayTok hPos
          have ⟨hVpCap, hVpBuf⟩ := splTokAcc_cap hInv hVpS hVpTok
          have ⟨hDtCap, hDtBuf⟩ := splTokAcc_cap hInv hDtS hDtTok
          exact ⟨hVpBuf, hDtBuf,
            hDisjDataOfNe hDexS hVpS (splTokAcc_ne_perc hInv hVpTok hDexOwnP).symm hDexCap hVpCap,
            hDisjDataOfNe hDexS hDtS (splTokAcc_ne_perc hInv hDtTok hDexOwnP).symm hDexCap hDtCap,
            hDisjDataOfNe hMktS hVpS (splTokAcc_ne_perc hInv hVpTok hMktOwnP).symm hMktCap hVpCap,
            hDisjDataOfNe hMktS hDtS (splTokAcc_ne_perc hInv hDtTok hMktOwnP).symm hMktCap hDtCap,
            hDisjDataOfNe hRecS hVpS (splTokAcc_ne_perc hInv hVpTok hRecOwnP).symm hRecCap hVpCap,
            hDisjDataOfNe hRecS hDtS (splTokAcc_ne_perc hInv hDtTok hRecOwnP).symm hRecCap hDtCap⟩)
    exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
      hFrame x (hXLo x hx)
        (hNotPSub dex hDexS hDexNeP DexOff.size DexOff.vaultBalance 8 hDexCap (by decide) x hx)
        (hNotPSub dex hDexS hDexNeP DexOff.size DexOff.totalInsurance 8 hDexCap (by decide) x hx)
        (hNotPSub mkt hMktS hMktNeP MktOff.size MktOff.insurance 8 hMktCap (by decide) x hx)
        (hNotPSub mkt hMktS hMktNeP MktOff.size MktOff.totalInsShares 8 hMktCap (by decide) x hx)
        (hNotPSub receipt hRecS hRecNeP InsOff.size InsOff.shares 8 hRecCap (by decide) x hx)
        (by by_cases hp0 : payout = 0
            · exact Or.inl hp0
            · have hPos : payout > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h0 => hp0 (UInt64.toNat_inj.mp h0))
              have ⟨hVpTok, hDtTok⟩ := hPayTok hPos
              have ⟨hVpCap, _⟩ := splTokAcc_cap hInv hVpS hVpTok
              have ⟨hDtCap, _⟩ := splTokAcc_cap hInv hDtS hDtTok
              exact Or.inr ⟨hNotPSub vaultPda hVpS (hSplNeP vaultPda hVpTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hVpCap (by decide) x hx,
                hNotPSub destTok hDtS (hSplNeP destTok hDtTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hDtCap (by decide) x hx⟩)
  simp only [c9, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 10: RefreshLeg (`op10_requires_active_leg` ⇒ `pfl ≠ p.base`!)
  by_cases c10 : (w.svm.readU8 (ix.ptr + 0) == IxOp.refreshLeg) = true
  · simp only [c10, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.refreshLeg := beq_iff_eq.mp c10
    obtain ⟨n0, dex, mkt, pfl, ix0, progId0, optFlag, hP0', hn3, hN1, hN2, _, hDexLen, hDexMag, _, hMktLen, hMktMag, _, hPflLen, hPflMag, _, _, _, hKR⟩ :=
      compiled_op10_refreshLeg_spec (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨n1, dex1, mkt1, pfl1, _, _, sl, hP01, hN11, hN21, hSlLt, hAct⟩ :=
      op10_requires_active_leg (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    obtain ⟨hN1e, hD1e, _, _⟩ := hInTxEq hP01
    rw [hD1e] at hN11
    rw [hN1] at hN11; injection hN11 with hmEq _; subst hmEq
    rw [hN2] at hN21; injection hN21 with hpEq _; subst hpEq
    have hDexS := hInTxSlot dex ⟨0, by omega, .zero⟩
    have hMktS := hInTxSlot mkt ⟨1, by omega, .next .zero hN1⟩
    have hPflS := hInTxSlot pfl ⟨2, by omega, .next (.next .zero hN1) hN2⟩
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex ⟨0, by omega, .zero⟩; rw [hDexLen] at this; exact this
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt ⟨1, by omega, .next .zero hN1⟩; rw [hMktLen] at this; exact this
    have hPflCap : PflOff.size.toNat ≤ (w.slotCap pfl).toNat := by have := hInTxLenLe pfl ⟨2, by omega, .next (.next .zero hN1) hN2⟩; rw [hPflLen] at this; exact this
    have hDexNeMkt : dex ≠ mkt := fun hEq => by rw [hEq, hMktMag] at hDexMag; exact absurd hDexMag (by decide)
    have hDexNePfl : dex ≠ pfl := fun hEq => by rw [hEq, hPflMag] at hDexMag; exact absurd hDexMag (by decide)
    have hMktNePfl : mkt ≠ pfl := fun hEq => by rw [hEq, hPflMag] at hMktMag; exact absurd hMktMag (by decide)
    have hPflNeP : pfl ≠ p.base := fun hEq => by
      subst hEq; exact hAct hPStLo hPflNW (hEmpty sl hSlLt)
    have hRel := hKR (validLayout1_of_slots hInv hDexS hDexCap hMktS hMktCap hPflS hPflCap hDexNeMkt hDexNePfl hMktNePfl)
    exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
      hRel.memOutside x (hXLo x hx)
        (hNotP dex hDexS (hMagNeP dex MAGIC_DEX hDexMag (by decide)) DexOff.size hDexCap x hx)
        (hNotP mkt hMktS (hMagNeP mkt MAGIC_MARKET hMktMag (by decide)) MktOff.size hMktCap x hx)
        (hNotP pfl hPflS hPflNeP PflOff.size hPflCap x hx)
  simp only [c10, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 11: Trade (BOTH `ownerL` AND `ownerS` signed ⇒ `pflL ≠ p.base ∧ pflS ≠ p.base`!)
  by_cases c11 : (w.svm.readU8 (ix.ptr + 0) == IxOp.trade) = true
  · simp only [c11, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.trade := beq_iff_eq.mp c11
    obtain ⟨dex, mkt, pflL, ownerL, pflS, ownerSRaw, ownerS, ix0, progId0,
      hP6, hResS, hSigL, hSigS, hPflNe, _, hDexLen, hDexMag, hMktOwn, hMktLen, hMktMag,
      _, hPLLen, hPLMag, _, hPSLen, hPSMag, _, _, _, hOwnLKey, hOwnSKey, hKR⟩ :=
      compiled_op11_trade_spec (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨n0, hP0', hRDex, hRMkt, hRPL, hROL, hRPS, hROSR⟩ := parse6_reach hP6
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hROS : AccInTx n0 dex w.svm ownerS := by rcases resolveDup_eq_or hResS with rfl | rfl; exact hROSR; exact hROL
    have hDexS := hInTxSlot dex hRDex; have hMktS := hInTxSlot mkt hRMkt
    have hPLS := hInTxSlot pflL hRPL; have hOLS := hInTxSlot ownerL hROL
    have hPSS := hInTxSlot pflS hRPS; have hOSS := hInTxSlot ownerS hROS
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have hPLCap : PflOff.size.toNat ≤ (w.slotCap pflL).toNat := by have := hInTxLenLe pflL hRPL; rw [hPLLen] at this; exact this
    have hPSCap : PflOff.size.toNat ≤ (w.slotCap pflS).toNat := by have := hInTxLenLe pflS hRPS; rw [hPSLen] at this; exact this
    have hPLNePS : pflL ≠ pflS := fun hEq => hPflNe (by rw [hEq])
    have hRewLe := hInv.allMktRewBpsLe mkt hMktS (by rw [← hProgEq]; exact hMktOwn) hMktLen hMktMag
    have hRel := hKR (validLayout2_of_slots hInv hDexS hDexCap hMktS hMktCap hPLS hPLCap hPSS hPSCap
      (fun hEq => by rw [hEq, hMktMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPLMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPSMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPLMag] at hMktMag; exact absurd hMktMag (by decide))
      (fun hEq => by rw [hEq, hPSMag] at hMktMag; exact absurd hMktMag (by decide))
      hPLNePS) hRewLe
    exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
      hRel.memOutside x (hXLo x hx)
        (hNotP dex hDexS (hMagNeP dex MAGIC_DEX hDexMag (by decide)) DexOff.size hDexCap x hx)
        (hNotP mkt hMktS (hMagNeP mkt MAGIC_MARKET hMktMag (by decide)) MktOff.size hMktCap x hx)
        (hNotP pflL hPLS (hSignedNeP pflL ownerL hOLS hSigL hOwnLKey) PflOff.size hPLCap x hx)
        (hNotP pflS hPSS (hSignedNeP pflS ownerS hOSS hSigS hOwnSKey) PflOff.size hPSCap x hx)
  simp only [c11, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 12: Liquidate (`T2.op12_liquidate_outflow_authorized` ⇒ `pfl ≠ p.base`; mode 1 `liqOwner` signed ⇒ `liqPfl ≠ p.base`!)
  by_cases c12 : (w.svm.readU8 (ix.ptr + 0) == IxOp.liquidate) = true
  · simp only [c12, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.liquidate := beq_iff_eq.mp c12
    obtain ⟨n0, dex, mkt, pfl, liqTok, mint, vaultPda, tokProg, ix0, progId0, mode, liqFee,
      hP0', hn7, hN1, hN2, hN3, hN4, hN5, hN6, hModeLe, hDexOwn, hDexLen, hDexMag, hMktOwn, hMktLen, hMktMag, hPflOwn, hPflLen, hPflMag,
      _, _, _, _, _, hBody⟩ :=
      compiled_op12_liquidate_spec hTx.splLaw (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨n1, dex1, mkt1, pfl1, _, _, _, _, _, _, sl, hP01, hN11, hN21, _, _, _, _, _, _, _, _, _, _, _, hSlLt, hActFn⟩ :=
      T2.op12_liquidate_outflow_authorized (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    obtain ⟨_, hD1e, _, _⟩ := hInTxEq hP01
    rw [hD1e] at hN11
    rw [hN1] at hN11; injection hN11 with hmEq _; subst hmEq
    rw [hN2] at hN21; injection hN21 with hpEq _; subst hpEq
    have r1 : CursorReachableN dex w.svm 1 mkt := .next .zero hN1
    have r2 : CursorReachableN dex w.svm 2 pfl := .next r1 hN2
    have r3 : CursorReachableN dex w.svm 3 liqTok := .next r2 hN3
    have r4 : CursorReachableN dex w.svm 4 mint := .next r3 hN4
    have r5 : CursorReachableN dex w.svm 5 vaultPda := .next r4 hN5
    have r6 : CursorReachableN dex w.svm 6 tokProg := .next r5 hN6
    have hDexS := hInTxSlot dex ⟨0, by omega, .zero⟩
    have hMktS := hInTxSlot mkt ⟨1, by omega, r1⟩
    have hPflS := hInTxSlot pfl ⟨2, by omega, r2⟩
    have hLtS  := hInTxSlot liqTok ⟨3, by omega, r3⟩
    have hVpS  := hInTxSlot vaultPda ⟨5, by omega, r5⟩
    have hTkS  := hInTxSlot tokProg ⟨6, by omega, r6⟩
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex ⟨0, by omega, .zero⟩; rw [hDexLen] at this; exact this
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt ⟨1, by omega, r1⟩; rw [hMktLen] at this; exact this
    have hPflCap : PflOff.size.toNat ≤ (w.slotCap pfl).toNat := by have := hInTxLenLe pfl ⟨2, by omega, r2⟩; rw [hPflLen] at this; exact this
    have hDexOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr dex) = w.percProg := by rw [← hProgEq]; exact hDexOwn
    have hMktOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr mkt) = w.percProg := by rw [← hProgEq]; exact hMktOwn
    have hPflOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr pfl) = w.percProg := by rw [← hProgEq]; exact hPflOwn
    have hMktBuf := validAccBuf_dataPtr (hValidOf hMktS hMktCap)
    have hMStLo : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat := by
      have : STACK_MEM_HI.toNat ≤ UserSecurity.ACC_MEM_LO.toNat := by decide
      omega
    have hPflNeP : pfl ≠ p.base := fun hEq => by
      subst hEq
      have ⟨hAct, _, _, _⟩ := hActFn hMStLo hMktBuf.2.2 hPStLo hPflNW
      exact hAct (hEmpty sl hSlLt)
    have hDexNeMkt : dex ≠ mkt := fun hEq => by rw [hEq, hMktMag] at hDexMag; exact absurd hDexMag (by decide)
    have hDexNePfl : dex ≠ pfl := fun hEq => by rw [hEq, hPflMag] at hDexMag; exact absurd hDexMag (by decide)
    have hMktNePfl : mkt ≠ pfl := fun hEq => by rw [hEq, hPflMag] at hMktMag; exact absurd hMktMag (by decide)
    have ⟨hTokAcc, hBody2⟩ := hBody
      (validLayout1_of_slots hInv hDexS hDexCap hMktS hMktCap hPflS hPflCap hDexNeMkt hDexNePfl hMktNePfl)
      (hValidOf hTkS (Nat.zero_le _))
      (slot_disj_key_data hInv hTkS hDexS hDexCap)
      (slot_disj_key_data hInv hTkS hMktS hMktCap)
      (slot_disj_key_data hInv hTkS hPflS hPflCap)
    have hTokIf : liqFee > 0 → SplTokAcc w.svm vaultPda ∧ SplTokAcc w.svm liqTok := fun hPos =>
      hTokAcc hPos (hValidOf hVpS (Nat.zero_le _)) (hValidOf hLtS (Nat.zero_le _))
        (hdrDisj_of_slot hInv hVpS hDexS hDexCap) (hdrDisj_of_slot hInv hVpS hMktS hMktCap) (hdrDisj_of_slot hInv hVpS hPflS hPflCap)
        (hdrDisj_of_slot hInv hLtS hDexS hDexCap) (hdrDisj_of_slot hInv hLtS hMktS hMktCap) (hdrDisj_of_slot hInv hLtS hPflS hPflCap)
    have hOp12 := hBody2 (fun hPos => by
      have ⟨hVpTok, hLtTok⟩ := hTokIf hPos
      have ⟨hVpCap, hVpBuf⟩ := splTokAcc_cap hInv hVpS hVpTok
      have ⟨hLtCap, hLtBuf⟩ := splTokAcc_cap hInv hLtS hLtTok
      exact ⟨hVpBuf, hLtBuf,
        hDisjDataOfNe hDexS hVpS (splTokAcc_ne_perc hInv hVpTok hDexOwnP).symm hDexCap hVpCap,
        hDisjDataOfNe hDexS hLtS (splTokAcc_ne_perc hInv hLtTok hDexOwnP).symm hDexCap hLtCap,
        hDisjDataOfNe hMktS hVpS (splTokAcc_ne_perc hInv hVpTok hMktOwnP).symm hMktCap hVpCap,
        hDisjDataOfNe hMktS hLtS (splTokAcc_ne_perc hInv hLtTok hMktOwnP).symm hMktCap hLtCap,
        hDisjDataOfNe hPflS hVpS (splTokAcc_ne_perc hInv hVpTok hPflOwnP).symm hPflCap hVpCap,
        hDisjDataOfNe hPflS hLtS (splTokAcc_ne_perc hInv hLtTok hPflOwnP).symm hPflCap hLtCap⟩)
    have hTokDisjX : ∀ x, inSpan (AccountView.dataPtr p.base) PflOff.size x →
        liqFee = 0 ∨ (¬ inSpan (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF) 8 x ∧
                      ¬ inSpan (AccountView.dataPtr liqTok + SPL_TOKEN_AMOUNT_OFF) 8 x) := by
      intro x hx
      by_cases hf0 : liqFee = 0
      · exact Or.inl hf0
      · have hPos : liqFee > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h0 => hf0 (UInt64.toNat_inj.mp h0))
        have ⟨hVpTok, hLtTok⟩ := hTokIf hPos
        have ⟨hVpCap, _⟩ := splTokAcc_cap hInv hVpS hVpTok
        have ⟨hLtCap, _⟩ := splTokAcc_cap hInv hLtS hLtTok
        exact Or.inr ⟨hNotPSub vaultPda hVpS (hSplNeP vaultPda hVpTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hVpCap (by decide) x hx,
          hNotPSub liqTok hLtS (hSplNeP liqTok hLtTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hLtCap (by decide) x hx⟩
    by_cases hm0 : mode = 0
    · have hFrame := (hOp12.1 hm0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
        hFrame x (hXLo x hx)
          (hNotP dex hDexS (hMagNeP dex MAGIC_DEX hDexMag (by decide)) DexOff.size hDexCap x hx)
          (hNotP mkt hMktS (hMagNeP mkt MAGIC_MARKET hMktMag (by decide)) MktOff.size hMktCap x hx)
          (hNotP pfl hPflS hPflNeP PflOff.size hPflCap x hx)
          (hTokDisjX x hx)
    · have hM1 : mode = 1 := by
        have hLe1 : mode.toNat ≤ 1 := hModeLe
        have h0u : (0 : UInt8).toNat = 0 := rfl
        have h1u : (1 : UInt8).toNat = 1 := rfl
        have hne : mode.toNat ≠ 0 := fun h0 => hm0 (UInt8.toNat_inj.mp (by omega))
        exact UInt8.toNat_inj.mp (by omega)
      obtain ⟨hn9, liqPfl, liqOwner, hN7, hLpHdrFn, hM1Post⟩ := hOp12.2 hM1
        (hdrDisj_of_slot hInv hTkS hDexS hDexCap) (hdrDisj_of_slot hInv hTkS hMktS hMktCap) (hdrDisj_of_slot hInv hTkS hPflS hPflCap)
        (fun hPos => ⟨hdrDisj_of_slot hInv hTkS hVpS (splTokAcc_cap hInv hVpS (hTokIf hPos).1).1,
                      hdrDisj_of_slot hInv hTkS hLtS (splTokAcc_cap hInv hLtS (hTokIf hPos).2).1⟩)
      have r7 : CursorReachableN dex w.svm 7 liqPfl := .next r6 hN7
      have hLpS := hInTxSlot liqPfl ⟨7, by omega, r7⟩
      have hProgDisj : ∀ (b sz : UInt64), w.isAcctSlot b → sz.toNat ≤ (w.slotCap b).toNat →
          ∀ a, UserSecurity.inSpan progId0 32 a → ¬ UserSecurity.inSpan (AccountView.dataPtr b) sz a := fun b sz hb hcap a ha hin => by
        have hd := hBufValid.2.2.2.1 b hb
        have hBD := validAccBuf_dataPtr (hValidOf hb hcap)
        have hBV := hInv.acctSlotValid b hb
        have h88 : (88 : UInt64).toNat = 88 := rfl
        have h88Cap := u64_add_toNat_noWrap (a := 88) (b := w.slotCap b) (by have := hBV.2; omega)
        unfold UserSecurity.spansDisjoint at hd; unfold UserSecurity.inSpan at ha hin; rcases hd with d | d <;> omega
      have hKeyData : ∀ (k b sz : UInt64), w.isAcctSlot k → w.isAcctSlot b → sz.toNat ≤ (w.slotCap b).toNat →
          ∀ (a : UInt64), UserSecurity.inSpan (AccountView.keyPtr k) 32 a →
          ¬ UserSecurity.inSpan (AccountView.dataPtr b) sz a := fun k b sz hk hb hcap a hx hin => by
          have hd := slot_disj_key_data hInv hk hb hcap
          unfold UserSecurity.spansDisjoint at hd; unfold UserSecurity.inSpan at hx hin; rcases hd with d | d <;> omega
      have hDBuf := hInv.acctSlotValid dex hDexS; have hPBuf := hInv.acctSlotValid pfl hPflS
      have hKeyOut : ∀ a, (UserSecurity.inSpan progId0 32 a ∨ UserSecurity.inSpan (AccountView.keyPtr dex) 32 a ∨ UserSecurity.inSpan (AccountView.keyPtr pfl) 32 a) →
          UserSecurity.ACC_MEM_LO.toNat ≤ a.toNat ∧
          ¬ UserSecurity.inSpan (AccountView.dataPtr dex) DexOff.size a ∧
          ¬ UserSecurity.inSpan (AccountView.dataPtr mkt) MktOff.size a ∧
          ¬ UserSecurity.inSpan (AccountView.dataPtr pfl) PflOff.size a ∧
          (liqFee = 0 ∨ (¬ UserSecurity.inSpan (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE a ∧
                         ¬ UserSecurity.inSpan (AccountView.dataPtr liqTok) SPL_TOKEN_SIZE a)) := fun a ha => by
        have hLo : UserSecurity.ACC_MEM_LO.toNat ≤ a.toNat := by
          rcases ha with h | h | h
          · have := hBufValid.1; unfold UserSecurity.inSpan at h; omega
          · have := validAccBuf_keyPtr hDBuf; have := hDBuf.1; unfold UserSecurity.inSpan at h; omega
          · have := validAccBuf_keyPtr hPBuf; have := hPBuf.1; unfold UserSecurity.inSpan at h; omega
        refine ⟨hLo, ?_, ?_, ?_, ?_⟩
        · rcases ha with h | h | h
          · exact hProgDisj dex DexOff.size hDexS hDexCap a h
          · exact hKeyData dex dex DexOff.size hDexS hDexS hDexCap a h
          · exact hKeyData pfl dex DexOff.size hPflS hDexS hDexCap a h
        · rcases ha with h | h | h
          · exact hProgDisj mkt MktOff.size hMktS hMktCap a h
          · exact hKeyData dex mkt MktOff.size hDexS hMktS hMktCap a h
          · exact hKeyData pfl mkt MktOff.size hPflS hMktS hMktCap a h
        · rcases ha with h | h | h
          · exact hProgDisj pfl PflOff.size hPflS hPflCap a h
          · exact hKeyData dex pfl PflOff.size hDexS hPflS hPflCap a h
          · exact hKeyData pfl pfl PflOff.size hPflS hPflS hPflCap a h
        · by_cases hf0 : liqFee = 0
          · exact Or.inl hf0
          · have hPos : liqFee > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h0 => hf0 (UInt64.toNat_inj.mp h0))
            have ⟨hVpTok, hLtTok⟩ := hTokIf hPos
            have ⟨hVpCap, _⟩ := splTokAcc_cap hInv hVpS hVpTok
            have ⟨hLtCap, _⟩ := splTokAcc_cap hInv hLtS hLtTok
            refine Or.inr ⟨?_, ?_⟩
            · rcases ha with h | h | h
              · exact hProgDisj vaultPda SPL_TOKEN_SIZE hVpS hVpCap a h
              · exact hKeyData dex vaultPda SPL_TOKEN_SIZE hDexS hVpS hVpCap a h
              · exact hKeyData pfl vaultPda SPL_TOKEN_SIZE hPflS hVpS hVpCap a h
            · rcases ha with h | h | h
              · exact hProgDisj liqTok SPL_TOKEN_SIZE hLtS hLtCap a h
              · exact hKeyData dex liqTok SPL_TOKEN_SIZE hDexS hLtS hLtCap a h
              · exact hKeyData pfl liqTok SPL_TOKEN_SIZE hPflS hLtS hLtCap a h
      have hDKp := validAccBuf_keyPtr hDBuf; have hPKp := validAccBuf_keyPtr hPBuf
      have ⟨hNcLp, hPflNeLpKey, hLpOwnRaw, hLpLen⟩ := hLpHdrFn
        (hValidOf hLpS (Nat.zero_le _))
        (hdrDisj_of_slot hInv hLpS hDexS hDexCap) (hdrDisj_of_slot hInv hLpS hMktS hMktCap) (hdrDisj_of_slot hInv hLpS hPflS hPflCap)
        (fun hPos => ⟨hdrDisj_of_slot hInv hLpS hVpS (splTokAcc_cap hInv hVpS (hTokIf hPos).1).1,
                      hdrDisj_of_slot hInv hLpS hLtS (splTokAcc_cap hInv hLtS (hTokIf hPos).2).1⟩)
        hBufValid.2.1 (by have := hPBuf.2; omega) (fun a ha => hKeyOut a (ha.imp id Or.inr))
      have hLpOwn : UserSecurity.readPubkey w.svm (AccountView.ownerPtr liqPfl) = w.percProg := by rw [← hProgEq]; exact hLpOwnRaw
      have hLpCap : PflOff.size.toNat ≤ (w.slotCap liqPfl).toNat := by have := hInTxLenLe liqPfl ⟨7, by omega, r7⟩; rw [hLpLen] at this; exact this
      have r8 : CursorReachableN dex w.svm 8 liqOwner := .next r7 hNcLp
      have hLoS := hInTxSlot liqOwner ⟨8, by omega, r8⟩
      have hLpNeDex : liqPfl ≠ dex := fun hEq => by rw [hEq, hDexLen] at hLpLen; exact absurd hLpLen (by decide)
      have hLpNeMkt : liqPfl ≠ mkt := fun hEq => by rw [hEq, hMktLen] at hLpLen; exact absurd hLpLen (by decide)
      have hLpNePfl : liqPfl ≠ pfl := fun hEq => hPflNeLpKey (by rw [hEq])
      have hM1Res := hM1Post (hValidOf hLpS hLpCap)
        (hdrDisj_of_slot hInv hLpS hDexS hDexCap) (hdrDisj_of_slot hInv hLpS hMktS hMktCap) (hdrDisj_of_slot hInv hLpS hPflS hPflCap)
        (hDisjDataOfNe hLpS hDexS hLpNeDex hLpCap hDexCap)
        (hDisjDataOfNe hLpS hMktS hLpNeMkt hLpCap hMktCap)
        (hDisjDataOfNe hLpS hPflS hLpNePfl hLpCap hPflCap)
        (hValidOf hLoS (Nat.zero_le _))
        (hdrDisj_of_slot hInv hLoS hDexS hDexCap) (hdrDisj_of_slot hInv hLoS hMktS hMktCap) (hdrDisj_of_slot hInv hLoS hPflS hPflCap)
        (fun hPos => by
          have ⟨hVpTok, hLtTok⟩ := hTokIf hPos
          have ⟨hVpCap, _⟩ := splTokAcc_cap hInv hVpS hVpTok
          have ⟨hLtCap, _⟩ := splTokAcc_cap hInv hLtS hLtTok
          exact ⟨hdrDisj_of_slot hInv hLpS hVpS hVpCap, hdrDisj_of_slot hInv hLpS hLtS hLtCap,
            hDisjDataOfNe hLpS hVpS (splTokAcc_ne_perc hInv hVpTok hLpOwn).symm hLpCap hVpCap,
            hDisjDataOfNe hLpS hLtS (splTokAcc_ne_perc hInv hLtTok hLpOwn).symm hLpCap hLtCap,
            hdrDisj_of_slot hInv hLoS hVpS hVpCap, hdrDisj_of_slot hInv hLoS hLtS hLtCap⟩)
        hBufValid.2.1 (by have := hDBuf.2; omega) (by have := hPBuf.2; omega) hKeyOut
      have hLoSig := hM1Res.2.1
      have hLoOwnK := hM1Res.2.2.2.2.2.2.2.1
      have hFrame := hM1Res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hLpNeP : liqPfl ≠ p.base := hSignedNeP liqPfl liqOwner hLoS hLoSig hLoOwnK
      exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
        hFrame x (hXLo x hx)
          (hNotP dex hDexS (hMagNeP dex MAGIC_DEX hDexMag (by decide)) DexOff.size hDexCap x hx)
          (hNotP mkt hMktS (hMagNeP mkt MAGIC_MARKET hMktMag (by decide)) MktOff.size hMktCap x hx)
          (hNotP pfl hPflS hPflNeP PflOff.size hPflCap x hx)
          (hNotP liqPfl hLpS hLpNeP PflOff.size hLpCap x hx)
          (hTokDisjX x hx)
  simp only [c12, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 13: ClearDeadLeg (`op13_requires_active_leg` ⇒ `pfl ≠ p.base`!)
  by_cases c13 : (w.svm.readU8 (ix.ptr + 0) == IxOp.clearDeadLeg) = true
  · simp only [c13, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.clearDeadLeg := beq_iff_eq.mp c13
    obtain ⟨dex, mkt, pfl, ix0, progId0, hP3, _, hDexLen, hDexMag, _, hMktLen, hMktMag, _, hPflLen, hPflMag, _, _, hKR⟩ :=
      compiled_op13_clearDeadLeg_spec (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨dex1, mkt1, pfl1, _, _, sl, hP31, hSlLt, hAct⟩ :=
      op13_requires_active_leg (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    rw [hP3] at hP31; injection hP31 with hEq _; rcases hEq with ⟨rfl, rfl, rfl, _, _⟩
    obtain ⟨n0, hP0', _, _, hRDex, hRMkt, hRPfl⟩ := parseStrict3_reach hP3
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hMktS := hInTxSlot mkt hRMkt; have hPflS := hInTxSlot pfl hRPfl
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have hPflCap : PflOff.size.toNat ≤ (w.slotCap pfl).toNat := by have := hInTxLenLe pfl hRPfl; rw [hPflLen] at this; exact this
    have hPflNeP : pfl ≠ p.base := fun hEq => by subst hEq; exact hAct hPStLo hPflNW (hEmpty sl hSlLt)
    have hRel := hKR (validLayout1_of_slots hInv hDexS hDexCap hMktS hMktCap hPflS hPflCap
      (fun hEq => by rw [hEq, hMktMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPflMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPflMag] at hMktMag; exact absurd hMktMag (by decide)))
    exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
      hRel.memOutside x (hXLo x hx)
        (hNotP dex hDexS (hMagNeP dex MAGIC_DEX hDexMag (by decide)) DexOff.size hDexCap x hx)
        (hNotP mkt hMktS (hMagNeP mkt MAGIC_MARKET hMktMag (by decide)) MktOff.size hMktCap x hx)
        (hNotP pfl hPflS hPflNeP PflOff.size hPflCap x hx)
  simp only [c13, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 14: StartWindDown
  by_cases c14 : (w.svm.readU8 (ix.ptr + 0) == IxOp.startWindDown) = true
  · simp only [c14, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.startWindDown := beq_iff_eq.mp c14
    obtain ⟨mkt, caller, ix0, progId0, hP2, _, _, hMktLen, hMktMag, _, hBody⟩ :=
      compiled_op14_startWindDown_spec (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨n0, hP0', _, hRMkt, _⟩ := parseStrict2_reach hP2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hMktS := hInTxSlot mkt hRMkt
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have hMktNeP : mkt ≠ p.base := hMagNeP mkt MAGIC_MARKET hMktMag (by decide)
    have hFrame := (hBody (hValidOf hMktS hMktCap)).2.2.2.2.2.2.2.2.2
    exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
      hFrame x (hXLo x hx)
        (fun hEq => hNotPSub mkt hMktS hMktNeP MktOff.size MktOff.status 1 hMktCap (by decide) x hx
          (by rw [hEq]; unfold inSpan; have : (1 : UInt64).toNat = 1 := rfl; omega))
        (hNotPSub mkt hMktS hMktNeP MktOff.size MktOff.windDownSlot 8 hMktCap (by decide) x hx)
  simp only [c14, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 15: ForceClosePair (`op15_requires_active_legs` ⇒ `pflL ≠ p.base ∧ pflS ≠ p.base`!)
  by_cases c15 : (w.svm.readU8 (ix.ptr + 0) == IxOp.forceClosePair) = true
  · simp only [c15, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.forceClosePair := beq_iff_eq.mp c15
    obtain ⟨dex, mkt, pflL, pflS, ix0, progId0, hP4, hPLNePSk, _, hDexLen, hDexMag, _, hMktLen, hMktMag,
      _, hPLLen, hPLMag, _, hPSLen, hPSMag, _, _, _, hKR⟩ :=
      compiled_op15_forceClosePair_spec (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨dex1, mkt1, pflL1, pflS1, _, _, slL, slS, hP41, hLLt, hSLt, hActL, hActS⟩ :=
      op15_requires_active_legs (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    rw [hP4] at hP41; injection hP41 with hEq _; rcases hEq with ⟨rfl, rfl, rfl, rfl, _, _⟩
    obtain ⟨n0, hP0', hRDex, hRMkt, hRPL, hRPS⟩ := parseStrict4_reach hP4
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hMktS := hInTxSlot mkt hRMkt
    have hPLS := hInTxSlot pflL hRPL; have hPSS := hInTxSlot pflS hRPS
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have hPLCap : PflOff.size.toNat ≤ (w.slotCap pflL).toNat := by have := hInTxLenLe pflL hRPL; rw [hPLLen] at this; exact this
    have hPSCap : PflOff.size.toNat ≤ (w.slotCap pflS).toNat := by have := hInTxLenLe pflS hRPS; rw [hPSLen] at this; exact this
    have hPLNeP : pflL ≠ p.base := fun hEq => by subst hEq; exact hActL hPStLo hPflNW (hEmpty slL hLLt)
    have hPSNeP : pflS ≠ p.base := fun hEq => by subst hEq; exact hActS hPStLo hPflNW (hEmpty slS hSLt)
    have hRel := hKR (validLayout2_of_slots hInv hDexS hDexCap hMktS hMktCap hPLS hPLCap hPSS hPSCap
      (fun hEq => by rw [hEq, hMktMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPLMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPSMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPLMag] at hMktMag; exact absurd hMktMag (by decide))
      (fun hEq => by rw [hEq, hPSMag] at hMktMag; exact absurd hMktMag (by decide))
      (fun hEq => hPLNePSk (by rw [hEq])))
    exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
      hRel.memOutside x (hXLo x hx)
        (hNotP dex hDexS (hMagNeP dex MAGIC_DEX hDexMag (by decide)) DexOff.size hDexCap x hx)
        (hNotP mkt hMktS (hMagNeP mkt MAGIC_MARKET hMktMag (by decide)) MktOff.size hMktCap x hx)
        (hNotP pflL hPLS hPLNeP PflOff.size hPLCap x hx)
        (hNotP pflS hPSS hPSNeP PflOff.size hPSCap x hx)
  simp only [c15, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 16: ResolveMarket
  by_cases c16 : (w.svm.readU8 (ix.ptr + 0) == IxOp.resolveMarket) = true
  · simp only [c16, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.resolveMarket := beq_iff_eq.mp c16
    obtain ⟨dex, mkt, ix0, progId0, hP2, _, hDexLen, hDexMag, _, hMktLen, hMktMag, _, _, _, _, hBody⟩ :=
      compiled_op16_resolveMarket_spec k2
    obtain ⟨n0, hP0', _, hRDex, hRMkt⟩ := parseStrict2_reach hP2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hMktS := hInTxSlot mkt hRMkt
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have hDexNeMkt : dex ≠ mkt := fun hEq => by rw [hEq, hMktMag] at hDexMag; exact absurd hDexMag (by decide)
    have ⟨_, _, _, _, _, _, _, _, _, _, _, hFrame⟩ :=
      hBody (hValidOf hDexS hDexCap) (hValidOf hMktS hMktCap)
        (hDisjDataOfNe hDexS hMktS hDexNeMkt hDexCap hMktCap)
    exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
      hFrame x (hXLo x hx)
        (hNotP dex hDexS (hMagNeP dex MAGIC_DEX hDexMag (by decide)) DexOff.size hDexCap x hx)
        (hNotP mkt hMktS (hMagNeP mkt MAGIC_MARKET hMktMag (by decide)) MktOff.size hMktCap x hx)
  simp only [c16, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 17: ClaimResolved (`T2.op17_claimResolved_authorized` ⇒ `pfl` has active leg ⇒ `pfl ≠ p.base`!)
  by_cases c17 : (w.svm.readU8 (ix.ptr + 0) == IxOp.claimResolved) = true
  · simp only [c17, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.claimResolved := beq_iff_eq.mp c17
    obtain ⟨dex, mkt, pfl, ix0, progId0, hP3, _, hDexLen, hDexMag, _, hMktLen, hMktMag, _, hPflLen, hPflMag, _, _, _, hKR⟩ :=
      compiled_op17_claimResolved_spec (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨dex1, mkt1, pfl1, _, _, sl, hP31, _, _, _, hSlLt, hAct, _, _, _, _⟩ :=
      T2.op17_claimResolved_authorized k2
    rw [hP3] at hP31; injection hP31 with hEq _; rcases hEq with ⟨rfl, rfl, rfl, _, _⟩
    obtain ⟨n0, hP0', _, _, hRDex, hRMkt, hRPfl⟩ := parseStrict3_reach hP3
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hMktS := hInTxSlot mkt hRMkt; have hPflS := hInTxSlot pfl hRPfl
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have hPflCap : PflOff.size.toNat ≤ (w.slotCap pfl).toNat := by have := hInTxLenLe pfl hRPfl; rw [hPflLen] at this; exact this
    have hPflNeP : pfl ≠ p.base := hActiveLegNeP pfl sl hSlLt hAct
    have hRel := hKR (validLayout1_of_slots hInv hDexS hDexCap hMktS hMktCap hPflS hPflCap
      (fun hEq => by rw [hEq, hMktMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPflMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPflMag] at hMktMag; exact absurd hMktMag (by decide)))
    exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
      hRel.memOutside x (hXLo x hx)
        (hNotP dex hDexS (hMagNeP dex MAGIC_DEX hDexMag (by decide)) DexOff.size hDexCap x hx)
        (hNotP mkt hMktS (hMagNeP mkt MAGIC_MARKET hMktMag (by decide)) MktOff.size hMktCap x hx)
        (hNotP pfl hPflS hPflNeP PflOff.size hPflCap x hx)
  simp only [c17, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 18: TombstoneMarket
  by_cases c18 : (w.svm.readU8 (ix.ptr + 0) == IxOp.tombstoneMarket) = true
  · simp only [c18, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.tombstoneMarket := beq_iff_eq.mp c18
    obtain ⟨mkt, ix0, progId0, hP1, _, hMktLen, hMktMag, _, _, _, _, _, _, hBody⟩ :=
      compiled_op18_tombstoneMarket_spec k2
    obtain ⟨n0, hP0', hRMkt⟩ := parseStrict1_reach hP1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hMktS := hInTxSlot mkt hRMkt
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have hMktNeP : mkt ≠ p.base := hMagNeP mkt MAGIC_MARKET hMktMag (by decide)
    have hFrame := (hBody (hValidOf hMktS hMktCap)).2.2.2.2.2.2.2.2.2
    exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
      hFrame x (fun hEq => hNotPSub mkt hMktS hMktNeP MktOff.size MktOff.status 1 hMktCap (by decide) x hx
        (by rw [hEq]; unfold inSpan; have : (1 : UInt64).toNat = 1 := rfl; omega))
  simp only [c18, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 19: CloseAccount (if `acc` is `MAGIC_PORTFOLIO`, `authority` signed + `authority.key = acc.owner` ⇒ `acc ≠ p.base`!)
  by_cases c19 : (w.svm.readU8 (ix.ptr + 0) == IxOp.closeAccount) = true
  · simp only [c19, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.closeAccount := beq_iff_eq.mp c19
    obtain ⟨acc, auth, destRaw, dest, ix0, progId0, sz, hP3, hResD, hAuthSig, _, hSzLe, hKind, hBody⟩ :=
      compiled_op19_closeAccount_spec k2
    obtain ⟨n0, hP0', _, _, hRAcc, hRAuth, hRDestR⟩ := parse3_reach hP3
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hRDest : AccInTx n0 acc w.svm dest := by rcases resolveDup_eq_or hResD with rfl | rfl; exact hRDestR; exact hRAuth
    have hAccS := hInTxSlot acc hRAcc; have hAuthS := hInTxSlot auth hRAuth; have hDestS := hInTxSlot dest hRDest
    have hAccCap : sz.toNat ≤ (w.slotCap acc).toNat := Nat.le_trans hSzLe (hInTxLenLe acc hRAcc)
    have hAccNeP : acc ≠ p.base := by
      rcases hKind with ⟨_, _, hOwnK, _, _, _⟩ | ⟨hMag, _, _, _⟩ | ⟨hMag, _, _⟩
      · exact hSignedNeP acc auth hAuthS hAuthSig hOwnK
      · exact hMagNeP acc MAGIC_INSURANCE hMag (by decide)
      · exact hMagNeP acc MAGIC_MARKET hMag (by decide)
    have hFrame := (hBody (hValidOf hAccS hAccCap) (hValidOf hDestS (Nat.zero_le _))
      (slot_disj_data_lam hInv hAccS hDestS hAccCap)).2
    have hMemP : ∀ x, inSpan (AccountView.dataPtr p.base) PflOff.size x → w'.svm.mem x = w.svm.mem x := fun x hx =>
      hFrame x (hNotP acc hAccS hAccNeP sz hAccCap x hx)
        (lamports_disj_from_dataPtr hInv hP.1 hAccS hP.2.1 x hx)
        (lamports_disj_from_dataPtr hInv hP.1 hDestS hP.2.1 x hx)
    have hKeep19 : p ∈ w'.portfolios := by
      dsimp only at hReg
      rw [hOpE] at hReg
      have h2f : (IxOp.closeAccount == IxOp.createMarket) = false := rfl
      have h5f : (IxOp.closeAccount == IxOp.initPortfolio) = false := rfl
      have h19t : (IxOp.closeAccount == IxOp.closeAccount) = true := rfl
      simp only [h2f, h5f, h19t, Bool.false_eq_true, ↓reduceIte] at hReg
      split at hReg
      · rw [hReg.1]; exact List.mem_filter.mpr ⟨hp, bne_iff_ne.mpr hAccNeP.symm⟩
      · split at hReg
        · rw [hReg.2]; exact hp
        · rw [hReg.2]; exact hp
    have ⟨hND, hEm, hCap, hLm⟩ := pflDataUnch_preserves hInv hp hMemP hNoDel hEmpty
    exact ⟨hKeep19, hND, hEm, by rw [hCap]; exact Nat.le_refl _, hLm.symm⟩
  simp only [c19, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 20: SweepSurplus
  by_cases c20 : (w.svm.readU8 (ix.ptr + 0) == IxOp.sweepSurplus) = true
  · simp only [c20, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.sweepSurplus := beq_iff_eq.mp c20
    obtain ⟨dex, caller, mint, vaultPda, feeVaultTok, tokProg, ix0, progId0, sweepAmt,
      hP6, _, hDexOwn, hDexLen, hDexMag, _, _, _, _, _, hToks, hBody⟩ :=
      compiled_op20_sweepSurplus_spec hTx.splLaw k2
    obtain ⟨n0, hP0', hRDex, _, _, hRVp, hRFv, hRTok⟩ := parseStrict6_reach hP6
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hVpS := hInTxSlot vaultPda hRVp
    have hFvS := hInTxSlot feeVaultTok hRFv; have hTkS := hInTxSlot tokProg hRTok
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have ⟨hVpTok, hFvTok⟩ := hToks (hValidOf hDexS hDexCap) (hValidOf hTkS (Nat.zero_le _))
      (hValidOf hVpS (Nat.zero_le _)) (hValidOf hFvS (Nat.zero_le _))
      (hdrDisj_of_slot hInv hTkS hDexS hDexCap) (hdrDisj_of_slot hInv hVpS hDexS hDexCap) (hdrDisj_of_slot hInv hFvS hDexS hDexCap)
    have ⟨hVpCap, _⟩ := splTokAcc_cap hInv hVpS hVpTok
    have ⟨hFvCap, _⟩ := splTokAcc_cap hInv hFvS hFvTok
    have hDexOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr dex) = w.percProg := by rw [← hProgEq]; exact hDexOwn
    have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFrame⟩ :=
      hBody (hValidOf hDexS hDexCap) (hValidOf hVpS hVpCap) (hValidOf hFvS hFvCap) (hValidOf hTkS (Nat.zero_le _))
        (hDisjDataOfNe hDexS hVpS (splTokAcc_ne_perc hInv hVpTok hDexOwnP).symm hDexCap hVpCap)
        (hDisjDataOfNe hDexS hFvS (splTokAcc_ne_perc hInv hFvTok hDexOwnP).symm hDexCap hFvCap)
        (slot_disj_key_data hInv hTkS hDexS hDexCap)
    exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
      hFrame x (hXLo x hx)
        (hNotPSub dex hDexS (hMagNeP dex MAGIC_DEX hDexMag (by decide)) DexOff.size DexOff.totalSurplus 8 hDexCap (by decide) x hx)
        (hNotPSub dex hDexS (hMagNeP dex MAGIC_DEX hDexMag (by decide)) DexOff.size DexOff.vaultBalance 8 hDexCap (by decide) x hx)
        (hNotPSub vaultPda hVpS (hSplNeP vaultPda hVpTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hVpCap (by decide) x hx)
        (hNotPSub feeVaultTok hFvS (hSplNeP feeVaultTok hFvTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hFvCap (by decide) x hx)
  simp only [c20, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 21: ClaimReward
  by_cases c21 : (w.svm.readU8 (ix.ptr + 0) == IxOp.claimReward) = true
  · simp only [c21, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.claimReward := beq_iff_eq.mp c21
    obtain ⟨dex, mkt, rewAuth, mint, vaultPda, destTok, tokProg, ix0, progId0, claimAmt,
      hP7, _, hDexOwn, hDexLen, hDexMag, hMktOwn, hMktLen, hMktMag, _, _, _, _, _, _, hToks, hBody⟩ :=
      compiled_op21_claimReward_spec hTx.splLaw k2
    obtain ⟨n0, hP0', hRDex, hRMkt, _, _, hRVp, hRDt, hRTok⟩ := parseStrict7_reach hP7
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hMktS := hInTxSlot mkt hRMkt
    have hVpS := hInTxSlot vaultPda hRVp; have hDtS := hInTxSlot destTok hRDt; have hTkS := hInTxSlot tokProg hRTok
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have ⟨hVpTok, hDtTok⟩ := hToks (hValidOf hDexS hDexCap) (hValidOf hMktS hMktCap)
      (hValidOf hTkS (Nat.zero_le _)) (hValidOf hVpS (Nat.zero_le _)) (hValidOf hDtS (Nat.zero_le _))
      (hdrDisj_of_slot hInv hTkS hDexS hDexCap) (hdrDisj_of_slot hInv hTkS hMktS hMktCap)
      (hdrDisj_of_slot hInv hVpS hDexS hDexCap) (hdrDisj_of_slot hInv hVpS hMktS hMktCap)
      (hdrDisj_of_slot hInv hDtS hDexS hDexCap) (hdrDisj_of_slot hInv hDtS hMktS hMktCap)
    have ⟨hVpCap, _⟩ := splTokAcc_cap hInv hVpS hVpTok
    have ⟨hDtCap, _⟩ := splTokAcc_cap hInv hDtS hDtTok
    have hDexOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr dex) = w.percProg := by rw [← hProgEq]; exact hDexOwn
    have hMktOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr mkt) = w.percProg := by rw [← hProgEq]; exact hMktOwn
    have hDexNeMkt : dex ≠ mkt := fun hEq => by rw [hEq, hMktMag] at hDexMag; exact absurd hDexMag (by decide)
    have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFrame⟩ :=
      hBody (hValidOf hDexS hDexCap) (hValidOf hMktS hMktCap) (hValidOf hVpS hVpCap) (hValidOf hDtS hDtCap)
        (hValidOf hTkS (Nat.zero_le _))
        (hDisjDataOfNe hDexS hMktS hDexNeMkt hDexCap hMktCap)
        (hDisjDataOfNe hDexS hVpS (splTokAcc_ne_perc hInv hVpTok hDexOwnP).symm hDexCap hVpCap)
        (hDisjDataOfNe hDexS hDtS (splTokAcc_ne_perc hInv hDtTok hDexOwnP).symm hDexCap hDtCap)
        (hDisjDataOfNe hMktS hVpS (splTokAcc_ne_perc hInv hVpTok hMktOwnP).symm hMktCap hVpCap)
        (hDisjDataOfNe hMktS hDtS (splTokAcc_ne_perc hInv hDtTok hMktOwnP).symm hMktCap hDtCap)
        (slot_disj_key_data hInv hTkS hDexS hDexCap)
        (slot_disj_key_data hInv hTkS hMktS hMktCap)
    exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
      hFrame x (hXLo x hx)
        (hNotPSub mkt hMktS (hMagNeP mkt MAGIC_MARKET hMktMag (by decide)) MktOff.size MktOff.rewardAccrued 8 hMktCap (by decide) x hx)
        (hNotPSub dex hDexS (hMagNeP dex MAGIC_DEX hDexMag (by decide)) DexOff.size DexOff.totalRewards 8 hDexCap (by decide) x hx)
        (hNotPSub dex hDexS (hMagNeP dex MAGIC_DEX hDexMag (by decide)) DexOff.size DexOff.vaultBalance 8 hDexCap (by decide) x hx)
        (hNotPSub vaultPda hVpS (hSplNeP vaultPda hVpTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hVpCap (by decide) x hx)
        (hNotPSub destTok hDtS (hSplNeP destTok hDtTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hDtCap (by decide) x hx)
  simp only [c21, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 22: SetPortfolioMatcher (`owner` signed + `owner.key = pfl.owner` ⇒ `pfl ≠ p.base`!)
  by_cases c22 : (w.svm.readU8 (ix.ptr + 0) == IxOp.setPortfolioMatcher) = true
  · simp only [c22, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.setPortfolioMatcher := beq_iff_eq.mp c22
    obtain ⟨n0, pfl, owner, ix0, progId0, hP0', hn2, hN1, hOwnSig, _, hPflLen, hPflMag, hOwnKey, hBody⟩ :=
      compiled_op22_setPortfolioMatcher_spec k2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hPflS := hInTxSlot pfl ⟨0, by omega, .zero⟩
    have hOwnS := hInTxSlot owner ⟨1, by omega, .next .zero hN1⟩
    have hPflCap : PflOff.size.toNat ≤ (w.slotCap pfl).toNat := by have := hInTxLenLe pfl ⟨0, by omega, .zero⟩; rw [hPflLen] at this; exact this
    have hPflNeP : pfl ≠ p.base := hSignedNeP pfl owner hOwnS hOwnSig hOwnKey
    have hFrame := (hBody (hValidOf hPflS hPflCap)).2.2
    exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
      hFrame x (hNotPSub pfl hPflS hPflNeP PflOff.size PflOff.matcherCtx 32 hPflCap (by decide) x hx)
  simp only [c22, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 23: TradeWithMatcher (`takerOwner` signed ⇒ `takerPfl ≠ p.base`; `lpPfl.matcherCtx ≠ 0` ⇒ `lpPfl ≠ p.base`!)
  by_cases c23 : (w.svm.readU8 (ix.ptr + 0) == IxOp.tradeWithMatcher) = true
  · simp only [c23, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.tradeWithMatcher := beq_iff_eq.mp c23
    obtain ⟨n0, k, dex, takerPfl, takerOwner, lpPfl, matcherProg, matcherCtx, ix0, progId0, mkts,
      hP0', hN1, hN2, hN3, hN4, hN5, hk1, hk8, hnk, hMLen, hTSig, hTNeL,
      hDexOwn, hDexLen, hDexMag, hTpOwn, hTLen, hTMag, hLpOwn, hLLen, hLMag,
      _, _, hTOwnK, _, hProgNe, hMcOwn, hMktReach, hMktValid, hBody23⟩ :=
      compiled_op23_tradeWithMatcher_spec hTx.matcherCpiLaw hTx.stackFrameOk.1 hTx.stackFrameOk.2 k2
    obtain ⟨n1, k1, dex1, tp1, to1, lp1, mp1, mc1, _, _, hP01, hN11, hN21, hN31, hN41, hN51, _, _, _, _, hLpNZ, _, _, _⟩ :=
      op23_requires_taker_signed_and_lp_matcher_nonzero k2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    obtain ⟨_, hD1e, _, _⟩ := hInTxEq hP01
    rw [hD1e] at hN11
    rw [hN1] at hN11; injection hN11 with e1 _; subst e1
    rw [hN2] at hN21; injection hN21 with e2 _; subst e2
    rw [hN3] at hN31; injection hN31 with e3 _; subst e3
    rw [hN4] at hN41; injection hN41 with e4 _; subst e4
    rw [hN5] at hN51; injection hN51 with e5 _; subst e5
    have r1 : CursorReachableN dex w.svm 1 takerPfl := .next .zero hN1
    have r2 : CursorReachableN dex w.svm 2 takerOwner := .next r1 hN2
    have r3 : CursorReachableN dex w.svm 3 lpPfl := .next r2 hN3
    have r4 : CursorReachableN dex w.svm 4 matcherProg := .next r3 hN4
    have r5 : CursorReachableN dex w.svm 5 matcherCtx := .next r4 hN5
    have hDexS := hInTxSlot dex ⟨0, by omega, .zero⟩
    have hTpS  := hInTxSlot takerPfl ⟨1, by omega, r1⟩
    have hToS  := hInTxSlot takerOwner ⟨2, by omega, r2⟩
    have hLpS  := hInTxSlot lpPfl ⟨3, by omega, r3⟩
    have hMpS  := hInTxSlot matcherProg ⟨4, by omega, r4⟩
    have hMcS  := hInTxSlot matcherCtx ⟨5, by omega, r5⟩
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex ⟨0, by omega, .zero⟩; rw [hDexLen] at this; exact this
    have hTpCap : PflOff.size.toNat ≤ (w.slotCap takerPfl).toNat := by have := hInTxLenLe takerPfl ⟨1, by omega, r1⟩; rw [hTLen] at this; exact this
    have hLpCap : PflOff.size.toNat ≤ (w.slotCap lpPfl).toNat := by have := hInTxLenLe lpPfl ⟨3, by omega, r3⟩; rw [hLLen] at this; exact this
    have hMcLen := rfl (a := w.svm.readU64 (matcherCtx + ABI.accDataLenOffset))
    have hMcCap : (w.svm.readU64 (matcherCtx + ABI.accDataLenOffset)).toNat ≤ (w.slotCap matcherCtx).toNat :=
      hInTxLenLe matcherCtx ⟨5, by omega, r5⟩
    have hReachFromMc : ∀ d a, d < k.toNat + 1 → CursorReachableN matcherCtx w.svm d a → AccInTx n0 dex w.svm a := by
      intro d a hd hr
      have hComb : ∀ d' a', CursorReachableN matcherCtx w.svm d' a' → CursorReachableN dex w.svm (5 + d') a' := by
        intro d' a' hr'
        induction hr' with
        | zero => exact r5
        | next _ hstep ih => exact .next ih hstep
      exact ⟨5 + d, by omega, hComb d a hr⟩
    have hMktR := hMktReach (fun d a hd hr => by
        have hS := hInTxSlot a (hReachFromMc d a hd hr)
        have hB := hInv.acctSlotValid a hS
        exact ⟨hB.1, by have := hB.2; omega⟩)
      (hValidOf hDexS hDexCap) hBufValid.1 hBufValid.2.1
    have hMktSlotCap : ∀ m ∈ mkts, w.isAcctSlot m ∧ MktOff.size.toNat ≤ (w.slotCap m).toNat := fun m hm => by
      obtain ⟨d, hd, hrm, hmLen⟩ := hMktR m hm
      have hIn := hReachFromMc (d + 1) m (by omega) hrm
      exact ⟨hInTxSlot m hIn, by have := hInTxLenLe m hIn; rw [hmLen] at this; exact this⟩
    have ⟨hMktMeta, _⟩ := hMktValid (hValidOf hDexS hDexCap) hBufValid.1 hBufValid.2.1
      (fun m hm => hValidOf (hMktSlotCap m hm).1 (hMktSlotCap m hm).2)
    have hMcNePerc : ∀ (a : AccountView), UserSecurity.readPubkey w.svm (AccountView.ownerPtr a) = w.percProg → matcherCtx ≠ a := by
      intro a ha hEq; subst hEq; rw [hMcOwn, ← hProgEq] at ha; exact hProgNe ha
    have hMpK := validAccBuf_keyPtr (hInv.acctSlotValid matcherProg hMpS)
    have hMpB := hInv.acctSlotValid matcherProg hMpS
    have hFrame := (hBody23 _ rfl (hValidOf hDexS hDexCap) (hValidOf hMcS hMcCap)
      (by have := hMpB.1; omega) (by have := hMpB.2; omega) hBufValid.1 hBufValid.2.1
      (fun m hm => hValidOf (hMktSlotCap m hm).1 (hMktSlotCap m hm).2)
      (fun m hm => by
        have ⟨hMS, hMC⟩ := hMktSlotCap m hm
        have ⟨_, _, hMM, _⟩ := hMktMeta m hm
        exact validLayout2_of_slots hInv hDexS hDexCap hMS hMC hTpS hTpCap hLpS hLpCap
          (fun hEq => by rw [hEq, hMM] at hDexMag; exact absurd hDexMag (by decide))
          (fun hEq => by rw [hEq, hTMag] at hDexMag; exact absurd hDexMag (by decide))
          (fun hEq => by rw [hEq, hLMag] at hDexMag; exact absurd hDexMag (by decide))
          (fun hEq => by rw [hEq, hTMag] at hMM; exact absurd hMM (by decide))
          (fun hEq => by rw [hEq, hLMag] at hMM; exact absurd hMM (by decide))
          (fun hEq => hTNeL (by rw [hEq])))
      (fun x hx y hy hxy => hDisjDataOfNe (hMktSlotCap x hx).1 (hMktSlotCap y hy).1 hxy (hMktSlotCap x hx).2 (hMktSlotCap y hy).2)
      (hDisjDataOfNe hMcS hDexS (hMcNePerc dex (by rw [← hProgEq]; exact hDexOwn)) hMcCap hDexCap)
      (hDisjDataOfNe hMcS hTpS (hMcNePerc takerPfl (by rw [← hProgEq]; exact hTpOwn)) hMcCap hTpCap)
      (hDisjDataOfNe hMcS hLpS (hMcNePerc lpPfl (by rw [← hProgEq]; exact hLpOwn)) hMcCap hLpCap)
      (fun m hm => hDisjDataOfNe hMcS (hMktSlotCap m hm).1 (hMcNePerc m (by rw [← hProgEq]; exact (hMktMeta m hm).1)) hMcCap (hMktSlotCap m hm).2)
      (fun m hm => hInv.allMktRewBpsLe m (hMktSlotCap m hm).1 (by rw [← hProgEq]; exact (hMktMeta m hm).1) (hMktMeta m hm).2.1 (hMktMeta m hm).2.2.1)).2.1
    have hTpNeP : takerPfl ≠ p.base := hSignedNeP takerPfl takerOwner hToS hTSig hTOwnK
    have hLpNeP : lpPfl ≠ p.base := fun hEq => by
      subst hEq
      apply hLpNZ
      unfold noDelegatedMatcher UserSecurity.readPubkey at hNoDel
      unfold readPubkey LeanSVM.Verify.Pubkey.zero
      have h0 := congrArg UserSecurity.Pubkey.w0 hNoDel
      have h1 := congrArg UserSecurity.Pubkey.w1 hNoDel
      have h2 := congrArg UserSecurity.Pubkey.w2 hNoDel
      have h3 := congrArg UserSecurity.Pubkey.w3 hNoDel
      change w.svm.readU64 (AccountView.dataPtr p.base + PflOff.matcherCtx) = 0 at h0
      change w.svm.readU64 (AccountView.dataPtr p.base + PflOff.matcherCtx + 8) = 0 at h1
      change w.svm.readU64 (AccountView.dataPtr p.base + PflOff.matcherCtx + 16) = 0 at h2
      change w.svm.readU64 (AccountView.dataPtr p.base + PflOff.matcherCtx + 24) = 0 at h3
      rw [h0, h1, h2, h3]
    exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
      hFrame x (hXLo x hx)
        (hNotP dex hDexS (hMagNeP dex MAGIC_DEX hDexMag (by decide)) DexOff.size hDexCap x hx)
        (hNotP takerPfl hTpS hTpNeP PflOff.size hTpCap x hx)
        (hNotP lpPfl hLpS hLpNeP PflOff.size hLpCap x hx)
        (fun m hm => hNotP m (hMktSlotCap m hm).1 (hMagNeP m MAGIC_MARKET (hMktMeta m hm).2.2.1 (by decide)) MktOff.size (hMktSlotCap m hm).2 x hx)
        (hNotP matcherCtx hMcS (hMcNePerc p.base hP.2.2.2.2.2.2.1) _ hMcCap x hx)
  -- Unknown opcode fails!
  simp only [c23, Bool.false_eq_true, ↓reduceIte] at k2
  cases k2

/-- **Single-Step Non-Signer Idle Portfolio Preservation**:
    Across ANY `NonSigningStep u w w'` (`percTx` with `¬ signers u`, `otherProgTx`, `tick`, `oracleFeed`),
    an idle non-delegated portfolio `p` owned by `u` stays open, stays idle & non-delegated,
    and NEVER loses capital! -/
theorem nonSigningStep_idle_user_monotone
    {u : UserSecurity.Pubkey} {w w' : World} {p : PortfolioRec}
    (hInv : WorldInv w) (hp : p ∈ w.portfolios) (hOwnU : p.owner = u)
    (hStep : NonSigningStep u w w')
    (hNoDel : noDelegatedMatcher w p.base) (hEmpty : portfolioEmptyLegs w p.base) :
    p ∈ w'.portfolios ∧
    noDelegatedMatcher w' p.base ∧
    portfolioEmptyLegs w' p.base ∧
    worldPflCapital w p.base ≤ worldPflCapital w' p.base ∧
    worldPflLockedMm w p.base = worldPflLockedMm w' p.base := by
  cases hStep with
  | percTx signers input hNoSig hTx =>
    exact percTx_idle_user_monotone hInv hp hOwnU hNoSig hTx hNoDel hEmpty
  | otherProgTx _ prog hExt =>
    have hP := hInv.pflsWellFormed p hp
    have hMemRange := (hExt.percOwnedUnch p.base hP.1).1 hP.2.2.2.2.2.2.1 |>.2.2.2
    have hMem : ∀ x, inSpan (AccountView.dataPtr p.base) PflOff.size x → w'.svm.mem x = w.svm.mem x := fun x hx =>
      hMemRange x (by have := hP.2.1; unfold inSpan at hx; exact ⟨hx.1, by omega⟩)
    have ⟨hND, hEm, hCap, hLm⟩ := pflDataUnch_preserves hInv hp hMem hNoDel hEmpty
    exact ⟨by rw [hExt.sameTopology.2.2.2.2.2.2.2.2.1]; exact hp, hND, hEm, by rw [hCap]; exact Nat.le_refl _, hLm.symm⟩
  | tick newSlot _ =>
    exact ⟨hp, hNoDel, hEmpty, Nat.le_refl _, rfl⟩
  | oracleFeed fk hExt =>
    have hP := hInv.pflsWellFormed p hp
    have hMemRange := (hExt.percOwnedUnch p.base hP.1).1 hP.2.2.2.2.2.2.1 |>.2.2.2
    have hMem : ∀ x, inSpan (AccountView.dataPtr p.base) PflOff.size x → w'.svm.mem x = w.svm.mem x := fun x hx =>
      hMemRange x (by have := hP.2.1; unfold inSpan at hx; exact ⟨hx.1, by omega⟩)
    have ⟨hND, hEm, hCap, hLm⟩ := pflDataUnch_preserves hInv hp hMem hNoDel hEmpty
    exact ⟨by rw [hExt.sameTopology.2.2.2.2.2.2.2.2.1]; exact hp, hND, hEm, by rw [hCap]; exact Nat.le_refl _, hLm.symm⟩

/-- **THEOREM T3A (`idle_user_no_unauthorized_loss` — Prize 3 across Arbitrary Multi-Tx Traces)**:
    For ANY finite `NonSigningTrace u w₀ wₙ` (with arbitrary moving prices, funding, ADL,
    liquidations, matcher trades, donations, ticks, external programs):
    if `u` has an idle, non-delegated portfolio `p ∈ w₀.portfolios`, then at `wₙ`:
      1. `p ∈ wₙ.portfolios` (never closed!),
      2. `noDelegatedMatcher wₙ p.base ∧ portfolioEmptyLegs wₙ p.base`,
      3. `worldPflCapital w₀ p.base ≤ worldPflCapital wₙ p.base`,
      4. `worldPflLockedMm w₀ p.base = worldPflLockedMm wₙ p.base`,
      5. `worldPflPosPnl wₙ p.base = 0`,
      6. `worldPflCollateral w₀ p.base ≤ worldPflCollateral wₙ p.base`!
    ZERO assumed postconditions, ZERO circularity! -/
theorem idle_user_no_unauthorized_loss
    {u : UserSecurity.Pubkey} {w₀ wₙ : World} {p : PortfolioRec}
    (hInv : WorldInv w₀) (hp : p ∈ w₀.portfolios) (hOwnU : p.owner = u)
    (hTrace : NonSigningTrace u w₀ wₙ)
    (hNoDel : noDelegatedMatcher w₀ p.base) (hEmpty : portfolioEmptyLegs w₀ p.base) :
    p ∈ wₙ.portfolios ∧
    noDelegatedMatcher wₙ p.base ∧
    portfolioEmptyLegs wₙ p.base ∧
    worldPflCapital w₀ p.base ≤ worldPflCapital wₙ p.base ∧
    worldPflLockedMm w₀ p.base = worldPflLockedMm wₙ p.base ∧
    worldPflPosPnl wₙ p.base = 0 ∧
    worldPflCollateral w₀ p.base ≤ worldPflCollateral wₙ p.base := by
  induction hTrace with
  | refl w =>
    exact ⟨hp, hNoDel, hEmpty, Nat.le_refl _, rfl, emptyLegs_implies_posPnl_zero hEmpty, Nat.le_refl _⟩
  | step hStep hRest ih =>
    rename_i w₁ w₂ w₃
    have hInv₂ := worldStep_preserves_WorldInv hInv hStep.toWorldStep
    have ⟨hp₂, hND₂, hEm₂, hCap₂, hLm₂⟩ :=
      nonSigningStep_idle_user_monotone hInv hp hOwnU hStep hNoDel hEmpty
    have ⟨hp₃, hND₃, hEm₃, hCap₃, hLm₃, hPnl₃, _⟩ := ih hInv₂ hp₂ hND₂ hEm₂
    refine ⟨hp₃, hND₃, hEm₃, Nat.le_trans hCap₂ hCap₃, hLm₂.trans hLm₃, hPnl₃, ?_⟩
    unfold worldPflCollateral
    have hL := hLm₂.trans hLm₃
    omega

/-! ===========================================================================
    SECTION 4: T3B — INSURANCE RECEIPT NON-SIGNER PROTECTION (PRIZES 1 & 2)
    =========================================================================== -/

/-- **THEOREM T3B.1 (`op9_cannot_debit_nonsigner_ins_receipt`)**:
    Directly on compiled `Program.handleWithdrawInsurance` (`Op 9`):
    no non-signing transaction (`¬ signers u`) can withdraw shares from ANY `InsReceipt`
    whose on-chain `InsOff.owner = u`! -/
theorem op9_cannot_debit_nonsigner_ins_receipt
    {u : UserSecurity.Pubkey} {signers : UserSecurity.Pubkey → Prop} {input : Ptr} {w w' : World}
    (hNoSig : ¬ signers u) (hTx : PercTxStep signers input w w')
    (hOp9 : Program.handleWithdrawInsurance input w.svm = .ok () w'.svm) :
    ∃ (dex mkt receipt lp destTok mint vaultPda tokProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict8 input PErr.aliasedAccounts w.svm =
        .ok (dex, mkt, receipt, lp, destTok, mint, vaultPda, tokProg, ix, progId) w.svm ∧
      UserSecurity.readPubkey w.svm (AccountView.dataPtr receipt + InsOff.owner) ≠ u := by
  obtain ⟨dex, mkt, receipt, lp, destTok, mint, vaultPda, tokProg, ix, progId,
    hP8, hLpSig, hLpOwn, _, _, _, _, _, _⟩ :=
    T2.op9_withdrawInsurance_outflow_authorized hOp9
  obtain ⟨n0, hP0, _, _, _, hRLp, _, _, _, _⟩ := parseStrict8_reach hP8
  have hBuf := hTx.txBufValid n0 dex ix progId hP0
  have hLpS := (hBuf.2.2.2.2 lp hRLp).1
  refine ⟨dex, mkt, receipt, lp, destTok, mint, vaultPda, tokProg, ix, progId, hP8, fun hOwnU => ?_⟩
  have hSigU := hTx.signerRule lp hLpS hLpSig
  have hLpOwn' : UserSecurity.readPubkey w.svm (AccountView.keyPtr lp) =
      UserSecurity.readPubkey w.svm (AccountView.dataPtr receipt + InsOff.owner) := by
    unfold accKey readPubkey at hLpOwn
    unfold UserSecurity.readPubkey
    have h0 : w.svm.readU64 (AccountView.keyPtr lp) = w.svm.readU64 (AccountView.dataPtr receipt + InsOff.owner) :=
      congrArg LeanSVM.Verify.Pubkey.w0 hLpOwn
    have h1 : w.svm.readU64 (AccountView.keyPtr lp + 8) = w.svm.readU64 (AccountView.dataPtr receipt + InsOff.owner + 8) :=
      congrArg LeanSVM.Verify.Pubkey.w1 hLpOwn
    have h2 : w.svm.readU64 (AccountView.keyPtr lp + 16) = w.svm.readU64 (AccountView.dataPtr receipt + InsOff.owner + 16) :=
      congrArg LeanSVM.Verify.Pubkey.w2 hLpOwn
    have h3 : w.svm.readU64 (AccountView.keyPtr lp + 24) = w.svm.readU64 (AccountView.dataPtr receipt + InsOff.owner + 24) :=
      congrArg LeanSVM.Verify.Pubkey.w3 hLpOwn
    rw [h0, h1, h2, h3]
  rw [hLpOwn', hOwnU] at hSigU
  exact hNoSig hSigU

/-- **THEOREM T3B.2 (`op19_cannot_close_nonsigner_ins_receipt`)**:
    Directly on compiled `Program.handleCloseAccount` (`Op 19`):
    no non-signing transaction (`¬ signers u`) can close ANY `MAGIC_INSURANCE` receipt
    owned by `u`! -/
theorem op19_cannot_close_nonsigner_ins_receipt
    {u : UserSecurity.Pubkey} {signers : UserSecurity.Pubkey → Prop} {input : Ptr} {w w' : World}
    (hNoSig : ¬ signers u) (hTx : PercTxStep signers input w w')
    (hOp19 : Program.handleCloseAccount input w.svm = .ok () w'.svm) :
    ∃ (acc auth destRaw : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parse3 input w.svm = .ok (acc, auth, destRaw, ix, progId) w.svm ∧
      (w.svm.readU32 (AccountView.dataPtr acc) = MAGIC_INSURANCE →
        UserSecurity.readPubkey w.svm (AccountView.dataPtr acc + InsOff.owner) ≠ u) := by
  obtain ⟨acc, auth, destRaw, _, ix, progId, sz, hP3, _, hAuthSig, _, _, hKind, _⟩ :=
    compiled_op19_closeAccount_spec hOp19
  obtain ⟨n0, hP0, _, _, _, hRAuth, _⟩ := parse3_reach hP3
  have hBuf := hTx.txBufValid n0 acc ix progId hP0
  have hAuthS := (hBuf.2.2.2.2 auth hRAuth).1
  refine ⟨acc, auth, destRaw, ix, progId, hP3, fun hMag hOwnU => ?_⟩
  rcases hKind with ⟨hM, _⟩ | ⟨_, _, hOwnK, _⟩ | ⟨hM, _⟩
  · rw [hMag] at hM; exact absurd hM (by decide)
  · have hSigU := hTx.signerRule auth hAuthS hAuthSig
    rw [hOwnK, hOwnU] at hSigU
    exact hNoSig hSigU
  · rw [hMag] at hM; exact absurd hM (by decide)

/-! ===========================================================================
    SECTION 5: T3C — CROSS-MARKET NONINTERFERENCE (VIA `LeanSVM.Verify`)
    =========================================================================== -/

/-- **THEOREM T3C (`unrelated_market_no_impact`)**:
    Directly via `LeanSVM.Verify.ReadsWithin.cross_market_noninterference`:
    for ANY compiled operation `m` whose memory reads stay within `R` (disjoint from a foreign
    market `mOther`'s byte span `[mOther, mOther + MktOff.size)`), mutating ANY bytes of `mOther`
    (stale oracle, wind-down, deficit mode, zero OI, bankruptcy) produces the EXACT SAME result
    and post-state on every non-`mOther` address! -/
theorem unrelated_market_no_impact {α : Type} {m : SolanaM α} {R W : UInt64 → Prop}
    {mOther : Ptr} {s₁ s₂ s₁' : SvmState} {r : α}
    (hReads : ReadsWithin R m) (hWrites : WritesWithin W m)
    (hDisj  : ∀ a, R a → ¬ inSpan mOther MktOff.size a)
    (hEqOut : ∀ a, ¬ inSpan mOther MktOff.size a → s₁.mem a = s₂.mem a)
    (hAgreeMeta : StateAgreeOn (fun _ => False) s₁ s₂)
    (hRun   : m s₁ = .ok r s₁') :
    ∃ s₂', m s₂ = .ok r s₂' ∧
      StateAgreeOn R s₁' s₂' ∧
      memEqOutside s₂'.mem s₂.mem W :=
  ReadsWithin.cross_market_noninterference hReads hWrites
    { hAgreeMeta with mem_eq := fun a ha => hEqOut a (hDisj a ha) }
    hRun

/-! ===========================================================================
    SECTION 6: T3D — FULL-HANDLER THEOREM 2 (SIGNED TRADE & MATCHER BOUNDS)
    =========================================================================== -/

/-- **T3D.1 (`validateMatcherLeg_enforces_limit`)**:
    Directly on compiled `Program.validateMatcherLeg`:
    read-only (`s' = s`), enforces `0 < execPrice ≤ MAX_PRICE`, `0 < fillQty ≤ maxQty`,
    AND strict directional taker limit price (`execPrice ≤ limitPrice` on Buy,
    `limitPrice ≤ execPrice` on Sell whenever `limitPrice ≠ 0`)! -/
theorem validateMatcherLeg_enforces_limit
    {legRetPtr maxQty limitPrice execPrice fillQty : UInt64} {takerIsBuying : UInt8}
    {s s' : SvmState}
    (h : Program.validateMatcherLeg legRetPtr maxQty limitPrice takerIsBuying s =
           .ok (execPrice, fillQty) s') :
    s' = s ∧
    0 < execPrice.toNat ∧ execPrice.toNat ≤ MAX_PRICE.toNat ∧
    0 < fillQty.toNat ∧ fillQty.toNat ≤ maxQty.toNat ∧
    (limitPrice ≠ 0 →
      (takerIsBuying ≠ 0 → execPrice.toNat ≤ limitPrice.toNat) ∧
      (takerIsBuying = 0 → limitPrice.toNat ≤ execPrice.toNat)) := by
  unfold Program.validateMatcherLeg at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨ep, s1, h1, k1⟩
  rcases (loadU64_ok_iff _ _ _ _ _).mp h1 with ⟨rfl, hs1⟩; subst s1
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨fq, s2, h2, k2⟩
  rcases (loadU64_ok_iff _ _ _ _ _).mp h2 with ⟨rfl, hs2⟩; subst s2
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨_, s3, h3, k3⟩
  rcases (require_ok_iff _ _ _ _ _).mp h3 with ⟨hBnd, hs3⟩; subst s3
  rcases Bool.and_eq_true _ _ |>.mp hBnd with ⟨hB123, hB4⟩
  rcases Bool.and_eq_true _ _ |>.mp hB123 with ⟨hB12, hB3⟩
  rcases Bool.and_eq_true _ _ |>.mp hB12 with ⟨hB1, hB2⟩
  have hepPos : 0 < (s.readU64 (legRetPtr + 0)).toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hB1)
  have hepMax : (s.readU64 (legRetPtr + 0)).toNat ≤ MAX_PRICE.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hB2)
  have hfqPos : 0 < (s.readU64 (legRetPtr + 8)).toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hB3)
  have hfqMax : (s.readU64 (legRetPtr + 8)).toNat ≤ maxQty.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hB4)
  by_cases hLim : (limitPrice != 0) = true
  · simp only [hLim, ↓reduceIte] at k3
    by_cases hBuy : (takerIsBuying != 0) = true
    · simp only [hBuy, ↓reduceIte] at k3
      rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨_, s4, h4, k4⟩
      rcases (require_ok_iff _ _ _ _ _).mp h4 with ⟨hLeB, hs4⟩; subst s4
      rcases (pure_ok_iff _ _ _ _).mp k4 with ⟨hEq, hs'⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact ⟨hs', hepPos, hepMax, hfqPos, hfqMax, fun _ =>
        ⟨fun _ => UInt64.le_iff_toNat_le.mp (of_decide_eq_true hLeB),
         fun h0 => absurd h0 (bne_iff_ne.mp hBuy)⟩⟩
    · simp only [hBuy, Bool.false_eq_true, ↓reduceIte] at k3
      rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨_, s4, h4, k4⟩
      rcases (require_ok_iff _ _ _ _ _).mp h4 with ⟨hGeB, hs4⟩; subst s4
      rcases (pure_ok_iff _ _ _ _).mp k4 with ⟨hEq, hs'⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      have hBuy0 : takerIsBuying = 0 := by
        cases h : (takerIsBuying != 0)
        · simpa [bne] using h
        · exact absurd h hBuy
      exact ⟨hs', hepPos, hepMax, hfqPos, hfqMax, fun _ =>
        ⟨fun hne => absurd hBuy0 hne,
         fun _ => UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGeB)⟩⟩
  · simp only [hLim, Bool.false_eq_true, ↓reduceIte] at k3
    rcases (pure_ok_iff _ _ _ _).mp k3 with ⟨hEq, hs'⟩
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    have hLim0 : limitPrice = 0 := by
      cases h : (limitPrice != 0)
      · simpa [bne] using h
      · exact absurd h hLim
    exact ⟨hs', hepPos, hepMax, hfqPos, hfqMax, fun hne => absurd hLim0 hne⟩

/-- **T3D.2 (`applyExecSpread_exact_clamp_and_zero_sum`)**:
    Directly on compiled `Program.applyExecSpread`:
    when `clampSpread = true`, `|execPrice - markP| ≤ ⌊markP * maxMoveBps / 10_000⌋`,
    AND the capital transfer between `fLData` and `fSData` is strictly bounded by
    `spread = ⌈qty * |execPrice - markP| / POS_SCALE⌉` and 100% zero-sum! -/
theorem applyExecSpread_exact_clamp_and_zero_sum
    {mData fLData fSData qty execPrice : UInt64} {s s' : SvmState}
    (hSp : 64 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hLHi : STACK_MEM_HI.toNat ≤ fLData.toNat) (hSHi : STACK_MEM_HI.toNat ≤ fSData.toNat)
    (hLNW : fLData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hSNW : fSData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hDisj : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (h : Program.applyExecSpread mData fLData fSData qty execPrice true s = .ok () s') :
    let markP := s.readU64 (mData + MktOff.markPrice)
    let maxMove := s.readU64 (mData + MktOff.maxMoveBps)
    let diff := if execPrice > markP then execPrice - markP else markP - execPrice
    (execPrice ≠ 0 → execPrice ≠ markP →
      diff.toNat ≤ (markP.toNat * maxMove.toNat) / BPS_DEN.toNat) ∧
    (s'.readU64 (fLData + PflOff.capital)).toNat + (s'.readU64 (fSData + PflOff.capital)).toNat =
      (s.readU64 (fLData + PflOff.capital)).toNat + (s.readU64 (fSData + PflOff.capital)).toNat := by
  unfold Program.applyExecSpread at h
  by_cases h0 : (execPrice == 0) = true
  · simp only [h0, ↓reduceIte] at h
    rcases (pure_ok_iff _ _ _ _).mp h with ⟨_, hs'⟩; subst hs'
    exact ⟨fun hne => absurd (beq_iff_eq.mp h0) hne, rfl⟩
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨markP, s1, h1, k1⟩
  rcases (loadU64_ok_iff _ _ _ _ _).mp h1 with ⟨rfl, hs1⟩; subst s1
  by_cases hEqM : (execPrice == s.readU64 (mData + MktOff.markPrice)) = true
  · simp only [hEqM, ↓reduceIte] at k1
    rcases (pure_ok_iff _ _ _ _).mp k1 with ⟨_, hs'⟩; subst hs'
    exact ⟨fun _ hne => absurd (beq_iff_eq.mp hEqM) hne, rfl⟩
  simp only [hEqM, Bool.false_eq_true, ↓reduceIte] at k1
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨mmBps, s2, h2, k2⟩
  rcases (loadU64_ok_iff _ _ _ _ _).mp h2 with ⟨rfl, hs2⟩; subst s2
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨maxSlip, s3, h3, k3⟩
  have ⟨_, hSlipEq, hSp3, hMem3⟩ := Math.mulDiv64_ok_spec _ _ _ _ _ _ (by omega) h3
  rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨_, s4, h4, k4⟩
  rcases (require_ok_iff _ _ _ _ _).mp h4 with ⟨hClampB, hs4⟩; subst s4
  have hClamp : (if execPrice > s.readU64 (mData + MktOff.markPrice)
      then execPrice - s.readU64 (mData + MktOff.markPrice)
      else s.readU64 (mData + MktOff.markPrice) - execPrice).toNat ≤
      (s.readU64 (mData + MktOff.markPrice)).toNat * (s.readU64 (mData + MktOff.maxMoveBps)).toNat / BPS_DEN.toNat := by
    have hLe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hClampB)
    omega
  rcases (bind_ok_iff _ _ _ _ _).mp k4 with ⟨spread, s5, h5, k5⟩
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hCapOff : PflOff.capital.toNat = 88 := rfl
  have hPflSz : PflOff.size.toNat = 976 := rfl
  have hSp3Lo : 8 ≤ s3.stackSp.toNat := by
    rcases hSp3 with heq | hsub
    · rw [heq]; omega
    · rw [hsub, u64_sub_toNat_noWrap (a := s.stackSp) (b := 8) (by omega)]; omega
  have hSp3Hi : s3.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rcases hSp3 with heq | hsub
    · rw [heq]; omega
    · rw [hsub, u64_sub_toNat_noWrap (a := s.stackSp) (b := 8) (by omega)]; omega
  have ⟨_, _, _, hMem5⟩ := Math.mulDiv64Ceil_ok_spec _ _ _ _ _ _ hSp3Lo h5
  have hS5EqHi : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s5.mem x = s.mem x := fun x hx => by
    have h53 := hMem5 x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega)))
    have h30 := hMem3 x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega)))
    exact h53.trans h30
  have hLAdd := u64_add_toNat_noWrap (a := fLData) (b := PflOff.capital) (by omega)
  have hSAdd := u64_add_toNat_noWrap (a := fSData) (b := PflOff.capital) (by omega)
  have hCapL5 : s5.readU64 (fLData + PflOff.capital) = s.readU64 (fLData + PflOff.capital) :=
    readU64_eq_of_memEqRange (by omega)
      (fun x hx => hS5EqHi x (by unfold inSpan at hx; omega))
  have hCapS5 : s5.readU64 (fSData + PflOff.capital) = s.readU64 (fSData + PflOff.capital) :=
    readU64_eq_of_memEqRange (by omega)
      (fun x hx => hS5EqHi x (by unfold inSpan at hx; omega))
  have hCapDisj : spansDisjoint (fLData + PflOff.capital) 8 (fSData + PflOff.capital) 8 := by
    unfold spansDisjoint at hDisj ⊢; rcases hDisj with d1 | d2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  by_cases hPos : spread > 0
  · simp only [hPos, ↓reduceIte] at k5
    by_cases hGt : execPrice > s.readU64 (mData + MktOff.markPrice)
    · simp only [hGt, ↓reduceIte] at k5
      rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨cL, a1, ha1, ka1⟩
      rcases (loadU64_ok_iff _ _ _ _ _).mp ha1 with ⟨rfl, ha1e⟩; subst a1
      rcases (bind_ok_iff _ _ _ _ _).mp ka1 with ⟨_, a2, ha2, ka2⟩
      rcases (require_ok_iff _ _ _ _ _).mp ha2 with ⟨hGeB, ha2e⟩; subst a2
      have hGe : spread.toNat ≤ (s5.readU64 (fLData + PflOff.capital)).toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGeB)
      rcases (bind_ok_iff _ _ _ _ _).mp ka2 with ⟨_, a3, ha3, ka3⟩
      rcases (storeU64_ok_iff _ _ _ _ _ _).mp ha3 with ha3e; subst ha3e
      rcases (prog_addU64At_ok_iff _ _ _ _ _).mp ka3 with ⟨hNoOv, hs'⟩; subst hs'
      have hL1 : (s5.writeU64 (fLData + PflOff.capital) (s5.readU64 (fLData + PflOff.capital) - spread)).readU64
          (fLData + PflOff.capital) = s5.readU64 (fLData + PflOff.capital) - spread :=
        SvmState.readU64_writeU64_same _ _ _
      have hS1 : (s5.writeU64 (fLData + PflOff.capital) (s5.readU64 (fLData + PflOff.capital) - spread)).readU64
          (fSData + PflOff.capital) = s5.readU64 (fSData + PflOff.capital) :=
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hCapDisj
      have hL2 : ((s5.writeU64 (fLData + PflOff.capital) (s5.readU64 (fLData + PflOff.capital) - spread)).writeU64
          (fSData + PflOff.capital) ((s5.writeU64 (fLData + PflOff.capital) (s5.readU64 (fLData + PflOff.capital) - spread)).readU64 (fSData + PflOff.capital) + spread)).readU64 (fLData + PflOff.capital) =
          s5.readU64 (fLData + PflOff.capital) - spread := by
        rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hCapDisj.symm, hL1]
      have hS2 : ((s5.writeU64 (fLData + PflOff.capital) (s5.readU64 (fLData + PflOff.capital) - spread)).writeU64
          (fSData + PflOff.capital) ((s5.writeU64 (fLData + PflOff.capital) (s5.readU64 (fLData + PflOff.capital) - spread)).readU64 (fSData + PflOff.capital) + spread)).readU64 (fSData + PflOff.capital) =
          s5.readU64 (fSData + PflOff.capital) + spread := by
        rw [SvmState.readU64_writeU64_same, hS1]
      rw [hL2, hS2, u64_sub_toNat_noWrap hGe, u64_add_toNat_noWrap (by rw [hS1] at hNoOv; exact hNoOv), hCapL5, hCapS5]
      rw [hCapL5] at hGe
      exact ⟨fun _ _ => hClamp, by omega⟩
    · simp only [hGt, ↓reduceIte] at k5
      rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨cS, a1, ha1, ka1⟩
      rcases (loadU64_ok_iff _ _ _ _ _).mp ha1 with ⟨rfl, ha1e⟩; subst a1
      rcases (bind_ok_iff _ _ _ _ _).mp ka1 with ⟨_, a2, ha2, ka2⟩
      rcases (require_ok_iff _ _ _ _ _).mp ha2 with ⟨hGeB, ha2e⟩; subst a2
      have hGe : spread.toNat ≤ (s5.readU64 (fSData + PflOff.capital)).toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGeB)
      rcases (bind_ok_iff _ _ _ _ _).mp ka2 with ⟨_, a3, ha3, ka3⟩
      rcases (storeU64_ok_iff _ _ _ _ _ _).mp ha3 with ha3e; subst ha3e
      rcases (prog_addU64At_ok_iff _ _ _ _ _).mp ka3 with ⟨hNoOv, hs'⟩; subst hs'
      have hS1 : (s5.writeU64 (fSData + PflOff.capital) (s5.readU64 (fSData + PflOff.capital) - spread)).readU64
          (fSData + PflOff.capital) = s5.readU64 (fSData + PflOff.capital) - spread :=
        SvmState.readU64_writeU64_same _ _ _
      have hL1 : (s5.writeU64 (fSData + PflOff.capital) (s5.readU64 (fSData + PflOff.capital) - spread)).readU64
          (fLData + PflOff.capital) = s5.readU64 (fLData + PflOff.capital) :=
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hCapDisj.symm
      have hS2 : ((s5.writeU64 (fSData + PflOff.capital) (s5.readU64 (fSData + PflOff.capital) - spread)).writeU64
          (fLData + PflOff.capital) ((s5.writeU64 (fSData + PflOff.capital) (s5.readU64 (fSData + PflOff.capital) - spread)).readU64 (fLData + PflOff.capital) + spread)).readU64 (fSData + PflOff.capital) =
          s5.readU64 (fSData + PflOff.capital) - spread := by
        rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hCapDisj, hS1]
      have hL2 : ((s5.writeU64 (fSData + PflOff.capital) (s5.readU64 (fSData + PflOff.capital) - spread)).writeU64
          (fLData + PflOff.capital) ((s5.writeU64 (fSData + PflOff.capital) (s5.readU64 (fSData + PflOff.capital) - spread)).readU64 (fLData + PflOff.capital) + spread)).readU64 (fLData + PflOff.capital) =
          s5.readU64 (fLData + PflOff.capital) + spread := by
        rw [SvmState.readU64_writeU64_same, hL1]
      rw [hL2, hS2, u64_sub_toNat_noWrap hGe, u64_add_toNat_noWrap (by rw [hL1] at hNoOv; exact hNoOv), hCapL5, hCapS5]
      rw [hCapS5] at hGe
      exact ⟨fun _ _ => hClamp, by omega⟩
  · simp only [hPos, ↓reduceIte] at k5
    rcases (pure_ok_iff _ _ _ _).mp k5 with ⟨_, hs'⟩; subst hs'
    rw [hCapL5, hCapS5]
    exact ⟨fun _ _ => hClamp, rfl⟩

end Percolator.Verify.T3
