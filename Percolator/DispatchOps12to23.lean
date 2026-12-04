/-
  Percolator.DispatchOps12to23
  Pure-kernel compiled per-opcode conservation, account-binding, authorization, and
  memory-frame proofs for Opcodes 12..23 + `op ≥ 24` directly on `Percolator.Program.*`:
    - Op 12: `handleLiquidate` (mode 0 Pure ADL & mode 1 Vault/Counterparty takeover + liqFee)
    - Op 13: `handleClearDeadLeg` (`KernelRel1`)
    - Op 14: `handleStartWindDown` (`status: ACTIVE → WINDDOWN`)
    - Op 15: `handleForceClosePair` (`KernelRel2`)
    - Op 16: `handleResolveMarket` (`status: WINDDOWN → RESOLVED` + `sweepResolvedDust`)
    - Op 17: `handleClaimResolved` (`KernelRel1` + `sweepResolvedDust`)
    - Op 18: `handleTombstoneMarket` (`status: RESOLVED → TOMBSTONED`, all 9 fields == 0)
    - Op 19: `handleCloseAccount` (`MAGIC_PORTFOLIO`/`MAGIC_INSURANCE`/`MAGIC_MARKET` → `MAGIC_CLOSED`)
    - Op 20: `handleSweepSurplus` (`V -= sweepAmt, S -= sweepAmt, splBalance(vaultPda) -= sweepAmt`)
    - Op 21: `handleClaimReward` (`V -= claimAmt, F -= claimAmt, mkt.rew -= claimAmt`)
    - Op 22: `handleSetPortfolioMatcher` (owner-signed `pfl.matcherCtx` bind/revoke)
    - Op 23: `handleTradeWithMatcher` (0-signer CPI-Out + `AgaveOwnerRule` + multi-market `k ∈ [1..8]`!)
    - `op ≥ 24`: unconditionally fails (`PErr.invalidInstruction`)

  ZERO `sorry`, ZERO custom axioms, ZERO `bv_decide`: strictly `[propext, Classical.choice, Quot.sound]`.
-/
import Percolator.DispatchOps0to11

namespace Percolator.UserSecurity

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator
open Percolator.Program

private theorem ops12_ite_true {p : Prop} [Decidable p] {α : Type} {a b : SvmState → α}
    {s : SvmState} {r : α} (hp : p) (h : (if p then a else b) s = r) : a s = r := by
  rw [ite_eq_left_iff.mpr (fun hn => absurd hp hn)] at h; exact h

private theorem ops12_ite_false {p : Prop} [Decidable p] {α : Type} {a b : SvmState → α}
    {s : SvmState} {r : α} (hp : ¬ p) (h : (if p then a else b) s = r) : b s = r := by
  rw [ite_eq_right_iff.mpr (fun ht => absurd ht hp)] at h; exact h

private theorem spansDisjoint_not_inSpan' {b1 l1 b2 l2 a : UInt64}
    (hd : spansDisjoint b1 l1 b2 l2) (h1 : inSpan b1 l1 a) : ¬ inSpan b2 l2 a := by
  intro h2; unfold inSpan at h1 h2; rcases hd with h | h <;> omega

private theorem nextCursor_eq_of_memAbove {acc p : Ptr} {sz : UInt64} {s s1 : SvmState}
    (hBuf : ValidAccBuf acc sz)
    (hM : ∀ a : UInt64, acc.toNat ≤ a.toNat → a.toNat < acc.toNat + 88 → s1.mem a = s.mem a)
    (h : AccountView.nextCursor acc s1 = .ok p s1) :
    AccountView.nextCursor acc s = .ok p s := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hDlen := u64_add_toNat_noWrap acc ABI.accDataLenOffset (by have := hBuf.2; omega)
  have hDup : s1.readU8 acc = s.readU8 acc := hM acc (Nat.le_refl _) (by omega)
  have hLen : s1.readU64 (acc + ABI.accDataLenOffset) = s.readU64 (acc + ABI.accDataLenOffset) :=
    readU64_eq_of_mem_span_pure s1 s _ (by have := hBuf.2; omega) (fun a h1 h2 => hM a (by omega) (by omega))
  unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at h ⊢
  dsimp only [Bind.bind, SolanaM.bind] at h ⊢
  by_cases hd : (s1.readU8 acc == ABI.nonDupMarker) = true
  · have hd' : (s.readU8 acc == ABI.nonDupMarker) = true := by rw [← hDup]; exact hd
    simp only [hd, ↓reduceIte] at h; simp only [hd', ↓reduceIte]
    dsimp only [SolanaM.bind, Pure.pure, SolanaM.pure] at h ⊢
    rw [← hLen]; injection h with hp _; rw [hp]
  · have hdf : (s1.readU8 acc == ABI.nonDupMarker) = false := Bool.eq_false_iff.mpr hd
    have hd' : (s.readU8 acc == ABI.nonDupMarker) = false := by rw [← hDup]; exact hdf
    simp only [hdf, Bool.false_eq_true, ↓reduceIte] at h
    simp only [hd', Bool.false_eq_true, ↓reduceIte]
    injection h with hp _; rw [hp]; rfl

private theorem delta1_of_mkt_neutral {d m p : Ptr} (hL : ValidLayout1 d m p) (s : SvmState)
    (off v : UInt64)
    (hBound : off.toNat + 8 ≤ MktOff.size.toNat := by decide)
    (hNotMeta : 48 ≤ off.toNat := by decide)
    (hNotRes  : off.toNat + 8 ≤ 216 ∨ 224 ≤ off.toNat := by decide)
    (hNotIns  : off.toNat + 8 ≤ 224 ∨ 232 ≤ off.toNat := by decide)
    (hNotRewB : off.toNat + 8 ≤ 352 ∨ 360 ≤ off.toNat := by decide)
    (hNotRew  : off.toNat + 8 ≤ 360 ∨ 368 ≤ off.toNat := by decide)
    (hNotSh   : off.toNat + 8 ≤ 248 ∨ 256 ≤ off.toNat := by decide) :
    AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 s (s.writeU64 (m + off) v) :=
  delta1_write_mkt_neutral hL s off v hBound hNotMeta hNotRes hNotIns hNotRewB hNotRew hNotSh

private theorem parseStrict1_ok_pure {input dupErr : UInt64}
    {res : AccountView × LeanSVM.ByteSlice × Ptr} {s s' : SvmState}
    (h : parseStrict1 input dupErr s = .ok res s') : s' = s := by
  unfold parseStrict1 parse1 numAccounts at h
  obtain ⟨p, s1, h1, k1⟩ := bind_ok_elim h
  have hs1 : s1 = s := by
    obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim h1; have ⟨_, hsa1⟩ := rawLoadU64_ok_pure ha1; subst a1
    obtain ⟨_, a2, ha2, ka2⟩ := bind_ok_elim ka1; have ⟨_, hsa2⟩ := require_ok_elim ha2; subst a2
    obtain ⟨_, a3, ha3, ka3⟩ := bind_ok_elim ka2; rw [nextCursor_ok_pure ha3] at ka3
    obtain ⟨_, a4, ha4, ka4⟩ := bind_ok_elim ka3; rw [skipAccounts_ok_pure ha4] at ka4
    obtain ⟨_, a5, ha5, ka5⟩ := bind_ok_elim ka4; have ⟨_, hsa5⟩ := rawLoadU64_ok_pure ha5; subst a5
    cases ka5; rfl
  subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [accRequireNonDup_ok_pure h2] at k2
  cases k2; rfl

/-! ===========================================================================
    SECTION 1: OP 13 (`handleClearDeadLeg`), OP 14 (`handleStartWindDown`),
               OP 15 (`handleForceClosePair`)
    =========================================================================== -/

/-- **Op 13 (`handleClearDeadLeg`)**:
    Works in `STATUS_ACTIVE` or `STATUS_WINDDOWN`, preserving `KernelRel1 d m p s s'`! -/
theorem compiled_op13_clearDeadLeg_spec {input : Ptr} {s s' : SvmState}
    (hSpLo : 1024 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleClearDeadLeg input s = .ok () s') :
    ∃ (dex mkt pfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict3 input PErr.aliasedAccounts s = .ok (dex, mkt, pfl, ix, progId) s ∧
      readPubkey s (AccountView.ownerPtr dex) = readPubkey s progId ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU32 (AccountView.dataPtr dex) = MAGIC_DEX ∧
      readPubkey s (AccountView.ownerPtr mkt) = readPubkey s progId ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET ∧
      readPubkey s (AccountView.ownerPtr pfl) = readPubkey s progId ∧
      s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr pfl) = MAGIC_PORTFOLIO ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr mkt + MktOff.dex) ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr pfl + PflOff.dex) ∧
      (ValidLayout1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) →
       KernelRel1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) s s') := by
  unfold Program.handleClearDeadLeg at h
  obtain ⟨⟨dex, mkt, pfl, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim h; have hs0 := parseStrict3_ok_pure h0; subst s0
  obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim k0; rw [requireWritable_ok_pure ha1] at ka1
  obtain ⟨_, a2, ha2, ka2⟩ := bind_ok_elim ka1; rw [requireWritable_ok_pure ha2] at ka2
  obtain ⟨_, a3, ha3, ka3⟩ := bind_ok_elim ka2; rw [requireWritable_ok_pure ha3] at ka3
  obtain ⟨_, a4, ha4, ka4⟩ := bind_ok_elim ka3; have ⟨hsa4, hDexOwn, hDexLen, hDexMag⟩ := checkOwnedMagic_ok_pure ha4; subst a4
  obtain ⟨_, a5, ha5, ka5⟩ := bind_ok_elim ka4; have ⟨hsa5, hMktOwn, hMktLen, hMktMag⟩ := checkOwnedMagic_ok_pure ha5; subst a5
  obtain ⟨_, a6, ha6, ka6⟩ := bind_ok_elim ka5; have ⟨hsa6, hPflOwn, hPflLen, hPflMag⟩ := checkOwnedMagic_ok_pure ha6; subst a6
  obtain ⟨_, a7, ha7, ka7⟩ := bind_ok_elim ka6; have ⟨hsa7, hMktDex⟩ := requireKeyEq_ok_pure ha7; subst a7
  obtain ⟨_, a8, ha8, ka8⟩ := bind_ok_elim ka7; have ⟨hsa8, hPflDex⟩ := requireKeyEq_ok_pure ha8; subst a8
  obtain ⟨_, a9, ha9, ka9⟩ := bind_ok_elim ka8; have ⟨_, hsa9⟩ := loadU8_ok_pure ha9; subst a9
  obtain ⟨_, a10, ha10, ka10⟩ := bind_ok_elim ka9; have ⟨_, hsa10⟩ := require_ok_elim ha10; subst a10
  refine ⟨dex, mkt, pfl, ix, progId, h0, hDexOwn, hDexLen, hDexMag, hMktOwn, hMktLen, hMktMag,
    hPflOwn, hPflLen, hPflMag, hMktDex, hPflDex, fun hL => ?_⟩
  let d := AccountView.dataPtr dex; let m := AccountView.dataPtr mkt; let p := AccountView.dataPtr pfl
  obtain ⟨curSlot, b1, hb1, kb1⟩ := bind_ok_elim ka10
  have ⟨hUb1, _⟩ := getClockSlot_ok_accUnchanged (by omega) hSpHi hb1
  have hspb1 := stack_drop_getClockSlot (by omega) hb1
  obtain ⟨mid, b2, hb2, kb2⟩ := bind_ok_elim kb1; have ⟨_, hsb2⟩ := loadU64_ok_pure hb2; subst b2
  obtain ⟨slotIdx, b3, hb3, kb3⟩ := bind_ok_elim kb2; rw [findLegLoop_ok_pure _ _ _ hb3] at kb3
  obtain ⟨_, b4, hb4, kb4⟩ := bind_ok_elim kb3; have ⟨hSlotB, hsb4⟩ := require_ok_elim hb4; subst b4
  have hSlotLt : slotIdx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlotB)
  obtain ⟨_, b5, hb5, kb5⟩ := bind_ok_elim kb4; have ⟨hsb5, _⟩ := requireKeyEq_ok_pure hb5; subst b5
  obtain ⟨side, b6, hb6, kb6⟩ := bind_ok_elim kb5; have ⟨_, hsb6⟩ := loadU8_ok_pure hb6; subst b6
  obtain ⟨rawB, b7, hb7, kb7⟩ := bind_ok_elim kb6; have ⟨_, hsb7⟩ := loadU64_ok_pure hb7; subst b7
  obtain ⟨_, b8, hb8, kb8⟩ := bind_ok_elim kb7; have ⟨_, hsb8⟩ := require_ok_elim hb8; subst b8
  obtain ⟨_, c1, hc1, kc1⟩ := bind_ok_elim kb8
  have ⟨hRc1, hspc1⟩ := compiled_settleAndRefreshLeg_rel hL hSlotLt (by omega) (Nat.le_trans hUb1.stackLe hSpHi) hc1
  have hR01 : KernelRel1 d m p s c1 := (KernelRel1.of_accUnchanged hL hUb1).trans hRc1
  have hSpC1Lo : 600 ≤ c1.stackSp.toNat := by omega
  have hSpC1Hi : c1.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hR01.stackLe hSpHi
  -- Helper after side-branch (`rawBasisSide` & `adlSide` neutral updates):
  have hAfterSide : ∀ (c2 : SvmState), KernelRel1 d m p s c2 → 500 ≤ c2.stackSp.toNat → c2.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      (do
        storeU8  (Program.legPtrAt p slotIdx) LegOff.side SIDE_FLAT
        storeU64 (Program.legPtrAt p slotIdx) LegOff.rawBasis 0
        subU64At m MktOff.activeLegs 1
        Program.syncLegMargins m p slotIdx curSlot
        Program.freeLegIfEmpty p slotIdx
        if (← loadU64 m MktOff.rawBasisLong) == 0 && (← loadU64 m MktOff.rawBasisShort) == 0 &&
           (← loadU64 m MktOff.totalPosPnl) == 0 then
          storeU8 m MktOff.deficitMode 0) c2 = .ok () s' →
      KernelRel1 d m p s s' := by
    intro c2 hRc2 hSpLo2 hSpHi2 hc2
    obtain ⟨_, d1, hd1, kd1⟩ := bind_ok_elim hc2; have hsd1 := storeU8_ok_pure hd1
    obtain ⟨_, d2, hd2, kd2⟩ := bind_ok_elim kd1; have hsd2 := storeU64_ok_pure hd2
    obtain ⟨_, d3, hd3, kd3⟩ := bind_ok_elim kd2; have ⟨_, hsd3⟩ := subU64At_ok_pure hd3
    have hD1 : AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 c2 d1 := by rw [hsd1]; exact delta1_write_leg_u8 hL c2 slotIdx LegOff.side _ hSlotLt (by decide)
    have hD2 : AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 d1 d2 := by rw [hsd2]; exact delta1_write_leg_u64 hL d1 slotIdx LegOff.rawBasis _ hSlotLt (by decide)
    have hD3 : AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 d2 d3 := by rw [hsd3]; exact delta1_of_mkt_neutral hL d2 MktOff.activeLegs _
    have hRd3 : KernelRel1 d m p s d3 := hRc2.trans (((hD1.trans hD2).trans hD3).toRel1 (by omega) (by omega) (by omega) (by omega) (by omega))
    have hSpD3 : d3.stackSp = c2.stackSp := by
      rw [hsd3, hsd2]; dsimp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]
      rw [hsd1]; rfl
    obtain ⟨_, d4, hd4, kd4⟩ := bind_ok_elim kd3
    have ⟨hRd4, _⟩ := compiled_syncLegMargins_rel hL hSlotLt (by rw [hSpD3]; omega) (by rw [hSpD3]; exact hSpHi2) hd4
    obtain ⟨_, d5, hd5, kd5⟩ := bind_ok_elim kd4
    have ⟨hRd5, _⟩ := compiled_freeLegIfEmpty_rel hL hSlotLt hd5
    have hR05 := (hRd3.trans hRd4).trans hRd5
    obtain ⟨_, d6, hd6, kd6⟩ := bind_ok_elim kd5; have ⟨_, hsd6⟩ := loadU64_ok_pure hd6; subst d6
    obtain ⟨_, d7, hd7, kd7⟩ := bind_ok_elim kd6; have ⟨_, hsd7⟩ := loadU64_ok_pure hd7; subst d7
    obtain ⟨_, d8, hd8, kd8⟩ := bind_ok_elim kd7; have ⟨_, hsd8⟩ := loadU64_ok_pure hd8; subst d8
    split at kd8
    · have hsd9 := storeU8_ok_pure kd8
      have hD9 : AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 d5 s' := by rw [hsd9]; exact delta1_write_mkt_deficit hL d5 0
      exact hR05.trans (hD9.toRel1 (by omega) (by omega) (by omega) (by omega) (by omega))
    · cases kd8; exact hR05
  by_cases hSideL : (side == SIDE_LONG) = true
  · replace kc1 := ops12_ite_true hSideL kc1
    obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim kc1; have ⟨_, hsx1⟩ := loadU64_ok_pure hx1; subst x1
    obtain ⟨_, x2, hx2, kx2⟩ := bind_ok_elim kx1; have ⟨_, hsx2⟩ := require_ok_elim hx2; subst x2
    obtain ⟨_, x3, hx3, kx3⟩ := bind_ok_elim kx2; have ⟨_, hsx3⟩ := loadU64_ok_pure hx3; subst x3
    obtain ⟨rL', x4, hx4, kx4⟩ := bind_ok_elim kx3; have ⟨_, _, _, hsx4⟩ := checkedSub64_ok_pure hx4; subst x4
    obtain ⟨_, x5, hx5, kx5⟩ := bind_ok_elim kx4; have hsx5 := storeU64_ok_pure hx5
    obtain ⟨adl', x6, hx6, kx6⟩ := bind_ok_elim kx5
    have hSpX5 : x5.stackSp = c1.stackSp := by rw [hsx5]; rfl
    have ⟨hUx6, hspx6⟩ := deriveAdlU64_ok_accUnchanged (by rw [hSpX5]; omega) (by rw [hSpX5]; exact hSpC1Hi) hx6
    obtain ⟨_, x7, hx7, kx7⟩ := bind_ok_elim kx6; have hsx7 := storeU64_ok_pure hx7
    have hDx5 : AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 c1 x5 := by rw [hsx5]; exact delta1_of_mkt_neutral hL c1 MktOff.rawBasisLong _
    have hDx7 : AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 x6 x7 := by rw [hsx7]; exact delta1_of_mkt_neutral hL x6 MktOff.adlLong _
    have hRx7 : KernelRel1 d m p s x7 :=
      ((hR01.trans (hDx5.toRel1 (by omega) (by omega) (by omega) (by omega) (by omega))).trans
        (KernelRel1.of_accUnchanged hL hUx6)).trans
        (hDx7.toRel1 (by omega) (by omega) (by omega) (by omega) (by omega))
    have hSpX7 : x7.stackSp = x6.stackSp := by rw [hsx7]; rfl
    exact hAfterSide x7 hRx7 (by rw [hSpX7]; rw [hSpX5] at hspx6; omega) (by rw [hSpX7]; exact Nat.le_trans hUx6.stackLe (by rw [hSpX5]; exact hSpC1Hi)) kx7
  · replace kc1 := ops12_ite_false hSideL kc1
    obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim kc1; have ⟨_, hsx1⟩ := loadU64_ok_pure hx1; subst x1
    obtain ⟨_, x2, hx2, kx2⟩ := bind_ok_elim kx1; have ⟨_, hsx2⟩ := require_ok_elim hx2; subst x2
    obtain ⟨_, x3, hx3, kx3⟩ := bind_ok_elim kx2; have ⟨_, hsx3⟩ := loadU64_ok_pure hx3; subst x3
    obtain ⟨rS', x4, hx4, kx4⟩ := bind_ok_elim kx3; have ⟨_, _, _, hsx4⟩ := checkedSub64_ok_pure hx4; subst x4
    obtain ⟨_, x5, hx5, kx5⟩ := bind_ok_elim kx4; have hsx5 := storeU64_ok_pure hx5
    obtain ⟨adl', x6, hx6, kx6⟩ := bind_ok_elim kx5
    have hSpX5 : x5.stackSp = c1.stackSp := by rw [hsx5]; rfl
    have ⟨hUx6, hspx6⟩ := deriveAdlU64_ok_accUnchanged (by rw [hSpX5]; omega) (by rw [hSpX5]; exact hSpC1Hi) hx6
    obtain ⟨_, x7, hx7, kx7⟩ := bind_ok_elim kx6; have hsx7 := storeU64_ok_pure hx7
    have hDx5 : AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 c1 x5 := by rw [hsx5]; exact delta1_of_mkt_neutral hL c1 MktOff.rawBasisShort _
    have hDx7 : AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 x6 x7 := by rw [hsx7]; exact delta1_of_mkt_neutral hL x6 MktOff.adlShort _
    have hRx7 : KernelRel1 d m p s x7 :=
      ((hR01.trans (hDx5.toRel1 (by omega) (by omega) (by omega) (by omega) (by omega))).trans
        (KernelRel1.of_accUnchanged hL hUx6)).trans
        (hDx7.toRel1 (by omega) (by omega) (by omega) (by omega) (by omega))
    have hSpX7 : x7.stackSp = x6.stackSp := by rw [hsx7]; rfl
    exact hAfterSide x7 hRx7 (by rw [hSpX7]; rw [hSpX5] at hspx6; omega) (by rw [hSpX7]; exact Nat.le_trans hUx6.stackLe (by rw [hSpX5]; exact hSpC1Hi)) kx7

/-- **Op 14 (`handleStartWindDown`)**:
    Transitions `mkt.status` from `STATUS_ACTIVE` → `STATUS_WINDDOWN` and stamps `windDownSlot`,
    preserving `magic`, `dex`, `rewardBps`, `insurance`, `realizedPool`, `rewardAccrued`, `oiLong`, `oiShort`,
    and EVERY byte outside `mkt.{status, windDownSlot}`! -/
theorem compiled_op14_startWindDown_spec {input : Ptr} {s s' : SvmState}
    (hSpLo : 64 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleStartWindDown input s = .ok () s') :
    ∃ (mkt caller : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, caller, ix, progId) s ∧
      s.mem (caller + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.ownerPtr mkt) = readPubkey s progId ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET ∧
      s.mem (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
      (ValidAccBuf mkt MktOff.size →
        s'.readU32 (AccountView.dataPtr mkt + MktOff.magic) = s.readU32 (AccountView.dataPtr mkt + MktOff.magic) ∧
        s'.mem (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN ∧
        readPubkey s' (AccountView.dataPtr mkt + MktOff.dex) = readPubkey s (AccountView.dataPtr mkt + MktOff.dex) ∧
        s'.readU64 (AccountView.dataPtr mkt + MktOff.rewardBps) = s.readU64 (AccountView.dataPtr mkt + MktOff.rewardBps) ∧
        mktIns s' (AccountView.dataPtr mkt) = mktIns s (AccountView.dataPtr mkt) ∧
        mktRes s' (AccountView.dataPtr mkt) = mktRes s (AccountView.dataPtr mkt) ∧
        mktRew s' (AccountView.dataPtr mkt) = mktRew s (AccountView.dataPtr mkt) ∧
        s'.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) = s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) ∧
        s'.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) = s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) ∧
        (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
          a ≠ AccountView.dataPtr mkt + MktOff.status →
          ¬ inSpan (AccountView.dataPtr mkt + MktOff.windDownSlot) 8 a →
          s'.mem a = s.mem a)) := by
  unfold Program.handleStartWindDown at h
  obtain ⟨⟨mkt, caller, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim h; have hs0 := parseStrict2_ok_pure h0; subst s0
  obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim k0; have ⟨hsa1, hSig⟩ := requireSigner_ok_pure ha1; subst a1
  obtain ⟨_, a2, ha2, ka2⟩ := bind_ok_elim ka1; rw [requireWritable_ok_pure ha2] at ka2
  obtain ⟨_, a3, ha3, ka3⟩ := bind_ok_elim ka2; have ⟨hsa3, hMktOwn, hMktLen, hMktMag⟩ := checkOwnedMagic_ok_pure ha3; subst a3
  obtain ⟨st, a4, ha4, ka4⟩ := bind_ok_elim ka3; have ⟨hst, hsa4⟩ := loadU8_ok_pure ha4; subst a4
  obtain ⟨_, a5, ha5, ka5⟩ := bind_ok_elim ka4; have ⟨hStB, hsa5⟩ := require_ok_elim ha5; subst a5
  have hMktAct : s.mem (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE := by
    have := beq_iff_eq.mp hStB; rw [hst] at this; exact this
  obtain ⟨curSlot, b1, hb1, kb1⟩ := bind_ok_elim ka5
  have ⟨hUb1, _⟩ := getClockSlot_ok_accUnchanged (by omega) hSpHi hb1
  obtain ⟨_, b2, hb2, kb2⟩ := bind_ok_elim kb1; have ⟨_, hsb2⟩ := loadU64_ok_pure hb2; subst b2
  obtain ⟨_, b3, hb3, kb3⟩ := bind_ok_elim kb2; have ⟨_, hsb3⟩ := loadU64_ok_pure hb3; subst b3
  obtain ⟨_, b4, hb4, kb4⟩ := bind_ok_elim kb3; have ⟨_, hsb4⟩ := require_ok_elim hb4; subst b4
  obtain ⟨_, c1, hc1, kc1⟩ := bind_ok_elim kb4; have hsc1 := storeU8_ok_pure hc1
  have hsc2 := storeU64_ok_pure kc1
  refine ⟨mkt, caller, ix, progId, h0, hSig, hMktOwn, hMktLen, hMktMag, hMktAct, fun hMBuf => ?_⟩
  have hMD := validAccBuf_dataPtr hMBuf
  have h416 : MktOff.size.toNat = 416 := rfl; have h4 : MktOff.status.toNat = 4 := rfl
  have h128 : MktOff.windDownSlot.toNat = 128 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
  have hm4 := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.status (by have := hMD.2.2; omega)
  have hm128 := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.windDownSlot (by have := hMD.2.2; omega)
  have hFrame : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → a ≠ AccountView.dataPtr mkt + MktOff.status →
      ¬ inSpan (AccountView.dataPtr mkt + MktOff.windDownSlot) 8 a → s'.mem a = s.mem a := fun a haLo hN4 hN128 => by
    rw [hsc2, mem_writeU64_outside_pure c1 _ a curSlot (by have := hMD.2.2; omega) hN128,
        hsc1, mem_writeU8_other b1 _ a STATUS_WINDDOWN hN4, hUb1.memAbove a haLo]
  have hR64 : ∀ off : UInt64, 8 ≤ off.toNat → off.toNat + 8 ≤ 416 → (off.toNat + 8 ≤ 128 ∨ 136 ≤ off.toNat) →
      s'.readU64 (AccountView.dataPtr mkt + off) = s.readU64 (AccountView.dataPtr mkt + off) := fun off h1 h2 hd => by
    have := u64_add_toNat_noWrap (AccountView.dataPtr mkt) off (by have := hMD.2.2; omega)
    exact readU64_eq_of_mem_span_pure s' s _ (by have := hMD.2.2; omega) (fun a ha1 ha2 =>
      hFrame a (by have := hMD.2.1; omega) (fun heq => by rw [heq] at ha1; omega)
        (fun hin => by unfold inSpan at hin; rcases hd with h | h <;> omega))
  refine ⟨?_, ?_, ?_, hR64 MktOff.rewardBps (by decide) (by decide) (by decide),
    congrArg UInt64.toNat (hR64 MktOff.insurance (by decide) (by decide) (by decide)),
    congrArg UInt64.toNat (hR64 MktOff.realizedPool (by decide) (by decide) (by decide)),
    congrArg UInt64.toNat (hR64 MktOff.rewardAccrued (by decide) (by decide) (by decide)),
    hR64 MktOff.oiLong (by decide) (by decide) (by decide),
    hR64 MktOff.oiShort (by decide) (by decide) (by decide), hFrame⟩
  · have h4' : (4 : UInt64).toNat = 4 := rfl
    exact readU32_eq_of_memEqRange s' s rfl rfl (base := AccountView.dataPtr mkt) (sz := 4) (fun a ha => by
      unfold inSpan at ha
      exact hFrame a (by have := hMD.2.1; omega) (fun heq => by rw [heq] at ha; omega)
        (fun hin => by unfold inSpan at hin; omega)) (by have := hMD.2.2; omega) (by decide)
  · rw [hsc2, mem_writeU64_outside_pure c1 _ (AccountView.dataPtr mkt + MktOff.status) curSlot (by have := hMD.2.2; omega) (fun ⟨h1, _⟩ => by omega),
        hsc1, mem_writeU8_same]
  · have h16 : MktOff.dex.toNat = 16 := rfl
    have := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.dex (by have := hMD.2.2; omega)
    exact readPubkey_eq_of_mem_span_pure s' s _ (by have := hMD.2.2; omega) (fun a ha1 ha2 =>
      hFrame a (by have := hMD.2.1; omega) (fun heq => by rw [heq] at ha1; omega)
        (fun hin => by unfold inSpan at hin; omega))

set_option maxHeartbeats 600000 in
/-- **Op 15 (`handleForceClosePair`)**:
    Permissionless wind-down pair settlement, preserving `KernelRel2 d m fL fS s s'`! -/
theorem compiled_op15_forceClosePair_spec {input : Ptr} {s s' : SvmState}
    (hSpLo : 1536 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleForceClosePair input s = .ok () s') :
    ∃ (dex mkt pflL pflS : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict4 input PErr.aliasedAccounts s = .ok (dex, mkt, pflL, pflS, ix, progId) s ∧
      readPubkey s (AccountView.keyPtr pflL) ≠ readPubkey s (AccountView.keyPtr pflS) ∧
      readPubkey s (AccountView.ownerPtr dex) = readPubkey s progId ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU32 (AccountView.dataPtr dex) = MAGIC_DEX ∧
      readPubkey s (AccountView.ownerPtr mkt) = readPubkey s progId ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET ∧
      readPubkey s (AccountView.ownerPtr pflL) = readPubkey s progId ∧
      s.readU64 (pflL + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr pflL) = MAGIC_PORTFOLIO ∧
      readPubkey s (AccountView.ownerPtr pflS) = readPubkey s progId ∧
      s.readU64 (pflS + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr pflS) = MAGIC_PORTFOLIO ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr mkt + MktOff.dex) ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr pflL + PflOff.dex) ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr pflS + PflOff.dex) ∧
      (ValidLayout2 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL) (AccountView.dataPtr pflS) →
       KernelRel2 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL) (AccountView.dataPtr pflS) s s') := by
  unfold Program.handleForceClosePair at h
  obtain ⟨⟨dex, mkt, pflL, pflS, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim h; have hs0 := parseStrict4_ok_pure h0; subst s0
  obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim k0; rw [requireWritable_ok_pure ha1] at ka1
  obtain ⟨_, a2, ha2, ka2⟩ := bind_ok_elim ka1; rw [requireWritable_ok_pure ha2] at ka2
  obtain ⟨_, a3, ha3, ka3⟩ := bind_ok_elim ka2; rw [requireWritable_ok_pure ha3] at ka3
  obtain ⟨_, a4, ha4, ka4⟩ := bind_ok_elim ka3; rw [requireWritable_ok_pure ha4] at ka4
  obtain ⟨_, a5, ha5, ka5⟩ := bind_ok_elim ka4; have ⟨hsa5, hPflNe⟩ := requireKeyNe_ok_pure ha5; subst a5
  obtain ⟨_, a6, ha6, ka6⟩ := bind_ok_elim ka5; have ⟨hsa6, hDexOwn, hDexLen, hDexMag⟩ := checkOwnedMagic_ok_pure ha6; subst a6
  obtain ⟨_, a7, ha7, ka7⟩ := bind_ok_elim ka6; have ⟨hsa7, hMktOwn, hMktLen, hMktMag⟩ := checkOwnedMagic_ok_pure ha7; subst a7
  obtain ⟨_, a8, ha8, ka8⟩ := bind_ok_elim ka7; have ⟨hsa8, hPflLOwn, hPflLLen, hPflLMag⟩ := checkOwnedMagic_ok_pure ha8; subst a8
  obtain ⟨_, a9, ha9, ka9⟩ := bind_ok_elim ka8; have ⟨hsa9, hPflSOwn, hPflSLen, hPflSMag⟩ := checkOwnedMagic_ok_pure ha9; subst a9
  obtain ⟨_, a10, ha10, ka10⟩ := bind_ok_elim ka9; have ⟨hsa10, hMktDex⟩ := requireKeyEq_ok_pure ha10; subst a10
  obtain ⟨_, a11, ha11, ka11⟩ := bind_ok_elim ka10; have ⟨hsa11, hPflLDex⟩ := requireKeyEq_ok_pure ha11; subst a11
  obtain ⟨_, a12, ha12, ka12⟩ := bind_ok_elim ka11; have ⟨hsa12, hPflSDex⟩ := requireKeyEq_ok_pure ha12; subst a12
  refine ⟨dex, mkt, pflL, pflS, ix, progId, h0, hPflNe, hDexOwn, hDexLen, hDexMag, hMktOwn, hMktLen, hMktMag,
    hPflLOwn, hPflLLen, hPflLMag, hPflSOwn, hPflSLen, hPflSMag, hMktDex, hPflLDex, hPflSDex, fun hL => ?_⟩
  let d := AccountView.dataPtr dex; let m := AccountView.dataPtr mkt
  let fL := AccountView.dataPtr pflL; let fS := AccountView.dataPtr pflS
  obtain ⟨_, b1, hb1, kb1⟩ := bind_ok_elim ka12; have ⟨_, hsb1⟩ := loadU8_ok_pure hb1; subst b1
  obtain ⟨_, b2, hb2, kb2⟩ := bind_ok_elim kb1; have ⟨_, hsb2⟩ := require_ok_elim hb2; subst b2
  obtain ⟨curSlot, b3, hb3, kb3⟩ := bind_ok_elim kb2
  have ⟨hUb3, _⟩ := getClockSlot_ok_accUnchanged (by omega) hSpHi hb3
  have hspb3 := stack_drop_getClockSlot (by omega) hb3
  obtain ⟨_, b4, hb4, kb4⟩ := bind_ok_elim kb3; have ⟨_, hsb4⟩ := loadU64_ok_pure hb4; subst b4
  obtain ⟨_, b5, hb5, kb5⟩ := bind_ok_elim kb4; have ⟨_, hsb5⟩ := loadU64_ok_pure hb5; subst b5
  obtain ⟨_, b6, hb6, kb6⟩ := bind_ok_elim kb5; have ⟨_, _, _, hsb6⟩ := checkedAdd64_ok_pure hb6; subst b6
  obtain ⟨_, b7, hb7, kb7⟩ := bind_ok_elim kb6; have ⟨_, hsb7⟩ := require_ok_elim hb7; subst b7
  obtain ⟨mid, b8, hb8, kb8⟩ := bind_ok_elim kb7; have ⟨_, hsb8⟩ := loadU64_ok_pure hb8; subst b8
  obtain ⟨slotL, b9, hb9, kb9⟩ := bind_ok_elim kb8; rw [findLegLoop_ok_pure _ _ _ hb9] at kb9
  obtain ⟨slotS, b10, hb10, kb10⟩ := bind_ok_elim kb9; rw [findLegLoop_ok_pure _ _ _ hb10] at kb10
  obtain ⟨_, b11, hb11, kb11⟩ := bind_ok_elim kb10; have ⟨hSlotB, hsb11⟩ := require_ok_elim hb11; subst b11
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hSlotB
  have hSlLLt : slotL.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp hSlotB.1
  have hSlSLt : slotS.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp hSlotB.2
  obtain ⟨_, b12, hb12, kb12⟩ := bind_ok_elim kb11; have ⟨hsb12, _⟩ := requireKeyEq_ok_pure hb12; subst b12
  obtain ⟨_, b13, hb13, kb13⟩ := bind_ok_elim kb12; have ⟨hsb13, _⟩ := requireKeyEq_ok_pure hb13; subst b13
  obtain ⟨_, b14, hb14, kb14⟩ := bind_ok_elim kb13; have ⟨_, hsb14⟩ := loadU8_ok_pure hb14; subst b14
  obtain ⟨_, b15, hb15, kb15⟩ := bind_ok_elim kb14; have ⟨_, hsb15⟩ := loadU8_ok_pure hb15; subst b15
  obtain ⟨_, b16, hb16, kb16⟩ := bind_ok_elim kb15; have ⟨_, hsb16⟩ := require_ok_elim hb16; subst b16
  obtain ⟨_, c1, hc1, kc1⟩ := bind_ok_elim kb16
  have ⟨hRc1, hspc1⟩ := compiled_settleAndRefreshLeg_rel hL.l1 hSlLLt (by omega) (Nat.le_trans hUb3.stackLe hSpHi) hc1
  obtain ⟨_, c2, hc2, kc2⟩ := bind_ok_elim kc1
  have ⟨hRc2, hspc2⟩ := compiled_settleAndRefreshLeg_rel hL.l2 hSlSLt (by omega) (Nat.le_trans hRc1.stackLe (Nat.le_trans hUb3.stackLe hSpHi)) hc2
  have hR02 : KernelRel2 d m fL fS s c2 :=
    ((KernelRel2.of_accUnchanged hL hUb3).trans (hRc1.liftLeft hL)).trans (hRc2.liftRight hL)
  have hSpC2Hi : c2.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hR02.stackLe hSpHi
  obtain ⟨rLegL, c3, hc3, kc3⟩ := bind_ok_elim kc2; have ⟨_, hsc3⟩ := loadU64_ok_pure hc3; subst c3
  obtain ⟨rLegS, c4, hc4, kc4⟩ := bind_ok_elim kc3; have ⟨_, hsc4⟩ := loadU64_ok_pure hc4; subst c4
  obtain ⟨_, c5, hc5, kc5⟩ := bind_ok_elim kc4; have ⟨_, hsc5⟩ := require_ok_elim hc5; subst c5
  obtain ⟨eL0, c6, hc6, kc6⟩ := bind_ok_elim kc5
  have ⟨hUc6, hspc6⟩ := legEffectiveQty_ok_accUnchanged (by omega) hSpC2Hi hc6
  obtain ⟨eS0, c7, hc7, kc7⟩ := bind_ok_elim kc6
  have ⟨hUc7, hspc7⟩ := legEffectiveQty_ok_accUnchanged (by omega) (Nat.le_trans hUc6.stackLe hSpC2Hi) hc7
  obtain ⟨oiL, c8, hc8, kc8⟩ := bind_ok_elim kc7; have ⟨_, hsc8⟩ := loadU64_ok_pure hc8; subst c8
  obtain ⟨oiS, c9, hc9, kc9⟩ := bind_ok_elim kc8; have ⟨_, hsc9⟩ := loadU64_ok_pure hc9; subst c9
  obtain ⟨_, c10, hc10, kc10⟩ := bind_ok_elim kc9; have ⟨_, hsc10⟩ := require_ok_elim hc10; subst c10
  obtain ⟨rMktL, c11, hc11, kc11⟩ := bind_ok_elim kc10; have ⟨_, hsc11⟩ := loadU64_ok_pure hc11; subst c11
  obtain ⟨rMktS, c12, hc12, kc12⟩ := bind_ok_elim kc11; have ⟨_, hsc12⟩ := loadU64_ok_pure hc12; subst c12
  obtain ⟨redL, c13, hc13, kc13⟩ := bind_ok_elim kc12
  have ⟨hUc13, hspc13⟩ := proportionalRawRedU64_ok_accUnchanged (by omega) (Nat.le_trans (hUc6.trans hUc7).stackLe hSpC2Hi) hc13
  obtain ⟨redS, c14, hc14, kc14⟩ := bind_ok_elim kc13
  have ⟨hUc14, hspc14⟩ := proportionalRawRedU64_ok_accUnchanged (by omega) (Nat.le_trans hUc13.stackLe (Nat.le_trans (hUc6.trans hUc7).stackLe hSpC2Hi)) hc14
  obtain ⟨_, c15, hc15, kc15⟩ := bind_ok_elim kc14; have ⟨_, hsc15⟩ := require_ok_elim hc15; subst c15
  obtain ⟨_, c16, hc16, kc16⟩ := bind_ok_elim kc15; have ⟨_, hsc16⟩ := require_ok_elim hc16; subst c16
  have hR014 := hR02.trans (KernelRel2.of_accUnchanged hL (((hUc6.trans hUc7).trans hUc13).trans hUc14))
  have hSpC14Hi : c14.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hR014.stackLe hSpHi
  obtain ⟨_, d1, hd1, kd1⟩ := bind_ok_elim kc16; have hsd1 := storeU64_ok_pure hd1
  obtain ⟨_, d2, hd2, kd2⟩ := bind_ok_elim kd1; have hsd2 := storeU64_ok_pure hd2
  obtain ⟨_, d3, hd3, kd3⟩ := bind_ok_elim kd2; have hsd3 := storeU64_ok_pure hd3
  obtain ⟨_, d4, hd4, kd4⟩ := bind_ok_elim kd3; have hsd4 := storeU64_ok_pure hd4
  have hSpD4 : d4.stackSp = c14.stackSp := by rw [hsd4, hsd3, hsd2, hsd1]; rfl
  obtain ⟨_, d5, hd5, kd5⟩ := bind_ok_elim kd4
  have ⟨hUd5, hspd5⟩ := deriveAdlU64_ok_accUnchanged (by rw [hSpD4]; omega) (by rw [hSpD4]; exact hSpC14Hi) hd5
  obtain ⟨_, d6, hd6, kd6⟩ := bind_ok_elim kd5; have hsd6 := storeU64_ok_pure hd6
  have hSpD6 : d6.stackSp = d5.stackSp := by rw [hsd6]; rfl
  obtain ⟨_, d7, hd7, kd7⟩ := bind_ok_elim kd6
  have ⟨hUd7, hspd7⟩ := deriveAdlU64_ok_accUnchanged (by rw [hSpD6]; rw [hSpD4] at hspd5; omega) (by rw [hSpD6]; exact Nat.le_trans hUd5.stackLe (by rw [hSpD4]; exact hSpC14Hi)) hd7
  obtain ⟨_, d8, hd8, kd8⟩ := bind_ok_elim kd7; have hsd8 := storeU64_ok_pure hd8
  obtain ⟨_, d9, hd9, kd9⟩ := bind_ok_elim kd8; have hsd9 := storeU64_ok_pure hd9
  obtain ⟨_, d10, hd10, kd10⟩ := bind_ok_elim kd9; have hsd10 := storeU64_ok_pure hd10
  let hMkN (off v : UInt64) (st : SvmState)
      (hf : off.toNat + 8 ≤ MktOff.size.toNat) (h1 : 48 ≤ off.toNat)
      (h2 : off.toNat + 8 ≤ 216 ∨ 224 ≤ off.toNat)
      (h3 : off.toNat + 8 ≤ 224 ∨ 232 ≤ off.toNat)
      (h4 : off.toNat + 8 ≤ 352 ∨ 360 ≤ off.toNat)
      (h5 : off.toNat + 8 ≤ 360 ∨ 368 ≤ off.toNat)
      (h6 : off.toNat + 8 ≤ 248 ∨ 256 ≤ off.toNat := by decide) :
      KernelRel2 d m fL fS st (st.writeU64 (m + off) v) :=
    ((delta1_write_mkt_neutral hL.l1 st off v hf h1 h2 h3 h4 h5 h6).toRel1 (by omega) (by omega) (by omega) (by omega) (by omega)).liftLeft hL
  have hRd10 : KernelRel2 d m fL fS s d10 := by
    have r1 : KernelRel2 d m fL fS c14 d4 := by
      rw [hsd4, hsd3, hsd2, hsd1]
      exact (((hMkN MktOff.oiLong _ c14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (hMkN MktOff.oiShort _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans
        (hMkN MktOff.rawBasisLong _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans
        (hMkN MktOff.rawBasisShort _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have r2 : KernelRel2 d m fL fS d4 d8 := by
      rw [hsd8]; exact (((KernelRel2.of_accUnchanged hL hUd5).trans (by rw [hsd6]; exact hMkN MktOff.adlLong _ d5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans
        (KernelRel2.of_accUnchanged hL hUd7)).trans (hMkN MktOff.adlShort _ d7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have r3 : KernelRel2 d m fL fS d8 d10 := by
      have pL : KernelRel1 d m fL d8 d9 := by rw [hsd9]; exact (delta1_write_leg_u64 hL.l1 d8 slotL LegOff.rawBasis _ hSlLLt (by decide)).toRel1 (by omega) (by omega) (by omega) (by omega) (by omega)
      have pS : KernelRel1 d m fS d9 d10 := by rw [hsd10]; exact (delta1_write_leg_u64 hL.l2 d9 slotS LegOff.rawBasis _ hSlSLt (by decide)).toRel1 (by omega) (by omega) (by omega) (by omega) (by omega)
      exact (pL.liftLeft hL).trans (pS.liftRight hL)
    exact ((hR014.trans r1).trans r2).trans r3
  have hSpD10 : d10.stackSp = d7.stackSp := by rw [hsd10, hsd9, hsd8]; rfl
  have hSpD10Lo : 300 ≤ d10.stackSp.toNat := by rw [hSpD10]; rw [hSpD6] at hspd7; rw [hSpD4] at hspd5; omega
  have hSpD10Hi : d10.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hRd10.stackLe hSpHi
  let effL := if eL0 == 0 then 1 else eL0
  let effS := if eS0 == 0 then 1 else eS0
  let q1 := if effL < effS then effL else effS
  let q2 := if oiL < oiS then oiL else oiS
  let matchQty := if q1 < q2 then q1 else q2
  have hAfterFlat : ∀ (e0 : SvmState), KernelRel2 d m fL fS s e0 → 300 ≤ e0.stackSp.toNat → e0.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      (do
        Program.syncLegMargins m fL slotL curSlot
        Program.syncLegMargins m fS slotS curSlot
        Program.freeLegIfEmpty fL slotL
        Program.freeLegIfEmpty fS slotS
        if rMktL - redL == 0 && rMktS - redS == 0 && (← loadU64 m MktOff.totalPosPnl) == 0 then
          storeU8 m MktOff.deficitMode 0
        log64 EvtTag.forceClose mid matchQty (oiL - matchQty) curSlot) e0 = .ok () s' →
      KernelRel2 d m fL fS s s' := by
    intro e0 hRe0 hSpLoE hSpHiE he0
    obtain ⟨_, e1, he1, ke1⟩ := bind_ok_elim he0
    have ⟨hRe1, hspe1⟩ := compiled_syncLegMargins_rel hL.l1 hSlLLt (by omega) hSpHiE he1
    obtain ⟨_, e2, he2, ke2⟩ := bind_ok_elim ke1
    have ⟨hRe2, _⟩ := compiled_syncLegMargins_rel hL.l2 hSlSLt (by omega) (Nat.le_trans hRe1.stackLe hSpHiE) he2
    obtain ⟨_, e3, he3, ke3⟩ := bind_ok_elim ke2
    have ⟨hRe3, _⟩ := compiled_freeLegIfEmpty_rel hL.l1 hSlLLt he3
    obtain ⟨_, e4, he4, ke4⟩ := bind_ok_elim ke3
    have ⟨hRe4, _⟩ := compiled_freeLegIfEmpty_rel hL.l2 hSlSLt he4
    have hR04 := (((hRe0.trans (hRe1.liftLeft hL)).trans (hRe2.liftRight hL)).trans
      (hRe3.liftLeft hL)).trans (hRe4.liftRight hL)
    have hLogEnd : ∀ (e6 : SvmState), KernelRel2 d m fL fS s e6 →
        log64 EvtTag.forceClose mid matchQty (oiL - matchQty) curSlot e6 = .ok () s' → KernelRel2 d m fL fS s s' := fun e6 hR hl => by
      have ⟨hM, hSp, _, hCpi⟩ := log64_ok_pure hl
      exact hR.trans (KernelRel2.of_accUnchanged hL ⟨fun a _ => by rw [hM], by rw [hSp]; exact Nat.le_refl _, hCpi⟩)
    by_cases hZero : (rMktL - redL == 0 && rMktS - redS == 0) = true
    · simp only [hZero, Bool.true_and] at ke4
      obtain ⟨tp, e5, he5, ke5⟩ := bind_ok_elim ke4; have ⟨_, hse5⟩ := loadU64_ok_pure he5; subst e5
      by_cases htp0 : (tp == 0) = true
      · simp only [htp0, ↓reduceIte] at ke5
        obtain ⟨_, e6, he6, ke6⟩ := bind_ok_elim ke5; have hse6 := storeU8_ok_pure he6
        have hD6 : KernelRel1 d m fL e4 e6 := by rw [hse6]; exact (delta1_write_mkt_deficit hL.l1 e4 0).toRel1 (by omega) (by omega) (by omega) (by omega) (by omega)
        exact hLogEnd e6 (hR04.trans (hD6.liftLeft hL)) ke6
      · simp only [htp0, Bool.false_eq_true, ↓reduceIte] at ke5
        exact hLogEnd e4 hR04 ke5
    · simp only [hZero, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ke4
      exact hLogEnd e4 hR04 ke4
  have hFlatS : ∀ (d11 : SvmState), KernelRel2 d m fL fS s d11 → d11.stackSp = d10.stackSp →
      (do
        if rLegS - redS == 0 then
          storeU8 (Program.legPtrAt fS slotS) LegOff.side SIDE_FLAT
          subU64At m MktOff.activeLegs 1
        Program.syncLegMargins m fL slotL curSlot
        Program.syncLegMargins m fS slotS curSlot
        Program.freeLegIfEmpty fL slotL
        Program.freeLegIfEmpty fS slotS
        if rMktL - redL == 0 && rMktS - redS == 0 && (← loadU64 m MktOff.totalPosPnl) == 0 then
          storeU8 m MktOff.deficitMode 0
        log64 EvtTag.forceClose mid matchQty (oiL - matchQty) curSlot) d11 = .ok () s' →
      KernelRel2 d m fL fS s s' := fun d11 hRd11 hSp11 hd11 => by
    by_cases hS0 : (rLegS - redS == 0) = true
    · replace hd11 := ops12_ite_true hS0 hd11
      obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim hd11; have hsx1 := storeU8_ok_pure hx1
      obtain ⟨_, x2, hx2, kx2⟩ := bind_ok_elim kx1; have ⟨_, hsx2⟩ := subU64At_ok_pure hx2
      have hR1 : KernelRel1 d m fS d11 x1 := by rw [hsx1]; exact (delta1_write_leg_u8 hL.l2 d11 slotS LegOff.side _ hSlSLt (by decide)).toRel1 (by omega) (by omega) (by omega) (by omega) (by omega)
      have hR2 : KernelRel1 d m fS x1 x2 := by rw [hsx2]; exact (delta1_of_mkt_neutral hL.l2 x1 MktOff.activeLegs _).toRel1 (by omega) (by omega) (by omega) (by omega) (by omega)
      have hSpX2 : x2.stackSp = d10.stackSp := by
        have e2 : x2.stackSp = x1.stackSp := by rw [hsx2]; rfl
        have e1 : x1.stackSp = d11.stackSp := by rw [hsx1]; rfl
        rw [e2, e1, hSp11]
      exact hAfterFlat x2 ((hRd11.trans (hR1.liftRight hL)).trans (hR2.liftRight hL)) (by rw [hSpX2]; exact hSpD10Lo) (by rw [hSpX2]; exact hSpD10Hi) kx2
    · replace hd11 := ops12_ite_false hS0 hd11
      exact hAfterFlat d11 hRd11 (by rw [hSp11]; exact hSpD10Lo) (by rw [hSp11]; exact hSpD10Hi) hd11
  by_cases hL0 : (rLegL - redL == 0) = true
  · replace kd10 := ops12_ite_true hL0 kd10
    obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim kd10; have hsx1 := storeU8_ok_pure hx1
    obtain ⟨_, x2, hx2, kx2⟩ := bind_ok_elim kx1; have ⟨_, hsx2⟩ := subU64At_ok_pure hx2
    have hR1 : KernelRel1 d m fL d10 x1 := by rw [hsx1]; exact (delta1_write_leg_u8 hL.l1 d10 slotL LegOff.side _ hSlLLt (by decide)).toRel1 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hR2 : KernelRel1 d m fL x1 x2 := by rw [hsx2]; exact (delta1_of_mkt_neutral hL.l1 x1 MktOff.activeLegs _).toRel1 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hSpX2 : x2.stackSp = d10.stackSp := by
      have e2 : x2.stackSp = x1.stackSp := by rw [hsx2]; rfl
      have e1 : x1.stackSp = d10.stackSp := by rw [hsx1]; rfl
      rw [e2, e1]
    exact hFlatS x2 ((hRd10.trans (hR1.liftLeft hL)).trans (hR2.liftLeft hL)) hSpX2 kx2
  · replace kd10 := ops12_ite_false hL0 kd10
    exact hFlatS d10 hRd10 rfl kd10

/-! ===========================================================================
    SECTION 2: OP 16 (`handleResolveMarket`), OP 17 (`handleClaimResolved`),
               OP 18 (`handleTombstoneMarket`), OP 19 (`handleCloseAccount`)
    =========================================================================== -/

/-- **Op 16 (`handleResolveMarket`) extended**:
    Additionally exposes `MktInsPres (AccountView.dataPtr mkt) s s'` (birth-immutable `maxFrontBps`,
    unchanged `totalInsShares`, and non-decreasing `mktIns` whenever `0 < totalInsShares`). -/
theorem compiled_op16_resolveMarket_spec_ext {input : Ptr} {s s' : SvmState}
    (h : Program.handleResolveMarket input s = .ok () s') :
    ∃ (dex mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (dex, mkt, ix, progId) s ∧
      readPubkey s (AccountView.ownerPtr dex) = readPubkey s progId ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU32 (AccountView.dataPtr dex) = MAGIC_DEX ∧
      readPubkey s (AccountView.ownerPtr mkt) = readPubkey s progId ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr mkt + MktOff.dex) ∧
      s.mem (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN ∧
      s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) = 0 ∧
      s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) = 0 ∧
      (ValidAccBuf dex DexOff.size → ValidAccBuf mkt MktOff.size →
       spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr mkt) MktOff.size →
       DexMetaEq (AccountView.dataPtr dex) s s' ∧
       dexFiveSum s' (AccountView.dataPtr dex) = dexFiveSum s (AccountView.dataPtr dex) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)   = s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat + mktIns s (AccountView.dataPtr mkt) =
         (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat + mktIns s' (AccountView.dataPtr mkt) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)   = s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat + mktRes s (AccountView.dataPtr mkt) =
         (s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat + mktRes s' (AccountView.dataPtr mkt) ∧
       s'.readU32 (AccountView.dataPtr mkt + MktOff.magic) = s.readU32 (AccountView.dataPtr mkt + MktOff.magic) ∧
       s'.mem (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED ∧
       readPubkey s' (AccountView.dataPtr mkt + MktOff.dex) = readPubkey s (AccountView.dataPtr mkt + MktOff.dex) ∧
       s'.readU64 (AccountView.dataPtr mkt + MktOff.rewardBps) = s.readU64 (AccountView.dataPtr mkt + MktOff.rewardBps) ∧
       mktRew s' (AccountView.dataPtr mkt) = mktRew s (AccountView.dataPtr mkt) ∧
       (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
         ¬ inSpan (AccountView.dataPtr dex) DexOff.size a →
         ¬ inSpan (AccountView.dataPtr mkt) MktOff.size a →
         s'.mem a = s.mem a) ∧
       MktInsPres (AccountView.dataPtr mkt) s s') := by
  unfold Program.handleResolveMarket at h
  obtain ⟨⟨dex, mkt, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim h; have hs0 := parseStrict2_ok_pure h0; subst s0
  obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim k0; rw [requireWritable_ok_pure ha1] at ka1
  obtain ⟨_, a2, ha2, ka2⟩ := bind_ok_elim ka1; rw [requireWritable_ok_pure ha2] at ka2
  obtain ⟨_, a3, ha3, ka3⟩ := bind_ok_elim ka2; have ⟨hsa3, hDexOwn, hDexLen, hDexMag⟩ := checkOwnedMagic_ok_pure ha3; subst a3
  obtain ⟨_, a4, ha4, ka4⟩ := bind_ok_elim ka3; have ⟨hsa4, hMktOwn, hMktLen, hMktMag⟩ := checkOwnedMagic_ok_pure ha4; subst a4
  obtain ⟨_, a5, ha5, ka5⟩ := bind_ok_elim ka4; have ⟨hsa5, hMktDex⟩ := requireKeyEq_ok_pure ha5; subst a5
  obtain ⟨st, a6, ha6, ka6⟩ := bind_ok_elim ka5; have ⟨hst, hsa6⟩ := loadU8_ok_pure ha6; subst a6
  obtain ⟨_, a7, ha7, ka7⟩ := bind_ok_elim ka6; have ⟨hStB, hsa7⟩ := require_ok_elim ha7; subst a7
  have hMktWd : s.mem (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN := by
    have := beq_iff_eq.mp hStB; rw [hst] at this; exact this
  obtain ⟨oiL, a8, ha8, ka8⟩ := bind_ok_elim ka7; have ⟨hoiL, hsa8⟩ := loadU64_ok_pure ha8; subst a8
  obtain ⟨oiS, a9, ha9, ka9⟩ := bind_ok_elim ka8; have ⟨hoiS, hsa9⟩ := loadU64_ok_pure ha9; subst a9
  obtain ⟨_, a10, ha10, ka10⟩ := bind_ok_elim ka9; have ⟨_, hsa10⟩ := loadU64_ok_pure ha10; subst a10
  obtain ⟨_, a11, ha11, ka11⟩ := bind_ok_elim ka10; have ⟨_, hsa11⟩ := loadU64_ok_pure ha11; subst a11
  obtain ⟨_, a12, ha12, ka12⟩ := bind_ok_elim ka11; have ⟨_, hsa12⟩ := loadU64_ok_pure ha12; subst a12
  obtain ⟨_, a13, ha13, ka13⟩ := bind_ok_elim ka12; have ⟨hOiB, hsa13⟩ := require_ok_elim ha13; subst a13
  simp only [Bool.and_eq_true, beq_iff_eq] at hOiB
  have hOiL0 : s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) = 0 := by rw [← hoiL]; exact hOiB.1.1.1.1
  have hOiS0 : s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) = 0 := by rw [← hoiS]; exact hOiB.1.1.1.2
  obtain ⟨rPool, b1, hb1, kb1⟩ := bind_ok_elim ka13; have ⟨_, hsb1⟩ := loadU64_ok_pure hb1; subst b1
  obtain ⟨totPnl, b2, hb2, kb2⟩ := bind_ok_elim kb1; have ⟨_, hsb2⟩ := loadU64_ok_pure hb2; subst b2
  obtain ⟨_, c1, hc1, kc1⟩ := bind_ok_elim kb2; have hsc1 := storeU64_ok_pure hc1
  obtain ⟨_, c2, hc2, kc2⟩ := bind_ok_elim kc1; have hsc2 := storeU64_ok_pure hc2
  obtain ⟨_, c3, hc3, kc3⟩ := bind_ok_elim kc2; have hsc3 := storeU8_ok_pure hc3
  obtain ⟨_, c4, hc4, kc4⟩ := bind_ok_elim kc3
  obtain ⟨_, c5, hc5, kc5⟩ := bind_ok_elim kc4; have ⟨_, hsc5⟩ := loadU64_ok_pure hc5; subst c5
  have ⟨hLogM, _, _, _⟩ := log64_ok_pure kc5
  refine ⟨dex, mkt, ix, progId, h0, hDexOwn, hDexLen, hDexMag, hMktOwn, hMktLen, hMktMag, hMktDex, hMktWd, hOiL0, hOiS0,
    fun hDBuf hMBuf hDM => ?_⟩
  have hDD := validAccBuf_dataPtr hDBuf; have hMD := validAccBuf_dataPtr hMBuf
  have h208 : DexOff.size.toNat = 208 := rfl; have h416 : MktOff.size.toNat = 416 := rfl
  have h976 : PflOff.size.toNat = 976 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl
  have hLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  -- 4-slot pigeonhole: 4 4096-spaced 976B slots ≥ `ACC_MEM_LO` always yield TWO disjoint dummy `p1, p2` disjoint from `d` and `m`!
  have hTwoSlots : ∃ p1 p2 : Ptr,
      ValidLayout1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) p1 ∧
      ValidLayout1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) p2 ∧
      spansDisjoint p1 PflOff.size p2 PflOff.size := by
    let s0p : UInt64 := 0x400000000
    let s1p : UInt64 := 0x400001000
    let s2p : UInt64 := 0x400002000
    let s3p : UInt64 := 0x400003000
    have hs0n : s0p.toNat = 0x400000000 := rfl
    have hs1n : s1p.toNat = 0x400001000 := rfl
    have hs2n : s2p.toNat = 0x400002000 := rfl
    have hs3n : s3p.toNat = 0x400003000 := rfl
    have hDsz : DexOff.size.toNat = 208 := rfl
    have hMsz : MktOff.size.toNat = 416 := rfl
    have hPsz : PflOff.size.toNat = 976 := rfl
    have hV : ∀ q : UInt64, ACC_MEM_LO.toNat ≤ q.toNat → q.toNat + 976 < 2 ^ 64 →
        spansDisjoint (AccountView.dataPtr dex) DexOff.size q PflOff.size →
        spansDisjoint (AccountView.dataPtr mkt) MktOff.size q PflOff.size →
        ValidLayout1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) q :=
      fun q hq1 hq2 hdq hmq => ⟨hDD.2.1, hDD.2.2, hMD.2.1, hMD.2.2, hq1, hq2, hDM, hdq, hmq⟩
    by_cases h0d : spansDisjoint (AccountView.dataPtr dex) DexOff.size s0p PflOff.size ∧ spansDisjoint (AccountView.dataPtr mkt) MktOff.size s0p PflOff.size
    · by_cases h1d : spansDisjoint (AccountView.dataPtr dex) DexOff.size s1p PflOff.size ∧ spansDisjoint (AccountView.dataPtr mkt) MktOff.size s1p PflOff.size
      · exact ⟨s0p, s1p, hV s0p (by decide) (by decide) h0d.1 h0d.2, hV s1p (by decide) (by decide) h1d.1 h1d.2, Or.inl (by decide)⟩
      · by_cases h2d : spansDisjoint (AccountView.dataPtr dex) DexOff.size s2p PflOff.size ∧ spansDisjoint (AccountView.dataPtr mkt) MktOff.size s2p PflOff.size
        · exact ⟨s0p, s2p, hV s0p (by decide) (by decide) h0d.1 h0d.2, hV s2p (by decide) (by decide) h2d.1 h2d.2, Or.inl (by decide)⟩
        · refine ⟨s0p, s3p, hV s0p (by decide) (by decide) h0d.1 h0d.2, hV s3p (by decide) (by decide) ?_ ?_, Or.inl (by decide)⟩
          · unfold spansDisjoint at *; omega
          · unfold spansDisjoint at *; omega
    · by_cases h1d : spansDisjoint (AccountView.dataPtr dex) DexOff.size s1p PflOff.size ∧ spansDisjoint (AccountView.dataPtr mkt) MktOff.size s1p PflOff.size
      · by_cases h2d : spansDisjoint (AccountView.dataPtr dex) DexOff.size s2p PflOff.size ∧ spansDisjoint (AccountView.dataPtr mkt) MktOff.size s2p PflOff.size
        · exact ⟨s1p, s2p, hV s1p (by decide) (by decide) h1d.1 h1d.2, hV s2p (by decide) (by decide) h2d.1 h2d.2, Or.inl (by decide)⟩
        · refine ⟨s1p, s3p, hV s1p (by decide) (by decide) h1d.1 h1d.2, hV s3p (by decide) (by decide) ?_ ?_, Or.inl (by decide)⟩
          · unfold spansDisjoint at *; omega
          · unfold spansDisjoint at *; omega
      · refine ⟨s2p, s3p, hV s2p (by decide) (by decide) ?_ ?_, hV s3p (by decide) (by decide) ?_ ?_, Or.inl (by decide)⟩
        · unfold spansDisjoint at *; omega
        · unfold spansDisjoint at *; omega
        · unfold spansDisjoint at *; omega
        · unfold spansDisjoint at *; omega
  obtain ⟨p1, p2, hL1, hL2, hP12⟩ := hTwoSlots
  have ⟨hSw1, _⟩ := compiled_sweepResolvedDust_rel hL1 hc4
  have ⟨hSw2, _⟩ := compiled_sweepResolvedDust_rel hL2 hc4
  have hSwOut : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
      ¬ inSpan (AccountView.dataPtr dex) DexOff.size a → ¬ inSpan (AccountView.dataPtr mkt) MktOff.size a → c4.mem a = c3.mem a := by
    intro a hLoA hND hNM
    by_cases hp1 : inSpan p1 PflOff.size a
    · exact hSw2.memOutside a hLoA hND hNM (spansDisjoint_not_inSpan' hP12 hp1)
    · exact hSw1.memOutside a hLoA hND hNM hp1
  have hP2CapEq : pflCap c4 p2 = pflCap c3 p2 := by
    have hP2Eq : memEqRange c4.mem c3.mem p2 PflOff.size := fun a ha =>
      hSw1.memOutside a (by unfold inSpan at ha; have := hL2.pLo; omega)
        (spansDisjoint_not_inSpan' hL2.dp.symm ha) (spansDisjoint_not_inSpan' hL2.mp.symm ha)
        (spansDisjoint_not_inSpan' hP12.symm ha)
    unfold pflCap
    rw [readU64_eq_of_memEqRange c4 c3 rfl rfl hP2Eq hL2.pHi (by decide),
        readU64_eq_of_memEqRange c4 c3 rfl rfl hP2Eq hL2.pHi (by decide)]
  have hSwCap : c4.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) = c3.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) := by
    have := hSw2.capSync; rw [hP2CapEq] at this; exact u64_eq_of_toNat (by omega)
  have hC3Out : ∀ a : UInt64, ¬ inSpan (AccountView.dataPtr mkt) MktOff.size a → c3.mem a = s.mem a := fun a hNM => by
    rw [hsc3, mem_writeU8_of_not_inSpan_base hMD.2.2 (off := MktOff.status) (by decide) hNM,
        hsc2, mem_writeU64_of_not_inSpan_base hMD.2.2 (off := MktOff.resolvedDen) (by decide) hNM,
        hsc1, mem_writeU64_of_not_inSpan_base hMD.2.2 (off := MktOff.resolvedNum) (by decide) hNM]
  have hC3D : memEqRange c3.mem s.mem (AccountView.dataPtr dex) DexOff.size := fun a ha => hC3Out a (spansDisjoint_not_inSpan' hDM ha)
  have hD3Eq : ∀ off : UInt64, off.toNat + 8 ≤ 208 → c3.readU64 (AccountView.dataPtr dex + off) = s.readU64 (AccountView.dataPtr dex + off) := fun off ho =>
    readU64_eq_of_memEqRange c3 s rfl rfl hC3D hDD.2.2 ho
  have hC3M64 : ∀ off : UInt64, 8 ≤ off.toNat → off.toNat + 8 ≤ 416 → (off.toNat + 8 ≤ 320 ∨ 336 ≤ off.toNat) →
      c3.readU64 (AccountView.dataPtr mkt + off) = s.readU64 (AccountView.dataPtr mkt + off) := fun off h1 h2 hd => by
    have h4v : MktOff.status.toNat = 4 := rfl; have hm4 := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.status (by have := hMD.2.2; omega)
    have hmo := u64_add_toNat_noWrap (AccountView.dataPtr mkt) off (by have := hMD.2.2; omega)
    have hEq2 : c3.readU64 (AccountView.dataPtr mkt + off) = c2.readU64 (AccountView.dataPtr mkt + off) :=
      readU64_eq_of_mem_span_pure c3 c2 _ (by have := hMD.2.2; omega) (fun a ha1 _ => by
        rw [hsc3]; exact mem_writeU8_other c2 _ a STATUS_RESOLVED (fun heq => by rw [heq] at ha1; omega))
    rw [hEq2, hsc2, readU64_writeU64_sameAcc_disj c1 (AccountView.dataPtr mkt) MktOff.resolvedDen off _ MktOff.size hMD.2.2 (by decide) h2 (by have : MktOff.resolvedDen.toNat = 328 := rfl; rcases hd with h | h <;> omega),
        hsc1, readU64_writeU64_sameAcc_disj s (AccountView.dataPtr mkt) MktOff.resolvedNum off _ MktOff.size hMD.2.2 (by decide) h2 (by have : MktOff.resolvedNum.toNat = 320 := rfl; rcases hd with h | h <;> omega)]
  have hC3St : c3.mem (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED := by rw [hsc3, mem_writeU8_same]
  have hC3Mag : c3.readU32 (AccountView.dataPtr mkt + MktOff.magic) = s.readU32 (AccountView.dataPtr mkt + MktOff.magic) := by
    have h4' : (4 : UInt64).toNat = 4 := rfl; have h4v : MktOff.status.toNat = 4 := rfl
    have hm4 := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.status (by have := hMD.2.2; omega)
    have h320 : MktOff.resolvedNum.toNat = 320 := rfl; have h328 : MktOff.resolvedDen.toNat = 328 := rfl
    have hm320 := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.resolvedNum (by have := hMD.2.2; omega)
    have hm328 := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.resolvedDen (by have := hMD.2.2; omega)
    exact readU32_eq_of_memEqRange c3 s rfl rfl (base := AccountView.dataPtr mkt) (sz := 4) (fun a ha => by
      unfold inSpan at ha
      rw [hsc3, mem_writeU8_other c2 _ a _ (fun heq => by rw [heq] at ha; omega),
          hsc2, mem_writeU64_outside_pure c1 _ a _ (by have := hMD.2.2; omega) (fun ⟨h1, _⟩ => by omega),
          hsc1, mem_writeU64_outside_pure s _ a _ (by have := hMD.2.2; omega) (fun ⟨h1, _⟩ => by omega)]) (by have := hMD.2.2; omega) (by decide)
  have hC3Dex : readPubkey c3 (AccountView.dataPtr mkt + MktOff.dex) = readPubkey s (AccountView.dataPtr mkt + MktOff.dex) := by
    have h16 : MktOff.dex.toNat = 16 := rfl; have hm16 := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.dex (by have := hMD.2.2; omega)
    have h4v : MktOff.status.toNat = 4 := rfl; have hm4 := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.status (by have := hMD.2.2; omega)
    have h320 : MktOff.resolvedNum.toNat = 320 := rfl; have h328 : MktOff.resolvedDen.toNat = 328 := rfl
    have hm320 := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.resolvedNum (by have := hMD.2.2; omega)
    have hm328 := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.resolvedDen (by have := hMD.2.2; omega)
    exact readPubkey_eq_of_mem_span_pure c3 s _ (by have := hMD.2.2; omega) (fun a ha1 ha2 => by
      rw [hsc3, mem_writeU8_other c2 _ a _ (fun heq => by rw [heq] at ha1; omega),
          hsc2, mem_writeU64_outside_pure c1 _ a _ (by have := hMD.2.2; omega) (fun ⟨h1, _⟩ => by omega),
          hsc1, mem_writeU64_outside_pure s _ a _ (by have := hMD.2.2; omega) (fun ⟨h1, _⟩ => by omega)])
  have hDm3 : DexMetaEq (AccountView.dataPtr dex) s c3 := ⟨
    readU32_eq_of_memEqRange c3 s rfl rfl hC3D hDD.2.2 (by decide),
    readPubkey_eq_of_mem_span_pure c3 s _ (by have := hDD.2.2; have : DexOff.quoteMint.toNat = 40 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.quoteMint (by omega); omega) (fun a h1 h2 => hC3D a (by have : DexOff.quoteMint.toNat = 40 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.quoteMint (by have := hDD.2.2; omega); exact ⟨by omega, by omega⟩)),
    readPubkey_eq_of_mem_span_pure c3 s _ (by have := hDD.2.2; have : DexOff.vaultPda.toNat = 72 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.vaultPda (by omega); omega) (fun a h1 h2 => hC3D a (by have : DexOff.vaultPda.toNat = 72 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.vaultPda (by have := hDD.2.2; omega); exact ⟨by omega, by omega⟩)),
    readPubkey_eq_of_mem_span_pure c3 s _ (by have := hDD.2.2; have : DexOff.feeVault.toNat = 104 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.feeVault (by omega); omega) (fun a h1 h2 => hC3D a (by have : DexOff.feeVault.toNat = 104 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.feeVault (by have := hDD.2.2; omega); exact ⟨by omega, by omega⟩)),
    hD3Eq DexOff.vaultBalance (by decide)⟩
  have hFive3 : dexFiveSum c3 (AccountView.dataPtr dex) = dexFiveSum s (AccountView.dataPtr dex) := by
    unfold dexFiveSum; rw [hD3Eq DexOff.totalCapital (by decide), hD3Eq DexOff.totalInsurance (by decide),
      hD3Eq DexOff.totalResidual (by decide), hD3Eq DexOff.totalSurplus (by decide), hD3Eq DexOff.totalRewards (by decide)]
  have hEqS' : ∀ q, s'.readU64 q = c4.readU64 q := fun q => by unfold SvmState.readU64 SvmState.readU32; rw [hLogM]
  have hEqS'32 : ∀ q, s'.readU32 q = c4.readU32 q := fun q => by unfold SvmState.readU32; rw [hLogM]
  have hEqS'Pk : ∀ q, readPubkey s' q = readPubkey c4 q := fun q => by unfold readPubkey; rw [hEqS', hEqS', hEqS', hEqS']
  have hSwRewD : c4.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) = c3.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) ∧
      mktRew c4 (AccountView.dataPtr mkt) = mktRew c3 (AccountView.dataPtr mkt) := by
    unfold Program.sweepResolvedDust at hc4
    obtain ⟨_, u1, hu1, ku1⟩ := bind_ok_elim hc4; have ⟨_, hsu1⟩ := loadU64_ok_pure hu1; subst u1
    have hWrNoRewD : ∀ (st : SvmState) (off v : UInt64),
        (off = DexOff.totalResidual ∨ off = DexOff.totalInsurance ∨ off = DexOff.totalSurplus) →
        (st.writeU64 (AccountView.dataPtr dex + off) v).readU64 (AccountView.dataPtr dex + DexOff.totalRewards) =
          st.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) ∧
        mktRew (st.writeU64 (AccountView.dataPtr dex + off) v) (AccountView.dataPtr mkt) = mktRew st (AccountView.dataPtr mkt) := fun st off v ho => by
      refine ⟨readU64_writeU64_sameAcc_disj st (AccountView.dataPtr dex) off DexOff.totalRewards v DexOff.size hDD.2.2
        (by rcases ho with rfl | rfl | rfl <;> decide) (by decide) (by rcases ho with rfl | rfl | rfl <;> decide),
        congrArg UInt64.toNat (readU64_eq_of_memEqRange _ st rfl rfl (fun a ha =>
          mem_writeU64_of_not_inSpan_base hDD.2.2 (off := off) (by rcases ho with rfl | rfl | rfl <;> decide) (spansDisjoint_not_inSpan' hDM.symm ha)) hMD.2.2 (by decide))⟩
    have hWrNoRewM : ∀ (st : SvmState) (off v : UInt64),
        (off = MktOff.realizedPool ∨ off = MktOff.insurance ∨ off = MktOff.insFronted) →
        (st.writeU64 (AccountView.dataPtr mkt + off) v).readU64 (AccountView.dataPtr dex + DexOff.totalRewards) =
          st.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) ∧
        mktRew (st.writeU64 (AccountView.dataPtr mkt + off) v) (AccountView.dataPtr mkt) = mktRew st (AccountView.dataPtr mkt) := fun st off v ho => by
      refine ⟨readU64_eq_of_memEqRange _ st rfl rfl (fun a ha =>
          mem_writeU64_of_not_inSpan_base hMD.2.2 (off := off) (by rcases ho with rfl | rfl | rfl <;> decide) (spansDisjoint_not_inSpan' hDM ha)) hDD.2.2 (by decide),
        congrArg UInt64.toNat (readU64_writeU64_sameAcc_disj st (AccountView.dataPtr mkt) off MktOff.rewardAccrued v MktOff.size hMD.2.2
          (by rcases ho with rfl | rfl | rfl <;> decide) (by decide) (by rcases ho with rfl | rfl | rfl <;> decide))⟩
    split at ku1
    · obtain ⟨dust, u2, hu2, ku2⟩ := bind_ok_elim ku1; have ⟨_, hsu2⟩ := loadU64_ok_pure hu2; subst u2
      have hAfterDust : ∀ (u3 : SvmState),
          u3.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) = c3.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) →
          mktRew u3 (AccountView.dataPtr mkt) = mktRew c3 (AccountView.dataPtr mkt) →
          (do
            let st ← loadU8 (AccountView.dataPtr mkt) MktOff.status
            if st == STATUS_RESOLVED then do
              storeU64 (AccountView.dataPtr mkt) MktOff.insFronted 0
              let totSh ← loadU64 (AccountView.dataPtr mkt) MktOff.totalInsShares
              if totSh == 0 then do
                let orphanIns ← loadU64 (AccountView.dataPtr mkt) MktOff.insurance
                if orphanIns > 0 then do
                  storeU64 (AccountView.dataPtr mkt) MktOff.insurance 0
                  subU64At (AccountView.dataPtr dex) DexOff.totalInsurance orphanIns
                  addU64At (AccountView.dataPtr dex) DexOff.totalSurplus orphanIns
                else pure ()
              else pure ()
            else pure ()) u3 = .ok () c4 →
          c4.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) = c3.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) ∧
          mktRew c4 (AccountView.dataPtr mkt) = mktRew c3 (AccountView.dataPtr mkt) := fun u3 hU3D hU3M ku3 => by
        obtain ⟨_, u4, hu4, ku4⟩ := bind_ok_elim ku3; have ⟨_, hsu4⟩ := loadU8_ok_pure hu4; subst u4
        split at ku4
        · obtain ⟨_, u5, hu5, ku5⟩ := bind_ok_elim ku4; have hsu5 := storeU64_ok_pure hu5
          have h5 := hWrNoRewM u3 MktOff.insFronted 0 (Or.inr (Or.inr rfl))
          obtain ⟨_, u6, hu6, ku6⟩ := bind_ok_elim ku5; have ⟨_, hsu6⟩ := loadU64_ok_pure hu6; subst u6
          split at ku6
          · obtain ⟨_, u7, hu7, ku7⟩ := bind_ok_elim ku6; have ⟨_, hsu7⟩ := loadU64_ok_pure hu7; subst u7
            split at ku7
            · obtain ⟨_, v1, hv1, kv1⟩ := bind_ok_elim ku7; have hsv1 := storeU64_ok_pure hv1
              obtain ⟨_, v2, hv2, kv2⟩ := bind_ok_elim kv1; have ⟨_, hsv2⟩ := subU64At_ok_pure hv2
              have ⟨_, hsv3⟩ := addU64At_ok_pure kv2
              have h6 := hWrNoRewM u5 MktOff.insurance 0 (Or.inr (Or.inl rfl))
              exact ⟨by rw [hsv3, (hWrNoRewD v2 DexOff.totalSurplus _ (Or.inr (Or.inr rfl))).1,
                            hsv2, (hWrNoRewD v1 DexOff.totalInsurance _ (Or.inr (Or.inl rfl))).1,
                            hsv1, h6.1, hsu5, h5.1, hU3D],
                     by rw [hsv3, (hWrNoRewD v2 DexOff.totalSurplus _ (Or.inr (Or.inr rfl))).2,
                            hsv2, (hWrNoRewD v1 DexOff.totalInsurance _ (Or.inr (Or.inl rfl))).2,
                            hsv1, h6.2, hsu5, h5.2, hU3M]⟩
            · cases ku7; rw [hsu5]; exact ⟨h5.1.trans hU3D, h5.2.trans hU3M⟩
          · cases ku6; rw [hsu5]; exact ⟨h5.1.trans hU3D, h5.2.trans hU3M⟩
        · cases ku4; exact ⟨hU3D, hU3M⟩
      dsimp only at ku2
      split at ku2
      · obtain ⟨_, v1, hv1, kv1⟩ := bind_ok_elim ku2; have hsv1 := storeU64_ok_pure hv1
        obtain ⟨_, v2, hv2, kv2⟩ := bind_ok_elim kv1; have ⟨_, hsv2⟩ := subU64At_ok_pure hv2
        obtain ⟨_, v3, hv3, kv3⟩ := bind_ok_elim kv2; have ⟨_, hsv3⟩ := loadU64_ok_pure hv3; subst v3
        have h1 := hWrNoRewM c3 MktOff.realizedPool 0 (Or.inl rfl)
        split at kv3
        · obtain ⟨_, v4, hv4, kv4⟩ := bind_ok_elim kv3; have ⟨_, hsv4⟩ := addU64At_ok_pure hv4
          obtain ⟨_, v5, hv5, kv5⟩ := bind_ok_elim kv4; have ⟨_, hsv5⟩ := addU64At_ok_pure hv5
          exact hAfterDust v5
            (by rw [hsv5, (hWrNoRewD v4 DexOff.totalInsurance _ (Or.inr (Or.inl rfl))).1,
                    hsv4, (hWrNoRewM v2 MktOff.insurance _ (Or.inr (Or.inl rfl))).1,
                    hsv2, (hWrNoRewD v1 DexOff.totalResidual _ (Or.inl rfl)).1,
                    hsv1, h1.1])
            (by rw [hsv5, (hWrNoRewD v4 DexOff.totalInsurance _ (Or.inr (Or.inl rfl))).2,
                    hsv4, (hWrNoRewM v2 MktOff.insurance _ (Or.inr (Or.inl rfl))).2,
                    hsv2, (hWrNoRewD v1 DexOff.totalResidual _ (Or.inl rfl)).2,
                    hsv1, h1.2]) kv5
        · obtain ⟨_, v4, hv4, kv4⟩ := bind_ok_elim kv3; have ⟨_, hsv4⟩ := addU64At_ok_pure hv4
          exact hAfterDust v4
            (by rw [hsv4, (hWrNoRewD v2 DexOff.totalSurplus _ (Or.inr (Or.inr rfl))).1,
                    hsv2, (hWrNoRewD v1 DexOff.totalResidual _ (Or.inl rfl)).1,
                    hsv1, h1.1])
            (by rw [hsv4, (hWrNoRewD v2 DexOff.totalSurplus _ (Or.inr (Or.inr rfl))).2,
                    hsv2, (hWrNoRewD v1 DexOff.totalResidual _ (Or.inl rfl)).2,
                    hsv1, h1.2]) kv4
      · exact hAfterDust c3 rfl rfl ku2
    · cases ku1; exact ⟨rfl, rfl⟩
  refine ⟨⟨by rw [hEqS'32, hSw1.dexMeta.1, hDm3.1], by rw [hEqS'Pk, hSw1.dexMeta.2.1, hDm3.2.1],
      by rw [hEqS'Pk, hSw1.dexMeta.2.2.1, hDm3.2.2.1], by rw [hEqS'Pk, hSw1.dexMeta.2.2.2.1, hDm3.2.2.2.1],
      by rw [hEqS', hSw1.dexMeta.2.2.2.2, hDm3.2.2.2.2]⟩,
    by unfold dexFiveSum; rw [hEqS', hEqS', hEqS', hEqS', hEqS']; exact hSw1.fiveEq.trans hFive3,
    by rw [hEqS', hSwCap, hD3Eq DexOff.totalCapital (by decide)],
    by unfold mktIns; rw [hEqS', hEqS', ← hD3Eq DexOff.totalInsurance (by decide), ← hC3M64 MktOff.insurance (by decide) (by decide) (by decide)]; exact hSw1.insSync,
    by rw [hEqS', hSwRewD.1, hD3Eq DexOff.totalRewards (by decide)],
    by unfold mktRes; rw [hEqS', hEqS', ← hD3Eq DexOff.totalResidual (by decide), ← hC3M64 MktOff.realizedPool (by decide) (by decide) (by decide)]; exact hSw1.resSync,
    by rw [hEqS'32, hSw1.mktMeta.1, hC3Mag],
    by rw [hLogM]; change c4.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED; rw [hSw1.mktMeta.2.1]; exact hC3St,
    by rw [hEqS'Pk, hSw1.mktMeta.2.2.1, hC3Dex],
    by rw [hEqS', hSw1.mktMeta.2.2.2, hC3M64 MktOff.rewardBps (by decide) (by decide) (by decide)],
    by unfold mktRew; rw [hEqS']; exact hSwRewD.2.trans (congrArg UInt64.toNat (hC3M64 MktOff.rewardAccrued (by decide) (by decide) (by decide))),
    fun a hLoA hND hNM => by rw [hLogM, hSwOut a hLoA hND hNM, hC3Out a hNM],
    ?_⟩
  have hC3Mfb : c3.readU16 (AccountView.dataPtr mkt + MktOff.maxFrontBps) = s.readU16 (AccountView.dataPtr mkt + MktOff.maxFrontBps) := by
    have h4v : MktOff.status.toNat = 4 := rfl
    have h6v : MktOff.maxFrontBps.toNat = 6 := rfl
    have h2 : (2 : UInt64).toNat = 2 := rfl
    have h320 : MktOff.resolvedNum.toNat = 320 := rfl; have h328 : MktOff.resolvedDen.toNat = 328 := rfl
    have hm4 := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.status (by have := hMD.2.2; omega)
    have hm6 := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.maxFrontBps (by have := hMD.2.2; omega)
    have hm320 := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.resolvedNum (by have := hMD.2.2; omega)
    have hm328 := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.resolvedDen (by have := hMD.2.2; omega)
    have hEq2 : memEqRange c3.mem s.mem (AccountView.dataPtr mkt + MktOff.maxFrontBps) 2 := fun a ha => by
      unfold inSpan at ha
      rw [hsc3, mem_writeU8_other c2 _ a STATUS_RESOLVED (fun heq => by rw [heq] at ha; omega),
          hsc2, mem_writeU64_outside_pure c1 _ a _ (by have := hMD.2.2; omega) (fun ⟨h1, _⟩ => by omega),
          hsc1, mem_writeU64_outside_pure s _ a _ (by have := hMD.2.2; omega) (fun ⟨h1, _⟩ => by omega)]
    have hR := readU16_eq_of_memEqRange c3 s rfl rfl (base := AccountView.dataPtr mkt + MktOff.maxFrontBps) (sz := 2) (off := 0) hEq2 (by have := hMD.2.2; omega) (by decide)
    rwa [UInt64.add_zero] at hR
  have hInsC3 : MktInsPres (AccountView.dataPtr mkt) s c3 :=
    ⟨hC3Mfb, hC3M64 MktOff.totalInsShares (by decide) (by decide) (by decide),
     fun _ _ => by unfold mktIns; rw [hC3M64 MktOff.insurance (by decide) (by decide) (by decide)]; exact Nat.le_refl _⟩
  have hInsC4S' : MktInsPres (AccountView.dataPtr mkt) c4 s' := by
    have hEq16 : s'.readU16 (AccountView.dataPtr mkt + MktOff.maxFrontBps) = c4.readU16 (AccountView.dataPtr mkt + MktOff.maxFrontBps) := by
      unfold SvmState.readU16; rw [hLogM]
    exact ⟨hEq16, hEqS' _, fun _ _ => by unfold mktIns; rw [hEqS' _]; exact Nat.le_refl _⟩
  exact (hInsC3.trans hSw1.mktInsPres).trans hInsC4S'

/-- **Op 16 (`handleResolveMarket`)**:
    Transitions `mkt.status` from `STATUS_WINDDOWN` → `STATUS_RESOLVED` (with `oiLong = oiShort = 0`)
    and runs `sweepResolvedDust dData mData`, preserving `DexMetaEq`, `dexFiveSum`, `totalCapital`,
    `totalInsurance`, `totalRewards`, `mktIns`, `mktRew`, `resSync`, `oiLong`, `oiShort`, and EVERY byte outside `dex`/`mkt`! -/
theorem compiled_op16_resolveMarket_spec {input : Ptr} {s s' : SvmState}
    (h : Program.handleResolveMarket input s = .ok () s') :
    ∃ (dex mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (dex, mkt, ix, progId) s ∧
      readPubkey s (AccountView.ownerPtr dex) = readPubkey s progId ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU32 (AccountView.dataPtr dex) = MAGIC_DEX ∧
      readPubkey s (AccountView.ownerPtr mkt) = readPubkey s progId ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr mkt + MktOff.dex) ∧
      s.mem (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN ∧
      s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) = 0 ∧
      s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) = 0 ∧
      (ValidAccBuf dex DexOff.size → ValidAccBuf mkt MktOff.size →
       spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr mkt) MktOff.size →
       DexMetaEq (AccountView.dataPtr dex) s s' ∧
       dexFiveSum s' (AccountView.dataPtr dex) = dexFiveSum s (AccountView.dataPtr dex) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)   = s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat + mktIns s (AccountView.dataPtr mkt) =
         (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat + mktIns s' (AccountView.dataPtr mkt) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)   = s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat + mktRes s (AccountView.dataPtr mkt) =
         (s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat + mktRes s' (AccountView.dataPtr mkt) ∧
       s'.readU32 (AccountView.dataPtr mkt + MktOff.magic) = s.readU32 (AccountView.dataPtr mkt + MktOff.magic) ∧
       s'.mem (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED ∧
       readPubkey s' (AccountView.dataPtr mkt + MktOff.dex) = readPubkey s (AccountView.dataPtr mkt + MktOff.dex) ∧
       s'.readU64 (AccountView.dataPtr mkt + MktOff.rewardBps) = s.readU64 (AccountView.dataPtr mkt + MktOff.rewardBps) ∧
       mktRew s' (AccountView.dataPtr mkt) = mktRew s (AccountView.dataPtr mkt) ∧
       (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
         ¬ inSpan (AccountView.dataPtr dex) DexOff.size a →
         ¬ inSpan (AccountView.dataPtr mkt) MktOff.size a →
         s'.mem a = s.mem a)) := by
  obtain ⟨dex, mkt, ix, progId, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hPost⟩ :=
    compiled_op16_resolveMarket_spec_ext h
  exact ⟨dex, mkt, ix, progId, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun a1 a2 a3 =>
    let ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, _⟩ := hPost a1 a2 a3
    ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩⟩

/-- **Op 17 (`handleClaimResolved`)**:
    Works in `STATUS_RESOLVED`, preserving `KernelRel1 d m p s s'`! -/
theorem compiled_op17_claimResolved_spec {input : Ptr} {s s' : SvmState}
    (hSpLo : 64 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleClaimResolved input s = .ok () s') :
    ∃ (dex mkt pfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict3 input PErr.aliasedAccounts s = .ok (dex, mkt, pfl, ix, progId) s ∧
      readPubkey s (AccountView.ownerPtr dex) = readPubkey s progId ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU32 (AccountView.dataPtr dex) = MAGIC_DEX ∧
      readPubkey s (AccountView.ownerPtr mkt) = readPubkey s progId ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET ∧
      readPubkey s (AccountView.ownerPtr pfl) = readPubkey s progId ∧
      s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr pfl) = MAGIC_PORTFOLIO ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr mkt + MktOff.dex) ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr pfl + PflOff.dex) ∧
      s.mem (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED ∧
      (ValidLayout1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) →
       KernelRel1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) s s') := by
  unfold Program.handleClaimResolved at h
  obtain ⟨⟨dex, mkt, pfl, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim h; have hs0 := parseStrict3_ok_pure h0; subst s0
  obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim k0; rw [requireWritable_ok_pure ha1] at ka1
  obtain ⟨_, a2, ha2, ka2⟩ := bind_ok_elim ka1; rw [requireWritable_ok_pure ha2] at ka2
  obtain ⟨_, a3, ha3, ka3⟩ := bind_ok_elim ka2; rw [requireWritable_ok_pure ha3] at ka3
  obtain ⟨_, a4, ha4, ka4⟩ := bind_ok_elim ka3; have ⟨hsa4, hDexOwn, hDexLen, hDexMag⟩ := checkOwnedMagic_ok_pure ha4; subst a4
  obtain ⟨_, a5, ha5, ka5⟩ := bind_ok_elim ka4; have ⟨hsa5, hMktOwn, hMktLen, hMktMag⟩ := checkOwnedMagic_ok_pure ha5; subst a5
  obtain ⟨_, a6, ha6, ka6⟩ := bind_ok_elim ka5; have ⟨hsa6, hPflOwn, hPflLen, hPflMag⟩ := checkOwnedMagic_ok_pure ha6; subst a6
  obtain ⟨_, a7, ha7, ka7⟩ := bind_ok_elim ka6; have ⟨hsa7, hMktDex⟩ := requireKeyEq_ok_pure ha7; subst a7
  obtain ⟨_, a8, ha8, ka8⟩ := bind_ok_elim ka7; have ⟨hsa8, hPflDex⟩ := requireKeyEq_ok_pure ha8; subst a8
  obtain ⟨st, a9, ha9, ka9⟩ := bind_ok_elim ka8; have ⟨hst, hsa9⟩ := loadU8_ok_pure ha9; subst a9
  obtain ⟨_, a10, ha10, ka10⟩ := bind_ok_elim ka9; have ⟨hStB, hsa10⟩ := require_ok_elim ha10; subst a10
  have hMktRes : s.mem (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED := by
    have := beq_iff_eq.mp hStB; rw [hst] at this; exact this
  refine ⟨dex, mkt, pfl, ix, progId, h0, hDexOwn, hDexLen, hDexMag, hMktOwn, hMktLen, hMktMag,
    hPflOwn, hPflLen, hPflMag, hMktDex, hPflDex, hMktRes, fun hL => ?_⟩
  let d := AccountView.dataPtr dex; let m := AccountView.dataPtr mkt; let p := AccountView.dataPtr pfl
  obtain ⟨mid, b1, hb1, kb1⟩ := bind_ok_elim ka10; have ⟨_, hsb1⟩ := loadU64_ok_pure hb1; subst b1
  obtain ⟨slotIdx, b2, hb2, kb2⟩ := bind_ok_elim kb1; rw [findLegLoop_ok_pure _ _ _ hb2] at kb2
  obtain ⟨_, b3, hb3, kb3⟩ := bind_ok_elim kb2; have ⟨hSlotB, hsb3⟩ := require_ok_elim hb3; subst b3
  have hSlotLt : slotIdx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlotB)
  obtain ⟨_, b4, hb4, kb4⟩ := bind_ok_elim kb3; have ⟨hsb4, _⟩ := requireKeyEq_ok_pure hb4; subst b4
  obtain ⟨_, b5, hb5, kb5⟩ := bind_ok_elim kb4; have ⟨_, hsb5⟩ := loadU8_ok_pure hb5; subst b5
  obtain ⟨_, b6, hb6, kb6⟩ := bind_ok_elim kb5; have ⟨_, hsb6⟩ := loadU64_ok_pure hb6; subst b6
  obtain ⟨_, b7, hb7, kb7⟩ := bind_ok_elim kb6; have ⟨_, hsb7⟩ := require_ok_elim hb7; subst b7
  obtain ⟨posPnl, b8, hb8, kb8⟩ := bind_ok_elim kb7; have ⟨_, hsb8⟩ := loadU64_ok_pure hb8; subst b8
  obtain ⟨resNum, b9, hb9, kb9⟩ := bind_ok_elim kb8; have ⟨_, hsb9⟩ := loadU64_ok_pure hb9; subst b9
  obtain ⟨resDen, b10, hb10, kb10⟩ := bind_ok_elim kb9; have ⟨_, hsb10⟩ := loadU64_ok_pure hb10; subst b10
  have hAfterPay : ∀ (pay : UInt64) (c0 : SvmState), KernelRel1 d m p s c0 →
      (do
        if pay > 0 then
          subU64At m MktOff.realizedPool pay
          subU64At d DexOff.totalResidual pay
          addU64At p PflOff.capital pay
          addU64At d DexOff.totalCapital pay
        if posPnl > 0 then subU64At m MktOff.totalPosPnl posPnl
        storeU64 (Program.legPtrAt p slotIdx) LegOff.posPnl 0
        Program.freeLegIfEmpty p slotIdx
        Program.sweepResolvedDust d m) c0 = .ok () s' →
      KernelRel1 d m p s s' := by
    intro pay c0 hRc0 hc0
    have hTail : ∀ (c1 : SvmState), KernelRel1 d m p s c1 →
        (do
          if posPnl > 0 then subU64At m MktOff.totalPosPnl posPnl
          storeU64 (Program.legPtrAt p slotIdx) LegOff.posPnl 0
          Program.freeLegIfEmpty p slotIdx
          Program.sweepResolvedDust d m) c1 = .ok () s' →
        KernelRel1 d m p s s' := by
      intro c1 hRc1 hc1
      have hTail2 : ∀ (c2 : SvmState), KernelRel1 d m p s c2 →
          (do
            storeU64 (Program.legPtrAt p slotIdx) LegOff.posPnl 0
            Program.freeLegIfEmpty p slotIdx
            Program.sweepResolvedDust d m) c2 = .ok () s' →
          KernelRel1 d m p s s' := by
        intro c2 hRc2 hc2
        obtain ⟨_, c3, hc3, kc3⟩ := bind_ok_elim hc2; have hsc3 := storeU64_ok_pure hc3
        obtain ⟨_, c4, hc4, kc4⟩ := bind_ok_elim kc3
        have hD3 : AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 c2 c3 := by rw [hsc3]; exact delta1_write_leg_u64 hL c2 slotIdx LegOff.posPnl 0 hSlotLt (by decide)
        have ⟨hR4, _⟩ := compiled_freeLegIfEmpty_rel hL hSlotLt hc4
        have ⟨hR5, _⟩ := compiled_sweepResolvedDust_rel hL kc4
        exact ((hRc2.trans (hD3.toRel1 (by omega) (by omega) (by omega) (by omega) (by omega))).trans hR4).trans hR5
      by_cases hpPos : posPnl > 0
      · replace hc1 := ops12_ite_true hpPos hc1
        obtain ⟨_, c2, hc2, kc2⟩ := bind_ok_elim hc1; have ⟨_, hsc2⟩ := subU64At_ok_pure hc2
        have hD2 : AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 c1 c2 := by rw [hsc2]; exact delta1_of_mkt_neutral hL c1 MktOff.totalPosPnl _
        exact hTail2 c2 (hRc1.trans (hD2.toRel1 (by omega) (by omega) (by omega) (by omega) (by omega))) kc2
      · replace hc1 := ops12_ite_false hpPos hc1
        exact hTail2 c1 hRc1 hc1
    by_cases hPayPos : pay > 0
    · replace hc0 := ops12_ite_true hPayPos hc0
      obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim hc0
      obtain ⟨_, x2, hx2, kx2⟩ := bind_ok_elim kx1
      obtain ⟨_, x3, hx3, kx3⟩ := bind_ok_elim kx2
      obtain ⟨_, x4, hx4, kx4⟩ := bind_ok_elim kx3
      have ⟨hD1, _⟩ := delta1_subU64_mkt hL (Or.inr (Or.inl rfl)) hx1
      have ⟨hD2, _⟩ := delta1_subU64_dex hL (Or.inr (Or.inr (Or.inl rfl))) hx2
      have ⟨hD3, _⟩ := delta1_addU64_pfl hL (Or.inl rfl) hx3
      have ⟨hD4, _⟩ := delta1_addU64_dex hL (Or.inl rfl) hx4
      have hRel : KernelRel1 d m p c0 x4 :=
        (((hD1.trans hD2).trans hD3).trans hD4).toRel1
          (by dsimp only [DexOff.totalCapital, DexOff.totalInsurance, DexOff.totalResidual, DexOff.totalSurplus, DexOff.totalRewards]; simp; omega)
          (by dsimp only [DexOff.totalCapital, DexOff.totalResidual, PflOff.capital]; simp)
          (by simp [show DexOff.totalResidual ≠ DexOff.totalInsurance by decide, show DexOff.totalCapital ≠ DexOff.totalInsurance by decide, show MktOff.realizedPool ≠ MktOff.insurance by decide])
          (by dsimp only [DexOff.totalResidual, DexOff.totalCapital, MktOff.realizedPool]; simp)
          (by simp [show DexOff.totalResidual ≠ DexOff.totalRewards by decide, show DexOff.totalCapital ≠ DexOff.totalRewards by decide, show MktOff.realizedPool ≠ MktOff.rewardAccrued by decide])
          (by simp [show MktOff.realizedPool ≠ MktOff.insurance by decide])
      exact hTail x4 (hRc0.trans hRel) kx4
    · replace hc0 := ops12_ite_false hPayPos hc0
      exact hTail c0 hRc0 hc0
  by_cases hZero : (resDen == 0 || posPnl == 0) = true
  · replace kb10 := ops12_ite_true hZero kb10
    exact hAfterPay 0 s (.refl d m p s) kb10
  · replace kb10 := ops12_ite_false hZero kb10
    obtain ⟨pay, c0, hc0, kc0⟩ := bind_ok_elim kb10
    have ⟨hUc0, _, _⟩ := mulDiv64_ok_accUnchanged (by omega) hSpHi hc0
    exact hAfterPay pay c0 (KernelRel1.of_accUnchanged hL hUc0) kc0

/-- **Op 18 (`handleTombstoneMarket`)**:
    Requires `mkt.status = STATUS_RESOLVED` AND ALL 9 fields (`oiLong`, `oiShort`, `rawBasisLong`,
    `rawBasisShort`, `insurance`, `realizedPool`, `rewardAccrued`, `activeLegs`, `totalPosPnl`) `== 0`!
    Writes ONLY `mkt.status := STATUS_TOMBSTONED`! -/
theorem compiled_op18_tombstoneMarket_spec {input : Ptr} {s s' : SvmState}
    (h : Program.handleTombstoneMarket input s = .ok () s') :
    ∃ (mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict1 input PErr.aliasedAccounts s = .ok (mkt, ix, progId) s ∧
      readPubkey s (AccountView.ownerPtr mkt) = readPubkey s progId ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET ∧
      s.mem (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED ∧
      s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) = 0 ∧
      s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) = 0 ∧
      s.readU64 (AccountView.dataPtr mkt + MktOff.insurance) = 0 ∧
      s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool) = 0 ∧
      s.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued) = 0 ∧
      (ValidAccBuf mkt MktOff.size →
        s'.readU32 (AccountView.dataPtr mkt + MktOff.magic) = s.readU32 (AccountView.dataPtr mkt + MktOff.magic) ∧
        s'.mem (AccountView.dataPtr mkt + MktOff.status) = STATUS_TOMBSTONED ∧
        readPubkey s' (AccountView.dataPtr mkt + MktOff.dex) = readPubkey s (AccountView.dataPtr mkt + MktOff.dex) ∧
        s'.readU64 (AccountView.dataPtr mkt + MktOff.rewardBps) = s.readU64 (AccountView.dataPtr mkt + MktOff.rewardBps) ∧
        mktIns s' (AccountView.dataPtr mkt) = 0 ∧
        mktRes s' (AccountView.dataPtr mkt) = 0 ∧
        mktRew s' (AccountView.dataPtr mkt) = 0 ∧
        s'.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) = 0 ∧
        s'.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) = 0 ∧
        (∀ a : UInt64, a ≠ AccountView.dataPtr mkt + MktOff.status → s'.mem a = s.mem a)) := by
  unfold Program.handleTombstoneMarket at h
  obtain ⟨⟨mkt, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim h; have hs0 := parseStrict1_ok_pure h0; subst s0
  obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim k0; rw [requireWritable_ok_pure ha1] at ka1
  obtain ⟨_, a2, ha2, ka2⟩ := bind_ok_elim ka1; have ⟨hsa2, hMktOwn, hMktLen, hMktMag⟩ := checkOwnedMagic_ok_pure ha2; subst a2
  obtain ⟨st, a3, ha3, ka3⟩ := bind_ok_elim ka2; have ⟨hst, hsa3⟩ := loadU8_ok_pure ha3; subst a3
  obtain ⟨_, a4, ha4, ka4⟩ := bind_ok_elim ka3; have ⟨hStB, hsa4⟩ := require_ok_elim ha4; subst a4
  have hMktRes : s.mem (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED := by
    have := beq_iff_eq.mp hStB; rw [hst] at this; exact this
  obtain ⟨v1, b1, hb1, kb1⟩ := bind_ok_elim ka4; have ⟨hv1, hsb1⟩ := loadU64_ok_pure hb1; subst b1
  obtain ⟨v2, b2, hb2, kb2⟩ := bind_ok_elim kb1; have ⟨hv2, hsb2⟩ := loadU64_ok_pure hb2; subst b2
  obtain ⟨v3, b3, hb3, kb3⟩ := bind_ok_elim kb2; have ⟨_, hsb3⟩ := loadU64_ok_pure hb3; subst b3
  obtain ⟨v4, b4, hb4, kb4⟩ := bind_ok_elim kb3; have ⟨_, hsb4⟩ := loadU64_ok_pure hb4; subst b4
  obtain ⟨v5, b5, hb5, kb5⟩ := bind_ok_elim kb4; have ⟨hv5, hsb5⟩ := loadU64_ok_pure hb5; subst b5
  obtain ⟨v6, b6, hb6, kb6⟩ := bind_ok_elim kb5; have ⟨hv6, hsb6⟩ := loadU64_ok_pure hb6; subst b6
  obtain ⟨v7, b7, hb7, kb7⟩ := bind_ok_elim kb6; have ⟨hv7, hsb7⟩ := loadU64_ok_pure hb7; subst b7
  obtain ⟨v8, b8, hb8, kb8⟩ := bind_ok_elim kb7; have ⟨_, hsb8⟩ := loadU64_ok_pure hb8; subst b8
  obtain ⟨v9, b9, hb9, kb9⟩ := bind_ok_elim kb8; have ⟨_, hsb9⟩ := loadU64_ok_pure hb9; subst b9
  obtain ⟨_, b10, hb10, kb10⟩ := bind_ok_elim kb9; have ⟨hZ9, hsb10⟩ := require_ok_elim hb10; subst b10
  simp only [Bool.and_eq_true, beq_iff_eq] at hZ9
  have hOiL0 : s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) = 0 := by rw [← hv1]; exact hZ9.1.1.1.1.1.1.1.1
  have hOiS0 : s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) = 0 := by rw [← hv2]; exact hZ9.1.1.1.1.1.1.1.2
  have hIns0 : s.readU64 (AccountView.dataPtr mkt + MktOff.insurance) = 0 := by rw [← hv5]; exact hZ9.1.1.1.1.2
  have hRes0 : s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool) = 0 := by rw [← hv6]; exact hZ9.1.1.1.2
  have hRew0 : s.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued) = 0 := by rw [← hv7]; exact hZ9.1.1.2
  have hs' := storeU8_ok_pure kb10
  refine ⟨mkt, ix, progId, h0, hMktOwn, hMktLen, hMktMag, hMktRes, hOiL0, hOiS0, hIns0, hRes0, hRew0, fun hMBuf => ?_⟩
  have hMD := validAccBuf_dataPtr hMBuf
  have h416 : MktOff.size.toNat = 416 := rfl; have h4 : MktOff.status.toNat = 4 := rfl
  have hm4 := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.status (by have := hMD.2.2; omega)
  have hFrame : ∀ a : UInt64, a ≠ AccountView.dataPtr mkt + MktOff.status → s'.mem a = s.mem a := fun a hne => by
    rw [hs']; exact mem_writeU8_other s _ a STATUS_TOMBSTONED hne
  have hR64 : ∀ off : UInt64, 8 ≤ off.toNat → off.toNat + 8 ≤ 416 → s'.readU64 (AccountView.dataPtr mkt + off) = s.readU64 (AccountView.dataPtr mkt + off) := fun off h1 h2 => by
    have := u64_add_toNat_noWrap (AccountView.dataPtr mkt) off (by have := hMD.2.2; omega)
    exact readU64_eq_of_mem_span_pure s' s _ (by have := hMD.2.2; omega) (fun a ha1 _ => hFrame a (fun heq => by rw [heq] at ha1; omega))
  refine ⟨?_, by rw [hs', mem_writeU8_same], ?_, hR64 MktOff.rewardBps (by decide) (by decide),
    by unfold mktIns; rw [hR64 MktOff.insurance (by decide) (by decide), hIns0]; rfl,
    by unfold mktRes; rw [hR64 MktOff.realizedPool (by decide) (by decide), hRes0]; rfl,
    by unfold mktRew; rw [hR64 MktOff.rewardAccrued (by decide) (by decide), hRew0]; rfl,
    by rw [hR64 MktOff.oiLong (by decide) (by decide), hOiL0],
    by rw [hR64 MktOff.oiShort (by decide) (by decide), hOiS0], hFrame⟩
  · have h4' : (4 : UInt64).toNat = 4 := rfl
    exact readU32_eq_of_memEqRange s' s rfl rfl (base := AccountView.dataPtr mkt) (sz := 4) (fun a ha => by unfold inSpan at ha; exact hFrame a (fun heq => by rw [heq] at ha; omega)) (by have := hMD.2.2; omega) (by decide)
  · have h16 : MktOff.dex.toNat = 16 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.dex (by have := hMD.2.2; omega)
    exact readPubkey_eq_of_mem_span_pure s' s _ (by have := hMD.2.2; omega) (fun a ha1 _ => hFrame a (fun heq => by rw [heq] at ha1; omega))

/-- **Op 19 (`handleCloseAccount`)**:
    1. Only accepts `MAGIC_PORTFOLIO` (with `authority` signer = `owner`, `capital = totalLockedMm = legCount = 0`),
       `MAGIC_INSURANCE` (with `authority` signer = `owner`, `shares = 0`), or
       `MAGIC_MARKET` (with `status = STATUS_TOMBSTONED`). NEVER accepts `MAGIC_DEX`!
    2. Zeroes `acc.data`, stamps permanent `MAGIC_CLOSED`, and transfers `acc.lamports → dest.lamports`,
       leaving EVERY byte outside `acc.data`, `acc.lamports`, and `dest.lamports` 100% untouched! -/
theorem compiled_op19_closeAccount_spec {input : Ptr} {s s' : SvmState}
    (h : Program.handleCloseAccount input s = .ok () s') :
    ∃ (acc authority destRaw dest : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (sz : UInt64),
      parse3 input s = .ok (acc, authority, destRaw, ix, progId) s ∧
      AccountView.resolveDup destRaw 1 authority PErr.aliasedAccounts s = .ok dest s ∧
      s.mem (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.ownerPtr acc) = readPubkey s progId ∧
      sz.toNat ≤ (s.readU64 (acc + ABI.accDataLenOffset)).toNat ∧
      ((s.readU32 (AccountView.dataPtr acc) = MAGIC_PORTFOLIO ∧ sz = PflOff.size ∧
        readPubkey s (AccountView.keyPtr authority) = readPubkey s (AccountView.dataPtr acc + PflOff.owner) ∧
        s.readU64 (AccountView.dataPtr acc + PflOff.capital) = 0 ∧
        s.readU64 (AccountView.dataPtr acc + PflOff.totalLockedMm) = 0 ∧
        s.mem (AccountView.dataPtr acc + PflOff.legCount) = 0) ∨
       (s.readU32 (AccountView.dataPtr acc) = MAGIC_INSURANCE ∧ sz = InsOff.size ∧
        readPubkey s (AccountView.keyPtr authority) = readPubkey s (AccountView.dataPtr acc + InsOff.owner) ∧
        s.readU64 (AccountView.dataPtr acc + InsOff.shares) = 0) ∨
       (s.readU32 (AccountView.dataPtr acc) = MAGIC_MARKET ∧ sz = MktOff.size ∧
        s.mem (AccountView.dataPtr acc + MktOff.status) = STATUS_TOMBSTONED)) ∧
      (ValidAccBuf acc sz → ValidAccBuf dest 0 →
       spansDisjoint (AccountView.dataPtr acc) sz (dest + ABI.accLamportsOffset) 8 →
       s'.readU32 (AccountView.dataPtr acc) = MAGIC_CLOSED ∧
       (∀ a : UInt64,
         ¬ inSpan (AccountView.dataPtr acc) sz a →
         ¬ inSpan (acc + ABI.accLamportsOffset) 8 a →
         ¬ inSpan (dest + ABI.accLamportsOffset) 8 a →
         s'.mem a = s.mem a)) := by
  unfold Program.handleCloseAccount at h
  obtain ⟨⟨acc, authority, destRaw, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim h; have hs0 := parse3_ok_pure h0; subst s0
  obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim k0; rw [requireNonDup_ok_pure ha1] at ka1
  obtain ⟨_, a2, ha2, ka2⟩ := bind_ok_elim ka1; rw [requireNonDup_ok_pure ha2] at ka2
  obtain ⟨dest, a3, ha3, ka3⟩ := bind_ok_elim ka2; have ⟨hsa3, _⟩ := resolveDup_ok_pure ha3; subst a3
  obtain ⟨_, a4, ha4, ka4⟩ := bind_ok_elim ka3; have ⟨hsa4, hAuthSig⟩ := requireSigner_ok_pure ha4; subst a4
  obtain ⟨_, a5, ha5, ka5⟩ := bind_ok_elim ka4; rw [requireWritable_ok_pure ha5] at ka5
  obtain ⟨_, a6, ha6, ka6⟩ := bind_ok_elim ka5; rw [requireWritable_ok_pure ha6] at ka6
  obtain ⟨_, a7, ha7, ka7⟩ := bind_ok_elim ka6; have ⟨hsa7, _⟩ := requireKeyNe_ok_pure ha7; subst a7
  obtain ⟨_, a8, ha8, ka8⟩ := bind_ok_elim ka7; have ⟨hsa8, hAccOwn⟩ := requireKeyEq_ok_pure ha8; subst a8
  obtain ⟨dlen, a9, ha9, ka9⟩ := bind_ok_elim ka8; unfold AccountView.dataLen at ha9
  have ⟨hdlen, hsa9⟩ := rawLoadU64_ok_pure ha9; subst a9
  obtain ⟨magic, a10, ha10, ka10⟩ := bind_ok_elim ka9; have ⟨hmag, hsa10⟩ := loadU32_ok_pure ha10; subst a10
  have hMagEq : magic = s.readU32 (AccountView.dataPtr acc) := by rw [hmag, UInt64.add_zero]
  -- Helper for tail given `sz` with `(sz >>> 3).toNat * 8 = sz.toNat` & `4 ≤ sz.toNat`:
  have hTail : ∀ (sz : UInt64), (sz >>> 3).toNat * 8 = sz.toNat → 4 ≤ sz.toNat →
      (do
        zeroWordsLoop (AccountView.dataPtr acc) 0 (sz >>> 3)
        storeU32 (AccountView.dataPtr acc) 0 MAGIC_CLOSED
        let accLam ← AccountView.lamports acc
        let destLam ← AccountView.lamports dest
        AccountView.setLamports dest (← checkedAdd64 destLam accLam)
        AccountView.setLamports acc 0) s = .ok () s' →
      (ValidAccBuf acc sz → ValidAccBuf dest 0 →
       spansDisjoint (AccountView.dataPtr acc) sz (dest + ABI.accLamportsOffset) 8 →
       s'.readU32 (AccountView.dataPtr acc) = MAGIC_CLOSED ∧
       (∀ a : UInt64,
         ¬ inSpan (AccountView.dataPtr acc) sz a →
         ¬ inSpan (acc + ABI.accLamportsOffset) 8 a →
         ¬ inSpan (dest + ABI.accLamportsOffset) 8 a →
         s'.mem a = s.mem a)) := by
    intro sz hMul8 hSz4 hExec hABuf hDBuf hDisjAD
    have hAD := validAccBuf_dataPtr hABuf
    have h0n : (0 : UInt64).toNat = 0 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
    have h72 : ABI.accLamportsOffset.toNat = 72 := rfl; have h88 : (88 : UInt64).toNat = 88 := rfl
    have hALam := u64_add_toNat_noWrap acc ABI.accLamportsOffset (by have := hABuf.2; omega)
    have hDLam := u64_add_toNat_noWrap dest ABI.accLamportsOffset (by have := hDBuf.2; omega)
    obtain ⟨_, c1, hc1, kc1⟩ := bind_ok_elim hExec
    have hZ := zeroWordsLoop_ok_pure (by have := hAD.2.2; omega) hc1
    obtain ⟨_, c2, hc2, kc2⟩ := bind_ok_elim kc1; have hsc2 := storeU32_ok_pure hc2
    obtain ⟨al, c3, hc3, kc3⟩ := bind_ok_elim kc2; unfold AccountView.lamports at hc3; have ⟨_, hsc3⟩ := rawLoadU64_ok_pure hc3; subst c3
    obtain ⟨dl, c4, hc4, kc4⟩ := bind_ok_elim kc3; unfold AccountView.lamports at hc4; have ⟨_, hsc4⟩ := rawLoadU64_ok_pure hc4; subst c4
    obtain ⟨sum, c5, hc5, kc5⟩ := bind_ok_elim kc4; have ⟨_, _, _, hsc5⟩ := checkedAdd64_ok_pure hc5; subst c5
    obtain ⟨_, c6, hc6, kc6⟩ := bind_ok_elim kc5; unfold AccountView.setLamports rawStoreU64 at hc6; injection hc6 with _ hsc6; replace hsc6 := hsc6.symm
    unfold AccountView.setLamports rawStoreU64 at kc6; injection kc6 with _ hsc7; replace hsc7 := hsc7.symm
    refine ⟨?_, ?_⟩
    · have h4 : (4 : UInt64).toNat = 4 := rfl
      have hEq2 : memEqRange s'.mem c2.mem (AccountView.dataPtr acc) 4 := fun a ha => by
        unfold inSpan at ha
        rw [hsc7, mem_writeU64_outside_pure c6 _ a 0 (by have := hABuf.2; omega) (fun ⟨_, h2⟩ => by omega),
            hsc6, mem_writeU64_outside_pure c2 _ a sum (by have := hDBuf.2; omega) (fun ⟨h1, h2⟩ => by
              rcases hDisjAD with hL | hR <;> omega)]
      have hR := readU32_eq_of_memEqRange s' c2 rfl rfl (off := 0) hEq2 (by have := hAD.2.2; omega) (by decide)
      rw [UInt64.add_zero] at hR; rw [hR, hsc2, UInt64.add_zero]
      exact readU32_writeU32_const_same c1 (AccountView.dataPtr acc) MAGIC_CLOSED (by have := hAD.2.2; omega)
    · intro a hNA hNAL hNDL
      rw [hsc7, mem_writeU64_outside_pure c6 _ a 0 (by have := hABuf.2; omega) hNAL,
          hsc6, mem_writeU64_outside_pure c2 _ a sum (by have := hDBuf.2; omega) hNDL,
          hsc2, mem_writeU32_of_not_inSpan_base hAD.2.2 (off := 0) (by omega) hNA,
          hZ.2.2.2.1 a (fun ⟨h1, h2⟩ => hNA ⟨by omega, by omega⟩)]
  by_cases hP : (magic == MAGIC_PORTFOLIO) = true
  · replace ka10 := ops12_ite_true hP ka10
    have hMagP : s.readU32 (AccountView.dataPtr acc) = MAGIC_PORTFOLIO := by rw [← hMagEq]; exact beq_iff_eq.mp hP
    obtain ⟨_, b1, hb1, kb1⟩ := bind_ok_elim ka10; have ⟨hDlenB, hsb1⟩ := require_ok_elim hb1; subst b1
    have hDlenGe : PflOff.size.toNat ≤ (s.readU64 (acc + ABI.accDataLenOffset)).toNat := by
      rw [← hdlen, beq_iff_eq.mp hDlenB]; exact Nat.le_refl _
    obtain ⟨_, b2, hb2, kb2⟩ := bind_ok_elim kb1; have ⟨hsb2, hOwnP⟩ := requireKeyEq_ok_pure hb2; subst b2
    obtain ⟨v1, b3, hb3, kb3⟩ := bind_ok_elim kb2; have ⟨hv1, hsb3⟩ := loadU64_ok_pure hb3; subst b3
    obtain ⟨v2, b4, hb4, kb4⟩ := bind_ok_elim kb3; have ⟨hv2, hsb4⟩ := loadU64_ok_pure hb4; subst b4
    obtain ⟨v3, b5, hb5, kb5⟩ := bind_ok_elim kb4; have ⟨hv3, hsb5⟩ := loadU8_ok_pure hb5; subst b5
    obtain ⟨_, b6, hb6, kb6⟩ := bind_ok_elim kb5; have ⟨_, hsb6⟩ := loadU64_ok_pure hb6; subst b6
    obtain ⟨_, b7, hb7, kb7⟩ := bind_ok_elim kb6; have ⟨_, hsb7⟩ := loadU64_ok_pure hb7; subst b7
    obtain ⟨_, b8, hb8, kb8⟩ := bind_ok_elim kb7; have ⟨hZ5, hsb8⟩ := require_ok_elim hb8; subst b8
    simp only [Bool.and_eq_true, beq_iff_eq] at hZ5
    exact ⟨acc, authority, destRaw, dest, ix, progId, PflOff.size, h0, ha3, hAuthSig, hAccOwn, hDlenGe,
      Or.inl ⟨hMagP, rfl, hOwnP, by rw [← hv1]; exact hZ5.1.1.1.1, by rw [← hv2]; exact hZ5.1.1.1.2, by change s.readU8 _ = 0; rw [← hv3]; exact hZ5.1.1.2⟩,
      hTail PflOff.size (by decide) (by decide) kb8⟩
  · replace ka10 := ops12_ite_false hP ka10
    by_cases hI : (magic == MAGIC_INSURANCE) = true
    · replace ka10 := ops12_ite_true hI ka10
      have hMagI : s.readU32 (AccountView.dataPtr acc) = MAGIC_INSURANCE := by rw [← hMagEq]; exact beq_iff_eq.mp hI
      obtain ⟨_, b1, hb1, kb1⟩ := bind_ok_elim ka10; have ⟨hDlenB, hsb1⟩ := require_ok_elim hb1; subst b1
      have hDlenGe : InsOff.size.toNat ≤ (s.readU64 (acc + ABI.accDataLenOffset)).toNat := by
        rw [← hdlen, beq_iff_eq.mp hDlenB]; exact Nat.le_refl _
      obtain ⟨_, b2, hb2, kb2⟩ := bind_ok_elim kb1; have ⟨hsb2, hOwnI⟩ := requireKeyEq_ok_pure hb2; subst b2
      obtain ⟨v1, b3, hb3, kb3⟩ := bind_ok_elim kb2; have ⟨hv1, hsb3⟩ := loadU64_ok_pure hb3; subst b3
      obtain ⟨_, b4, hb4, kb4⟩ := bind_ok_elim kb3; have ⟨hZ1, hsb4⟩ := require_ok_elim hb4; subst b4
      exact ⟨acc, authority, destRaw, dest, ix, progId, InsOff.size, h0, ha3, hAuthSig, hAccOwn, hDlenGe,
        Or.inr (Or.inl ⟨hMagI, rfl, hOwnI, by rw [← hv1]; exact beq_iff_eq.mp hZ1⟩),
        hTail InsOff.size (by decide) (by decide) kb4⟩
    · replace ka10 := ops12_ite_false hI ka10
      by_cases hM : (magic == MAGIC_MARKET) = true
      · replace ka10 := ops12_ite_true hM ka10
        have hMagM : s.readU32 (AccountView.dataPtr acc) = MAGIC_MARKET := by rw [← hMagEq]; exact beq_iff_eq.mp hM
        obtain ⟨_, b1, hb1, kb1⟩ := bind_ok_elim ka10; have ⟨hDlenB, hsb1⟩ := require_ok_elim hb1; subst b1
        have hDlenGe : MktOff.size.toNat ≤ (s.readU64 (acc + ABI.accDataLenOffset)).toNat := by
          rw [← hdlen, beq_iff_eq.mp hDlenB]; exact Nat.le_refl _
        obtain ⟨v1, b2, hb2, kb2⟩ := bind_ok_elim kb1; have ⟨hv1, hsb2⟩ := loadU8_ok_pure hb2; subst b2
        obtain ⟨_, b3, hb3, kb3⟩ := bind_ok_elim kb2; have ⟨hTmb, hsb3⟩ := require_ok_elim hb3; subst b3
        exact ⟨acc, authority, destRaw, dest, ix, progId, MktOff.size, h0, ha3, hAuthSig, hAccOwn, hDlenGe,
          Or.inr (Or.inr ⟨hMagM, rfl, by change s.readU8 _ = _; rw [← hv1]; exact beq_iff_eq.mp hTmb⟩),
          hTail MktOff.size (by decide) (by decide) kb3⟩
      · replace ka10 := ops12_ite_false hM ka10
        obtain ⟨_, _, hfail, _⟩ := bind_ok_elim ka10
        unfold SolanaM.fail at hfail; cases hfail

/-! ===========================================================================
    SECTION 3: OP 20 (`handleSweepSurplus`), OP 21 (`handleClaimReward`),
               OP 22 (`handleSetPortfolioMatcher`), & `op ≥ 24` FAILURE
    =========================================================================== -/

set_option maxHeartbeats 400000 in
/-- **Op 20 (`handleSweepSurplus`)**:
    `V, S, splBalance(vaultPda)` ALL decrease by exact `sweepAmt > 0`,
    preserving `C, I, R, F`, `DexMeta` (`magic, quoteMint, vaultPda, feeVault`),
    and EVERY byte `≥ ACC_MEM_LO` outside `{dex.S, dex.V, vaultPda.amt, feeVaultTok.amt}`! -/
theorem compiled_op20_sweepSurplus_spec {input : Ptr} {s s' : SvmState}
    (hSplLaw : SplTokenV1RuntimeLaw ACC_MEM_LO s.cpiHandler)
    (h : Program.handleSweepSurplus input s = .ok () s') :
    ∃ (dex caller mint vaultPda feeVaultTok tokProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr) (sweepAmt : UInt64),
      parseStrict6 input PErr.aliasedAccounts s = .ok (dex, caller, mint, vaultPda, feeVaultTok, tokProg, ix, progId) s ∧
      s.mem (caller + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.ownerPtr dex) = readPubkey s progId ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU32 (AccountView.dataPtr dex) = MAGIC_DEX ∧
      readPubkey s (AccountView.keyPtr tokProg) = splTokenProgId ∧
      readPubkey s (AccountView.keyPtr vaultPda) = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
      readPubkey s (AccountView.keyPtr feeVaultTok) = readPubkey s (AccountView.dataPtr dex + DexOff.feeVault) ∧
      readPubkey s (AccountView.keyPtr feeVaultTok) ≠ readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
      0 < sweepAmt.toNat ∧
      (ValidAccBuf dex DexOff.size → ValidAccBuf tokProg 0 → ValidAccBuf vaultPda 0 → ValidAccBuf feeVaultTok 0 →
       HdrDisj tokProg (AccountView.dataPtr dex) DexOff.size →
       HdrDisj vaultPda (AccountView.dataPtr dex) DexOff.size →
       HdrDisj feeVaultTok (AccountView.dataPtr dex) DexOff.size →
       SplTokAcc s vaultPda ∧ SplTokAcc s feeVaultTok) ∧
      (ValidAccBuf dex DexOff.size → ValidAccBuf vaultPda SPL_TOKEN_SIZE →
       ValidAccBuf feeVaultTok SPL_TOKEN_SIZE → ValidAccBuf tokProg 0 →
       spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE →
       spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr feeVaultTok) SPL_TOKEN_SIZE →
       spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr dex) DexOff.size →
       sweepAmt.toNat ≤ splBalance s vaultPda ∧
       sweepAmt.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat ∧
       sweepAmt.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus)).toNat ∧
       splBalance s' vaultPda = splBalance s vaultPda - sweepAmt.toNat ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat =
         (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat - sweepAmt.toNat ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus)).toNat =
         (s.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus)).toNat - sweepAmt.toNat ∧
       dexFiveSum s' (AccountView.dataPtr dex) = dexFiveSum s (AccountView.dataPtr dex) - sweepAmt.toNat ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)   = s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance) = s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)   = s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) ∧
       s'.readU32 (AccountView.dataPtr dex + DexOff.magic) = s.readU32 (AccountView.dataPtr dex + DexOff.magic) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.quoteMint) = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.vaultPda)  = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.feeVault)  = readPubkey s (AccountView.dataPtr dex + DexOff.feeVault) ∧
       splBalance s feeVaultTok ≤ splBalance s' feeVaultTok ∧
       (∀ dK vK, PdaSeedUniqueLaw dK vK s.cpiHandler →
         readPubkey s (AccountView.dataPtr vaultPda + SPL_TOKEN_OWNER_OFF) = vK →
         readPubkey s (AccountView.keyPtr dex) = dK) ∧
       (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
         ¬ inSpan (AccountView.dataPtr dex + DexOff.totalSurplus) 8 a →
         ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 a →
         ¬ inSpan (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF) 8 a →
         ¬ inSpan (AccountView.dataPtr feeVaultTok + SPL_TOKEN_AMOUNT_OFF) 8 a →
         s'.mem a = s.mem a)) := by
  unfold Program.handleSweepSurplus at h
  obtain ⟨⟨dex, caller, mint, vaultPda, feeVaultTok, tokProg, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim h
  have hs0 := parseStrict6_ok_pure h0; subst s0
  obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim k0; have ⟨_, hsa1⟩ := require_ok_elim ha1; subst a1
  obtain ⟨_, a2, ha2, ka2⟩ := bind_ok_elim ka1; have ⟨hsa2, hCalSig⟩ := requireSigner_ok_pure ha2; subst a2
  obtain ⟨_, a3, ha3, ka3⟩ := bind_ok_elim ka2; rw [requireWritable_ok_pure ha3] at ka3
  obtain ⟨_, a4, ha4, ka4⟩ := bind_ok_elim ka3; rw [requireWritable_ok_pure ha4] at ka4
  obtain ⟨_, a5, ha5, ka5⟩ := bind_ok_elim ka4; rw [requireWritable_ok_pure ha5] at ka5
  obtain ⟨_, a6, ha6, ka6⟩ := bind_ok_elim ka5
  have ⟨hsa6, hDexOwn, hDexLen, hDexMag⟩ := checkOwnedMagic_ok_pure ha6; subst a6
  obtain ⟨_, a7, ha7, ka7⟩ := bind_ok_elim ka6
  have ⟨hsa7, hTokId, _, hVaultKey⟩ := checkDexVaultAndMint_ok_pure ha7; subst a7
  obtain ⟨_, a8, ha8, ka8⟩ := bind_ok_elim ka7; have ⟨hsa8, hFvKey⟩ := requireKeyEq_ok_pure ha8; subst a8
  obtain ⟨_, a9, ha9, ka9⟩ := bind_ok_elim ka8; have ⟨hsa9, hFvNeVp⟩ := requireKeyNe_ok_pure ha9; subst a9
  obtain ⟨reqAmt, a10, ha10, ka10⟩ := bind_ok_elim ka9; have ⟨_, hsa10⟩ := loadU64_ok_pure ha10; subst a10
  obtain ⟨avail, a11, ha11, ka11⟩ := bind_ok_elim ka10; have ⟨_, hsa11⟩ := loadU64_ok_pure ha11; subst a11
  let sweepAmt := if reqAmt == 0 then avail else reqAmt
  obtain ⟨_, a12, ha12, ka12⟩ := bind_ok_elim ka11; have ⟨hSwB, hsa12⟩ := require_ok_elim ha12; subst a12
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hSwB
  have hSwPos : 0 < sweepAmt.toNat := UInt64.lt_iff_toNat_lt.mp hSwB.1
  obtain ⟨_, t1, ht1, kt1⟩ := bind_ok_elim ka12; have ⟨hleS, hst1⟩ := subU64At_ok_pure ht1
  obtain ⟨_, t2, ht2, kt2⟩ := bind_ok_elim kt1; have ⟨hleV, hst2⟩ := subU64At_ok_pure ht2
  obtain ⟨dec, t3, ht3, kt3⟩ := bind_ok_elim kt2; have ⟨_, hst3⟩ := loadU8_ok_pure ht3; subst t3
  obtain ⟨bump, t4, ht4, kt4⟩ := bind_ok_elim kt3; have ⟨_, hst4⟩ := loadU8_ok_pure ht4; subst t4
  obtain ⟨_, t5, ht5, kt5⟩ := bind_ok_elim kt4
  have ⟨hLogM, _, _, _⟩ := log64_ok_pure kt5
  refine ⟨dex, caller, mint, vaultPda, feeVaultTok, tokProg, ix, progId, sweepAmt,
    h0, hCalSig, hDexOwn, hDexLen, hDexMag, hTokId, hVaultKey, hFvKey, hFvNeVp, hSwPos,
    fun hDBuf hTp0 hVp0 hFv0 hTD hVD' hFD' => ?_,
    fun hDBuf hVBuf hFBuf hTpBuf hDV hDF hTpD => ?_⟩
  · have hDD := validAccBuf_dataPtr hDBuf
    have hT2Out : ∀ a : UInt64, ¬ inSpan (AccountView.dataPtr dex) DexOff.size a → t2.mem a = s.mem a := fun a hND => by
      rw [hst2, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.vaultBalance) (by decide) hND,
          hst1, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.totalSurplus) (by decide) hND]
    have hTokT2 : readPubkey t2 (AccountView.keyPtr tokProg) = splTokenProgId := by
      rw [← hTokId]; exact keyPtr_eq_of_hdr_eq hTp0 (fun a ha => hT2Out a (spansDisjoint_not_inSpan' hTD ha))
    have ⟨_, hVpT2, hFvT2, _, _, _, _, _⟩ :=
      hSplLaw.2 tokProg vaultPda mint feeVaultTok vaultPda sweepAmt dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump t2 t5 (by rw [hst2, hst1]; rfl) hTokT2 ht5
    exact ⟨splTokAcc_of_hdr_eq hVp0 (fun a ha => hT2Out a (spansDisjoint_not_inSpan' hVD' ha)) hVpT2,
           splTokAcc_of_hdr_eq hFv0 (fun a ha => hT2Out a (spansDisjoint_not_inSpan' hFD' ha)) hFvT2⟩
  have hDD := validAccBuf_dataPtr hDBuf
  have hVD := validAccBuf_dataPtr hVBuf
  have hFD := validAccBuf_dataPtr hFBuf
  have hTpK := validAccBuf_keyPtr hTpBuf
  have h208 : DexOff.size.toNat = 208 := rfl; have h165 : SPL_TOKEN_SIZE.toNat = 165 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
  have hS192 : DexOff.totalSurplus.toNat = 192 := rfl; have hV160 : DexOff.vaultBalance.toNat = 160 := rfl
  have hT2Pre : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
      ¬ inSpan (AccountView.dataPtr dex + DexOff.totalSurplus) 8 a →
      ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 a → t2.mem a = s.mem a := by
    intro a _ hNS hNV
    have hs1 := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.totalSurplus (by omega)
    have hv1 := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.vaultBalance (by omega)
    rw [hst2, mem_writeU64_outside_pure t1 _ a _ (by omega) hNV,
        hst1, mem_writeU64_outside_pure s _ a _ (by omega) hNS]
  have hTokT2 : readPubkey t2 (AccountView.keyPtr tokProg) = splTokenProgId := by
    rw [← hTokId]
    apply readPubkey_eq_of_mem_span_pure t2 s _ (by have := hTpBuf.2; omega)
    intro a ha1 ha2
    have hInT : inSpan (AccountView.keyPtr tokProg) 32 a := ⟨by omega, by omega⟩
    exact hT2Pre a (by have := hTpBuf.1; omega)
      (fun hin => spansDisjoint_not_inSpan' hTpD hInT (inSpan_sub_offset hDD.2.2 (by decide) hin))
      (fun hin => spansDisjoint_not_inSpan' hTpD hInT (inSpan_sub_offset hDD.2.2 (by decide) hin))
  have hVpNeFv : vaultPda ≠ feeVaultTok := fun heq => hFvNeVp (by rw [← heq, hVaultKey])
  have ⟨hLeVp2, _, _, _, _, _, hNeSpl, _⟩ :=
    hSplLaw.2 tokProg vaultPda mint feeVaultTok vaultPda sweepAmt dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump t2 t5 (by rw [hst2, hst1]; rfl) hTokT2 ht5
  have ⟨hVpBal5, hFvBal5, hSplMem⟩ := hNeSpl hVpNeFv
  have hFvBal2Eq : splBalance t2 feeVaultTok = splBalance s feeVaultTok := by
    unfold splBalance; apply congrArg UInt64.toNat
    have hfa := u64_add_toNat_noWrap (AccountView.dataPtr feeVaultTok) SPL_TOKEN_AMOUNT_OFF (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)
    have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
    apply readU64_eq_of_mem_span_pure t2 s _ (by omega)
    intro a ha1 ha2
    have hInF : inSpan (AccountView.dataPtr feeVaultTok) SPL_TOKEN_SIZE a := ⟨by omega, by omega⟩
    exact hT2Pre a (by omega)
      (fun hin => spansDisjoint_not_inSpan' hDF.symm hInF (inSpan_sub_offset hDD.2.2 (by decide) hin))
      (fun hin => spansDisjoint_not_inSpan' hDF.symm hInF (inSpan_sub_offset hDD.2.2 (by decide) hin))
  have hFvGe : splBalance s feeVaultTok ≤ splBalance s' feeVaultTok := by
    have hEq5 : splBalance s' feeVaultTok = splBalance t5 feeVaultTok := by
      unfold splBalance; apply congrArg UInt64.toNat
      have hfa := u64_add_toNat_noWrap (AccountView.dataPtr feeVaultTok) SPL_TOKEN_AMOUNT_OFF (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)
      have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
      exact readU64_eq_of_mem_span_pure s' t5 _ (by omega) (fun _ _ _ => by rw [hLogM])
    rw [hEq5, hFvBal5, hFvBal2Eq]; exact Nat.le_add_right _ _
  have hPdaUniq : ∀ dK vK, PdaSeedUniqueLaw dK vK s.cpiHandler →
      readPubkey s (AccountView.dataPtr vaultPda + SPL_TOKEN_OWNER_OFF) = vK →
      readPubkey s (AccountView.keyPtr dex) = dK := by
    intro dK vK hPdaLaw hOwnV
    have hDk := validAccBuf_keyPtr hDBuf
    have hVoT2 : readPubkey t2 (AccountView.dataPtr vaultPda + SPL_TOKEN_OWNER_OFF) = vK := by
      rw [← hOwnV]
      have hva := u64_add_toNat_noWrap (AccountView.dataPtr vaultPda) SPL_TOKEN_OWNER_OFF (by have : SPL_TOKEN_OWNER_OFF.toNat = 32 := rfl; omega)
      have : SPL_TOKEN_OWNER_OFF.toNat = 32 := rfl
      apply readPubkey_eq_of_mem_span_pure t2 s _ (by omega)
      intro a ha1 ha2
      have hInV : inSpan (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE a := ⟨by omega, by omega⟩
      exact hT2Pre a (by omega)
        (fun hin => spansDisjoint_not_inSpan' hDV.symm hInV (inSpan_sub_offset hDD.2.2 (by decide) hin))
        (fun hin => spansDisjoint_not_inSpan' hDV.symm hInV (inSpan_sub_offset hDD.2.2 (by decide) hin))
    have hDkT2 : readPubkey t2 (AccountView.keyPtr dex) = readPubkey s (AccountView.keyPtr dex) := by
      apply readPubkey_eq_of_mem_span_pure t2 s _ (by have := hDBuf.2; omega)
      intro a ha1 ha2
      exact hT2Pre a (by have := hDBuf.1; omega)
        (fun hin => by have hSub := inSpan_sub_offset hDD.2.2 (by decide) hin; unfold inSpan at hSub; omega)
        (fun hin => by have hSub := inSpan_sub_offset hDD.2.2 (by decide) hin; unfold inSpan at hSub; omega)
    rw [← hDkT2]
    exact hPdaLaw tokProg vaultPda mint feeVaultTok vaultPda sweepAmt dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump t2 t5 (by rw [hst2, hst1]; rfl) hTokT2 ht5 hVoT2
  have hVpBal2Eq : splBalance t2 vaultPda = splBalance s vaultPda := by
    unfold splBalance; apply congrArg UInt64.toNat
    have hva := u64_add_toNat_noWrap (AccountView.dataPtr vaultPda) SPL_TOKEN_AMOUNT_OFF (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)
    have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
    apply readU64_eq_of_mem_span_pure t2 s _ (by omega)
    intro a ha1 ha2
    have hInV : inSpan (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE a := ⟨by omega, by omega⟩
    exact hT2Pre a (by omega)
      (fun hin => spansDisjoint_not_inSpan' hDV.symm hInV (inSpan_sub_offset hDD.2.2 (by decide) hin))
      (fun hin => spansDisjoint_not_inSpan' hDV.symm hInV (inSpan_sub_offset hDD.2.2 (by decide) hin))
  have hFrame : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
      ¬ inSpan (AccountView.dataPtr dex + DexOff.totalSurplus) 8 a →
      ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 a →
      ¬ inSpan (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF) 8 a →
      ¬ inSpan (AccountView.dataPtr feeVaultTok + SPL_TOKEN_AMOUNT_OFF) 8 a →
      s'.mem a = s.mem a := fun a haLo hNS hNV hNVA hNFA => by
    rw [hLogM, hSplMem a haLo hNVA hNFA, hT2Pre a haLo hNS hNV]
  have hT5D : memEqRange s'.mem t2.mem (AccountView.dataPtr dex) DexOff.size := fun a ha => by
    unfold inSpan at ha; rw [hLogM]
    exact hSplMem a (by omega)
      (fun hin => spansDisjoint_not_inSpan' hDV ha (inSpan_sub_offset hVD.2.2 (by decide) hin))
      (fun hin => spansDisjoint_not_inSpan' hDF ha (inSpan_sub_offset hFD.2.2 (by decide) hin))
  have hV1Eq : t1.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) = s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) := by
    rw [hst1]
    exact readU64_writeU64_sameAcc_disj s (AccountView.dataPtr dex) DexOff.totalSurplus DexOff.vaultBalance _ DexOff.size hDD.2.2 (by decide) (by decide) (by decide)
  have hVEq : (s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat =
      (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat - sweepAmt.toNat := by
    rw [readU64_eq_of_memEqRange s' t2 rfl rfl (off := DexOff.vaultBalance) hT5D hDD.2.2 (by decide),
        hst2, readU64_writeU64_same_pure, u64_sub_toNat_noWrap' _ _ hleV, hV1Eq]
  have hSEq : (s'.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus)).toNat =
      (s.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus)).toNat - sweepAmt.toNat := by
    rw [readU64_eq_of_memEqRange s' t2 rfl rfl (off := DexOff.totalSurplus) hT5D hDD.2.2 (by decide),
        hst2, readU64_writeU64_sameAcc_disj t1 (AccountView.dataPtr dex) DexOff.vaultBalance DexOff.totalSurplus _ DexOff.size hDD.2.2 (by decide) (by decide) (by decide),
        hst1, readU64_writeU64_same_pure, u64_sub_toNat_noWrap' _ _ hleS]
  have hSafeD64 : ∀ off : UInt64, off.toNat + 8 ≤ 208 →
      (off.toNat + 8 ≤ 160 ∨ (168 ≤ off.toNat ∧ off.toNat + 8 ≤ 192) ∨ 200 ≤ off.toNat) →
      s'.readU64 (AccountView.dataPtr dex + off) = s.readU64 (AccountView.dataPtr dex + off) := fun off hfit hd => by
    have hadd := u64_add_toNat_noWrap (AccountView.dataPtr dex) off (by omega)
    have hs1 := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.totalSurplus (by omega)
    have hv1 := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.vaultBalance (by omega)
    exact readU64_eq_of_mem_span_pure s' s _ (by omega) (fun a h1 h2 => by
      have hInD : inSpan (AccountView.dataPtr dex) DexOff.size a := inSpan_sub_offset (off := off) (len := 8) hDD.2.2 hfit ⟨h1, by rw [h8]; exact h2⟩
      exact hFrame a (by omega)
        (fun hin => by unfold inSpan at hin; rcases hd with h | h | h <;> omega)
        (fun hin => by unfold inSpan at hin; rcases hd with h | h | h <;> omega)
        (fun hin => spansDisjoint_not_inSpan' hDV hInD (inSpan_sub_offset hVD.2.2 (by decide) hin))
        (fun hin => spansDisjoint_not_inSpan' hDF hInD (inSpan_sub_offset hFD.2.2 (by decide) hin)))
  have hSafeDPk : ∀ off : UInt64, off.toNat + 32 ≤ 160 →
      readPubkey s' (AccountView.dataPtr dex + off) = readPubkey s (AccountView.dataPtr dex + off) := fun off hfit => by
    have hadd := u64_add_toNat_noWrap (AccountView.dataPtr dex) off (by omega)
    have hs1 := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.totalSurplus (by omega)
    have hv1 := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.vaultBalance (by omega)
    exact readPubkey_eq_of_mem_span_pure s' s _ (by omega) (fun a h1 h2 => by
      have hInD : inSpan (AccountView.dataPtr dex) DexOff.size a := ⟨by omega, by omega⟩
      exact hFrame a (by omega) (fun hin => by unfold inSpan at hin; omega) (fun hin => by unfold inSpan at hin; omega)
        (fun hin => spansDisjoint_not_inSpan' hDV hInD (inSpan_sub_offset hVD.2.2 (by decide) hin))
        (fun hin => spansDisjoint_not_inSpan' hDF hInD (inSpan_sub_offset hFD.2.2 (by decide) hin)))
  have hSplFin : splBalance s' vaultPda = splBalance s vaultPda - sweepAmt.toNat := by
    have hEq5 : splBalance s' vaultPda = splBalance t5 vaultPda := by
      unfold splBalance; apply congrArg UInt64.toNat
      have hva := u64_add_toNat_noWrap (AccountView.dataPtr vaultPda) SPL_TOKEN_AMOUNT_OFF (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)
      have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
      exact readU64_eq_of_mem_span_pure s' t5 _ (by omega) (fun a _ _ => by rw [hLogM])
    rw [hEq5, hVpBal5, hVpBal2Eq]
  have hC := hSafeD64 DexOff.totalCapital   (by decide) (by decide)
  have hI := hSafeD64 DexOff.totalInsurance (by decide) (by decide)
  have hR := hSafeD64 DexOff.totalResidual  (by decide) (by decide)
  have hF := hSafeD64 DexOff.totalRewards   (by decide) (by decide)
  refine ⟨by rw [← hVpBal2Eq]; exact hLeVp2, by rw [← hV1Eq]; exact hleV, hleS,
    hSplFin, hVEq, hSEq, by unfold dexFiveSum; rw [hC, hI, hR, hF, hSEq]; have hleS' : sweepAmt.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus)).toNat := hleS; omega, hC, hI, hR, hF, ?_,
    hSafeDPk DexOff.quoteMint (by decide), hSafeDPk DexOff.vaultPda (by decide), hSafeDPk DexOff.feeVault (by decide), hFvGe, hPdaUniq, hFrame⟩
  have h4 : (4 : UInt64).toNat = 4 := rfl
  exact readU32_eq_of_memEqRange s' s rfl rfl (base := AccountView.dataPtr dex) (sz := 4) (fun a ha => by
    unfold inSpan at ha
    have hInD : inSpan (AccountView.dataPtr dex) DexOff.size a := ⟨by omega, by omega⟩
    have hs1 := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.totalSurplus (by omega)
    have hv1 := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.vaultBalance (by omega)
    exact hFrame a (by omega) (fun hin => by unfold inSpan at hin; omega) (fun hin => by unfold inSpan at hin; omega)
      (fun hin => spansDisjoint_not_inSpan' hDV hInD (inSpan_sub_offset hVD.2.2 (by decide) hin))
      (fun hin => spansDisjoint_not_inSpan' hDF hInD (inSpan_sub_offset hFD.2.2 (by decide) hin)))
    (by omega) (by decide)

set_option maxHeartbeats 400000 in
/-- **Op 21 (`handleClaimReward`)**:
    `V, F, mkt.rewardAccrued, splBalance(vaultPda)` ALL decrease by exact `claimAmt > 0`,
    preserving `C, I, R, S`, `DexMeta`, `MktMetaEq`, `mktIns`, `mktRes`, `oiLong`, `oiShort`,
    and EVERY byte `≥ ACC_MEM_LO` outside `{mkt.rewardAccrued, dex.F, dex.V, vaultPda.amt, destTok.amt}`! -/
theorem compiled_op21_claimReward_spec {input : Ptr} {s s' : SvmState}
    (hSplLaw : SplTokenV1RuntimeLaw ACC_MEM_LO s.cpiHandler)
    (h : Program.handleClaimReward input s = .ok () s') :
    ∃ (dex mkt rewAuth mint vaultPda destTok tokProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr) (claimAmt : UInt64),
      parseStrict7 input PErr.aliasedAccounts s = .ok (dex, mkt, rewAuth, mint, vaultPda, destTok, tokProg, ix, progId) s ∧
      s.mem (rewAuth + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.ownerPtr dex) = readPubkey s progId ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU32 (AccountView.dataPtr dex) = MAGIC_DEX ∧
      readPubkey s (AccountView.ownerPtr mkt) = readPubkey s progId ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr mkt + MktOff.dex) ∧
      readPubkey s (AccountView.keyPtr tokProg) = splTokenProgId ∧
      readPubkey s (AccountView.keyPtr vaultPda) = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
      readPubkey s (AccountView.keyPtr destTok) ≠ readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
      readPubkey s (AccountView.keyPtr rewAuth) = readPubkey s (AccountView.dataPtr mkt + MktOff.rewardRecipient) ∧
      0 < claimAmt.toNat ∧
      (ValidAccBuf dex DexOff.size → ValidAccBuf mkt MktOff.size →
       ValidAccBuf tokProg 0 → ValidAccBuf vaultPda 0 → ValidAccBuf destTok 0 →
       HdrDisj tokProg (AccountView.dataPtr dex) DexOff.size →
       HdrDisj tokProg (AccountView.dataPtr mkt) MktOff.size →
       HdrDisj vaultPda (AccountView.dataPtr dex) DexOff.size →
       HdrDisj vaultPda (AccountView.dataPtr mkt) MktOff.size →
       HdrDisj destTok (AccountView.dataPtr dex) DexOff.size →
       HdrDisj destTok (AccountView.dataPtr mkt) MktOff.size →
       SplTokAcc s vaultPda ∧ SplTokAcc s destTok) ∧
      (ValidAccBuf dex DexOff.size → ValidAccBuf mkt MktOff.size →
       ValidAccBuf vaultPda SPL_TOKEN_SIZE → ValidAccBuf destTok SPL_TOKEN_SIZE → ValidAccBuf tokProg 0 →
       spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr mkt) MktOff.size →
       spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE →
       spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr destTok) SPL_TOKEN_SIZE →
       spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE →
       spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr destTok) SPL_TOKEN_SIZE →
       spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr dex) DexOff.size →
       spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr mkt) MktOff.size →
       claimAmt.toNat ≤ splBalance s vaultPda ∧
       claimAmt.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat ∧
       claimAmt.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat ∧
       claimAmt.toNat ≤ mktRew s (AccountView.dataPtr mkt) ∧
       splBalance s' vaultPda = splBalance s vaultPda - claimAmt.toNat ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat =
         (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat - claimAmt.toNat ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat =
         (s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat - claimAmt.toNat ∧
       mktRew s' (AccountView.dataPtr mkt) = mktRew s (AccountView.dataPtr mkt) - claimAmt.toNat ∧
       dexFiveSum s' (AccountView.dataPtr dex) = dexFiveSum s (AccountView.dataPtr dex) - claimAmt.toNat ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)   = s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance) = s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus)   = s.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus) ∧
       s'.readU32 (AccountView.dataPtr dex + DexOff.magic) = s.readU32 (AccountView.dataPtr dex + DexOff.magic) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.quoteMint) = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.vaultPda)  = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.feeVault)  = readPubkey s (AccountView.dataPtr dex + DexOff.feeVault) ∧
       MktMetaEq (AccountView.dataPtr mkt) s s' ∧
       mktIns s' (AccountView.dataPtr mkt) = mktIns s (AccountView.dataPtr mkt) ∧
       mktRes s' (AccountView.dataPtr mkt) = mktRes s (AccountView.dataPtr mkt) ∧
       s'.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) = s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) ∧
       s'.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) = s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) ∧
       splBalance s destTok ≤ splBalance s' destTok ∧
       (spansDisjoint (AccountView.keyPtr dex) 32 (AccountView.dataPtr mkt) MktOff.size →
        ∀ dK vK, PdaSeedUniqueLaw dK vK s.cpiHandler →
          readPubkey s (AccountView.dataPtr vaultPda + SPL_TOKEN_OWNER_OFF) = vK →
          readPubkey s (AccountView.keyPtr dex) = dK) ∧
       (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
         ¬ inSpan (AccountView.dataPtr mkt + MktOff.rewardAccrued) 8 a →
         ¬ inSpan (AccountView.dataPtr dex + DexOff.totalRewards) 8 a →
         ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 a →
         ¬ inSpan (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF) 8 a →
         ¬ inSpan (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF) 8 a →
         s'.mem a = s.mem a)) := by
  unfold Program.handleClaimReward at h
  obtain ⟨⟨dex, mkt, rewAuth, mint, vaultPda, destTok, tokProg, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim h
  have hs0 := parseStrict7_ok_pure h0; subst s0
  obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim k0; have ⟨_, hsa1⟩ := require_ok_elim ha1; subst a1
  obtain ⟨_, a2, ha2, ka2⟩ := bind_ok_elim ka1; have ⟨hsa2, hRewSig⟩ := requireSigner_ok_pure ha2; subst a2
  obtain ⟨_, a3, ha3, ka3⟩ := bind_ok_elim ka2; rw [requireWritable_ok_pure ha3] at ka3
  obtain ⟨_, a4, ha4, ka4⟩ := bind_ok_elim ka3; rw [requireWritable_ok_pure ha4] at ka4
  obtain ⟨_, a5, ha5, ka5⟩ := bind_ok_elim ka4; rw [requireWritable_ok_pure ha5] at ka5
  obtain ⟨_, a6, ha6, ka6⟩ := bind_ok_elim ka5; rw [requireWritable_ok_pure ha6] at ka6
  obtain ⟨_, a7, ha7, ka7⟩ := bind_ok_elim ka6
  have ⟨hsa7, hDexOwn, hDexLen, hDexMag⟩ := checkOwnedMagic_ok_pure ha7; subst a7
  obtain ⟨_, a8, ha8, ka8⟩ := bind_ok_elim ka7
  have ⟨hsa8, hMktOwn, hMktLen, hMktMag⟩ := checkOwnedMagic_ok_pure ha8; subst a8
  obtain ⟨_, a9, ha9, ka9⟩ := bind_ok_elim ka8; have ⟨hsa9, hMktDex⟩ := requireKeyEq_ok_pure ha9; subst a9
  obtain ⟨_, a10, ha10, ka10⟩ := bind_ok_elim ka9
  have ⟨hsa10, hTokId, _, hVaultKey⟩ := checkDexVaultAndMint_ok_pure ha10; subst a10
  obtain ⟨_, a11, ha11, ka11⟩ := bind_ok_elim ka10; have ⟨hsa11, hDtNeVp⟩ := requireKeyNe_ok_pure ha11; subst a11
  obtain ⟨_, a12, ha12, ka12⟩ := bind_ok_elim ka11; rw [pubkeyIsZero_ok_pure ha12] at ka12
  obtain ⟨_, a13, ha13, ka13⟩ := bind_ok_elim ka12; have ⟨_, hsa13⟩ := require_ok_elim ha13; subst a13
  obtain ⟨_, a14, ha14, ka14⟩ := bind_ok_elim ka13; have ⟨hsa14, hRewKey⟩ := requireKeyEq_ok_pure ha14; subst a14
  obtain ⟨reqAmt, a15, ha15, ka15⟩ := bind_ok_elim ka14; have ⟨_, hsa15⟩ := loadU64_ok_pure ha15; subst a15
  obtain ⟨avail, a16, ha16, ka16⟩ := bind_ok_elim ka15; have ⟨_, hsa16⟩ := loadU64_ok_pure ha16; subst a16
  let claimAmt := if reqAmt == 0 then avail else reqAmt
  obtain ⟨_, a17, ha17, ka17⟩ := bind_ok_elim ka16; have ⟨hClB, hsa17⟩ := require_ok_elim ha17; subst a17
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hClB
  have hClPos : 0 < claimAmt.toNat := UInt64.lt_iff_toNat_lt.mp hClB.1
  obtain ⟨_, t1, ht1, kt1⟩ := bind_ok_elim ka17; have ⟨hleM, hst1⟩ := subU64At_ok_pure ht1
  obtain ⟨_, t2, ht2, kt2⟩ := bind_ok_elim kt1; have ⟨hleF, hst2⟩ := subU64At_ok_pure ht2
  obtain ⟨_, t3, ht3, kt3⟩ := bind_ok_elim kt2; have ⟨hleV, hst3⟩ := subU64At_ok_pure ht3
  obtain ⟨dec, t4, ht4, kt4⟩ := bind_ok_elim kt3; have ⟨_, hst4⟩ := loadU8_ok_pure ht4; subst t4
  obtain ⟨bump, t5, ht5, kt5⟩ := bind_ok_elim kt4; have ⟨_, hst5⟩ := loadU8_ok_pure ht5; subst t5
  obtain ⟨_, t6, ht6, kt6⟩ := bind_ok_elim kt5
  obtain ⟨_, t7, ht7, kt7⟩ := bind_ok_elim kt6; have ⟨_, hst7⟩ := loadU64_ok_pure ht7; subst t7
  have ⟨hLogM, _, _, _⟩ := log64_ok_pure kt7
  refine ⟨dex, mkt, rewAuth, mint, vaultPda, destTok, tokProg, ix, progId, claimAmt,
    h0, hRewSig, hDexOwn, hDexLen, hDexMag, hMktOwn, hMktLen, hMktMag, hMktDex, hTokId, hVaultKey, hDtNeVp, hRewKey, hClPos,
    fun hDBuf hMBuf hTp0 hVp0 hDt0 hTD hTM hVD' hVM' hDtD' hDtM' => ?_,
    fun hDBuf hMBuf hVBuf hDtBuf hTpBuf hDM hDV hDDt hMV hMDt hTpD hTpM => ?_⟩
  · have hDD := validAccBuf_dataPtr hDBuf; have hMD := validAccBuf_dataPtr hMBuf
    have hT3Out : ∀ a : UInt64, ¬ inSpan (AccountView.dataPtr dex) DexOff.size a → ¬ inSpan (AccountView.dataPtr mkt) MktOff.size a → t3.mem a = s.mem a := fun a hND hNM => by
      rw [hst3, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.vaultBalance) (by decide) hND,
          hst2, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.totalRewards) (by decide) hND,
          hst1, mem_writeU64_of_not_inSpan_base hMD.2.2 (off := MktOff.rewardAccrued) (by decide) hNM]
    have hTokT3 : readPubkey t3 (AccountView.keyPtr tokProg) = splTokenProgId := by
      rw [← hTokId]; exact keyPtr_eq_of_hdr_eq hTp0 (fun a ha => hT3Out a (spansDisjoint_not_inSpan' hTD ha) (spansDisjoint_not_inSpan' hTM ha))
    have ⟨_, hVpT3, hDtT3, _, _, _, _, _⟩ :=
      hSplLaw.2 tokProg vaultPda mint destTok vaultPda claimAmt dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump t3 t6 (by rw [hst3, hst2, hst1]; rfl) hTokT3 ht6
    exact ⟨splTokAcc_of_hdr_eq hVp0 (fun a ha => hT3Out a (spansDisjoint_not_inSpan' hVD' ha) (spansDisjoint_not_inSpan' hVM' ha)) hVpT3,
           splTokAcc_of_hdr_eq hDt0 (fun a ha => hT3Out a (spansDisjoint_not_inSpan' hDtD' ha) (spansDisjoint_not_inSpan' hDtM' ha)) hDtT3⟩
  have hDD := validAccBuf_dataPtr hDBuf; have hMD := validAccBuf_dataPtr hMBuf
  have hVD := validAccBuf_dataPtr hVBuf; have hDtD := validAccBuf_dataPtr hDtBuf
  have hTpK := validAccBuf_keyPtr hTpBuf
  have h208 : DexOff.size.toNat = 208 := rfl; have h416 : MktOff.size.toNat = 416 := rfl
  have h165 : SPL_TOKEN_SIZE.toNat = 165 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
  have hF200 : DexOff.totalRewards.toNat = 200 := rfl; have hV160 : DexOff.vaultBalance.toNat = 160 := rfl
  have hMR360 : MktOff.rewardAccrued.toNat = 360 := rfl
  have hT3Pre : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
      ¬ inSpan (AccountView.dataPtr mkt + MktOff.rewardAccrued) 8 a →
      ¬ inSpan (AccountView.dataPtr dex + DexOff.totalRewards) 8 a →
      ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 a → t3.mem a = s.mem a := by
    intro a _ hNM hNF hNV
    have hm1 := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.rewardAccrued (by omega)
    have hf1 := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.totalRewards (by omega)
    have hv1 := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.vaultBalance (by omega)
    rw [hst3, mem_writeU64_outside_pure t2 _ a _ (by omega) hNV,
        hst2, mem_writeU64_outside_pure t1 _ a _ (by omega) hNF,
        hst1, mem_writeU64_outside_pure s _ a _ (by omega) hNM]
  have hTokT3 : readPubkey t3 (AccountView.keyPtr tokProg) = splTokenProgId := by
    rw [← hTokId]
    apply readPubkey_eq_of_mem_span_pure t3 s _ (by have := hTpBuf.2; omega)
    intro a ha1 ha2
    have hInT : inSpan (AccountView.keyPtr tokProg) 32 a := ⟨by omega, by omega⟩
    exact hT3Pre a (by have := hTpBuf.1; omega)
      (fun hin => spansDisjoint_not_inSpan' hTpM hInT (inSpan_sub_offset hMD.2.2 (by decide) hin))
      (fun hin => spansDisjoint_not_inSpan' hTpD hInT (inSpan_sub_offset hDD.2.2 (by decide) hin))
      (fun hin => spansDisjoint_not_inSpan' hTpD hInT (inSpan_sub_offset hDD.2.2 (by decide) hin))
  have hVpNeDt : vaultPda ≠ destTok := fun heq => hDtNeVp (by rw [← heq, hVaultKey])
  have ⟨hLeVp3, _, _, _, _, _, hNeSpl, _⟩ :=
    hSplLaw.2 tokProg vaultPda mint destTok vaultPda claimAmt dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump t3 t6 (by rw [hst3, hst2, hst1]; rfl) hTokT3 ht6
  have ⟨hVpBal6, hDtBal6, hSplMem⟩ := hNeSpl hVpNeDt
  have hDtBal3Eq : splBalance t3 destTok = splBalance s destTok := by
    unfold splBalance; apply congrArg UInt64.toNat
    have hda := u64_add_toNat_noWrap (AccountView.dataPtr destTok) SPL_TOKEN_AMOUNT_OFF (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)
    have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
    apply readU64_eq_of_mem_span_pure t3 s _ (by omega)
    intro a ha1 ha2
    have hInDt : inSpan (AccountView.dataPtr destTok) SPL_TOKEN_SIZE a := ⟨by omega, by omega⟩
    exact hT3Pre a (by omega)
      (fun hin => spansDisjoint_not_inSpan' hMDt.symm hInDt (inSpan_sub_offset hMD.2.2 (by decide) hin))
      (fun hin => spansDisjoint_not_inSpan' hDDt.symm hInDt (inSpan_sub_offset hDD.2.2 (by decide) hin))
      (fun hin => spansDisjoint_not_inSpan' hDDt.symm hInDt (inSpan_sub_offset hDD.2.2 (by decide) hin))
  have hDtGe : splBalance s destTok ≤ splBalance s' destTok := by
    have hEq6 : splBalance s' destTok = splBalance t6 destTok := by
      unfold splBalance; apply congrArg UInt64.toNat
      have hda := u64_add_toNat_noWrap (AccountView.dataPtr destTok) SPL_TOKEN_AMOUNT_OFF (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)
      have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
      exact readU64_eq_of_mem_span_pure s' t6 _ (by omega) (fun _ _ _ => by rw [hLogM])
    rw [hEq6, hDtBal6, hDtBal3Eq]; exact Nat.le_add_right _ _
  have hPdaUniq : spansDisjoint (AccountView.keyPtr dex) 32 (AccountView.dataPtr mkt) MktOff.size →
      ∀ dK vK, PdaSeedUniqueLaw dK vK s.cpiHandler →
        readPubkey s (AccountView.dataPtr vaultPda + SPL_TOKEN_OWNER_OFF) = vK →
        readPubkey s (AccountView.keyPtr dex) = dK := by
    intro hDisjDkM dK vK hPdaLaw hOwnV
    have hDk := validAccBuf_keyPtr hDBuf
    have hVoT3 : readPubkey t3 (AccountView.dataPtr vaultPda + SPL_TOKEN_OWNER_OFF) = vK := by
      rw [← hOwnV]
      have hva := u64_add_toNat_noWrap (AccountView.dataPtr vaultPda) SPL_TOKEN_OWNER_OFF (by have : SPL_TOKEN_OWNER_OFF.toNat = 32 := rfl; omega)
      have : SPL_TOKEN_OWNER_OFF.toNat = 32 := rfl
      apply readPubkey_eq_of_mem_span_pure t3 s _ (by omega)
      intro a ha1 ha2
      have hInV : inSpan (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE a := ⟨by omega, by omega⟩
      exact hT3Pre a (by omega)
        (fun hin => spansDisjoint_not_inSpan' hMV.symm hInV (inSpan_sub_offset hMD.2.2 (by decide) hin))
        (fun hin => spansDisjoint_not_inSpan' hDV.symm hInV (inSpan_sub_offset hDD.2.2 (by decide) hin))
        (fun hin => spansDisjoint_not_inSpan' hDV.symm hInV (inSpan_sub_offset hDD.2.2 (by decide) hin))
    have hDkT3 : readPubkey t3 (AccountView.keyPtr dex) = readPubkey s (AccountView.keyPtr dex) := by
      apply readPubkey_eq_of_mem_span_pure t3 s _ (by have := hDBuf.2; omega)
      intro a ha1 ha2
      have hInDk : inSpan (AccountView.keyPtr dex) 32 a := ⟨by omega, by omega⟩
      exact hT3Pre a (by have := hDBuf.1; omega)
        (fun hin => spansDisjoint_not_inSpan' hDisjDkM hInDk (inSpan_sub_offset hMD.2.2 (by decide) hin))
        (fun hin => by have hSub := inSpan_sub_offset hDD.2.2 (by decide) hin; unfold inSpan at hSub; omega)
        (fun hin => by have hSub := inSpan_sub_offset hDD.2.2 (by decide) hin; unfold inSpan at hSub; omega)
    rw [← hDkT3]
    exact hPdaLaw tokProg vaultPda mint destTok vaultPda claimAmt dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump t3 t6 (by rw [hst3, hst2, hst1]; rfl) hTokT3 ht6 hVoT3
  have hVpBal3Eq : splBalance t3 vaultPda = splBalance s vaultPda := by
    unfold splBalance; apply congrArg UInt64.toNat
    have hva := u64_add_toNat_noWrap (AccountView.dataPtr vaultPda) SPL_TOKEN_AMOUNT_OFF (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)
    have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
    apply readU64_eq_of_mem_span_pure t3 s _ (by omega)
    intro a ha1 ha2
    have hInV : inSpan (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE a := ⟨by omega, by omega⟩
    exact hT3Pre a (by omega)
      (fun hin => spansDisjoint_not_inSpan' hMV.symm hInV (inSpan_sub_offset hMD.2.2 (by decide) hin))
      (fun hin => spansDisjoint_not_inSpan' hDV.symm hInV (inSpan_sub_offset hDD.2.2 (by decide) hin))
      (fun hin => spansDisjoint_not_inSpan' hDV.symm hInV (inSpan_sub_offset hDD.2.2 (by decide) hin))
  have hFrame : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
      ¬ inSpan (AccountView.dataPtr mkt + MktOff.rewardAccrued) 8 a →
      ¬ inSpan (AccountView.dataPtr dex + DexOff.totalRewards) 8 a →
      ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 a →
      ¬ inSpan (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF) 8 a →
      ¬ inSpan (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF) 8 a →
      s'.mem a = s.mem a := fun a haLo hNM hNF hNV hNVA hNDt => by
    rw [hLogM, hSplMem a haLo hNVA hNDt, hT3Pre a haLo hNM hNF hNV]
  have hT6D : memEqRange s'.mem t3.mem (AccountView.dataPtr dex) DexOff.size := fun a ha => by
    unfold inSpan at ha; rw [hLogM]
    exact hSplMem a (by omega)
      (fun hin => spansDisjoint_not_inSpan' hDV ha (inSpan_sub_offset hVD.2.2 (by decide) hin))
      (fun hin => spansDisjoint_not_inSpan' hDDt ha (inSpan_sub_offset hDtD.2.2 (by decide) hin))
  have hT6M : memEqRange s'.mem t3.mem (AccountView.dataPtr mkt) MktOff.size := fun a ha => by
    unfold inSpan at ha; rw [hLogM]
    exact hSplMem a (by omega)
      (fun hin => spansDisjoint_not_inSpan' hMV ha (inSpan_sub_offset hVD.2.2 (by decide) hin))
      (fun hin => spansDisjoint_not_inSpan' hMDt ha (inSpan_sub_offset hDtD.2.2 (by decide) hin))
  have hF1Eq : t1.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) = s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) := by
    have hf1 := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.totalRewards (by omega)
    exact readU64_eq_of_mem_span_pure t1 s _ (by omega) (fun a h1 h2 => by
      rw [hst1]; exact mem_writeU64_of_not_inSpan_base hMD.2.2 (off := MktOff.rewardAccrued) (by decide)
        (spansDisjoint_not_inSpan' hDM (inSpan_sub_offset (off := DexOff.totalRewards) (len := 8) hDD.2.2 (by decide) ⟨h1, by rw [h8]; exact h2⟩)))
  have hV2Eq : t2.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) = s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) := by
    rw [hst2, readU64_writeU64_sameAcc_disj t1 (AccountView.dataPtr dex) DexOff.totalRewards DexOff.vaultBalance _ DexOff.size hDD.2.2 (by decide) (by decide) (by decide)]
    have hv1 := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.vaultBalance (by omega)
    exact readU64_eq_of_mem_span_pure t1 s _ (by omega) (fun a h1 h2 => by
      rw [hst1]; exact mem_writeU64_of_not_inSpan_base hMD.2.2 (off := MktOff.rewardAccrued) (by decide)
        (spansDisjoint_not_inSpan' hDM (inSpan_sub_offset (off := DexOff.vaultBalance) (len := 8) hDD.2.2 (by decide) ⟨h1, by rw [h8]; exact h2⟩)))
  have hVEq : (s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat =
      (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat - claimAmt.toNat := by
    rw [readU64_eq_of_memEqRange s' t3 rfl rfl (off := DexOff.vaultBalance) hT6D hDD.2.2 (by decide),
        hst3, readU64_writeU64_same_pure, u64_sub_toNat_noWrap' _ _ hleV, hV2Eq]
  have hFEq : (s'.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat =
      (s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat - claimAmt.toNat := by
    rw [readU64_eq_of_memEqRange s' t3 rfl rfl (off := DexOff.totalRewards) hT6D hDD.2.2 (by decide),
        hst3, readU64_writeU64_sameAcc_disj t2 (AccountView.dataPtr dex) DexOff.vaultBalance DexOff.totalRewards _ DexOff.size hDD.2.2 (by decide) (by decide) (by decide),
        hst2, readU64_writeU64_same_pure, u64_sub_toNat_noWrap' _ _ hleF, hF1Eq]
  have hMRewEq : mktRew s' (AccountView.dataPtr mkt) = mktRew s (AccountView.dataPtr mkt) - claimAmt.toNat := by
    unfold mktRew
    have hEq1 : t3.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued) = t1.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued) := by
      have hm1 := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.rewardAccrued (by omega)
      exact readU64_eq_of_mem_span_pure t3 t1 _ (by omega) (fun a h1 h2 => by
        have hOutD := spansDisjoint_not_inSpan' hDM.symm (inSpan_sub_offset (off := MktOff.rewardAccrued) (len := 8) hMD.2.2 (by decide) ⟨h1, by rw [h8]; exact h2⟩)
        rw [hst3, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.vaultBalance) (by decide) hOutD,
            hst2, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.totalRewards) (by decide) hOutD])
    rw [readU64_eq_of_memEqRange s' t3 rfl rfl (off := MktOff.rewardAccrued) hT6M hMD.2.2 (by decide),
        hEq1, hst1, readU64_writeU64_same_pure, u64_sub_toNat_noWrap' _ _ hleM]
  have hSafeD64 : ∀ off : UInt64, off.toNat + 8 ≤ 208 →
      (off.toNat + 8 ≤ 160 ∨ (168 ≤ off.toNat ∧ off.toNat + 8 ≤ 200)) →
      s'.readU64 (AccountView.dataPtr dex + off) = s.readU64 (AccountView.dataPtr dex + off) := fun off hfit hd => by
    have hadd := u64_add_toNat_noWrap (AccountView.dataPtr dex) off (by omega)
    have hf1 := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.totalRewards (by omega)
    have hv1 := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.vaultBalance (by omega)
    exact readU64_eq_of_mem_span_pure s' s _ (by omega) (fun a h1 h2 => by
      have hInD : inSpan (AccountView.dataPtr dex) DexOff.size a := inSpan_sub_offset (off := off) (len := 8) hDD.2.2 hfit ⟨h1, by rw [h8]; exact h2⟩
      exact hFrame a (by omega)
        (fun hin => spansDisjoint_not_inSpan' hDM hInD (inSpan_sub_offset hMD.2.2 (by decide) hin))
        (fun hin => by unfold inSpan at hin; rcases hd with h | h <;> omega)
        (fun hin => by unfold inSpan at hin; rcases hd with h | h <;> omega)
        (fun hin => spansDisjoint_not_inSpan' hDV hInD (inSpan_sub_offset hVD.2.2 (by decide) hin))
        (fun hin => spansDisjoint_not_inSpan' hDDt hInD (inSpan_sub_offset hDtD.2.2 (by decide) hin)))
  have hSafeDPk : ∀ off : UInt64, off.toNat + 32 ≤ 160 →
      readPubkey s' (AccountView.dataPtr dex + off) = readPubkey s (AccountView.dataPtr dex + off) := fun off hfit => by
    have hadd := u64_add_toNat_noWrap (AccountView.dataPtr dex) off (by omega)
    have hf1 := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.totalRewards (by omega)
    have hv1 := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.vaultBalance (by omega)
    exact readPubkey_eq_of_mem_span_pure s' s _ (by omega) (fun a h1 h2 => by
      have hInD : inSpan (AccountView.dataPtr dex) DexOff.size a := ⟨by omega, by omega⟩
      exact hFrame a (by omega)
        (fun hin => spansDisjoint_not_inSpan' hDM hInD (inSpan_sub_offset hMD.2.2 (by decide) hin))
        (fun hin => by unfold inSpan at hin; omega) (fun hin => by unfold inSpan at hin; omega)
        (fun hin => spansDisjoint_not_inSpan' hDV hInD (inSpan_sub_offset hVD.2.2 (by decide) hin))
        (fun hin => spansDisjoint_not_inSpan' hDDt hInD (inSpan_sub_offset hDtD.2.2 (by decide) hin)))
  have hSafeMLo : memEqRange s'.mem s.mem (AccountView.dataPtr mkt) 360 := fun a ha => by
    have h360 : (360 : UInt64).toNat = 360 := rfl; unfold inSpan at ha
    have hInM : inSpan (AccountView.dataPtr mkt) MktOff.size a := ⟨by omega, by omega⟩
    have hm1 := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.rewardAccrued (by omega)
    exact hFrame a (by omega)
      (fun hin => by unfold inSpan at hin; omega)
      (fun hin => spansDisjoint_not_inSpan' hDM.symm hInM (inSpan_sub_offset hDD.2.2 (by decide) hin))
      (fun hin => spansDisjoint_not_inSpan' hDM.symm hInM (inSpan_sub_offset hDD.2.2 (by decide) hin))
      (fun hin => spansDisjoint_not_inSpan' hMV hInM (inSpan_sub_offset hVD.2.2 (by decide) hin))
      (fun hin => spansDisjoint_not_inSpan' hMDt hInM (inSpan_sub_offset hDtD.2.2 (by decide) hin))
  have h360 : (360 : UInt64).toNat = 360 := rfl
  have hSplFin : splBalance s' vaultPda = splBalance s vaultPda - claimAmt.toNat := by
    have hEq6 : splBalance s' vaultPda = splBalance t6 vaultPda := by
      unfold splBalance; apply congrArg UInt64.toNat
      have hva := u64_add_toNat_noWrap (AccountView.dataPtr vaultPda) SPL_TOKEN_AMOUNT_OFF (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)
      have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
      exact readU64_eq_of_mem_span_pure s' t6 _ (by omega) (fun a _ _ => by rw [hLogM])
    rw [hEq6, hVpBal6, hVpBal3Eq]
  have hC := hSafeD64 DexOff.totalCapital   (by decide) (by decide)
  have hI := hSafeD64 DexOff.totalInsurance (by decide) (by decide)
  have hR := hSafeD64 DexOff.totalResidual  (by decide) (by decide)
  have hS := hSafeD64 DexOff.totalSurplus   (by decide) (by decide)
  refine ⟨by rw [← hVpBal3Eq]; exact hLeVp3, by rw [← hV2Eq]; exact hleV, by rw [← hF1Eq]; exact hleF,
    hleM, hSplFin, hVEq, hFEq, hMRewEq, by unfold dexFiveSum; rw [hC, hI, hR, hS, hFEq]; have : claimAmt.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat := (by rw [← hF1Eq]; exact hleF); omega, hC, hI, hR, hS, ?_,
    hSafeDPk DexOff.quoteMint (by decide), hSafeDPk DexOff.vaultPda (by decide), hSafeDPk DexOff.feeVault (by decide),
    ⟨readU32_eq_of_memEqRange s' s rfl rfl (sz := 360) hSafeMLo (by omega) (by decide),
     hSafeMLo (AccountView.dataPtr mkt + MktOff.status) (by have : MktOff.status.toNat = 4 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.status (by omega); exact ⟨by omega, by omega⟩),
     readPubkey_eq_of_mem_span_pure s' s _ (by have : MktOff.dex.toNat = 16 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.dex (by omega); omega) (fun a h1 h2 => hSafeMLo a (by have : MktOff.dex.toNat = 16 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.dex (by omega); exact ⟨by omega, by omega⟩)),
     readU64_eq_of_memEqRange s' s rfl rfl (sz := 360) hSafeMLo (by omega) (by decide)⟩,
    congrArg UInt64.toNat (readU64_eq_of_memEqRange s' s rfl rfl (sz := 360) hSafeMLo (by omega) (by decide)),
    congrArg UInt64.toNat (readU64_eq_of_memEqRange s' s rfl rfl (sz := 360) hSafeMLo (by omega) (by decide)),
    readU64_eq_of_memEqRange s' s rfl rfl (sz := 360) hSafeMLo (by omega) (by decide),
    readU64_eq_of_memEqRange s' s rfl rfl (sz := 360) hSafeMLo (by omega) (by decide),
    hDtGe, hPdaUniq, hFrame⟩
  have h4 : (4 : UInt64).toNat = 4 := rfl
  exact readU32_eq_of_memEqRange s' s rfl rfl (base := AccountView.dataPtr dex) (sz := 4) (fun a ha => by
    unfold inSpan at ha
    have hInD : inSpan (AccountView.dataPtr dex) DexOff.size a := ⟨by omega, by omega⟩
    have hf1 := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.totalRewards (by omega)
    have hv1 := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.vaultBalance (by omega)
    exact hFrame a (by omega)
      (fun hin => spansDisjoint_not_inSpan' hDM hInD (inSpan_sub_offset hMD.2.2 (by decide) hin))
      (fun hin => by unfold inSpan at hin; omega) (fun hin => by unfold inSpan at hin; omega)
      (fun hin => spansDisjoint_not_inSpan' hDV hInD (inSpan_sub_offset hVD.2.2 (by decide) hin))
      (fun hin => spansDisjoint_not_inSpan' hDDt hInD (inSpan_sub_offset hDtD.2.2 (by decide) hin)))
    (by omega) (by decide)

/-- **Op 22 (`handleSetPortfolioMatcher`)**:
    Requires `owner` signer matching `pfl.owner`, mutates ONLY the 32-byte `pfl.matcherCtx` slot
    (`offset 112..144`), and preserves `PflMetaEq`, `pflCap`, and EVERY other byte in RAM! -/
theorem compiled_op22_setPortfolioMatcher_spec {input : Ptr} {s s' : SvmState}
    (h : Program.handleSetPortfolioMatcher input s = .ok () s') :
    ∃ (n : UInt64) (pfl owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pfl, ix, progId) s ∧
      2 ≤ n.toNat ∧
      AccountView.nextCursor pfl s = .ok owner s ∧
      s.mem (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.ownerPtr pfl) = readPubkey s progId ∧
      s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr pfl) = MAGIC_PORTFOLIO ∧
      readPubkey s (AccountView.keyPtr owner) = readPubkey s (AccountView.dataPtr pfl + PflOff.owner) ∧
      (ValidAccBuf pfl PflOff.size →
       PflMetaEq (AccountView.dataPtr pfl) s s' ∧
       pflCap s' (AccountView.dataPtr pfl) = pflCap s (AccountView.dataPtr pfl) ∧
       (∀ a : UInt64, ¬ inSpan (AccountView.dataPtr pfl + PflOff.matcherCtx) 32 a → s'.mem a = s.mem a)) := by
  unfold Program.handleSetPortfolioMatcher at h
  obtain ⟨⟨n, pfl, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim h; have hs0 := parseIxOnly_ok_pure h0; subst s0
  obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim k0; have ⟨hn2B, hsa1⟩ := require_ok_elim ha1; subst a1
  have hn2 : 2 ≤ n.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hn2B)
  obtain ⟨owner, a2, ha2, ka2⟩ := bind_ok_elim ka1; have hsa2 := nextCursor_ok_pure ha2; subst a2
  obtain ⟨_, a3, ha3, ka3⟩ := bind_ok_elim ka2; rw [requireNonDup_ok_pure ha3] at ka3
  obtain ⟨_, a4, ha4, ka4⟩ := bind_ok_elim ka3; rw [requireNonDup_ok_pure ha4] at ka4
  obtain ⟨_, a5, ha5, ka5⟩ := bind_ok_elim ka4; have ⟨hsa5, hOwnSig⟩ := requireSigner_ok_pure ha5; subst a5
  obtain ⟨_, a6, ha6, ka6⟩ := bind_ok_elim ka5; rw [requireWritable_ok_pure ha6] at ka6
  obtain ⟨_, a7, ha7, ka7⟩ := bind_ok_elim ka6
  have ⟨hsa7, hPflOwn, hPflLen, hPflMag⟩ := checkOwnedMagic_ok_pure ha7; subst a7
  obtain ⟨_, a8, ha8, ka8⟩ := bind_ok_elim ka7; have ⟨hsa8, hOwnKey⟩ := requireKeyEq_ok_pure ha8; subst a8
  refine ⟨n, pfl, owner, ix, progId, h0, hn2, ha2, hOwnSig, hPflOwn, hPflLen, hPflMag, hOwnKey, fun hPBuf => ?_⟩
  have hPD := validAccBuf_dataPtr hPBuf
  have h976 : PflOff.size.toNat = 976 := rfl; have h112 : PflOff.matcherCtx.toNat = 112 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
  have hMcAdd := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.matcherCtx (by omega)
  have hOut : ∀ a : UInt64, ¬ inSpan (AccountView.dataPtr pfl + PflOff.matcherCtx) 32 a → s'.mem a = s.mem a := by
    by_cases hn3 : n ≥ 3
    · replace ka8 := ops12_ite_true hn3 ka8
      obtain ⟨mc, b1, hb1, kb1⟩ := bind_ok_elim ka8; have hsb1 := nextCursor_ok_pure hb1; subst b1
      obtain ⟨_, b2, hb2, kb2⟩ := bind_ok_elim kb1; rw [requireNonDup_ok_pure hb2] at kb2
      have hPk := pubkeyCopy_frame_ok_pure (by omega) kb2
      exact fun a hOut => (hPk.2.2.2 a hOut).symm
    · replace ka8 := ops12_ite_false hn3 ka8
      obtain ⟨_, b1, hb1, kb1⟩ := bind_ok_elim ka8; have hsb1 := storeU64_ok_pure hb1
      obtain ⟨_, b2, hb2, kb2⟩ := bind_ok_elim kb1; have hsb2 := storeU64_ok_pure hb2
      obtain ⟨_, b3, hb3, kb3⟩ := bind_ok_elim kb2; have hsb3 := storeU64_ok_pure hb3
      have hsb4 := storeU64_ok_pure kb3
      intro a hNMc
      have h0' : (PflOff.matcherCtx + 0).toNat = 112 := by decide
      have h8' : (PflOff.matcherCtx + 8).toNat = 120 := by decide
      have h16' : (PflOff.matcherCtx + 16).toNat = 128 := by decide
      have h24' : (PflOff.matcherCtx + 24).toNat = 136 := by decide
      have ha0 := u64_add_toNat_noWrap (AccountView.dataPtr pfl) (PflOff.matcherCtx + 0) (by omega)
      have ha8 := u64_add_toNat_noWrap (AccountView.dataPtr pfl) (PflOff.matcherCtx + 8) (by omega)
      have ha16 := u64_add_toNat_noWrap (AccountView.dataPtr pfl) (PflOff.matcherCtx + 16) (by omega)
      have ha24 := u64_add_toNat_noWrap (AccountView.dataPtr pfl) (PflOff.matcherCtx + 24) (by omega)
      rw [hsb4, mem_writeU64_outside_pure b3 _ a 0 (by omega) (fun hin => hNMc (by unfold inSpan at *; exact ⟨by omega, by omega⟩)),
          hsb3, mem_writeU64_outside_pure b2 _ a 0 (by omega) (fun hin => hNMc (by unfold inSpan at *; exact ⟨by omega, by omega⟩)),
          hsb2, mem_writeU64_outside_pure b1 _ a 0 (by omega) (fun hin => hNMc (by unfold inSpan at *; exact ⟨by omega, by omega⟩)),
          hsb1, mem_writeU64_outside_pure s  _ a 0 (by omega) (fun hin => hNMc (by unfold inSpan at *; exact ⟨by omega, by omega⟩))]
  have h112sz : (112 : UInt64).toNat = 112 := rfl
  have hLo : memEqRange s'.mem s.mem (AccountView.dataPtr pfl) 112 := fun a ha =>
    hOut a (fun hin => by unfold inSpan at ha hin; omega)
  refine ⟨⟨readU32_eq_of_memEqRange s' s rfl rfl (sz := 112) hLo (by omega) (by decide),
      readPubkey_eq_of_mem_span_pure s' s _ (by have : PflOff.dex.toNat = 24 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.dex (by omega); omega) (fun a h1 h2 => hLo a (by have : PflOff.dex.toNat = 24 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.dex (by omega); exact ⟨by omega, by omega⟩)),
      readPubkey_eq_of_mem_span_pure s' s _ (by have : PflOff.owner.toNat = 56 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.owner (by omega); omega) (fun a h1 h2 => hLo a (by have : PflOff.owner.toNat = 56 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.owner (by omega); exact ⟨by omega, by omega⟩))⟩,
    by unfold pflCap
       rw [readU64_eq_of_memEqRange s' s rfl rfl (sz := 112) hLo (by omega) (by decide),
           readU64_eq_of_memEqRange s' s rfl rfl (sz := 112) hLo (by omega) (by decide)],
    hOut⟩

/-- **Unknown opcodes (`op ≥ 24`) ALWAYS fail** in `Program.dispatch`. -/
theorem compiled_dispatch_ge24_fails {input : Ptr} {s s' : SvmState}
    {n : UInt64} {acc0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (h0 : parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    (hGe : 24 ≤ (s.readU8 ix.ptr).toNat)
    (h : Program.dispatch input s = .ok () s') : False := by
  unfold Program.dispatch at h
  obtain ⟨⟨n', acc0', ix', progId'⟩, s0, h0', k0⟩ := bind_ok_elim h
  have hs0 := parseIxOnly_ok_pure h0'; subst s0
  rw [h0] at h0'; injection h0' with hEq _; cases hEq
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, hs1⟩ := require_ok_elim h1; subst s1
  obtain ⟨op, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨hop, hs2⟩ := loadU8_ok_pure h2; subst s2
  rw [UInt64.add_zero] at hop; subst op
  have hNe : ∀ (c : UInt8), c.toNat < 24 → ¬ ((s.readU8 ix.ptr == c) = true) := fun c hc heq => by
    have := beq_iff_eq.mp heq; rw [this] at hGe; omega
  have h0f  := hNe IxOp.initDex (by decide)
  have h1f  := hNe IxOp.updateCreateFee (by decide)
  have h2f  := hNe IxOp.createMarket (by decide)
  have h3f  := hNe IxOp.updateMarketAuth (by decide)
  have h4f  := hNe IxOp.updateOracle (by decide)
  have h5f  := hNe IxOp.initPortfolio (by decide)
  have h6f  := hNe IxOp.depositCollateral (by decide)
  have h7f  := hNe IxOp.withdrawCollateral (by decide)
  have h8f  := hNe IxOp.depositInsurance (by decide)
  have h9f  := hNe IxOp.withdrawInsurance (by decide)
  have h10f := hNe IxOp.refreshLeg (by decide)
  have h11f := hNe IxOp.trade (by decide)
  have h12f := hNe IxOp.liquidate (by decide)
  have h13f := hNe IxOp.clearDeadLeg (by decide)
  have h14f := hNe IxOp.startWindDown (by decide)
  have h15f := hNe IxOp.forceClosePair (by decide)
  have h16f := hNe IxOp.resolveMarket (by decide)
  have h17f := hNe IxOp.claimResolved (by decide)
  have h18f := hNe IxOp.tombstoneMarket (by decide)
  have h19f := hNe IxOp.closeAccount (by decide)
  have h20f := hNe IxOp.sweepSurplus (by decide)
  have h21f := hNe IxOp.claimReward (by decide)
  have h22f := hNe IxOp.setPortfolioMatcher (by decide)
  have h23f := hNe IxOp.tradeWithMatcher (by decide)
  simp only [h0f, h1f, h2f, h3f, h4f, h5f, h6f, h7f, h8f, h9f, h10f, h11f, h12f, h13f, h14f, h15f,
    h16f, h17f, h18f, h19f, h20f, h21f, h22f, h23f] at k2
  unfold SolanaM.fail at k2; cases k2

/-! ===========================================================================
    SECTION 4: OP 12 (`handleLiquidate`)
    =========================================================================== -/

private theorem op12_victim_tail_rel {d m p slotIdx remRaw curSlot mid rawClose liqFee shortfall : UInt64}
    {mode : UInt8}
    {s s' : SvmState} (hL : ValidLayout1 d m p) (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat)
    (hSpLo : 256 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do
      let lp := legPtrAt p slotIdx
      storeU64 lp LegOff.rawBasis remRaw
      if remRaw == 0 then
        storeU8 lp LegOff.side SIDE_FLAT
        subU64At m MktOff.activeLegs 1
      Program.syncLegMargins m p slotIdx curSlot
      Program.freeLegIfEmpty p slotIdx
      log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall) s = .ok () s') :
    KernelRel1 d m p s s' := by
  have hP976 : PflOff.size.toNat = 976 := rfl; have hH144 : PflOff.headerSize.toNat = 144 := rfl
  have hS104 : PflOff.legStride.toNat = 104 := rfl; have hM8 : MAX_LEGS.toNat = 8 := rfl
  have hLp : (legPtrAt p slotIdx).toNat = p.toNat + 144 + slotIdx.toNat * 104 := by
    unfold legPtrAt
    have hm : (slotIdx * PflOff.legStride).toNat = slotIdx.toNat * 104 := by
      rw [UInt64.toNat_mul, hS104, Nat.mod_eq_of_lt (by omega)]
    have ha1 := u64_add_toNat_noWrap p PflOff.headerSize (by have := hL.pHi; omega)
    have ha2 := u64_add_toNat_noWrap (p + PflOff.headerSize) (slotIdx * PflOff.legStride) (by have := hL.pHi; omega)
    omega
  have hL16 : PflOff.totalLockedMm.toNat = 16 := rfl; have hD24 : PflOff.dex.toNat = 24 := rfl
  have hC88 : PflOff.capital.toNat = 88 := rfl; have h4 : (4 : UInt64).toNat = 4 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl; have h64 : (64 : UInt64).toNat = 64 := rfl
  have hP16 := u64_add_toNat_noWrap p PflOff.totalLockedMm (by have := hL.pHi; omega)
  have hP24 := u64_add_toNat_noWrap p PflOff.dex (by have := hL.pHi; omega)
  have hP88 := u64_add_toNat_noWrap p PflOff.capital (by have := hL.pHi; omega)
  obtain ⟨_, t1, ht1, kt1⟩ := bind_ok_elim h; have hst1 := storeU64_ok_pure ht1
  have hR1 : KernelRel1 d m p s t1 := by
    have hD1 : AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 s t1 := by
      rw [hst1]; exact delta1_write_leg_u64 hL s slotIdx LegOff.rawBasis remRaw hSlotLt (by decide)
    exact hD1.toRel1 (by omega) (by omega) (by omega) (by omega) (by omega)
  have hSpT1 : t1.stackSp = s.stackSp := by rw [hst1]; rfl
  have hAfterFlat : ∀ (t2 : SvmState), KernelRel1 d m p s t2 → t2.stackSp = s.stackSp →
      (do
        Program.syncLegMargins m p slotIdx curSlot
        Program.freeLegIfEmpty p slotIdx
        log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall) t2 = .ok () s' →
      KernelRel1 d m p s s' := by
    intro t2 hRt2 hSpT2 kt2
    obtain ⟨_, t3, ht3, kt3⟩ := bind_ok_elim kt2
    have ⟨hR3, hSpT3⟩ := compiled_syncLegMargins_rel hL hSlotLt (by rw [hSpT2]; omega) (by rw [hSpT2]; exact hSpHi) ht3
    obtain ⟨_, t4, ht4, kt4⟩ := bind_ok_elim kt3
    have ⟨hR4, _⟩ := compiled_freeLegIfEmpty_rel hL hSlotLt ht4
    have ⟨hLogM, hLogSp, _, hLogCpi⟩ := log64_ok_pure kt4
    have hR5 : KernelRel1 d m p t4 s' := KernelRel1.of_accUnchanged hL
      ⟨fun a _ => hLogM ▸ rfl, by rw [hLogSp]; exact Nat.le_refl _, hLogCpi⟩
    exact ((hRt2.trans hR3).trans hR4).trans hR5
  by_cases hr0 : (remRaw == 0) = true
  · replace kt1 := ops12_ite_true hr0 kt1
    obtain ⟨_, t2, ht2, kt2⟩ := bind_ok_elim kt1; have hst2 := storeU8_ok_pure ht2
    obtain ⟨_, t3, ht3, kt3⟩ := bind_ok_elim kt2; have ⟨_, hst3⟩ := subU64At_ok_pure ht3
    have hR2 : KernelRel1 d m p t1 t2 := by
      have hD2 : AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 t1 t2 := by
        rw [hst2]; exact delta1_write_leg_u8 hL t1 slotIdx LegOff.side SIDE_FLAT hSlotLt (by decide)
      exact hD2.toRel1 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hR3 : KernelRel1 d m p t2 t3 := by
      have hD3 : AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 t2 t3 := by
        rw [hst3]; exact delta1_of_mkt_neutral hL t2 MktOff.activeLegs _
      exact hD3.toRel1 (by omega) (by omega) (by omega) (by omega) (by omega)
    exact hAfterFlat t3 ((hR1.trans hR2).trans hR3) (by rw [hst3, hst2]; exact hSpT1) kt3
  · replace kt1 := ops12_ite_false hr0 kt1
    exact hAfterFlat t1 hR1 hSpT1 kt1

private theorem op12_mode0_adl_rel {d m p rawClose : UInt64} {side : UInt8}
    {cont : SolanaM Unit} {s s' : SvmState} (hL : ValidLayout1 d m p)
    (hSpLo : 256 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do
      let oiL ← loadU64 m MktOff.oiLong
      let oiS ← loadU64 m MktOff.oiShort
      let rL  ← loadU64 m MktOff.rawBasisLong
      let rS  ← loadU64 m MktOff.rawBasisShort
      let minOi := if oiL < oiS then oiL else oiS
      let oiSide  := if side == SIDE_LONG then oiL else oiS
      let rawSide := if side == SIDE_LONG then rL  else rS
      let effProp ← Program.proportionalOiForRawU64 rawClose oiSide rawSide
      let mut eff := if effProp < minOi then effProp else minOi
      let rL' ← checkedSub64 rL (if side == SIDE_LONG  then rawClose else 0)
      let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
      if eff < minOi then
        let remOi := minOi - eff
        if (rL' > 0 && (← Program.deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← Program.deriveAdlU64 remOi rS') == 0) then
          eff := minOi
      let oiL' := oiL - eff
      let oiS' := oiS - eff
      SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
      storeU64 m MktOff.oiLong oiL'
      storeU64 m MktOff.oiShort oiS'
      storeU64 m MktOff.rawBasisLong rL'
      storeU64 m MktOff.rawBasisShort rS'
      storeU64 m MktOff.adlLong  (← Program.deriveAdlU64 oiL' rL')
      storeU64 m MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
      if rL' == 0 && rS' == 0 && (← loadU64 m MktOff.totalPosPnl) == 0 then
        storeU8 m MktOff.deficitMode 0
      cont) s = .ok () s')
    (hCont : ∀ g1, KernelRel1 d m p s g1 → s.stackSp.toNat - 256 ≤ g1.stackSp.toNat →
      cont g1 = .ok () s' → KernelRel1 d m p s s') :
    KernelRel1 d m p s s' := by
  obtain ⟨oiL, a1, ha1, ka1⟩ := bind_ok_elim h; have ⟨_, hsa1⟩ := loadU64_ok_pure ha1; subst a1
  obtain ⟨oiS, a2, ha2, ka2⟩ := bind_ok_elim ka1; have ⟨_, hsa2⟩ := loadU64_ok_pure ha2; subst a2
  obtain ⟨rL, a3, ha3, ka3⟩ := bind_ok_elim ka2; have ⟨_, hsa3⟩ := loadU64_ok_pure ha3; subst a3
  obtain ⟨rS, a4, ha4, ka4⟩ := bind_ok_elim ka3; have ⟨_, hsa4⟩ := loadU64_ok_pure ha4; subst a4
  obtain ⟨effProp, a5, ha5, ka5⟩ := bind_ok_elim ka4
  have ⟨hUa5, hSpA5⟩ := proportionalOiForRawU64_ok_accUnchanged (by omega) hSpHi ha5
  obtain ⟨rL', a6, ha6, ka6⟩ := bind_ok_elim ka5; have ⟨_, _, _, hsa6⟩ := checkedSub64_ok_pure ha6; subst a6
  obtain ⟨rS', a7, ha7, ka7⟩ := bind_ok_elim ka6; have ⟨_, _, _, hsa7⟩ := checkedSub64_ok_pure ha7; subst a7
  let minOi := if oiL < oiS then oiL else oiS
  have hAfterSnap : ∀ (eff : UInt64) (b0 : SvmState),
      AccMemUnchanged s b0 → s.stackSp.toNat - 192 ≤ b0.stackSp.toNat →
      (do
        let oiL' := oiL - eff
        let oiS' := oiS - eff
        SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
        storeU64 m MktOff.oiLong oiL'
        storeU64 m MktOff.oiShort oiS'
        storeU64 m MktOff.rawBasisLong rL'
        storeU64 m MktOff.rawBasisShort rS'
        storeU64 m MktOff.adlLong  (← Program.deriveAdlU64 oiL' rL')
        storeU64 m MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
        if rL' == 0 && rS' == 0 && (← loadU64 m MktOff.totalPosPnl) == 0 then
          storeU8 m MktOff.deficitMode 0
        cont) b0 = .ok () s' →
      KernelRel1 d m p s s' := by
    intro eff b0 hUb0 hSpB0 kb0
    obtain ⟨_, b1, hb1, kb1⟩ := bind_ok_elim kb0; have ⟨_, hsb1⟩ := require_ok_elim hb1; subst b1
    obtain ⟨_, b2, hb2, kb2⟩ := bind_ok_elim kb1; have hsb2 := storeU64_ok_pure hb2
    obtain ⟨_, b3, hb3, kb3⟩ := bind_ok_elim kb2; have hsb3 := storeU64_ok_pure hb3
    obtain ⟨_, b4, hb4, kb4⟩ := bind_ok_elim kb3; have hsb4 := storeU64_ok_pure hb4
    obtain ⟨_, b5, hb5, kb5⟩ := bind_ok_elim kb4; have hsb5 := storeU64_ok_pure hb5
    have hSpB5 : b5.stackSp = b0.stackSp := by rw [hsb5, hsb4, hsb3, hsb2]; rfl
    have hSpB5Hi : b5.stackSp.toNat ≤ STACK_MEM_HI.toNat := by rw [hSpB5]; exact Nat.le_trans hUb0.stackLe hSpHi
    obtain ⟨adlL', b6, hb6, kb6⟩ := bind_ok_elim kb5
    have ⟨hUb6, hSpB6⟩ := deriveAdlU64_ok_accUnchanged (by rw [hSpB5]; omega) hSpB5Hi hb6
    obtain ⟨_, b7, hb7, kb7⟩ := bind_ok_elim kb6; have hsb7 := storeU64_ok_pure hb7
    have hSpB7 : b7.stackSp = b6.stackSp := by rw [hsb7]; rfl
    obtain ⟨adlS', b8, hb8, kb8⟩ := bind_ok_elim kb7
    have ⟨hUb8, hSpB8⟩ := deriveAdlU64_ok_accUnchanged (by rw [hSpB7]; rw [hSpB5] at hSpB6; omega) (by rw [hSpB7]; exact Nat.le_trans hUb6.stackLe hSpB5Hi) hb8
    obtain ⟨_, b9, hb9, kb9⟩ := bind_ok_elim kb8; have hsb9 := storeU64_ok_pure hb9
    have hSpB9 : b9.stackSp = b8.stackSp := by rw [hsb9]; rfl
    have hR0 : KernelRel1 d m p s b0 := KernelRel1.of_accUnchanged hL hUb0
    have hR2 : KernelRel1 d m p b0 b2 := by rw [hsb2]; exact (delta1_of_mkt_neutral hL b0 MktOff.oiLong _).toRel1 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hR3 : KernelRel1 d m p b2 b3 := by rw [hsb3]; exact (delta1_of_mkt_neutral hL b2 MktOff.oiShort _).toRel1 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hR4 : KernelRel1 d m p b3 b4 := by rw [hsb4]; exact (delta1_of_mkt_neutral hL b3 MktOff.rawBasisLong _).toRel1 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hR5 : KernelRel1 d m p b4 b5 := by rw [hsb5]; exact (delta1_of_mkt_neutral hL b4 MktOff.rawBasisShort _).toRel1 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hR6 : KernelRel1 d m p b5 b6 := KernelRel1.of_accUnchanged hL hUb6
    have hR7 : KernelRel1 d m p b6 b7 := by rw [hsb7]; exact (delta1_of_mkt_neutral hL b6 MktOff.adlLong _).toRel1 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hR8 : KernelRel1 d m p b7 b8 := KernelRel1.of_accUnchanged hL hUb8
    have hR9 : KernelRel1 d m p b8 b9 := by rw [hsb9]; exact (delta1_of_mkt_neutral hL b8 MktOff.adlShort _).toRel1 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hRb9 : KernelRel1 d m p s b9 := (((((((hR0.trans hR2).trans hR3).trans hR4).trans hR5).trans hR6).trans hR7).trans hR8).trans hR9
    have hSp9 : s.stackSp.toNat - 256 ≤ b9.stackSp.toNat := by rw [hSpB9]; rw [hSpB7] at hSpB8; rw [hSpB5] at hSpB6; omega
    by_cases hZero : (rL' == 0 && rS' == 0) = true
    · simp only [hZero, Bool.true_and] at kb9
      obtain ⟨tp, b10, hb10, kb10⟩ := bind_ok_elim kb9; have ⟨_, hsb10⟩ := loadU64_ok_pure hb10; subst b10
      by_cases htp0 : (tp == 0) = true
      · simp only [htp0, ↓reduceIte] at kb10
        obtain ⟨_, b11, hb11, kb11⟩ := bind_ok_elim kb10; have hsb11 := storeU8_ok_pure hb11
        have hR10 : KernelRel1 d m p b9 b11 := by
          rw [hsb11]; exact (delta1_write_mkt_deficit hL b9 0).toRel1 (by omega) (by omega) (by omega) (by omega) (by omega)
        exact hCont b11 (hRb9.trans hR10) (by rw [hsb11]; exact hSp9) kb11
      · simp only [htp0, Bool.false_eq_true, ↓reduceIte] at kb10
        exact hCont b9 hRb9 hSp9 kb10
    · simp only [hZero, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at kb9
      exact hCont b9 hRb9 hSp9 kb9
  let eff0 := if effProp < minOi then effProp else minOi
  by_cases hLt : eff0 < minOi
  · replace ka7 := ops12_ite_true hLt ka7
    have hSpA5Hi := Nat.le_trans hUa5.stackLe hSpHi
    obtain ⟨adl1, b1, hb1, kb1⟩ := bind_ok_elim ka7
    have ⟨hUb1, hSpB1⟩ := deriveAdlU64_ok_accUnchanged (by omega) hSpA5Hi hb1
    obtain ⟨adl2, b2, hb2, kb2⟩ := bind_ok_elim kb1
    have ⟨hUb2, hSpB2⟩ := deriveAdlU64_ok_accUnchanged (by omega) (Nat.le_trans hUb1.stackLe hSpA5Hi) hb2
    by_cases hc : ((decide (rL' > 0) && (adl1 == 0)) || (decide (rS' > 0) && (adl2 == 0))) = true
    · simp only [hc, ↓reduceIte] at kb2
      exact hAfterSnap minOi b2 ((hUa5.trans hUb1).trans hUb2) (by omega) kb2
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at kb2
      exact hAfterSnap eff0 b2 ((hUa5.trans hUb1).trans hUb2) (by omega) kb2
  · replace ka7 := ops12_ite_false hLt ka7
    exact hAfterSnap eff0 a5 hUa5 (by omega) ka7

/-- PDA seed uniqueness guard for `Op 12` when `liqFee > 0`. -/
abbrev Op12PdaOk (dex mkt pfl vaultPda : AccountView) (liqFee : UInt64) (s : SvmState) : Prop :=
  liqFee > 0 →
  ValidAccBuf dex DexOff.size →
  spansDisjoint (AccountView.keyPtr dex) 32 (AccountView.dataPtr mkt) MktOff.size →
  spansDisjoint (AccountView.keyPtr dex) 32 (AccountView.dataPtr pfl) PflOff.size →
  ∀ dK vK, PdaSeedUniqueLaw dK vK s.cpiHandler →
    readPubkey s (AccountView.dataPtr vaultPda + SPL_TOKEN_OWNER_OFF) = vK →
    readPubkey s (AccountView.keyPtr dex) = dK

/-- Token-account buffer & disjointness hypotheses needed by `Op 12` ONLY when `liqFee > 0`. -/
abbrev Op12TokDisj (dex mkt pfl vaultPda liqTok : AccountView) : Prop :=
  ValidAccBuf vaultPda SPL_TOKEN_SIZE ∧ ValidAccBuf liqTok SPL_TOKEN_SIZE ∧
  spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE ∧
  spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr liqTok) SPL_TOKEN_SIZE ∧
  spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE ∧
  spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr liqTok) SPL_TOKEN_SIZE ∧
  spansDisjoint (AccountView.dataPtr pfl) PflOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE ∧
  spansDisjoint (AccountView.dataPtr pfl) PflOff.size (AccountView.dataPtr liqTok) SPL_TOKEN_SIZE

/-- `SplTokAcc` check for `vaultPda` and `liqTok` when `liqFee > 0` in `Op 12`. -/
abbrev Op12TokAcc (dex mkt pfl vaultPda liqTok : AccountView) (liqFee : UInt64) (s : SvmState) : Prop :=
  liqFee > 0 → ValidAccBuf vaultPda 0 → ValidAccBuf liqTok 0 →
  HdrDisj vaultPda (AccountView.dataPtr dex) DexOff.size →
  HdrDisj vaultPda (AccountView.dataPtr mkt) MktOff.size →
  HdrDisj vaultPda (AccountView.dataPtr pfl) PflOff.size →
  HdrDisj liqTok (AccountView.dataPtr dex) DexOff.size →
  HdrDisj liqTok (AccountView.dataPtr mkt) MktOff.size →
  HdrDisj liqTok (AccountView.dataPtr pfl) PflOff.size →
  SplTokAcc s vaultPda ∧ SplTokAcc s liqTok

/-- Unified postcondition for `Op 12` (`mode = 0` and `mode = 1`). -/
abbrev Op12Body (n : UInt64) (dex mkt pfl liqTok vaultPda tokProg : AccountView)
    (progId : Ptr) (mode : UInt8) (liqFee : UInt64) (s s' : SvmState) : Prop :=
  (mode = 0 →
    (liqFee > 0 → liqFee.toNat ≤ splBalance s vaultPda ∧ splBalance s' vaultPda = splBalance s vaultPda - liqFee.toNat ∧ splBalance s liqTok ≤ splBalance s' liqTok) ∧
    Op12PdaOk dex mkt pfl vaultPda liqFee s ∧
    liqFee.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat ∧
    (s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat =
      (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat - liqFee.toNat ∧
    dexFiveSum s' (AccountView.dataPtr dex) = dexFiveSum s (AccountView.dataPtr dex) - liqFee.toNat ∧
    (s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat + pflCap s (AccountView.dataPtr pfl) =
      (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat + pflCap s' (AccountView.dataPtr pfl) ∧
    (s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat + mktIns s (AccountView.dataPtr mkt) =
      (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat + mktIns s' (AccountView.dataPtr mkt) ∧
    (s'.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat + mktRes s (AccountView.dataPtr mkt) =
      (s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat + mktRes s' (AccountView.dataPtr mkt) ∧
    (s'.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat + mktRew s (AccountView.dataPtr mkt) =
      (s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat + mktRew s' (AccountView.dataPtr mkt) ∧
    s'.readU32 (AccountView.dataPtr dex + DexOff.magic) = s.readU32 (AccountView.dataPtr dex + DexOff.magic) ∧
    readPubkey s' (AccountView.dataPtr dex + DexOff.quoteMint) = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint) ∧
    readPubkey s' (AccountView.dataPtr dex + DexOff.vaultPda)  = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
    readPubkey s' (AccountView.dataPtr dex + DexOff.feeVault)  = readPubkey s (AccountView.dataPtr dex + DexOff.feeVault) ∧
    MktMetaEq (AccountView.dataPtr mkt) s s' ∧
    PflMetaEq (AccountView.dataPtr pfl) s s' ∧
    (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
      ¬ inSpan (AccountView.dataPtr dex) DexOff.size a →
      ¬ inSpan (AccountView.dataPtr mkt) MktOff.size a →
      ¬ inSpan (AccountView.dataPtr pfl) PflOff.size a →
      (liqFee = 0 ∨ (¬ inSpan (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF) 8 a ∧
                     ¬ inSpan (AccountView.dataPtr liqTok + SPL_TOKEN_AMOUNT_OFF) 8 a)) →
      s'.mem a = s.mem a)) ∧
  (mode = 1 →
    spansDisjoint tokProg 88 (AccountView.dataPtr dex) DexOff.size →
    spansDisjoint tokProg 88 (AccountView.dataPtr mkt) MktOff.size →
    spansDisjoint tokProg 88 (AccountView.dataPtr pfl) PflOff.size →
    (liqFee > 0 → spansDisjoint tokProg 88 (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE ∧
                  spansDisjoint tokProg 88 (AccountView.dataPtr liqTok) SPL_TOKEN_SIZE) →
    9 ≤ n.toNat ∧
    ∃ (liqPfl liqOwner : AccountView),
      AccountView.nextCursor tokProg s = .ok liqPfl s ∧
      (ValidAccBuf liqPfl 0 →
       spansDisjoint liqPfl 88 (AccountView.dataPtr dex) DexOff.size →
       spansDisjoint liqPfl 88 (AccountView.dataPtr mkt) MktOff.size →
       spansDisjoint liqPfl 88 (AccountView.dataPtr pfl) PflOff.size →
       (liqFee > 0 →
         spansDisjoint liqPfl 88 (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE ∧
         spansDisjoint liqPfl 88 (AccountView.dataPtr liqTok) SPL_TOKEN_SIZE) →
       progId.toNat + 32 < 2 ^ 64 →
       (AccountView.keyPtr pfl).toNat + 32 < 2 ^ 64 →
       (∀ a : UInt64, (inSpan progId 32 a ∨ inSpan (AccountView.keyPtr pfl) 32 a) →
         ACC_MEM_LO.toNat ≤ a.toNat ∧
         ¬ inSpan (AccountView.dataPtr dex) DexOff.size a ∧
         ¬ inSpan (AccountView.dataPtr mkt) MktOff.size a ∧
         ¬ inSpan (AccountView.dataPtr pfl) PflOff.size a ∧
         (liqFee = 0 ∨ (¬ inSpan (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE a ∧
                        ¬ inSpan (AccountView.dataPtr liqTok) SPL_TOKEN_SIZE a))) →
       AccountView.nextCursor liqPfl s = .ok liqOwner s ∧
       readPubkey s (AccountView.keyPtr pfl) ≠ readPubkey s (AccountView.keyPtr liqPfl) ∧
       readPubkey s (AccountView.ownerPtr liqPfl) = readPubkey s progId ∧
       s.readU64 (liqPfl + ABI.accDataLenOffset) = PflOff.size) ∧
      (ValidAccBuf liqPfl PflOff.size →
       spansDisjoint liqPfl 88 (AccountView.dataPtr dex) DexOff.size →
       spansDisjoint liqPfl 88 (AccountView.dataPtr mkt) MktOff.size →
       spansDisjoint liqPfl 88 (AccountView.dataPtr pfl) PflOff.size →
       spansDisjoint (AccountView.dataPtr liqPfl) PflOff.size (AccountView.dataPtr dex) DexOff.size →
       spansDisjoint (AccountView.dataPtr liqPfl) PflOff.size (AccountView.dataPtr mkt) MktOff.size →
       spansDisjoint (AccountView.dataPtr liqPfl) PflOff.size (AccountView.dataPtr pfl) PflOff.size →
       ValidAccBuf liqOwner 0 →
       spansDisjoint liqOwner 88 (AccountView.dataPtr dex) DexOff.size →
       spansDisjoint liqOwner 88 (AccountView.dataPtr mkt) MktOff.size →
       spansDisjoint liqOwner 88 (AccountView.dataPtr pfl) PflOff.size →
       (liqFee > 0 →
         spansDisjoint liqPfl 88 (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE ∧
         spansDisjoint liqPfl 88 (AccountView.dataPtr liqTok) SPL_TOKEN_SIZE ∧
         spansDisjoint (AccountView.dataPtr liqPfl) PflOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE ∧
         spansDisjoint (AccountView.dataPtr liqPfl) PflOff.size (AccountView.dataPtr liqTok) SPL_TOKEN_SIZE ∧
         spansDisjoint liqOwner 88 (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE ∧
         spansDisjoint liqOwner 88 (AccountView.dataPtr liqTok) SPL_TOKEN_SIZE) →
       progId.toNat + 32 < 2 ^ 64 →
       (AccountView.keyPtr dex).toNat + 32 < 2 ^ 64 →
       (AccountView.keyPtr pfl).toNat + 32 < 2 ^ 64 →
       (∀ a : UInt64, (inSpan progId 32 a ∨ inSpan (AccountView.keyPtr dex) 32 a ∨ inSpan (AccountView.keyPtr pfl) 32 a) →
         ACC_MEM_LO.toNat ≤ a.toNat ∧
         ¬ inSpan (AccountView.dataPtr dex) DexOff.size a ∧
         ¬ inSpan (AccountView.dataPtr mkt) MktOff.size a ∧
         ¬ inSpan (AccountView.dataPtr pfl) PflOff.size a ∧
         (liqFee = 0 ∨ (¬ inSpan (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE a ∧
                        ¬ inSpan (AccountView.dataPtr liqTok) SPL_TOKEN_SIZE a))) →
       AccountView.nextCursor liqPfl s = .ok liqOwner s ∧
       s.mem (liqOwner + ABI.accIsSignerOffset) ≠ 0 ∧
       readPubkey s (AccountView.keyPtr pfl) ≠ readPubkey s (AccountView.keyPtr liqPfl) ∧
       readPubkey s (AccountView.ownerPtr liqPfl) = readPubkey s progId ∧
       s.readU64 (liqPfl + ABI.accDataLenOffset) = PflOff.size ∧
       s.readU32 (AccountView.dataPtr liqPfl) = MAGIC_PORTFOLIO ∧
       readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr liqPfl + PflOff.dex) ∧
       readPubkey s (AccountView.keyPtr liqOwner) = readPubkey s (AccountView.dataPtr liqPfl + PflOff.owner) ∧
       (liqFee > 0 → liqFee.toNat ≤ splBalance s vaultPda ∧ splBalance s' vaultPda = splBalance s vaultPda - liqFee.toNat ∧ splBalance s liqTok ≤ splBalance s' liqTok) ∧
       Op12PdaOk dex mkt pfl vaultPda liqFee s ∧
       liqFee.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat =
         (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat - liqFee.toNat ∧
       dexFiveSum s' (AccountView.dataPtr dex) = dexFiveSum s (AccountView.dataPtr dex) - liqFee.toNat ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat +
         pflCap s (AccountView.dataPtr pfl) + pflCap s (AccountView.dataPtr liqPfl) =
         (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat +
         pflCap s' (AccountView.dataPtr pfl) + pflCap s' (AccountView.dataPtr liqPfl) ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat + mktIns s (AccountView.dataPtr mkt) =
         (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat + mktIns s' (AccountView.dataPtr mkt) ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat + mktRes s (AccountView.dataPtr mkt) =
         (s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat + mktRes s' (AccountView.dataPtr mkt) ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat + mktRew s (AccountView.dataPtr mkt) =
         (s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat + mktRew s' (AccountView.dataPtr mkt) ∧
       s'.readU32 (AccountView.dataPtr dex + DexOff.magic) = s.readU32 (AccountView.dataPtr dex + DexOff.magic) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.quoteMint) = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.vaultPda)  = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.feeVault)  = readPubkey s (AccountView.dataPtr dex + DexOff.feeVault) ∧
       MktMetaEq (AccountView.dataPtr mkt) s s' ∧
       PflMetaEq (AccountView.dataPtr pfl) s s' ∧
       PflMetaEq (AccountView.dataPtr liqPfl) s s' ∧
       (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
         ¬ inSpan (AccountView.dataPtr dex) DexOff.size a →
         ¬ inSpan (AccountView.dataPtr mkt) MktOff.size a →
         ¬ inSpan (AccountView.dataPtr pfl) PflOff.size a →
         ¬ inSpan (AccountView.dataPtr liqPfl) PflOff.size a →
         (liqFee = 0 ∨ (¬ inSpan (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF) 8 a ∧
                        ¬ inSpan (AccountView.dataPtr liqTok + SPL_TOKEN_AMOUNT_OFF) 8 a)) →
         s'.mem a = s.mem a)))

/-- Extended postcondition for `Op 12` (`mode = 0` and `mode = 1`), additionally
    exposing `MktInsPres (AccountView.dataPtr mkt) s s'`. -/
abbrev Op12BodyExt (n : UInt64) (dex mkt pfl liqTok vaultPda tokProg : AccountView)
    (progId : Ptr) (mode : UInt8) (liqFee : UInt64) (s s' : SvmState) : Prop :=
  (mode = 0 →
    (liqFee > 0 → liqFee.toNat ≤ splBalance s vaultPda ∧ splBalance s' vaultPda = splBalance s vaultPda - liqFee.toNat ∧ splBalance s liqTok ≤ splBalance s' liqTok) ∧
    Op12PdaOk dex mkt pfl vaultPda liqFee s ∧
    liqFee.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat ∧
    (s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat =
      (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat - liqFee.toNat ∧
    dexFiveSum s' (AccountView.dataPtr dex) = dexFiveSum s (AccountView.dataPtr dex) - liqFee.toNat ∧
    (s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat + pflCap s (AccountView.dataPtr pfl) =
      (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat + pflCap s' (AccountView.dataPtr pfl) ∧
    (s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat + mktIns s (AccountView.dataPtr mkt) =
      (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat + mktIns s' (AccountView.dataPtr mkt) ∧
    (s'.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat + mktRes s (AccountView.dataPtr mkt) =
      (s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat + mktRes s' (AccountView.dataPtr mkt) ∧
    (s'.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat + mktRew s (AccountView.dataPtr mkt) =
      (s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat + mktRew s' (AccountView.dataPtr mkt) ∧
    s'.readU32 (AccountView.dataPtr dex + DexOff.magic) = s.readU32 (AccountView.dataPtr dex + DexOff.magic) ∧
    readPubkey s' (AccountView.dataPtr dex + DexOff.quoteMint) = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint) ∧
    readPubkey s' (AccountView.dataPtr dex + DexOff.vaultPda)  = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
    readPubkey s' (AccountView.dataPtr dex + DexOff.feeVault)  = readPubkey s (AccountView.dataPtr dex + DexOff.feeVault) ∧
    MktMetaEq (AccountView.dataPtr mkt) s s' ∧
    PflMetaEq (AccountView.dataPtr pfl) s s' ∧
    (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
      ¬ inSpan (AccountView.dataPtr dex) DexOff.size a →
      ¬ inSpan (AccountView.dataPtr mkt) MktOff.size a →
      ¬ inSpan (AccountView.dataPtr pfl) PflOff.size a →
      (liqFee = 0 ∨ (¬ inSpan (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF) 8 a ∧
                     ¬ inSpan (AccountView.dataPtr liqTok + SPL_TOKEN_AMOUNT_OFF) 8 a)) →
      s'.mem a = s.mem a) ∧
    MktInsPres (AccountView.dataPtr mkt) s s') ∧
  (mode = 1 →
    spansDisjoint tokProg 88 (AccountView.dataPtr dex) DexOff.size →
    spansDisjoint tokProg 88 (AccountView.dataPtr mkt) MktOff.size →
    spansDisjoint tokProg 88 (AccountView.dataPtr pfl) PflOff.size →
    (liqFee > 0 → spansDisjoint tokProg 88 (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE ∧
                  spansDisjoint tokProg 88 (AccountView.dataPtr liqTok) SPL_TOKEN_SIZE) →
    9 ≤ n.toNat ∧
    ∃ (liqPfl liqOwner : AccountView),
      AccountView.nextCursor tokProg s = .ok liqPfl s ∧
      (ValidAccBuf liqPfl 0 →
       spansDisjoint liqPfl 88 (AccountView.dataPtr dex) DexOff.size →
       spansDisjoint liqPfl 88 (AccountView.dataPtr mkt) MktOff.size →
       spansDisjoint liqPfl 88 (AccountView.dataPtr pfl) PflOff.size →
       (liqFee > 0 →
         spansDisjoint liqPfl 88 (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE ∧
         spansDisjoint liqPfl 88 (AccountView.dataPtr liqTok) SPL_TOKEN_SIZE) →
       progId.toNat + 32 < 2 ^ 64 →
       (AccountView.keyPtr pfl).toNat + 32 < 2 ^ 64 →
       (∀ a : UInt64, (inSpan progId 32 a ∨ inSpan (AccountView.keyPtr pfl) 32 a) →
         ACC_MEM_LO.toNat ≤ a.toNat ∧
         ¬ inSpan (AccountView.dataPtr dex) DexOff.size a ∧
         ¬ inSpan (AccountView.dataPtr mkt) MktOff.size a ∧
         ¬ inSpan (AccountView.dataPtr pfl) PflOff.size a ∧
         (liqFee = 0 ∨ (¬ inSpan (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE a ∧
                        ¬ inSpan (AccountView.dataPtr liqTok) SPL_TOKEN_SIZE a))) →
       AccountView.nextCursor liqPfl s = .ok liqOwner s ∧
       readPubkey s (AccountView.keyPtr pfl) ≠ readPubkey s (AccountView.keyPtr liqPfl) ∧
       readPubkey s (AccountView.ownerPtr liqPfl) = readPubkey s progId ∧
       s.readU64 (liqPfl + ABI.accDataLenOffset) = PflOff.size) ∧
      (ValidAccBuf liqPfl PflOff.size →
       spansDisjoint liqPfl 88 (AccountView.dataPtr dex) DexOff.size →
       spansDisjoint liqPfl 88 (AccountView.dataPtr mkt) MktOff.size →
       spansDisjoint liqPfl 88 (AccountView.dataPtr pfl) PflOff.size →
       spansDisjoint (AccountView.dataPtr liqPfl) PflOff.size (AccountView.dataPtr dex) DexOff.size →
       spansDisjoint (AccountView.dataPtr liqPfl) PflOff.size (AccountView.dataPtr mkt) MktOff.size →
       spansDisjoint (AccountView.dataPtr liqPfl) PflOff.size (AccountView.dataPtr pfl) PflOff.size →
       ValidAccBuf liqOwner 0 →
       spansDisjoint liqOwner 88 (AccountView.dataPtr dex) DexOff.size →
       spansDisjoint liqOwner 88 (AccountView.dataPtr mkt) MktOff.size →
       spansDisjoint liqOwner 88 (AccountView.dataPtr pfl) PflOff.size →
       (liqFee > 0 →
         spansDisjoint liqPfl 88 (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE ∧
         spansDisjoint liqPfl 88 (AccountView.dataPtr liqTok) SPL_TOKEN_SIZE ∧
         spansDisjoint (AccountView.dataPtr liqPfl) PflOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE ∧
         spansDisjoint (AccountView.dataPtr liqPfl) PflOff.size (AccountView.dataPtr liqTok) SPL_TOKEN_SIZE ∧
         spansDisjoint liqOwner 88 (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE ∧
         spansDisjoint liqOwner 88 (AccountView.dataPtr liqTok) SPL_TOKEN_SIZE) →
       progId.toNat + 32 < 2 ^ 64 →
       (AccountView.keyPtr dex).toNat + 32 < 2 ^ 64 →
       (AccountView.keyPtr pfl).toNat + 32 < 2 ^ 64 →
       (∀ a : UInt64, (inSpan progId 32 a ∨ inSpan (AccountView.keyPtr dex) 32 a ∨ inSpan (AccountView.keyPtr pfl) 32 a) →
         ACC_MEM_LO.toNat ≤ a.toNat ∧
         ¬ inSpan (AccountView.dataPtr dex) DexOff.size a ∧
         ¬ inSpan (AccountView.dataPtr mkt) MktOff.size a ∧
         ¬ inSpan (AccountView.dataPtr pfl) PflOff.size a ∧
         (liqFee = 0 ∨ (¬ inSpan (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE a ∧
                        ¬ inSpan (AccountView.dataPtr liqTok) SPL_TOKEN_SIZE a))) →
       AccountView.nextCursor liqPfl s = .ok liqOwner s ∧
       s.mem (liqOwner + ABI.accIsSignerOffset) ≠ 0 ∧
       readPubkey s (AccountView.keyPtr pfl) ≠ readPubkey s (AccountView.keyPtr liqPfl) ∧
       readPubkey s (AccountView.ownerPtr liqPfl) = readPubkey s progId ∧
       s.readU64 (liqPfl + ABI.accDataLenOffset) = PflOff.size ∧
       s.readU32 (AccountView.dataPtr liqPfl) = MAGIC_PORTFOLIO ∧
       readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr liqPfl + PflOff.dex) ∧
       readPubkey s (AccountView.keyPtr liqOwner) = readPubkey s (AccountView.dataPtr liqPfl + PflOff.owner) ∧
       (liqFee > 0 → liqFee.toNat ≤ splBalance s vaultPda ∧ splBalance s' vaultPda = splBalance s vaultPda - liqFee.toNat ∧ splBalance s liqTok ≤ splBalance s' liqTok) ∧
       Op12PdaOk dex mkt pfl vaultPda liqFee s ∧
       liqFee.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat =
         (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat - liqFee.toNat ∧
       dexFiveSum s' (AccountView.dataPtr dex) = dexFiveSum s (AccountView.dataPtr dex) - liqFee.toNat ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat +
         pflCap s (AccountView.dataPtr pfl) + pflCap s (AccountView.dataPtr liqPfl) =
         (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat +
         pflCap s' (AccountView.dataPtr pfl) + pflCap s' (AccountView.dataPtr liqPfl) ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat + mktIns s (AccountView.dataPtr mkt) =
         (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat + mktIns s' (AccountView.dataPtr mkt) ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat + mktRes s (AccountView.dataPtr mkt) =
         (s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat + mktRes s' (AccountView.dataPtr mkt) ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat + mktRew s (AccountView.dataPtr mkt) =
         (s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat + mktRew s' (AccountView.dataPtr mkt) ∧
       s'.readU32 (AccountView.dataPtr dex + DexOff.magic) = s.readU32 (AccountView.dataPtr dex + DexOff.magic) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.quoteMint) = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.vaultPda)  = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.feeVault)  = readPubkey s (AccountView.dataPtr dex + DexOff.feeVault) ∧
       MktMetaEq (AccountView.dataPtr mkt) s s' ∧
       PflMetaEq (AccountView.dataPtr pfl) s s' ∧
       PflMetaEq (AccountView.dataPtr liqPfl) s s' ∧
       (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
         ¬ inSpan (AccountView.dataPtr dex) DexOff.size a →
         ¬ inSpan (AccountView.dataPtr mkt) MktOff.size a →
         ¬ inSpan (AccountView.dataPtr pfl) PflOff.size a →
         ¬ inSpan (AccountView.dataPtr liqPfl) PflOff.size a →
         (liqFee = 0 ∨ (¬ inSpan (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF) 8 a ∧
                        ¬ inSpan (AccountView.dataPtr liqTok + SPL_TOKEN_AMOUNT_OFF) 8 a)) →
         s'.mem a = s.mem a) ∧
       MktInsPres (AccountView.dataPtr mkt) s s'))

private theorem op12BodyExt_to_op12Body {n : UInt64} {dex mkt pfl liqTok vaultPda tokProg : AccountView}
    {progId : Ptr} {mode : UInt8} {liqFee : UInt64} {s s' : SvmState}
    (h : Op12BodyExt n dex mkt pfl liqTok vaultPda tokProg progId mode liqFee s s') :
    Op12Body n dex mkt pfl liqTok vaultPda tokProg progId mode liqFee s s' :=
  ⟨fun hm0 =>
    let ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, _⟩ := h.1 hm0
    ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩,
   fun hm1 h1 h2 h3 h4 =>
    let ⟨hn9, liqPfl, liqOwner, hNc, hPre, hMain⟩ := h.2 hm1 h1 h2 h3 h4
    ⟨hn9, liqPfl, liqOwner, hNc, hPre, fun b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 =>
      let ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, _⟩ :=
        hMain b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16
      ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25⟩⟩⟩

set_option maxHeartbeats 800000 in
/-- **Op 12 (`handleLiquidate`) extended**:
    Additionally exposes `MktInsPres (AccountView.dataPtr mkt) s s'` in BOTH `mode = 0`
    and `mode = 1` via `Op12BodyExt`. -/
theorem compiled_op12_liquidate_spec_ext {input : Ptr} {s s' : SvmState}
    (hSplLaw : SplTokenV1RuntimeLaw ACC_MEM_LO s.cpiHandler)
    (hSpLo : 3072 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleLiquidate input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt pfl liqTok mint vaultPda tokProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr) (mode : UInt8) (liqFee : UInt64),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      7 ≤ n.toNat ∧
      AccountView.nextCursor dex s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok pfl s ∧
      AccountView.nextCursor pfl s = .ok liqTok s ∧
      AccountView.nextCursor liqTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vaultPda s ∧
      AccountView.nextCursor vaultPda s = .ok tokProg s ∧
      mode.toNat ≤ 1 ∧
      mode = (if ix.len > 1 then s.readU8 (ix.ptr + 1) else 0) ∧
      readPubkey s (AccountView.ownerPtr dex) = readPubkey s progId ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU32 (AccountView.dataPtr dex) = MAGIC_DEX ∧
      readPubkey s (AccountView.ownerPtr mkt) = readPubkey s progId ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET ∧
      readPubkey s (AccountView.ownerPtr pfl) = readPubkey s progId ∧
      s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr pfl) = MAGIC_PORTFOLIO ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr mkt + MktOff.dex) ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr pfl + PflOff.dex) ∧
      readPubkey s (AccountView.keyPtr tokProg) = splTokenProgId ∧
      readPubkey s (AccountView.keyPtr vaultPda) = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
      readPubkey s (AccountView.keyPtr liqTok) ≠ readPubkey s (AccountView.keyPtr vaultPda) ∧
      (ValidLayout1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) →
       ValidAccBuf tokProg 0 →
       spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr dex) DexOff.size →
       spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr mkt) MktOff.size →
       spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr pfl) PflOff.size →
       Op12TokAcc dex mkt pfl vaultPda liqTok liqFee s ∧
       ((liqFee > 0 → Op12TokDisj dex mkt pfl vaultPda liqTok) →
        Op12BodyExt n dex mkt pfl liqTok vaultPda tokProg progId mode liqFee s s')) := by
  unfold Program.handleLiquidate at h
  obtain ⟨⟨n, dex, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim h; have hs0 := parseIxOnly_ok_pure h0; subst s0
  obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim k0; have ⟨hn7B, hsa1⟩ := require_ok_elim ha1; subst a1
  have hn7 : 7 ≤ n.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hn7B)
  obtain ⟨mkt, a2, ha2, ka2⟩ := bind_ok_elim ka1; have hsa2 := nextCursor_ok_pure ha2; subst a2
  obtain ⟨pfl, a3, ha3, ka3⟩ := bind_ok_elim ka2; have hsa3 := nextCursor_ok_pure ha3; subst a3
  obtain ⟨liqTok, a4, ha4, ka4⟩ := bind_ok_elim ka3; have hsa4 := nextCursor_ok_pure ha4; subst a4
  obtain ⟨mint, a5, ha5, ka5⟩ := bind_ok_elim ka4; have hsa5 := nextCursor_ok_pure ha5; subst a5
  obtain ⟨vaultPda, a6, ha6, ka6⟩ := bind_ok_elim ka5; have hsa6 := nextCursor_ok_pure ha6; subst a6
  obtain ⟨tokProg, a7, ha7, ka7⟩ := bind_ok_elim ka6; have hsa7 := nextCursor_ok_pure ha7; subst a7
  obtain ⟨_, a8, ha8, ka8⟩ := bind_ok_elim ka7; rw [requireNonDup_ok_pure ha8] at ka8
  obtain ⟨_, a9, ha9, ka9⟩ := bind_ok_elim ka8; rw [requireNonDup_ok_pure ha9] at ka9
  obtain ⟨_, a10, ha10, ka10⟩ := bind_ok_elim ka9; rw [requireNonDup_ok_pure ha10] at ka10
  obtain ⟨_, a11, ha11, ka11⟩ := bind_ok_elim ka10; rw [requireNonDup_ok_pure ha11] at ka11
  obtain ⟨_, a12, ha12, ka12⟩ := bind_ok_elim ka11; rw [requireNonDup_ok_pure ha12] at ka12
  obtain ⟨_, a13, ha13, ka13⟩ := bind_ok_elim ka12; rw [requireNonDup_ok_pure ha13] at ka13
  obtain ⟨_, a14, ha14, ka14⟩ := bind_ok_elim ka13; rw [requireNonDup_ok_pure ha14] at ka14
  obtain ⟨mode, a15, ha15, ka15⟩ := bind_ok_elim ka14; have hsa15 := loadOptU8_ok_pure ha15; subst a15
  have hModeEq : mode = (if ix.len > 1 then s.readU8 (ix.ptr + 1) else 0) := by
    unfold Program.loadOptU8 at ha15
    by_cases hgt : ix.len > 1
    · simp only [hgt, ↓reduceIte] at ha15 ⊢; exact (loadU8_ok_pure ha15).1
    · simp only [hgt, ↓reduceIte, Pure.pure, SolanaM.pure] at ha15 ⊢; cases ha15; rfl
  obtain ⟨_, a16, ha16, ka16⟩ := bind_ok_elim ka15; have ⟨hModeB, hsa16⟩ := require_ok_elim ha16; subst a16
  have hModeLe : mode.toNat ≤ 1 := UInt8.le_iff_toNat_le.mp (of_decide_eq_true hModeB)
  obtain ⟨reqQty, a17, ha17, ka17⟩ := bind_ok_elim ka16; have hsa17 := loadOptU64_ok_pure ha17; subst a17
  obtain ⟨_, a18, ha18, ka18⟩ := bind_ok_elim ka17; rw [requireWritable_ok_pure ha18] at ka18
  obtain ⟨_, a19, ha19, ka19⟩ := bind_ok_elim ka18; rw [requireWritable_ok_pure ha19] at ka19
  obtain ⟨_, a20, ha20, ka20⟩ := bind_ok_elim ka19; rw [requireWritable_ok_pure ha20] at ka20
  obtain ⟨_, a21, ha21, ka21⟩ := bind_ok_elim ka20
  have ⟨hsa21, hDexOwn, hDexLen, hDexMag⟩ := checkOwnedMagic_ok_pure ha21; subst a21
  obtain ⟨_, a22, ha22, ka22⟩ := bind_ok_elim ka21
  have ⟨hsa22, hMktOwn, hMktLen, hMktMag⟩ := checkOwnedMagic_ok_pure ha22; subst a22
  obtain ⟨_, a23, ha23, ka23⟩ := bind_ok_elim ka22
  have ⟨hsa23, hPflOwn, hPflLen, hPflMag⟩ := checkOwnedMagic_ok_pure ha23; subst a23
  obtain ⟨_, a24, ha24, ka24⟩ := bind_ok_elim ka23; have ⟨hsa24, hMktDex⟩ := requireKeyEq_ok_pure ha24; subst a24
  obtain ⟨_, a25, ha25, ka25⟩ := bind_ok_elim ka24; have ⟨hsa25, hPflDex⟩ := requireKeyEq_ok_pure ha25; subst a25
  obtain ⟨_, a26, ha26, ka26⟩ := bind_ok_elim ka25
  have ⟨hsa26, hTokId, _, hVaultKey⟩ := checkDexVaultAndMint_ok_pure ha26; subst a26
  obtain ⟨_, a27, ha27, ka27⟩ := bind_ok_elim ka26; have ⟨hsa27, hLtNeVp⟩ := requireKeyNe_ok_pure ha27; subst a27
  obtain ⟨_, a28, ha28, ka28⟩ := bind_ok_elim ka27; have ⟨_, hsa28⟩ := loadU8_ok_pure ha28; subst a28
  obtain ⟨_, a29, ha29, ka29⟩ := bind_ok_elim ka28; have ⟨_, hsa29⟩ := require_ok_elim ha29; subst a29
  obtain ⟨curSlot, b1, hb1, kb1⟩ := bind_ok_elim ka29
  have ⟨hUb1, _⟩ := getClockSlot_ok_accUnchanged (by omega) hSpHi hb1
  have hSpB1 := stack_drop_getClockSlot (by omega) hb1
  obtain ⟨_, b2, hb2, kb2⟩ := bind_ok_elim kb1; rw [checkOracleFresh_ok_pure hb2] at kb2
  obtain ⟨mid, b3, hb3, kb3⟩ := bind_ok_elim kb2; have ⟨_, hsb3⟩ := loadU64_ok_pure hb3; subst b3
  obtain ⟨slotIdx, b4, hb4, kb4⟩ := bind_ok_elim kb3; rw [findLegLoop_ok_pure _ _ _ hb4] at kb4
  obtain ⟨_, b5, hb5, kb5⟩ := bind_ok_elim kb4; have ⟨hSlotB, hsb5⟩ := require_ok_elim hb5; subst b5
  have hSlotLt : slotIdx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlotB)
  obtain ⟨_, b6, hb6, kb6⟩ := bind_ok_elim kb5; have ⟨hsb6, _⟩ := requireKeyEq_ok_pure hb6; subst b6
  obtain ⟨side, b7, hb7, kb7⟩ := bind_ok_elim kb6; have ⟨_, hsb7⟩ := loadU8_ok_pure hb7; subst b7
  obtain ⟨rawB, b8, hb8, kb8⟩ := bind_ok_elim kb7; have ⟨_, hsb8⟩ := loadU64_ok_pure hb8; subst b8
  obtain ⟨_, b9, hb9, kb9⟩ := bind_ok_elim kb8; have ⟨_, hsb9⟩ := require_ok_elim hb9; subst b9
  obtain ⟨shortfall, b10, hb10, kb10⟩ := bind_ok_elim kb9
  obtain ⟨freeCap, b11, hb11, kb11⟩ := bind_ok_elim kb10; have ⟨hfc, hsb11⟩ := loadU64_ok_pure hb11; subst b11
  obtain ⟨legLock, b12, hb12, kb12⟩ := bind_ok_elim kb11; have ⟨hll, hsb12⟩ := loadU64_ok_pure hb12; subst b12
  obtain ⟨legMm, b13, hb13, kb13⟩ := bind_ok_elim kb12; have ⟨_, hsb13⟩ := loadU64_ok_pure hb13; subst b13
  obtain ⟨posPnl, b14, hb14, kb14⟩ := bind_ok_elim kb13; have ⟨_, hsb14⟩ := loadU64_ok_pure hb14; subst b14
  let rawClose := if shortfall > 0 || (freeCap == 0 && legLock == 0) || reqQty == 0 || reqQty >= rawB then rawB else reqQty
  let remRaw := rawB - rawClose
  obtain ⟨mktArr, b15, hb15, kb15⟩ := bind_ok_elim kb14
  obtain ⟨_, b16, hb16, kb16⟩ := bind_ok_elim kb15; have hsb16 := storeU64_ok_pure hb16
  -- Handle `let (trailStart, trailCnt) ← if mode == 1 then ... else ...` join point:
  have hAfterTrail : ∀ (ts tc : UInt64),
      (do
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0  progId
        storeU64 freshCtx 8  mktArr
        storeU64 freshCtx 16 1
        storeU64 freshCtx 24 ts
        storeU64 freshCtx 32 tc
        Program.checkAllLegsFreshLoop (AccountView.dataPtr pfl) freshCtx curSlot 0 false
        let availCap ← checkedAdd64 freeCap legLock
        let eq ← checkedAdd64 availCap posPnl
        SolanaM.require (shortfall > 0 || eq < legMm) PErr.positionHealthy
        let markP ← loadU64 (AccountView.dataPtr mkt) MktOff.markPrice
        let adlSide ← loadU64 (AccountView.dataPtr mkt) (if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)
        let closeEff ← mulDiv64 rawClose adlSide ADL_ONE
        let notional ← mulDiv64Ceil closeEff markP POS_SCALE
        let maxFee ← mulDiv64 notional (← loadU64 (AccountView.dataPtr mkt) MktOff.liqFeeBps) BPS_DEN
        let deficit := if legMm > eq then legMm - eq else 0
        let feeFloor := maxFee >>> 2
        let targetFee :=
          if shortfall > 0 then maxFee
          else
            let g := if deficit > feeFloor then deficit else feeFloor
            if g < maxFee then g else maxFee
        let liqFee := if targetFee < availCap then targetFee else availCap
        if remRaw > 0 then
          let minMm  ← loadU64 (AccountView.dataPtr mkt) MktOff.minMm
          let mmBps  ← loadU64 (AccountView.dataPtr mkt) MktOff.mmBps
          let remEff ← mulDiv64 remRaw adlSide ADL_ONE
          let remMm  ← Program.computeMarginWithFloor remEff markP mmBps minMm
          let postAvail := availCap - liqFee
          let postEq ← checkedAdd64 postAvail posPnl
          SolanaM.require (remEff > 0 && postAvail > 0 && postEq >= remMm && remMm >= minMm) PErr.invalidParams
        if liqFee > 0 then
          let feeFree := if liqFee < freeCap then liqFee else freeCap
          let feeLock := liqFee - feeFree
          if feeFree > 0 then
            storeU64 (AccountView.dataPtr pfl) PflOff.capital (freeCap - feeFree)
          if feeLock > 0 then
            storeU64 (legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.lockedMm (legLock - feeLock)
            subU64At (AccountView.dataPtr pfl) PflOff.totalLockedMm feeLock
          subU64At (AccountView.dataPtr dex) DexOff.totalCapital liqFee
          subU64At (AccountView.dataPtr dex) DexOff.vaultBalance liqFee
          let dec  ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
          let bump ← loadU8 (AccountView.dataPtr dex) DexOff.vaultBump
          tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec
            TAG_DEX_VAULT (AccountView.keyPtr dex) bump
        if mode == 1 then
          SolanaM.require (shortfall == 0) PErr.insufficientMargin
          SolanaM.require (n >= 9) Err.notEnoughAccountKeys
          let liqPfl   ← AccountView.nextCursor tokProg
          let liqOwner ← AccountView.nextCursor liqPfl
          requireNonDup liqPfl; requireNonDup liqOwner
          requireSigner liqOwner; requireWritable liqPfl
          requireKeyNe (AccountView.keyPtr pfl) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
          checkOwnedMagic liqPfl progId PflOff.size MAGIC_PORTFOLIO
          let lData := AccountView.dataPtr liqPfl
          requireKeyEq (AccountView.keyPtr dex)      (lData + PflOff.dex)   PErr.dexMismatch
          requireKeyEq (AccountView.keyPtr liqOwner) (lData + PflOff.owner) PErr.ownerMismatch
          let oiSide ← loadU64 (AccountView.dataPtr mkt) (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)
          SolanaM.require (oiSide > 0) PErr.adlHaircutActive
          let liqSlot ← Program.findOrAllocLegSlot lData (AccountView.keyPtr mkt) mid
          let liqLp := legPtrAt lData liqSlot
          let liqSide ← loadU8 liqLp LegOff.side
          SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
          let _ ← Program.settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt) lData liqSlot curSlot false false
          if liqSide == SIDE_FLAT then
            storeU8  liqLp LegOff.side side
            storeU64 liqLp LegOff.entryK (← loadU64 (AccountView.dataPtr mkt) (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
            addU64At (AccountView.dataPtr mkt) MktOff.activeLegs 1
          addU64At liqLp LegOff.rawBasis rawClose
          Program.syncLegMargins (AccountView.dataPtr mkt) lData liqSlot curSlot
          Program.requirePortfolioIm lData freshCtx curSlot
        else
          let oiL ← loadU64 (AccountView.dataPtr mkt) MktOff.oiLong
          let oiS ← loadU64 (AccountView.dataPtr mkt) MktOff.oiShort
          let rL  ← loadU64 (AccountView.dataPtr mkt) MktOff.rawBasisLong
          let rS  ← loadU64 (AccountView.dataPtr mkt) MktOff.rawBasisShort
          let minOi := if oiL < oiS then oiL else oiS
          let oiSide  := if side == SIDE_LONG then oiL else oiS
          let rawSide := if side == SIDE_LONG then rL  else rS
          let effProp ← Program.proportionalOiForRawU64 rawClose oiSide rawSide
          let mut eff := if effProp < minOi then effProp else minOi
          let rL' ← checkedSub64 rL (if side == SIDE_LONG  then rawClose else 0)
          let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
          if eff < minOi then
            let remOi := minOi - eff
            if (rL' > 0 && (← Program.deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← Program.deriveAdlU64 remOi rS') == 0) then
              eff := minOi
          let oiL' := oiL - eff
          let oiS' := oiS - eff
          SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
          storeU64 (AccountView.dataPtr mkt) MktOff.oiLong oiL'
          storeU64 (AccountView.dataPtr mkt) MktOff.oiShort oiS'
          storeU64 (AccountView.dataPtr mkt) MktOff.rawBasisLong rL'
          storeU64 (AccountView.dataPtr mkt) MktOff.rawBasisShort rS'
          storeU64 (AccountView.dataPtr mkt) MktOff.adlLong  (← Program.deriveAdlU64 oiL' rL')
          storeU64 (AccountView.dataPtr mkt) MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
          if rL' == 0 && rS' == 0 && (← loadU64 (AccountView.dataPtr mkt) MktOff.totalPosPnl) == 0 then
            storeU8 (AccountView.dataPtr mkt) MktOff.deficitMode 0
        let lp := legPtrAt (AccountView.dataPtr pfl) slotIdx
        storeU64 lp LegOff.rawBasis remRaw
        if remRaw == 0 then
          storeU8 lp LegOff.side SIDE_FLAT
          subU64At (AccountView.dataPtr mkt) MktOff.activeLegs 1
        Program.syncLegMargins (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx curSlot
        Program.freeLegIfEmpty (AccountView.dataPtr pfl) slotIdx
        log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall) b16 = .ok () s' →
      ∃ liqFee : UInt64,
        (ValidLayout1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) →
         ValidAccBuf tokProg 0 →
         spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr dex) DexOff.size →
         spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr mkt) MktOff.size →
         spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr pfl) PflOff.size →
         Op12TokAcc dex mkt pfl vaultPda liqTok liqFee s ∧
         ((liqFee > 0 → Op12TokDisj dex mkt pfl vaultPda liqTok) →
          Op12BodyExt n dex mkt pfl liqTok vaultPda tokProg progId mode liqFee s s')) := by
    intro ts tc kb16
    obtain ⟨freshCtx, c1, hc1, kc1⟩ := bind_ok_elim kb16
    obtain ⟨_, c2, hc2, kc2⟩ := bind_ok_elim kc1; have hsc2 := storeU64_ok_pure hc2
    obtain ⟨_, c3, hc3, kc3⟩ := bind_ok_elim kc2; have hsc3 := storeU64_ok_pure hc3
    obtain ⟨_, c4, hc4, kc4⟩ := bind_ok_elim kc3; have hsc4 := storeU64_ok_pure hc4
    obtain ⟨_, c5, hc5, kc5⟩ := bind_ok_elim kc4; have hsc5 := storeU64_ok_pure hc5
    obtain ⟨_, c6, hc6, kc6⟩ := bind_ok_elim kc5; have hsc6 := storeU64_ok_pure hc6
    obtain ⟨_, c7, hc7, kc7⟩ := bind_ok_elim kc6
    obtain ⟨availCap, c8, hc8, kc8⟩ := bind_ok_elim kc7; have ⟨hAvEq, _, _, hsc8⟩ := checkedAdd64_ok_pure hc8; subst c8
    obtain ⟨eq, c9, hc9, kc9⟩ := bind_ok_elim kc8; have ⟨_, _, _, hsc9⟩ := checkedAdd64_ok_pure hc9; subst c9
    obtain ⟨_, c10, hc10, kc10⟩ := bind_ok_elim kc9; have ⟨_, hsc10⟩ := require_ok_elim hc10; subst c10
    obtain ⟨markP, c11, hc11, kc11⟩ := bind_ok_elim kc10; have ⟨_, hsc11⟩ := loadU64_ok_pure hc11; subst c11
    obtain ⟨adlSide, c12, hc12, kc12⟩ := bind_ok_elim kc11; have ⟨_, hsc12⟩ := loadU64_ok_pure hc12; subst c12
    obtain ⟨closeEff, c13, hc13, kc13⟩ := bind_ok_elim kc12
    obtain ⟨notional, c14, hc14, kc14⟩ := bind_ok_elim kc13
    obtain ⟨liqBps, c15, hc15, kc15⟩ := bind_ok_elim kc14; have ⟨_, hsc15⟩ := loadU64_ok_pure hc15; subst c15
    obtain ⟨maxFee, c16, hc16, kc16⟩ := bind_ok_elim kc15
    let deficit := if legMm > eq then legMm - eq else 0
    let feeFloor := maxFee >>> 2
    let targetFee := if shortfall > 0 then maxFee else let g := if deficit > feeFloor then deficit else feeFloor; if g < maxFee then g else maxFee
    let liqFee := if targetFee < availCap then targetFee else availCap
    refine ⟨liqFee, fun hL hTpBuf hTpD hTpM hTpP => ?_⟩
    -- Prove `KernelRel1 d m p s c16` AND stack bounds on `c16`:
    have ⟨hRb10, hSpB10⟩ := compiled_settleAndRefreshLeg_rel hL hSlotLt (by omega) (Nat.le_trans hUb1.stackLe hSpHi) hb10
    have hRb10Full : KernelRel1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) s b10 :=
      (KernelRel1.of_accUnchanged hL hUb1).trans hRb10
    have hSpB10Hi : b10.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hRb10Full.stackLe hSpHi
    have hSpB10Lo : 2400 ≤ b10.stackSp.toNat := by omega
    have hAl8  : (((8 : UInt64) + 7) &&& (18446744073709551608 : UInt64)).toNat = 8 := by decide
    have hAl40 : (((40 : UInt64) + 7) &&& (18446744073709551608 : UInt64)).toNat = 40 := by decide
    have hHi : STACK_MEM_HI.toNat = 0x300000000 := rfl; have hLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have h0n : (0 : UInt64).toNat = 0 := rfl
    have ⟨hUb15, hMaEq⟩ := stackAlloc_ok_accUnchanged (by omega) hb15
    have hSpB15Lo : 2392 ≤ b15.stackSp.toNat := by
      unfold stackAlloc rawStackAlloc at hb15; dsimp only at hb15; cases hb15
      change 2392 ≤ (b10.stackSp - _).toNat; rw [u64_sub_toNat_noWrap' b10.stackSp _ (by omega), hAl8]; omega
    have hUb16 : AccMemUnchanged b10 b16 := by
      rw [hsb16, hMaEq]; apply hUb15.trans
      have := u64_add_toNat_noWrap b15.stackSp 0 (by have := hUb15.stackLe; omega)
      exact writeU64_below_accMemLo_accUnchanged b15 _ _ (by have := hUb15.stackLe; omega)
    have hSpB16 : b16.stackSp = b15.stackSp := by rw [hsb16]; rfl
    have ⟨hUc1, hFcEq⟩ := stackAlloc_ok_accUnchanged (by rw [hSpB16]; omega) hc1
    have hSpC1Lo : 2352 ≤ c1.stackSp.toNat := by
      unfold stackAlloc rawStackAlloc at hc1; dsimp only at hc1; cases hc1
      change 2352 ≤ (b16.stackSp - _).toNat; rw [u64_sub_toNat_noWrap' b16.stackSp _ (by rw [hSpB16]; omega), hAl40, hSpB16]; omega
    have hSpC1Hi : c1.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hUc1.stackLe (Nat.le_trans hUb16.stackLe hSpB10Hi)
    have hWrFc : ∀ (st : SvmState) (off v : UInt64), off.toNat + 8 ≤ 40 → AccMemUnchanged st (st.writeU64 (freshCtx + off) v) :=
      fun st off v ho => by
        rw [hFcEq]; have := u64_add_toNat_noWrap c1.stackSp off (by omega)
        exact writeU64_below_accMemLo_accUnchanged st (c1.stackSp + off) v (by omega)
    have hUc6 : AccMemUnchanged b10 c6 := by
      rw [hsc6, hsc5, hsc4, hsc3, hsc2]
      exact ((((((hUb16.trans hUc1).trans (hWrFc c1 0 progId (by decide))).trans
        (hWrFc _ 8 mktArr (by decide))).trans (hWrFc _ 16 1 (by decide))).trans
        (hWrFc _ 24 ts (by decide))).trans (hWrFc _ 32 tc (by decide)))
    have hSpC6 : c6.stackSp = c1.stackSp := by rw [hsc6, hsc5, hsc4, hsc3, hsc2]; rfl
    have hM8 : (MAX_LEGS - 0).toNat = 8 := by decide
    have ⟨hUc7, hSpC7⟩ := checkAllLegsFreshLoop_ok_accUnchanged _ _ _ 0 false (by rw [hSpC6, hM8]; omega) (by rw [hSpC6]; exact hSpC1Hi) hc7
    have hSpC7Lo : 2150 ≤ c7.stackSp.toNat := by rw [hSpC6, hM8] at hSpC7; omega
    have hSpC7Hi : c7.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hUc7.stackLe (by rw [hSpC6]; exact hSpC1Hi)
    have ⟨hUc13, _, _⟩ := mulDiv64_ok_accUnchanged (by omega) hSpC7Hi hc13
    have hSpC13 := mulDiv64_stack_drop (by omega) hc13
    have ⟨hUc14, _, _⟩ := mulDiv64Ceil_ok_accUnchanged (by omega) (Nat.le_trans hUc13.stackLe hSpC7Hi) hc14
    have hSpC14 := mulDiv64Ceil_stack_drop (by omega) hc14
    have ⟨hUc16, _, _⟩ := mulDiv64_ok_accUnchanged (by omega) (Nat.le_trans hUc14.stackLe (Nat.le_trans hUc13.stackLe hSpC7Hi)) hc16
    have hSpC16 := mulDiv64_stack_drop (by omega) hc16
    have hUb10C16 : AccMemUnchanged b10 c16 := (((hUc6.trans hUc7).trans hUc13).trans hUc14).trans hUc16
    have hSpC16Lo : 2100 ≤ c16.stackSp.toNat := by omega
    have hSpC16Hi : c16.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hUb10C16.stackLe hSpB10Hi
    -- Step past optional `if remRaw > 0`:
    have hAfterRem : ∀ (d0 : SvmState), AccMemUnchanged b10 d0 → 2000 ≤ d0.stackSp.toNat → d0.stackSp.toNat ≤ STACK_MEM_HI.toNat →
        (do
          if liqFee > 0 then
            let feeFree := if liqFee < freeCap then liqFee else freeCap
            let feeLock := liqFee - feeFree
            if feeFree > 0 then
              storeU64 (AccountView.dataPtr pfl) PflOff.capital (freeCap - feeFree)
            if feeLock > 0 then
              storeU64 (legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.lockedMm (legLock - feeLock)
              subU64At (AccountView.dataPtr pfl) PflOff.totalLockedMm feeLock
            subU64At (AccountView.dataPtr dex) DexOff.totalCapital liqFee
            subU64At (AccountView.dataPtr dex) DexOff.vaultBalance liqFee
            let dec  ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
            let bump ← loadU8 (AccountView.dataPtr dex) DexOff.vaultBump
            tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec
              TAG_DEX_VAULT (AccountView.keyPtr dex) bump
          if mode == 1 then
            SolanaM.require (shortfall == 0) PErr.insufficientMargin
            SolanaM.require (n >= 9) Err.notEnoughAccountKeys
            let liqPfl   ← AccountView.nextCursor tokProg
            let liqOwner ← AccountView.nextCursor liqPfl
            requireNonDup liqPfl; requireNonDup liqOwner
            requireSigner liqOwner; requireWritable liqPfl
            requireKeyNe (AccountView.keyPtr pfl) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
            checkOwnedMagic liqPfl progId PflOff.size MAGIC_PORTFOLIO
            let lData := AccountView.dataPtr liqPfl
            requireKeyEq (AccountView.keyPtr dex)      (lData + PflOff.dex)   PErr.dexMismatch
            requireKeyEq (AccountView.keyPtr liqOwner) (lData + PflOff.owner) PErr.ownerMismatch
            let oiSide ← loadU64 (AccountView.dataPtr mkt) (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)
            SolanaM.require (oiSide > 0) PErr.adlHaircutActive
            let liqSlot ← Program.findOrAllocLegSlot lData (AccountView.keyPtr mkt) mid
            let liqLp := legPtrAt lData liqSlot
            let liqSide ← loadU8 liqLp LegOff.side
            SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
            let _ ← Program.settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt) lData liqSlot curSlot false false
            if liqSide == SIDE_FLAT then
              storeU8  liqLp LegOff.side side
              storeU64 liqLp LegOff.entryK (← loadU64 (AccountView.dataPtr mkt) (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
              addU64At (AccountView.dataPtr mkt) MktOff.activeLegs 1
            addU64At liqLp LegOff.rawBasis rawClose
            Program.syncLegMargins (AccountView.dataPtr mkt) lData liqSlot curSlot
            Program.requirePortfolioIm lData freshCtx curSlot
          else
            let oiL ← loadU64 (AccountView.dataPtr mkt) MktOff.oiLong
            let oiS ← loadU64 (AccountView.dataPtr mkt) MktOff.oiShort
            let rL  ← loadU64 (AccountView.dataPtr mkt) MktOff.rawBasisLong
            let rS  ← loadU64 (AccountView.dataPtr mkt) MktOff.rawBasisShort
            let minOi := if oiL < oiS then oiL else oiS
            let oiSide  := if side == SIDE_LONG then oiL else oiS
            let rawSide := if side == SIDE_LONG then rL  else rS
            let effProp ← Program.proportionalOiForRawU64 rawClose oiSide rawSide
            let mut eff := if effProp < minOi then effProp else minOi
            let rL' ← checkedSub64 rL (if side == SIDE_LONG  then rawClose else 0)
            let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
            if eff < minOi then
              let remOi := minOi - eff
              if (rL' > 0 && (← Program.deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← Program.deriveAdlU64 remOi rS') == 0) then
                eff := minOi
            let oiL' := oiL - eff
            let oiS' := oiS - eff
            SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
            storeU64 (AccountView.dataPtr mkt) MktOff.oiLong oiL'
            storeU64 (AccountView.dataPtr mkt) MktOff.oiShort oiS'
            storeU64 (AccountView.dataPtr mkt) MktOff.rawBasisLong rL'
            storeU64 (AccountView.dataPtr mkt) MktOff.rawBasisShort rS'
            storeU64 (AccountView.dataPtr mkt) MktOff.adlLong  (← Program.deriveAdlU64 oiL' rL')
            storeU64 (AccountView.dataPtr mkt) MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
            if rL' == 0 && rS' == 0 && (← loadU64 (AccountView.dataPtr mkt) MktOff.totalPosPnl) == 0 then
              storeU8 (AccountView.dataPtr mkt) MktOff.deficitMode 0
          let lp := legPtrAt (AccountView.dataPtr pfl) slotIdx
          storeU64 lp LegOff.rawBasis remRaw
          if remRaw == 0 then
            storeU8 lp LegOff.side SIDE_FLAT
            subU64At (AccountView.dataPtr mkt) MktOff.activeLegs 1
          Program.syncLegMargins (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx curSlot
          Program.freeLegIfEmpty (AccountView.dataPtr pfl) slotIdx
          log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall) d0 = .ok () s' →
        Op12TokAcc dex mkt pfl vaultPda liqTok liqFee s ∧
        ((liqFee > 0 → Op12TokDisj dex mkt pfl vaultPda liqTok) →
         Op12BodyExt n dex mkt pfl liqTok vaultPda tokProg progId mode liqFee s s') := by
      intro d0 hUd0 hSpD0Lo hSpD0Hi kd0
      have hRd0 : KernelRel1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) s d0 :=
        hRb10Full.trans (KernelRel1.of_accUnchanged hL hUd0)
      have hTpK := validAccBuf_keyPtr hTpBuf
      have h208 : DexOff.size.toNat = 208 := rfl; have h416 : MktOff.size.toNat = 416 := rfl
      have h976 : PflOff.size.toNat = 976 := rfl; have h165 : SPL_TOKEN_SIZE.toNat = 165 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
      have h64 : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
      -- Step past `if liqFee > 0` to state `e0`:
      have hAfterFee : ∀ (e0 : SvmState),
          1400 ≤ e0.stackSp.toNat → e0.stackSp.toNat ≤ STACK_MEM_HI.toNat →
          (liqFee > 0 → Op12TokDisj dex mkt pfl vaultPda liqTok) →
          (liqFee > 0 → liqFee.toNat ≤ splBalance s vaultPda ∧ splBalance e0 vaultPda = splBalance s vaultPda - liqFee.toNat ∧ splBalance s liqTok ≤ splBalance e0 liqTok) →
          Op12PdaOk dex mkt pfl vaultPda liqFee s →
          liqFee.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat →
          (e0.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat =
            (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat - liqFee.toNat →
          dexFiveSum e0 (AccountView.dataPtr dex) = dexFiveSum s (AccountView.dataPtr dex) - liqFee.toNat →
          (e0.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat + pflCap s (AccountView.dataPtr pfl) =
            (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat + pflCap e0 (AccountView.dataPtr pfl) →
          (e0.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat + mktIns s (AccountView.dataPtr mkt) =
            (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat + mktIns e0 (AccountView.dataPtr mkt) →
          (e0.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat + mktRes s (AccountView.dataPtr mkt) =
            (s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat + mktRes e0 (AccountView.dataPtr mkt) →
          (e0.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat + mktRew s (AccountView.dataPtr mkt) =
            (s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat + mktRew e0 (AccountView.dataPtr mkt) →
          e0.readU32 (AccountView.dataPtr dex + DexOff.magic) = s.readU32 (AccountView.dataPtr dex + DexOff.magic) →
          readPubkey e0 (AccountView.dataPtr dex + DexOff.quoteMint) = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint) →
          readPubkey e0 (AccountView.dataPtr dex + DexOff.vaultPda)  = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) →
          readPubkey e0 (AccountView.dataPtr dex + DexOff.feeVault)  = readPubkey s (AccountView.dataPtr dex + DexOff.feeVault) →
          MktMetaEq (AccountView.dataPtr mkt) s e0 →
          PflMetaEq (AccountView.dataPtr pfl) s e0 →
          MktInsPres (AccountView.dataPtr mkt) s e0 →
          (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
            ¬ inSpan (AccountView.dataPtr dex) DexOff.size a →
            ¬ inSpan (AccountView.dataPtr mkt) MktOff.size a →
            ¬ inSpan (AccountView.dataPtr pfl) PflOff.size a →
            (liqFee = 0 ∨ (¬ inSpan (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF) 8 a ∧
                           ¬ inSpan (AccountView.dataPtr liqTok + SPL_TOKEN_AMOUNT_OFF) 8 a)) →
            e0.mem a = s.mem a) →
          (do
            if mode == 1 then
              SolanaM.require (shortfall == 0) PErr.insufficientMargin
              SolanaM.require (n >= 9) Err.notEnoughAccountKeys
              let liqPfl   ← AccountView.nextCursor tokProg
              let liqOwner ← AccountView.nextCursor liqPfl
              requireNonDup liqPfl; requireNonDup liqOwner
              requireSigner liqOwner; requireWritable liqPfl
              requireKeyNe (AccountView.keyPtr pfl) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
              checkOwnedMagic liqPfl progId PflOff.size MAGIC_PORTFOLIO
              let lData := AccountView.dataPtr liqPfl
              requireKeyEq (AccountView.keyPtr dex)      (lData + PflOff.dex)   PErr.dexMismatch
              requireKeyEq (AccountView.keyPtr liqOwner) (lData + PflOff.owner) PErr.ownerMismatch
              let oiSide ← loadU64 (AccountView.dataPtr mkt) (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)
              SolanaM.require (oiSide > 0) PErr.adlHaircutActive
              let liqSlot ← Program.findOrAllocLegSlot lData (AccountView.keyPtr mkt) mid
              let liqLp := legPtrAt lData liqSlot
              let liqSide ← loadU8 liqLp LegOff.side
              SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
              let _ ← Program.settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt) lData liqSlot curSlot false false
              if liqSide == SIDE_FLAT then
                storeU8  liqLp LegOff.side side
                storeU64 liqLp LegOff.entryK (← loadU64 (AccountView.dataPtr mkt) (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
                addU64At (AccountView.dataPtr mkt) MktOff.activeLegs 1
              addU64At liqLp LegOff.rawBasis rawClose
              Program.syncLegMargins (AccountView.dataPtr mkt) lData liqSlot curSlot
              Program.requirePortfolioIm lData freshCtx curSlot
            else
              let oiL ← loadU64 (AccountView.dataPtr mkt) MktOff.oiLong
              let oiS ← loadU64 (AccountView.dataPtr mkt) MktOff.oiShort
              let rL  ← loadU64 (AccountView.dataPtr mkt) MktOff.rawBasisLong
              let rS  ← loadU64 (AccountView.dataPtr mkt) MktOff.rawBasisShort
              let minOi := if oiL < oiS then oiL else oiS
              let oiSide  := if side == SIDE_LONG then oiL else oiS
              let rawSide := if side == SIDE_LONG then rL  else rS
              let effProp ← Program.proportionalOiForRawU64 rawClose oiSide rawSide
              let mut eff := if effProp < minOi then effProp else minOi
              let rL' ← checkedSub64 rL (if side == SIDE_LONG  then rawClose else 0)
              let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
              if eff < minOi then
                let remOi := minOi - eff
                if (rL' > 0 && (← Program.deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← Program.deriveAdlU64 remOi rS') == 0) then
                  eff := minOi
              let oiL' := oiL - eff
              let oiS' := oiS - eff
              SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
              storeU64 (AccountView.dataPtr mkt) MktOff.oiLong oiL'
              storeU64 (AccountView.dataPtr mkt) MktOff.oiShort oiS'
              storeU64 (AccountView.dataPtr mkt) MktOff.rawBasisLong rL'
              storeU64 (AccountView.dataPtr mkt) MktOff.rawBasisShort rS'
              storeU64 (AccountView.dataPtr mkt) MktOff.adlLong  (← Program.deriveAdlU64 oiL' rL')
              storeU64 (AccountView.dataPtr mkt) MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
              if rL' == 0 && rS' == 0 && (← loadU64 (AccountView.dataPtr mkt) MktOff.totalPosPnl) == 0 then
                storeU8 (AccountView.dataPtr mkt) MktOff.deficitMode 0
            let lp := legPtrAt (AccountView.dataPtr pfl) slotIdx
            storeU64 lp LegOff.rawBasis remRaw
            if remRaw == 0 then
              storeU8 lp LegOff.side SIDE_FLAT
              subU64At (AccountView.dataPtr mkt) MktOff.activeLegs 1
            Program.syncLegMargins (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx curSlot
            Program.freeLegIfEmpty (AccountView.dataPtr pfl) slotIdx
            log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall) e0 = .ok () s' →
          Op12BodyExt n dex mkt pfl liqTok vaultPda tokProg progId mode liqFee s s' := by
        intro e0 hSpE0Lo hSpE0Hi hTokDisj hSplPosE0 hPdaE0 hFeeLeV hVE0 hFiveE0 hCapE0 hInsE0 hResE0 hRewE0 hMagE0 hQmE0 hVpE0 hFvE0 hMmE0 hPmE0 hMktInsE0 hOutE0 ke0
        by_cases hm1 : (mode == 1) = true
        · have hM1Eq : mode = 1 := beq_iff_eq.mp hm1
          replace ke0 := ops12_ite_true hm1 ke0
          obtain ⟨_, f1, hf1, kf1⟩ := bind_ok_elim ke0; have ⟨_, hsf1⟩ := require_ok_elim hf1; subst f1
          obtain ⟨_, f2, hf2, kf2⟩ := bind_ok_elim kf1; have ⟨hn9B, hsf2⟩ := require_ok_elim hf2; subst f2
          have hn9 : 9 ≤ n.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hn9B)
          obtain ⟨liqPfl, f3, hf3, kf3⟩ := bind_ok_elim kf2; have hsf3 := nextCursor_ok_pure hf3; subst f3
          obtain ⟨liqOwner, f4, hf4, kf4⟩ := bind_ok_elim kf3; have hsf4 := nextCursor_ok_pure hf4; subst f4
          obtain ⟨_, f5, hf5, kf5⟩ := bind_ok_elim kf4; rw [requireNonDup_ok_pure hf5] at kf5
          obtain ⟨_, f6, hf6, kf6⟩ := bind_ok_elim kf5; rw [requireNonDup_ok_pure hf6] at kf6
          obtain ⟨_, f7, hf7, kf7⟩ := bind_ok_elim kf6; have ⟨hsf7, hLoSigE0⟩ := requireSigner_ok_pure hf7; subst f7
          obtain ⟨_, f8, hf8, kf8⟩ := bind_ok_elim kf7; rw [requireWritable_ok_pure hf8] at kf8
          obtain ⟨_, f9, hf9, kf9⟩ := bind_ok_elim kf8; have ⟨hsf9, hPflNeLpE0⟩ := requireKeyNe_ok_pure hf9; subst f9
          obtain ⟨_, f10, hf10, kf10⟩ := bind_ok_elim kf9
          have ⟨hsf10, hLpOwnE0, hLpLenE0, hLpMagE0⟩ := checkOwnedMagic_ok_pure hf10; subst f10
          obtain ⟨_, f11, hf11, kf11⟩ := bind_ok_elim kf10; have ⟨hsf11, hLpDexE0⟩ := requireKeyEq_ok_pure hf11; subst f11
          obtain ⟨_, f12, hf12, kf12⟩ := bind_ok_elim kf11; have ⟨hsf12, hLpOwnKeyE0⟩ := requireKeyEq_ok_pure hf12; subst f12
          obtain ⟨oiSide, f13, hf13, kf13⟩ := bind_ok_elim kf12; have ⟨_, hsf13⟩ := loadU64_ok_pure hf13; subst f13
          obtain ⟨_, f14, hf14, kf14⟩ := bind_ok_elim kf13; have ⟨_, hsf14⟩ := require_ok_elim hf14; subst f14
          obtain ⟨liqSlot, f15, hf15, kf15⟩ := bind_ok_elim kf14
          obtain ⟨liqSide, f16, hf16, kf16⟩ := bind_ok_elim kf15; have ⟨_, hsf16⟩ := loadU8_ok_pure hf16; subst f16
          obtain ⟨_, f17, hf17, kf17⟩ := bind_ok_elim kf16; have ⟨_, hsf17⟩ := require_ok_elim hf17; subst f17
          obtain ⟨_, f18, hf18, kf18⟩ := bind_ok_elim kf17
          refine ⟨fun h0' => by rw [hM1Eq] at h0'; exact absurd h0' (by decide),
            fun _ hTpHD hTpHM hTpHP hTpHTok => ?_⟩
          have hE0Hdr : ∀ (acc : Ptr), ValidAccBuf acc 0 →
              spansDisjoint acc 88 (AccountView.dataPtr dex) DexOff.size →
              spansDisjoint acc 88 (AccountView.dataPtr mkt) MktOff.size →
              spansDisjoint acc 88 (AccountView.dataPtr pfl) PflOff.size →
              (liqFee > 0 → spansDisjoint acc 88 (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE ∧
                            spansDisjoint acc 88 (AccountView.dataPtr liqTok) SPL_TOKEN_SIZE) →
              ∀ a : UInt64, inSpan acc 88 a → e0.mem a = s.mem a := by
            intro acc hB hD hM hP hTokAcc a ha
            have h88 : (88 : UInt64).toNat = 88 := rfl
            exact hOutE0 a (by unfold inSpan at ha; have := hB.1; omega)
              (spansDisjoint_not_inSpan' hD ha) (spansDisjoint_not_inSpan' hM ha) (spansDisjoint_not_inSpan' hP ha)
              (if hf0 : liqFee = 0 then Or.inl hf0 else
                let hfGt : liqFee > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero (fun h => hf0 (u64_eq_of_toNat h)))
                let ⟨hVBuf, hLtBuf, _⟩ := hTokDisj hfGt
                let hVD := validAccBuf_dataPtr hVBuf; let hLtD := validAccBuf_dataPtr hLtBuf
                let ⟨hV, hLt⟩ := hTokAcc hfGt
                Or.inr ⟨fun hin => spansDisjoint_not_inSpan' hV ha (inSpan_sub_offset hVD.2.2 (by decide) hin),
                        fun hin => spansDisjoint_not_inSpan' hLt ha (inSpan_sub_offset hLtD.2.2 (by decide) hin)⟩)
          have hNcTpS : AccountView.nextCursor tokProg s = .ok liqPfl s := by
            have h88 : (88 : UInt64).toNat = 88 := rfl
            exact nextCursor_eq_of_memAbove hTpBuf
              (fun a ha1 ha2 => hE0Hdr tokProg hTpBuf hTpHD hTpHM hTpHP hTpHTok a ⟨ha1, by rw [h88]; exact ha2⟩) hf3
          refine ⟨hn9, liqPfl, liqOwner, hNcTpS, ?_, fun hLpBuf hLpHD hLpHM hLpHP hLpDD hLpDM hLpDP hLoBuf hLoHD hLoHM hLoHP hLpTok hProgHi hDexKHi hPflKHi hKeysOut => ?_⟩
          · intro hLpBuf0 hLpHD hLpHM hLpHP hLpHTok hProgHi hPflKHi hKeysOut0
            have h88 : (88 : UInt64).toNat = 88 := rfl
            have hLpHdrEq := hE0Hdr liqPfl hLpBuf0 hLpHD hLpHM hLpHP hLpHTok
            have hNcLpS : AccountView.nextCursor liqPfl s = .ok liqOwner s :=
              nextCursor_eq_of_memAbove hLpBuf0 (fun a ha1 ha2 => hLpHdrEq a ⟨ha1, by rw [h88]; exact ha2⟩) hf4
            have hLpKeyEq : readPubkey e0 (AccountView.keyPtr liqPfl) = readPubkey s (AccountView.keyPtr liqPfl) := by
              have := validAccBuf_keyPtr hLpBuf0
              exact readPubkey_eq_of_mem_span_pure e0 s _ (by have := hLpBuf0.2; omega) (fun a h1 h2 => hLpHdrEq a ⟨by omega, by omega⟩)
            have hLpOwnEq : readPubkey e0 (AccountView.ownerPtr liqPfl) = readPubkey s (AccountView.ownerPtr liqPfl) := by
              have : ABI.accOwnerOffset.toNat = 40 := rfl; have := u64_add_toNat_noWrap liqPfl ABI.accOwnerOffset (by have := hLpBuf0.2; omega)
              unfold AccountView.ownerPtr
              exact readPubkey_eq_of_mem_span_pure e0 s _ (by have := hLpBuf0.2; omega) (fun a h1 h2 => hLpHdrEq a ⟨by omega, by omega⟩)
            have hLpLenEq : e0.readU64 (liqPfl + ABI.accDataLenOffset) = s.readU64 (liqPfl + ABI.accDataLenOffset) := by
              have : ABI.accDataLenOffset.toNat = 80 := rfl; have := u64_add_toNat_noWrap liqPfl ABI.accDataLenOffset (by have := hLpBuf0.2; omega)
              exact readU64_eq_of_mem_span_pure e0 s _ (by have := hLpBuf0.2; omega) (fun a h1 h2 => hLpHdrEq a ⟨by omega, by omega⟩)
            have hKeyOut0 : ∀ a, (inSpan progId 32 a ∨ inSpan (AccountView.keyPtr pfl) 32 a) → e0.mem a = s.mem a := by
              intro a ha
              have ⟨hLo', hND', hNM', hNP', hTok'⟩ := hKeysOut0 a ha
              refine hOutE0 a hLo' hND' hNM' hNP' ?_
              rcases hTok' with hf0 | ⟨hNV', hNLt'⟩
              · exact Or.inl hf0
              · by_cases hf0 : liqFee = 0
                · exact Or.inl hf0
                · have hfGt : liqFee > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero (fun h => hf0 (u64_eq_of_toNat h)))
                  have ⟨hVBuf, hLtBuf, _⟩ := hTokDisj hfGt
                  have hVD := validAccBuf_dataPtr hVBuf; have hLtD := validAccBuf_dataPtr hLtBuf
                  exact Or.inr ⟨fun hin => hNV' (inSpan_sub_offset hVD.2.2 (by decide) hin),
                                fun hin => hNLt' (inSpan_sub_offset hLtD.2.2 (by decide) hin)⟩
            have hProgEq : readPubkey e0 progId = readPubkey s progId :=
              readPubkey_eq_of_mem_span_pure e0 s progId hProgHi (fun a h1 h2 => hKeyOut0 a (Or.inl ⟨h1, h2⟩))
            have hPflKEq : readPubkey e0 (AccountView.keyPtr pfl) = readPubkey s (AccountView.keyPtr pfl) :=
              readPubkey_eq_of_mem_span_pure e0 s (AccountView.keyPtr pfl) hPflKHi (fun a h1 h2 => hKeyOut0 a (Or.inr ⟨h1, h2⟩))
            exact ⟨hNcLpS, by rw [← hPflKEq, ← hLpKeyEq]; exact hPflNeLpE0,
              by rw [← hLpOwnEq, ← hProgEq]; exact hLpOwnE0, by rw [← hLpLenEq]; exact hLpLenE0⟩
          have hLpD := validAccBuf_dataPtr hLpBuf
          have hLpBuf0 : ValidAccBuf liqPfl 0 := ⟨hLpBuf.1, by have := hLpBuf.2; omega⟩
          have hL1L : ValidLayout1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr liqPfl) :=
            ⟨hL.dLo, hL.dHi, hL.mLo, hL.mHi, hLpD.2.1, hLpD.2.2, hL.dm, hLpDD.symm, hLpDM.symm⟩
          have hL2 : ValidLayout2 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) (AccountView.dataPtr liqPfl) :=
            ⟨hL, hL1L, hLpDP.symm⟩
          -- Prove `KernelRel2 d m p lData e0 s'`:
          have ⟨hRf15, hLiqSlotLt, hSpF15⟩ := compiled_findOrAllocLegSlot_rel hL1L hf15
          have ⟨hRf18, hSpF18⟩ := compiled_settleAndRefreshLeg_rel hL1L hLiqSlotLt (by rw [hSpF15]; omega) (by rw [hSpF15]; exact hSpE0Hi) hf18
          have hR_e0_f18 : KernelRel2 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) (AccountView.dataPtr liqPfl) e0 f18 :=
            (hRf15.trans hRf18).liftRight hL2
          have hSpF18Lo : 800 ≤ f18.stackSp.toNat := by rw [hSpF15] at hSpF18; omega
          have hSpF18Hi : f18.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hR_e0_f18.stackLe hSpE0Hi
          have hLpL : (legPtrAt (AccountView.dataPtr liqPfl) liqSlot).toNat = (AccountView.dataPtr liqPfl).toNat + 144 + liqSlot.toNat * 104 := by
            unfold legPtrAt
            have hS104 : PflOff.legStride.toNat = 104 := rfl; have hH144 : PflOff.headerSize.toNat = 144 := rfl; have hM8 : MAX_LEGS.toNat = 8 := rfl
            have hm : (liqSlot * PflOff.legStride).toNat = liqSlot.toNat * 104 := by rw [UInt64.toNat_mul, hS104, Nat.mod_eq_of_lt (by omega)]
            have ha1 := u64_add_toNat_noWrap (AccountView.dataPtr liqPfl) PflOff.headerSize (by omega)
            have ha2 := u64_add_toNat_noWrap (AccountView.dataPtr liqPfl + PflOff.headerSize) (liqSlot * PflOff.legStride) (by omega)
            omega
          have hAfterLiqFlat : ∀ (g0 : SvmState),
              KernelRel2 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) (AccountView.dataPtr liqPfl) e0 g0 →
              800 ≤ g0.stackSp.toNat → g0.stackSp.toNat ≤ STACK_MEM_HI.toNat →
              (do
                addU64At (legPtrAt (AccountView.dataPtr liqPfl) liqSlot) LegOff.rawBasis rawClose
                Program.syncLegMargins (AccountView.dataPtr mkt) (AccountView.dataPtr liqPfl) liqSlot curSlot
                Program.requirePortfolioIm (AccountView.dataPtr liqPfl) freshCtx curSlot
                let lp := legPtrAt (AccountView.dataPtr pfl) slotIdx
                storeU64 lp LegOff.rawBasis remRaw
                if remRaw == 0 then
                  storeU8 lp LegOff.side SIDE_FLAT
                  subU64At (AccountView.dataPtr mkt) MktOff.activeLegs 1
                Program.syncLegMargins (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx curSlot
                Program.freeLegIfEmpty (AccountView.dataPtr pfl) slotIdx
                log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall) g0 = .ok () s' →
              KernelRel2 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) (AccountView.dataPtr liqPfl) e0 s' := by
            intro g0 hRg0 hSpG0Lo hSpG0Hi kg0
            obtain ⟨_, g1, hg1, kg1⟩ := bind_ok_elim kg0; have ⟨_, hsg1⟩ := addU64At_ok_pure hg1
            have hRg1 : KernelRel1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr liqPfl) g0 g1 := by
              rw [hsg1]; exact (delta1_write_leg_u64 hL1L g0 liqSlot LegOff.rawBasis _ hLiqSlotLt (by decide)).toRel1 (by omega) (by omega) (by omega) (by omega) (by omega)
            have hSpG1 : g1.stackSp = g0.stackSp := by rw [hsg1]; rfl
            obtain ⟨_, g2, hg2, kg2⟩ := bind_ok_elim kg1
            have ⟨hRg2, hSpG2⟩ := compiled_syncLegMargins_rel hL1L hLiqSlotLt (by rw [hSpG1]; omega) (by rw [hSpG1]; exact hSpG0Hi) hg2
            obtain ⟨_, g3, hg3, kg3⟩ := bind_ok_elim kg2
            have ⟨hUg3, hSpG3⟩ := requirePortfolioIm_ok_accUnchanged (by rw [hSpG1] at hSpG2; omega) (Nat.le_trans hRg2.stackLe (by rw [hSpG1]; exact hSpG0Hi)) hg3
            have hRg3 : KernelRel2 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) (AccountView.dataPtr liqPfl) g2 g3 :=
              KernelRel2.of_accUnchanged hL2 hUg3
            have hTail : KernelRel1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) g3 s' :=
              op12_victim_tail_rel hL hSlotLt (by rw [hSpG1] at hSpG2; omega) (Nat.le_trans hUg3.stackLe (Nat.le_trans hRg2.stackLe (by rw [hSpG1]; exact hSpG0Hi))) kg3
            exact (((hRg0.trans (hRg1.liftRight hL2)).trans (hRg2.liftRight hL2)).trans hRg3).trans (hTail.liftLeft hL2)
          have hR_e0_s' : KernelRel2 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) (AccountView.dataPtr liqPfl) e0 s' := by
            by_cases hFl : (liqSide == SIDE_FLAT) = true
            · replace kf18 := ops12_ite_true hFl kf18
              obtain ⟨_, u1, hu1, ku1⟩ := bind_ok_elim kf18; have hsu1 := storeU8_ok_pure hu1
              obtain ⟨_, u2, hu2, ku2⟩ := bind_ok_elim ku1; have ⟨_, hsu2⟩ := loadU64_ok_pure hu2; subst u2
              obtain ⟨_, u3, hu3, ku3⟩ := bind_ok_elim ku2; have hsu3 := storeU64_ok_pure hu3
              obtain ⟨_, u4, hu4, ku4⟩ := bind_ok_elim ku3; have ⟨_, hsu4⟩ := addU64At_ok_pure hu4
              have hRu1 : KernelRel1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr liqPfl) f18 u1 := by
                rw [hsu1]; exact (delta1_write_leg_u8 hL1L f18 liqSlot LegOff.side side hLiqSlotLt (by decide)).toRel1 (by omega) (by omega) (by omega) (by omega) (by omega)
              have hRu3 : KernelRel1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr liqPfl) u1 u3 := by
                rw [hsu3]; exact (delta1_write_leg_u64 hL1L u1 liqSlot LegOff.entryK _ hLiqSlotLt (by decide)).toRel1 (by omega) (by omega) (by omega) (by omega) (by omega)
              have hRu4 : KernelRel1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr liqPfl) u3 u4 := by
                rw [hsu4]; exact (delta1_of_mkt_neutral hL1L u3 MktOff.activeLegs _).toRel1 (by omega) (by omega) (by omega) (by omega) (by omega)
              have hSpU4 : u4.stackSp = f18.stackSp := by rw [hsu4, hsu3, hsu1]; rfl
              exact hAfterLiqFlat u4 (hR_e0_f18.trans (((hRu1.trans hRu3).trans hRu4).liftRight hL2)) (by rw [hSpU4]; omega) (by rw [hSpU4]; exact hSpF18Hi) ku4
            · replace kf18 := ops12_ite_false hFl kf18
              exact hAfterLiqFlat f18 hR_e0_f18 hSpF18Lo hSpF18Hi kf18
          -- Transport `liqPfl`/`liqOwner` properties from `e0` back to `s` & compose `e0` with `hR_e0_s'`!
          have h88 : (88 : UInt64).toNat = 88 := rfl
          have hLpDataEq : memEqRange e0.mem s.mem (AccountView.dataPtr liqPfl) PflOff.size := fun a ha =>
            hOutE0 a (by unfold inSpan at ha; omega)
              (spansDisjoint_not_inSpan' hLpDD ha) (spansDisjoint_not_inSpan' hLpDM ha) (spansDisjoint_not_inSpan' hLpDP ha)
              (if hf0 : liqFee = 0 then Or.inl hf0 else
                let hfGt : liqFee > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero (fun h => hf0 (u64_eq_of_toNat h)))
                let ⟨hVBuf, hLtBuf, _⟩ := hTokDisj hfGt
                let hVD := validAccBuf_dataPtr hVBuf; let hLtD := validAccBuf_dataPtr hLtBuf
                let ⟨_, _, hLpDV, hLpDLt, _, _⟩ := hLpTok hfGt
                Or.inr ⟨fun hin => spansDisjoint_not_inSpan' hLpDV ha (inSpan_sub_offset hVD.2.2 (by decide) hin),
                        fun hin => spansDisjoint_not_inSpan' hLpDLt ha (inSpan_sub_offset hLtD.2.2 (by decide) hin)⟩)
          have hLpCapE0 : pflCap e0 (AccountView.dataPtr liqPfl) = pflCap s (AccountView.dataPtr liqPfl) := by
            unfold pflCap
            rw [readU64_eq_of_memEqRange e0 s rfl rfl hLpDataEq hLpD.2.2 (by decide),
                readU64_eq_of_memEqRange e0 s rfl rfl hLpDataEq hLpD.2.2 (by decide)]
          have hSplMode1 : liqFee > 0 → liqFee.toNat ≤ splBalance s vaultPda ∧ splBalance s' vaultPda = splBalance s vaultPda - liqFee.toNat ∧ splBalance s liqTok ≤ splBalance s' liqTok := by
            intro hfGt
            have ⟨hVBuf, hLtBuf, hDV, hDLt, hMV, hMLt, hPV, hPLt⟩ := hTokDisj hfGt
            have hVD := validAccBuf_dataPtr hVBuf; have hLtD := validAccBuf_dataPtr hLtBuf
            have ⟨_, _, hLpDV, hLpDLt, _, _⟩ := hLpTok hfGt
            have ⟨hLeVp, hVpE0', hLtGeE0'⟩ := hSplPosE0 hfGt
            have hSplS' : splBalance s' vaultPda = splBalance e0 vaultPda := by
              unfold splBalance; apply congrArg UInt64.toNat
              have hva := u64_add_toNat_noWrap (AccountView.dataPtr vaultPda) SPL_TOKEN_AMOUNT_OFF (by omega)
              exact readU64_eq_of_mem_span_pure s' e0 _ (by omega) (fun a h1 h2 => by
                have hInV : inSpan (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE a := ⟨by omega, by omega⟩
                exact hR_e0_s'.memOutside a (by omega) (spansDisjoint_not_inSpan' hDV.symm hInV)
                  (spansDisjoint_not_inSpan' hMV.symm hInV) (spansDisjoint_not_inSpan' hPV.symm hInV)
                  (spansDisjoint_not_inSpan' hLpDV.symm hInV))
            have hLtS' : splBalance s' liqTok = splBalance e0 liqTok := by
              unfold splBalance; apply congrArg UInt64.toNat
              have hla := u64_add_toNat_noWrap (AccountView.dataPtr liqTok) SPL_TOKEN_AMOUNT_OFF (by omega)
              exact readU64_eq_of_mem_span_pure s' e0 _ (by omega) (fun a h1 h2 => by
                have hInLt : inSpan (AccountView.dataPtr liqTok) SPL_TOKEN_SIZE a := ⟨by omega, by omega⟩
                exact hR_e0_s'.memOutside a (by omega) (spansDisjoint_not_inSpan' hDLt.symm hInLt)
                  (spansDisjoint_not_inSpan' hMLt.symm hInLt) (spansDisjoint_not_inSpan' hPLt.symm hInLt)
                  (spansDisjoint_not_inSpan' hLpDLt.symm hInLt))
            exact ⟨hLeVp, by rw [hSplS', hVpE0'], by rw [hLtS']; exact hLtGeE0'⟩
          have hLpHdrEq := hE0Hdr liqPfl hLpBuf0 hLpHD hLpHM hLpHP (fun hfGt => let ⟨a, b, _⟩ := hLpTok hfGt; ⟨a, b⟩)
          have hLoHdrEq := hE0Hdr liqOwner hLoBuf hLoHD hLoHM hLoHP (fun hfGt => let ⟨_, _, _, _, a, b⟩ := hLpTok hfGt; ⟨a, b⟩)
          have hNcLpS : AccountView.nextCursor liqPfl s = .ok liqOwner s :=
            nextCursor_eq_of_memAbove hLpBuf0 (fun a ha1 ha2 => hLpHdrEq a ⟨ha1, by rw [h88]; exact ha2⟩) hf4
          have hLoSigS : s.mem (liqOwner + ABI.accIsSignerOffset) ≠ 0 := by
            have := u64_add_toNat_noWrap liqOwner ABI.accIsSignerOffset (by have := hLoBuf.2; have : ABI.accIsSignerOffset.toNat = 1 := rfl; omega)
            have : ABI.accIsSignerOffset.toNat = 1 := rfl
            rw [← hLoHdrEq (liqOwner + ABI.accIsSignerOffset) ⟨by omega, by omega⟩]; exact hLoSigE0
          have hLoKeyEq : readPubkey e0 (AccountView.keyPtr liqOwner) = readPubkey s (AccountView.keyPtr liqOwner) := by
            have := validAccBuf_keyPtr hLoBuf
            exact readPubkey_eq_of_mem_span_pure e0 s _ (by have := hLoBuf.2; omega) (fun a h1 h2 => hLoHdrEq a ⟨by omega, by omega⟩)
          have hLpKeyEq : readPubkey e0 (AccountView.keyPtr liqPfl) = readPubkey s (AccountView.keyPtr liqPfl) := by
            have := validAccBuf_keyPtr hLpBuf0
            exact readPubkey_eq_of_mem_span_pure e0 s _ (by have := hLpBuf.2; omega) (fun a h1 h2 => hLpHdrEq a ⟨by omega, by omega⟩)
          have hLpOwnEq : readPubkey e0 (AccountView.ownerPtr liqPfl) = readPubkey s (AccountView.ownerPtr liqPfl) := by
            have : ABI.accOwnerOffset.toNat = 40 := rfl; have := u64_add_toNat_noWrap liqPfl ABI.accOwnerOffset (by have := hLpBuf.2; omega)
            unfold AccountView.ownerPtr
            exact readPubkey_eq_of_mem_span_pure e0 s _ (by have := hLpBuf.2; omega) (fun a h1 h2 => hLpHdrEq a ⟨by omega, by omega⟩)
          have hLpLenEq : e0.readU64 (liqPfl + ABI.accDataLenOffset) = s.readU64 (liqPfl + ABI.accDataLenOffset) := by
            have : ABI.accDataLenOffset.toNat = 80 := rfl; have := u64_add_toNat_noWrap liqPfl ABI.accDataLenOffset (by have := hLpBuf.2; omega)
            exact readU64_eq_of_mem_span_pure e0 s _ (by have := hLpBuf.2; omega) (fun a h1 h2 => hLpHdrEq a ⟨by omega, by omega⟩)
          have hLpMagEq : e0.readU32 (AccountView.dataPtr liqPfl) = s.readU32 (AccountView.dataPtr liqPfl) := by
            have h := readU32_eq_of_memEqRange e0 s rfl rfl (off := 0) hLpDataEq hLpD.2.2 (by decide)
            rwa [UInt64.add_zero] at h
          have hLpDexEq : readPubkey e0 (AccountView.dataPtr liqPfl + PflOff.dex) = readPubkey s (AccountView.dataPtr liqPfl + PflOff.dex) := by
            have : PflOff.dex.toNat = 24 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr liqPfl) PflOff.dex (by omega)
            exact readPubkey_eq_of_mem_span_pure e0 s _ (by omega) (fun a h1 h2 => hLpDataEq a ⟨by omega, by omega⟩)
          have hLpOwnDataEq : readPubkey e0 (AccountView.dataPtr liqPfl + PflOff.owner) = readPubkey s (AccountView.dataPtr liqPfl + PflOff.owner) := by
            have : PflOff.owner.toNat = 56 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr liqPfl) PflOff.owner (by omega)
            exact readPubkey_eq_of_mem_span_pure e0 s _ (by omega) (fun a h1 h2 => hLpDataEq a ⟨by omega, by omega⟩)
          have hKeyOutE0 : ∀ a, (inSpan progId 32 a ∨ inSpan (AccountView.keyPtr dex) 32 a ∨ inSpan (AccountView.keyPtr pfl) 32 a) → e0.mem a = s.mem a := by
            intro a ha
            have ⟨hLo', hND', hNM', hNP', hTok'⟩ := hKeysOut a ha
            refine hOutE0 a hLo' hND' hNM' hNP' ?_
            rcases hTok' with hf0 | ⟨hNV', hNLt'⟩
            · exact Or.inl hf0
            · by_cases hf0 : liqFee = 0
              · exact Or.inl hf0
              · have hfGt : liqFee > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero (fun h => hf0 (u64_eq_of_toNat h)))
                have ⟨hVBuf, hLtBuf, _⟩ := hTokDisj hfGt
                have hVD := validAccBuf_dataPtr hVBuf; have hLtD := validAccBuf_dataPtr hLtBuf
                exact Or.inr ⟨fun hin => hNV' (inSpan_sub_offset hVD.2.2 (by decide) hin),
                              fun hin => hNLt' (inSpan_sub_offset hLtD.2.2 (by decide) hin)⟩
          have hProgEq : readPubkey e0 progId = readPubkey s progId :=
            readPubkey_eq_of_mem_span_pure e0 s progId hProgHi (fun a ha1 ha2 => hKeyOutE0 a (Or.inl ⟨ha1, by rw [h32]; exact ha2⟩))
          have hDexKEq : readPubkey e0 (AccountView.keyPtr dex) = readPubkey s (AccountView.keyPtr dex) :=
            readPubkey_eq_of_mem_span_pure e0 s _ hDexKHi (fun a ha1 ha2 => hKeyOutE0 a (Or.inr (Or.inl ⟨ha1, by rw [h32]; exact ha2⟩)))
          have hPflKEq : readPubkey e0 (AccountView.keyPtr pfl) = readPubkey s (AccountView.keyPtr pfl) :=
            readPubkey_eq_of_mem_span_pure e0 s _ hPflKHi (fun a ha1 ha2 => hKeyOutE0 a (Or.inr (Or.inr ⟨ha1, by rw [h32]; exact ha2⟩)))
          have hLpMetaS : PflMetaEq (AccountView.dataPtr liqPfl) s e0 :=
            ⟨by exact (readU32_eq_of_memEqRange e0 s rfl rfl (off := 0) hLpDataEq hLpD.2.2 (by decide)),
             hLpDexEq, hLpOwnDataEq⟩
          refine ⟨hNcLpS, hLoSigS,
            by rw [← hPflKEq, ← hLpKeyEq]; exact hPflNeLpE0,
            by rw [← hLpOwnEq, ← hProgEq]; exact hLpOwnE0,
            by rw [← hLpLenEq]; exact hLpLenE0,
            by rw [← hLpMagEq]; exact hLpMagE0,
            by rw [← hDexKEq, ← hLpDexEq]; exact hLpDexE0,
            by rw [← hLoKeyEq, ← hLpOwnDataEq]; exact hLpOwnKeyE0,
            hSplMode1, hPdaE0, hFeeLeV,
            by rw [hR_e0_s'.dexMeta.2.2.2.2, hVE0],
            by rw [hR_e0_s'.fiveEq, hFiveE0],
            by have := hR_e0_s'.capSync; omega,
            by have := hR_e0_s'.insSync; omega,
            by have := hR_e0_s'.resSync; omega,
            by have := hR_e0_s'.rewSync; omega,
            by rw [hR_e0_s'.dexMeta.1, hMagE0],
            by rw [hR_e0_s'.dexMeta.2.1, hQmE0],
            by rw [hR_e0_s'.dexMeta.2.2.1, hVpE0],
            by rw [hR_e0_s'.dexMeta.2.2.2.1, hFvE0],
            hMmE0.trans hR_e0_s'.mktMeta,
            hPmE0.trans hR_e0_s'.pfl1Meta,
            hLpMetaS.trans hR_e0_s'.pfl2Meta,
            fun a haLo hND hNM hNP hNLp hTok => by
              rw [hR_e0_s'.memOutside a haLo hND hNM hNP hNLp, hOutE0 a haLo hND hNM hNP hTok],
            hMktInsE0.trans hR_e0_s'.mktInsPres⟩
        · replace ke0 := ops12_ite_false hm1 ke0
          have hM0Eq : mode = 0 := by
            have hne1 : mode ≠ 1 := fun h1 => hm1 (beq_iff_eq.mpr h1)
            have hne1n : mode.toNat ≠ 1 := fun h1 => hne1 (by cases mode with | ofBitVec bv => congr 1; exact BitVec.eq_of_toNat_eq h1)
            have h0n : mode.toNat = 0 := by omega
            cases mode with | ofBitVec bv => congr 1; exact BitVec.eq_of_toNat_eq h0n
          have hR_e0_s' : KernelRel1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) e0 s' :=
            op12_mode0_adl_rel hL (by omega) hSpE0Hi ke0 (fun g1 hRg1 hSpG1 kg1 =>
              hRg1.trans (op12_victim_tail_rel hL hSlotLt (by omega) (Nat.le_trans hRg1.stackLe hSpE0Hi) kg1))
          refine ⟨fun _ => ?_, fun h1' => by rw [hM0Eq] at h1'; exact absurd h1' (by decide)⟩
          have hSplMode0 : liqFee > 0 → liqFee.toNat ≤ splBalance s vaultPda ∧ splBalance s' vaultPda = splBalance s vaultPda - liqFee.toNat ∧ splBalance s liqTok ≤ splBalance s' liqTok := by
            intro hfGt
            have ⟨hVBuf, hLtBuf, hDV, hDLt, hMV, hMLt, hPV, hPLt⟩ := hTokDisj hfGt
            have hVD := validAccBuf_dataPtr hVBuf; have hLtD := validAccBuf_dataPtr hLtBuf
            have ⟨hLeVp, hVpE0', hLtGeE0'⟩ := hSplPosE0 hfGt
            have hSplS' : splBalance s' vaultPda = splBalance e0 vaultPda := by
              unfold splBalance; apply congrArg UInt64.toNat
              have hva := u64_add_toNat_noWrap (AccountView.dataPtr vaultPda) SPL_TOKEN_AMOUNT_OFF (by omega)
              exact readU64_eq_of_mem_span_pure s' e0 _ (by omega) (fun a h1 h2 => by
                have hInV : inSpan (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE a := ⟨by omega, by omega⟩
                exact hR_e0_s'.memOutside a (by omega) (spansDisjoint_not_inSpan' hDV.symm hInV)
                  (spansDisjoint_not_inSpan' hMV.symm hInV) (spansDisjoint_not_inSpan' hPV.symm hInV))
            have hLtS' : splBalance s' liqTok = splBalance e0 liqTok := by
              unfold splBalance; apply congrArg UInt64.toNat
              have hla := u64_add_toNat_noWrap (AccountView.dataPtr liqTok) SPL_TOKEN_AMOUNT_OFF (by omega)
              exact readU64_eq_of_mem_span_pure s' e0 _ (by omega) (fun a h1 h2 => by
                have hInLt : inSpan (AccountView.dataPtr liqTok) SPL_TOKEN_SIZE a := ⟨by omega, by omega⟩
                exact hR_e0_s'.memOutside a (by omega) (spansDisjoint_not_inSpan' hDLt.symm hInLt)
                  (spansDisjoint_not_inSpan' hMLt.symm hInLt) (spansDisjoint_not_inSpan' hPLt.symm hInLt))
            exact ⟨hLeVp, by rw [hSplS', hVpE0'], by rw [hLtS']; exact hLtGeE0'⟩
          refine ⟨hSplMode0, hPdaE0, hFeeLeV,
            by rw [hR_e0_s'.dexMeta.2.2.2.2, hVE0],
            by rw [hR_e0_s'.fiveEq, hFiveE0],
            by have := hR_e0_s'.capSync; omega,
            by have := hR_e0_s'.insSync; omega,
            by have := hR_e0_s'.resSync; omega,
            by have := hR_e0_s'.rewSync; omega,
            by rw [hR_e0_s'.dexMeta.1, hMagE0],
            by rw [hR_e0_s'.dexMeta.2.1, hQmE0],
            by rw [hR_e0_s'.dexMeta.2.2.1, hVpE0],
            by rw [hR_e0_s'.dexMeta.2.2.2.1, hFvE0],
            hMmE0.trans hR_e0_s'.mktMeta,
            hPmE0.trans hR_e0_s'.pflMeta,
            fun a haLo hND hNM hNP hTok => by rw [hR_e0_s'.memOutside a haLo hND hNM hNP, hOutE0 a haLo hND hNM hNP hTok],
            hMktInsE0.trans hR_e0_s'.mktInsPres⟩
      -- Branch on `liqFee > 0`:
      by_cases hFeePos : liqFee > 0
      · replace kd0 := ops12_ite_true hFeePos kd0
        let feeFree := if liqFee < freeCap then liqFee else freeCap
        let feeLock := liqFee - feeFree
        have hFfLeFee : feeFree.toNat ≤ liqFee.toNat := by
          dsimp only [feeFree]; split
          · exact Nat.le_refl _
          · rename_i hnot; have : ¬ (liqFee.toNat < freeCap.toNat) := fun h => hnot (UInt64.lt_iff_toNat_lt.mpr h); omega
        have hFfLeFc : feeFree.toNat ≤ freeCap.toNat := by
          dsimp only [feeFree]; split
          · rename_i hlt; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt)
          · exact Nat.le_refl _
        have hFlSum : feeFree.toNat + feeLock.toNat = liqFee.toNat := by
          have := u64_sub_toNat_noWrap' liqFee feeFree hFfLeFee; dsimp only [feeLock]; omega
        have hFcD0 : freeCap = d0.readU64 (AccountView.dataPtr pfl + PflOff.capital) := by
          have hp88 := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.capital (by have := hL.pHi; have : PflOff.capital.toNat = 88 := rfl; omega)
          have : PflOff.capital.toNat = 88 := rfl
          rw [hfc]; exact (hUd0.readU64_eq _ (by have := hL.pLo; omega) (by have := hL.pHi; omega)).symm
        -- Process `if feeFree > 0`, `if feeLock > 0`, `subU64At dex.C`, `subU64At dex.V`, `tokenTransferCheckedSigned`:
        have hAfterPflDeb : ∀ (p2 : SvmState),
            p2.stackSp = d0.stackSp →
            p2.cpiHandler = d0.cpiHandler →
            pflCap p2 (AccountView.dataPtr pfl) + liqFee.toNat = pflCap d0 (AccountView.dataPtr pfl) →
            PflMetaEq (AccountView.dataPtr pfl) d0 p2 →
            (∀ a : UInt64, ¬ inSpan (AccountView.dataPtr pfl) PflOff.size a → p2.mem a = d0.mem a) →
            (do
              subU64At (AccountView.dataPtr dex) DexOff.totalCapital liqFee
              subU64At (AccountView.dataPtr dex) DexOff.vaultBalance liqFee
              let dec  ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
              let bump ← loadU8 (AccountView.dataPtr dex) DexOff.vaultBump
              tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec
                TAG_DEX_VAULT (AccountView.keyPtr dex) bump
              if mode == 1 then
                SolanaM.require (shortfall == 0) PErr.insufficientMargin
                SolanaM.require (n >= 9) Err.notEnoughAccountKeys
                let liqPfl   ← AccountView.nextCursor tokProg
                let liqOwner ← AccountView.nextCursor liqPfl
                requireNonDup liqPfl; requireNonDup liqOwner
                requireSigner liqOwner; requireWritable liqPfl
                requireKeyNe (AccountView.keyPtr pfl) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
                checkOwnedMagic liqPfl progId PflOff.size MAGIC_PORTFOLIO
                let lData := AccountView.dataPtr liqPfl
                requireKeyEq (AccountView.keyPtr dex)      (lData + PflOff.dex)   PErr.dexMismatch
                requireKeyEq (AccountView.keyPtr liqOwner) (lData + PflOff.owner) PErr.ownerMismatch
                let oiSide ← loadU64 (AccountView.dataPtr mkt) (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)
                SolanaM.require (oiSide > 0) PErr.adlHaircutActive
                let liqSlot ← Program.findOrAllocLegSlot lData (AccountView.keyPtr mkt) mid
                let liqLp := legPtrAt lData liqSlot
                let liqSide ← loadU8 liqLp LegOff.side
                SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
                let _ ← Program.settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt) lData liqSlot curSlot false false
                if liqSide == SIDE_FLAT then
                  storeU8  liqLp LegOff.side side
                  storeU64 liqLp LegOff.entryK (← loadU64 (AccountView.dataPtr mkt) (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
                  addU64At (AccountView.dataPtr mkt) MktOff.activeLegs 1
                addU64At liqLp LegOff.rawBasis rawClose
                Program.syncLegMargins (AccountView.dataPtr mkt) lData liqSlot curSlot
                Program.requirePortfolioIm lData freshCtx curSlot
              else
                let oiL ← loadU64 (AccountView.dataPtr mkt) MktOff.oiLong
                let oiS ← loadU64 (AccountView.dataPtr mkt) MktOff.oiShort
                let rL  ← loadU64 (AccountView.dataPtr mkt) MktOff.rawBasisLong
                let rS  ← loadU64 (AccountView.dataPtr mkt) MktOff.rawBasisShort
                let minOi := if oiL < oiS then oiL else oiS
                let oiSide  := if side == SIDE_LONG then oiL else oiS
                let rawSide := if side == SIDE_LONG then rL  else rS
                let effProp ← Program.proportionalOiForRawU64 rawClose oiSide rawSide
                let mut eff := if effProp < minOi then effProp else minOi
                let rL' ← checkedSub64 rL (if side == SIDE_LONG  then rawClose else 0)
                let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
                if eff < minOi then
                  let remOi := minOi - eff
                  if (rL' > 0 && (← Program.deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← Program.deriveAdlU64 remOi rS') == 0) then
                    eff := minOi
                let oiL' := oiL - eff
                let oiS' := oiS - eff
                SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
                storeU64 (AccountView.dataPtr mkt) MktOff.oiLong oiL'
                storeU64 (AccountView.dataPtr mkt) MktOff.oiShort oiS'
                storeU64 (AccountView.dataPtr mkt) MktOff.rawBasisLong rL'
                storeU64 (AccountView.dataPtr mkt) MktOff.rawBasisShort rS'
                storeU64 (AccountView.dataPtr mkt) MktOff.adlLong  (← Program.deriveAdlU64 oiL' rL')
                storeU64 (AccountView.dataPtr mkt) MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
                if rL' == 0 && rS' == 0 && (← loadU64 (AccountView.dataPtr mkt) MktOff.totalPosPnl) == 0 then
                  storeU8 (AccountView.dataPtr mkt) MktOff.deficitMode 0
              let lp := legPtrAt (AccountView.dataPtr pfl) slotIdx
              storeU64 lp LegOff.rawBasis remRaw
              if remRaw == 0 then
                storeU8 lp LegOff.side SIDE_FLAT
                subU64At (AccountView.dataPtr mkt) MktOff.activeLegs 1
              Program.syncLegMargins (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx curSlot
              Program.freeLegIfEmpty (AccountView.dataPtr pfl) slotIdx
              log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall) p2 = .ok () s' →
            Op12TokAcc dex mkt pfl vaultPda liqTok liqFee s ∧
            ((liqFee > 0 → Op12TokDisj dex mkt pfl vaultPda liqTok) →
             Op12BodyExt n dex mkt pfl liqTok vaultPda tokProg progId mode liqFee s s') := by
          intro p2 hSpP2 hCpiP2 hCapP2 hPmP2 hOutP2 kp2
          obtain ⟨_, q1, hq1, kq1⟩ := bind_ok_elim kp2; have ⟨hleC, hsq1⟩ := subU64At_ok_pure hq1
          obtain ⟨_, q2, hq2, kq2⟩ := bind_ok_elim kq1; have ⟨hleV, hsq2⟩ := subU64At_ok_pure hq2
          obtain ⟨dec, q3, hq3, kq3⟩ := bind_ok_elim kq2; have ⟨_, hsq3⟩ := loadU8_ok_pure hq3; subst q3
          obtain ⟨bump, q4, hq4, kq4⟩ := bind_ok_elim kq3; have ⟨_, hsq4⟩ := loadU8_ok_pure hq4; subst q4
          obtain ⟨_, e0, he0, ke0⟩ := bind_ok_elim kq4
          have hP2D : memEqRange p2.mem d0.mem (AccountView.dataPtr dex) DexOff.size := fun a ha =>
            hOutP2 a (spansDisjoint_not_inSpan' hL.dp ha)
          have hQ2Out : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
              ¬ inSpan (AccountView.dataPtr dex) DexOff.size a → ¬ inSpan (AccountView.dataPtr mkt) MktOff.size a →
              ¬ inSpan (AccountView.dataPtr pfl) PflOff.size a → q2.mem a = s.mem a := fun a haLo hND hNM hNP => by
            rw [hsq2, mem_writeU64_of_not_inSpan_base hL.dHi (off := DexOff.vaultBalance) (by decide) hND,
                hsq1, mem_writeU64_of_not_inSpan_base hL.dHi (off := DexOff.totalCapital) (by decide) hND,
                hOutP2 a hNP, hRd0.memOutside a haLo hND hNM hNP]
          have hTokQ2 : readPubkey q2 (AccountView.keyPtr tokProg) = splTokenProgId := by
            rw [← hTokId]; apply readPubkey_eq_of_mem_span_pure q2 s _ (by have := hTpBuf.2; omega)
            intro a ha1 ha2; have hInT : inSpan (AccountView.keyPtr tokProg) 32 a := ⟨by omega, by omega⟩
            exact hQ2Out a (by have := hTpBuf.1; omega)
              (spansDisjoint_not_inSpan' hTpD hInT) (spansDisjoint_not_inSpan' hTpM hInT) (spansDisjoint_not_inSpan' hTpP hInT)
          have hVpNeLt : vaultPda ≠ liqTok := fun heq => hLtNeVp (by rw [heq])
          have hCpiQ2 : q2.cpiHandler = s.cpiHandler := by rw [hsq2, hsq1]; exact hCpiP2.trans hRd0.cpiEq
          have ⟨hLeVpQ2, hVpTokQ2, hLtTokQ2, _, hSpE0Hi', hSpE0Lo', hNeSpl, _⟩ :=
            hSplLaw.2 tokProg vaultPda mint liqTok vaultPda liqFee dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump q2 e0 hCpiQ2 hTokQ2 he0
          refine ⟨fun _ hVp0 hLt0 hVD' hVM' hVP' hLtD' hLtM' hLtP' =>
            ⟨splTokAcc_of_hdr_eq hVp0 (fun a ha => hQ2Out a (by unfold inSpan at ha; have := hVp0.1; omega) (spansDisjoint_not_inSpan' hVD' ha) (spansDisjoint_not_inSpan' hVM' ha) (spansDisjoint_not_inSpan' hVP' ha)) hVpTokQ2,
             splTokAcc_of_hdr_eq hLt0 (fun a ha => hQ2Out a (by unfold inSpan at ha; have := hLt0.1; omega) (spansDisjoint_not_inSpan' hLtD' ha) (spansDisjoint_not_inSpan' hLtM' ha) (spansDisjoint_not_inSpan' hLtP' ha)) hLtTokQ2⟩,
            fun hTokDisj => ?_⟩
          have ⟨hVBuf, hLtBuf, hDV, hDLt, hMV, hMLt, hPV, hPLt⟩ := hTokDisj hFeePos
          have hVD := validAccBuf_dataPtr hVBuf; have hLtD := validAccBuf_dataPtr hLtBuf
          have ⟨hSplE0', hLtE0', hSplMem⟩ := hNeSpl hVpNeLt
          have hLtQ2 : splBalance q2 liqTok = splBalance s liqTok := by
            unfold splBalance; apply congrArg UInt64.toNat
            have hla := u64_add_toNat_noWrap (AccountView.dataPtr liqTok) SPL_TOKEN_AMOUNT_OFF (by omega)
            exact readU64_eq_of_mem_span_pure q2 s _ (by omega) (fun a h1 h2 => by
              have hInLt : inSpan (AccountView.dataPtr liqTok) SPL_TOKEN_SIZE a := ⟨by omega, by omega⟩
              exact hQ2Out a (by omega) (spansDisjoint_not_inSpan' hDLt.symm hInLt)
                (spansDisjoint_not_inSpan' hMLt.symm hInLt) (spansDisjoint_not_inSpan' hPLt.symm hInLt))
          have hLtGeE0 : splBalance s liqTok ≤ splBalance e0 liqTok := by rw [hLtE0', hLtQ2]; exact Nat.le_add_right _ _
          have hPdaE0 : Op12PdaOk dex mkt pfl vaultPda liqFee s := by
            intro _ hDBuf hDisjDkM hDisjDkP dK vK hPdaLaw hOwnV
            have hDk := validAccBuf_keyPtr hDBuf
            have hVoQ2 : readPubkey q2 (AccountView.dataPtr vaultPda + SPL_TOKEN_OWNER_OFF) = vK := by
              rw [← hOwnV]
              have hva := u64_add_toNat_noWrap (AccountView.dataPtr vaultPda) SPL_TOKEN_OWNER_OFF (by have : SPL_TOKEN_OWNER_OFF.toNat = 32 := rfl; omega)
              have : SPL_TOKEN_OWNER_OFF.toNat = 32 := rfl
              apply readPubkey_eq_of_mem_span_pure q2 s _ (by omega)
              intro a h1 h2
              have hInV : inSpan (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE a := ⟨by omega, by omega⟩
              exact hQ2Out a (by omega) (spansDisjoint_not_inSpan' hDV.symm hInV)
                (spansDisjoint_not_inSpan' hMV.symm hInV) (spansDisjoint_not_inSpan' hPV.symm hInV)
            have hDkQ2 : readPubkey q2 (AccountView.keyPtr dex) = readPubkey s (AccountView.keyPtr dex) := by
              apply readPubkey_eq_of_mem_span_pure q2 s _ (by have := hDBuf.2; omega)
              intro a h1 h2
              have hInDk : inSpan (AccountView.keyPtr dex) 32 a := ⟨by omega, by omega⟩
              have hDD' := validAccBuf_dataPtr hDBuf
              exact hQ2Out a (by have := hDBuf.1; omega)
                (fun hin => by unfold inSpan at hin; omega)
                (spansDisjoint_not_inSpan' hDisjDkM hInDk)
                (spansDisjoint_not_inSpan' hDisjDkP hInDk)
            rw [← hDkQ2]
            exact hPdaLaw tokProg vaultPda mint liqTok vaultPda liqFee dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump q2 e0 hCpiQ2 hTokQ2 he0 hVoQ2
          have hSpQ2 : q2.stackSp = d0.stackSp := by rw [hsq2, hsq1]; exact hSpP2
          have hSplQ2 : splBalance q2 vaultPda = splBalance s vaultPda := by
            unfold splBalance; apply congrArg UInt64.toNat
            have hva := u64_add_toNat_noWrap (AccountView.dataPtr vaultPda) SPL_TOKEN_AMOUNT_OFF (by omega)
            exact readU64_eq_of_mem_span_pure q2 s _ (by omega) (fun a h1 h2 => by
              have hInV : inSpan (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE a := ⟨by omega, by omega⟩
              exact hQ2Out a (by omega) (spansDisjoint_not_inSpan' hDV.symm hInV)
                (spansDisjoint_not_inSpan' hMV.symm hInV) (spansDisjoint_not_inSpan' hPV.symm hInV))
          have hE0D : memEqRange e0.mem q2.mem (AccountView.dataPtr dex) DexOff.size := fun a ha =>
            hSplMem a (by unfold inSpan at ha; have := hL.dLo; omega)
              (fun hin => spansDisjoint_not_inSpan' hDV ha (inSpan_sub_offset hVD.2.2 (by decide) hin))
              (fun hin => spansDisjoint_not_inSpan' hDLt ha (inSpan_sub_offset hLtD.2.2 (by decide) hin))
          have hE0M : memEqRange e0.mem d0.mem (AccountView.dataPtr mkt) MktOff.size := fun a ha => by
            rw [hSplMem a (by unfold inSpan at ha; have := hL.mLo; omega)
                  (fun hin => spansDisjoint_not_inSpan' hMV ha (inSpan_sub_offset hVD.2.2 (by decide) hin))
                  (fun hin => spansDisjoint_not_inSpan' hMLt ha (inSpan_sub_offset hLtD.2.2 (by decide) hin)),
                hsq2, mem_writeU64_of_not_inSpan_base hL.dHi (off := DexOff.vaultBalance) (by decide) (spansDisjoint_not_inSpan' hL.dm.symm ha),
                hsq1, mem_writeU64_of_not_inSpan_base hL.dHi (off := DexOff.totalCapital) (by decide) (spansDisjoint_not_inSpan' hL.dm.symm ha),
                hOutP2 a (spansDisjoint_not_inSpan' hL.mp ha)]
          have hE0P : memEqRange e0.mem p2.mem (AccountView.dataPtr pfl) PflOff.size := fun a ha => by
            rw [hSplMem a (by unfold inSpan at ha; have := hL.pLo; omega)
                  (fun hin => spansDisjoint_not_inSpan' hPV ha (inSpan_sub_offset hVD.2.2 (by decide) hin))
                  (fun hin => spansDisjoint_not_inSpan' hPLt ha (inSpan_sub_offset hLtD.2.2 (by decide) hin)),
                hsq2, mem_writeU64_of_not_inSpan_base hL.dHi (off := DexOff.vaultBalance) (by decide) (spansDisjoint_not_inSpan' hL.dp.symm ha),
                hsq1, mem_writeU64_of_not_inSpan_base hL.dHi (off := DexOff.totalCapital) (by decide) (spansDisjoint_not_inSpan' hL.dp.symm ha)]
          have hQ2D64 : ∀ off : UInt64, off.toNat + 8 ≤ 208 → (off.toNat + 8 ≤ 160 ∨ 176 ≤ off.toNat) →
              e0.readU64 (AccountView.dataPtr dex + off) = d0.readU64 (AccountView.dataPtr dex + off) := fun off hfit hd => by
            rw [readU64_eq_of_memEqRange e0 q2 rfl rfl hE0D hL.dHi hfit,
                hsq2, readU64_writeU64_sameAcc_disj q1 (AccountView.dataPtr dex) DexOff.vaultBalance off _ DexOff.size hL.dHi (by decide) hfit (by rcases hd with h | h <;> (have : DexOff.vaultBalance.toNat = 160 := rfl; omega)),
                hsq1, readU64_writeU64_sameAcc_disj p2 (AccountView.dataPtr dex) DexOff.totalCapital off _ DexOff.size hL.dHi (by decide) hfit (by rcases hd with h | h <;> (have : DexOff.totalCapital.toNat = 168 := rfl; omega)),
                readU64_eq_of_memEqRange p2 d0 rfl rfl hP2D hL.dHi hfit]
          have hCE0 : (e0.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat =
              (d0.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat - liqFee.toNat := by
            rw [readU64_eq_of_memEqRange e0 q2 rfl rfl hE0D hL.dHi (by decide),
                hsq2, readU64_writeU64_sameAcc_disj q1 (AccountView.dataPtr dex) DexOff.vaultBalance DexOff.totalCapital _ DexOff.size hL.dHi (by decide) (by decide) (by decide),
                hsq1, readU64_writeU64_same_pure, u64_sub_toNat_noWrap' _ _ hleC,
                readU64_eq_of_memEqRange p2 d0 rfl rfl hP2D hL.dHi (by decide)]
          have hV1Q1 : q1.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) = d0.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) := by
            rw [hsq1, readU64_writeU64_sameAcc_disj p2 (AccountView.dataPtr dex) DexOff.totalCapital DexOff.vaultBalance _ DexOff.size hL.dHi (by decide) (by decide) (by decide),
                readU64_eq_of_memEqRange p2 d0 rfl rfl hP2D hL.dHi (by decide)]
          have hVE0 : (e0.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat =
              (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat - liqFee.toNat := by
            rw [readU64_eq_of_memEqRange e0 q2 rfl rfl hE0D hL.dHi (by decide),
                hsq2, readU64_writeU64_same_pure, u64_sub_toNat_noWrap' _ _ hleV, hV1Q1, hRd0.dexMeta.2.2.2.2]
          have hIE0 := hQ2D64 DexOff.totalInsurance (by decide) (by decide)
          have hRE0 := hQ2D64 DexOff.totalResidual  (by decide) (by decide)
          have hSE0 := hQ2D64 DexOff.totalSurplus   (by decide) (by decide)
          have hFE0 := hQ2D64 DexOff.totalRewards   (by decide) (by decide)
          have hFeeLeC : liqFee.toNat ≤ (d0.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat := by
            rw [← readU64_eq_of_memEqRange p2 d0 rfl rfl hP2D hL.dHi (by decide)]; exact hleC
          have hCapE0P : pflCap e0 (AccountView.dataPtr pfl) = pflCap p2 (AccountView.dataPtr pfl) := by
            unfold pflCap
            rw [readU64_eq_of_memEqRange e0 p2 rfl rfl hE0P hL.pHi (by decide),
                readU64_eq_of_memEqRange e0 p2 rfl rfl hE0P hL.pHi (by decide)]
          have hE0DLo : memEqRange e0.mem d0.mem (AccountView.dataPtr dex) 160 := fun a ha => by
            have h160 : (160 : UInt64).toNat = 160 := rfl; unfold inSpan at ha
            have hv := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.vaultBalance (by have := hL.dHi; have : DexOff.vaultBalance.toNat = 160 := rfl; omega)
            have hc := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.totalCapital (by have := hL.dHi; have : DexOff.totalCapital.toNat = 168 := rfl; omega)
            have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.totalCapital.toNat = 168 := rfl
            rw [hE0D a ⟨by omega, by omega⟩,
                hsq2, mem_writeU64_outside_pure q1 _ a _ (by have := hL.dHi; omega) (fun ⟨h1, _⟩ => by omega),
                hsq1, mem_writeU64_outside_pure p2 _ a _ (by have := hL.dHi; omega) (fun ⟨h1, _⟩ => by omega),
                hP2D a ⟨by omega, by omega⟩]
          have h160 : (160 : UInt64).toNat = 160 := rfl
          have hMmE0 : MktMetaEq (AccountView.dataPtr mkt) d0 e0 :=
            ⟨readU32_eq_of_memEqRange e0 d0 rfl rfl hE0M hL.mHi (by decide),
             hE0M (AccountView.dataPtr mkt + MktOff.status) (by have : MktOff.status.toNat = 4 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.status (by have := hL.mHi; omega); exact ⟨by omega, by omega⟩),
             readPubkey_eq_of_mem_span_pure e0 d0 _ (by have : MktOff.dex.toNat = 16 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.dex (by have := hL.mHi; omega); have := hL.mHi; omega) (fun a h1 h2 => hE0M a (by have : MktOff.dex.toNat = 16 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.dex (by have := hL.mHi; omega); exact ⟨by omega, by omega⟩)),
             readU64_eq_of_memEqRange e0 d0 rfl rfl hE0M hL.mHi (by decide)⟩
          have hPmE0P2 : PflMetaEq (AccountView.dataPtr pfl) p2 e0 :=
            ⟨readU32_eq_of_memEqRange e0 p2 rfl rfl hE0P hL.pHi (by decide),
             readPubkey_eq_of_mem_span_pure e0 p2 _ (by have : PflOff.dex.toNat = 24 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.dex (by have := hL.pHi; omega); have := hL.pHi; omega) (fun a h1 h2 => hE0P a (by have : PflOff.dex.toNat = 24 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.dex (by have := hL.pHi; omega); exact ⟨by omega, by omega⟩)),
             readPubkey_eq_of_mem_span_pure e0 p2 _ (by have : PflOff.owner.toNat = 56 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.owner (by have := hL.pHi; omega); have := hL.pHi; omega) (fun a h1 h2 => hE0P a (by have : PflOff.owner.toNat = 56 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.owner (by have := hL.pHi; omega); exact ⟨by omega, by omega⟩))⟩
          exact hAfterFee e0 (by rw [hSpQ2] at hSpE0Lo'; omega) (Nat.le_trans hSpE0Hi' (by rw [hSpQ2]; exact hSpD0Hi))
            hTokDisj (fun _ => ⟨by rw [← hSplQ2]; exact hLeVpQ2, by rw [hSplE0', hSplQ2], hLtGeE0⟩)
            hPdaE0 (by rw [← hRd0.dexMeta.2.2.2.2, ← hV1Q1]; exact hleV)
            hVE0
            (by unfold dexFiveSum; rw [hIE0, hRE0, hSE0, hFE0, hCE0]; have := hRd0.fiveEq; unfold dexFiveSum at this; omega)
            (by have := hRd0.capSync; omega)
            (by rw [hIE0]; unfold mktIns; rw [readU64_eq_of_memEqRange e0 d0 rfl rfl hE0M hL.mHi (by decide)]; exact hRd0.insSync)
            (by rw [hRE0]; unfold mktRes; rw [readU64_eq_of_memEqRange e0 d0 rfl rfl hE0M hL.mHi (by decide)]; exact hRd0.resSync)
            (by rw [hFE0]; unfold mktRew; rw [readU64_eq_of_memEqRange e0 d0 rfl rfl hE0M hL.mHi (by decide)]; exact hRd0.rewSync)
            (by rw [readU32_eq_of_memEqRange e0 d0 rfl rfl (sz := 160) hE0DLo (by have := hL.dHi; omega) (by decide), hRd0.dexMeta.1])
            (by rw [readPubkey_eq_of_mem_span_pure e0 d0 _ (by have : DexOff.quoteMint.toNat = 40 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.quoteMint (by have := hL.dHi; omega); have := hL.dHi; omega) (fun a h1 h2 => hE0DLo a (by have : DexOff.quoteMint.toNat = 40 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.quoteMint (by have := hL.dHi; omega); exact ⟨by omega, by omega⟩)), hRd0.dexMeta.2.1])
            (by rw [readPubkey_eq_of_mem_span_pure e0 d0 _ (by have : DexOff.vaultPda.toNat = 72 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.vaultPda (by have := hL.dHi; omega); have := hL.dHi; omega) (fun a h1 h2 => hE0DLo a (by have : DexOff.vaultPda.toNat = 72 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.vaultPda (by have := hL.dHi; omega); exact ⟨by omega, by omega⟩)), hRd0.dexMeta.2.2.1])
            (by rw [readPubkey_eq_of_mem_span_pure e0 d0 _ (by have : DexOff.feeVault.toNat = 104 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.feeVault (by have := hL.dHi; omega); have := hL.dHi; omega) (fun a h1 h2 => hE0DLo a (by have : DexOff.feeVault.toNat = 104 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.feeVault (by have := hL.dHi; omega); exact ⟨by omega, by omega⟩)), hRd0.dexMeta.2.2.2.1])
            (hRd0.mktMeta.trans hMmE0) (hRd0.pflMeta.trans (hPmP2.trans hPmE0P2))
            (hRd0.mktInsPres.trans
              ⟨readU16_eq_of_memEqRange e0 d0 rfl rfl hE0M hL.mHi (by decide),
               readU64_eq_of_memEqRange e0 d0 rfl rfl hE0M hL.mHi (by decide),
               fun _ _ => by unfold mktIns; rw [readU64_eq_of_memEqRange e0 d0 rfl rfl hE0M hL.mHi (by decide)]; exact Nat.le_refl _⟩)
            (fun a haLo hND hNM hNP hTok => by
              have ⟨hNVA, hNLtA⟩ := hTok.resolve_left (fun h0' => by rw [h0'] at hFeePos; exact absurd hFeePos (by decide))
              rw [hSplMem a haLo hNVA hNLtA, hQ2Out a haLo hND hNM hNP])
            ke0
        -- Process `if feeFree > 0` → `p1` and `if feeLock > 0` → `p2`:
        have hAfterFf : ∀ (p1 : SvmState),
            p1.stackSp = d0.stackSp →
            p1.cpiHandler = d0.cpiHandler →
            pflCap p1 (AccountView.dataPtr pfl) + feeFree.toNat = pflCap d0 (AccountView.dataPtr pfl) →
            PflMetaEq (AccountView.dataPtr pfl) d0 p1 →
            (∀ a : UInt64, ¬ inSpan (AccountView.dataPtr pfl) PflOff.size a → p1.mem a = d0.mem a) →
            (do
              if feeLock > 0 then
                storeU64 (legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.lockedMm (legLock - feeLock)
                subU64At (AccountView.dataPtr pfl) PflOff.totalLockedMm feeLock
              subU64At (AccountView.dataPtr dex) DexOff.totalCapital liqFee
              subU64At (AccountView.dataPtr dex) DexOff.vaultBalance liqFee
              let dec  ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
              let bump ← loadU8 (AccountView.dataPtr dex) DexOff.vaultBump
              tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec
                TAG_DEX_VAULT (AccountView.keyPtr dex) bump
              if mode == 1 then
                SolanaM.require (shortfall == 0) PErr.insufficientMargin
                SolanaM.require (n >= 9) Err.notEnoughAccountKeys
                let liqPfl   ← AccountView.nextCursor tokProg
                let liqOwner ← AccountView.nextCursor liqPfl
                requireNonDup liqPfl; requireNonDup liqOwner
                requireSigner liqOwner; requireWritable liqPfl
                requireKeyNe (AccountView.keyPtr pfl) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
                checkOwnedMagic liqPfl progId PflOff.size MAGIC_PORTFOLIO
                let lData := AccountView.dataPtr liqPfl
                requireKeyEq (AccountView.keyPtr dex)      (lData + PflOff.dex)   PErr.dexMismatch
                requireKeyEq (AccountView.keyPtr liqOwner) (lData + PflOff.owner) PErr.ownerMismatch
                let oiSide ← loadU64 (AccountView.dataPtr mkt) (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)
                SolanaM.require (oiSide > 0) PErr.adlHaircutActive
                let liqSlot ← Program.findOrAllocLegSlot lData (AccountView.keyPtr mkt) mid
                let liqLp := legPtrAt lData liqSlot
                let liqSide ← loadU8 liqLp LegOff.side
                SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
                let _ ← Program.settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt) lData liqSlot curSlot false false
                if liqSide == SIDE_FLAT then
                  storeU8  liqLp LegOff.side side
                  storeU64 liqLp LegOff.entryK (← loadU64 (AccountView.dataPtr mkt) (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
                  addU64At (AccountView.dataPtr mkt) MktOff.activeLegs 1
                addU64At liqLp LegOff.rawBasis rawClose
                Program.syncLegMargins (AccountView.dataPtr mkt) lData liqSlot curSlot
                Program.requirePortfolioIm lData freshCtx curSlot
              else
                let oiL ← loadU64 (AccountView.dataPtr mkt) MktOff.oiLong
                let oiS ← loadU64 (AccountView.dataPtr mkt) MktOff.oiShort
                let rL  ← loadU64 (AccountView.dataPtr mkt) MktOff.rawBasisLong
                let rS  ← loadU64 (AccountView.dataPtr mkt) MktOff.rawBasisShort
                let minOi := if oiL < oiS then oiL else oiS
                let oiSide  := if side == SIDE_LONG then oiL else oiS
                let rawSide := if side == SIDE_LONG then rL  else rS
                let effProp ← Program.proportionalOiForRawU64 rawClose oiSide rawSide
                let mut eff := if effProp < minOi then effProp else minOi
                let rL' ← checkedSub64 rL (if side == SIDE_LONG  then rawClose else 0)
                let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
                if eff < minOi then
                  let remOi := minOi - eff
                  if (rL' > 0 && (← Program.deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← Program.deriveAdlU64 remOi rS') == 0) then
                    eff := minOi
                let oiL' := oiL - eff
                let oiS' := oiS - eff
                SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
                storeU64 (AccountView.dataPtr mkt) MktOff.oiLong oiL'
                storeU64 (AccountView.dataPtr mkt) MktOff.oiShort oiS'
                storeU64 (AccountView.dataPtr mkt) MktOff.rawBasisLong rL'
                storeU64 (AccountView.dataPtr mkt) MktOff.rawBasisShort rS'
                storeU64 (AccountView.dataPtr mkt) MktOff.adlLong  (← Program.deriveAdlU64 oiL' rL')
                storeU64 (AccountView.dataPtr mkt) MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
                if rL' == 0 && rS' == 0 && (← loadU64 (AccountView.dataPtr mkt) MktOff.totalPosPnl) == 0 then
                  storeU8 (AccountView.dataPtr mkt) MktOff.deficitMode 0
              let lp := legPtrAt (AccountView.dataPtr pfl) slotIdx
              storeU64 lp LegOff.rawBasis remRaw
              if remRaw == 0 then
                storeU8 lp LegOff.side SIDE_FLAT
                subU64At (AccountView.dataPtr mkt) MktOff.activeLegs 1
              Program.syncLegMargins (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx curSlot
              Program.freeLegIfEmpty (AccountView.dataPtr pfl) slotIdx
              log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall) p1 = .ok () s' →
            Op12TokAcc dex mkt pfl vaultPda liqTok liqFee s ∧
            ((liqFee > 0 → Op12TokDisj dex mkt pfl vaultPda liqTok) →
             Op12BodyExt n dex mkt pfl liqTok vaultPda tokProg progId mode liqFee s s') := by
          intro p1 hSpP1 hCpiP1 hCapP1 hPmP1 hOutP1 kp1
          by_cases hFlPos : feeLock > 0
          · replace kp1 := ops12_ite_true hFlPos kp1
            obtain ⟨_, p1a, hp1a, kp1a⟩ := bind_ok_elim kp1; have hsp1a := storeU64_ok_pure hp1a
            obtain ⟨_, p2, hp2, kp2⟩ := bind_ok_elim kp1a; have ⟨hleLock, hsp2⟩ := subU64At_ok_pure hp2
            have hH144 : PflOff.headerSize.toNat = 144 := rfl; have hS104 : PflOff.legStride.toNat = 104 := rfl
            have hM8 : MAX_LEGS.toNat = 8 := rfl; have hLmm : LegOff.lockedMm.toNat = 96 := rfl
            have hLpP : (legPtrAt (AccountView.dataPtr pfl) slotIdx).toNat = (AccountView.dataPtr pfl).toNat + 144 + slotIdx.toNat * 104 := by
              unfold legPtrAt
              have hm : (slotIdx * PflOff.legStride).toNat = slotIdx.toNat * 104 := by rw [UInt64.toNat_mul, hS104, Nat.mod_eq_of_lt (by omega)]
              have ha1 := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.headerSize (by have := hL.pHi; omega)
              have ha2 := u64_add_toNat_noWrap (AccountView.dataPtr pfl + PflOff.headerSize) (slotIdx * PflOff.legStride) (by have := hL.pHi; omega)
              omega
            have hLmmAdd := u64_add_toNat_noWrap (legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.lockedMm (by have := hL.pHi; omega)
            have hD1a : AcctDelta1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) 0 0 0 0 0 0 0 0 0 p1 p1a := by
              have hL16 : PflOff.totalLockedMm.toNat = 16 := rfl; have hD24 : PflOff.dex.toNat = 24 := rfl
              have hC88 : PflOff.capital.toNat = 88 := rfl; have h4 : (4 : UInt64).toNat = 4 := rfl; have h64' : (64 : UInt64).toNat = 64 := rfl
              have hP16 := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.totalLockedMm (by have := hL.pHi; omega)
              have hP24 := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.dex (by have := hL.pHi; omega)
              have hP88 := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.capital (by have := hL.pHi; omega)
              rw [hsp1a]
              exact delta1_of_pfl_nonCapMeta hL (Nat.le_refl _) rfl (fun a hCond =>
                mem_writeU64_outside_pure p1 _ a _ (by have := hL.pHi; omega) (fun hin => by
                  rcases hCond with h1 | h2 | h3 | h4' | h5' <;> (unfold inSpan at *; omega)))
            have hCapP2 : pflCap p2 (AccountView.dataPtr pfl) + liqFee.toNat = pflCap d0 (AccountView.dataPtr pfl) := by
              have hCap1a : pflCap p1a (AccountView.dataPtr pfl) = pflCap p1 (AccountView.dataPtr pfl) := by
                have := hD1a.eqPC; omega
              have hCapEq : p2.readU64 (AccountView.dataPtr pfl + PflOff.capital) = p1a.readU64 (AccountView.dataPtr pfl + PflOff.capital) := by
                rw [hsp2]; exact readU64_writeU64_sameAcc_disj p1a (AccountView.dataPtr pfl) PflOff.totalLockedMm PflOff.capital _ PflOff.size hL.pHi (by decide) (by decide) (by decide)
              have hLockEq : (p2.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat =
                  (p1a.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat - feeLock.toNat := by
                rw [hsp2, readU64_writeU64_same_pure, u64_sub_toNat_noWrap' _ _ hleLock]
              have hCapP2a : pflCap p2 (AccountView.dataPtr pfl) + feeLock.toNat = pflCap p1a (AccountView.dataPtr pfl) := by
                unfold pflCap; rw [hCapEq, hLockEq]; omega
              omega
            have hPmP2 : PflMetaEq (AccountView.dataPtr pfl) p1a p2 := by
              have h4 : (4 : UInt64).toNat = 4 := rfl
              have h16 : PflOff.totalLockedMm.toNat = 16 := rfl; have hP16 := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.totalLockedMm (by have := hL.pHi; omega)
              refine ⟨?_, ?_, ?_⟩
              · rw [hsp2]; exact readU32_eq_of_memEqRange _ p1a rfl rfl (base := AccountView.dataPtr pfl) (sz := 4)
                  (fun a ha => mem_writeU64_outside_pure p1a _ a _ (by have := hL.pHi; omega) (fun ⟨h1', _⟩ => by unfold inSpan at ha; omega))
                  (by have := hL.pHi; omega) (off := PflOff.magic) (by decide)
              · have : PflOff.dex.toNat = 24 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.dex (by have := hL.pHi; omega)
                rw [hsp2]; exact readPubkey_eq_of_mem_span_pure _ p1a _ (by have := hL.pHi; omega) (fun a h1 h2 =>
                  mem_writeU64_outside_pure p1a _ a _ (by have := hL.pHi; omega) (fun ⟨_, h2'⟩ => by omega))
              · have : PflOff.owner.toNat = 56 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.owner (by have := hL.pHi; omega)
                rw [hsp2]; exact readPubkey_eq_of_mem_span_pure _ p1a _ (by have := hL.pHi; omega) (fun a h1 h2 =>
                  mem_writeU64_outside_pure p1a _ a _ (by have := hL.pHi; omega) (fun ⟨_, h2'⟩ => by omega))
            exact hAfterPflDeb p2 (by rw [hsp2, hsp1a]; exact hSpP1) (by rw [hsp2, hsp1a]; exact hCpiP1) hCapP2 (hPmP1.trans (hD1a.pflMeta.trans hPmP2))
              (fun a hNP => by
                rw [hsp2, mem_writeU64_of_not_inSpan_base hL.pHi (off := PflOff.totalLockedMm) (by decide) hNP,
                    hsp1a, mem_writeU64_outside_pure p1 _ a _ (by have := hL.pHi; omega) (fun hin => hNP (by unfold inSpan at *; exact ⟨by omega, by omega⟩)),
                    hOutP1 a hNP]) kp2
          · replace kp1 := ops12_ite_false hFlPos kp1
            have hFl0 : feeLock.toNat = 0 := by
              have : ¬ (0 < feeLock.toNat) := fun h1 => hFlPos (UInt64.lt_iff_toNat_lt.mpr (by omega)); omega
            exact hAfterPflDeb p1 hSpP1 hCpiP1 (by omega) hPmP1 hOutP1 kp1
        by_cases hFfPos : feeFree > 0
        · replace kd0 := ops12_ite_true hFfPos kd0
          obtain ⟨_, p1, hp1, kp1⟩ := bind_ok_elim kd0; have hsp1 := storeU64_ok_pure hp1
          have hCapP1 : pflCap p1 (AccountView.dataPtr pfl) + feeFree.toNat = pflCap d0 (AccountView.dataPtr pfl) := by
            have hleFc' : feeFree.toNat ≤ (d0.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat := by
              rw [← hFcD0]; exact hFfLeFc
            unfold pflCap
            rw [hsp1, readU64_writeU64_same_pure,
                readU64_writeU64_sameAcc_disj d0 (AccountView.dataPtr pfl) PflOff.capital PflOff.totalLockedMm _ PflOff.size hL.pHi (by decide) (by decide) (by decide),
                u64_sub_toNat_noWrap' freeCap feeFree (UInt64.le_iff_toNat_le.mpr hFfLeFc), hFcD0]
            omega
          have hPmP1 : PflMetaEq (AccountView.dataPtr pfl) d0 p1 := by
            have h88p : PflOff.capital.toNat = 88 := rfl; have hP88 := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.capital (by have := hL.pHi; omega)
            have h4 : (4 : UInt64).toNat = 4 := rfl
            refine ⟨?_, ?_, ?_⟩
            · rw [hsp1]; exact readU32_eq_of_memEqRange _ d0 rfl rfl (base := AccountView.dataPtr pfl) (sz := 4)
                (fun a ha => mem_writeU64_outside_pure d0 _ a _ (by have := hL.pHi; omega) (fun ⟨h1', _⟩ => by unfold inSpan at ha; omega))
                (by have := hL.pHi; omega) (off := PflOff.magic) (by decide)
            · have : PflOff.dex.toNat = 24 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.dex (by have := hL.pHi; omega)
              rw [hsp1]; exact readPubkey_eq_of_mem_span_pure _ d0 _ (by have := hL.pHi; omega) (fun a h1 h2 =>
                mem_writeU64_outside_pure d0 _ a _ (by have := hL.pHi; omega) (fun ⟨h1', _⟩ => by omega))
            · have : PflOff.owner.toNat = 56 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.owner (by have := hL.pHi; omega)
              rw [hsp1]; exact readPubkey_eq_of_mem_span_pure _ d0 _ (by have := hL.pHi; omega) (fun a h1 h2 =>
                mem_writeU64_outside_pure d0 _ a _ (by have := hL.pHi; omega) (fun ⟨h1', _⟩ => by omega))
          exact hAfterFf p1 (by rw [hsp1]; rfl) (by rw [hsp1]; rfl) hCapP1 hPmP1
            (fun a hNP => by rw [hsp1]; exact mem_writeU64_of_not_inSpan_base hL.pHi (off := PflOff.capital) (by decide) hNP) kp1
        · replace kd0 := ops12_ite_false hFfPos kd0
          have hFf0 : feeFree.toNat = 0 := by
            have : ¬ (0 < feeFree.toNat) := fun h1 => hFfPos (UInt64.lt_iff_toNat_lt.mpr (by omega)); omega
          exact hAfterFf d0 rfl rfl (by omega) (PflMetaEq.refl _ _) (fun _ _ => rfl) kd0
      · replace kd0 := ops12_ite_false hFeePos kd0
        have hFee0 : liqFee = 0 := u64_eq_of_toNat (by
          have : ¬ (0 < liqFee.toNat) := fun h1 => hFeePos (UInt64.lt_iff_toNat_lt.mpr (by omega)); omega)
        have hFee0n : liqFee.toNat = 0 := by rw [hFee0]; rfl
        exact ⟨fun hgt => absurd hgt hFeePos, fun hTokDisj =>
          hAfterFee d0 (by omega) hSpD0Hi hTokDisj (fun hgt => absurd hgt hFeePos)
            (fun hgt => by rw [hFee0] at hgt; exact absurd hgt (by decide)) (by omega)
            (by rw [hRd0.dexMeta.2.2.2.2, hFee0n, Nat.sub_zero])
            (by rw [hRd0.fiveEq, hFee0n, Nat.sub_zero])
            hRd0.capSync hRd0.insSync hRd0.resSync hRd0.rewSync
            hRd0.dexMeta.1 hRd0.dexMeta.2.1 hRd0.dexMeta.2.2.1 hRd0.dexMeta.2.2.2.1
            hRd0.mktMeta hRd0.pflMeta hRd0.mktInsPres
            (fun a haLo hND hNM hNP _ => hRd0.memOutside a haLo hND hNM hNP) kd0⟩
    -- Branch on `remRaw > 0`:
    by_cases hRemPos : remRaw > 0
    · replace kc16 := ops12_ite_true hRemPos kc16
      obtain ⟨minMm, r1, hr1, kr1⟩ := bind_ok_elim kc16; have ⟨_, hsr1⟩ := loadU64_ok_pure hr1; subst r1
      obtain ⟨mmBps, r2, hr2, kr2⟩ := bind_ok_elim kr1; have ⟨_, hsr2⟩ := loadU64_ok_pure hr2; subst r2
      obtain ⟨remEff, r3, hr3, kr3⟩ := bind_ok_elim kr2
      have ⟨hUr3, _, _⟩ := mulDiv64_ok_accUnchanged (by omega) hSpC16Hi hr3
      have hSpR3 := mulDiv64_stack_drop (by omega) hr3
      obtain ⟨remMm, r4, hr4, kr4⟩ := bind_ok_elim kr3
      have hUr4 := computeMarginWithFloor_ok_accUnchanged (by omega) (Nat.le_trans hUr3.stackLe hSpC16Hi) hr4
      have hSpR4 : r3.stackSp.toNat - 64 ≤ r4.stackSp.toNat := by
        unfold Program.computeMarginWithFloor at hr4
        split at hr4; · cases hr4; omega
        · obtain ⟨_, y0, hy0, ky0⟩ := bind_ok_elim hr4; cases ky0
          unfold Program.computeMarginReq at hy0
          split at hy0; · cases hy0; omega
          · obtain ⟨_, y1, hy1, ky1⟩ := bind_ok_elim hy0
            have hy1' := mulDiv64Ceil_stack_drop (by omega) hy1
            have hy2' := mulDiv64Ceil_stack_drop (by omega) ky1
            omega
      obtain ⟨_, r5, hr5, kr5⟩ := bind_ok_elim kr4; have ⟨_, _, _, hsr5⟩ := checkedAdd64_ok_pure hr5; subst r5
      obtain ⟨_, r6, hr6, kr6⟩ := bind_ok_elim kr5; have ⟨_, hsr6⟩ := require_ok_elim hr6; subst r6
      exact hAfterRem r4 ((hUb10C16.trans hUr3).trans hUr4) (by omega) (Nat.le_trans hUr4.stackLe (Nat.le_trans hUr3.stackLe hSpC16Hi)) kr6
    · replace kc16 := ops12_ite_false hRemPos kc16
      exact hAfterRem c16 hUb10C16 (by omega) hSpC16Hi kc16
  -- Branch on `mode == 1` for `(trailStart, trailCnt)`:
  by_cases hm1 : (mode == 1) = true
  · replace kb16 := ops12_ite_true hm1 kb16
    obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim kb16; have ⟨_, hsx1⟩ := require_ok_elim hx1; subst x1
    obtain ⟨lpTmp, x2, hx2, kx2⟩ := bind_ok_elim kx1; have hsx2 := nextCursor_ok_pure hx2; subst x2
    obtain ⟨loTmp, x3, hx3, kx3⟩ := bind_ok_elim kx2; have hsx3 := nextCursor_ok_pure hx3; subst x3
    by_cases htc : (if n > 9 then n - 9 else 0) > 0
    · replace kx3 := ops12_ite_true htc kx3
      obtain ⟨ts, x4, hx4, kx4⟩ := bind_ok_elim kx3; have hsx4 := nextCursor_ok_pure hx4; subst x4
      obtain ⟨p0, x5, hx5, kx5⟩ := bind_ok_elim kx4; injection hx5 with hp0 hsx5; subst p0; subst x5
      obtain ⟨liqFee, hBody⟩ := hAfterTrail ts (if n > 9 then n - 9 else 0) kx5
      exact ⟨n, dex, mkt, pfl, liqTok, mint, vaultPda, tokProg, ix, progId, mode, liqFee,
        h0, hn7, ha2, ha3, ha4, ha5, ha6, ha7, hModeLe, hModeEq, hDexOwn, hDexLen, hDexMag, hMktOwn, hMktLen, hMktMag,
        hPflOwn, hPflLen, hPflMag, hMktDex, hPflDex, hTokId, hVaultKey, hLtNeVp, hBody⟩
    · replace kx3 := ops12_ite_false htc kx3
      obtain ⟨ts, x4, hx4, kx4⟩ := bind_ok_elim kx3; injection hx4 with hts hsx4; subst ts; subst x4
      obtain ⟨p0, x5, hx5, kx5⟩ := bind_ok_elim kx4; injection hx5 with hp0 hsx5; subst p0; subst x5
      obtain ⟨liqFee, hBody⟩ := hAfterTrail 0 (if n > 9 then n - 9 else 0) kx5
      exact ⟨n, dex, mkt, pfl, liqTok, mint, vaultPda, tokProg, ix, progId, mode, liqFee,
        h0, hn7, ha2, ha3, ha4, ha5, ha6, ha7, hModeLe, hModeEq, hDexOwn, hDexLen, hDexMag, hMktOwn, hMktLen, hMktMag,
        hPflOwn, hPflLen, hPflMag, hMktDex, hPflDex, hTokId, hVaultKey, hLtNeVp, hBody⟩
  · replace kb16 := ops12_ite_false hm1 kb16
    by_cases htc : (if n > 7 then n - 7 else 0) > 0
    · replace kb16 := ops12_ite_true htc kb16
      obtain ⟨ts, x4, hx4, kx4⟩ := bind_ok_elim kb16; have hsx4 := nextCursor_ok_pure hx4; subst x4
      obtain ⟨p0, x5, hx5, kx5⟩ := bind_ok_elim kx4; injection hx5 with hp0 hsx5; subst p0; subst x5
      obtain ⟨liqFee, hBody⟩ := hAfterTrail ts (if n > 7 then n - 7 else 0) kx5
      exact ⟨n, dex, mkt, pfl, liqTok, mint, vaultPda, tokProg, ix, progId, mode, liqFee,
        h0, hn7, ha2, ha3, ha4, ha5, ha6, ha7, hModeLe, hModeEq, hDexOwn, hDexLen, hDexMag, hMktOwn, hMktLen, hMktMag,
        hPflOwn, hPflLen, hPflMag, hMktDex, hPflDex, hTokId, hVaultKey, hLtNeVp, hBody⟩
    · replace kb16 := ops12_ite_false htc kb16
      obtain ⟨ts, x4, hx4, kx4⟩ := bind_ok_elim kb16; injection hx4 with hts hsx4; subst ts; subst x4
      obtain ⟨p0, x5, hx5, kx5⟩ := bind_ok_elim kx4; injection hx5 with hp0 hsx5; subst p0; subst x5
      obtain ⟨liqFee, hBody⟩ := hAfterTrail 0 (if n > 7 then n - 7 else 0) kx5
      exact ⟨n, dex, mkt, pfl, liqTok, mint, vaultPda, tokProg, ix, progId, mode, liqFee,
        h0, hn7, ha2, ha3, ha4, ha5, ha6, ha7, hModeLe, hModeEq, hDexOwn, hDexLen, hDexMag, hMktOwn, hMktLen, hMktMag,
        hPflOwn, hPflLen, hPflMag, hMktDex, hPflDex, hTokId, hVaultKey, hLtNeVp, hBody⟩

/-- **Op 12 (`handleLiquidate`)**:
    Covers BOTH `mode = 0` (Pure ADL) AND `mode = 1` (Counterparty Takeover with signed `liqOwner`),
    proving exact `liqFee` vault outflow (`V, splBalance, dexFiveSum` all drop by `liqFee`),
    exact bucket conservation (`C` synchronized with `pflCap(pfl)` or `pflCap(pfl) + pflCap(liqPfl)`,
    `I/R/F` synchronized with `mktIns/mktRes/mktRew`), `DexMeta/MktMeta/PflMeta` preservation,
    and exact frame outside `{dex, mkt, pfl, (mode=1: liqPfl), opt vaultPda/liqTok.amt}`! -/
theorem compiled_op12_liquidate_spec {input : Ptr} {s s' : SvmState}
    (hSplLaw : SplTokenV1RuntimeLaw ACC_MEM_LO s.cpiHandler)
    (hSpLo : 3072 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleLiquidate input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt pfl liqTok mint vaultPda tokProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr) (mode : UInt8) (liqFee : UInt64),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      7 ≤ n.toNat ∧
      AccountView.nextCursor dex s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok pfl s ∧
      AccountView.nextCursor pfl s = .ok liqTok s ∧
      AccountView.nextCursor liqTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vaultPda s ∧
      AccountView.nextCursor vaultPda s = .ok tokProg s ∧
      mode.toNat ≤ 1 ∧
      readPubkey s (AccountView.ownerPtr dex) = readPubkey s progId ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU32 (AccountView.dataPtr dex) = MAGIC_DEX ∧
      readPubkey s (AccountView.ownerPtr mkt) = readPubkey s progId ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET ∧
      readPubkey s (AccountView.ownerPtr pfl) = readPubkey s progId ∧
      s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr pfl) = MAGIC_PORTFOLIO ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr mkt + MktOff.dex) ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr pfl + PflOff.dex) ∧
      readPubkey s (AccountView.keyPtr tokProg) = splTokenProgId ∧
      readPubkey s (AccountView.keyPtr vaultPda) = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
      readPubkey s (AccountView.keyPtr liqTok) ≠ readPubkey s (AccountView.keyPtr vaultPda) ∧
      (ValidLayout1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) →
       ValidAccBuf tokProg 0 →
       spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr dex) DexOff.size →
       spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr mkt) MktOff.size →
       spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr pfl) PflOff.size →
       Op12TokAcc dex mkt pfl vaultPda liqTok liqFee s ∧
       ((liqFee > 0 → Op12TokDisj dex mkt pfl vaultPda liqTok) →
        Op12Body n dex mkt pfl liqTok vaultPda tokProg progId mode liqFee s s')) := by
  obtain ⟨n, dex, mkt, pfl, liqTok, mint, vaultPda, tokProg, ix, progId, mode, liqFee,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, _, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, hBody⟩ :=
    compiled_op12_liquidate_spec_ext hSplLaw hSpLo hSpHi h
  exact ⟨n, dex, mkt, pfl, liqTok, mint, vaultPda, tokProg, ix, progId, mode, liqFee,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22,
    fun a1 a2 a3 a4 a5 =>
      let ⟨hTok, hExt⟩ := hBody a1 a2 a3 a4 a5
      ⟨hTok, fun hD => op12BodyExt_to_op12Body (hExt hD)⟩⟩

/-! ===========================================================================
    SECTION 5: OP 23 (`handleTradeWithMatcher`)
    =========================================================================== -/

/-- Bounded step-indexed cursor reachability along `AccountView.nextCursor` in an sBPF tx buffer. -/
inductive CursorReachableN (acc0 : AccountView) (s : SvmState) : Nat → AccountView → Prop
  | zero : CursorReachableN acc0 s 0 acc0
  | next {d : Nat} {a b : AccountView} :
      CursorReachableN acc0 s d a → AccountView.nextCursor a s = .ok b s →
      CursorReachableN acc0 s (d + 1) b

/-- `tradeCore` unconditionally rejects tombstoned markets (`status = STATUS_TOMBSTONED`). -/
theorem tradeCore_status_ne_tombstoned {d m fL fS argsPtr : Ptr} {s s' : SvmState}
    (h : Program.tradeCore d m fL fS argsPtr s = .ok () s') :
    s.mem (m + MktOff.status) ≠ STATUS_TOMBSTONED := by
  unfold Program.tradeCore at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
  obtain ⟨mode, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU8_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, hs3⟩ := loadU8_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, hs4⟩ := loadU64_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, hs5⟩ := loadU64_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨_, hs6⟩ := loadU64_ok_pure h6; subst s6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨_, hs7⟩ := require_ok_elim h7; subst s7
  obtain ⟨st, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨hst, hs8⟩ := loadU8_ok_pure h8; subst s8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8
  obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9; have ⟨_, hs10⟩ := loadU64_ok_pure h10; subst s10
  have hst' : st = s.mem (m + MktOff.status) := hst
  rw [← hst']
  by_cases hm0 : (mode == 0) = true
  · replace k10 := ops12_ite_true hm0 k10
    obtain ⟨_, a1, ha1, _⟩ := bind_ok_elim k10; have ⟨hc, _⟩ := require_ok_elim ha1
    intro ht; rw [ht] at hc; exact absurd hc (by decide)
  · replace k10 := ops12_ite_false hm0 k10
    by_cases hm1 : (mode == 1) = true
    · replace k10 := ops12_ite_true hm1 k10
      obtain ⟨_, a1, ha1, _⟩ := bind_ok_elim k10; have ⟨hc, _⟩ := require_ok_elim ha1
      intro ht; rw [ht] at hc; exact absurd hc (by decide)
    · replace k10 := ops12_ite_false hm1 k10
      by_cases hm23 : (mode == 2 || mode == 3) = true
      · replace k10 := ops12_ite_true hm23 k10
        obtain ⟨_, a1, ha1, _⟩ := bind_ok_elim k10; have ⟨hc, _⟩ := require_ok_elim ha1
        intro ht; rw [ht] at hc; exact absurd hc (by decide)
      · replace k10 := ops12_ite_false hm23 k10
        obtain ⟨_, _, hf, _⟩ := bind_ok_elim k10; cases hf

/-- `tradeNettedCore` unconditionally rejects tombstoned markets (`status = STATUS_TOMBSTONED`). -/
theorem tradeNettedCore_status_ne_tombstoned {d m fB fS argsPtr : Ptr} {s s' : SvmState}
    (hL : ValidLayout2 d m fB fS) (hSpLo : 3072 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.tradeNettedCore d m fB fS argsPtr s = .ok () s') :
    s.mem (m + MktOff.status) ≠ STATUS_TOMBSTONED := by
  have hmLo := hL.l1.mLo; have hmHi := hL.l1.mHi
  have hMStLo : ACC_MEM_LO.toNat ≤ (m + MktOff.status).toNat := by
    have : MktOff.status.toNat = 4 := rfl; have : MktOff.size.toNat = 416 := rfl
    have := u64_add_toNat_noWrap m MktOff.status (by omega); omega
  unfold Program.tradeNettedCore at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU8_ok_pure h2; subst s2
  obtain ⟨qty, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, hs3⟩ := loadU64_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, hs4⟩ := loadU64_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, hs5⟩ := loadU64_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨hQtyPosB, hs6⟩ := require_ok_elim h6; subst s6
  have hQtyPos : 0 < qty.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hQtyPosB)
  obtain ⟨mid, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨_, hs7⟩ := loadU64_ok_pure h7; subst s7
  obtain ⟨cB, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨hU8, hSp8⟩ := legCloseCapU64_ok_accUnchanged (by omega) hSpHi h8
  obtain ⟨cS, s9, h9, k9⟩ := bind_ok_elim k8; have ⟨hU9, hSp9⟩ := legCloseCapU64_ok_accUnchanged (by omega) (Nat.le_trans hU8.stackLe hSpHi) h9
  obtain ⟨subArgs, s10, h10, k10⟩ := bind_ok_elim k9
  have hAl40 : (((40 : UInt64) + 7) &&& (18446744073709551608 : UInt64)).toNat = 40 := by decide
  have ⟨hU10, hSaEq⟩ := stackAlloc_ok_accUnchanged (by omega) h10
  have hSp10Hi : s10.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hU10.stackLe (Nat.le_trans hU9.stackLe (Nat.le_trans hU8.stackLe hSpHi))
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := rfl; have hLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hWrSa : ∀ (st : SvmState) (off v : UInt64), off.toNat + 8 ≤ 40 → AccMemUnchanged st (st.writeU64 (subArgs + off) v) := fun st off v ho => by
    rw [hSaEq]; have := u64_add_toNat_noWrap s10.stackSp off (by omega)
    exact writeU64_below_accMemLo_accUnchanged st (s10.stackSp + off) v (by omega)
  have hWrSa8 : ∀ (st : SvmState) (off : UInt64) (v : UInt8), off.toNat < 40 → AccMemUnchanged st (st.writeU8 (subArgs + off) v) := fun st off v ho => by
    rw [hSaEq]; have := u64_add_toNat_noWrap s10.stackSp off (by omega)
    exact writeU8_below_accMemLo_accUnchanged st (s10.stackSp + off) v (by omega)
  obtain ⟨_, s11, h11, k11⟩ := bind_ok_elim k10; have hs11 := storeU64_ok_pure h11
  obtain ⟨_, s12, h12, k12⟩ := bind_ok_elim k11; have hs12 := storeU64_ok_pure h12
  obtain ⟨_, s13, h13, k13⟩ := bind_ok_elim k12; have hs13 := storeU64_ok_pure h13
  have hU13 : AccMemUnchanged s s13 := by
    rw [hs13, hs12, hs11]
    exact (((((hU8.trans hU9).trans hU10).trans (hWrSa _ 0 _ (by decide))).trans (hWrSa _ 24 _ (by decide))).trans (hWrSa _ 32 _ (by decide)))
  have hSp13Lo : 2800 ≤ s13.stackSp.toNat := by
    rw [hs13, hs12, hs11]; unfold stackAlloc rawStackAlloc at h10; dsimp only at h10; cases h10
    change 2800 ≤ (s9.stackSp - _).toNat; rw [u64_sub_toNat_noWrap' s9.stackSp _ (by omega), hAl40]; omega
  have hSp13Hi : s13.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hU13.stackLe hSpHi
  let minCS := if cB < cS then cB else cS
  let cBoth := if qty < minCS then qty else minCS
  let rem1 := qty - cBoth
  dsimp only at k13
  by_cases hcB : cBoth > 0
  · dsimp only [cBoth, minCS] at hcB
    replace k13 := ops12_ite_true hcB k13
    obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim k13; have hsx1 := storeU64_ok_pure hx1
    obtain ⟨_, x2, hx2, kx2⟩ := bind_ok_elim kx1; have hsx2 := storeU8_ok_pure hx2
    obtain ⟨_, x3, hx3, kx3⟩ := bind_ok_elim kx2; have hsx3 := storeU64_ok_pure hx3
    obtain ⟨_, _, h14, _⟩ := bind_ok_elim kx3
    have hUX3 : AccMemUnchanged s x3 := by
      rw [hsx3, hsx2, hsx1]
      exact ((hU13.trans (hWrSa _ 8 _ (by decide))).trans (hWrSa8 _ 9 _ (by decide))).trans (hWrSa _ 16 _ (by decide))
    rw [← hUX3.memAbove (m + MktOff.status) hMStLo]
    exact tradeCore_status_ne_tombstoned h14
  · dsimp only [cBoth, minCS] at hcB
    replace k13 := ops12_ite_false hcB k13
    have h0n : (0 : UInt64).toNat = 0 := rfl
    have hCb0 : cBoth = 0 := u64_eq_of_toNat (by
      have : ¬ (0 < cBoth.toNat) := fun h1 => hcB (by change (0 : UInt64) < cBoth; exact UInt64.lt_iff_toNat_lt.mpr (by omega))
      omega)
    have hR1Pos : rem1 > 0 := UInt64.lt_iff_toNat_lt.mpr (by
      dsimp only [rem1]; rw [hCb0, u64_sub_toNat_noWrap' qty 0 (by omega), h0n]; omega)
    dsimp only [rem1] at hR1Pos
    replace k13 := ops12_ite_true hR1Pos k13
    obtain ⟨remS, x1, hx1, kx1⟩ := bind_ok_elim k13; have ⟨hUx1, hSpx1⟩ := legCloseCapU64_ok_accUnchanged (by omega) hSp13Hi hx1
    obtain ⟨remB, x2, hx2, kx2⟩ := bind_ok_elim kx1; have ⟨hUx2, hSpx2⟩ := legCloseCapU64_ok_accUnchanged (by omega) (Nat.le_trans hUx1.stackLe hSp13Hi) hx2
    have hUx2Full : AccMemUnchanged s x2 := (hU13.trans hUx1).trans hUx2
    by_cases hrs : remS > 0
    · replace kx2 := ops12_ite_true hrs kx2
      obtain ⟨_, y1, hy1, ky1⟩ := bind_ok_elim kx2; have hsy1 := storeU64_ok_pure hy1
      obtain ⟨_, y2, hy2, ky2⟩ := bind_ok_elim ky1; have hsy2 := storeU64_ok_pure hy2
      obtain ⟨_, _, hy3, _⟩ := bind_ok_elim ky2
      have hUy2 : AccMemUnchanged s y2 := by
        rw [hsy2, hsy1]; exact (hUx2Full.trans (hWrSa _ 8 _ (by decide))).trans (hWrSa _ 16 _ (by decide))
      rw [← hUy2.memAbove (m + MktOff.status) hMStLo]
      exact tradeCore_status_ne_tombstoned hy3
    · replace kx2 := ops12_ite_false hrs kx2
      by_cases hrb : remB > 0
      · replace kx2 := ops12_ite_true hrb kx2
        obtain ⟨_, y1, hy1, ky1⟩ := bind_ok_elim kx2; have hsy1 := storeU64_ok_pure hy1
        obtain ⟨_, y2, hy2, ky2⟩ := bind_ok_elim ky1; have hsy2 := storeU64_ok_pure hy2
        obtain ⟨_, _, hy3, _⟩ := bind_ok_elim ky2
        have hUy2 : AccMemUnchanged s y2 := by
          rw [hsy2, hsy1]; exact (hUx2Full.trans (hWrSa _ 8 _ (by decide))).trans (hWrSa _ 16 _ (by decide))
        rw [← hUy2.memAbove (m + MktOff.status) hMStLo]
        exact tradeCore_status_ne_tombstoned hy3
      · replace kx2 := ops12_ite_false hrb kx2
        replace kx2 := ops12_ite_true hR1Pos kx2
        obtain ⟨_, y1, hy1, ky1⟩ := bind_ok_elim kx2; have hsy1 := storeU64_ok_pure hy1
        obtain ⟨_, y2, hy2, ky2⟩ := bind_ok_elim ky1; have hsy2 := storeU64_ok_pure hy2
        have hUy2 : AccMemUnchanged s y2 := by
          rw [hsy2, hsy1]; exact (hUx2Full.trans (hWrSa _ 8 _ (by decide))).trans (hWrSa _ 16 _ (by decide))
        rw [← hUy2.memAbove (m + MktOff.status) hMStLo]
        exact tradeCore_status_ne_tombstoned ky2

/-- **Agave 0-Signer Matcher CPI Isolation Law (`AgaveMatcherCpiLaw`)**:
    Models Solana Agave's EXACT single-writable-callee CPI memory-protection boundary for `cpiCallMatcher`:
    1. `cpiCallMatcher` passes `seedsLen = 0`, invokes `matcherProg ≠ progId` with matcher request byte 0 = `2`
       (which SPL Token v1 `splTokenProgId` and System Program both unconditionally reject!),
       and marks ONLY `matcherCtx` (`owner = matcherProg`) as `meta.isWritable = 1` (with `nInfos ∈ {1, 3}`,
       and when `nInfos = 3`, read-only `extraAcc` and `lpPfl` having keys distinct from `matcherCtx`).
    2. By Agave's read-only-meta & owner rules (DERIVED directly from `LeanSVM.Verify.CpiPolicy` via
       `Percolator.Verify.Op23MatcherDerive.cpiPolicy_implies_agaveMatcherCpiLawRelaxed`):
       - `matcherCtx` MAY mutate its own lamports (`+72..+80`), own `dataLen` (`+80..+88`), and own data +
         realloc window (`+88..+88+dlen+10240`).
       - EVERY other account byte (`≥ accMemLo`), `matcherCtx`'s own `owner` (`+40..+72`), and the caller's
         stack frame (`s.stackSp ≤ a < accMemLo`) are 100% preserved!
       - Stack pointer drops by at most 256 bytes (`s.stackSp - 256 ≤ s'.stackSp ≤ s.stackSp`). -/
def AgaveMatcherCpiLaw (progId : Pubkey) (accMemLo : UInt64) (handler : CpiHandler) : Prop :=
  ∀ (matcherProg matcherCtx extraAcc lpPfl reqPtr packedMeta : UInt64) (s s' : SvmState),
    s.cpiHandler = handler →
    256 ≤ s.stackSp.toNat →
    s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
    s.stackSp.toNat ≤ reqPtr.toNat →
    s.mem reqPtr = 2 →
    (packedMeta &&& 3 = 1 ∨
      (packedMeta &&& 3 = 3 ∧
        ACC_MEM_LO.toNat ≤ (AccountView.keyPtr extraAcc).toNat ∧
        (AccountView.keyPtr extraAcc).toNat + 32 ≤ 2 ^ 64 ∧
        ACC_MEM_LO.toNat ≤ (AccountView.keyPtr lpPfl).toNat ∧
        (AccountView.keyPtr lpPfl).toNat + 32 ≤ 2 ^ 64 ∧
        readPubkey s (AccountView.keyPtr extraAcc) ≠ readPubkey s (AccountView.keyPtr matcherCtx) ∧
        readPubkey s (AccountView.keyPtr lpPfl) ≠ readPubkey s (AccountView.keyPtr matcherCtx))) →
    ACC_MEM_LO.toNat ≤ (AccountView.keyPtr matcherProg).toNat →
    (AccountView.keyPtr matcherProg).toNat + 32 ≤ 2 ^ 64 →
    ACC_MEM_LO.toNat ≤ matcherCtx.toNat →
    matcherCtx.toNat + 88 + (s.readU64 (matcherCtx + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64 →
    readPubkey s (AccountView.keyPtr matcherProg) ≠ progId →
    readPubkey s (AccountView.ownerPtr matcherCtx) = readPubkey s (AccountView.keyPtr matcherProg) →
    Program.cpiCallMatcher matcherProg matcherCtx extraAcc lpPfl reqPtr packedMeta s = .ok () s' →
    readPubkey s (AccountView.keyPtr matcherProg) ≠ splTokenProgId ∧
    s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    s.stackSp.toNat - 256 ≤ s'.stackSp.toNat ∧
    (∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat < accMemLo.toNat → s'.mem a = s.mem a) ∧
    (∀ a : UInt64, accMemLo.toNat ≤ a.toNat →
      (∀ dlen : UInt64, s.readU64 (matcherCtx + ABI.accDataLenOffset) = dlen →
        ¬ (matcherCtx.toNat + 72 ≤ a.toNat ∧ a.toNat < matcherCtx.toNat + 88 + dlen.toNat + 10240)) →
      s'.mem a = s.mem a)

/-- Legacy strict matcher CPI law retained ONLY for the legacy `UserSecurityWorld` (`WorldInv`)
    model where `World.slotCap` omits Solana's `+10240` realloc padding. All mainnet
    Account-Database `ChainBridge` proofs use the relaxed `AgaveMatcherCpiLaw` derived directly
    from `LeanSVM.Verify.CpiPolicy`! -/
def LegacyStrictMatcherCpiLaw (accMemLo : UInt64) (handler : CpiHandler) : Prop :=
  ∀ (matcherProg matcherCtx extraAcc lpPfl reqPtr packedMeta : UInt64) (s s' : SvmState),
    s.cpiHandler = handler →
    readPubkey s (AccountView.ownerPtr matcherCtx) = readPubkey s (AccountView.keyPtr matcherProg) →
    Program.cpiCallMatcher matcherProg matcherCtx extraAcc lpPfl reqPtr packedMeta s = .ok () s' →
    readPubkey s (AccountView.keyPtr matcherProg) ≠ splTokenProgId ∧
    s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    s.stackSp.toNat - 256 ≤ s'.stackSp.toNat ∧
    (∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat < accMemLo.toNat → s'.mem a = s.mem a) ∧
    (∀ a : UInt64, accMemLo.toNat ≤ a.toNat →
      (∀ dlen : UInt64, s.readU64 (matcherCtx + ABI.accDataLenOffset) = dlen →
        ¬ inSpan (AccountView.dataPtr matcherCtx) dlen a) →
      s'.mem a = s.mem a)

/-- Multi-market conservation & frame relation for Op 23 (`k ∈ [1..8]` distinct markets, 2 portfolios). -/
structure MultiMktRel (d p1 p2 : Ptr) (mkts : List AccountView) (s s' : SvmState) : Prop where
  frame : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
    ¬ inSpan d DexOff.size a →
    ¬ inSpan p1 PflOff.size a →
    ¬ inSpan p2 PflOff.size a →
    (∀ m ∈ mkts, ¬ inSpan (AccountView.dataPtr m) MktOff.size a) →
    s'.mem a = s.mem a
  dexMeta  : DexMetaEq d s s'
  pflMeta1 : PflMetaEq p1 s s'
  pflMeta2 : PflMetaEq p2 s s'
  mktMeta  : ∀ m ∈ mkts, MktMetaEq (AccountView.dataPtr m) s s'
  fiveSum  : dexFiveSum s' d = dexFiveSum s d
  capSync  : (s'.readU64 (d + DexOff.totalCapital)).toNat + pflCap s p1 + pflCap s p2 =
             (s.readU64 (d + DexOff.totalCapital)).toNat + pflCap s' p1 + pflCap s' p2
  insSync  : (s'.readU64 (d + DexOff.totalInsurance)).toNat +
               mkts.foldl (fun acc m => acc + mktIns s (AccountView.dataPtr m)) 0 =
             (s.readU64 (d + DexOff.totalInsurance)).toNat +
               mkts.foldl (fun acc m => acc + mktIns s' (AccountView.dataPtr m)) 0
  resSync  : (s'.readU64 (d + DexOff.totalResidual)).toNat +
               mkts.foldl (fun acc m => acc + mktRes s (AccountView.dataPtr m)) 0 =
             (s.readU64 (d + DexOff.totalResidual)).toNat +
               mkts.foldl (fun acc m => acc + mktRes s' (AccountView.dataPtr m)) 0
  rewSync  : (s'.readU64 (d + DexOff.totalRewards)).toNat +
               mkts.foldl (fun acc m => acc + mktRew s (AccountView.dataPtr m)) 0 =
             (s.readU64 (d + DexOff.totalRewards)).toNat +
               mkts.foldl (fun acc m => acc + mktRew s' (AccountView.dataPtr m)) 0
  tombUnch : ∀ m ∈ mkts, s.mem (AccountView.dataPtr m + MktOff.status) = STATUS_TOMBSTONED →
             mktIns s' (AccountView.dataPtr m) = mktIns s (AccountView.dataPtr m) ∧
             mktRes s' (AccountView.dataPtr m) = mktRes s (AccountView.dataPtr m) ∧
             mktRew s' (AccountView.dataPtr m) = mktRew s (AccountView.dataPtr m)
  stackLe  : s'.stackSp.toNat ≤ s.stackSp.toNat
  mktInsPres : ∀ m ∈ mkts, MktInsPres (AccountView.dataPtr m) s s'

theorem MultiMktRel.refl (d p1 p2 : Ptr) (mkts : List AccountView) (s : SvmState) :
    MultiMktRel d p1 p2 mkts s s :=
  ⟨fun _ _ _ _ _ _ => rfl, DexMetaEq.refl d s, PflMetaEq.refl p1 s, PflMetaEq.refl p2 s,
   fun m _ => MktMetaEq.refl (AccountView.dataPtr m) s, rfl, rfl, rfl, rfl, rfl,
   fun _ _ _ => ⟨rfl, rfl, rfl⟩, Nat.le_refl _, fun m _ => MktInsPres.refl (AccountView.dataPtr m) s⟩

theorem MultiMktRel.trans {d p1 p2 : Ptr} {mkts : List AccountView} {s₁ s₂ s₃ : SvmState}
    (h1 : MultiMktRel d p1 p2 mkts s₁ s₂) (h2 : MultiMktRel d p1 p2 mkts s₂ s₃) :
    MultiMktRel d p1 p2 mkts s₁ s₃ :=
  ⟨fun a hLo hD hP1 hP2 hM => (h2.frame a hLo hD hP1 hP2 hM).trans (h1.frame a hLo hD hP1 hP2 hM),
   h1.dexMeta.trans h2.dexMeta, h1.pflMeta1.trans h2.pflMeta1, h1.pflMeta2.trans h2.pflMeta2,
   fun m hm => (h1.mktMeta m hm).trans (h2.mktMeta m hm),
   h2.fiveSum.trans h1.fiveSum,
   by have := h1.capSync; have := h2.capSync; omega,
   by have := h1.insSync; have := h2.insSync; omega,
   by have := h1.resSync; have := h2.resSync; omega,
   by have := h1.rewSync; have := h2.rewSync; omega,
   fun m hm ht => by
     have hStEq : s₂.mem (AccountView.dataPtr m + MktOff.status) = s₁.mem (AccountView.dataPtr m + MktOff.status) :=
       (h1.mktMeta m hm).2.1
     have ht2 : s₂.mem (AccountView.dataPtr m + MktOff.status) = STATUS_TOMBSTONED := hStEq.trans ht
     have ⟨a1, a2, a3⟩ := h1.tombUnch m hm ht
     have ⟨b1, b2, b3⟩ := h2.tombUnch m hm ht2
     exact ⟨b1.trans a1, b2.trans a2, b3.trans a3⟩,
   Nat.le_trans h2.stackLe h1.stackLe,
   fun m hm => (h1.mktInsPres m hm).trans (h2.mktInsPres m hm)⟩

/-- Lift a single-market `KernelRel2 d (AccountView.dataPtr m) p1 p2` into `MultiMktRel d p1 p2 mkts`! -/
private theorem kernelRel2_lift_multiMkt {d p1 p2 : Ptr} {mkts : List AccountView} {m : AccountView}
    {s s' : SvmState}
    (hNodup : mkts.Nodup) (hmIn : m ∈ mkts)
    (hValidAll : ∀ x ∈ mkts, ValidLayout2 d (AccountView.dataPtr x) p1 p2)
    (hPairDisj : ∀ x ∈ mkts, ∀ y ∈ mkts, x ≠ y →
      spansDisjoint (AccountView.dataPtr x) MktOff.size (AccountView.dataPtr y) MktOff.size)
    (hNotTomb : s.mem (AccountView.dataPtr m + MktOff.status) ≠ STATUS_TOMBSTONED)
    (hR : KernelRel2 d (AccountView.dataPtr m) p1 p2 s s') :
    MultiMktRel d p1 p2 mkts s s' := by
  have hOtherMem : ∀ x ∈ mkts, x ≠ m → memEqRange s'.mem s.mem (AccountView.dataPtr x) MktOff.size := by
    intro x hx hne a ha
    have hLx := hValidAll x hx
    exact hR.memOutside a (by unfold inSpan at ha; have := hLx.l1.mLo; omega)
      (spansDisjoint_not_inSpan' hLx.l1.dm.symm ha)
      (spansDisjoint_not_inSpan' (hPairDisj x hx m hmIn hne) ha)
      (spansDisjoint_not_inSpan' hLx.l1.mp ha)
      (spansDisjoint_not_inSpan' hLx.l2.mp ha)
  have hOtherIns : ∀ x ∈ mkts, x ≠ m → mktIns s' (AccountView.dataPtr x) = mktIns s (AccountView.dataPtr x) :=
    fun x hx hne => congrArg UInt64.toNat (readU64_eq_of_memEqRange s' s rfl rfl (hOtherMem x hx hne) (hValidAll x hx).l1.mHi (by decide))
  have hOtherRes : ∀ x ∈ mkts, x ≠ m → mktRes s' (AccountView.dataPtr x) = mktRes s (AccountView.dataPtr x) :=
    fun x hx hne => congrArg UInt64.toNat (readU64_eq_of_memEqRange s' s rfl rfl (hOtherMem x hx hne) (hValidAll x hx).l1.mHi (by decide))
  have hOtherRew : ∀ x ∈ mkts, x ≠ m → mktRew s' (AccountView.dataPtr x) = mktRew s (AccountView.dataPtr x) :=
    fun x hx hne => congrArg UInt64.toNat (readU64_eq_of_memEqRange s' s rfl rfl (hOtherMem x hx hne) (hValidAll x hx).l1.mHi (by decide))
  refine ⟨fun a hLo hD hP1 hP2 hM => hR.memOutside a hLo hD (hM m hmIn) hP1 hP2,
    hR.dexMeta, hR.pfl1Meta, hR.pfl2Meta, ?_, hR.fiveEq, hR.capSync, ?_, ?_, ?_, ?_, hR.stackLe, ?_⟩
  · intro x hx
    by_cases hxm : x = m
    · subst hxm; exact hR.mktMeta
    · have hEq := hOtherMem x hx hxm; have hLx := hValidAll x hx
      refine ⟨readU32_eq_of_memEqRange s' s rfl rfl hEq hLx.l1.mHi (by decide),
        hEq (AccountView.dataPtr x + MktOff.status) (by have : MktOff.status.toNat = 4 := rfl; have : MktOff.size.toNat = 416 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr x) MktOff.status (by have := hLx.l1.mHi; omega); exact ⟨by omega, by omega⟩),
        readPubkey_eq_of_mem_span_pure s' s _ (by have : MktOff.dex.toNat = 16 := rfl; have : MktOff.size.toNat = 416 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr x) MktOff.dex (by have := hLx.l1.mHi; omega); have := hLx.l1.mHi; omega) (fun a h1 h2 => hEq a (by have : MktOff.dex.toNat = 16 := rfl; have : MktOff.size.toNat = 416 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr x) MktOff.dex (by have := hLx.l1.mHi; omega); exact ⟨by omega, by omega⟩)),
        readU64_eq_of_memEqRange s' s rfl rfl hEq hLx.l1.mHi (by decide)⟩
  · have hSum := foldl_sum_update_one (fun x => mktIns s (AccountView.dataPtr x)) (fun x => mktIns s' (AccountView.dataPtr x)) mkts m hNodup hmIn hOtherIns
    have := hR.insSync; omega
  · have hSum := foldl_sum_update_one (fun x => mktRes s (AccountView.dataPtr x)) (fun x => mktRes s' (AccountView.dataPtr x)) mkts m hNodup hmIn hOtherRes
    have := hR.resSync; omega
  · have hSum := foldl_sum_update_one (fun x => mktRew s (AccountView.dataPtr x)) (fun x => mktRew s' (AccountView.dataPtr x)) mkts m hNodup hmIn hOtherRew
    have := hR.rewSync; omega
  · intro x hx ht
    by_cases hxm : x = m
    · subst hxm; exact absurd ht hNotTomb
    · exact ⟨hOtherIns x hx hxm, hOtherRes x hx hxm, hOtherRew x hx hxm⟩
  · intro x hx
    by_cases hxm : x = m
    · subst hxm; exact hR.mktInsPres
    · have hEq := hOtherMem x hx hxm; have hLx := hValidAll x hx
      refine ⟨?_, readU64_eq_of_memEqRange s' s rfl rfl hEq hLx.l1.mHi (by decide), fun _ _ => by rw [hOtherIns x hx hxm]; exact Nat.le_refl _⟩
      unfold SvmState.readU16
      have h6 : MktOff.maxFrontBps.toNat = 6 := rfl
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have h416 : MktOff.size.toNat = 416 := rfl
      have hA6 := u64_add_toNat_noWrap (AccountView.dataPtr x) MktOff.maxFrontBps (by have := hLx.l1.mHi; omega)
      have hA7 := u64_add_toNat_noWrap (AccountView.dataPtr x + MktOff.maxFrontBps) 1 (by have := hLx.l1.mHi; omega)
      rw [hEq (AccountView.dataPtr x + MktOff.maxFrontBps) ⟨by omega, by omega⟩,
          hEq (AccountView.dataPtr x + MktOff.maxFrontBps + 1) ⟨by omega, by omega⟩]

private theorem checkDistinctMarketIdLoop_ok_spec {mktArr mid j count : UInt64} {s s' : SvmState}
    (h : Program.checkDistinctMarketIdLoop mktArr mid j count s = .ok () s') :
    s' = s ∧ ∀ l : Nat, j.toNat ≤ l → l < count.toNat →
      s.readU64 (AccountView.dataPtr (s.readU64 (mktArr + UInt64.ofNat l * 8)) + MktOff.marketId) ≠ mid := by
  have hGen : ∀ (rem : Nat) (j : UInt64), count.toNat - j.toNat = rem →
      Program.checkDistinctMarketIdLoop mktArr mid j count s = .ok () s' →
      s' = s ∧ ∀ l : Nat, j.toNat ≤ l → l < count.toNat →
        s.readU64 (AccountView.dataPtr (s.readU64 (mktArr + UInt64.ofNat l * 8)) + MktOff.marketId) ≠ mid := by
    intro rem; induction rem with
    | zero =>
      intro j hrem hcall; rw [Program.checkDistinctMarketIdLoop] at hcall
      have hge : ¬ (j < count) := fun hlt => by have := UInt64.lt_iff_toNat_lt.mp hlt; omega
      simp only [hge, ↓reduceDIte] at hcall; cases hcall
      exact ⟨rfl, fun l hl1 hl2 => by omega⟩
    | succ r ih =>
      intro j hrem hcall; rw [Program.checkDistinctMarketIdLoop] at hcall
      have hlt : j < count := UInt64.lt_iff_toNat_lt.mpr (by omega)
      simp only [hlt, ↓reduceDIte] at hcall
      obtain ⟨pm, a1, ha1, ka1⟩ := bind_ok_elim hcall; have ⟨hpm, hsa1⟩ := loadU64_ok_pure ha1; subst a1
      obtain ⟨pmid, a2, ha2, ka2⟩ := bind_ok_elim ka1; have ⟨hpmid, hsa2⟩ := loadU64_ok_pure ha2; subst a2
      obtain ⟨_, a3, ha3, ka3⟩ := bind_ok_elim ka2; have ⟨hne, hsa3⟩ := require_ok_elim ha3; subst a3
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hj1 : (j + 1).toNat = j.toNat + 1 := u64_add_toNat_noWrap j 1 (by have := count.toNat_lt; omega)
      have ⟨hs', hRest⟩ := ih (j + 1) (by omega) ka3
      refine ⟨hs', fun l hl1 hl2 => ?_⟩
      by_cases hlj : l = j.toNat
      · subst hlj; rw [UInt64.ofNat_toNat, ← hpm, ← hpmid]; exact bne_iff_ne.mp hne
      · exact hRest l (by omega) hl2
  exact hGen (count.toNat - j.toNat) j rfl h

private theorem validateMatcherLeg_ok_eq {legRetPtr maxQty limitPrice : UInt64} {tib : UInt8}
    {res : UInt64 × UInt64} {s s' : SvmState}
    (h : Program.validateMatcherLeg legRetPtr maxQty limitPrice tib s = .ok res s') : s' = s := by
  unfold Program.validateMatcherLeg at h
  obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim h; have ⟨_, hsa1⟩ := loadU64_ok_pure ha1; subst a1
  obtain ⟨_, a2, ha2, ka2⟩ := bind_ok_elim ka1; have ⟨_, hsa2⟩ := loadU64_ok_pure ha2; subst a2
  obtain ⟨_, a3, ha3, ka3⟩ := bind_ok_elim ka2; have ⟨_, hsa3⟩ := require_ok_elim ha3; subst a3
  by_cases hlp : (limitPrice != 0) = true
  · replace ka3 := ops12_ite_true hlp ka3
    by_cases ht : (tib != 0) = true
    · replace ka3 := ops12_ite_true ht ka3
      obtain ⟨_, a4, ha4, ka4⟩ := bind_ok_elim ka3; have ⟨_, hsa4⟩ := require_ok_elim ha4; subst a4
      cases ka4; rfl
    · replace ka3 := ops12_ite_false ht ka3
      obtain ⟨_, a4, ha4, ka4⟩ := bind_ok_elim ka3; have ⟨_, hsa4⟩ := require_ok_elim ha4; subst a4
      cases ka4; rfl
  · replace ka3 := ops12_ite_false hlp ka3; cases ka3; rfl

private theorem nextCursor_of_memAbove {a b : AccountView} {s₁ s₂ : SvmState}
    (hLo : ACC_MEM_LO.toNat ≤ a.toNat) (hHi : s₁.mem a = ABI.nonDupMarker → a.toNat + 88 < 2 ^ 64)
    (hEq : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s₂.mem x = s₁.mem x)
    (h : AccountView.nextCursor a s₂ = .ok b s₂) :
    AccountView.nextCursor a s₁ = .ok b s₁ := by
  unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at h ⊢
  simp only [Bind.bind, SolanaM.bind, Pure.pure] at h ⊢
  have hDup : s₂.mem a = s₁.mem a := hEq a hLo
  by_cases hd : (s₁.readU8 a == ABI.nonDupMarker) = true
  · have hNd : s₁.mem a = ABI.nonDupMarker := beq_iff_eq.mp hd
    have hHi' : a.toNat + 88 < 2 ^ 64 := hHi hNd
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hAdd := u64_add_toNat_noWrap a ABI.accDataLenOffset (by omega)
    have hLen : s₂.readU64 (a + ABI.accDataLenOffset) = s₁.readU64 (a + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_span_pure s₂ s₁ (a + ABI.accDataLenOffset) (by omega) (fun x hx1 _ => hEq x (by omega))
    have hd2 : (s₂.readU8 a == ABI.nonDupMarker) = true := by
      unfold SvmState.readU8 at hd ⊢; rw [hDup]; exact hd
    simp only [hd2, ↓reduceIte] at h
    simp only [hd, ↓reduceIte]
    dsimp only [SolanaM.bind, SolanaM.pure] at h ⊢
    rw [hLen] at h; injection h with hb _; rw [hb]
  · have hd2 : ¬ ((s₂.readU8 a == ABI.nonDupMarker) = true) := by
      unfold SvmState.readU8 at hd ⊢; rw [hDup]; exact hd
    rw [ite_eq_right_iff.mpr (fun h => absurd h hd2)] at h
    rw [ite_eq_right_iff.mpr (fun h => absurd h hd)]
    dsimp only [SolanaM.pure] at h ⊢
    injection h with hb _; rw [hb]

theorem cursorReachableN_trans {a b c : AccountView} {s : SvmState} {d1 d2 : Nat}
    (h1 : CursorReachableN a s d1 b) (h2 : CursorReachableN b s d2 c) :
    CursorReachableN a s (d1 + d2) c := by
  induction h2 with
  | zero => simpa using h1
  | next _ hstep ih =>
    simpa [Nat.add_assoc] using CursorReachableN.next ih hstep

private theorem cursorReachableN_of_memAbove {acc0 m : AccountView} {s₁ s₂ : SvmState} {bound d : Nat}
    (hSlot : ∀ d' a, d' < bound → CursorReachableN acc0 s₁ d' a →
      ACC_MEM_LO.toNat ≤ a.toNat ∧ (s₁.mem a = ABI.nonDupMarker → a.toNat + 88 < 2 ^ 64))
    (hEq : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s₂.mem x = s₁.mem x)
    (hd : d ≤ bound)
    (h : CursorReachableN acc0 s₂ d m) : CursorReachableN acc0 s₁ d m := by
  induction h with
  | zero => exact .zero
  | @next d' a b _ hstep ih =>
    have h1 := ih (by omega)
    have ⟨hLo, hHi⟩ := hSlot d' a (by omega) h1
    exact .next h1 (nextCursor_of_memAbove hLo hHi hEq hstep)

/-- `prepMatcherOffersLoop` writes ONLY to `mktArr[i*8..k*8)` and `reqBuf[32+i*48..32+k*48)` (both
    strictly below `ACC_MEM_LO` and disjoint from `ctxBuf`!), preserves `stackSp`, and populates
    `mktArr[0..k)` with `k` validated, pairwise-distinct, cursor-reachable markets bound to `dex` and `progId`! -/
private theorem prepMatcherOffersLoop_spec
    {dexKeyPtr progId ixPtr mktArr reqBuf k curSlot ctxBuf : UInt64}
    (hkLe : k.toNat ≤ MAX_LEGS.toNat)
    (hCtxLo : ctxBuf.toNat + 56 ≤ reqBuf.toNat)
    (hReqLo : reqBuf.toNat + 416 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ ACC_MEM_LO.toNat)
    (hDexKLo : ACC_MEM_LO.toNat ≤ dexKeyPtr.toNat ∧ dexKeyPtr.toNat + 32 < 2 ^ 64)
    (hProgLo : ACC_MEM_LO.toNat ≤ progId.toNat ∧ progId.toNat + 32 < 2 ^ 64) :
    ∀ (rem : Nat) (i curMkt afterMkts : UInt64) (s s' : SvmState),
      MAX_LEGS.toNat - i.toNat = rem →
      s.readU64 (ctxBuf + 0)  = dexKeyPtr →
      s.readU64 (ctxBuf + 8)  = progId →
      s.readU64 (ctxBuf + 16) = ixPtr →
      s.readU64 (ctxBuf + 24) = mktArr →
      s.readU64 (ctxBuf + 32) = reqBuf →
      s.readU64 (ctxBuf + 40) = k →
      s.readU64 (ctxBuf + 48) = curSlot →
      Program.prepMatcherOffersLoop curMkt ctxBuf i s = .ok afterMkts s' →
      s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
      (∀ a : UInt64,
        (a.toNat < reqBuf.toNat + 32 ∨ (reqBuf.toNat + 416 ≤ a.toNat ∧ a.toNat < mktArr.toNat + i.toNat * 8) ∨
          mktArr.toNat + 64 ≤ a.toNat) →
        s'.mem a = s.mem a) ∧
      ((∀ d a, d < k.toNat - i.toNat → CursorReachableN curMkt s d a →
          ACC_MEM_LO.toNat ≤ a.toNat ∧ (s.mem a = ABI.nonDupMarker → a.toNat + 88 < 2 ^ 64)) →
       CursorReachableN curMkt s (k.toNat - i.toNat) afterMkts ∧
       ∀ l : Nat, i.toNat ≤ l → l < k.toNat →
         let m := s'.readU64 (mktArr + UInt64.ofNat l * 8)
         CursorReachableN curMkt s (l - i.toNat) m ∧ s.readU64 (m + ABI.accDataLenOffset) = MktOff.size ∧
         s.mem m = ABI.nonDupMarker) ∧
      (∀ l : Nat, i.toNat ≤ l → l < k.toNat →
        let m := s'.readU64 (mktArr + UInt64.ofNat l * 8)
        ValidAccBuf m MktOff.size →
        readPubkey s (AccountView.ownerPtr m) = readPubkey s progId ∧
        s.readU64 (m + ABI.accDataLenOffset) = MktOff.size ∧
        s.readU32 (AccountView.dataPtr m) = MAGIC_MARKET ∧
        readPubkey s dexKeyPtr = readPubkey s (AccountView.dataPtr m + MktOff.dex) ∧
        (∀ l' : Nat, l' < l →
          ValidAccBuf (s'.readU64 (mktArr + UInt64.ofNat l' * 8)) MktOff.size →
          s.readU64 (AccountView.dataPtr (s'.readU64 (mktArr + UInt64.ofNat l' * 8)) + MktOff.marketId) ≠
          s.readU64 (AccountView.dataPtr m + MktOff.marketId))) := by
  intro rem; induction rem with
  | zero =>
    intro i curMkt afterMkts s s' hrem _ _ _ _ _ _ _ hcall
    rw [Program.prepMatcherOffersLoop] at hcall
    have hge : ¬ (i < MAX_LEGS) := fun hlt => by have := UInt64.lt_iff_toNat_lt.mp hlt; omega
    simp only [hge, ↓reduceDIte] at hcall; cases hcall
    exact ⟨rfl, rfl, fun _ _ => rfl, fun _ => ⟨by rw [show k.toNat - i.toNat = 0 by omega]; exact .zero, fun l hl1 hl2 => by omega⟩, fun l hl1 hl2 => by omega⟩
  | succ r ih =>
    intro i curMkt afterMkts s s' hrem hc0 hc8 hc16 hc24 hc32 hc40 hc48 hcall
    rw [Program.prepMatcherOffersLoop] at hcall
    have hM8 : MAX_LEGS.toNat = 8 := rfl
    have hltMax : i < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr (by omega)
    simp only [hltMax, ↓reduceDIte] at hcall
    obtain ⟨k', a1, ha1, ka1⟩ := bind_ok_elim hcall; have ⟨hk', hsa1⟩ := loadU64_ok_pure ha1; subst a1
    have hkEq : k' = k := by rw [hk', hc40]
    rw [hkEq] at ka1
    by_cases hik : i < k
    · replace ka1 := ops12_ite_true hik ka1
      have hikN : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hik
      obtain ⟨d0, a2, ha2, ka2⟩ := bind_ok_elim ka1; have ⟨hd0, hsa2⟩ := loadU64_ok_pure ha2; subst a2
      obtain ⟨p0, a3, ha3, ka3⟩ := bind_ok_elim ka2; have ⟨hp0, hsa3⟩ := loadU64_ok_pure ha3; subst a3
      obtain ⟨ix0, a4, ha4, ka4⟩ := bind_ok_elim ka3; have ⟨hix0, hsa4⟩ := loadU64_ok_pure ha4; subst a4
      obtain ⟨ma0, a5, ha5, ka5⟩ := bind_ok_elim ka4; have ⟨hma0, hsa5⟩ := loadU64_ok_pure ha5; subst a5
      obtain ⟨rb0, a6, ha6, ka6⟩ := bind_ok_elim ka5; have ⟨hrb0, hsa6⟩ := loadU64_ok_pure ha6; subst a6
      have hd0' : d0 = dexKeyPtr := (by rw [hd0, hc0]); subst d0
      have hp0' : p0 = progId := (by rw [hp0, hc8]); subst p0
      have hix0' : ix0 = ixPtr := (by rw [hix0, hc16]); subst ix0
      have hma0' : ma0 = mktArr := (by rw [hma0, hc24]); subst ma0
      have hrb0' : rb0 = reqBuf := (by rw [hrb0, hc32]); subst rb0
      obtain ⟨mb, a7, ha7, ka7⟩ := bind_ok_elim ka6; have ⟨hmb, hsa7⟩ := rawLoadU8_ok_pure ha7; subst a7
      obtain ⟨_, a8, ha8, ka8⟩ := bind_ok_elim ka7; have ⟨hmbEq, hsa8⟩ := require_ok_elim ha8; subst a8
      have hCurNd : s.mem curMkt = ABI.nonDupMarker := by change s.readU8 curMkt = _; rw [← hmb]; exact beq_iff_eq.mp hmbEq
      obtain ⟨_, a9, ha9, ka9⟩ := bind_ok_elim ka8; rw [requireWritable_ok_pure ha9] at ka9
      obtain ⟨_, a10, ha10, ka10⟩ := bind_ok_elim ka9
      have ⟨hsa10, hOwn, hLen, hMag⟩ := checkOwnedMagic_ok_pure ha10; subst a10
      obtain ⟨_, a11, ha11, ka11⟩ := bind_ok_elim ka10; have ⟨hsa11, hDex⟩ := requireKeyEq_ok_pure ha11; subst a11
      obtain ⟨mid, a12, ha12, ka12⟩ := bind_ok_elim ka11; have ⟨hmid, hsa12⟩ := loadU64_ok_pure ha12; subst a12
      obtain ⟨_, a13, ha13, ka13⟩ := bind_ok_elim ka12
      have ⟨hsa13, hDist⟩ := checkDistinctMarketIdLoop_ok_spec ha13; subst a13
      obtain ⟨_, b1, hb1, kb1⟩ := bind_ok_elim ka13; have hsb1 := storeU64_ok_pure hb1
      obtain ⟨mode, b2, hb2, kb2⟩ := bind_ok_elim kb1; have ⟨_, hsb2⟩ := loadU8_ok_pure hb2; subst b2
      obtain ⟨tL, b3, hb3, kb3⟩ := bind_ok_elim kb2; have ⟨_, hsb3⟩ := loadU8_ok_pure hb3; subst b3
      obtain ⟨mq, b4, hb4, kb4⟩ := bind_ok_elim kb3; have ⟨_, hsb4⟩ := loadU64_ok_pure hb4; subst b4
      obtain ⟨lp, b5, hb5, kb5⟩ := bind_ok_elim kb4; have ⟨_, hsb5⟩ := loadU64_ok_pure hb5; subst b5
      obtain ⟨_, b6, hb6, kb6⟩ := bind_ok_elim kb5; have ⟨_, hsb6⟩ := require_ok_elim hb6; subst b6
      obtain ⟨cs, b7, hb7, kb7⟩ := bind_ok_elim kb6; have ⟨_, hsb7⟩ := loadU64_ok_pure hb7; subst b7
      obtain ⟨rs, b8, hb8, kb8⟩ := bind_ok_elim kb7; have ⟨_, hsb8⟩ := loadU64_ok_pure hb8; subst b8
      obtain ⟨al, b9, hb9, kb9⟩ := bind_ok_elim kb8; have ⟨_, hsb9⟩ := loadU64_ok_pure hb9; subst b9
      obtain ⟨as_, b10, hb10, kb10⟩ := bind_ok_elim kb9; have ⟨_, hsb10⟩ := loadU64_ok_pure hb10; subst b10
      obtain ⟨_, c1, hc1', kc1⟩ := bind_ok_elim kb10; have hsc1 := storeU8_ok_pure hc1'
      obtain ⟨_, c2, hc2', kc2⟩ := bind_ok_elim kc1; have hsc2 := storeU8_ok_pure hc2'
      obtain ⟨_, c3, hc3', kc3⟩ := bind_ok_elim kc2; have hsc3 := storeU8_ok_pure hc3'
      obtain ⟨_, c4, hc4', kc4⟩ := bind_ok_elim kc3; have hsc4 := storeU64_ok_pure hc4'
      obtain ⟨_, c5, hc5', kc5⟩ := bind_ok_elim kc4; have hsc5 := storeU64_ok_pure hc5'
      obtain ⟨_, c6, hc6', kc6⟩ := bind_ok_elim kc5; have hsc6 := storeU64_ok_pure hc6'
      obtain ⟨mp, c7, hc7', kc7⟩ := bind_ok_elim kc6; have ⟨_, hsc7⟩ := loadU64_ok_pure hc7'; subst c7
      obtain ⟨_, c8, hc8', kc8⟩ := bind_ok_elim kc7; have hsc8 := storeU64_ok_pure hc8'
      obtain ⟨mmb, c9, hc9', kc9⟩ := bind_ok_elim kc8; have ⟨_, hsc9⟩ := loadU64_ok_pure hc9'; subst c9
      obtain ⟨_, c10, hc10', kc10⟩ := bind_ok_elim kc9; have hsc10 := storeU64_ok_pure hc10'
      obtain ⟨nxt, c11, hc11', kc11⟩ := bind_ok_elim kc10; have hsc11 := nextCursor_ok_pure hc11'; subst c11
      have hLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl; have h48 : (48 : UInt64).toNat = 48 := rfl
      have hi8 : (i * 8).toNat = i.toNat * 8 := by rw [UInt64.toNat_mul, h8, Nat.mod_eq_of_lt (by omega)]
      have hMaAdd := u64_add_toNat_noWrap mktArr (i * 8) (by omega)
      have hi48 : (i * 48).toNat = i.toNat * 48 := by rw [UInt64.toNat_mul, h48, Nat.mod_eq_of_lt (by omega)]
      have hRb32 := u64_add_toNat_noWrap reqBuf 32 (by omega)
      have hROff := u64_add_toNat_noWrap (reqBuf + 32) (i * 48) (by omega)
      let rOff := reqBuf + 32 + i * 48
      have hrOffN : rOff.toNat = reqBuf.toNat + 32 + i.toNat * 48 := by dsimp only [rOff]; omega
      rw [hc32] at hsc1 hsc2 hsc3 hsc4 hsc5 hsc6 hsc8 hsc10
      rw [hc24] at hsb1 hDist
      rw [hc8] at hOwn
      rw [hc0] at hDex
      have hStepOut : ∀ a : UInt64,
          (a.toNat < reqBuf.toNat + 32 ∨ (reqBuf.toNat + 416 ≤ a.toNat ∧ ¬ inSpan (mktArr + i * 8) 8 a)) →
          c10.mem a = s.mem a := by
        intro a ha
        have hOutR : ∀ off len : UInt64, off.toNat + len.toNat ≤ 48 → ¬ inSpan (rOff + off) len a := fun off len hfit hin => by
          have := u64_add_toNat_noWrap rOff off (by omega); unfold inSpan at hin; rcases ha with h1 | ⟨h1, _⟩ <;> omega
        have hOutR1 : ∀ off : UInt64, off.toNat < 48 → a ≠ rOff + off := fun off hfit heq => by
          have := u64_add_toNat_noWrap rOff off (by omega); rw [heq] at ha; rcases ha with h1 | ⟨h1, _⟩ <;> omega
        have hNoWrapR : ∀ off : UInt64, off.toNat + 8 ≤ 48 → (rOff + off).toNat + 8 < 2 ^ 64 := fun off hfit => by
          have := u64_add_toNat_noWrap rOff off (by omega); omega
        rw [hsc10, mem_writeU64_outside_pure c8 _ a _ (hNoWrapR 40 (by decide)) (hOutR 40 8 (by decide)),
            hsc8,  mem_writeU64_outside_pure c6 _ a _ (hNoWrapR 32 (by decide)) (hOutR 32 8 (by decide)),
            hsc6,  mem_writeU64_outside_pure c5 _ a _ (hNoWrapR 24 (by decide)) (hOutR 24 8 (by decide)),
            hsc5,  mem_writeU64_outside_pure c4 _ a _ (hNoWrapR 16 (by decide)) (hOutR 16 8 (by decide)),
            hsc4,  mem_writeU64_outside_pure c3 _ a _ (hNoWrapR 8  (by decide)) (hOutR 8  8 (by decide)),
            hsc3,  mem_writeU8_other c2 _ a _ (hOutR1 2 (by decide)),
            hsc2,  mem_writeU8_other c1 _ a _ (hOutR1 1 (by decide)),
            hsc1,  mem_writeU8_other b1 _ a _ (hOutR1 0 (by decide)),
            hsb1,  mem_writeU64_outside_pure s  _ a _ (by omega) (fun hin => by
              rcases ha with h1 | ⟨_, h2⟩
              · omega
              · exact h2 hin)]
      have hCtxEq : ∀ off : UInt64, off.toNat + 8 ≤ 56 → c10.readU64 (ctxBuf + off) = s.readU64 (ctxBuf + off) := fun off hfit => by
        have := u64_add_toNat_noWrap ctxBuf off (by omega)
        exact readU64_eq_of_mem_span_pure c10 s _ (by omega) (fun a h1 h2 => hStepOut a (Or.inl (by omega)))
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hi1 : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap i 1 (by omega)
      have ⟨hSpRec, hCpiRec, hMemRec, hReachRec, hMktsRec⟩ := ih (i + 1) nxt afterMkts c10 s' (by omega)
        (by rw [hCtxEq 0 (by decide), hc0]) (by rw [hCtxEq 8 (by decide), hc8])
        (by rw [hCtxEq 16 (by decide), hc16]) (by rw [hCtxEq 24 (by decide), hc24])
        (by rw [hCtxEq 32 (by decide), hc32]) (by rw [hCtxEq 40 (by decide), hc40])
        (by rw [hCtxEq 48 (by decide), hc48]) kc11
      have hSpC10 : c10.stackSp = s.stackSp := by rw [hsc10, hsc8, hsc6, hsc5, hsc4, hsc3, hsc2, hsc1, hsb1]; rfl
      have hCpiC10 : c10.cpiHandler = s.cpiHandler := by rw [hsc10, hsc8, hsc6, hsc5, hsc4, hsc3, hsc2, hsc1, hsb1]; rfl
      have hC10Mkt : c10.readU64 (mktArr + i * 8) = curMkt := by
        have hEqB1 : c10.readU64 (mktArr + i * 8) = b1.readU64 (mktArr + i * 8) := by
          apply readU64_eq_of_mem_span_pure c10 b1 _ (by omega)
          intro a h1 h2
          have hOutR : ∀ off len : UInt64, off.toNat + len.toNat ≤ 48 → ¬ inSpan (rOff + off) len a := fun off len hfit hin => by
            have := u64_add_toNat_noWrap rOff off (by omega); unfold inSpan at hin; omega
          have hOutR1 : ∀ off : UInt64, off.toNat < 48 → a ≠ rOff + off := fun off hfit heq => by
            have := u64_add_toNat_noWrap rOff off (by omega); rw [heq] at h1 h2; omega
          have hNoWrapR : ∀ off : UInt64, off.toNat + 8 ≤ 48 → (rOff + off).toNat + 8 < 2 ^ 64 := fun off hfit => by
            have := u64_add_toNat_noWrap rOff off (by omega); omega
          rw [hsc10, mem_writeU64_outside_pure c8 _ a _ (hNoWrapR 40 (by decide)) (hOutR 40 8 (by decide)),
              hsc8,  mem_writeU64_outside_pure c6 _ a _ (hNoWrapR 32 (by decide)) (hOutR 32 8 (by decide)),
              hsc6,  mem_writeU64_outside_pure c5 _ a _ (hNoWrapR 24 (by decide)) (hOutR 24 8 (by decide)),
              hsc5,  mem_writeU64_outside_pure c4 _ a _ (hNoWrapR 16 (by decide)) (hOutR 16 8 (by decide)),
              hsc4,  mem_writeU64_outside_pure c3 _ a _ (hNoWrapR 8  (by decide)) (hOutR 8  8 (by decide)),
              hsc3,  mem_writeU8_other c2 _ a _ (hOutR1 2 (by decide)),
              hsc2,  mem_writeU8_other c1 _ a _ (hOutR1 1 (by decide)),
              hsc1,  mem_writeU8_other b1 _ a _ (hOutR1 0 (by decide))]
        rw [hEqB1, hsb1, readU64_writeU64_same_pure]
      have hS'MktI : s'.readU64 (mktArr + i * 8) = curMkt := by
        rw [← hC10Mkt]
        exact readU64_eq_of_mem_span_pure s' c10 _ (by omega) (fun a h1 h2 =>
          hMemRec a (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      have hS'MktLt : ∀ l' : Nat, l' < i.toNat → s'.readU64 (mktArr + UInt64.ofNat l' * 8) = s.readU64 (mktArr + UInt64.ofNat l' * 8) := fun l' hl' => by
        have hl'N : (UInt64.ofNat l').toNat = l' := by
          show (BitVec.ofNat 64 l').toNat = l'; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hl8 : (UInt64.ofNat l' * 8).toNat = l' * 8 := by
          rw [UInt64.toNat_mul, hl'N, h8, Nat.mod_eq_of_lt (by omega)]
        have hAdd := u64_add_toNat_noWrap mktArr (UInt64.ofNat l' * 8) (by omega)
        exact readU64_eq_of_mem_span_pure s' s _ (by omega) (fun a h1 h2 => by
          rw [hMemRec a (Or.inr (Or.inl ⟨by omega, by omega⟩)),
              hStepOut a (Or.inr ⟨by omega, fun hin => by unfold inSpan at hin; omega⟩)])
      have hAccEq : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → c10.mem a = s.mem a := fun a haLo =>
        hStepOut a (Or.inr ⟨by omega, fun hin => by unfold inSpan at hin; omega⟩)
      refine ⟨hSpRec.trans hSpC10, hCpiRec.trans hCpiC10, fun a ha => ?_, fun hSlot => ?_, fun l hl1 hl2 => ?_⟩
      · rcases ha with h1 | ⟨h1, h2⟩ | h1
        · rw [hMemRec a (Or.inl h1), hStepOut a (Or.inl h1)]
        · rw [hMemRec a (Or.inr (Or.inl ⟨h1, by omega⟩)),
              hStepOut a (Or.inr ⟨h1, fun hin => by unfold inSpan at hin; omega⟩)]
        · rw [hMemRec a (Or.inr (Or.inr h1)),
              hStepOut a (Or.inr ⟨by omega, fun hin => by unfold inSpan at hin; omega⟩)]
      · have ⟨hCurLo, hCurHi⟩ := hSlot 0 curMkt (by omega) .zero
        have hStepS : AccountView.nextCursor curMkt s = .ok nxt s :=
          nextCursor_of_memAbove hCurLo hCurHi hAccEq hc11'
        have hNxtReach : CursorReachableN curMkt s 1 nxt := .next .zero hStepS
        have hSlotNxtS : ∀ d a, d < k.toNat - (i + 1).toNat → CursorReachableN nxt s d a →
            ACC_MEM_LO.toNat ≤ a.toNat ∧ (s.mem a = ABI.nonDupMarker → a.toNat + 88 < 2 ^ 64) :=
          fun d a hd ha => hSlot (1 + d) a (by omega) (cursorReachableN_trans hNxtReach ha)
        have hSlotNxtC10 : ∀ d a, d < k.toNat - (i + 1).toNat → CursorReachableN nxt c10 d a →
            ACC_MEM_LO.toNat ≤ a.toNat ∧ (c10.mem a = ABI.nonDupMarker → a.toNat + 88 < 2 ^ 64) :=
          fun d a hd ha =>
            let ⟨hL, hH⟩ := hSlotNxtS d a hd (cursorReachableN_of_memAbove hSlotNxtS hAccEq (by omega) ha)
            ⟨hL, fun hm => hH (by rw [← hAccEq a hL]; exact hm)⟩
        have ⟨hAfterRec, hMktsReachRec⟩ := hReachRec hSlotNxtC10
        have hAfterS : CursorReachableN curMkt s (k.toNat - i.toNat) afterMkts := by
          have h1 := cursorReachableN_trans hNxtReach (cursorReachableN_of_memAbove hSlotNxtS hAccEq (Nat.le_refl _) hAfterRec)
          have hEqD : 1 + (k.toNat - (i + 1).toNat) = k.toNat - i.toNat := by omega
          rwa [hEqD] at h1
        refine ⟨hAfterS, fun l hl1 hl2 => ?_⟩
        dsimp only
        by_cases hli : l = i.toNat
        · subst hli; rw [UInt64.ofNat_toNat, hS'MktI, Nat.sub_self]; exact ⟨.zero, hLen, hCurNd⟩
        · have ⟨hRec, hRecLen, hRecNd⟩ := hMktsReachRec l (by omega) hl2
          have hReachS' : CursorReachableN curMkt s (1 + (l - (i + 1).toNat)) (s'.readU64 (mktArr + UInt64.ofNat l * 8)) :=
            cursorReachableN_trans hNxtReach (cursorReachableN_of_memAbove hSlotNxtS hAccEq (by omega) hRec)
          have hReachS : CursorReachableN curMkt s (l - i.toNat) (s'.readU64 (mktArr + UInt64.ofNat l * 8)) := by
            have hEqD : 1 + (l - (i + 1).toNat) = l - i.toNat := by omega
            rwa [hEqD] at hReachS'
          have ⟨hmLo, hmHiF⟩ := hSlot (l - i.toNat) _ (by omega) hReachS
          have hmNdS : s.mem (s'.readU64 (mktArr + UInt64.ofNat l * 8)) = ABI.nonDupMarker := by
            rw [← hAccEq _ hmLo]; exact hRecNd
          have hmHi := hmHiF hmNdS
          have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
          have hAdd := u64_add_toNat_noWrap (s'.readU64 (mktArr + UInt64.ofNat l * 8)) ABI.accDataLenOffset (by omega)
          refine ⟨hReachS, ?_, hmNdS⟩
          rw [← readU64_eq_of_mem_span_pure c10 s _ (by omega) (fun x hx1 _ => hAccEq x (by omega))]
          exact hRecLen
      · dsimp only; intro hMBuf
        by_cases hli : l = i.toNat
        · subst hli; rw [UInt64.ofNat_toNat, hS'MktI]
          refine ⟨hOwn, hLen, hMag, hDex, fun l' hl' _ => ?_⟩
          rw [hS'MktLt l' hl', ← hmid]; exact hDist l' (Nat.zero_le _) hl'
        · have hC10Acc : AccMemUnchanged s c10 := ⟨hAccEq, by rw [hSpC10]; exact Nat.le_refl _, hCpiC10⟩
          have ⟨hO, hLe, hMg, hDx, hDs⟩ := hMktsRec l (by omega) hl2 hMBuf
          let m := s'.readU64 (mktArr + UInt64.ofNat l * 8)
          have hMBuf' : ValidAccBuf m MktOff.size := hMBuf
          have hMD := validAccBuf_dataPtr hMBuf'
          have h416 : MktOff.size.toNat = 416 := rfl
          have hOwnAdd := u64_add_toNat_noWrap m ABI.accOwnerOffset (by have := hMBuf'.2; have : ABI.accOwnerOffset.toNat = 40 := rfl; omega)
          have hLenAdd := u64_add_toNat_noWrap m ABI.accDataLenOffset (by have := hMBuf'.2; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
          have hDexAdd := u64_add_toNat_noWrap (AccountView.dataPtr m) MktOff.dex (by have : MktOff.dex.toNat = 16 := rfl; omega)
          have hMidAdd := u64_add_toNat_noWrap (AccountView.dataPtr m) MktOff.marketId (by have : MktOff.marketId.toNat = 8 := rfl; omega)
          have : ABI.accOwnerOffset.toNat = 40 := rfl; have : ABI.accDataLenOffset.toNat = 80 := rfl
          have : MktOff.dex.toNat = 16 := rfl; have : MktOff.marketId.toNat = 8 := rfl
          have hMagEq : c10.readU32 (AccountView.dataPtr m) = s.readU32 (AccountView.dataPtr m) := by
            have := readU32_eq_of_memEqRange c10 s rfl rfl (base := AccountView.dataPtr m) (sz := 4)
              (fun a ha => hAccEq a (by unfold inSpan at ha; omega)) (by have : (4 : UInt64).toNat = 4 := rfl; omega) (off := 0) (by decide)
            simpa using this
          refine ⟨by rw [← hC10Acc.readPubkey_eq (AccountView.ownerPtr m) (by have := hMBuf'.1; unfold AccountView.ownerPtr; omega) (by have := hMBuf'.2; unfold AccountView.ownerPtr; omega),
                         ← hC10Acc.readPubkey_eq progId hProgLo.1 hProgLo.2]; exact hO,
            by rw [← hC10Acc.readU64_eq (m + ABI.accDataLenOffset) (by have := hMBuf'.1; omega) (by have := hMBuf'.2; omega)]; exact hLe,
            by rw [← hMagEq]; exact hMg,
            by rw [← hC10Acc.readPubkey_eq dexKeyPtr hDexKLo.1 hDexKLo.2,
                   ← hC10Acc.readPubkey_eq (AccountView.dataPtr m + MktOff.dex) (by omega) (by omega)]; exact hDx,
            fun l' hl' hMBuf' => by
              have hMD' := validAccBuf_dataPtr hMBuf'
              have hMidAdd' := u64_add_toNat_noWrap (AccountView.dataPtr (s'.readU64 (mktArr + UInt64.ofNat l' * 8))) MktOff.marketId (by omega)
              rw [← hC10Acc.readU64_eq _ (by omega) (by omega),
                  ← hC10Acc.readU64_eq (AccountView.dataPtr m + MktOff.marketId) (by omega) (by omega)]
              exact hDs l' hl' hMBuf'⟩
    · replace ka1 := ops12_ite_false hik ka1; cases ka1
      have hGe : ¬ (i.toNat < k.toNat) := fun h => hik (UInt64.lt_iff_toNat_lt.mpr h)
      exact ⟨rfl, rfl, fun _ _ => rfl, fun _ => ⟨by rw [show k.toNat - i.toNat = 0 by omega]; exact .zero, fun l hl1 hl2 => by omega⟩,
        fun l hl1 hl2 => by omega⟩

/-! ### 5.1 Stack Discipline (`StackClean`) for `tradeCore` & `tradeNettedCore` -/

/-- Standard Solana stack discipline: `s'` never raises `stackSp` and never mutates stack bytes
    at `[s.stackSp, ACC_MEM_LO)`. Unconditionally transitive because `s'.stackSp ≤ s.stackSp`! -/
private structure StackClean (s s' : SvmState) : Prop where
  spLe : s'.stackSp.toNat ≤ s.stackSp.toNat
  mem  : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat < ACC_MEM_LO.toNat → s'.mem a = s.mem a

private theorem StackClean.refl (s : SvmState) : StackClean s s :=
  ⟨Nat.le_refl _, fun _ _ _ => rfl⟩

private theorem StackClean.of_eq {s s' : SvmState} (h : s' = s) : StackClean s s' := by
  subst h; exact .refl _

private theorem StackClean.trans {s₁ s₂ s₃ : SvmState}
    (h1 : StackClean s₁ s₂) (h2 : StackClean s₂ s₃) : StackClean s₁ s₃ :=
  ⟨Nat.le_trans h2.spLe h1.spLe,
   fun a hlo hhi => (h2.mem a (Nat.le_trans h1.spLe hlo) hhi).trans (h1.mem a hlo hhi)⟩

private theorem stackClean_writeU64_acc (s : SvmState) (p v : UInt64)
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hHi : p.toNat + 8 < 2 ^ 64) :
    StackClean s (s.writeU64 p v) :=
  ⟨Nat.le_refl _, fun a _ hhi => mem_writeU64_outside_pure s p a v hHi (fun ⟨h1, _⟩ => by omega)⟩

private theorem stackClean_writeU8_acc (s : SvmState) (p : UInt64) (v : UInt8)
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) :
    StackClean s (s.writeU8 p v) :=
  ⟨Nat.le_refl _, fun a _ hhi => mem_writeU8_other s p a v (fun heq => by rw [heq] at hhi; omega)⟩

private theorem stackClean_writeU64_below (s : SvmState) (p v : UInt64)
    (hHi : p.toNat + 8 ≤ s.stackSp.toNat) :
    StackClean s (s.writeU64 p v) :=
  ⟨Nat.le_refl _, fun a hlo _ => mem_writeU64_outside_pure s p a v (by have := s.stackSp.toNat_lt; omega) (fun ⟨_, h2⟩ => by omega)⟩

private theorem stackClean_writeU8_below (s : SvmState) (p : UInt64) (v : UInt8)
    (hHi : p.toNat < s.stackSp.toNat) :
    StackClean s (s.writeU8 p v) :=
  ⟨Nat.le_refl _, fun a hlo _ => mem_writeU8_other s p a v (fun heq => by rw [heq] at hlo; omega)⟩

private theorem stackClean_storeU64_acc {p off v : UInt64} {s s' : SvmState}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hHi : p.toNat + off.toNat + 8 < 2 ^ 64)
    (h : storeU64 p off v s = .ok () s') : StackClean s s' := by
  have hs' := storeU64_ok_pure h; subst s'
  have := u64_add_toNat_noWrap p off (by omega)
  exact stackClean_writeU64_acc s (p + off) v (by omega) (by omega)

private theorem stackClean_storeU8_acc {p off : UInt64} {v : UInt8} {s s' : SvmState}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hHi : p.toNat + off.toNat < 2 ^ 64)
    (h : storeU8 p off v s = .ok () s') : StackClean s s' := by
  have hs' := storeU8_ok_pure h; subst s'
  have := u64_add_toNat_noWrap p off (by omega)
  exact stackClean_writeU8_acc s (p + off) v (by omega)

private theorem stackClean_addU64At_acc {p off v : UInt64} {s s' : SvmState}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hHi : p.toNat + off.toNat + 8 < 2 ^ 64)
    (h : Program.addU64At p off v s = .ok () s') : StackClean s s' := by
  unfold Program.addU64At at h
  obtain ⟨cur, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
  obtain ⟨nxt, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _, _, hs2⟩ := checkedAdd64_ok_pure h2; subst s2
  exact stackClean_storeU64_acc hLo hHi k2

private theorem stackClean_subU64At_acc {p off v : UInt64} {s s' : SvmState}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hHi : p.toNat + off.toNat + 8 < 2 ^ 64)
    (h : Program.subU64At p off v s = .ok () s') : StackClean s s' := by
  unfold Program.subU64At at h
  obtain ⟨cur, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
  obtain ⟨nxt, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _, _, hs2⟩ := checkedSub64_ok_pure h2; subst s2
  exact stackClean_storeU64_acc hLo hHi k2

private theorem stackClean_pubkeyCopy_acc {dst src : UInt64} {s s' : SvmState}
    (hLo : ACC_MEM_LO.toNat ≤ dst.toNat) (hHi : dst.toNat + 32 < 2 ^ 64)
    (h : pubkeyCopy dst src s = .ok () s') : StackClean s s' := by
  have ⟨hSp, _, _, hOut⟩ := pubkeyCopy_frame_ok_pure hHi h
  refine ⟨by rw [hSp]; exact Nat.le_refl _, fun a _ hhi => ?_⟩
  exact (hOut a (fun ⟨h1, _⟩ => by omega)).symm

private theorem stackClean_zeroWordsLoop_acc {dst i n : UInt64} {s s' : SvmState}
    (hLo : ACC_MEM_LO.toNat ≤ dst.toNat) (hHi : dst.toNat + i.toNat + n.toNat * 8 < 2 ^ 64)
    (h : Program.zeroWordsLoop dst i n s = .ok () s') : StackClean s s' := by
  have hGen : ∀ (rem : Nat) (i n : UInt64) (s s' : SvmState), n.toNat = rem →
      dst.toNat + i.toNat + n.toNat * 8 < 2 ^ 64 →
      Program.zeroWordsLoop dst i n s = .ok () s' → StackClean s s' := by
    intro rem; induction rem with
    | zero =>
      intro i n s s' hrem _ hcall; rw [Program.zeroWordsLoop] at hcall
      have h0 : (n == 0) = true := beq_iff_eq.mpr (u64_eq_of_toNat hrem)
      simp only [h0] at hcall; cases hcall; exact .refl _
    | succ r ih =>
      intro i n s s' hrem hH hcall; rw [Program.zeroWordsLoop] at hcall
      have hne0 : (n == 0) = false := beq_false_of_ne (fun hz => by rw [hz] at hrem; cases hrem)
      simp only [hne0, Bool.false_eq_true] at hcall
      obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim hcall
      have hSc1 := stackClean_storeU64_acc hLo (by omega) h1
      have h8 : (8 : UInt64).toNat = 8 := rfl; have h1' : (1 : UInt64).toNat = 1 := rfl
      have hi8 := u64_add_toNat_noWrap i 8 (by omega)
      have hn1 := u64_sub_toNat_noWrap' n 1 (by omega)
      exact hSc1.trans (ih (i + 8) (n - 1) s1 s' (by omega) (by omega) k1)
  exact hGen n.toNat i n s s' rfl hHi h

private theorem stackClean_mulDiv64 {a b d q : UInt64} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (h : mulDiv64 a b d s = .ok q s') :
    StackClean s s' ∧ s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := by
  have ⟨_, _, hsp, hmem⟩ := mulDiv64_ok_spec a b d q s s' hSpLo h
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hLe : s'.stackSp.toNat ≤ s.stackSp.toNat := by
    rcases hsp with heq | heq; · rw [heq]; exact Nat.le_refl _
    · rw [heq, u64_sub_toNat_noWrap' s.stackSp 8 (by omega)]; omega
  have hDrop : s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := by
    rcases hsp with heq | heq; · rw [heq]; omega
    · rw [heq, u64_sub_toNat_noWrap' s.stackSp 8 (by omega)]; omega
  exact ⟨⟨hLe, fun x hlo _ => hmem x (Or.inr (UInt64.le_iff_toNat_le.mpr hlo))⟩, hDrop⟩

private theorem stackClean_mulDiv64Ceil {a b d q : UInt64} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (h : mulDiv64Ceil a b d s = .ok q s') :
    StackClean s s' ∧ s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := by
  have ⟨_, _, hsp, hmem⟩ := mulDiv64Ceil_ok_spec a b d q s s' hSpLo h
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hLe : s'.stackSp.toNat ≤ s.stackSp.toNat := by
    rcases hsp with heq | heq; · rw [heq]; exact Nat.le_refl _
    · rw [heq, u64_sub_toNat_noWrap' s.stackSp 8 (by omega)]; omega
  have hDrop : s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := by
    rcases hsp with heq | heq; · rw [heq]; omega
    · rw [heq, u64_sub_toNat_noWrap' s.stackSp 8 (by omega)]; omega
  exact ⟨⟨hLe, fun x hlo _ => hmem x (Or.inr (UInt64.le_iff_toNat_le.mpr hlo))⟩, hDrop⟩

private theorem stackClean_mulDiv64Sat {a b d q : UInt64} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (h : Program.mulDiv64Sat a b d s = .ok q s') :
    StackClean s s' ∧ s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := by
  unfold Program.mulDiv64Sat at h; split at h
  · cases h; exact ⟨.refl _, by omega⟩
  · exact stackClean_mulDiv64 hSpLo h

private theorem stackClean_mulDiv64CeilSat {a b d q : UInt64} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (h : Program.mulDiv64CeilSat a b d s = .ok q s') :
    StackClean s s' ∧ s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := by
  unfold Program.mulDiv64CeilSat at h; split at h
  · cases h; exact ⟨.refl _, by omega⟩
  · obtain ⟨q0, s1, h1, k1⟩ := bind_ok_elim h
    have ⟨hSc, hDr⟩ := stackClean_mulDiv64 hSpLo h1
    split at k1; · cases k1; exact ⟨hSc, hDr⟩
    · split at k1
      · split at k1 <;> (cases k1; exact ⟨hSc, hDr⟩)
      · split at k1 <;> (cases k1; exact ⟨hSc, hDr⟩)

private theorem stackClean_getClockSlot {slot : UInt64} {s s' : SvmState}
    (hSpLo : 40 ≤ s.stackSp.toNat) (h : getClockSlot s = .ok slot s') :
    StackClean s s' ∧ s.stackSp.toNat - 40 ≤ s'.stackSp.toNat := by
  unfold getClockSlot at h
  obtain ⟨buf, s1, hAl, k1⟩ := bind_ok_elim h
  unfold stackAlloc rawStackAlloc at hAl; dsimp only at hAl; cases hAl
  obtain ⟨rc, s2, hClk, k2⟩ := bind_ok_elim k1
  obtain ⟨_, s3, hReq, k3⟩ := bind_ok_elim k2; have ⟨hRc0, hs3⟩ := require_ok_elim hReq; subst s3
  have ⟨_, hs'⟩ := loadU64_ok_pure k3; subst s'
  have hRcEq : rc = 0 := beq_iff_eq.mp hRc0; subst rc
  have hAl40 : (((40 : UInt64) + 7) &&& (18446744073709551608 : UInt64)).toNat = 40 := by decide
  have hSub := u64_sub_toNat_noWrap' s.stackSp ((40 + 7) &&& (18446744073709551608 : UInt64)) (by rw [hAl40]; omega)
  unfold sysGetClock at hClk
  by_cases hb0 : (s.stackSp - ((40 + 7) &&& (18446744073709551608 : UInt64)) == 0) = true
  · simp only [hb0, ↓reduceIte] at hClk; injection hClk with h01 _; exact absurd h01 (by decide)
  · have hb0f : (s.stackSp - ((40 + 7) &&& (18446744073709551608 : UInt64)) == 0) = false := Bool.eq_false_iff.mpr hb0
    simp only [hb0f, Bool.false_eq_true, ↓reduceIte] at hClk
    injection hClk with _ hs2; subst s2
    let b := s.stackSp - ((40 + 7) &&& (18446744073709551608 : UInt64))
    have hbN : b.toNat = s.stackSp.toNat - 40 := by dsimp only [b]; rw [hSub, hAl40]
    have h8 : (8 : UInt64).toNat = 8 := rfl; have h16 : (16 : UInt64).toNat = 16 := rfl
    have h24 : (24 : UInt64).toNat = 24 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
    have hSpLt := s.stackSp.toNat_lt
    have hb8  := u64_add_toNat_noWrap b 8  (by omega)
    have hb16 := u64_add_toNat_noWrap b 16 (by omega)
    have hb24 := u64_add_toNat_noWrap b 24 (by omega)
    have hb32 := u64_add_toNat_noWrap b 32 (by omega)
    refine ⟨⟨by change b.toNat ≤ s.stackSp.toNat; omega, fun a hlo _ => ?_⟩, by change s.stackSp.toNat - 40 ≤ b.toNat; omega⟩
    show (((((s.writeU64 b s.slot).writeU64 (b + 8) s.epochStartTimestamp).writeU64
      (b + 16) s.epoch).writeU64 (b + 24) s.leaderScheduleEpoch).writeU64 (b + 32) s.unixTimestamp).mem a = s.mem a
    rw [mem_writeU64_outside_pure _ (b + 32) a _ (by omega) (fun ⟨_, h2⟩ => by omega),
        mem_writeU64_outside_pure _ (b + 24) a _ (by omega) (fun ⟨_, h2⟩ => by omega),
        mem_writeU64_outside_pure _ (b + 16) a _ (by omega) (fun ⟨_, h2⟩ => by omega),
        mem_writeU64_outside_pure _ (b + 8)  a _ (by omega) (fun ⟨_, h2⟩ => by omega),
        mem_writeU64_outside_pure _ b        a _ (by omega) (fun ⟨_, h2⟩ => by omega)]

private theorem stackClean_log64 {a b c d e : UInt64} {s s' : SvmState}
    (h : log64 a b c d e s = .ok () s') : StackClean s s' ∧ s'.stackSp = s.stackSp := by
  have ⟨hM, hSp, _, _⟩ := log64_ok_pure h
  exact ⟨⟨by rw [hSp]; exact Nat.le_refl _, fun x _ _ => by rw [hM]⟩, hSp⟩

private theorem stackClean_computeMarginReq {eff markP bps q : UInt64} {s s' : SvmState}
    (hSpLo : 16 ≤ s.stackSp.toNat) (h : Program.computeMarginReq eff markP bps s = .ok q s') :
    StackClean s s' ∧ s.stackSp.toNat - 16 ≤ s'.stackSp.toNat := by
  unfold Program.computeMarginReq at h; split at h
  · cases h; exact ⟨.refl _, by omega⟩
  · obtain ⟨nt, s1, h1, k1⟩ := bind_ok_elim h
    have ⟨hSc1, hDr1⟩ := stackClean_mulDiv64Ceil (by omega) h1
    have ⟨hSc2, hDr2⟩ := stackClean_mulDiv64Ceil (by omega) k1
    exact ⟨hSc1.trans hSc2, by omega⟩

private theorem stackClean_computeMarginWithFloor {eff markP bps fl q : UInt64} {s s' : SvmState}
    (hSpLo : 16 ≤ s.stackSp.toNat) (h : Program.computeMarginWithFloor eff markP bps fl s = .ok q s') :
    StackClean s s' ∧ s.stackSp.toNat - 16 ≤ s'.stackSp.toNat := by
  unfold Program.computeMarginWithFloor at h; split at h
  · cases h; exact ⟨.refl _, by omega⟩
  · obtain ⟨r, s1, h1, k1⟩ := bind_ok_elim h; cases k1
    exact stackClean_computeMarginReq hSpLo h1

private theorem stackClean_legEffectiveQty {mData lp q : UInt64} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (h : Program.legEffectiveQty mData lp s = .ok q s') :
    StackClean s s' ∧ s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := by
  unfold Program.legEffectiveQty at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU8_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU64_ok_pure h2; subst s2
  split at k2; · cases k2; exact ⟨.refl _, by omega⟩
  · obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, hs3⟩ := loadU64_ok_pure h3; subst s3
    exact stackClean_mulDiv64 hSpLo k3

private theorem stackClean_deriveAdlU64 {oi rawB q : UInt64} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (h : Program.deriveAdlU64 oi rawB s = .ok q s') :
    StackClean s s' ∧ s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := by
  unfold Program.deriveAdlU64 at h; split at h
  · cases h; exact ⟨.refl _, by omega⟩
  · exact stackClean_mulDiv64 hSpLo h

private theorem stackClean_haircutPayoutU64 {p rPool totPnl q : UInt64} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (h : Program.haircutPayoutU64 p rPool totPnl s = .ok q s') :
    StackClean s s' ∧ s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := by
  unfold Program.haircutPayoutU64 at h; split at h
  · cases h; exact ⟨.refl _, by omega⟩
  · exact stackClean_mulDiv64 hSpLo h

private theorem stackClean_proportionalRawRedU64 {qty rL rS oiS q : UInt64} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (h : Program.proportionalRawRedU64 qty rL rS oiS s = .ok q s') :
    StackClean s s' ∧ s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := by
  unfold Program.proportionalRawRedU64 at h
  split at h; · cases h; exact ⟨.refl _, by omega⟩
  · split at h; · cases h; exact ⟨.refl _, by omega⟩
    · obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; cases k1; exact stackClean_mulDiv64Ceil hSpLo h1

private theorem stackClean_postAdlRawAddU64 {qty oiS rS q : UInt64} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (h : Program.postAdlRawAddU64 qty oiS rS s = .ok q s') :
    StackClean s s' ∧ s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := by
  unfold Program.postAdlRawAddU64 at h
  split at h; · cases h; exact ⟨.refl _, by omega⟩
  · obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := require_ok_elim h1; subst s1
    split at k1; · cases k1; exact ⟨.refl _, by omega⟩
    · obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; cases k2; exact stackClean_mulDiv64Ceil hSpLo h2

private theorem stackClean_legCloseCapU64 {mData pflData mid : UInt64} {side : UInt8} {q : UInt64} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (h : Program.legCloseCapU64 mData pflData mid side s = .ok q s') :
    StackClean s s' ∧ s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := by
  unfold Program.legCloseCapU64 at h
  obtain ⟨slot, s1, h1, k1⟩ := bind_ok_elim h; rw [findLegLoop_ok_pure _ _ _ h1] at k1
  split at k1; · cases k1; exact ⟨.refl _, by omega⟩
  · obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU8_ok_pure h2; subst s2
    split at k2; · cases k2; exact ⟨.refl _, by omega⟩
    · obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, hs3⟩ := loadU64_ok_pure h3; subst s3
      split at k3; · cases k3; exact ⟨.refl _, by omega⟩
      · obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, hs4⟩ := loadU64_ok_pure h4; subst s4
        obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, hs5⟩ := loadU64_ok_pure h5; subst s5
        split at k5; · cases k5; exact ⟨.refl _, by omega⟩
        · split at k5; · cases k5; exact ⟨.refl _, by omega⟩
          · obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; cases k6; exact stackClean_mulDiv64Ceil hSpLo h6

private theorem stackClean_verifyLegFreshAgainstMkt {pflData lp mkt progId curSlot : UInt64}
    {reqL : Bool} {s s' : SvmState}
    (hSpLo : 32 ≤ s.stackSp.toNat)
    (h : Program.verifyLegFreshAgainstMkt pflData lp mkt progId curSlot reqL s = .ok () s') :
    StackClean s s' ∧ s.stackSp.toNat - 24 ≤ s'.stackSp.toNat := by
  unfold Program.verifyLegFreshAgainstMkt at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := requireKeyEq_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; unfold AccountView.dataLen at h2
  have ⟨_, hs2⟩ := rawLoadU64_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, hs3⟩ := require_ok_elim h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, hs4⟩ := loadU32_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, hs5⟩ := require_ok_elim h5; subst s5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨_, hs6⟩ := loadU8_ok_pure h6; subst s6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨_, hs7⟩ := loadU64_ok_pure h7; subst s7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨_, hs8⟩ := loadU64_ok_pure h8; subst s8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; have ⟨_, hs9⟩ := loadU8_ok_pure h9; subst s9
  split at k9
  · obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9; have ⟨_, hs10⟩ := require_ok_elim h10; subst s10
    obtain ⟨_, s11, h11, k11⟩ := bind_ok_elim k10; have ⟨_, hs11⟩ := require_ok_elim h11; subst s11
    obtain ⟨_, s12, h12, k12⟩ := bind_ok_elim k11; have ⟨_, hs12⟩ := loadU64_ok_pure h12; subst s12
    obtain ⟨_, s13, h13, k13⟩ := bind_ok_elim k12; have ⟨_, hs13⟩ := loadU8_ok_pure h13; subst s13
    obtain ⟨_, s14, h14, k14⟩ := bind_ok_elim k13; have ⟨_, hs14⟩ := require_ok_elim h14; subst s14
    obtain ⟨_, s15, h15, k15⟩ := bind_ok_elim k14; have ⟨_, hs15⟩ := loadU64_ok_pure h15; subst s15
    obtain ⟨_, s16, h16, k16⟩ := bind_ok_elim k15; have ⟨_, hs16⟩ := loadU64_ok_pure h16; subst s16
    obtain ⟨_, s17, h17, k17⟩ := bind_ok_elim k16; have ⟨_, hs17⟩ := loadU64_ok_pure h17; subst s17
    obtain ⟨_, s18, h18, k18⟩ := bind_ok_elim k17; have ⟨_, hs18⟩ := loadU64_ok_pure h18; subst s18
    obtain ⟨_, s19, h19, k19⟩ := bind_ok_elim k18; have ⟨_, hs19⟩ := loadU64_ok_pure h19; subst s19
    obtain ⟨_, s20, h20, k20⟩ := bind_ok_elim k19; have ⟨hSc20, hDr20⟩ := stackClean_mulDiv64 (by omega) h20
    obtain ⟨_, s21, h21, k21⟩ := bind_ok_elim k20; have ⟨hSc21, hDr21⟩ := stackClean_computeMarginWithFloor (by omega) h21
    obtain ⟨_, s22, h22, k22⟩ := bind_ok_elim k21; have ⟨_, hs22⟩ := loadU64_ok_pure h22; subst s22
    have ⟨_, hs'⟩ := require_ok_elim k22; subst s'
    exact ⟨hSc20.trans hSc21, by omega⟩
  · obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9; have ⟨_, hs10⟩ := require_ok_elim h10; subst s10
    obtain ⟨_, s11, h11, k11⟩ := bind_ok_elim k10; have ⟨_, hs11⟩ := loadU64_ok_pure h11; subst s11
    obtain ⟨_, s12, h12, k12⟩ := bind_ok_elim k11; have ⟨hSc12, hDr12⟩ := stackClean_mulDiv64CeilSat (by omega) h12
    obtain ⟨_, s13, h13, k13⟩ := bind_ok_elim k12; have ⟨_, hs13⟩ := loadU64_ok_pure h13; subst s13
    obtain ⟨_, s14, h14, k14⟩ := bind_ok_elim k13; have ⟨_, hs14⟩ := loadU64_ok_pure h14; subst s14
    obtain ⟨_, s15, h15, k15⟩ := bind_ok_elim k14; have ⟨_, _, _, hs15⟩ := checkedAdd64_ok_pure h15; subst s15
    obtain ⟨_, s16, h16, k16⟩ := bind_ok_elim k15; have ⟨_, hs16⟩ := loadU64_ok_pure h16; subst s16
    obtain ⟨_, s17, h17, k17⟩ := bind_ok_elim k16; have ⟨_, _, _, hs17⟩ := checkedAdd64_ok_pure h17; subst s17
    have ⟨_, hs'⟩ := require_ok_elim k17; subst s'
    exact ⟨hSc12, by omega⟩

private theorem stackClean_verifyLegMktFresh {pflData lp freshCtx curSlot : UInt64}
    {reqL : Bool} {s s' : SvmState}
    (hSpLo : 32 ≤ s.stackSp.toNat)
    (h : Program.verifyLegMktFresh pflData lp freshCtx curSlot reqL s = .ok () s') :
    StackClean s s' ∧ s.stackSp.toNat - 24 ≤ s'.stackSp.toNat := by
  unfold Program.verifyLegMktFresh at h
  obtain ⟨pId, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
  obtain ⟨mArr, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU64_ok_pure h2; subst s2
  obtain ⟨nArr, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, hs3⟩ := loadU64_ok_pure h3; subst s3
  obtain ⟨tSt, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, hs4⟩ := loadU64_ok_pure h4; subst s4
  obtain ⟨tCnt, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, hs5⟩ := loadU64_ok_pure h5; subst s5
  have hStep : ∀ mF : UInt64,
      (do SolanaM.require (mF != 0) PErr.stalePortfolioLeg
          Program.verifyLegFreshAgainstMkt pflData lp mF pId curSlot reqL) s = .ok () s' →
      StackClean s s' ∧ s.stackSp.toNat - 24 ≤ s'.stackSp.toNat := fun mF hS => by
    obtain ⟨_, sa, ha, ka⟩ := bind_ok_elim hS; have ⟨_, hsa⟩ := require_ok_elim ha; subst sa
    exact stackClean_verifyLegFreshAgainstMkt hSpLo ka
  have hCont : ∀ m1 : UInt64,
      (if (m1 != 0) = true then do
        let mFound ← pure m1
        SolanaM.require (mFound != 0) PErr.stalePortfolioLeg
        Program.verifyLegFreshAgainstMkt pflData lp mFound pId curSlot reqL
      else if tCnt > 0 then do
        let mFound ← Program.findMktInTrailLoop tSt (lp + LegOff.market) tCnt
        SolanaM.require (mFound != 0) PErr.stalePortfolioLeg
        Program.verifyLegFreshAgainstMkt pflData lp mFound pId curSlot reqL
      else do
        let mFound ← pure 0
        SolanaM.require (mFound != 0) PErr.stalePortfolioLeg
        Program.verifyLegFreshAgainstMkt pflData lp mFound pId curSlot reqL) s = .ok () s' →
      StackClean s s' ∧ s.stackSp.toNat - 24 ≤ s'.stackSp.toNat := by
    intro m1 hC; split at hC
    · exact hStep m1 hC
    · split at hC
      · obtain ⟨mF, s7, h7, k7⟩ := bind_ok_elim hC; rw [findMktInTrailLoop_ok_pure _ _ _ h7] at k7
        exact hStep mF k7
      · exact hStep 0 hC
  dsimp only at k5
  split at k5
  · obtain ⟨m1, s6, h6, k6⟩ := bind_ok_elim k5; rw [findMktInArrLoop_ok_pure _ _ _ _ h6] at k6
    exact hCont m1 k6
  · obtain ⟨m1, s6, h6, k6⟩ := bind_ok_elim k5; cases h6
    exact hCont 0 k6

private theorem stackClean_checkAllLegsFreshLoop (pflData freshCtx curSlot idx : UInt64) (reqL : Bool)
    {s s' : SvmState} (hSpLo : (MAX_LEGS - idx).toNat * 24 + 8 ≤ s.stackSp.toNat)
    (h : Program.checkAllLegsFreshLoop pflData freshCtx curSlot idx reqL s = .ok () s') :
    StackClean s s' ∧ s.stackSp.toNat - (MAX_LEGS - idx).toNat * 24 ≤ s'.stackSp.toNat := by
  unfold Program.checkAllLegsFreshLoop at h
  split at h
  · cases h; exact ⟨.refl _, by omega⟩
  · next hne =>
    have hlt : idx.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge (fun hge => hne (UInt64.le_iff_toNat_le.mpr hge))
    have h1 : (1 : UInt64).toNat = 1 := rfl; have hmax : MAX_LEGS.toNat = 8 := rfl
    have hadd : (idx + 1).toNat = idx.toNat + 1 := u64_add_toNat_noWrap idx 1 (by omega)
    have hsub : (MAX_LEGS - idx).toNat = 8 - idx.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hmax]
    have hsub1 : (MAX_LEGS - (idx + 1)).toNat = 8 - (idx.toNat + 1) := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hmax, hadd]
    have _hDec : (MAX_LEGS - (idx + 1)).toNat < (MAX_LEGS - idx).toNat := by omega
    obtain ⟨_, s1, h1', k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU8_ok_pure h1'; subst s1
    split at k1
    · obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU8_ok_pure h2; subst s2
      split at k2
      · obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, hs3⟩ := loadU64_ok_pure h3; subst s3
        obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, hs4⟩ := require_ok_elim h4; subst s4
        have hAfterReq :
            (if (freshCtx != 0) = true then do
               Program.verifyLegMktFresh pflData (Program.legPtrAt pflData idx) freshCtx curSlot reqL
               Program.checkAllLegsFreshLoop pflData freshCtx curSlot (idx + 1) reqL
             else Program.checkAllLegsFreshLoop pflData freshCtx curSlot (idx + 1) reqL) s = .ok () s' →
            StackClean s s' ∧ s.stackSp.toNat - (MAX_LEGS - idx).toNat * 24 ≤ s'.stackSp.toNat := fun hA => by
          split at hA
          · obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim hA
            have ⟨hSc6, hDr6⟩ := stackClean_verifyLegMktFresh (by omega) h6
            have ⟨hSc7, hDr7⟩ := stackClean_checkAllLegsFreshLoop pflData freshCtx curSlot (idx + 1) reqL (by omega) k6
            exact ⟨hSc6.trans hSc7, by omega⟩
          · have ⟨hSc7, hDr7⟩ := stackClean_checkAllLegsFreshLoop pflData freshCtx curSlot (idx + 1) reqL (by omega) hA
            exact ⟨hSc7, by omega⟩
        dsimp only at k4
        split at k4
        · obtain ⟨_, s4a, h4a, k4a⟩ := bind_ok_elim k4; have ⟨_, hs4a⟩ := loadU8_ok_pure h4a; subst s4a
          obtain ⟨_, s4b, h4b, k4b⟩ := bind_ok_elim k4a; have ⟨_, hs4b⟩ := loadU64_ok_pure h4b; subst s4b
          obtain ⟨_, s4c, h4c, k4c⟩ := bind_ok_elim k4b; have ⟨_, hs4c⟩ := loadU64_ok_pure h4c; subst s4c
          obtain ⟨_, s4d, h4d, k4d⟩ := bind_ok_elim k4c; have ⟨_, hs4d⟩ := require_ok_elim h4d; subst s4d
          exact hAfterReq k4d
        · exact hAfterReq k4
      · have ⟨hSc7, hDr7⟩ := stackClean_checkAllLegsFreshLoop pflData freshCtx curSlot (idx + 1) reqL (by omega) k2
        exact ⟨hSc7, by omega⟩
    · have ⟨hSc7, hDr7⟩ := stackClean_checkAllLegsFreshLoop pflData freshCtx curSlot (idx + 1) reqL (by omega) k1
      exact ⟨hSc7, by omega⟩
termination_by (MAX_LEGS - idx).toNat
decreasing_by all_goals exact _hDec

private theorem stackClean_requirePortfolioIm {pflData freshCtx curSlot : UInt64} {s s' : SvmState}
    (hSpLo : 200 ≤ s.stackSp.toNat) (h : Program.requirePortfolioIm pflData freshCtx curSlot s = .ok () s') :
    StackClean s s' ∧ s.stackSp.toNat - 192 ≤ s'.stackSp.toNat := by
  unfold Program.requirePortfolioIm at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h
  have hmax : (MAX_LEGS - 0).toNat = 8 := rfl
  have ⟨hSc1, hDr1⟩ := stackClean_checkAllLegsFreshLoop pflData freshCtx curSlot 0 true (by omega) h1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU64_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, hs3⟩ := loadU64_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, _, _, hs4⟩ := checkedAdd64_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, hs5⟩ := loadU64_ok_pure h5; subst s5
  have ⟨_, hs'⟩ := require_ok_elim k5; subst s'
  exact ⟨hSc1, by omega⟩

private theorem stackClean_freeLegIfEmpty {p slotIdx : UInt64} {s s' : SvmState}
    (hpLo : ACC_MEM_LO.toNat ≤ p.toNat) (hpHi : p.toNat + PflOff.size.toNat < 2 ^ 64)
    (hIdx : slotIdx.toNat < MAX_LEGS.toNat)
    (h : Program.freeLegIfEmpty p slotIdx s = .ok () s') : StackClean s s' := by
  unfold Program.freeLegIfEmpty at h
  have h976 : PflOff.size.toNat = 976 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl
  have ⟨hLp, hLpHi⟩ := legPtrAt_bounds p slotIdx hpHi hIdx
  obtain ⟨act, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU8_ok_pure h1; subst s1
  split at k1
  · obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU8_ok_pure h2; subst s2
    obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, hs3⟩ := loadU64_ok_pure h3; subst s3
    obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, hs4⟩ := loadU64_ok_pure h4; subst s4
    obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, hs5⟩ := loadU64_ok_pure h5; subst s5
    split at k5
    · obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k5
      have h13 : (PflOff.legStride >>> 3).toNat = 13 := by decide
      have hSc8 := stackClean_zeroWordsLoop_acc (by omega) (by have : (0 : UInt64).toNat = 0 := rfl; rw [h13]; omega) h8
      obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; have ⟨_, hs9⟩ := loadU8_ok_pure h9; subst s9
      exact hSc8.trans (stackClean_storeU8_acc hpLo (by have : PflOff.legCount.toNat = 4 := rfl; omega) k9)
    · cases k5; exact .refl _
  · cases k1; exact .refl _

private theorem stackClean_findOrAllocLegSlot {p mktKeyPtr mid slot : UInt64} {s s' : SvmState}
    (hpLo : ACC_MEM_LO.toNat ≤ p.toNat) (hpHi : p.toNat + PflOff.size.toNat < 2 ^ 64)
    (h : Program.findOrAllocLegSlot p mktKeyPtr mid s = .ok slot s') :
    StackClean s s' ∧ slot.toNat < MAX_LEGS.toNat := by
  unfold Program.findOrAllocLegSlot at h
  obtain ⟨ex, s1, h1, k1⟩ := bind_ok_elim h; rw [findLegLoop_ok_pure _ _ _ h1] at k1
  split at k1
  · next hlt =>
    obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := requireKeyEq_ok_pure h2; subst s2
    cases k2; exact ⟨.refl _, UInt64.lt_iff_toNat_lt.mp hlt⟩
  · obtain ⟨cnt, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU8_ok_pure h2; subst s2
    obtain ⟨sl, s3, h3, k3⟩ := bind_ok_elim k2; rw [findEmptySlotLoop_ok_pure _ _ h3] at k3
    obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨hLt, hs4⟩ := require_ok_elim h4; subst s4
    have hIdx : sl.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLt)
    have ⟨hLp, hLpHi⟩ := legPtrAt_bounds p sl hpHi hIdx
    have h976 : PflOff.size.toNat = 976 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl
    obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim k4; have hSc1 := stackClean_storeU8_acc (by omega) (by have : LegOff.active.toNat < 104 := (by decide); omega) ha1
    obtain ⟨_, a2, ha2, ka2⟩ := bind_ok_elim ka1; have hSc2 := stackClean_storeU8_acc (by omega) (by have : LegOff.side.toNat < 104 := (by decide); omega) ha2
    obtain ⟨_, a3, ha3, ka3⟩ := bind_ok_elim ka2; have hSc3 := stackClean_storeU64_acc (by omega) (by have : LegOff.marketId.toNat + 8 ≤ 104 := (by decide); omega) ha3
    obtain ⟨_, a4, ha4, ka4⟩ := bind_ok_elim ka3
    have hSc4 := stackClean_pubkeyCopy_acc
      (by have : LegOff.market.toNat + 32 ≤ 104 := (by decide); have := u64_add_toNat_noWrap (Program.legPtrAt p sl) LegOff.market (by omega); omega)
      (by have : LegOff.market.toNat + 32 ≤ 104 := (by decide); have := u64_add_toNat_noWrap (Program.legPtrAt p sl) LegOff.market (by omega); omega) ha4
    obtain ⟨_, a5, ha5, ka5⟩ := bind_ok_elim ka4; have hSc5 := stackClean_storeU64_acc (by omega) (by have : LegOff.rawBasis.toNat + 8 ≤ 104 := (by decide); omega) ha5
    obtain ⟨_, a6, ha6, ka6⟩ := bind_ok_elim ka5; have hSc6 := stackClean_storeU64_acc (by omega) (by have : LegOff.entryK.toNat + 8 ≤ 104 := (by decide); omega) ha6
    obtain ⟨_, a7, ha7, ka7⟩ := bind_ok_elim ka6; have hSc7 := stackClean_storeU64_acc (by omega) (by have : LegOff.posPnl.toNat + 8 ≤ 104 := (by decide); omega) ha7
    obtain ⟨_, a8, ha8, ka8⟩ := bind_ok_elim ka7; have hSc8 := stackClean_storeU64_acc (by omega) (by have : LegOff.cachedMm.toNat + 8 ≤ 104 := (by decide); omega) ha8
    obtain ⟨_, a9, ha9, ka9⟩ := bind_ok_elim ka8; have hSc9 := stackClean_storeU64_acc (by omega) (by have : LegOff.cachedIm.toNat + 8 ≤ 104 := (by decide); omega) ha9
    obtain ⟨_, a10, ha10, ka10⟩ := bind_ok_elim ka9; have hSc10 := stackClean_storeU64_acc (by omega) (by have : LegOff.lastRefreshSlot.toNat + 8 ≤ 104 := (by decide); omega) ha10
    obtain ⟨_, a11, ha11, ka11⟩ := bind_ok_elim ka10; have hSc11 := stackClean_storeU64_acc (by omega) (by have : LegOff.lockedMm.toNat + 8 ≤ 104 := (by decide); omega) ha11
    obtain ⟨_, a12, ha12, ka12⟩ := bind_ok_elim ka11; have hSc12 := stackClean_storeU8_acc hpLo (by have : PflOff.legCount.toNat < 976 := (by decide); omega) ha12
    cases ka12
    exact ⟨(((((((((((hSc1.trans hSc2).trans hSc3).trans hSc4).trans hSc5).trans hSc6).trans hSc7).trans hSc8).trans hSc9).trans hSc10).trans hSc11).trans hSc12), hIdx⟩

private theorem stackClean_updatePremiumEwma {m qty ep mp oiRef fee : UInt64} {s s' : SvmState}
    (hmLo : ACC_MEM_LO.toNat ≤ m.toNat) (hmHi : m.toNat + MktOff.size.toNat < 2 ^ 64)
    (hSpLo : 32 ≤ s.stackSp.toNat)
    (h : Program.updatePremiumEwma m qty ep mp oiRef fee s = .ok () s') :
    StackClean s s' ∧ s.stackSp.toNat - 24 ≤ s'.stackSp.toNat := by
  unfold Program.updatePremiumEwma at h; have h416 : MktOff.size.toNat = 416 := rfl
  split at h; · cases h; exact ⟨.refl _, by omega⟩
  · obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
    split at k1; · cases k1; exact ⟨.refl _, by omega⟩
    · obtain ⟨rawSample, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨hSc2, hDr2⟩ := stackClean_mulDiv64 (by omega) h2
      obtain ⟨mmb, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, hs3⟩ := loadU64_ok_pure h3; subst s3
      obtain ⟨wRaw, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨hSc4, hDr4⟩ := stackClean_mulDiv64 (by omega) h4
      dsimp only at k4
      by_cases hw0 : ((if wRaw < MAX_PREM_WEIGHT_E6 then wRaw else MAX_PREM_WEIGHT_E6) == 0) = true
      · replace k4 := ops12_ite_true hw0 k4; cases k4; exact ⟨hSc2.trans hSc4, by omega⟩
      · replace k4 := ops12_ite_false hw0 k4
        obtain ⟨curB, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, hs5⟩ := loadU64_ok_pure h5; subst s5
        have hAfterStep : ∀ (nextB : UInt64) (s6 : SvmState), StackClean s4 s6 → s4.stackSp.toNat - 8 ≤ s6.stackSp.toNat →
            storeU64 m MktOff.premiumEwma nextB s6 = .ok () s' →
            StackClean s s' ∧ s.stackSp.toNat - 24 ≤ s'.stackSp.toNat := fun nextB s6 hSc6 hDr6 k6 => by
          have hSc7 := stackClean_storeU64_acc hmLo (by have : MktOff.premiumEwma.toNat + 8 ≤ 416 := (by decide); omega) k6
          have hSp7 : s'.stackSp = s6.stackSp := by rw [storeU64_ok_pure k6]; rfl
          exact ⟨((hSc2.trans hSc4).trans hSc6).trans hSc7, by rw [hSp7]; omega⟩
        let sMag := if rawSample < mmb * 100 then rawSample else mmb * 100
        let sBiased := if ep ≥ mp then PREM_ZERO + sMag else PREM_ZERO - sMag
        let cur := if (curB == 0) = true then PREM_ZERO else curB
        by_cases hCmp : sBiased ≥ cur
        · replace k5 := ops12_ite_true hCmp k5
          obtain ⟨step, s6, h6, k6⟩ := bind_ok_elim k5
          have ⟨hSc6, hDr6⟩ := stackClean_mulDiv64 (by omega) h6
          obtain ⟨nb, s6', h6', k6'⟩ := bind_ok_elim k6; cases h6'
          exact hAfterStep _ s6 hSc6 hDr6 k6'
        · replace k5 := ops12_ite_false hCmp k5
          obtain ⟨step, s6, h6, k6⟩ := bind_ok_elim k5
          have ⟨hSc6, hDr6⟩ := stackClean_mulDiv64 (by omega) h6
          obtain ⟨nb, s6', h6', k6'⟩ := bind_ok_elim k6; cases h6'
          exact hAfterStep _ s6 hSc6 hDr6 k6'

private theorem stackClean_syncLegMargins {m p slotIdx curSlot : UInt64} {s s' : SvmState}
    (hpLo : ACC_MEM_LO.toNat ≤ p.toNat) (hpHi : p.toNat + PflOff.size.toNat < 2 ^ 64)
    (hIdx : slotIdx.toNat < MAX_LEGS.toNat) (hSpLo : 48 ≤ s.stackSp.toNat)
    (h : Program.syncLegMargins m p slotIdx curSlot s = .ok () s') :
    StackClean s s' ∧ s.stackSp.toNat - 40 ≤ s'.stackSp.toNat := by
  unfold Program.syncLegMargins at h
  have h976 : PflOff.size.toNat = 976 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl
  have ⟨hLp, hLpHi⟩ := legPtrAt_bounds p slotIdx hpHi hIdx
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU64_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨hSc3, hDr3⟩ := stackClean_legEffectiveQty (by omega) h3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, hs4⟩ := loadU64_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, hs5⟩ := loadU64_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨_, hs6⟩ := loadU64_ok_pure h6; subst s6
  obtain ⟨newMm, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨hSc7, hDr7⟩ := stackClean_computeMarginWithFloor (by omega) h7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨_, hs8⟩ := loadU64_ok_pure h8; subst s8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; have ⟨hSc9, hDr9⟩ := stackClean_computeMarginWithFloor (by omega) h9
  obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9; have ⟨_, hs10⟩ := loadU64_ok_pure h10; subst s10
  obtain ⟨_, s11, h11, k11⟩ := bind_ok_elim k10; have ⟨_, hs11⟩ := loadU64_ok_pure h11; subst s11
  obtain ⟨_, s12, h12, k12⟩ := bind_ok_elim k11; have ⟨_, _, _, hs12⟩ := checkedAdd64_ok_pure h12; subst s12
  obtain ⟨_, s13, h13, k13⟩ := bind_ok_elim k12; have ⟨_, _, _, hs13⟩ := checkedAdd64_ok_pure h13; subst s13
  obtain ⟨_, s14, h14, k14⟩ := bind_ok_elim k13; have hSc14 := stackClean_storeU64_acc hpLo (by have : PflOff.totalMm.toNat = 96 := rfl; omega) h14
  obtain ⟨_, s15, h15, k15⟩ := bind_ok_elim k14; have hSc15 := stackClean_storeU64_acc hpLo (by have : PflOff.totalIm.toNat = 104 := rfl; omega) h15
  obtain ⟨_, s16, h16, k16⟩ := bind_ok_elim k15; have hSc16 := stackClean_storeU64_acc (by omega) (by have : LegOff.cachedMm.toNat + 8 ≤ 104 := (by decide); omega) h16
  obtain ⟨_, s17, h17, k17⟩ := bind_ok_elim k16; have hSc17 := stackClean_storeU64_acc (by omega) (by have : LegOff.cachedIm.toNat + 8 ≤ 104 := (by decide); omega) h17
  obtain ⟨_, s18, h18, k18⟩ := bind_ok_elim k17; have hSc18 := stackClean_storeU64_acc (by omega) (by have : LegOff.lastRefreshSlot.toNat + 8 ≤ 104 := (by decide); omega) h18
  obtain ⟨_, s19, h19, k19⟩ := bind_ok_elim k18; have hSc19 := stackClean_storeU8_acc (by omega) (by have : LegOff.bankruptMark.toNat < 104 := (by decide); omega) h19
  obtain ⟨_, s20, h20, k20⟩ := bind_ok_elim k19; have ⟨_, hs20⟩ := loadU64_ok_pure h20; subst s20
  obtain ⟨_, s21, h21, k21⟩ := bind_ok_elim k20; have hSc21 := stackClean_storeU8_acc (by omega) (by have : LegOff.postOracle.toNat < 104 := (by decide); omega) h21
  obtain ⟨oldLock, s22, h22, k22⟩ := bind_ok_elim k21; have ⟨_, hs22⟩ := loadU64_ok_pure h22; subst s22
  have hPre : StackClean s s21 := (((((((((hSc3.trans hSc7).trans hSc9).trans hSc14).trans hSc15).trans hSc16).trans hSc17).trans hSc18).trans hSc19).trans hSc21)
  have hSp21 : s.stackSp.toNat - 40 ≤ s21.stackSp.toNat := by
    have hEq : s21.stackSp = s9.stackSp := by
      have e14 := storeU64_ok_pure h14; have e15 := storeU64_ok_pure h15; have e16 := storeU64_ok_pure h16
      have e17 := storeU64_ok_pure h17; have e18 := storeU64_ok_pure h18; have e19 := storeU8_ok_pure h19
      have e21 := storeU8_ok_pure h21; rw [e21, e19, e18, e17, e16, e15, e14]; rfl
    rw [hEq]; omega
  split at k22
  · obtain ⟨_, s23, h23, k23⟩ := bind_ok_elim k22; have hSc23 := stackClean_storeU64_acc (by omega) (by have : LegOff.lockedMm.toNat + 8 ≤ 104 := (by decide); omega) h23
    obtain ⟨_, s24, h24, k24⟩ := bind_ok_elim k23; have hSc24 := stackClean_subU64At_acc hpLo (by have : PflOff.totalLockedMm.toNat + 8 ≤ 976 := (by decide); omega) h24
    have hSc25 := stackClean_addU64At_acc hpLo (by have : PflOff.capital.toNat + 8 ≤ 976 := (by decide); omega) k24
    have hSpEq : s'.stackSp = s21.stackSp := by
      have e23 := storeU64_ok_pure h23; have e24 := subU64At_stackSp h24; have e25 := addU64At_stackSp k24
      rw [e25, e24, e23]; rfl
    exact ⟨((hPre.trans hSc23).trans hSc24).trans hSc25, by rw [hSpEq]; omega⟩
  · split at k22
    · obtain ⟨freeCap, s23, h23, k23⟩ := bind_ok_elim k22; have ⟨_, hs23⟩ := loadU64_ok_pure h23; subst s23
      dsimp only at k23
      by_cases htu : (if newMm - oldLock < freeCap then newMm - oldLock else freeCap) > 0
      · replace k23 := ops12_ite_true htu k23
        obtain ⟨_, s24, h24, k24⟩ := bind_ok_elim k23; have hSc24 := stackClean_storeU64_acc hpLo (by have : PflOff.capital.toNat + 8 ≤ 976 := (by decide); omega) h24
        obtain ⟨_, s25, h25, k25⟩ := bind_ok_elim k24; have hSc25 := stackClean_addU64At_acc hpLo (by have : PflOff.totalLockedMm.toNat + 8 ≤ 976 := (by decide); omega) h25
        have hSc26 := stackClean_storeU64_acc (by omega) (by have : LegOff.lockedMm.toNat + 8 ≤ 104 := (by decide); omega) k25
        have hSpEq : s'.stackSp = s21.stackSp := by
          have e24 := storeU64_ok_pure h24; have e25 := addU64At_stackSp h25; have e26 := storeU64_ok_pure k25
          rw [e26]; change s25.stackSp = s21.stackSp; rw [e25, e24]; rfl
        exact ⟨((hPre.trans hSc24).trans hSc25).trans hSc26, by rw [hSpEq]; omega⟩
      · replace k23 := ops12_ite_false htu k23
        cases k23; exact ⟨hPre, hSp21⟩
    · cases k22; exact ⟨hPre, hSp21⟩
where
  addU64At_stackSp {p off v : UInt64} {s s' : SvmState} (h : Program.addU64At p off v s = .ok () s') : s'.stackSp = s.stackSp := by
    unfold Program.addU64At at h
    obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
    obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _, _, hs2⟩ := checkedAdd64_ok_pure h2; subst s2
    rw [storeU64_ok_pure k2]; rfl
  subU64At_stackSp {p off v : UInt64} {s s' : SvmState} (h : Program.subU64At p off v s = .ok () s') : s'.stackSp = s.stackSp := by
    unfold Program.subU64At at h
    obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
    obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _, _, hs2⟩ := checkedSub64_ok_pure h2; subst s2
    rw [storeU64_ok_pure k2]; rfl

private theorem stackClean_settleAndRefreshLeg {d m p slotIdx curSlot res : UInt64}
    {fh ab : Bool} {s s' : SvmState}
    (hdLo : ACC_MEM_LO.toNat ≤ d.toNat) (hdHi : d.toNat + DexOff.size.toNat < 2 ^ 64)
    (hmLo : ACC_MEM_LO.toNat ≤ m.toNat) (hmHi : m.toNat + MktOff.size.toNat < 2 ^ 64)
    (hpLo : ACC_MEM_LO.toNat ≤ p.toNat) (hpHi : p.toNat + PflOff.size.toNat < 2 ^ 64)
    (hIdx : slotIdx.toNat < MAX_LEGS.toNat) (hSpLo : 80 ≤ s.stackSp.toNat)
    (h : Program.settleAndRefreshLeg d m p slotIdx curSlot fh ab s = .ok res s') :
    StackClean s s' ∧ s.stackSp.toNat - 64 ≤ s'.stackSp.toNat := by
  have h208 : DexOff.size.toNat = 208 := rfl; have h416 : MktOff.size.toNat = 416 := rfl
  have h976 : PflOff.size.toNat = 976 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl
  have ⟨hLp, hLpHi⟩ := legPtrAt_bounds p slotIdx hpHi hIdx
  have hSpEqAdd : ∀ {q off v : UInt64} {sa sb : SvmState}, Program.addU64At q off v sa = .ok () sb → sb.stackSp = sa.stackSp := fun h' => by
    unfold Program.addU64At at h'
    obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h'; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
    obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _, _, hs2⟩ := checkedAdd64_ok_pure h2; subst s2
    rw [storeU64_ok_pure k2]; rfl
  have hSpEqSub : ∀ {q off v : UInt64} {sa sb : SvmState}, Program.subU64At q off v sa = .ok () sb → sb.stackSp = sa.stackSp := fun h' => by
    unfold Program.subU64At at h'
    obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h'; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
    obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _, _, hs2⟩ := checkedSub64_ok_pure h2; subst s2
    rw [storeU64_ok_pure k2]; rfl
  have hCredLoser : ∀ {capDeb : UInt64} {sa sb : SvmState}, Program.creditMarketFromLoser d m capDeb sa = .ok () sb →
      StackClean sa sb ∧ sb.stackSp = sa.stackSp := by
    intro capDeb sa sb hC
    unfold Program.creditMarketFromLoser at hC
    obtain ⟨fronted, s1, h1, k1⟩ := bind_ok_elim hC; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
    let repay := if capDeb < fronted then capDeb else fronted
    let toR := capDeb - repay
    have hAfterR : ∀ (sa1 : SvmState), StackClean sa sa1 → sa1.stackSp = sa.stackSp →
        (if toR > 0 then do
          Program.addU64At m MktOff.realizedPool toR
          Program.addU64At d DexOff.totalResidual toR
        else pure ()) sa1 = .ok () sb → StackClean sa sb ∧ sb.stackSp = sa.stackSp := fun sa1 hSc1 hSp1 k => by
      split at k
      · obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k
        have hSc2 := stackClean_addU64At_acc hmLo (by have : MktOff.realizedPool.toNat + 8 ≤ 416 := (by decide); omega) h2
        have hSc3 := stackClean_addU64At_acc hdLo (by have : DexOff.totalResidual.toNat + 8 ≤ 208 := (by decide); omega) k2
        exact ⟨(hSc1.trans hSc2).trans hSc3, by rw [hSpEqAdd k2, hSpEqAdd h2, hSp1]⟩
      · cases k; exact ⟨hSc1, hSp1⟩
    dsimp only at k1
    by_cases hrp : repay > 0
    · dsimp only [repay] at hrp
      replace k1 := ops12_ite_true hrp k1
      obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim k1; have hScx1 := stackClean_subU64At_acc hmLo (by have : MktOff.insFronted.toNat + 8 ≤ 416 := (by decide); omega) hx1
      obtain ⟨_, x2, hx2, kx2⟩ := bind_ok_elim kx1; have hScx2 := stackClean_addU64At_acc hmLo (by have : MktOff.insurance.toNat + 8 ≤ 416 := (by decide); omega) hx2
      obtain ⟨_, x3, hx3, kx3⟩ := bind_ok_elim kx2; have hScx3 := stackClean_addU64At_acc hdLo (by have : DexOff.totalInsurance.toNat + 8 ≤ 208 := (by decide); omega) hx3
      exact hAfterR x3 ((hScx1.trans hScx2).trans hScx3) (by rw [hSpEqAdd hx3, hSpEqAdd hx2, hSpEqSub hx1]) kx3
    · dsimp only [repay] at hrp
      replace k1 := ops12_ite_false hrp k1
      exact hAfterR sa (.refl _) rfl k1
  have hFirewall : ∀ {pp loss : UInt64} {r : UInt64 × UInt64} {sa sb : SvmState},
      Program.settleFirewallLoss d m p (Program.legPtrAt p slotIdx) pp loss ab sa = .ok r sb →
      StackClean sa sb ∧ sb.stackSp = sa.stackSp := by
    intro pp loss r sa sb hF
    unfold Program.settleFirewallLoss at hF
    let pnlBurned := if loss < pp then loss else pp
    let posPnl1 := pp - pnlBurned
    let rem1 := loss - pnlBurned
    have hAfterBurn : ∀ (s1 : SvmState), StackClean sa s1 → s1.stackSp = sa.stackSp →
        (do
          let freeCap ← loadU64 p PflOff.capital
          let freeDeb := if rem1 < freeCap then rem1 else freeCap
          if freeDeb > 0 then storeU64 p PflOff.capital (freeCap - freeDeb)
          let rem2 := rem1 - freeDeb
          let legLock ← loadU64 (Program.legPtrAt p slotIdx) LegOff.lockedMm
          let lockDeb := if rem2 < legLock then rem2 else legLock
          if lockDeb > 0 then
            storeU64 (Program.legPtrAt p slotIdx) LegOff.lockedMm (legLock - lockDeb)
            Program.subU64At p PflOff.totalLockedMm lockDeb
          let sf ← Program.writeOffShortfall m (rem2 - lockDeb) ab
          let capDeb := freeDeb + lockDeb
          if capDeb > 0 then
            Program.subU64At d DexOff.totalCapital capDeb
            Program.creditMarketFromLoser d m capDeb
          pure (posPnl1, sf)) s1 = .ok r sb →
        StackClean sa sb ∧ sb.stackSp = sa.stackSp := fun s1 hSc1 hSp1 k1 => by
      obtain ⟨freeCap, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU64_ok_pure h2; subst s2
      let freeDeb := if rem1 < freeCap then rem1 else freeCap
      let rem2 := rem1 - freeDeb
      have hAfterFree : ∀ (s3 : SvmState), StackClean sa s3 → s3.stackSp = sa.stackSp →
          (do
            let legLock ← loadU64 (Program.legPtrAt p slotIdx) LegOff.lockedMm
            let lockDeb := if rem2 < legLock then rem2 else legLock
            if lockDeb > 0 then
              storeU64 (Program.legPtrAt p slotIdx) LegOff.lockedMm (legLock - lockDeb)
              Program.subU64At p PflOff.totalLockedMm lockDeb
            let sf ← Program.writeOffShortfall m (rem2 - lockDeb) ab
            let capDeb := freeDeb + lockDeb
            if capDeb > 0 then
              Program.subU64At d DexOff.totalCapital capDeb
              Program.creditMarketFromLoser d m capDeb
            pure (posPnl1, sf)) s3 = .ok r sb →
          StackClean sa sb ∧ sb.stackSp = sa.stackSp := fun s3 hSc3 hSp3 k3 => by
        obtain ⟨legLock, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, hs4⟩ := loadU64_ok_pure h4; subst s4
        let lockDeb := if rem2 < legLock then rem2 else legLock
        have hAfterLock : ∀ (s5 : SvmState), StackClean sa s5 → s5.stackSp = sa.stackSp →
            (do
              let sf ← Program.writeOffShortfall m (rem2 - lockDeb) ab
              let capDeb := freeDeb + lockDeb
              if capDeb > 0 then
                Program.subU64At d DexOff.totalCapital capDeb
                Program.creditMarketFromLoser d m capDeb
              pure (posPnl1, sf)) s5 = .ok r sb →
            StackClean sa sb ∧ sb.stackSp = sa.stackSp := fun s5 hSc5 hSp5 k5 => by
          obtain ⟨sf, s6, h6, k6⟩ := bind_ok_elim k5
          have ⟨hSc6, hSp6⟩ : StackClean s5 s6 ∧ s6.stackSp = s5.stackSp := by
            unfold Program.writeOffShortfall at h6
            split at h6; · cases h6; exact ⟨.refl _, rfl⟩
            · split at h6; · cases h6
              · obtain ⟨fronted, x1, hx1, kx1⟩ := bind_ok_elim h6; have ⟨_, hsx1⟩ := loadU64_ok_pure hx1; subst x1
                have hAfterW1 : ∀ (x2 : SvmState), StackClean s5 x2 → x2.stackSp = s5.stackSp →
                    (do
                      let remSf := (rem2 - lockDeb) - (if rem2 - lockDeb < fronted then rem2 - lockDeb else fronted)
                      if remSf > 0 then storeU8 m MktOff.deficitMode 1
                      pure remSf) x2 = .ok sf s6 →
                    StackClean s5 s6 ∧ s6.stackSp = s5.stackSp := fun x2 hScx2 hSpx2 kx2 => by
                  dsimp only at kx2
                  by_cases hdef : (rem2 - lockDeb) - (if rem2 - lockDeb < fronted then rem2 - lockDeb else fronted) > 0
                  · replace kx2 := ops12_ite_true hdef kx2
                    obtain ⟨_, x3, hx3, kx3⟩ := bind_ok_elim kx2
                    have hScx3 := stackClean_storeU8_acc hmLo (by have : MktOff.deficitMode.toNat < 416 := (by decide); omega) hx3
                    have hSpx3 : x3.stackSp = x2.stackSp := by rw [storeU8_ok_pure hx3]; rfl
                    cases kx3; exact ⟨hScx2.trans hScx3, hSpx3.trans hSpx2⟩
                  · replace kx2 := ops12_ite_false hdef kx2
                    cases kx2; exact ⟨hScx2, hSpx2⟩
                dsimp only at kx1
                by_cases hfr : (if rem2 - lockDeb < fronted then rem2 - lockDeb else fronted) > 0
                · replace kx1 := ops12_ite_true hfr kx1
                  obtain ⟨_, x2, hx2, kx2⟩ := bind_ok_elim kx1
                  exact hAfterW1 x2 (stackClean_subU64At_acc hmLo (by have : MktOff.insFronted.toNat + 8 ≤ 416 := (by decide); omega) hx2) (hSpEqSub hx2) kx2
                · replace kx1 := ops12_ite_false hfr kx1
                  exact hAfterW1 s5 (.refl _) rfl kx1
          have hSc06 := hSc5.trans hSc6
          have hSp06 : s6.stackSp = sa.stackSp := hSp6.trans hSp5
          dsimp only at k6
          split at k6
          · obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim k6
            have hScx1 := stackClean_subU64At_acc hdLo (by have : DexOff.totalCapital.toNat + 8 ≤ 208 := (by decide); omega) hx1
            obtain ⟨_, x2, hx2, kx2⟩ := bind_ok_elim kx1
            have ⟨hScx2, hSpx2⟩ := hCredLoser hx2
            cases kx2; exact ⟨(hSc06.trans hScx1).trans hScx2, by rw [hSpx2, hSpEqSub hx1, hSp06]⟩
          · cases k6; exact ⟨hSc06, hSp06⟩
        dsimp only at k4
        by_cases hld : lockDeb > 0
        · dsimp only [lockDeb] at hld; replace k4 := ops12_ite_true hld k4
          obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim k4
          have hScx1 := stackClean_storeU64_acc (by omega) (by have : LegOff.lockedMm.toNat + 8 ≤ 104 := (by decide); omega) hx1
          obtain ⟨_, x2, hx2, kx2⟩ := bind_ok_elim kx1
          have hScx2 := stackClean_subU64At_acc hpLo (by have : PflOff.totalLockedMm.toNat + 8 ≤ 976 := (by decide); omega) hx2
          exact hAfterLock x2 ((hSc3.trans hScx1).trans hScx2) (by rw [hSpEqSub hx2, storeU64_ok_pure hx1]; exact hSp3) kx2
        · dsimp only [lockDeb] at hld; replace k4 := ops12_ite_false hld k4
          exact hAfterLock s3 hSc3 hSp3 k4
      dsimp only at k2
      by_cases hfd : freeDeb > 0
      · dsimp only [freeDeb] at hfd; replace k2 := ops12_ite_true hfd k2
        obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim k2
        have hScx1 := stackClean_storeU64_acc hpLo (by have : PflOff.capital.toNat + 8 ≤ 976 := (by decide); omega) hx1
        exact hAfterFree x1 (hSc1.trans hScx1) (by rw [storeU64_ok_pure hx1]; exact hSp1) kx1
      · dsimp only [freeDeb] at hfd; replace k2 := ops12_ite_false hfd k2
        exact hAfterFree s1 hSc1 hSp1 k2
    dsimp only at hF
    by_cases hpb : pnlBurned > 0
    · dsimp only [pnlBurned] at hpb; replace hF := ops12_ite_true hpb hF
      obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim hF
      have hScx1 := stackClean_subU64At_acc hmLo (by have : MktOff.totalPosPnl.toNat + 8 ≤ 416 := (by decide); omega) hx1
      exact hAfterBurn x1 hScx1 (hSpEqSub hx1) kx1
    · dsimp only [pnlBurned] at hpb; replace hF := ops12_ite_false hpb hF
      exact hAfterBurn sa (.refl _) rfl hF
  have hRealize : ∀ {pp : UInt64} {r : UInt64} {sa sb : SvmState},
      16 ≤ sa.stackSp.toNat → Program.realizeWinnerPnl d m p pp curSlot fh sa = .ok r sb →
      StackClean sa sb ∧ sa.stackSp.toNat - 8 ≤ sb.stackSp.toNat := by
    intro pp r sa sb hSpA hR
    unfold Program.realizeWinnerPnl at hR
    split at hR; · cases hR; exact ⟨.refl _, by omega⟩
    · obtain ⟨rPool, s1, h1, k1⟩ := bind_ok_elim hR; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
      obtain ⟨totPnl, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU64_ok_pure h2; subst s2
      obtain ⟨defMode, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, hs3⟩ := loadU8_ok_pure h3; subst s3
      split at k3
      · obtain ⟨rL, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, hs4⟩ := loadU64_ok_pure h4; subst s4
        have hAfterOpen : ∀ (hasOpen : Bool),
            (if hasOpen = true then pure pp
             else do
               let pay ← Program.haircutPayoutU64 pp rPool totPnl
               if pay > 0 then
                 Program.subU64At m MktOff.realizedPool pay
                 Program.subU64At d DexOff.totalResidual pay
                 Program.addU64At p PflOff.capital pay
                 Program.addU64At d DexOff.totalCapital pay
               Program.subU64At m MktOff.totalPosPnl pp
               if (← loadU64 m MktOff.totalPosPnl) == 0 then storeU8 m MktOff.deficitMode 0
               pure 0) sa = .ok r sb →
            StackClean sa sb ∧ sa.stackSp.toNat - 8 ≤ sb.stackSp.toNat := fun hasOpen k5 => by
          split at k5; · cases k5; exact ⟨.refl _, by omega⟩
          · obtain ⟨pay, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨hSc6, hDr6⟩ := stackClean_haircutPayoutU64 (by omega) h6
            have hAfterPay : ∀ (s7 : SvmState), StackClean sa s7 → sa.stackSp.toNat - 8 ≤ s7.stackSp.toNat →
                (do
                  Program.subU64At m MktOff.totalPosPnl pp
                  if (← loadU64 m MktOff.totalPosPnl) == 0 then storeU8 m MktOff.deficitMode 0
                  pure 0) s7 = .ok r sb →
                StackClean sa sb ∧ sa.stackSp.toNat - 8 ≤ sb.stackSp.toNat := fun s7 hSc7 hDr7 k7 => by
              obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; have hSc8 := stackClean_subU64At_acc hmLo (by have : MktOff.totalPosPnl.toNat + 8 ≤ 416 := (by decide); omega) h8
              obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; have ⟨_, hs9⟩ := loadU64_ok_pure h9; subst s9
              split at k9
              · obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9
                have hSc10 := stackClean_storeU8_acc hmLo (by have : MktOff.deficitMode.toNat < 416 := (by decide); omega) h10
                have hSp10 : s10.stackSp = s8.stackSp := by rw [storeU8_ok_pure h10]; rfl
                cases k10; exact ⟨(hSc7.trans hSc8).trans hSc10, by rw [hSp10, hSpEqSub h8]; omega⟩
              · cases k9; exact ⟨hSc7.trans hSc8, by rw [hSpEqSub h8]; omega⟩
            dsimp only at k6
            split at k6
            · obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim k6; have hScx1 := stackClean_subU64At_acc hmLo (by have : MktOff.realizedPool.toNat + 8 ≤ 416 := (by decide); omega) hx1
              obtain ⟨_, x2, hx2, kx2⟩ := bind_ok_elim kx1; have hScx2 := stackClean_subU64At_acc hdLo (by have : DexOff.totalResidual.toNat + 8 ≤ 208 := (by decide); omega) hx2
              obtain ⟨_, x3, hx3, kx3⟩ := bind_ok_elim kx2; have hScx3 := stackClean_addU64At_acc hpLo (by have : PflOff.capital.toNat + 8 ≤ 976 := (by decide); omega) hx3
              obtain ⟨_, x4, hx4, kx4⟩ := bind_ok_elim kx3; have hScx4 := stackClean_addU64At_acc hdLo (by have : DexOff.totalCapital.toNat + 8 ≤ 208 := (by decide); omega) hx4
              exact hAfterPay x4 ((((hSc6.trans hScx1).trans hScx2).trans hScx3).trans hScx4)
                (by rw [hSpEqAdd hx4, hSpEqAdd hx3, hSpEqSub hx2, hSpEqSub hx1]; omega) kx4
            · exact hAfterPay s6 hSc6 hDr6 k6
        dsimp only at k4
        by_cases hrL : rL > 0
        · simp only [hrL, decide_true, Bool.true_or] at k4
          exact hAfterOpen true k4
        · simp only [hrL, decide_false, Bool.false_or] at k4
          obtain ⟨rS, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, hs5⟩ := loadU64_ok_pure h5; subst s5
          exact hAfterOpen (decide (rS > 0)) k5
      · split at k3
        · obtain ⟨pay, s6, h6, k6⟩ := bind_ok_elim k3; have ⟨hSc6, hDr6⟩ := stackClean_haircutPayoutU64 (by omega) h6
          have hAfterPay2 : ∀ (s7 : SvmState), StackClean sa s7 → sa.stackSp.toNat - 8 ≤ s7.stackSp.toNat →
              (do Program.subU64At m MktOff.totalPosPnl pp; pure 0) s7 = .ok r sb →
              StackClean sa sb ∧ sa.stackSp.toNat - 8 ≤ sb.stackSp.toNat := fun s7 hSc7 hDr7 k7 => by
            obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7
            have hSc8 := stackClean_subU64At_acc hmLo (by have : MktOff.totalPosPnl.toNat + 8 ≤ 416 := (by decide); omega) h8
            cases k8; exact ⟨hSc7.trans hSc8, by rw [hSpEqSub h8]; omega⟩
          dsimp only at k6
          split at k6
          · obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim k6; have hScx1 := stackClean_subU64At_acc hmLo (by have : MktOff.realizedPool.toNat + 8 ≤ 416 := (by decide); omega) hx1
            obtain ⟨_, x2, hx2, kx2⟩ := bind_ok_elim kx1; have hScx2 := stackClean_subU64At_acc hdLo (by have : DexOff.totalResidual.toNat + 8 ≤ 208 := (by decide); omega) hx2
            obtain ⟨_, x3, hx3, kx3⟩ := bind_ok_elim kx2; have hScx3 := stackClean_addU64At_acc hpLo (by have : PflOff.capital.toNat + 8 ≤ 976 := (by decide); omega) hx3
            obtain ⟨_, x4, hx4, kx4⟩ := bind_ok_elim kx3; have hScx4 := stackClean_addU64At_acc hdLo (by have : DexOff.totalCapital.toNat + 8 ≤ 208 := (by decide); omega) hx4
            exact hAfterPay2 x4 ((((hSc6.trans hScx1).trans hScx2).trans hScx3).trans hScx4)
              (by rw [hSpEqAdd hx4, hSpEqAdd hx3, hSpEqSub hx2, hSpEqSub hx1]; omega) kx4
          · exact hAfterPay2 s6 hSc6 hDr6 k6
        · obtain ⟨mfb, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, hs4⟩ := loadU16_ok_pure h4; subst s4
          obtain ⟨lrs, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, hs5⟩ := loadU64_ok_pure h5; subst s5
          obtain ⟨st, x1, hx1, kx1⟩ := bind_ok_elim k5; have ⟨_, hsx1⟩ := loadU8_ok_pure hx1; subst x1
          obtain ⟨al, x2, hx2, kx2⟩ := bind_ok_elim kx1; have ⟨_, hsx2⟩ := loadU64_ok_pure hx2; subst x2
          obtain ⟨as_, x3, hx3, kx3⟩ := bind_ok_elim kx2; have ⟨_, hsx3⟩ := loadU64_ok_pure hx3; subst x3
          split at kx3
          · obtain ⟨ins, s7, h7, k7⟩ := bind_ok_elim kx3; have ⟨_, hs7⟩ := loadU64_ok_pure h7; subst s7
            obtain ⟨fronted, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨_, hs8⟩ := loadU64_ok_pure h8; subst s8
            obtain ⟨baseIns, s9, h9, k9⟩ := bind_ok_elim k8; have ⟨_, _, _, hs9⟩ := checkedAdd64_ok_pure h9; subst s9
            have hAfterCap : ∀ (capFront : UInt64) (s10 : SvmState), StackClean sa s10 → sa.stackSp.toNat - 8 ≤ s10.stackSp.toNat →
                Program.realizeFrontedPnl d m p pp rPool totPnl
                  (if capFront > fronted then (if capFront - fronted < ins then capFront - fronted else ins) else 0) s10 = .ok r sb →
                StackClean sa sb ∧ sa.stackSp.toNat - 8 ≤ sb.stackSp.toNat := fun capFront s10 hSc10 hDr10 k10 => by
              unfold Program.realizeFrontedPnl at k10
              obtain ⟨totAv, s11, h11, k11⟩ := bind_ok_elim k10; have ⟨_, _, _, hs11⟩ := checkedAdd64_ok_pure h11; subst s11
              split at k11
              · have hAfterFr : ∀ (x1 : SvmState), StackClean sa x1 → sa.stackSp.toNat - 8 ≤ x1.stackSp.toNat →
                    (do
                      let fromIns := pp - (if pp < rPool then pp else rPool)
                      if fromIns > 0 then
                        Program.subU64At m MktOff.insurance fromIns
                        Program.subU64At d DexOff.totalInsurance fromIns
                        Program.addU64At m MktOff.insFronted fromIns
                      Program.addU64At p PflOff.capital pp
                      Program.addU64At d DexOff.totalCapital pp
                      Program.subU64At m MktOff.totalPosPnl pp
                      pure 0) x1 = .ok r sb →
                    StackClean sa sb ∧ sa.stackSp.toNat - 8 ≤ sb.stackSp.toNat := fun x1 hScx1 hDrx1 kx1 => by
                  have hAfterFi : ∀ (x2 : SvmState), StackClean sa x2 → sa.stackSp.toNat - 8 ≤ x2.stackSp.toNat →
                      (do
                        Program.addU64At p PflOff.capital pp
                        Program.addU64At d DexOff.totalCapital pp
                        Program.subU64At m MktOff.totalPosPnl pp
                        pure 0) x2 = .ok r sb →
                      StackClean sa sb ∧ sa.stackSp.toNat - 8 ≤ sb.stackSp.toNat := fun x2 hScx2 hDrx2 kx2 => by
                    obtain ⟨_, x3, hx3, kx3⟩ := bind_ok_elim kx2; have hScx3 := stackClean_addU64At_acc hpLo (by have : PflOff.capital.toNat + 8 ≤ 976 := (by decide); omega) hx3
                    obtain ⟨_, x4, hx4, kx4⟩ := bind_ok_elim kx3; have hScx4 := stackClean_addU64At_acc hdLo (by have : DexOff.totalCapital.toNat + 8 ≤ 208 := (by decide); omega) hx4
                    obtain ⟨_, x5, hx5, kx5⟩ := bind_ok_elim kx4; have hScx5 := stackClean_subU64At_acc hmLo (by have : MktOff.totalPosPnl.toNat + 8 ≤ 416 := (by decide); omega) hx5
                    cases kx5; exact ⟨((hScx2.trans hScx3).trans hScx4).trans hScx5, by rw [hSpEqSub hx5, hSpEqAdd hx4, hSpEqAdd hx3]; omega⟩
                  dsimp only at kx1
                  by_cases hfi : pp - (if pp < rPool then pp else rPool) > 0
                  · replace kx1 := ops12_ite_true hfi kx1
                    obtain ⟨_, y1, hy1, ky1⟩ := bind_ok_elim kx1; have hScy1 := stackClean_subU64At_acc hmLo (by have : MktOff.insurance.toNat + 8 ≤ 416 := (by decide); omega) hy1
                    obtain ⟨_, y2, hy2, ky2⟩ := bind_ok_elim ky1; have hScy2 := stackClean_subU64At_acc hdLo (by have : DexOff.totalInsurance.toNat + 8 ≤ 208 := (by decide); omega) hy2
                    obtain ⟨_, y3, hy3, ky3⟩ := bind_ok_elim ky2; have hScy3 := stackClean_addU64At_acc hmLo (by have : MktOff.insFronted.toNat + 8 ≤ 416 := (by decide); omega) hy3
                    exact hAfterFi y3 (((hScx1.trans hScy1).trans hScy2).trans hScy3) (by rw [hSpEqAdd hy3, hSpEqSub hy2, hSpEqSub hy1]; omega) ky3
                  · replace kx1 := ops12_ite_false hfi kx1
                    exact hAfterFi x1 hScx1 hDrx1 kx1
                dsimp only at k11
                by_cases hfr : (if pp < rPool then pp else rPool) > 0
                · replace k11 := ops12_ite_true hfr k11
                  obtain ⟨_, y1, hy1, ky1⟩ := bind_ok_elim k11; have hScy1 := stackClean_subU64At_acc hmLo (by have : MktOff.realizedPool.toNat + 8 ≤ 416 := (by decide); omega) hy1
                  obtain ⟨_, y2, hy2, ky2⟩ := bind_ok_elim ky1; have hScy2 := stackClean_subU64At_acc hdLo (by have : DexOff.totalResidual.toNat + 8 ≤ 208 := (by decide); omega) hy2
                  exact hAfterFr y2 ((hSc10.trans hScy1).trans hScy2) (by rw [hSpEqSub hy2, hSpEqSub hy1]; omega) ky2
                · replace k11 := ops12_ite_false hfr k11
                  exact hAfterFr s10 hSc10 hDr10 k11
              · cases k11; exact ⟨hSc10, hDr10⟩
            dsimp only at k9
            split at k9
            · obtain ⟨cf, s10, h10, k10⟩ := bind_ok_elim k9; cases h10
              exact hAfterCap baseIns sa (.refl _) (by omega) k10
            · obtain ⟨cf, s10, h10, k10⟩ := bind_ok_elim k9
              have ⟨hSc10, hDr10⟩ := stackClean_mulDiv64 (by omega) h10
              exact hAfterCap cf s10 hSc10 hDr10 k10
          · cases kx3; exact ⟨.refl _, by omega⟩
  unfold Program.settleAndRefreshLeg at h
  have h104 : PflOff.legStride.toNat = 104 := rfl
  obtain ⟨side, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU8_ok_pure h1; subst s1
  obtain ⟨rawB, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU64_ok_pure h2; subst s2
  obtain ⟨pp0, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, hs3⟩ := loadU64_ok_pure h3; subst s3
  have hTail : ∀ (posPnl shortfall : UInt64) (s4 : SvmState),
      StackClean s s4 → s.stackSp.toNat - 8 ≤ s4.stackSp.toNat →
      (do
        let posPnl' ← Program.realizeWinnerPnl d m p posPnl curSlot fh
        storeU64 (Program.legPtrAt p slotIdx) LegOff.posPnl posPnl'
        Program.syncLegMargins m p slotIdx curSlot
        pure shortfall) s4 = .ok res s' →
      StackClean s s' ∧ s.stackSp.toNat - 64 ≤ s'.stackSp.toNat := fun posPnl shortfall s4 hSc4 hDr4 k4 => by
    obtain ⟨pp', s5, h5, k5⟩ := bind_ok_elim k4; have ⟨hSc5, hDr5⟩ := hRealize (by omega) h5
    obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5
    have hSc6 := stackClean_storeU64_acc (by omega) (by have : LegOff.posPnl.toNat + 8 ≤ 104 := (by decide); omega) h6
    have hSp6 : s6.stackSp = s5.stackSp := by rw [storeU64_ok_pure h6]; rfl
    obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6
    have ⟨hSc7, hDr7⟩ := stackClean_syncLegMargins hpLo hpHi hIdx (by rw [hSp6]; omega) h7
    cases k7
    exact ⟨((hSc4.trans hSc5).trans hSc6).trans hSc7, by rw [hSp6] at hDr7; omega⟩
  dsimp only at k3
  split at k3
  · obtain ⟨kSide, x1, hx1, kx1⟩ := bind_ok_elim k3; have ⟨_, hsx1⟩ := loadU64_ok_pure hx1; subst x1
    obtain ⟨entryK, x2, hx2, kx2⟩ := bind_ok_elim kx1; have ⟨_, hsx2⟩ := loadU64_ok_pure hx2; subst x2
    have hAfterK : ∀ (posPnl shortfall : UInt64) (x3 : SvmState),
        StackClean s x3 → s.stackSp.toNat - 8 ≤ x3.stackSp.toNat →
        (do
          storeU64 (Program.legPtrAt p slotIdx) LegOff.entryK kSide
          let posPnl' ← Program.realizeWinnerPnl d m p posPnl curSlot fh
          storeU64 (Program.legPtrAt p slotIdx) LegOff.posPnl posPnl'
          Program.syncLegMargins m p slotIdx curSlot
          pure shortfall) x3 = .ok res s' →
        StackClean s s' ∧ s.stackSp.toNat - 64 ≤ s'.stackSp.toNat := fun posPnl shortfall x3 hSc3 hDr3 kx3 => by
      obtain ⟨_, x4, hx4, kx4⟩ := bind_ok_elim kx3
      have hSc4 := stackClean_storeU64_acc (by omega) (by have : LegOff.entryK.toNat + 8 ≤ 104 := (by decide); omega) hx4
      have hSp4 : x4.stackSp = x3.stackSp := by rw [storeU64_ok_pure hx4]; rfl
      exact hTail posPnl shortfall x4 (hSc3.trans hSc4) (by rw [hSp4]; exact hDr3) kx4
    split at kx2
    · obtain ⟨rawGain, y1, hy1, ky1⟩ := bind_ok_elim kx2; have ⟨hScy1, hDry1⟩ := stackClean_mulDiv64Sat (by omega) hy1
      obtain ⟨pp1, y2, hy2, ky2⟩ := bind_ok_elim ky1
      have ⟨hScy2, hSpy2⟩ : StackClean y1 y2 ∧ y2.stackSp = y1.stackSp := by
        unfold Program.creditSatGain at hy2
        obtain ⟨_, z1, hz1, kz1⟩ := bind_ok_elim hy2; have ⟨_, hsz1⟩ := loadU64_ok_pure hz1; subst z1
        obtain ⟨_, z2, hz2, kz2⟩ := bind_ok_elim kz1; have hScz2 := stackClean_storeU64_acc hmLo (by have : MktOff.totalPosPnl.toNat + 8 ≤ 416 := (by decide); omega) hz2
        have hSpz2 : z2.stackSp = y1.stackSp := by rw [storeU64_ok_pure hz2]; rfl
        injection kz2 with _ hsy2; subst y2
        exact ⟨hScz2, hSpz2⟩
      exact hAfterK pp1 0 y2 (hScy1.trans hScy2) (by rw [hSpy2]; exact hDry1) ky2
    · split at kx2
      · obtain ⟨loss, y1, hy1, ky1⟩ := bind_ok_elim kx2; have ⟨hScy1, hDry1⟩ := stackClean_mulDiv64CeilSat (by omega) hy1
        obtain ⟨prevF, y2, hy2, ky2⟩ := bind_ok_elim ky1; have ⟨_, hsy2⟩ := loadU64_ok_pure hy2; subst y2
        obtain ⟨⟨pp', sf'⟩, y3, hy3, ky3⟩ := bind_ok_elim ky2; have ⟨hScy3, hSpy3⟩ := hFirewall hy3
        obtain ⟨curF, y4, hy4, ky4⟩ := bind_ok_elim ky3; have ⟨_, hsy4⟩ := loadU64_ok_pure hy4; subst y4
        dsimp only at ky4
        split at ky4
        · obtain ⟨_, y5, hy5, ky5⟩ := bind_ok_elim ky4
          have hScy5 := stackClean_storeU64_acc hmLo (by have : MktOff.lastRampSlot.toNat + 8 ≤ 416 := (by decide); omega) hy5
          have hSpy5 : y5.stackSp = y3.stackSp := by rw [storeU64_ok_pure hy5]; rfl
          exact hAfterK pp' sf' y5 ((hScy1.trans hScy3).trans hScy5) (by rw [hSpy5, hSpy3]; exact hDry1) ky5
        · exact hAfterK pp' sf' y3 (hScy1.trans hScy3) (by rw [hSpy3]; exact hDry1) ky4
      · exact hAfterK pp0 0 s (.refl _) (by omega) kx2
  · exact hTail pp0 0 s (.refl _) (by omega) k3

private theorem stackClean_applyExecSpread {m fL fS qty ep : UInt64} {cs : Bool} {s s' : SvmState}
    (hfLLo : ACC_MEM_LO.toNat ≤ fL.toNat) (hfLHi : fL.toNat + PflOff.size.toNat < 2 ^ 64)
    (hfSLo : ACC_MEM_LO.toNat ≤ fS.toNat) (hfSHi : fS.toNat + PflOff.size.toNat < 2 ^ 64)
    (hSpLo : 24 ≤ s.stackSp.toNat)
    (h : Program.applyExecSpread m fL fS qty ep cs s = .ok () s') :
    StackClean s s' ∧ s.stackSp.toNat - 16 ≤ s'.stackSp.toNat := by
  have h976 : PflOff.size.toNat = 976 := rfl
  unfold Program.applyExecSpread at h
  split at h; · cases h; exact ⟨.refl _, by omega⟩
  · obtain ⟨markP, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
    split at k1; · cases k1; exact ⟨.refl _, by omega⟩
    · let diff := if ep > markP then ep - markP else markP - ep
      have hAfterClamp : ∀ (s2 : SvmState), StackClean s s2 → s.stackSp.toNat - 8 ≤ s2.stackSp.toNat →
          (do
            let spread ← mulDiv64Ceil qty diff POS_SCALE
            if spread > 0 then
              if ep > markP then
                let cL ← loadU64 fL PflOff.capital
                SolanaM.require (cL >= spread) PErr.insufficientFunds
                storeU64 fL PflOff.capital (cL - spread)
                Program.addU64At fS PflOff.capital spread
              else
                let cS ← loadU64 fS PflOff.capital
                SolanaM.require (cS >= spread) PErr.insufficientFunds
                storeU64 fS PflOff.capital (cS - spread)
                Program.addU64At fL PflOff.capital spread) s2 = .ok () s' →
          StackClean s s' ∧ s.stackSp.toNat - 16 ≤ s'.stackSp.toNat := fun s2 hSc2 hDr2 k2 => by
        obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨hSc3, hDr3⟩ := stackClean_mulDiv64Ceil (by omega) h3
        split at k3
        · split at k3
          · obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, hs4⟩ := loadU64_ok_pure h4; subst s4
            obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, hs5⟩ := require_ok_elim h5; subst s5
            obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have hSc6 := stackClean_storeU64_acc hfLLo (by have : PflOff.capital.toNat = 88 := rfl; omega) h6
            have hSc7 := stackClean_addU64At_acc hfSLo (by have : PflOff.capital.toNat = 88 := rfl; omega) k6
            have hSpEq : s'.stackSp = s3.stackSp := by
              have e6 := storeU64_ok_pure h6
              unfold Program.addU64At at k6
              obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim k6; have ⟨_, hsa1⟩ := loadU64_ok_pure ha1; subst a1
              obtain ⟨_, a2, ha2, ka2⟩ := bind_ok_elim ka1; have ⟨_, _, _, hsa2⟩ := checkedAdd64_ok_pure ha2; subst a2
              rw [storeU64_ok_pure ka2, e6]; rfl
            exact ⟨((hSc2.trans hSc3).trans hSc6).trans hSc7, by rw [hSpEq]; omega⟩
          · obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, hs4⟩ := loadU64_ok_pure h4; subst s4
            obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, hs5⟩ := require_ok_elim h5; subst s5
            obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have hSc6 := stackClean_storeU64_acc hfSLo (by have : PflOff.capital.toNat = 88 := rfl; omega) h6
            have hSc7 := stackClean_addU64At_acc hfLLo (by have : PflOff.capital.toNat = 88 := rfl; omega) k6
            have hSpEq : s'.stackSp = s3.stackSp := by
              have e6 := storeU64_ok_pure h6
              unfold Program.addU64At at k6
              obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim k6; have ⟨_, hsa1⟩ := loadU64_ok_pure ha1; subst a1
              obtain ⟨_, a2, ha2, ka2⟩ := bind_ok_elim ka1; have ⟨_, _, _, hsa2⟩ := checkedAdd64_ok_pure ha2; subst a2
              rw [storeU64_ok_pure ka2, e6]; rfl
            exact ⟨((hSc2.trans hSc3).trans hSc6).trans hSc7, by rw [hSpEq]; omega⟩
        · cases k3; exact ⟨hSc2.trans hSc3, by omega⟩
      by_cases hcs : cs = true
      · simp only [hcs, ↓reduceIte] at k1
        obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim k1; have ⟨_, hsx1⟩ := loadU64_ok_pure hx1; subst x1
        obtain ⟨_, x2, hx2, kx2⟩ := bind_ok_elim kx1; have ⟨hScx2, hDrx2⟩ := stackClean_mulDiv64 (by omega) hx2
        obtain ⟨_, x3, hx3, kx3⟩ := bind_ok_elim kx2; have ⟨_, hsx3⟩ := require_ok_elim hx3; subst x3
        exact hAfterClamp x2 hScx2 hDrx2 kx3
      · simp only [hcs, Bool.false_eq_true, ↓reduceIte] at k1
        exact hAfterClamp s (.refl _) (by omega) k1

private theorem stackClean_creditTradeFee {d m tf : UInt64} {s s' : SvmState}
    (hdLo : ACC_MEM_LO.toNat ≤ d.toNat) (hdHi : d.toNat + DexOff.size.toNat < 2 ^ 64)
    (hmLo : ACC_MEM_LO.toNat ≤ m.toNat) (hmHi : m.toNat + MktOff.size.toNat < 2 ^ 64)
    (hSpLo : 16 ≤ s.stackSp.toNat) (h : Program.creditTradeFee d m tf s = .ok () s') :
    StackClean s s' ∧ s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := by
  have h208 : DexOff.size.toNat = 208 := rfl; have h416 : MktOff.size.toNat = 416 := rfl
  have hSpAdd : ∀ {q off v : UInt64} {sa sb : SvmState}, Program.addU64At q off v sa = .ok () sb → sb.stackSp = sa.stackSp := fun h' => by
    unfold Program.addU64At at h'
    obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h'; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
    obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _, _, hs2⟩ := checkedAdd64_ok_pure h2; subst s2
    rw [storeU64_ok_pure k2]; rfl
  have hSpSub : ∀ {q off v : UInt64} {sa sb : SvmState}, Program.subU64At q off v sa = .ok () sb → sb.stackSp = sa.stackSp := fun h' => by
    unfold Program.subU64At at h'
    obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h'; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
    obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _, _, hs2⟩ := checkedSub64_ok_pure h2; subst s2
    rw [storeU64_ok_pure k2]; rfl
  unfold Program.creditTradeFee at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; have hSc1 := stackClean_subU64At_acc hdLo (by have : DexOff.totalCapital.toNat + 8 ≤ 208 := (by decide); omega) h1
  obtain ⟨rewBps, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU64_ok_pure h2; subst s2
  have hAfterRew : ∀ (rewFee : UInt64) (s3 : SvmState), StackClean s s3 → s.stackSp.toNat - 8 ≤ s3.stackSp.toNat →
      (do
        let remFee := tf - rewFee
        if remFee > 0 then
          if (← loadU64 m MktOff.fundingCfg) != 0 then
            Program.addU64At d DexOff.totalSurplus remFee
          else
            Program.addU64At m MktOff.insurance remFee
            Program.addU64At d DexOff.totalInsurance remFee
        if rewFee > 0 then
          Program.addU64At m MktOff.rewardAccrued rewFee
          Program.addU64At d DexOff.totalRewards rewFee) s3 = .ok () s' →
      StackClean s s' ∧ s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := fun rewFee s3 hSc3 hDr3 k3 => by
    have hAfterRem : ∀ (s4 : SvmState), StackClean s s4 → s.stackSp.toNat - 8 ≤ s4.stackSp.toNat →
        (if rewFee > 0 then do
          Program.addU64At m MktOff.rewardAccrued rewFee
          Program.addU64At d DexOff.totalRewards rewFee
        else pure ()) s4 = .ok () s' →
        StackClean s s' ∧ s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := fun s4 hSc4 hDr4 k4 => by
      split at k4
      · obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim k4
        have hScx1 := stackClean_addU64At_acc hmLo (by have : MktOff.rewardAccrued.toNat + 8 ≤ 416 := (by decide); omega) hx1
        have hScx2 := stackClean_addU64At_acc hdLo (by have : DexOff.totalRewards.toNat + 8 ≤ 208 := (by decide); omega) kx1
        exact ⟨(hSc4.trans hScx1).trans hScx2, by rw [hSpAdd kx1, hSpAdd hx1]; omega⟩
      · cases k4; exact ⟨hSc4, hDr4⟩
    dsimp only at k3
    split at k3
    · obtain ⟨fcfg, x1, hx1, kx1⟩ := bind_ok_elim k3; have ⟨_, hsx1⟩ := loadU64_ok_pure hx1; subst x1
      split at kx1
      · obtain ⟨_, x2, hx2, kx2⟩ := bind_ok_elim kx1
        have hScx2 := stackClean_addU64At_acc hdLo (by have : DexOff.totalSurplus.toNat + 8 ≤ 208 := (by decide); omega) hx2
        exact hAfterRem x2 (hSc3.trans hScx2) (by rw [hSpAdd hx2]; omega) kx2
      · obtain ⟨_, x2, hx2, kx2⟩ := bind_ok_elim kx1; have hScx2 := stackClean_addU64At_acc hmLo (by have : MktOff.insurance.toNat + 8 ≤ 416 := (by decide); omega) hx2
        obtain ⟨_, x3, hx3, kx3⟩ := bind_ok_elim kx2; have hScx3 := stackClean_addU64At_acc hdLo (by have : DexOff.totalInsurance.toNat + 8 ≤ 208 := (by decide); omega) hx3
        exact hAfterRem x3 ((hSc3.trans hScx2).trans hScx3) (by rw [hSpAdd hx3, hSpAdd hx2]; omega) kx3
    · exact hAfterRem s3 hSc3 hDr3 k3
  dsimp only at k2
  split at k2
  · obtain ⟨rewFee, s3, h3, k3⟩ := bind_ok_elim k2
    cases h3
    exact hAfterRew 0 s1 hSc1 (by rw [hSpSub h1]; omega) k3
  · obtain ⟨rewFee, s3, h3, k3⟩ := bind_ok_elim k2
    have ⟨hSc3, hDr3⟩ := stackClean_mulDiv64 (by rw [hSpSub h1]; omega) h3
    exact hAfterRew rewFee s3 (hSc1.trans hSc3) (by rw [hSpSub h1] at hDr3; omega) k3

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2048 in
private theorem stackClean_tradeCore {d m fL fS argsPtr : Ptr} {s s' : SvmState}
    (hL : ValidLayout2 d m fL fS) (hSpLo : 1024 ≤ s.stackSp.toNat)
    (h : Program.tradeCore d m fL fS argsPtr s = .ok () s') :
    StackClean s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat := by
  have hdLo := hL.l1.dLo; have hdHi := hL.l1.dHi; have hmLo := hL.l1.mLo; have hmHi := hL.l1.mHi
  have hp1Lo := hL.l1.pLo; have hp1Hi := hL.l1.pHi; have hp2Lo := hL.l2.pLo; have hp2Hi := hL.l2.pHi
  have h208 : DexOff.size.toNat = 208 := rfl; have h416 : MktOff.size.toNat = 416 := rfl
  have h976 : PflOff.size.toNat = 976 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl
  have hSpAdd : ∀ {q off v : UInt64} {sa sb : SvmState}, Program.addU64At q off v sa = .ok () sb → sb.stackSp = sa.stackSp := fun h' => by
    unfold Program.addU64At at h'
    obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h'; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
    obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _, _, hs2⟩ := checkedAdd64_ok_pure h2; subst s2
    rw [storeU64_ok_pure k2]; rfl
  have hSpSub : ∀ {q off v : UInt64} {sa sb : SvmState}, Program.subU64At q off v sa = .ok () sb → sb.stackSp = sa.stackSp := fun h' => by
    unfold Program.subU64At at h'
    obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h'; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
    obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _, _, hs2⟩ := checkedSub64_ok_pure h2; subst s2
    rw [storeU64_ok_pure k2]; rfl
  unfold Program.tradeCore at h
  obtain ⟨mktKeyPtr, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
  obtain ⟨mode, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU8_ok_pure h2; subst s2
  obtain ⟨allowWideClose, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, hs3⟩ := loadU8_ok_pure h3; subst s3
  obtain ⟨qty, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, hs4⟩ := loadU64_ok_pure h4; subst s4
  obtain ⟨execPrice, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, hs5⟩ := loadU64_ok_pure h5; subst s5
  obtain ⟨freshCtx, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨_, hs6⟩ := loadU64_ok_pure h6; subst s6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨_, hs7⟩ := require_ok_elim h7; subst s7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨_, hs8⟩ := loadU8_ok_pure h8; subst s8
  obtain ⟨curSl, s9, h9, k9⟩ := bind_ok_elim k8; have ⟨hSc9, hDr9⟩ := stackClean_getClockSlot (by omega) h9
  have hDr9' : s.stackSp.toNat ≤ s9.stackSp.toNat + 40 := Nat.le_add_of_sub_le hDr9; clear hDr9
  obtain ⟨mid, s10, h10, k10⟩ := bind_ok_elim k9; have ⟨_, hs10⟩ := loadU64_ok_pure h10; subst s10
  clear h k1 k2 k3 k4 k5 k6 k7 k8 k9
  extract_lets +onlyGivenNames -underBinder kLog at k10
  have hkLog : ∀ st, StackClean s9 st → s9.stackSp.toNat ≤ st.stackSp.toNat + 728 →
      kLog () st = .ok () s' → StackClean s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat := by
    intro sBody hScB hDrB hLog
    dsimp only [kLog] at hLog
    obtain ⟨_, sLog1, hLog1, kLog1⟩ := bind_ok_elim hLog; have ⟨_, hsLog1⟩ := loadU64_ok_pure hLog1; subst sLog1
    have ⟨hScLog, hSpLog⟩ := stackClean_log64 kLog1
    exact ⟨(hSc9.trans hScB).trans hScLog, by rw [hSpLog]; omega⟩
  clear_value kLog
  by_cases hm0 : (mode == 0) = true
  · replace k10 := ops12_ite_true hm0 k10
    obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim k10; have ⟨_, hsa1⟩ := require_ok_elim ha1; subst a1
    obtain ⟨_, a2, ha2, ka2⟩ := bind_ok_elim ka1; have ⟨_, hsa2⟩ := loadU8_ok_pure ha2; subst a2
    obtain ⟨_, a3, ha3, ka3⟩ := bind_ok_elim ka2; have ⟨_, hsa3⟩ := require_ok_elim ha3; subst a3
    obtain ⟨_, a4, ha4, ka4⟩ := bind_ok_elim ka3; rw [checkOracleFresh_ok_pure ha4] at ka4
    obtain ⟨slotL, a5, ha5, ka5⟩ := bind_ok_elim ka4; have ⟨hScA5, hIdxL⟩ := stackClean_findOrAllocLegSlot hp1Lo hp1Hi ha5
    obtain ⟨slotS, a6, ha6, ka6⟩ := bind_ok_elim ka5; have ⟨hScA6, hIdxS⟩ := stackClean_findOrAllocLegSlot hp2Lo hp2Hi ha6
    have ⟨hLpL, hLpLHi⟩ := legPtrAt_bounds fL slotL hp1Hi hIdxL
    have ⟨hLpS, hLpSHi⟩ := legPtrAt_bounds fS slotS hp2Hi hIdxS
    have hSpA5 : a5.stackSp = s9.stackSp := (compiled_findOrAllocLegSlot_rel hL.l1 ha5).2.2
    have hSpA6 : a6.stackSp = a5.stackSp := (compiled_findOrAllocLegSlot_rel hL.l2 ha6).2.2
    have hSpA6N : a6.stackSp.toNat = s9.stackSp.toNat := by rw [hSpA6, hSpA5]
    obtain ⟨sL, a7, ha7, ka7⟩ := bind_ok_elim ka6; have ⟨_, hsa7⟩ := loadU8_ok_pure ha7; subst a7
    obtain ⟨sS, a8, ha8, ka8⟩ := bind_ok_elim ka7; have ⟨_, hsa8⟩ := loadU8_ok_pure ha8; subst a8
    obtain ⟨_, a9, ha9, ka9⟩ := bind_ok_elim ka8; have ⟨_, hsa9⟩ := require_ok_elim ha9; subst a9
    obtain ⟨_, a10, ha10, ka10⟩ := bind_ok_elim ka9; have ⟨_, hsa10⟩ := require_ok_elim ha10; subst a10
    obtain ⟨_, a11, ha11, ka11⟩ := bind_ok_elim ka10; have ⟨hScA11, hDrA11⟩ := stackClean_settleAndRefreshLeg hdLo hdHi hmLo hmHi hp1Lo hp1Hi hIdxL (by omega) ha11
    have hDrA11' := Nat.le_add_of_sub_le hDrA11; clear hDrA11
    obtain ⟨_, a12, ha12, ka12⟩ := bind_ok_elim ka11; have ⟨hScA12, hDrA12⟩ := stackClean_settleAndRefreshLeg hdLo hdHi hmLo hmHi hp2Lo hp2Hi hIdxS (by omega) ha12
    have hDrA12' := Nat.le_add_of_sub_le hDrA12; clear hDrA12
    obtain ⟨_, a13, ha13, ka13⟩ := bind_ok_elim ka12; have ⟨hScA13, hDrA13⟩ := stackClean_applyExecSpread hp1Lo hp1Hi hp2Lo hp2Hi (by omega) ha13
    have hDrA13' := Nat.le_add_of_sub_le hDrA13; clear hDrA13
    obtain ⟨oiL, b1, hb1, kb1⟩ := bind_ok_elim ka13; have ⟨_, hsb1⟩ := loadU64_ok_pure hb1; subst b1
    obtain ⟨oiS, b2, hb2, kb2⟩ := bind_ok_elim kb1; have ⟨_, hsb2⟩ := loadU64_ok_pure hb2; subst b2
    obtain ⟨rL, b3, hb3, kb3⟩ := bind_ok_elim kb2; have ⟨_, hsb3⟩ := loadU64_ok_pure hb3; subst b3
    obtain ⟨rS, b4, hb4, kb4⟩ := bind_ok_elim kb3; have ⟨_, hsb4⟩ := loadU64_ok_pure hb4; subst b4
    obtain ⟨maxOi, b5, hb5, kb5⟩ := bind_ok_elim kb4; have ⟨_, hsb5⟩ := loadU64_ok_pure hb5; subst b5
    obtain ⟨oiL', b6, hb6, kb6⟩ := bind_ok_elim kb5; have ⟨_, _, _, hsb6⟩ := checkedAdd64_ok_pure hb6; subst b6
    obtain ⟨oiS', b7, hb7, kb7⟩ := bind_ok_elim kb6; have ⟨_, _, _, hsb7⟩ := checkedAdd64_ok_pure hb7; subst b7
    obtain ⟨_, b8, hb8, kb8⟩ := bind_ok_elim kb7; have ⟨_, hsb8⟩ := require_ok_elim hb8; subst b8
    obtain ⟨markP, b9, hb9, kb9⟩ := bind_ok_elim kb8; have ⟨_, hsb9⟩ := loadU64_ok_pure hb9; subst b9
    obtain ⟨openNot, b10, hb10, kb10⟩ := bind_ok_elim kb9; have ⟨hScB10, hDrB10⟩ := stackClean_mulDiv64Ceil (by omega) hb10
    have hDrB10' := Nat.le_add_of_sub_le hDrB10; clear hDrB10
    obtain ⟨_, b11, hb11, kb11⟩ := bind_ok_elim kb10; have ⟨_, hsb11⟩ := require_ok_elim hb11; subst b11
    obtain ⟨rawAddL, b12, hb12, kb12⟩ := bind_ok_elim kb11; have ⟨hScB12, hDrB12⟩ := stackClean_postAdlRawAddU64 (by omega) hb12
    have hDrB12' := Nat.le_add_of_sub_le hDrB12; clear hDrB12
    obtain ⟨rawAddS, b13, hb13, kb13⟩ := bind_ok_elim kb12; have ⟨hScB13, hDrB13⟩ := stackClean_postAdlRawAddU64 (by omega) hb13
    have hDrB13' := Nat.le_add_of_sub_le hDrB13; clear hDrB13
    obtain ⟨rL', b14, hb14, kb14⟩ := bind_ok_elim kb13; have ⟨_, _, _, hsb14⟩ := checkedAdd64_ok_pure hb14; subst b14
    obtain ⟨rS', b15, hb15, kb15⟩ := bind_ok_elim kb14; have ⟨_, _, _, hsb15⟩ := checkedAdd64_ok_pure hb15; subst b15
    obtain ⟨_, b16, hb16, kb16⟩ := bind_ok_elim kb15; have ⟨_, hsb16⟩ := require_ok_elim hb16; subst b16
    obtain ⟨tfBps, b17, hb17, kb17⟩ := bind_ok_elim kb16; have ⟨_, hsb17⟩ := loadU64_ok_pure hb17; subst b17
    obtain ⟨fee, b18, hb18, kb18⟩ := bind_ok_elim kb17; have ⟨hScB18, hDrB18⟩ := stackClean_computeMarginReq (by omega) hb18
    have hDrB18' := Nat.le_add_of_sub_le hDrB18; clear hDrB18
    have hPre0 : StackClean s9 b18 := (((((((hScA5.trans hScA6).trans hScA11).trans hScA12).trans hScA13).trans hScB10).trans hScB12).trans hScB13).trans hScB18
    have hSpB18 : s9.stackSp.toNat ≤ b18.stackSp.toNat + 184 := by omega
    clear k10 ka1 ka2 ka3 ka4 ka5 ka6 ka7 ka8 ka9 ka10 ka11 ka12 ka13 kb1 kb2 kb3 kb4 kb5 kb6 kb7 kb8 kb9 kb10 kb11 kb12 kb13 kb14 kb15 kb16 kb17
    clear ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9 ha10 ha11 ha12 ha13 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15 hb16 hb17 hb18
    clear hDrA11' hDrA12' hDrA13' hDrB10' hDrB12' hDrB13' hDrB18'
    extract_lets +onlyGivenNames -underBinder kF at kb18
    suffices hkF : ∀ st, StackClean s9 st → s9.stackSp.toNat ≤ st.stackSp.toNat + 216 → kF () st = .ok () s' →
        StackClean s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat by
      clear_value kF
      split at kb18
      · obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim kb18; have ⟨_, hsx1⟩ := loadU64_ok_pure hx1; subst x1
        obtain ⟨_, x2, hx2, kx2⟩ := bind_ok_elim kx1; have ⟨_, hsx2⟩ := loadU64_ok_pure hx2; subst x2
        obtain ⟨_, x3, hx3, kx3⟩ := bind_ok_elim kx2; have ⟨_, hsx3⟩ := require_ok_elim hx3; subst x3
        obtain ⟨_, x4, hx4, kx4⟩ := bind_ok_elim kx3; have hScx4 := stackClean_storeU64_acc hp1Lo (by have : PflOff.capital.toNat = 88 := rfl; omega) hx4
        obtain ⟨_, x5, hx5, kx5⟩ := bind_ok_elim kx4; have hScx5 := stackClean_storeU64_acc hp2Lo (by have : PflOff.capital.toNat = 88 := rfl; omega) hx5
        obtain ⟨_, x6, hx6, kx6⟩ := bind_ok_elim kx5; have ⟨_, _, _, hsx6⟩ := checkedAdd64_ok_pure hx6; subst x6
        have hSpX5 : x5.stackSp = b18.stackSp := by rw [storeU64_ok_pure hx5, storeU64_ok_pure hx4]; rfl
        obtain ⟨_, x7, hx7, kx7⟩ := bind_ok_elim kx6; have ⟨hScx7, hDrx7⟩ := stackClean_creditTradeFee hdLo hdHi hmLo hmHi (by rw [hSpX5]; omega) hx7
        have hDrx7' : b18.stackSp.toNat ≤ x7.stackSp.toNat + 8 := by rw [← hSpX5]; exact Nat.le_add_of_sub_le hDrx7
        clear hDrx7
        obtain ⟨_, x8, hx8, kx8⟩ := bind_ok_elim kx7; have ⟨hScx8, hDrx8⟩ := stackClean_updatePremiumEwma hmLo hmHi (by omega) hx8
        have hDrx8' := Nat.le_add_of_sub_le hDrx8; clear hDrx8
        exact hkF x8 ((((hPre0.trans hScx4).trans hScx5).trans hScx7).trans hScx8) (by omega) kx8
      · exact hkF b18 hPre0 (by omega) kb18
    intro b19 hSc19 hDr19 kb19; dsimp -zetaHave only [kF] at kb19; clear kF kb18
    extract_lets +onlyGivenNames -underBinder kSl at kb19
    suffices hkSl : ∀ st, StackClean s9 st → s9.stackSp.toNat ≤ st.stackSp.toNat + 216 → kSl () st = .ok () s' →
        StackClean s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat by
      clear_value kSl
      split at kb19
      · obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim kb19; have hScx1 := stackClean_storeU8_acc (by omega) (by have : LegOff.side.toNat < 104 := (by decide); omega) hx1
        obtain ⟨_, x2, hx2, kx2⟩ := bind_ok_elim kx1; have ⟨_, hsx2⟩ := loadU64_ok_pure hx2; subst x2
        obtain ⟨_, x3, hx3, kx3⟩ := bind_ok_elim kx2; have hScx3 := stackClean_storeU64_acc (by omega) (by have : LegOff.entryK.toNat + 8 ≤ 104 := (by decide); omega) hx3
        obtain ⟨_, x4, hx4, kx4⟩ := bind_ok_elim kx3; have hScx4 := stackClean_addU64At_acc hmLo (by have : MktOff.activeLegs.toNat + 8 ≤ 416 := (by decide); omega) hx4
        have hSpX4 : x4.stackSp = b19.stackSp := by rw [hSpAdd hx4, storeU64_ok_pure hx3, storeU8_ok_pure hx1]; rfl
        exact hkSl x4 (((hSc19.trans hScx1).trans hScx3).trans hScx4) (by rw [hSpX4]; exact hDr19) kx4
      · exact hkSl b19 hSc19 hDr19 kb19
    intro c1 hScC1 hDrC1 kc1; dsimp -zetaHave only [kSl] at kc1; clear kSl kb19
    extract_lets +onlyGivenNames -underBinder kSs at kc1
    suffices hkSs : ∀ st, StackClean s9 st → s9.stackSp.toNat ≤ st.stackSp.toNat + 216 → kSs () st = .ok () s' →
        StackClean s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat by
      clear_value kSs
      split at kc1
      · obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim kc1; have hScx1 := stackClean_storeU8_acc (by omega) (by have : LegOff.side.toNat < 104 := (by decide); omega) hx1
        obtain ⟨_, x2, hx2, kx2⟩ := bind_ok_elim kx1; have ⟨_, hsx2⟩ := loadU64_ok_pure hx2; subst x2
        obtain ⟨_, x3, hx3, kx3⟩ := bind_ok_elim kx2; have hScx3 := stackClean_storeU64_acc (by omega) (by have : LegOff.entryK.toNat + 8 ≤ 104 := (by decide); omega) hx3
        obtain ⟨_, x4, hx4, kx4⟩ := bind_ok_elim kx3; have hScx4 := stackClean_addU64At_acc hmLo (by have : MktOff.activeLegs.toNat + 8 ≤ 416 := (by decide); omega) hx4
        have hSpX4 : x4.stackSp = c1.stackSp := by rw [hSpAdd hx4, storeU64_ok_pure hx3, storeU8_ok_pure hx1]; rfl
        exact hkSs x4 (((hScC1.trans hScx1).trans hScx3).trans hScx4) (by rw [hSpX4]; exact hDrC1) kx4
      · exact hkSs c1 hScC1 hDrC1 kc1
    intro c2 hScC2 hDrC2 kc2; dsimp -zetaHave only [kSs] at kc2; clear kSs kc1
    obtain ⟨_, c3, hc3, kc3⟩ := bind_ok_elim kc2; have hScC3 := stackClean_addU64At_acc (by omega) (by have : LegOff.rawBasis.toNat + 8 ≤ 104 := (by decide); omega) hc3
    obtain ⟨_, c4, hc4, kc4⟩ := bind_ok_elim kc3; have hScC4 := stackClean_addU64At_acc (by omega) (by have : LegOff.rawBasis.toNat + 8 ≤ 104 := (by decide); omega) hc4
    obtain ⟨_, c5, hc5, kc5⟩ := bind_ok_elim kc4; have hScC5 := stackClean_storeU64_acc hmLo (by have : MktOff.oiLong.toNat + 8 ≤ 416 := (by decide); omega) hc5
    obtain ⟨_, c6, hc6, kc6⟩ := bind_ok_elim kc5; have hScC6 := stackClean_storeU64_acc hmLo (by have : MktOff.oiShort.toNat + 8 ≤ 416 := (by decide); omega) hc6
    obtain ⟨_, c7, hc7, kc7⟩ := bind_ok_elim kc6; have hScC7 := stackClean_storeU64_acc hmLo (by have : MktOff.rawBasisLong.toNat + 8 ≤ 416 := (by decide); omega) hc7
    obtain ⟨_, c8, hc8, kc8⟩ := bind_ok_elim kc7; have hScC8 := stackClean_storeU64_acc hmLo (by have : MktOff.rawBasisShort.toNat + 8 ≤ 416 := (by decide); omega) hc8
    have hSpC8 : c8.stackSp = c2.stackSp := by
      rw [storeU64_ok_pure hc8, storeU64_ok_pure hc7, storeU64_ok_pure hc6, storeU64_ok_pure hc5]
      change c4.stackSp = c2.stackSp; rw [hSpAdd hc4, hSpAdd hc3]
    obtain ⟨_, c9, hc9, kc9⟩ := bind_ok_elim kc8; have ⟨hScC9, hDrC9⟩ := stackClean_deriveAdlU64 (by rw [hSpC8]; omega) hc9
    have hDrC9' : c2.stackSp.toNat ≤ c9.stackSp.toNat + 8 := by rw [← hSpC8]; exact Nat.le_add_of_sub_le hDrC9
    clear hDrC9
    obtain ⟨_, c10, hc10, kc10⟩ := bind_ok_elim kc9; have hScC10 := stackClean_storeU64_acc hmLo (by have : MktOff.adlLong.toNat + 8 ≤ 416 := (by decide); omega) hc10
    have hSpC10 : c10.stackSp = c9.stackSp := by rw [storeU64_ok_pure hc10]; rfl
    obtain ⟨_, c11, hc11, kc11⟩ := bind_ok_elim kc10; have ⟨hScC11, hDrC11⟩ := stackClean_deriveAdlU64 (by rw [hSpC10]; omega) hc11
    have hDrC11' : c9.stackSp.toNat ≤ c11.stackSp.toNat + 8 := by rw [← hSpC10]; exact Nat.le_add_of_sub_le hDrC11
    clear hDrC11
    obtain ⟨_, c12, hc12, kc12⟩ := bind_ok_elim kc11; have hScC12 := stackClean_storeU64_acc hmLo (by have : MktOff.adlShort.toNat + 8 ≤ 416 := (by decide); omega) hc12
    have hSpC12 : c12.stackSp = c11.stackSp := by rw [storeU64_ok_pure hc12]; rfl
    obtain ⟨_, c13, hc13, kc13⟩ := bind_ok_elim kc12; have ⟨hScC13, hDrC13⟩ := stackClean_syncLegMargins hp1Lo hp1Hi hIdxL (by rw [hSpC12]; omega) hc13
    have hDrC13' : c11.stackSp.toNat ≤ c13.stackSp.toNat + 40 := by rw [← hSpC12]; exact Nat.le_add_of_sub_le hDrC13
    clear hDrC13
    obtain ⟨_, c14, hc14, kc14⟩ := bind_ok_elim kc13; have ⟨hScC14, hDrC14⟩ := stackClean_syncLegMargins hp2Lo hp2Hi hIdxS (by omega) hc14
    have hDrC14' := Nat.le_add_of_sub_le hDrC14; clear hDrC14
    obtain ⟨_, c15, hc15, kc15⟩ := bind_ok_elim kc14; have ⟨hScC15, hDrC15⟩ := stackClean_requirePortfolioIm (by omega) hc15
    have hDrC15' := Nat.le_add_of_sub_le hDrC15; clear hDrC15
    obtain ⟨_, c16, hc16, kc16⟩ := bind_ok_elim kc15; have ⟨hScC16, hDrC16⟩ := stackClean_requirePortfolioIm (by omega) hc16
    have hDrC16' := Nat.le_add_of_sub_le hDrC16; clear hDrC16
    exact hkLog c16 (((((((((((((((hScC2.trans hScC3).trans hScC4).trans hScC5).trans hScC6).trans hScC7).trans hScC8).trans hScC9).trans hScC10).trans hScC11).trans hScC12).trans hScC13).trans hScC14).trans hScC15).trans hScC16)) (by omega) kc16
  · replace k10 := ops12_ite_false hm0 k10
    by_cases hm1 : (mode == 1) = true
    · replace k10 := ops12_ite_true hm1 k10
      obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim k10; have ⟨_, hsa1⟩ := require_ok_elim ha1; subst a1
      obtain ⟨slotL, a2, ha2, ka2⟩ := bind_ok_elim ka1; rw [findLegLoop_ok_pure _ _ _ ha2] at ka2
      obtain ⟨slotS, a3, ha3, ka3⟩ := bind_ok_elim ka2; rw [findLegLoop_ok_pure _ _ _ ha3] at ka3
      obtain ⟨_, a4, ha4, ka4⟩ := bind_ok_elim ka3; have ⟨hSlots, hsa4⟩ := require_ok_elim ha4; subst a4
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hSlots
      have hIdxL := UInt64.lt_iff_toNat_lt.mp hSlots.1; have hIdxS := UInt64.lt_iff_toNat_lt.mp hSlots.2
      have ⟨hLpL, hLpLHi⟩ := legPtrAt_bounds fL slotL hp1Hi hIdxL
      have ⟨hLpS, hLpSHi⟩ := legPtrAt_bounds fS slotS hp2Hi hIdxS
      obtain ⟨_, a5, ha5, ka5⟩ := bind_ok_elim ka4; have ⟨_, hsa5⟩ := requireKeyEq_ok_pure ha5; subst a5
      obtain ⟨_, a6, ha6, ka6⟩ := bind_ok_elim ka5; have ⟨_, hsa6⟩ := requireKeyEq_ok_pure ha6; subst a6
      obtain ⟨_, a7, ha7, ka7⟩ := bind_ok_elim ka6; have ⟨_, hsa7⟩ := loadU8_ok_pure ha7; subst a7
      obtain ⟨_, a8, ha8, ka8⟩ := bind_ok_elim ka7; have ⟨_, hsa8⟩ := loadU8_ok_pure ha8; subst a8
      obtain ⟨_, a9, ha9, ka9⟩ := bind_ok_elim ka8; have ⟨_, hsa9⟩ := require_ok_elim ha9; subst a9
      obtain ⟨_, a10, ha10, ka10⟩ := bind_ok_elim ka9; have ⟨hScA10, hDrA10⟩ := stackClean_settleAndRefreshLeg hdLo hdHi hmLo hmHi hp1Lo hp1Hi hIdxL (by omega) ha10
      have hDrA10' := Nat.le_add_of_sub_le hDrA10; clear hDrA10
      obtain ⟨_, a11, ha11, ka11⟩ := bind_ok_elim ka10; have ⟨hScA11, hDrA11⟩ := stackClean_settleAndRefreshLeg hdLo hdHi hmLo hmHi hp2Lo hp2Hi hIdxS (by omega) ha11
      have hDrA11' := Nat.le_add_of_sub_le hDrA11; clear hDrA11
      obtain ⟨oiL, b1, hb1, kb1⟩ := bind_ok_elim ka11; have ⟨_, hsb1⟩ := loadU64_ok_pure hb1; subst b1
      obtain ⟨oiS, b2, hb2, kb2⟩ := bind_ok_elim kb1; have ⟨_, hsb2⟩ := loadU64_ok_pure hb2; subst b2
      obtain ⟨rLegL, b3, hb3, kb3⟩ := bind_ok_elim kb2; have ⟨_, hsb3⟩ := loadU64_ok_pure hb3; subst b3
      obtain ⟨rLegS, b4, hb4, kb4⟩ := bind_ok_elim kb3; have ⟨_, hsb4⟩ := loadU64_ok_pure hb4; subst b4
      obtain ⟨rMktL, b5, hb5, kb5⟩ := bind_ok_elim kb4; have ⟨_, hsb5⟩ := loadU64_ok_pure hb5; subst b5
      obtain ⟨rMktS, b6, hb6, kb6⟩ := bind_ok_elim kb5; have ⟨_, hsb6⟩ := loadU64_ok_pure hb6; subst b6
      obtain ⟨_, b7, hb7, kb7⟩ := bind_ok_elim kb6; have ⟨_, hsb7⟩ := require_ok_elim hb7; subst b7
      have hPre1 : StackClean s9 a11 := hScA10.trans hScA11
      have hSpA11 : s9.stackSp.toNat ≤ a11.stackSp.toNat + 128 := by omega
      clear k10 ka1 ka2 ka3 ka4 ka5 ka6 ka7 ka8 ka9 ka10 ka11 kb1 kb2 kb3 kb4 kb5 kb6 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9 ha10 ha11 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hDrA10' hDrA11'
      extract_lets +onlyGivenNames -underBinder kCL at kb7
      suffices hkCL : ∀ (capL : UInt64) st, StackClean s9 st → s9.stackSp.toNat ≤ st.stackSp.toNat + 136 → kCL capL st = .ok () s' →
          StackClean s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat by
        clear_value kCL
        split at kb7
        · obtain ⟨capL, x0, hx0, kx0⟩ := bind_ok_elim kb7; cases hx0
          exact hkCL _ a11 hPre1 (by omega) kx0
        · obtain ⟨q, x1, hx1, kx1⟩ := bind_ok_elim kb7; have ⟨hScx1, hDrx1⟩ := stackClean_mulDiv64Ceil (by omega) hx1
          have hDrx1' := Nat.le_add_of_sub_le hDrx1; clear hDrx1
          obtain ⟨capL, x2, hx2, kx2⟩ := bind_ok_elim kx1; cases hx2
          exact hkCL _ x1 (hPre1.trans hScx1) (by omega) kx2
      intro capL b8 hScB8 hDrB8 kb8; dsimp -zetaHave only [kCL] at kb8; clear kCL kb7
      extract_lets +onlyGivenNames -underBinder kCS at kb8
      suffices hkCS : ∀ (capS : UInt64) st, StackClean s9 st → s9.stackSp.toNat ≤ st.stackSp.toNat + 144 → kCS capS st = .ok () s' →
          StackClean s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat by
        clear_value kCS
        split at kb8
        · obtain ⟨capS, x0, hx0, kx0⟩ := bind_ok_elim kb8; cases hx0
          exact hkCS _ b8 hScB8 (by omega) kx0
        · obtain ⟨q, x1, hx1, kx1⟩ := bind_ok_elim kb8; have ⟨hScx1, hDrx1⟩ := stackClean_mulDiv64Ceil (by omega) hx1
          have hDrx1' := Nat.le_add_of_sub_le hDrx1; clear hDrx1
          obtain ⟨capS, x2, hx2, kx2⟩ := bind_ok_elim kx1; cases hx2
          exact hkCS _ x1 (hScB8.trans hScx1) (by omega) kx2
      intro capS b9 hScB9 hDrB9 kb9; dsimp -zetaHave only [kCS] at kb9; clear kCS kb8
      obtain ⟨_, b10, hb10, kb10⟩ := bind_ok_elim kb9; have ⟨_, hsb10⟩ := require_ok_elim hb10; subst b10
      obtain ⟨redL, b11, hb11, kb11⟩ := bind_ok_elim kb10; have ⟨hScB11, hDrB11⟩ := stackClean_proportionalRawRedU64 (by omega) hb11
      have hDrB11' := Nat.le_add_of_sub_le hDrB11; clear hDrB11
      obtain ⟨redS, b12, hb12, kb12⟩ := bind_ok_elim kb11; have ⟨hScB12, hDrB12⟩ := stackClean_proportionalRawRedU64 (by omega) hb12
      have hDrB12' := Nat.le_add_of_sub_le hDrB12; clear hDrB12
      obtain ⟨_, b13, hb13, kb13⟩ := bind_ok_elim kb12; have ⟨_, hsb13⟩ := require_ok_elim hb13; subst b13
      obtain ⟨_, b14, hb14, kb14⟩ := bind_ok_elim kb13; have ⟨_, hsb14⟩ := require_ok_elim hb14; subst b14
      obtain ⟨_, c1, hc1, kc1⟩ := bind_ok_elim kb14; have hScC1 := stackClean_storeU64_acc hmLo (by have : MktOff.oiLong.toNat + 8 ≤ 416 := (by decide); omega) hc1
      obtain ⟨_, c2, hc2, kc2⟩ := bind_ok_elim kc1; have hScC2 := stackClean_storeU64_acc hmLo (by have : MktOff.oiShort.toNat + 8 ≤ 416 := (by decide); omega) hc2
      obtain ⟨_, c3, hc3, kc3⟩ := bind_ok_elim kc2; have hScC3 := stackClean_storeU64_acc hmLo (by have : MktOff.rawBasisLong.toNat + 8 ≤ 416 := (by decide); omega) hc3
      obtain ⟨_, c4, hc4, kc4⟩ := bind_ok_elim kc3; have hScC4 := stackClean_storeU64_acc hmLo (by have : MktOff.rawBasisShort.toNat + 8 ≤ 416 := (by decide); omega) hc4
      have hSpC4 : c4.stackSp = b12.stackSp := by rw [storeU64_ok_pure hc4, storeU64_ok_pure hc3, storeU64_ok_pure hc2, storeU64_ok_pure hc1]; rfl
      obtain ⟨_, c5, hc5, kc5⟩ := bind_ok_elim kc4; have ⟨hScC5, hDrC5⟩ := stackClean_deriveAdlU64 (by rw [hSpC4]; omega) hc5
      have hDrC5' : b12.stackSp.toNat ≤ c5.stackSp.toNat + 8 := by rw [← hSpC4]; exact Nat.le_add_of_sub_le hDrC5
      clear hDrC5
      obtain ⟨_, c6, hc6, kc6⟩ := bind_ok_elim kc5; have hScC6 := stackClean_storeU64_acc hmLo (by have : MktOff.adlLong.toNat + 8 ≤ 416 := (by decide); omega) hc6
      have hSpC6 : c6.stackSp = c5.stackSp := by rw [storeU64_ok_pure hc6]; rfl
      obtain ⟨_, c7, hc7, kc7⟩ := bind_ok_elim kc6; have ⟨hScC7, hDrC7⟩ := stackClean_deriveAdlU64 (by rw [hSpC6]; omega) hc7
      have hDrC7' : c5.stackSp.toNat ≤ c7.stackSp.toNat + 8 := by rw [← hSpC6]; exact Nat.le_add_of_sub_le hDrC7
      clear hDrC7
      obtain ⟨_, c8, hc8, kc8⟩ := bind_ok_elim kc7; have hScC8 := stackClean_storeU64_acc hmLo (by have : MktOff.adlShort.toNat + 8 ≤ 416 := (by decide); omega) hc8
      obtain ⟨_, c9, hc9, kc9⟩ := bind_ok_elim kc8; have hScC9 := stackClean_storeU64_acc (by omega) (by have : LegOff.rawBasis.toNat + 8 ≤ 104 := (by decide); omega) hc9
      obtain ⟨_, c10, hc10, kc10⟩ := bind_ok_elim kc9; have hScC10 := stackClean_storeU64_acc (by omega) (by have : LegOff.rawBasis.toNat + 8 ≤ 104 := (by decide); omega) hc10
      have hSpC10 : c10.stackSp = c7.stackSp := by rw [storeU64_ok_pure hc10, storeU64_ok_pure hc9, storeU64_ok_pure hc8]; rfl
      have hScC10All : StackClean s9 c10 := (((((((((((hScB9.trans hScB11).trans hScB12).trans hScC1).trans hScC2).trans hScC3).trans hScC4).trans hScC5).trans hScC6).trans hScC7).trans hScC8).trans hScC9).trans hScC10
      have hDrC10 : s9.stackSp.toNat ≤ c10.stackSp.toNat + 176 := by rw [hSpC10]; omega
      clear kb9 kb10 kb11 kb12 kb13 kb14 kc1 kc2 kc3 kc4 kc5 kc6 kc7 kc8 kc9 hb10 hb11 hb12 hb13 hb14 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hDrB11' hDrB12' hDrC5' hDrC7'
      extract_lets +onlyGivenNames -underBinder kRl at kc10
      suffices hkRl : ∀ st, StackClean s9 st → s9.stackSp.toNat ≤ st.stackSp.toNat + 176 → kRl () st = .ok () s' →
          StackClean s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat by
        clear_value kRl
        split at kc10
        · obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim kc10; have hScx1 := stackClean_storeU8_acc (by omega) (by have : LegOff.side.toNat < 104 := (by decide); omega) hx1
          obtain ⟨_, x2, hx2, kx2⟩ := bind_ok_elim kx1; have hScx2 := stackClean_subU64At_acc hmLo (by have : MktOff.activeLegs.toNat + 8 ≤ 416 := (by decide); omega) hx2
          have hSpX2 : x2.stackSp = c10.stackSp := by rw [hSpSub hx2, storeU8_ok_pure hx1]; rfl
          exact hkRl x2 ((hScC10All.trans hScx1).trans hScx2) (by rw [hSpX2]; exact hDrC10) kx2
        · exact hkRl c10 hScC10All hDrC10 kc10
      intro c11 hScC11 hDrC11 kc11; dsimp -zetaHave only [kRl] at kc11; clear kRl kc10
      extract_lets +onlyGivenNames -underBinder kRs at kc11
      suffices hkRs : ∀ st, StackClean s9 st → s9.stackSp.toNat ≤ st.stackSp.toNat + 176 → kRs () st = .ok () s' →
          StackClean s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat by
        clear_value kRs
        split at kc11
        · obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim kc11; have hScx1 := stackClean_storeU8_acc (by omega) (by have : LegOff.side.toNat < 104 := (by decide); omega) hx1
          obtain ⟨_, x2, hx2, kx2⟩ := bind_ok_elim kx1; have hScx2 := stackClean_subU64At_acc hmLo (by have : MktOff.activeLegs.toNat + 8 ≤ 416 := (by decide); omega) hx2
          have hSpX2 : x2.stackSp = c11.stackSp := by rw [hSpSub hx2, storeU8_ok_pure hx1]; rfl
          exact hkRs x2 ((hScC11.trans hScx1).trans hScx2) (by rw [hSpX2]; exact hDrC11) kx2
        · exact hkRs c11 hScC11 hDrC11 kc11
      intro c12 hScC12 hDrC12 kc12; dsimp -zetaHave only [kRs] at kc12; clear kRs kc11
      obtain ⟨_, c13, hc13, kc13⟩ := bind_ok_elim kc12; have ⟨hScC13, hDrC13⟩ := stackClean_syncLegMargins hp1Lo hp1Hi hIdxL (by omega) hc13
      have hDrC13' := Nat.le_add_of_sub_le hDrC13; clear hDrC13
      obtain ⟨_, c14, hc14, kc14⟩ := bind_ok_elim kc13; have ⟨hScC14, hDrC14⟩ := stackClean_syncLegMargins hp2Lo hp2Hi hIdxS (by omega) hc14
      have hDrC14' := Nat.le_add_of_sub_le hDrC14; clear hDrC14
      obtain ⟨_, c15, hc15, kc15⟩ := bind_ok_elim kc14; have ⟨hScC15, hDrC15⟩ := stackClean_applyExecSpread hp2Lo hp2Hi hp1Lo hp1Hi (by omega) hc15
      have hDrC15' := Nat.le_add_of_sub_le hDrC15; clear hDrC15
      obtain ⟨markP, c16, hc16, kc16⟩ := bind_ok_elim kc15; have ⟨_, hsc16⟩ := loadU64_ok_pure hc16; subst c16
      have hSc15 : StackClean s9 c15 := ((hScC12.trans hScC13).trans hScC14).trans hScC15
      have hDr15 : s9.stackSp.toNat ≤ c15.stackSp.toNat + 272 := by omega
      clear kc12 kc13 kc14 kc15 hc13 hc14 hc15 hc16 hDrC13' hDrC14' hDrC15'
      extract_lets +onlyGivenNames -underBinder kEp at kc16
      suffices hkEp : ∀ st, StackClean s9 st → s9.stackSp.toNat ≤ st.stackSp.toNat + 472 → kEp () st = .ok () s' →
          StackClean s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat by
        clear_value kEp
        split at kc16
        · split at kc16
          · obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim kc16; have ⟨hScx1, hDrx1⟩ := stackClean_requirePortfolioIm (by omega) hx1
            have hDrx1' := Nat.le_add_of_sub_le hDrx1; clear hDrx1
            exact hkEp x1 (hSc15.trans hScx1) (by omega) kx1
          · obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim kc16; have ⟨hScx1, hDrx1⟩ := stackClean_requirePortfolioIm (by omega) hx1
            have hDrx1' := Nat.le_add_of_sub_le hDrx1; clear hDrx1
            exact hkEp x1 (hSc15.trans hScx1) (by omega) kx1
        · exact hkEp c15 hSc15 (by omega) kc16
      intro c17 hScC17 hDrC17 kc17; dsimp -zetaHave only [kEp] at kc17; clear kEp kc16
      obtain ⟨_, c18, hc18, kc18⟩ := bind_ok_elim kc17; have hScC18 := stackClean_freeLegIfEmpty hp1Lo hp1Hi hIdxL hc18
      obtain ⟨_, c19, hc19, kc19⟩ := bind_ok_elim kc18; have hScC19 := stackClean_freeLegIfEmpty hp2Lo hp2Hi hIdxS hc19
      have hSpC18 := (compiled_freeLegIfEmpty_rel hL.l1 hIdxL hc18).2
      have hSpC19 := (compiled_freeLegIfEmpty_rel hL.l2 hIdxS hc19).2
      exact hkLog c19 ((hScC17.trans hScC18).trans hScC19) (by rw [hSpC19, hSpC18]; omega) kc19
    · replace k10 := ops12_ite_false hm1 k10
      by_cases hm23 : (mode == 2 || mode == 3) = true
      · replace k10 := ops12_ite_true hm23 k10
        obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim k10; have ⟨_, hsa1⟩ := require_ok_elim ha1; subst a1
        extract_lets +onlyGivenNames -underBinder kFr at ka1
        suffices hkFr : kFr () s9 = .ok () s' → StackClean s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat by
          clear_value kFr
          split at ka1
          · obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim ka1; rw [checkOracleFresh_ok_pure hx1] at kx1
            exact hkFr kx1
          · exact hkFr ka1
        intro ka2; dsimp -zetaHave only [kFr] at ka2; clear kFr ka1
        obtain ⟨oiSide, a3, ha3, ka3⟩ := bind_ok_elim ka2; have ⟨_, hsa3⟩ := loadU64_ok_pure ha3; subst a3
        obtain ⟨rMktSide, a4, ha4, ka4⟩ := bind_ok_elim ka3; have ⟨_, hsa4⟩ := loadU64_ok_pure ha4; subst a4
        obtain ⟨_, a5, ha5, ka5⟩ := bind_ok_elim ka4; have ⟨_, hsa5⟩ := require_ok_elim ha5; subst a5
        obtain ⟨slotSell, a6, ha6, ka6⟩ := bind_ok_elim ka5; rw [findLegLoop_ok_pure _ _ _ ha6] at ka6
        obtain ⟨_, a7, ha7, ka7⟩ := bind_ok_elim ka6; have ⟨hIdxS0, hsa7⟩ := require_ok_elim ha7; subst a7
        have hIdxSell := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIdxS0)
        have ⟨hLpSell, hLpSellHi⟩ := legPtrAt_bounds fL slotSell hp1Hi hIdxSell
        obtain ⟨_, a8, ha8, ka8⟩ := bind_ok_elim ka7; have ⟨_, hsa8⟩ := requireKeyEq_ok_pure ha8; subst a8
        obtain ⟨_, a9, ha9, ka9⟩ := bind_ok_elim ka8; have ⟨_, hsa9⟩ := loadU8_ok_pure ha9; subst a9
        obtain ⟨_, a10, ha10, ka10⟩ := bind_ok_elim ka9; have ⟨_, hsa10⟩ := require_ok_elim ha10; subst a10
        obtain ⟨slotBuy, a11, ha11, ka11⟩ := bind_ok_elim ka10; have ⟨hScA11, hIdxBuy⟩ := stackClean_findOrAllocLegSlot hp2Lo hp2Hi ha11
        have ⟨hLpBuy, hLpBuyHi⟩ := legPtrAt_bounds fS slotBuy hp2Hi hIdxBuy
        have hSpA11 : a11.stackSp = s9.stackSp := (compiled_findOrAllocLegSlot_rel hL.l2 ha11).2.2
        obtain ⟨sBuy, a12, ha12, ka12⟩ := bind_ok_elim ka11; have ⟨_, hsa12⟩ := loadU8_ok_pure ha12; subst a12
        obtain ⟨_, a13, ha13, ka13⟩ := bind_ok_elim ka12; have ⟨_, hsa13⟩ := require_ok_elim ha13; subst a13
        obtain ⟨_, a14, ha14, ka14⟩ := bind_ok_elim ka13; have ⟨hScA14, hDrA14⟩ := stackClean_settleAndRefreshLeg hdLo hdHi hmLo hmHi hp1Lo hp1Hi hIdxSell (by rw [hSpA11]; omega) ha14
        have hDrA14' : s9.stackSp.toNat ≤ a14.stackSp.toNat + 64 := by rw [← hSpA11]; exact Nat.le_add_of_sub_le hDrA14
        clear hDrA14
        obtain ⟨_, a15, ha15, ka15⟩ := bind_ok_elim ka14; have ⟨hScA15, hDrA15⟩ := stackClean_settleAndRefreshLeg hdLo hdHi hmLo hmHi hp2Lo hp2Hi hIdxBuy (by omega) ha15
        have hDrA15' := Nat.le_add_of_sub_le hDrA15; clear hDrA15
        obtain ⟨rSell, b1, hb1, kb1⟩ := bind_ok_elim ka15; have ⟨_, hsb1⟩ := loadU64_ok_pure hb1; subst b1
        obtain ⟨_, b2, hb2, kb2⟩ := bind_ok_elim kb1; have ⟨_, hsb2⟩ := require_ok_elim hb2; subst b2
        have hPre23 : StackClean s9 a15 := (hScA11.trans hScA14).trans hScA15
        have hSpA15 : s9.stackSp.toNat ≤ a15.stackSp.toNat + 128 := by omega
        clear k10 ka2 ka3 ka4 ka5 ka6 ka7 ka8 ka9 ka10 ka11 ka12 ka13 ka14 ka15 kb1 ha1 ha3 ha4 ha5 ha6 ha7 ha8 ha9 ha10 ha11 ha12 ha13 ha14 ha15 hb1 hb2 hDrA14' hDrA15'
        extract_lets +onlyGivenNames -underBinder kCS at kb2
        suffices hkCS : ∀ (capSell : UInt64) st, StackClean s9 st → s9.stackSp.toNat ≤ st.stackSp.toNat + 136 → kCS capSell st = .ok () s' →
            StackClean s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat by
          clear_value kCS
          split at kb2
          · obtain ⟨capSell, x0, hx0, kx0⟩ := bind_ok_elim kb2; cases hx0
            exact hkCS _ a15 hPre23 (by omega) kx0
          · obtain ⟨q, x1, hx1, kx1⟩ := bind_ok_elim kb2; have ⟨hScx1, hDrx1⟩ := stackClean_mulDiv64Ceil (by omega) hx1
            have hDrx1' := Nat.le_add_of_sub_le hDrx1; clear hDrx1
            obtain ⟨capSell, x2, hx2, kx2⟩ := bind_ok_elim kx1; cases hx2
            exact hkCS _ x1 (hPre23.trans hScx1) (by omega) kx2
        intro capSell b3 hScB3 hDrB3 kb3; dsimp -zetaHave only [kCS] at kb3; clear kCS kb2
        obtain ⟨_, b4, hb4, kb4⟩ := bind_ok_elim kb3; have ⟨_, hsb4⟩ := require_ok_elim hb4; subst b4
        obtain ⟨rawXfer, b5, hb5, kb5⟩ := bind_ok_elim kb4; have ⟨hScB5, hDrB5⟩ := stackClean_proportionalRawRedU64 (by omega) hb5
        have hDrB5' := Nat.le_add_of_sub_le hDrB5; clear hDrB5
        obtain ⟨_, b6, hb6, kb6⟩ := bind_ok_elim kb5; have ⟨_, hsb6⟩ := require_ok_elim hb6; subst b6
        obtain ⟨_, c1, hc1, kc1⟩ := bind_ok_elim kb6; have hScC1 := stackClean_storeU64_acc (by omega) (by have : LegOff.rawBasis.toNat + 8 ≤ 104 := (by decide); omega) hc1
        have hSpC1 : c1.stackSp = b5.stackSp := by rw [storeU64_ok_pure hc1]; rfl
        have hScC1All : StackClean s9 c1 := (hScB3.trans hScB5).trans hScC1
        have hDrC1 : s9.stackSp.toNat ≤ c1.stackSp.toNat + 144 := by rw [hSpC1]; omega
        clear kb3 kb4 kb5 kb6 hb4 hb5 hb6 hc1 hDrB5'
        extract_lets +onlyGivenNames -underBinder kRs at kc1
        suffices hkRs : ∀ st, StackClean s9 st → s9.stackSp.toNat ≤ st.stackSp.toNat + 144 → kRs () st = .ok () s' →
            StackClean s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat by
          clear_value kRs
          split at kc1
          · obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim kc1; have hScx1 := stackClean_storeU8_acc (by omega) (by have : LegOff.side.toNat < 104 := (by decide); omega) hx1
            obtain ⟨_, x2, hx2, kx2⟩ := bind_ok_elim kx1; have hScx2 := stackClean_subU64At_acc hmLo (by have : MktOff.activeLegs.toNat + 8 ≤ 416 := (by decide); omega) hx2
            have hSpX2 : x2.stackSp = c1.stackSp := by rw [hSpSub hx2, storeU8_ok_pure hx1]; rfl
            exact hkRs x2 ((hScC1All.trans hScx1).trans hScx2) (by rw [hSpX2]; exact hDrC1) kx2
          · exact hkRs c1 hScC1All hDrC1 kc1
        intro c2 hScC2 hDrC2 kc2; dsimp -zetaHave only [kRs] at kc2; clear kRs kc1
        obtain ⟨_, c3, hc3, kc3⟩ := bind_ok_elim kc2; have ⟨hScC3, hDrC3⟩ := stackClean_syncLegMargins hp1Lo hp1Hi hIdxSell (by omega) hc3
        have hDrC3' := Nat.le_add_of_sub_le hDrC3; clear hDrC3
        extract_lets +onlyGivenNames -underBinder kSp at kc3
        suffices hkSp : ∀ st, StackClean s9 st → s9.stackSp.toNat ≤ st.stackSp.toNat + 200 → kSp () st = .ok () s' →
            StackClean s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat by
          clear_value kSp
          split at kc3
          · obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim kc3; have ⟨hScx1, hDrx1⟩ := stackClean_applyExecSpread hp2Lo hp2Hi hp1Lo hp1Hi (by omega) hx1
            have hDrx1' := Nat.le_add_of_sub_le hDrx1; clear hDrx1
            exact hkSp x1 ((hScC2.trans hScC3).trans hScx1) (by omega) kx1
          · obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim kc3; have ⟨hScx1, hDrx1⟩ := stackClean_applyExecSpread hp1Lo hp1Hi hp2Lo hp2Hi (by omega) hx1
            have hDrx1' := Nat.le_add_of_sub_le hDrx1; clear hDrx1
            exact hkSp x1 ((hScC2.trans hScC3).trans hScx1) (by omega) kx1
        intro c4 hScC4 hDrC4 kc4; dsimp -zetaHave only [kSp] at kc4; clear kSp kc3 kc2 hc3 hDrC3'
        obtain ⟨markP, c5, hc5, kc5⟩ := bind_ok_elim kc4; have ⟨_, hsc5⟩ := loadU64_ok_pure hc5; subst c5
        obtain ⟨_, c6, hc6, kc6⟩ := bind_ok_elim kc5; have ⟨_, hsc6⟩ := loadU64_ok_pure hc6; subst c6
        obtain ⟨fee, c7, hc7, kc7⟩ := bind_ok_elim kc6; have ⟨hScC7, hDrC7⟩ := stackClean_computeMarginReq (by omega) hc7
        have hDrC7' := Nat.le_add_of_sub_le hDrC7; clear hDrC7
        have hSc7 : StackClean s9 c7 := hScC4.trans hScC7
        have hDr7 : s9.stackSp.toNat ≤ c7.stackSp.toNat + 216 := by omega
        clear kc4 kc5 kc6 hc5 hc6 hc7 hDrC7'
        extract_lets +onlyGivenNames -underBinder kF at kc7
        suffices hkF : ∀ st, StackClean s9 st → s9.stackSp.toNat ≤ st.stackSp.toNat + 248 → kF () st = .ok () s' →
            StackClean s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat by
          clear_value kF
          split at kc7
          · obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim kc7; have ⟨_, hsx1⟩ := loadU64_ok_pure hx1; subst x1
            obtain ⟨_, x2, hx2, kx2⟩ := bind_ok_elim kx1; have ⟨_, hsx2⟩ := require_ok_elim hx2; subst x2
            obtain ⟨_, x3, hx3, kx3⟩ := bind_ok_elim kx2; have hScx3 := stackClean_storeU64_acc hp2Lo (by have : PflOff.capital.toNat + 8 ≤ 976 := (by decide); omega) hx3
            have hSpX3 : x3.stackSp = c7.stackSp := by rw [storeU64_ok_pure hx3]; rfl
            obtain ⟨_, x4, hx4, kx4⟩ := bind_ok_elim kx3; have ⟨hScx4, hDrx4⟩ := stackClean_creditTradeFee hdLo hdHi hmLo hmHi (by rw [hSpX3]; omega) hx4
            have hDrx4' : c7.stackSp.toNat ≤ x4.stackSp.toNat + 8 := by rw [← hSpX3]; exact Nat.le_add_of_sub_le hDrx4
            clear hDrx4
            obtain ⟨_, x5, hx5, kx5⟩ := bind_ok_elim kx4; have ⟨hScx5, hDrx5⟩ := stackClean_updatePremiumEwma hmLo hmHi (by omega) hx5
            have hDrx5' := Nat.le_add_of_sub_le hDrx5; clear hDrx5
            exact hkF x5 (((hSc7.trans hScx3).trans hScx4).trans hScx5) (by omega) kx5
          · exact hkF c7 hSc7 (by omega) kc7
        intro c8 hScC8 hDrC8 kc8; dsimp -zetaHave only [kF] at kc8; clear kF kc7
        extract_lets +onlyGivenNames -underBinder kSb at kc8
        suffices hkSb : ∀ st, StackClean s9 st → s9.stackSp.toNat ≤ st.stackSp.toNat + 248 → kSb () st = .ok () s' →
            StackClean s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat by
          clear_value kSb
          split at kc8
          · obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim kc8; have hScx1 := stackClean_storeU8_acc (by omega) (by have : LegOff.side.toNat < 104 := (by decide); omega) hx1
            obtain ⟨_, x2, hx2, kx2⟩ := bind_ok_elim kx1; have ⟨_, hsx2⟩ := loadU64_ok_pure hx2; subst x2
            obtain ⟨_, x3, hx3, kx3⟩ := bind_ok_elim kx2; have hScx3 := stackClean_storeU64_acc (by omega) (by have : LegOff.entryK.toNat + 8 ≤ 104 := (by decide); omega) hx3
            obtain ⟨_, x4, hx4, kx4⟩ := bind_ok_elim kx3; have hScx4 := stackClean_addU64At_acc hmLo (by have : MktOff.activeLegs.toNat + 8 ≤ 416 := (by decide); omega) hx4
            have hSpX4 : x4.stackSp = c8.stackSp := by rw [hSpAdd hx4, storeU64_ok_pure hx3, storeU8_ok_pure hx1]; rfl
            exact hkSb x4 (((hScC8.trans hScx1).trans hScx3).trans hScx4) (by rw [hSpX4]; exact hDrC8) kx4
          · exact hkSb c8 hScC8 hDrC8 kc8
        intro c9 hScC9 hDrC9 kc9; dsimp -zetaHave only [kSb] at kc9; clear kSb kc8
        obtain ⟨_, c10, hc10, kc10⟩ := bind_ok_elim kc9; have hScC10 := stackClean_addU64At_acc (by omega) (by have : LegOff.rawBasis.toNat + 8 ≤ 104 := (by decide); omega) hc10
        have hSpC10 := hSpAdd hc10
        obtain ⟨_, c11, hc11, kc11⟩ := bind_ok_elim kc10; have ⟨hScC11, hDrC11⟩ := stackClean_syncLegMargins hp2Lo hp2Hi hIdxBuy (by rw [hSpC10]; omega) hc11
        have hDrC11' : c9.stackSp.toNat ≤ c11.stackSp.toNat + 40 := by rw [← hSpC10]; exact Nat.le_add_of_sub_le hDrC11
        clear hDrC11
        obtain ⟨_, c12, hc12, kc12⟩ := bind_ok_elim kc11; have ⟨hScC12, hDrC12⟩ := stackClean_requirePortfolioIm (by omega) hc12
        have hDrC12' := Nat.le_add_of_sub_le hDrC12; clear hDrC12
        have hSc12 : StackClean s9 c12 := ((hScC9.trans hScC10).trans hScC11).trans hScC12
        have hDr12 : s9.stackSp.toNat ≤ c12.stackSp.toNat + 488 := by omega
        clear kc9 kc10 kc11 hc10 hc11 hc12 hDrC11' hDrC12'
        extract_lets +onlyGivenNames -underBinder kEp at kc12
        suffices hkEp : ∀ st, StackClean s9 st → s9.stackSp.toNat ≤ st.stackSp.toNat + 688 → kEp () st = .ok () s' →
            StackClean s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat by
          clear_value kEp
          split at kc12
          · dsimp only at kc12
            split at kc12
            · obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim kc12; have ⟨hScx1, hDrx1⟩ := stackClean_requirePortfolioIm (by omega) hx1
              have hDrx1' := Nat.le_add_of_sub_le hDrx1; clear hDrx1
              exact hkEp x1 (hSc12.trans hScx1) (by omega) kx1
            · exact hkEp c12 hSc12 (by omega) kc12
          · exact hkEp c12 hSc12 (by omega) kc12
        intro c13 hScC13 hDrC13 kc13; dsimp -zetaHave only [kEp] at kc13; clear kEp kc12
        obtain ⟨_, c14, hc14, kc14⟩ := bind_ok_elim kc13; have hScC14 := stackClean_freeLegIfEmpty hp1Lo hp1Hi hIdxSell hc14
        have hSpC14 := (compiled_freeLegIfEmpty_rel hL.l1 hIdxSell hc14).2
        exact hkLog c14 (hScC13.trans hScC14) (by rw [hSpC14]; omega) kc14
      · replace k10 := ops12_ite_false hm23 k10
        obtain ⟨_, _, hf, _⟩ := bind_ok_elim k10; cases hf

set_option maxRecDepth 2048 in
private theorem stackClean_tradeNettedCore {d m fB fS argsPtr : Ptr} {s s' : SvmState}
    (hL : ValidLayout2 d m fB fS) (hSpLo : 3072 ≤ s.stackSp.toNat)
    (h : Program.tradeNettedCore d m fB fS argsPtr s = .ok () s') :
    StackClean s s' ∧ s.stackSp.toNat - 2400 ≤ s'.stackSp.toNat := by
  have hLSwap : ValidLayout2 d m fS fB := hL.swap
  unfold Program.tradeNettedCore at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU8_ok_pure h2; subst s2
  obtain ⟨qty, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, hs3⟩ := loadU64_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, hs4⟩ := loadU64_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, hs5⟩ := loadU64_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨_, hs6⟩ := require_ok_elim h6; subst s6
  obtain ⟨mid, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨_, hs7⟩ := loadU64_ok_pure h7; subst s7
  obtain ⟨cB, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨hSc8, hDr8⟩ := stackClean_legCloseCapU64 (by omega) h8
  obtain ⟨cS, s9, h9, k9⟩ := bind_ok_elim k8; have ⟨hSc9, hDr9⟩ := stackClean_legCloseCapU64 (by omega) h9
  obtain ⟨subArgs, s10, h10, k10⟩ := bind_ok_elim k9
  unfold stackAlloc rawStackAlloc at h10; dsimp only at h10; cases h10
  have hAl40 : (((40 : UInt64) + 7) &&& (18446744073709551608 : UInt64)).toNat = 40 := by decide
  have hSub40 := u64_sub_toNat_noWrap' s9.stackSp ((40 + 7) &&& (18446744073709551608 : UInt64)) (by rw [hAl40]; omega)
  let sa := s9.stackSp - ((40 + 7) &&& (18446744073709551608 : UInt64))
  have hsaN : sa.toNat = s9.stackSp.toNat - 40 := by dsimp only [sa]; rw [hSub40, hAl40]
  have hSpLt := s9.stackSp.toNat_lt
  have hWrSa64 : ∀ (st : SvmState) (off v : UInt64), off.toNat + 8 ≤ 40 → st.stackSp.toNat ≤ s9.stackSp.toNat →
      ∀ a, s9.stackSp.toNat ≤ a.toNat → (st.writeU64 (sa + off) v).mem a = st.mem a := fun st off v ho _ a ha => by
    have := u64_add_toNat_noWrap sa off (by omega)
    exact mem_writeU64_outside_pure st (sa + off) a v (by omega) (fun ⟨_, h2⟩ => by omega)
  have hWrSa8 : ∀ (st : SvmState) (off : UInt64) (v : UInt8), off.toNat < 40 →
      ∀ a, s9.stackSp.toNat ≤ a.toNat → (st.writeU8 (sa + off) v).mem a = st.mem a := fun st off v ho a ha => by
    have := u64_add_toNat_noWrap sa off (by omega)
    exact mem_writeU8_other st (sa + off) a v (fun heq => by rw [heq] at ha; omega)
  obtain ⟨_, s11, h11, k11⟩ := bind_ok_elim k10; have hs11 := storeU64_ok_pure h11
  obtain ⟨_, s12, h12, k12⟩ := bind_ok_elim k11; have hs12 := storeU64_ok_pure h12
  obtain ⟨_, s13, h13, k13⟩ := bind_ok_elim k12; have hs13 := storeU64_ok_pure h13
  have hSc13 : StackClean s9 s13 := by
    refine ⟨by rw [hs13, hs12, hs11]; change sa.toNat ≤ s9.stackSp.toNat; omega, fun a hlo _ => ?_⟩
    rw [hs13, hWrSa64 _ 32 _ (by decide) (by rw [hs12, hs11]; change sa.toNat ≤ s9.stackSp.toNat; omega) a hlo,
        hs12, hWrSa64 _ 24 _ (by decide) (by rw [hs11]; change sa.toNat ≤ s9.stackSp.toNat; omega) a hlo,
        hs11, hWrSa64 _ 0  _ (by decide) (by change sa.toNat ≤ s9.stackSp.toNat; omega) a hlo]
  have hSp13 : s13.stackSp.toNat = s9.stackSp.toNat - 40 := by rw [hs13, hs12, hs11]; exact hsaN
  have hStep3Body : ∀ (rem2 : UInt64) (s15 : SvmState), StackClean s9 s15 → s9.stackSp.toNat - 1592 ≤ s15.stackSp.toNat →
      (do
        storeU64 sa 8 0
        storeU64 sa 16 rem2
        Program.tradeCore d m fB fS sa) s15 = .ok () s' →
      StackClean s s' ∧ s.stackSp.toNat - 2400 ≤ s'.stackSp.toNat := fun rem2 s15 hSc15 hDr15 k15 => by
    obtain ⟨_, y1, hy1, ky1⟩ := bind_ok_elim k15; have hsy1 := storeU64_ok_pure hy1
    obtain ⟨_, y2, hy2, ky2⟩ := bind_ok_elim ky1; have hsy2 := storeU64_ok_pure hy2
    have hScY2 : StackClean s9 y2 := by
      refine ⟨by rw [hsy2, hsy1]; exact hSc15.spLe, fun a hlo hhi => ?_⟩
      rw [hsy2, hWrSa64 _ 16 _ (by decide) (by rw [hsy1]; exact hSc15.spLe) a hlo,
          hsy1, hWrSa64 _ 8  _ (by decide) hSc15.spLe a hlo]
      exact hSc15.mem a hlo hhi
    have hSpY2 : y2.stackSp.toNat = s15.stackSp.toNat := by rw [hsy2, hsy1]; rfl
    have ⟨hScTc, hDrTc⟩ := stackClean_tradeCore hL (by omega) ky2
    have hSpFin : s.stackSp.toNat - 2400 ≤ s'.stackSp.toNat := by
      have h0 : s.stackSp.toNat - 16 ≤ s9.stackSp.toNat := by
        have := Nat.sub_le_sub_right hDr8 8; rw [Nat.sub_sub] at this; exact Nat.le_trans this hDr9
      have h1 : s.stackSp.toNat - 2400 ≤ s9.stackSp.toNat - 2360 := by
        have := Nat.sub_le_sub_right h0 2360; rw [Nat.sub_sub] at this
        exact Nat.le_trans (Nat.sub_le_sub_left (by decide : 16 + 2360 ≤ 2400) _) this
      have h2 : s9.stackSp.toNat - 2360 ≤ s15.stackSp.toNat - 768 := by
        have := Nat.sub_le_sub_right hDr15 768; rw [Nat.sub_sub] at this; exact this
      rw [hSpY2] at hDrTc
      exact Nat.le_trans h1 (Nat.le_trans h2 hDrTc)
    exact ⟨((hSc8.trans hSc9).trans hScY2).trans hScTc, hSpFin⟩
  have hStep3 : ∀ (rem2 : UInt64) (s15 : SvmState), StackClean s9 s15 → s9.stackSp.toNat - 1592 ≤ s15.stackSp.toNat →
      (if rem2 > 0 then do
        storeU64 sa 8 0
        storeU64 sa 16 rem2
        Program.tradeCore d m fB fS sa
      else pure ()) s15 = .ok () s' →
      StackClean s s' ∧ s.stackSp.toNat - 2400 ≤ s'.stackSp.toNat := fun rem2 s15 hSc15 hDr15 k15 => by
    split at k15
    · exact hStep3Body rem2 s15 hSc15 hDr15 k15
    · cases k15
      have hSpFin : s.stackSp.toNat - 2400 ≤ s'.stackSp.toNat := by
        have h0 : s.stackSp.toNat - 16 ≤ s9.stackSp.toNat := by
          have := Nat.sub_le_sub_right hDr8 8; rw [Nat.sub_sub] at this; exact Nat.le_trans this hDr9
        have h1 : s.stackSp.toNat - 2400 ≤ s9.stackSp.toNat - 1592 := by
          have := Nat.sub_le_sub_right h0 1592; rw [Nat.sub_sub] at this
          exact Nat.le_trans (Nat.sub_le_sub_left (by decide : 16 + 1592 ≤ 2400) _) this
        exact Nat.le_trans h1 hDr15
      exact ⟨(hSc8.trans hSc9).trans hSc15, hSpFin⟩
  let minCS := if cB < cS then cB else cS
  let cBoth := if qty < minCS then qty else minCS
  let rem1 := qty - cBoth
  have hStep2 : ∀ (s14 : SvmState), StackClean s9 s14 → s9.stackSp.toNat - 808 ≤ s14.stackSp.toNat →
      (do
        let mut rem2 := rem1
        if rem1 > 0 then
          let remS ← Program.legCloseCapU64 m fS mid SIDE_LONG
          let remB ← Program.legCloseCapU64 m fB mid SIDE_SHORT
          if remS > 0 then
            let cHo := if rem1 < remS then rem1 else remS
            storeU64 sa 8 2
            storeU64 sa 16 cHo
            Program.tradeCore d m fS fB sa
            rem2 := rem1 - cHo
          else if remB > 0 then
            let cHo := if rem1 < remB then rem1 else remB
            storeU64 sa 8 3
            storeU64 sa 16 cHo
            Program.tradeCore d m fB fS sa
            rem2 := rem1 - cHo
        if rem2 > 0 then
          storeU64 sa 8 0
          storeU64 sa 16 rem2
          Program.tradeCore d m fB fS sa) s14 = .ok () s' →
      StackClean s s' ∧ s.stackSp.toNat - 2400 ≤ s'.stackSp.toNat := fun s14 hSc14 hDr14 k14 => by
    dsimp only at k14
    by_cases hr1 : rem1 > 0
    · replace k14 := ops12_ite_true hr1 k14
      obtain ⟨remS, x1, hx1, kx1⟩ := bind_ok_elim k14; have ⟨hScx1, hDrx1⟩ := stackClean_legCloseCapU64 (by omega) hx1
      obtain ⟨remB, x2, hx2, kx2⟩ := bind_ok_elim kx1; have ⟨hScx2, hDrx2⟩ := stackClean_legCloseCapU64 (by omega) hx2
      split at kx2
      · obtain ⟨_, y1, hy1, ky1⟩ := bind_ok_elim kx2; have hsy1 := storeU64_ok_pure hy1
        obtain ⟨_, y2, hy2, ky2⟩ := bind_ok_elim ky1; have hsy2 := storeU64_ok_pure hy2
        obtain ⟨_, y3, hy3, ky3⟩ := bind_ok_elim ky2
        have hScY2 : StackClean s9 y2 := by
          have hBase := (hSc14.trans hScx1).trans hScx2
          refine ⟨by rw [hsy2, hsy1]; exact hBase.spLe, fun a hlo hhi => ?_⟩
          rw [hsy2, hWrSa64 _ 16 _ (by decide) (by rw [hsy1]; exact hBase.spLe) a hlo,
              hsy1, hWrSa64 _ 8  _ (by decide) hBase.spLe a hlo]
          exact hBase.mem a hlo hhi
        have hSpY2 : y2.stackSp.toNat = x2.stackSp.toNat := by rw [hsy2, hsy1]; rfl
        have ⟨hScTc, hDrTc⟩ := stackClean_tradeCore hLSwap (by omega) hy3
        exact hStep3 _ y3 (hScY2.trans hScTc) (by clear h k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 kx1 kx2 ky1 ky2 ky3; omega) ky3
      · split at kx2
        · obtain ⟨_, y1, hy1, ky1⟩ := bind_ok_elim kx2; have hsy1 := storeU64_ok_pure hy1
          obtain ⟨_, y2, hy2, ky2⟩ := bind_ok_elim ky1; have hsy2 := storeU64_ok_pure hy2
          obtain ⟨_, y3, hy3, ky3⟩ := bind_ok_elim ky2
          have hScY2 : StackClean s9 y2 := by
            have hBase := (hSc14.trans hScx1).trans hScx2
            refine ⟨by rw [hsy2, hsy1]; exact hBase.spLe, fun a hlo hhi => ?_⟩
            rw [hsy2, hWrSa64 _ 16 _ (by decide) (by rw [hsy1]; exact hBase.spLe) a hlo,
                hsy1, hWrSa64 _ 8  _ (by decide) hBase.spLe a hlo]
            exact hBase.mem a hlo hhi
          have hSpY2 : y2.stackSp.toNat = x2.stackSp.toNat := by rw [hsy2, hsy1]; rfl
          have ⟨hScTc, hDrTc⟩ := stackClean_tradeCore hL (by omega) hy3
          exact hStep3 _ y3 (hScY2.trans hScTc) (by clear h k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 kx1 kx2 ky1 ky2 ky3; omega) ky3
        · exact hStep3Body rem1 x2 ((hSc14.trans hScx1).trans hScx2) (by clear h k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 kx1 kx2; omega) kx2
    · replace k14 := ops12_ite_false hr1 k14
      exact hStep3 rem1 s14 hSc14 (by clear h k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14; omega) k14
  dsimp only at k13
  by_cases hcB : cBoth > 0
  · dsimp only [cBoth, minCS] at hcB
    replace k13 := ops12_ite_true hcB k13
    obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim k13; have hsx1 := storeU64_ok_pure hx1
    obtain ⟨_, x2, hx2, kx2⟩ := bind_ok_elim kx1; have hsx2 := storeU8_ok_pure hx2
    obtain ⟨_, x3, hx3, kx3⟩ := bind_ok_elim kx2; have hsx3 := storeU64_ok_pure hx3
    obtain ⟨_, s14, h14, k14⟩ := bind_ok_elim kx3
    have hScX3 : StackClean s9 x3 := by
      have hSpX1 : x1.stackSp = s13.stackSp := by rw [hsx1]; rfl
      have hSpX2 : x2.stackSp = s13.stackSp := by rw [hsx2]; exact hSpX1
      have hSpX3' : x3.stackSp = s13.stackSp := by rw [hsx3]; exact hSpX2
      refine ⟨by rw [hSpX3']; omega, fun a hlo hhi => ?_⟩
      rw [hsx3, hWrSa64 _ 16 _ (by decide) (by rw [hSpX2]; omega) a hlo,
          hsx2, hWrSa8  _ 9  _ (by decide) a hlo,
          hsx1, hWrSa64 _ 8  _ (by decide) (by omega) a hlo]
      exact hSc13.mem a hlo hhi
    have hSpX3 : x3.stackSp.toNat = s9.stackSp.toNat - 40 := by
      have e1 : x3.stackSp = s13.stackSp := by rw [hsx3, hsx2, hsx1]; rfl
      rw [e1]; exact hSp13
    have ⟨hScTc, hDrTc⟩ := stackClean_tradeCore hLSwap (by omega) h14
    exact hStep2 s14 (hScX3.trans hScTc) (by clear h k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 kx1 kx2 kx3 k14; omega) k14
  · dsimp only [cBoth, minCS] at hcB
    replace k13 := ops12_ite_false hcB k13
    exact hStep2 s13 hSc13 (by clear h k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13; omega) k13

private theorem kernelRel2_swapPfl {d m p1 p2 : Ptr} {s s' : SvmState}
    (h : KernelRel2 d m p2 p1 s s') : KernelRel2 d m p1 p2 s s' :=
  ⟨fun a hLo hD hM hP1 hP2 => h.memOutside a hLo hD hM hP2 hP1,
   h.dexMeta, h.mktMeta, h.pfl2Meta, h.pfl1Meta, h.fiveEq,
   by have := h.capSync; omega, h.insSync, h.resSync, h.rewSync, h.stackLe, h.cpiEq, h.mktInsPres⟩

set_option maxRecDepth 2048 in
/-- `settleMatcherOffersLoop` preserves `MultiMktRel d takerData lpData mkts` across all `k` legs! -/
private theorem settleMatcherOffersLoop_rel
    {d takerData lpData ctxBuf ixPtr mktArr mcData k argsBuf : Ptr} {mkts : List AccountView}
    (hLenMkts : mkts.length = k.toNat)
    (hkLe : k.toNat ≤ MAX_LEGS.toNat)
    (hNodup : mkts.Nodup)
    (hValidAll : ∀ m ∈ mkts, ValidLayout2 d (AccountView.dataPtr m) takerData lpData)
    (hPairDisj : ∀ x ∈ mkts, ∀ y ∈ mkts, x ≠ y →
      spansDisjoint (AccountView.dataPtr x) MktOff.size (AccountView.dataPtr y) MktOff.size)
    (hArgsHi : argsBuf.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hArgsDisjCtx : argsBuf.toNat + 40 ≤ ctxBuf.toNat)
    (hCtxDisjMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ ACC_MEM_LO.toNat) :
    ∀ (rem : Nat) (i : UInt64) (s s' : SvmState),
      MAX_LEGS.toNat - i.toNat = rem →
      3072 + rem * 2400 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ argsBuf.toNat →
      s.readU64 (ctxBuf + 0)  = ixPtr →
      s.readU64 (ctxBuf + 8)  = mktArr →
      s.readU64 (ctxBuf + 16) = mcData →
      s.readU64 (ctxBuf + 24) = k →
      s.readU64 (ctxBuf + 32) = argsBuf →
      (∀ l : Nat, (hl : l < k.toNat) → s.readU64 (mktArr + UInt64.ofNat l * 8) = mkts[l]'(by omega)) →
      (∀ m ∈ mkts, (s.readU64 (AccountView.dataPtr m + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat) →
      Program.settleMatcherOffersLoop d takerData lpData ctxBuf i s = .ok () s' →
      MultiMktRel d takerData lpData mkts s s' := by
  intro rem; induction rem with
  | zero =>
    intro i s s' hrem _ _ _ _ _ _ _ _ _ hcall
    rw [Program.settleMatcherOffersLoop] at hcall
    have hge : ¬ (i < MAX_LEGS) := fun hlt => by have := UInt64.lt_iff_toNat_lt.mp hlt; omega
    simp only [hge, ↓reduceDIte] at hcall; cases hcall
    exact MultiMktRel.refl d takerData lpData mkts s
  | succ r ih =>
    intro i s s' hrem hSpLo hSpLeArgs hc0 hc8 hc16 hc24 hc32 hArrEq hRewBps hcall
    rw [Program.settleMatcherOffersLoop] at hcall
    have hM8 : MAX_LEGS.toNat = 8 := rfl
    have hltMax : i < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr (by omega)
    simp only [hltMax, ↓reduceDIte] at hcall
    obtain ⟨k', a1, ha1, ka1⟩ := bind_ok_elim hcall; have ⟨hk', hsa1⟩ := loadU64_ok_pure ha1; subst a1
    have hkEq : k' = k := by rw [hk', hc24]
    rw [hkEq] at ka1
    by_cases hik : i < k
    · replace ka1 := ops12_ite_true hik ka1
      have hikN : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hik
      obtain ⟨ix0, a2, ha2, ka2⟩ := bind_ok_elim ka1; have ⟨hix0, hsa2⟩ := loadU64_ok_pure ha2; subst a2
      obtain ⟨ma0, a3, ha3, ka3⟩ := bind_ok_elim ka2; have ⟨hma0, hsa3⟩ := loadU64_ok_pure ha3; subst a3
      obtain ⟨mc0, a4, ha4, ka4⟩ := bind_ok_elim ka3; have ⟨hmc0, hsa4⟩ := loadU64_ok_pure ha4; subst a4
      obtain ⟨ab0, a5, ha5, ka5⟩ := bind_ok_elim ka4; have ⟨hab0, hsa5⟩ := loadU64_ok_pure ha5; subst a5
      have hIxEq : ix0 = ixPtr := (by rw [hix0, hc0]); subst ix0
      have hMaEq : ma0 = mktArr := (by rw [hma0, hc8]); subst ma0
      have hMcEq : mc0 = mcData := (by rw [hmc0, hc16]); subst mc0
      have hAbEq : ab0 = argsBuf := (by rw [hab0, hc32]); subst ab0
      obtain ⟨mkt, a6, ha6, ka6⟩ := bind_ok_elim ka5; have ⟨hmkt, hsa6⟩ := loadU64_ok_pure ha6; subst a6
      have hMktEq : mkt = mkts[i.toNat]'(by omega) := by
        rw [hc8] at hmkt
        have hEq := hArrEq i.toNat hikN
        rw [UInt64.ofNat_toNat] at hEq
        exact hmkt.trans hEq
      have hMktIn : mkt ∈ mkts := by rw [hMktEq]; exact List.getElem_mem ..
      obtain ⟨mode, a7, ha7, ka7⟩ := bind_ok_elim ka6; have ⟨_, hsa7⟩ := loadU8_ok_pure ha7; subst a7
      obtain ⟨tL, a8, ha8, ka8⟩ := bind_ok_elim ka7; have ⟨_, hsa8⟩ := loadU8_ok_pure ha8; subst a8
      obtain ⟨mq, a9, ha9, ka9⟩ := bind_ok_elim ka8; have ⟨_, hsa9⟩ := loadU64_ok_pure ha9; subst a9
      obtain ⟨lp, a10, ha10, ka10⟩ := bind_ok_elim ka9; have ⟨_, hsa10⟩ := loadU64_ok_pure ha10; subst a10
      obtain ⟨⟨ep, fq⟩, a11, ha11, ka11⟩ := bind_ok_elim ka10; have hsa11 := validateMatcherLeg_ok_eq ha11; subst a11
      obtain ⟨_, b1, hb1, kb1⟩ := bind_ok_elim ka11; have hsb1 := storeU64_ok_pure hb1
      obtain ⟨_, b2, hb2, kb2⟩ := bind_ok_elim kb1; have hsb2 := storeU64_ok_pure hb2
      obtain ⟨_, b3, hb3, kb3⟩ := bind_ok_elim kb2; have hsb3 := storeU8_ok_pure hb3
      obtain ⟨_, b4, hb4, kb4⟩ := bind_ok_elim kb3; have hsb4 := storeU64_ok_pure hb4
      obtain ⟨_, b5, hb5, kb5⟩ := bind_ok_elim kb4; have hsb5 := storeU64_ok_pure hb5
      have hSplitTrade : ∃ c1 : SvmState,
          (if mode == 4 then
             Program.tradeNettedCore d (AccountView.dataPtr mkt)
               (if tL != 0 then takerData else lpData) (if tL != 0 then lpData else takerData) argsBuf
           else
             Program.tradeCore d (AccountView.dataPtr mkt)
               (if tL != 0 then takerData else lpData) (if tL != 0 then lpData else takerData) argsBuf) b5 = .ok () c1 ∧
          Program.settleMatcherOffersLoop d takerData lpData ctxBuf (i + 1) c1 = .ok () s' := by
        split at kb5
        · rename_i hm4
          obtain ⟨_, c1, hc1, kc1⟩ := bind_ok_elim kb5
          rw [hc32] at hc1
          exact ⟨c1, by simp only [hm4, ↓reduceIte]; exact hc1, kc1⟩
        · rename_i hm4
          obtain ⟨_, c1, hc1, kc1⟩ := bind_ok_elim kb5
          rw [hc32] at hc1
          exact ⟨c1, by simp only [hm4]; exact hc1, kc1⟩
      obtain ⟨c1, hc1, kc1⟩ := hSplitTrade
      have hLo : ACC_MEM_LO.toNat = 0x400000000 := rfl; have hHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
      have hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
      have hWr64 : ∀ (st : SvmState) (off v : UInt64), off.toNat + 8 ≤ 40 → AccMemUnchanged st (st.writeU64 (argsBuf + off) v) :=
        fun st off v ho => by
          have := u64_add_toNat_noWrap argsBuf off (by omega)
          exact writeU64_below_accMemLo_accUnchanged st (argsBuf + off) v (by omega)
      have hWr8 : ∀ (st : SvmState) (off : UInt64) (v : UInt8), off.toNat < 40 → AccMemUnchanged st (st.writeU8 (argsBuf + off) v) :=
        fun st off v ho => by
          have := u64_add_toNat_noWrap argsBuf off (by omega)
          exact writeU8_below_accMemLo_accUnchanged st (argsBuf + off) v (by omega)
      have hUb5 : AccMemUnchanged s b5 := by
        have u1 : AccMemUnchanged s b1 := by rw [hsb1, hc32]; exact hWr64 s 0 _ (by decide)
        have u2 : AccMemUnchanged b1 b2 := by rw [hsb2, hc32]; exact hWr64 b1 8 _ (by decide)
        have u3 : AccMemUnchanged b2 b3 := by rw [hsb3, hc32]; exact hWr8 b2 9 _ (by decide)
        have u4 : AccMemUnchanged b3 b4 := by rw [hsb4, hc32]; exact hWr64 b3 16 _ (by decide)
        have u5 : AccMemUnchanged b4 b5 := by rw [hsb5, hc32]; exact hWr64 b4 24 _ (by decide)
        exact (((u1.trans u2).trans u3).trans u4).trans u5
      have hSpB5 : b5.stackSp = s.stackSp := by rw [hsb5, hsb4, hsb3, hsb2, hsb1]; rfl
      have hB5OutArgs : ∀ a : UInt64, argsBuf.toNat + 40 ≤ a.toNat → b5.mem a = s.mem a := fun a ha => by
        have hOut : ∀ off len : UInt64, off.toNat + len.toNat ≤ 40 → ¬ inSpan (argsBuf + off) len a := fun off len hfit hin => by
          have := u64_add_toNat_noWrap argsBuf off (by omega); unfold inSpan at hin; omega
        have hNw : ∀ off : UInt64, off.toNat + 8 ≤ 40 → (argsBuf + off).toNat + 8 < 2 ^ 64 := fun off hfit => by
          have := u64_add_toNat_noWrap argsBuf off (by omega); omega
        have hOut1 : ∀ off : UInt64, off.toNat < 40 → a ≠ argsBuf + off := fun off hfit heq => by
          have := u64_add_toNat_noWrap argsBuf off (by omega); rw [heq] at ha; omega
        rw [hsb5, hc32, mem_writeU64_outside_pure b4 _ a _ (hNw 24 (by decide)) (hOut 24 8 (by decide)),
            hsb4, hc32, mem_writeU64_outside_pure b3 _ a _ (hNw 16 (by decide)) (hOut 16 8 (by decide)),
            hsb3, hc32, mem_writeU8_other b2 _ a _ (hOut1 9 (by decide)),
            hsb2, hc32, mem_writeU64_outside_pure b1 _ a _ (hNw 8 (by decide)) (hOut 8 8 (by decide)),
            hsb1, hc32, mem_writeU64_outside_pure s  _ a _ (hNw 0 (by decide)) (hOut 0 8 (by decide))]
      have hLm := hValidAll mkt hMktIn
      have hLmSwap : ValidLayout2 d (AccountView.dataPtr mkt) lpData takerData := hLm.swap
      have hRbB5 : (b5.readU64 (AccountView.dataPtr mkt + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat := by
        have h416 : MktOff.size.toNat = 416 := rfl; have h352 : MktOff.rewardBps.toNat = 352 := rfl
        have := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.rewardBps (by have := hLm.l1.mHi; omega)
        rw [hUb5.readU64_eq _ (by have := hLm.l1.mLo; omega) (by have := hLm.l1.mHi; omega)]
        exact hRewBps mkt hMktIn
      have ⟨hRc1K, hScC1, hSpC1Lo, hNotTombB5⟩ :
          KernelRel2 d (AccountView.dataPtr mkt) takerData lpData b5 c1 ∧
          StackClean b5 c1 ∧ b5.stackSp.toNat - 2400 ≤ c1.stackSp.toNat ∧
          b5.mem (AccountView.dataPtr mkt + MktOff.status) ≠ STATUS_TOMBSTONED := by
        by_cases htL : (tL != 0) = true
        · simp only [htL, ↓reduceIte] at hc1
          by_cases hm4 : (mode == 4) = true
          · simp only [hm4, ↓reduceIte] at hc1
            have ⟨hK, hDr⟩ := compiled_tradeNettedCore_rel hLm hRbB5 (by rw [hSpB5]; omega) (by rw [hSpB5]; omega) hc1
            have ⟨hSc, _⟩ := stackClean_tradeNettedCore hLm (by rw [hSpB5]; omega) hc1
            exact ⟨hK, hSc, hDr, tradeNettedCore_status_ne_tombstoned hLm (by rw [hSpB5]; omega) (by rw [hSpB5]; omega) hc1⟩
          · simp only [hm4, Bool.false_eq_true, ↓reduceIte] at hc1
            have ⟨hK, hDr⟩ := compiled_tradeCore_rel hLm hRbB5 (by rw [hSpB5]; omega) (by rw [hSpB5]; omega) hc1
            have ⟨hSc, _⟩ := stackClean_tradeCore hLm (by rw [hSpB5]; omega) hc1
            exact ⟨hK, hSc, by omega, tradeCore_status_ne_tombstoned hc1⟩
        · simp only [htL, Bool.false_eq_true, ↓reduceIte] at hc1
          by_cases hm4 : (mode == 4) = true
          · simp only [hm4, ↓reduceIte] at hc1
            have ⟨hK, hDr⟩ := compiled_tradeNettedCore_rel hLmSwap hRbB5 (by rw [hSpB5]; omega) (by rw [hSpB5]; omega) hc1
            have ⟨hSc, _⟩ := stackClean_tradeNettedCore hLmSwap (by rw [hSpB5]; omega) hc1
            exact ⟨kernelRel2_swapPfl hK, hSc, hDr, tradeNettedCore_status_ne_tombstoned hLmSwap (by rw [hSpB5]; omega) (by rw [hSpB5]; omega) hc1⟩
          · simp only [hm4, Bool.false_eq_true, ↓reduceIte] at hc1
            have ⟨hK, hDr⟩ := compiled_tradeCore_rel hLmSwap hRbB5 (by rw [hSpB5]; omega) (by rw [hSpB5]; omega) hc1
            have ⟨hSc, _⟩ := stackClean_tradeCore hLmSwap (by rw [hSpB5]; omega) hc1
            exact ⟨kernelRel2_swapPfl hK, hSc, by omega, tradeCore_status_ne_tombstoned hc1⟩
      have hStepMM : MultiMktRel d takerData lpData mkts s c1 := by
        have hK1 := KernelRel1.of_accUnchanged hLm.l1 hUb5
        have hK2 := KernelRel1.of_accUnchanged hLm.l2 hUb5
        have hCap0 : (b5.readU64 (d + DexOff.totalCapital)).toNat + pflCap s takerData + pflCap s lpData =
            (s.readU64 (d + DexOff.totalCapital)).toNat + pflCap b5 takerData + pflCap b5 lpData := by
          have hC := hK1.capSync
          have hP2 : pflCap b5 lpData = pflCap s lpData := by
            have := hK2.capSync
            have hCEq : b5.readU64 (d + DexOff.totalCapital) = s.readU64 (d + DexOff.totalCapital) := by
              have h208 : DexOff.size.toNat = 208 := rfl; have : DexOff.totalCapital.toNat = 168 := rfl
              have := u64_add_toNat_noWrap d DexOff.totalCapital (by have := hLm.l1.dHi; omega)
              exact hUb5.readU64_eq _ (by have := hLm.l1.dLo; omega) (by have := hLm.l1.dHi; omega)
            rw [hCEq] at this; omega
          omega
        have hK0 : KernelRel2 d (AccountView.dataPtr mkt) takerData lpData s b5 :=
          ⟨fun a ha _ _ _ _ => hUb5.memAbove a ha, hK1.dexMeta, hK1.mktMeta, hK1.pflMeta, hK2.pflMeta,
           hK1.fiveEq, hCap0, hK1.insSync, hK1.resSync, hK1.rewSync, hK1.stackLe, hUb5.cpiEq, hK1.mktInsPres⟩
        have hKsc : KernelRel2 d (AccountView.dataPtr mkt) takerData lpData s c1 := hK0.trans hRc1K
        have hStEq : b5.mem (AccountView.dataPtr mkt + MktOff.status) = s.mem (AccountView.dataPtr mkt + MktOff.status) :=
          hK1.mktMeta.2.1
        have hNotTombS : s.mem (AccountView.dataPtr mkt + MktOff.status) ≠ STATUS_TOMBSTONED :=
          fun ht => hNotTombB5 (hStEq.trans ht)
        exact kernelRel2_lift_multiMkt hNodup hMktIn hValidAll hPairDisj hNotTombS hKsc
      have hC1StackEq : ∀ a : UInt64, argsBuf.toNat + 40 ≤ a.toNat → a.toNat < ACC_MEM_LO.toNat → c1.mem a = s.mem a :=
        fun a h1 h2 => (hScC1.mem a (by rw [hSpB5]; omega) h2).trans (hB5OutArgs a h1)
      have hCtxC1 : ∀ off : UInt64, off.toNat + 8 ≤ 40 → c1.readU64 (ctxBuf + off) = s.readU64 (ctxBuf + off) := fun off hfit => by
        have := u64_add_toNat_noWrap ctxBuf off (by omega)
        exact readU64_eq_of_mem_span_pure c1 s _ (by omega) (fun a h1 h2 => hC1StackEq a (by omega) (by omega))
      have hArrC1 : ∀ l : Nat, (hl : l < k.toNat) → c1.readU64 (mktArr + UInt64.ofNat l * 8) = mkts[l]'(by omega) := fun l hl => by
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hlN : (UInt64.ofNat l).toNat = l := by
          show (BitVec.ofNat 64 l).toNat = l; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hl8 : (UInt64.ofNat l * 8).toNat = l * 8 := by
          rw [UInt64.toNat_mul, hlN, h8, Nat.mod_eq_of_lt (by omega)]
        have := u64_add_toNat_noWrap mktArr (UInt64.ofNat l * 8) (by omega)
        rw [readU64_eq_of_mem_span_pure c1 s _ (by omega) (fun a h1 h2 => hC1StackEq a (by omega) (by omega))]
        exact hArrEq l hl
      have hRewC1 : ∀ m ∈ mkts, (c1.readU64 (AccountView.dataPtr m + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat := fun m hm => by
        rw [(hStepMM.mktMeta m hm).2.2.2]; exact hRewBps m hm
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hi1 := u64_add_toNat_noWrap i 1 (by omega)
      have hSpC1Need : 3072 + r * 2400 ≤ c1.stackSp.toNat := by
        rw [hSpB5] at hSpC1Lo
        have h1 : 3072 + r * 2400 ≤ s.stackSp.toNat - 2400 := by
          have hmul : (r + 1) * 2400 = r * 2400 + 2400 := Nat.succ_mul r 2400
          have hadd : 3072 + r * 2400 + 2400 ≤ s.stackSp.toNat := by
            rw [Nat.add_assoc 3072, ← hmul]; exact hSpLo
          exact Nat.le_sub_of_add_le hadd
        exact Nat.le_trans h1 hSpC1Lo
      have hRest := ih (i + 1) c1 s' (by omega) hSpC1Need
        (Nat.le_trans hStepMM.stackLe hSpLeArgs)
        (by rw [hCtxC1 0 (by decide), hc0]) (by rw [hCtxC1 8 (by decide), hc8])
        (by rw [hCtxC1 16 (by decide), hc16]) (by rw [hCtxC1 24 (by decide), hc24])
        (by rw [hCtxC1 32 (by decide), hc32]) hArrC1 hRewC1 kc1
      exact hStepMM.trans hRest
    · replace ka1 := ops12_ite_false hik ka1; cases ka1
      exact MultiMktRel.refl d takerData lpData mkts s

private theorem op23_finish_tail
    {d takerData lpData mktArr reqBuf ctxBuf freshCtx argsBuf : Ptr}
    {matcherCtx : AccountView} {ix : LeanSVM.ByteSlice}
    {k8 : UInt8} {mcDirty : UInt64 → Prop} {mkts : List AccountView} {s b1 b19 b33 s' : SvmState}
    (hLenMkts : mkts.length = k8.toUInt64.toNat)
    (hkGe1 : 1 ≤ k8.toUInt64.toNat) (hkLe8 : k8.toUInt64.toNat ≤ MAX_LEGS.toNat)
    (hNodup : mkts.Nodup)
    (hValidAll : ∀ m ∈ mkts, ValidLayout2 d (AccountView.dataPtr m) takerData lpData)
    (hPairDisj : ∀ x ∈ mkts, ∀ y ∈ mkts, x ≠ y →
      spansDisjoint (AccountView.dataPtr x) MktOff.size (AccountView.dataPtr y) MktOff.size)
    (hMcDisjD : ∀ a, inSpan d DexOff.size a → ¬ mcDirty a)
    (hMcDisjTp : ∀ a, inSpan takerData PflOff.size a → ¬ mcDirty a)
    (hMcDisjLp : ∀ a, inSpan lpData PflOff.size a → ¬ mcDirty a)
    (hMcDisjMkts : ∀ m ∈ mkts, ∀ a, inSpan (AccountView.dataPtr m) MktOff.size a → ¬ mcDirty a)
    (hSpLo : 32768 ≤ s.stackSp.toNat)
    (hDrB1 : s.stackSp.toNat - 40 ≤ b1.stackSp.toNat)
    (hSpB1Hi : b1.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMaN : mktArr.toNat = b1.stackSp.toNat - 64)
    (hRbN : reqBuf.toNat = mktArr.toNat - 416)
    (hCbN : ctxBuf.toNat = reqBuf.toNat - 56)
    (hSp19Le : b19.stackSp.toNat ≤ ctxBuf.toNat)
    (hSp19Dr : ctxBuf.toNat - 256 ≤ b19.stackSp.toNat)
    (hFcN : freshCtx.toNat = b19.stackSp.toNat - 40)
    (hAbN : argsBuf.toNat = freshCtx.toNat - 40)
    (hSpB33 : b33.stackSp = argsBuf)
    (hSpB33Le : b33.stackSp.toNat ≤ s.stackSp.toNat)
    (hB33c0 : b33.readU64 (ctxBuf + 0) = ix.ptr)
    (hB33c8 : b33.readU64 (ctxBuf + 8) = mktArr)
    (hB33c16 : b33.readU64 (ctxBuf + 16) = AccountView.dataPtr matcherCtx)
    (hB33c24 : b33.readU64 (ctxBuf + 24) = k8.toUInt64)
    (hB33c32 : b33.readU64 (ctxBuf + 32) = argsBuf)
    (hB33Arr : ∀ (l : Nat) (hl : l < k8.toUInt64.toNat),
      b33.readU64 (mktArr + UInt64.ofNat l * 8) = mkts[l]'(by rw [hLenMkts]; exact hl))
    (hB33Rew : ∀ m ∈ mkts, (b33.readU64 (AccountView.dataPtr m + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat)
    (hB33OutMc : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
      ¬ mcDirty a → b33.mem a = s.mem a)
    (kb33 : Program.settleMatcherOffersLoop d takerData lpData ctxBuf 0 b33 = .ok () s') :
    (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
      ¬ inSpan d DexOff.size a →
      ¬ inSpan takerData PflOff.size a →
      ¬ inSpan lpData PflOff.size a →
      (∀ m ∈ mkts, ¬ inSpan (AccountView.dataPtr m) MktOff.size a) →
      ¬ mcDirty a →
      s'.mem a = s.mem a) ∧
    DexMetaEq d s s' ∧
    PflMetaEq takerData s s' ∧
    PflMetaEq lpData s s' ∧
    (∀ m ∈ mkts, MktMetaEq (AccountView.dataPtr m) s s') ∧
    dexFiveSum s' d = dexFiveSum s d ∧
    (s'.readU64 (d + DexOff.totalCapital)).toNat + pflCap s takerData + pflCap s lpData =
      (s.readU64 (d + DexOff.totalCapital)).toNat + pflCap s' takerData + pflCap s' lpData ∧
    (s'.readU64 (d + DexOff.totalInsurance)).toNat + mkts.foldl (fun acc m => acc + mktIns s (AccountView.dataPtr m)) 0 =
      (s.readU64 (d + DexOff.totalInsurance)).toNat + mkts.foldl (fun acc m => acc + mktIns s' (AccountView.dataPtr m)) 0 ∧
    (s'.readU64 (d + DexOff.totalResidual)).toNat + mkts.foldl (fun acc m => acc + mktRes s (AccountView.dataPtr m)) 0 =
      (s.readU64 (d + DexOff.totalResidual)).toNat + mkts.foldl (fun acc m => acc + mktRes s' (AccountView.dataPtr m)) 0 ∧
    (s'.readU64 (d + DexOff.totalRewards)).toNat + mkts.foldl (fun acc m => acc + mktRew s (AccountView.dataPtr m)) 0 =
      (s.readU64 (d + DexOff.totalRewards)).toNat + mkts.foldl (fun acc m => acc + mktRew s' (AccountView.dataPtr m)) 0 ∧
    (∀ m ∈ mkts, s.mem (AccountView.dataPtr m + MktOff.status) = STATUS_TOMBSTONED →
      mktIns s' (AccountView.dataPtr m) = mktIns s (AccountView.dataPtr m) ∧
      mktRes s' (AccountView.dataPtr m) = mktRes s (AccountView.dataPtr m) ∧
      mktRew s' (AccountView.dataPtr m) = mktRew s (AccountView.dataPtr m)) ∧
    s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    (∀ m ∈ mkts, MktInsPres (AccountView.dataPtr m) s s') := by
  have hM8 : MAX_LEGS.toNat = 8 := rfl
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hDrB1' : s.stackSp.toNat ≤ b1.stackSp.toNat + 40 := Nat.le_add_of_sub_le hDrB1
  clear hDrB1
  have hMaN' : mktArr.toNat + 64 = b1.stackSp.toNat := by
    rw [hMaN]; exact Nat.sub_add_cancel (by clear hMaN hRbN hCbN hSp19Dr hFcN hAbN hHi hLo; omega)
  clear hMaN
  have hRbN' : reqBuf.toNat + 416 = mktArr.toNat := by
    rw [hRbN]; exact Nat.sub_add_cancel (by clear hRbN hCbN hSp19Dr hFcN hAbN hHi hLo; omega)
  clear hRbN
  have hCbN' : ctxBuf.toNat + 56 = reqBuf.toNat := by
    rw [hCbN]; exact Nat.sub_add_cancel (by clear hCbN hSp19Dr hFcN hAbN hHi hLo; omega)
  clear hCbN
  have hSp19Dr' : ctxBuf.toNat ≤ b19.stackSp.toNat + 256 := Nat.le_add_of_sub_le hSp19Dr
  clear hSp19Dr
  have hFcN' : freshCtx.toNat + 40 = b19.stackSp.toNat := by
    rw [hFcN]; exact Nat.sub_add_cancel (by clear hFcN hAbN hHi hLo; omega)
  clear hFcN
  have hAbN' : argsBuf.toNat + 40 = freshCtx.toNat := by
    rw [hAbN]; exact Nat.sub_add_cancel (by clear hAbN hHi hLo; omega)
  clear hAbN
  have hSpB33Need : 3072 + MAX_LEGS.toNat * 2400 ≤ b33.stackSp.toNat := by
    rw [hSpB33, hM8]; clear hHi hLo; omega
  have hArgsDisjCtx : argsBuf.toNat + 40 ≤ ctxBuf.toNat := by
    rw [hAbN']; exact Nat.le_trans (Nat.le_add_right _ 40) (by rw [hFcN']; exact hSp19Le)
  have hCtxDisjMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat := by
    rw [← hRbN', ← hCbN']; exact Nat.le_trans (Nat.add_le_add_left (by decide : 40 ≤ 56) _) (Nat.le_add_right _ 416)
  have hMktHi : mktArr.toNat + 64 ≤ ACC_MEM_LO.toNat := by
    rw [hMaN']; exact Nat.le_trans hSpB1Hi (by decide)
  have hArgsHi : argsBuf.toNat + 40 ≤ STACK_MEM_HI.toNat :=
    Nat.le_trans hArgsDisjCtx (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 40) hCtxDisjMkt)
      (Nat.le_trans (Nat.le_add_right _ 64) (by rw [hMaN']; exact hSpB1Hi)))
  have hLoop := settleMatcherOffersLoop_rel hLenMkts hkLe8 hNodup hValidAll hPairDisj
    hArgsHi hArgsDisjCtx hCtxDisjMkt hMktHi MAX_LEGS.toNat 0 b33 s' (by decide) hSpB33Need (by rw [hSpB33]; exact Nat.le_refl _)
    hB33c0 hB33c8 hB33c16 hB33c24 hB33c32 hB33Arr hB33Rew kb33
  clear kb33 hSpLo hDrB1' hSpB1Hi hMaN' hRbN' hCbN' hSp19Le hSp19Dr' hFcN' hAbN' hSpB33
  clear hM8 hHi hLo hSpB33Need hArgsHi hArgsDisjCtx hCtxDisjMkt hMktHi
  clear hB33c0 hB33c8 hB33c16 hB33c24 hB33c32 hB33Arr hB33Rew
  have hM0In : mkts[0]'(by omega) ∈ mkts := List.getElem_mem ..
  have hL0 := hValidAll _ hM0In
  have hDexEq : memEqRange b33.mem s.mem d DexOff.size := fun a ha =>
    hB33OutMc a (by unfold inSpan at ha; have := hL0.l1.dLo; omega) (hMcDisjD a ha)
  have hTpEq : memEqRange b33.mem s.mem takerData PflOff.size := fun a ha =>
    hB33OutMc a (by unfold inSpan at ha; have := hL0.l1.pLo; omega) (hMcDisjTp a ha)
  have hLpEq : memEqRange b33.mem s.mem lpData PflOff.size := fun a ha =>
    hB33OutMc a (by unfold inSpan at ha; have := hL0.l2.pLo; omega) (hMcDisjLp a ha)
  have hMktEq : ∀ m ∈ mkts, memEqRange b33.mem s.mem (AccountView.dataPtr m) MktOff.size := fun m hm a ha =>
    hB33OutMc a (by unfold inSpan at ha; have := (hValidAll m hm).l1.mLo; omega) (hMcDisjMkts m hm a ha)
  have hDexMeta0 : DexMetaEq d s b33 := by
    have h208 : DexOff.size.toNat = 208 := rfl
    refine ⟨(readU32_eq_of_memEqRange b33 s rfl rfl hDexEq hL0.l1.dHi (by decide)),
      readPubkey_eq_of_mem_span_pure b33 s _ (by have : DexOff.quoteMint.toNat = 40 := rfl; have := u64_add_toNat_noWrap d DexOff.quoteMint (by have := hL0.l1.dHi; omega); have := hL0.l1.dHi; omega)
        (fun a h1 h2 => hDexEq a (by have : DexOff.quoteMint.toNat = 40 := rfl; have := u64_add_toNat_noWrap d DexOff.quoteMint (by have := hL0.l1.dHi; omega); exact ⟨by omega, by omega⟩)),
      readPubkey_eq_of_mem_span_pure b33 s _ (by have : DexOff.vaultPda.toNat = 72 := rfl; have := u64_add_toNat_noWrap d DexOff.vaultPda (by have := hL0.l1.dHi; omega); have := hL0.l1.dHi; omega)
        (fun a h1 h2 => hDexEq a (by have : DexOff.vaultPda.toNat = 72 := rfl; have := u64_add_toNat_noWrap d DexOff.vaultPda (by have := hL0.l1.dHi; omega); exact ⟨by omega, by omega⟩)),
      readPubkey_eq_of_mem_span_pure b33 s _ (by have : DexOff.feeVault.toNat = 104 := rfl; have := u64_add_toNat_noWrap d DexOff.feeVault (by have := hL0.l1.dHi; omega); have := hL0.l1.dHi; omega)
        (fun a h1 h2 => hDexEq a (by have : DexOff.feeVault.toNat = 104 := rfl; have := u64_add_toNat_noWrap d DexOff.feeVault (by have := hL0.l1.dHi; omega); exact ⟨by omega, by omega⟩)),
      readU64_eq_of_memEqRange b33 s rfl rfl hDexEq hL0.l1.dHi (by decide)⟩
  have hPflMetaOf : ∀ {p : Ptr}, p.toNat + PflOff.size.toNat < 2 ^ 64 → memEqRange b33.mem s.mem p PflOff.size → PflMetaEq p s b33 :=
    fun {p} hpHi hPEq => by
      have h976 : PflOff.size.toNat = 976 := rfl
      exact ⟨readU32_eq_of_memEqRange b33 s rfl rfl hPEq hpHi (by decide),
        readPubkey_eq_of_mem_span_pure b33 s _ (by have : PflOff.dex.toNat = 24 := rfl; have := u64_add_toNat_noWrap p PflOff.dex (by omega); omega)
          (fun a h1 h2 => hPEq a (by have : PflOff.dex.toNat = 24 := rfl; have := u64_add_toNat_noWrap p PflOff.dex (by omega); exact ⟨by omega, by omega⟩)),
        readPubkey_eq_of_mem_span_pure b33 s _ (by have : PflOff.owner.toNat = 56 := rfl; have := u64_add_toNat_noWrap p PflOff.owner (by omega); omega)
          (fun a h1 h2 => hPEq a (by have : PflOff.owner.toNat = 56 := rfl; have := u64_add_toNat_noWrap p PflOff.owner (by omega); exact ⟨by omega, by omega⟩))⟩
  have hMktMeta0 : ∀ m ∈ mkts, MktMetaEq (AccountView.dataPtr m) s b33 := fun m hm => by
    have hLm := hValidAll m hm; have hMEq := hMktEq m hm; have h416 : MktOff.size.toNat = 416 := rfl
    exact ⟨readU32_eq_of_memEqRange b33 s rfl rfl hMEq hLm.l1.mHi (by decide),
      hMEq (AccountView.dataPtr m + MktOff.status) (by have : MktOff.status.toNat = 4 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr m) MktOff.status (by have := hLm.l1.mHi; omega); exact ⟨by omega, by omega⟩),
      readPubkey_eq_of_mem_span_pure b33 s _ (by have : MktOff.dex.toNat = 16 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr m) MktOff.dex (by have := hLm.l1.mHi; omega); have := hLm.l1.mHi; omega)
        (fun a h1 h2 => hMEq a (by have : MktOff.dex.toNat = 16 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr m) MktOff.dex (by have := hLm.l1.mHi; omega); exact ⟨by omega, by omega⟩)),
      readU64_eq_of_memEqRange b33 s rfl rfl hMEq hLm.l1.mHi (by decide)⟩
  have hFive0 : dexFiveSum b33 d = dexFiveSum s d := by
    unfold dexFiveSum
    rw [readU64_eq_of_memEqRange b33 s rfl rfl hDexEq hL0.l1.dHi (by decide),
        readU64_eq_of_memEqRange b33 s rfl rfl hDexEq hL0.l1.dHi (by decide),
        readU64_eq_of_memEqRange b33 s rfl rfl hDexEq hL0.l1.dHi (by decide),
        readU64_eq_of_memEqRange b33 s rfl rfl hDexEq hL0.l1.dHi (by decide),
        readU64_eq_of_memEqRange b33 s rfl rfl hDexEq hL0.l1.dHi (by decide)]
  have hFoldEq : ∀ (f g : AccountView → Nat), (∀ m ∈ mkts, f m = g m) →
      mkts.foldl (fun acc m => acc + f m) 0 = mkts.foldl (fun acc m => acc + g m) 0 := by
    intro f g hfg
    have hGen : ∀ (l : List AccountView) (init : Nat), (∀ m ∈ l, f m = g m) →
        l.foldl (fun acc m => acc + f m) init = l.foldl (fun acc m => acc + g m) init := by
      intro l; induction l with
      | nil => intro init _; rfl
      | cons x xs ih =>
        intro init hall
        simp only [List.foldl_cons, hall x (List.mem_cons_self ..)]
        exact ih _ (fun m hm => hall m (List.mem_cons_of_mem _ hm))
    exact hGen mkts 0 hfg
  have hCap0 := readU64_eq_of_memEqRange b33 s rfl rfl hDexEq hL0.l1.dHi (off := DexOff.totalCapital) (by decide)
  have hIns0 := readU64_eq_of_memEqRange b33 s rfl rfl hDexEq hL0.l1.dHi (off := DexOff.totalInsurance) (by decide)
  have hRes0 := readU64_eq_of_memEqRange b33 s rfl rfl hDexEq hL0.l1.dHi (off := DexOff.totalResidual) (by decide)
  have hRew0 := readU64_eq_of_memEqRange b33 s rfl rfl hDexEq hL0.l1.dHi (off := DexOff.totalRewards) (by decide)
  have hP1Cap0 : pflCap b33 takerData = pflCap s takerData := by
    unfold pflCap; rw [readU64_eq_of_memEqRange b33 s rfl rfl hTpEq hL0.l1.pHi (by decide),
      readU64_eq_of_memEqRange b33 s rfl rfl hTpEq hL0.l1.pHi (by decide)]
  have hP2Cap0 : pflCap b33 lpData = pflCap s lpData := by
    unfold pflCap; rw [readU64_eq_of_memEqRange b33 s rfl rfl hLpEq hL0.l2.pHi (by decide),
      readU64_eq_of_memEqRange b33 s rfl rfl hLpEq hL0.l2.pHi (by decide)]
  have hInsF0 := hFoldEq (fun m => mktIns b33 (AccountView.dataPtr m)) (fun m => mktIns s (AccountView.dataPtr m))
    (fun m hm => congrArg UInt64.toNat (readU64_eq_of_memEqRange b33 s rfl rfl (hMktEq m hm) (hValidAll m hm).l1.mHi (by decide)))
  have hResF0 := hFoldEq (fun m => mktRes b33 (AccountView.dataPtr m)) (fun m => mktRes s (AccountView.dataPtr m))
    (fun m hm => congrArg UInt64.toNat (readU64_eq_of_memEqRange b33 s rfl rfl (hMktEq m hm) (hValidAll m hm).l1.mHi (by decide)))
  have hRewF0 := hFoldEq (fun m => mktRew b33 (AccountView.dataPtr m)) (fun m => mktRew s (AccountView.dataPtr m))
    (fun m hm => congrArg UInt64.toNat (readU64_eq_of_memEqRange b33 s rfl rfl (hMktEq m hm) (hValidAll m hm).l1.mHi (by decide)))
  refine ⟨fun a hLo hND hNTp hNLp hNM hNMc => (hLoop.frame a hLo hND hNTp hNLp hNM).trans (hB33OutMc a hLo hNMc),
    hDexMeta0.trans hLoop.dexMeta,
    (hPflMetaOf hL0.l1.pHi hTpEq).trans hLoop.pflMeta1,
    (hPflMetaOf hL0.l2.pHi hLpEq).trans hLoop.pflMeta2,
    fun m hm => (hMktMeta0 m hm).trans (hLoop.mktMeta m hm),
    hLoop.fiveSum.trans hFive0,
    by have := hLoop.capSync; rw [hCap0, hP1Cap0, hP2Cap0] at this; exact this,
    by have := hLoop.insSync; rw [hIns0, hInsF0] at this; exact this,
    by have := hLoop.resSync; rw [hRes0, hResF0] at this; exact this,
    by have := hLoop.rewSync; rw [hRew0, hRewF0] at this; exact this,
    fun m hm ht => by
      have hLm := hValidAll m hm
      have hB33M' : memEqRange b33.mem s.mem (AccountView.dataPtr m) MktOff.size := fun a ha =>
        hB33OutMc a (by unfold inSpan at ha; have := hLm.l1.mLo; omega) (hMcDisjMkts m hm a ha)
      have hSt33 : b33.mem (AccountView.dataPtr m + MktOff.status) = STATUS_TOMBSTONED := by
        have h4 : MktOff.status.toNat = 4 := rfl; have h416 : MktOff.size.toNat = 416 := rfl
        have := u64_add_toNat_noWrap (AccountView.dataPtr m) MktOff.status (by have := hLm.l1.mHi; omega)
        rw [hB33M' _ ⟨by omega, by omega⟩]; exact ht
      have ⟨t1, t2, t3⟩ := hLoop.tombUnch m hm hSt33
      have hI0 : mktIns b33 (AccountView.dataPtr m) = mktIns s (AccountView.dataPtr m) :=
        congrArg UInt64.toNat (readU64_eq_of_memEqRange b33 s rfl rfl hB33M' hLm.l1.mHi (by decide))
      have hR0 : mktRes b33 (AccountView.dataPtr m) = mktRes s (AccountView.dataPtr m) :=
        congrArg UInt64.toNat (readU64_eq_of_memEqRange b33 s rfl rfl hB33M' hLm.l1.mHi (by decide))
      have hW0 : mktRew b33 (AccountView.dataPtr m) = mktRew s (AccountView.dataPtr m) :=
        congrArg UInt64.toNat (readU64_eq_of_memEqRange b33 s rfl rfl hB33M' hLm.l1.mHi (by decide))
      exact ⟨t1.trans hI0, t2.trans hR0, t3.trans hW0⟩,
    Nat.le_trans hLoop.stackLe hSpB33Le,
    fun m hm => by
      have hLm := hValidAll m hm; have hB33M' := hMktEq m hm
      have hPres0 : MktInsPres (AccountView.dataPtr m) s b33 :=
        ⟨readU16_eq_of_memEqRange b33 s rfl rfl hB33M' hLm.l1.mHi (by decide),
         readU64_eq_of_memEqRange b33 s rfl rfl hB33M' hLm.l1.mHi (by decide),
         fun _ _ => by unfold mktIns; rw [readU64_eq_of_memEqRange b33 s rfl rfl hB33M' hLm.l1.mHi (by decide)]; exact Nat.le_refl _⟩
      exact MktInsPres.trans hPres0 (hLoop.mktInsPres m hm)⟩

private theorem requireNonDup_ok_marker {acc : AccountView} {s s' : SvmState}
    (h : Program.requireNonDup acc s = .ok () s') : s' = s ∧ s.mem acc = ABI.nonDupMarker := by
  unfold Program.requireNonDup rawLoadU8 at h
  obtain ⟨_, s1, hl, hr⟩ := bind_ok_elim h; injection hl with hv hs1; subst s1
  have ⟨hc, hs'⟩ := require_ok_elim hr
  exact ⟨hs', by change s.readU8 acc = _; rw [hv]; exact beq_iff_eq.mp hc⟩

private theorem op23_packedMeta_mask (k : UInt64) (hk1 : 1 ≤ k.toNat) (hk8 : k.toNat ≤ 8) :
    (((32 + k * 48) <<< 8) ||| 3) &&& 3 = 3 ∧ (((32 + k * 48) <<< 8) ||| 1) &&& 3 = 1 := by
  have hkEq : k = UInt64.ofNat k.toNat := (UInt64.ofNat_toNat).symm
  rw [hkEq]
  have h : k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨ k.toNat = 4 ∨
           k.toNat = 5 ∨ k.toNat = 6 ∨ k.toNat = 7 ∨ k.toNat = 8 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

set_option maxHeartbeats 600000 in
set_option maxRecDepth 2048 in
/-- Shared Op 23 (`handleTradeWithMatcher`) core theorem parameterized by the matcherCtx
    writable region `mcDirty` and CPI isolation rule `hCpiRule`. -/
private theorem compiled_op23_tradeWithMatcher_core
    {input : Ptr} {s s' : SvmState}
    (mcDirty : AccountView → UInt64 → UInt64 → Prop)
    (extraReq : UInt64 → UInt64 → AccountView → AccountView → AccountView → AccountView → Ptr → UInt64 → Prop)
    (hCpiRule : ∀ (n k : UInt64) (lpPfl matcherProg matcherCtx afterMkts : AccountView)
        (progId reqBuf : Ptr) (packedMeta extraAcc lpArg : UInt64) (b18 b19 : SvmState),
      let mcLen := s.readU64 (matcherCtx + ABI.accDataLenOffset)
      extraReq n k lpPfl matcherProg matcherCtx afterMkts progId mcLen →
      AccMemUnchanged s b18 →
      256 ≤ b18.stackSp.toNat →
      b18.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      b18.stackSp.toNat ≤ reqBuf.toNat →
      b18.mem reqBuf = 2 →
      ((7 + k.toNat ≤ n.toNat ∧ packedMeta &&& 3 = 3 ∧ extraAcc = afterMkts ∧ lpArg = lpPfl) ∨
       (¬ (7 + k.toNat ≤ n.toNat) ∧ packedMeta &&& 3 = 1)) →
      readPubkey s (AccountView.keyPtr matcherProg) ≠ readPubkey s progId →
      readPubkey s (AccountView.ownerPtr matcherCtx) = readPubkey s (AccountView.keyPtr matcherProg) →
      Program.cpiCallMatcher matcherProg matcherCtx extraAcc lpArg reqBuf packedMeta b18 = .ok () b19 →
      readPubkey s (AccountView.keyPtr matcherProg) ≠ splTokenProgId ∧
      b19.stackSp.toNat ≤ b18.stackSp.toNat ∧
      b18.stackSp.toNat - 256 ≤ b19.stackSp.toNat ∧
      (∀ a : UInt64, b18.stackSp.toNat ≤ a.toNat → a.toNat < ACC_MEM_LO.toNat → b19.mem a = b18.mem a) ∧
      (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → ¬ mcDirty matcherCtx mcLen a → b19.mem a = b18.mem a))
    (hSpLo : 32768 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleTradeWithMatcher input s = .ok () s') :
    ∃ (n k : UInt64) (dex takerPfl takerOwner lpPfl matcherProg matcherCtx afterMkts : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr) (mkts : List AccountView),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      AccountView.nextCursor dex s = .ok takerPfl s ∧
      AccountView.nextCursor takerPfl s = .ok takerOwner s ∧
      AccountView.nextCursor takerOwner s = .ok lpPfl s ∧
      AccountView.nextCursor lpPfl s = .ok matcherProg s ∧
      AccountView.nextCursor matcherProg s = .ok matcherCtx s ∧
      1 ≤ k.toNat ∧ k.toNat ≤ MAX_LEGS.toNat ∧ 6 + k.toNat ≤ n.toNat ∧ mkts.length = k.toNat ∧
      s.readU8 (takerOwner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.keyPtr takerPfl) ≠ readPubkey s (AccountView.keyPtr lpPfl) ∧
      readPubkey s (AccountView.ownerPtr dex) = readPubkey s progId ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU32 (AccountView.dataPtr dex) = MAGIC_DEX ∧
      readPubkey s (AccountView.ownerPtr takerPfl) = readPubkey s progId ∧
      s.readU64 (takerPfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr takerPfl) = MAGIC_PORTFOLIO ∧
      readPubkey s (AccountView.ownerPtr lpPfl) = readPubkey s progId ∧
      s.readU64 (lpPfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr lpPfl) = MAGIC_PORTFOLIO ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr takerPfl + PflOff.dex) ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr lpPfl + PflOff.dex) ∧
      readPubkey s (AccountView.keyPtr takerOwner) = readPubkey s (AccountView.dataPtr takerPfl + PflOff.owner) ∧
      readPubkey s (AccountView.keyPtr matcherCtx) = readPubkey s (AccountView.dataPtr lpPfl + PflOff.matcherCtx) ∧
      readPubkey s (AccountView.keyPtr matcherProg) ≠ readPubkey s progId ∧
      readPubkey s (AccountView.ownerPtr matcherCtx) = readPubkey s (AccountView.keyPtr matcherProg) ∧
      (s.mem dex = ABI.nonDupMarker ∧ s.mem takerPfl = ABI.nonDupMarker ∧
       s.mem takerOwner = ABI.nonDupMarker ∧ s.mem lpPfl = ABI.nonDupMarker ∧
       s.mem matcherProg = ABI.nonDupMarker ∧ s.mem matcherCtx = ABI.nonDupMarker) ∧
      ((∀ d a, d < k.toNat + 1 → CursorReachableN matcherCtx s d a →
          ACC_MEM_LO.toNat ≤ a.toNat ∧ (s.mem a = ABI.nonDupMarker → a.toNat + 88 < 2 ^ 64)) →
       ValidAccBuf dex DexOff.size →
       ACC_MEM_LO.toNat ≤ progId.toNat → progId.toNat + 32 < 2 ^ 64 →
       CursorReachableN matcherCtx s (k.toNat + 1) afterMkts ∧
       (7 + k.toNat ≤ n.toNat → ACC_MEM_LO.toNat ≤ afterMkts.toNat → s.mem afterMkts = ABI.nonDupMarker) ∧
       ∀ m ∈ mkts, ∃ d, d < k.toNat ∧ CursorReachableN matcherCtx s (d + 1) m ∧
         s.readU64 (m + ABI.accDataLenOffset) = MktOff.size ∧ s.mem m = ABI.nonDupMarker) ∧
      (ValidAccBuf dex DexOff.size →
       ACC_MEM_LO.toNat ≤ progId.toNat → progId.toNat + 32 < 2 ^ 64 →
       (∀ m ∈ mkts, ValidAccBuf m MktOff.size) →
       (∀ m ∈ mkts,
         readPubkey s (AccountView.ownerPtr m) = readPubkey s progId ∧
         s.readU64 (m + ABI.accDataLenOffset) = MktOff.size ∧
         s.readU32 (AccountView.dataPtr m) = MAGIC_MARKET ∧
         readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr m + MktOff.dex)) ∧
       mkts.Nodup) ∧
      (∀ (mcLen : UInt64),
        s.readU64 (matcherCtx + ABI.accDataLenOffset) = mcLen →
        ValidAccBuf dex DexOff.size →
        ACC_MEM_LO.toNat ≤ progId.toNat → progId.toNat + 32 < 2 ^ 64 →
        extraReq n k lpPfl matcherProg matcherCtx afterMkts progId mcLen →
        (∀ m ∈ mkts, ValidAccBuf m MktOff.size) →
        (∀ m ∈ mkts, ValidLayout2 (AccountView.dataPtr dex) (AccountView.dataPtr m)
          (AccountView.dataPtr takerPfl) (AccountView.dataPtr lpPfl)) →
        (∀ x ∈ mkts, ∀ y ∈ mkts, x ≠ y →
          spansDisjoint (AccountView.dataPtr x) MktOff.size (AccountView.dataPtr y) MktOff.size) →
        (∀ a, inSpan (AccountView.dataPtr dex) DexOff.size a → ¬ mcDirty matcherCtx mcLen a) →
        (∀ a, inSpan (AccountView.dataPtr takerPfl) PflOff.size a → ¬ mcDirty matcherCtx mcLen a) →
        (∀ a, inSpan (AccountView.dataPtr lpPfl) PflOff.size a → ¬ mcDirty matcherCtx mcLen a) →
        (∀ m ∈ mkts, ∀ a, inSpan (AccountView.dataPtr m) MktOff.size a → ¬ mcDirty matcherCtx mcLen a) →
        (∀ m ∈ mkts, (s.readU64 (AccountView.dataPtr m + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat) →
        readPubkey s (AccountView.keyPtr matcherProg) ≠ splTokenProgId ∧
        (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
          ¬ inSpan (AccountView.dataPtr dex) DexOff.size a →
          ¬ inSpan (AccountView.dataPtr takerPfl) PflOff.size a →
          ¬ inSpan (AccountView.dataPtr lpPfl) PflOff.size a →
          (∀ m ∈ mkts, ¬ inSpan (AccountView.dataPtr m) MktOff.size a) →
          ¬ mcDirty matcherCtx mcLen a →
          s'.mem a = s.mem a) ∧
        DexMetaEq (AccountView.dataPtr dex) s s' ∧
        PflMetaEq (AccountView.dataPtr takerPfl) s s' ∧
        PflMetaEq (AccountView.dataPtr lpPfl) s s' ∧
        (∀ m ∈ mkts, MktMetaEq (AccountView.dataPtr m) s s') ∧
        dexFiveSum s' (AccountView.dataPtr dex) = dexFiveSum s (AccountView.dataPtr dex) ∧
        (s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat +
            pflCap s (AccountView.dataPtr takerPfl) + pflCap s (AccountView.dataPtr lpPfl) =
          (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat +
            pflCap s' (AccountView.dataPtr takerPfl) + pflCap s' (AccountView.dataPtr lpPfl) ∧
        (s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat +
            mkts.foldl (fun acc m => acc + mktIns s (AccountView.dataPtr m)) 0 =
          (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat +
            mkts.foldl (fun acc m => acc + mktIns s' (AccountView.dataPtr m)) 0 ∧
        (s'.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat +
            mkts.foldl (fun acc m => acc + mktRes s (AccountView.dataPtr m)) 0 =
          (s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat +
            mkts.foldl (fun acc m => acc + mktRes s' (AccountView.dataPtr m)) 0 ∧
        (s'.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat +
            mkts.foldl (fun acc m => acc + mktRew s (AccountView.dataPtr m)) 0 =
          (s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat +
            mkts.foldl (fun acc m => acc + mktRew s' (AccountView.dataPtr m)) 0 ∧
        (∀ m ∈ mkts, s.mem (AccountView.dataPtr m + MktOff.status) = STATUS_TOMBSTONED →
          mktIns s' (AccountView.dataPtr m) = mktIns s (AccountView.dataPtr m) ∧
          mktRes s' (AccountView.dataPtr m) = mktRes s (AccountView.dataPtr m) ∧
          mktRew s' (AccountView.dataPtr m) = mktRew s (AccountView.dataPtr m)) ∧
        s'.stackSp.toNat ≤ s.stackSp.toNat ∧
        (∀ m ∈ mkts, MktInsPres (AccountView.dataPtr m) s s')) := by
  unfold Program.handleTradeWithMatcher at h
  obtain ⟨⟨n, dex, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim h; have hs0 := parseIxOnly_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, hs1⟩ := require_ok_elim h1; subst s1
  obtain ⟨k8, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU8_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨hkBnd, hs3⟩ := require_ok_elim h3; subst s3
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hkBnd
  have hkGe1 : 1 ≤ k8.toUInt64.toNat := UInt64.le_iff_toNat_le.mp hkBnd.1
  have hkLe8 : k8.toUInt64.toNat ≤ MAX_LEGS.toNat := UInt64.le_iff_toNat_le.mp hkBnd.2
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨hnGeB, hs4⟩ := require_ok_elim h4; subst s4
  have hnGe6k : 6 + k8.toUInt64.toNat ≤ n.toNat := by
    have h1 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hnGeB)
    have h6 : (6 : UInt64).toNat = 6 := rfl
    have hM8 : MAX_LEGS.toNat = 8 := rfl
    have hadd := u64_add_toNat_noWrap 6 k8.toUInt64 (by omega)
    omega
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, hs5⟩ := require_ok_elim h5; subst s5
  obtain ⟨takerPfl, a1, ha1, ka1⟩ := bind_ok_elim k5; have hsa1 := nextCursor_ok_pure ha1; subst a1
  obtain ⟨takerOwner, a2, ha2, ka2⟩ := bind_ok_elim ka1; have hsa2 := nextCursor_ok_pure ha2; subst a2
  obtain ⟨lpPfl, a3, ha3, ka3⟩ := bind_ok_elim ka2; have hsa3 := nextCursor_ok_pure ha3; subst a3
  obtain ⟨matcherProg, a4, ha4, ka4⟩ := bind_ok_elim ka3; have hsa4 := nextCursor_ok_pure ha4; subst a4
  obtain ⟨matcherCtx, a5, ha5, ka5⟩ := bind_ok_elim ka4; have hsa5 := nextCursor_ok_pure ha5; subst a5
  obtain ⟨mkt0, a6, ha6, ka6⟩ := bind_ok_elim ka5; have hsa6 := nextCursor_ok_pure ha6; subst a6
  obtain ⟨_, a7, ha7, ka7⟩ := bind_ok_elim ka6; have ⟨hsa7, hNd0⟩ := requireNonDup_ok_marker ha7; subst a7
  obtain ⟨_, a8, ha8, ka8⟩ := bind_ok_elim ka7; have ⟨hsa8, hNd1⟩ := requireNonDup_ok_marker ha8; subst a8
  obtain ⟨_, a9, ha9, ka9⟩ := bind_ok_elim ka8; have ⟨hsa9, hNd2⟩ := requireNonDup_ok_marker ha9; subst a9
  obtain ⟨_, a10, ha10, ka10⟩ := bind_ok_elim ka9; have ⟨hsa10, hNd3⟩ := requireNonDup_ok_marker ha10; subst a10
  obtain ⟨_, a11, ha11, ka11⟩ := bind_ok_elim ka10; have ⟨hsa11, hNd4⟩ := requireNonDup_ok_marker ha11; subst a11
  obtain ⟨_, a12, ha12, ka12⟩ := bind_ok_elim ka11; have ⟨hsa12, hNd5⟩ := requireNonDup_ok_marker ha12; subst a12
  obtain ⟨_, a13, ha13, ka13⟩ := bind_ok_elim ka12; have ⟨hsa13, hSig⟩ := requireSigner_ok_pure ha13; subst a13
  obtain ⟨_, a14, ha14, ka14⟩ := bind_ok_elim ka13; rw [requireWritable_ok_pure ha14] at ka14
  obtain ⟨_, a15, ha15, ka15⟩ := bind_ok_elim ka14; rw [requireWritable_ok_pure ha15] at ka15
  obtain ⟨_, a16, ha16, ka16⟩ := bind_ok_elim ka15; rw [requireWritable_ok_pure ha16] at ka16
  obtain ⟨_, a17, ha17, ka17⟩ := bind_ok_elim ka16; rw [requireWritable_ok_pure ha17] at ka17
  obtain ⟨_, a18, ha18, ka18⟩ := bind_ok_elim ka17; have ⟨hsa18, hTpNeLp⟩ := requireKeyNe_ok_pure ha18; subst a18
  obtain ⟨_, a19, ha19, ka19⟩ := bind_ok_elim ka18; have ⟨hsa19, hDexOwn, hDexLen, hDexMag⟩ := checkOwnedMagic_ok_pure ha19; subst a19
  obtain ⟨_, a20, ha20, ka20⟩ := bind_ok_elim ka19; have ⟨hsa20, hTpOwn, hTpLen, hTpMag⟩ := checkOwnedMagic_ok_pure ha20; subst a20
  obtain ⟨_, a21, ha21, ka21⟩ := bind_ok_elim ka20; have ⟨hsa21, hLpOwn, hLpLen, hLpMag⟩ := checkOwnedMagic_ok_pure ha21; subst a21
  obtain ⟨_, a22, ha22, ka22⟩ := bind_ok_elim ka21; have ⟨hsa22, hTpDex⟩ := requireKeyEq_ok_pure ha22; subst a22
  obtain ⟨_, a23, ha23, ka23⟩ := bind_ok_elim ka22; have ⟨hsa23, hLpDex⟩ := requireKeyEq_ok_pure ha23; subst a23
  obtain ⟨_, a24, ha24, ka24⟩ := bind_ok_elim ka23; have ⟨hsa24, hTpOwnKey⟩ := requireKeyEq_ok_pure ha24; subst a24
  obtain ⟨_, a25, ha25, ka25⟩ := bind_ok_elim ka24; rw [pubkeyIsZero_ok_pure ha25] at ka25
  obtain ⟨_, a26, ha26, ka26⟩ := bind_ok_elim ka25; have ⟨_, hsa26⟩ := require_ok_elim ha26; subst a26
  obtain ⟨_, a27, ha27, ka27⟩ := bind_ok_elim ka26; have ⟨hsa27, hMcKey⟩ := requireKeyEq_ok_pure ha27; subst a27
  obtain ⟨_, a28, ha28, ka28⟩ := bind_ok_elim ka27
  have hsa28 : a28 = s := by
    unfold AccountView.isExecutable at ha28
    obtain ⟨_, x, hx, kx⟩ := bind_ok_elim ha28; have ⟨_, hsx⟩ := rawLoadU8_ok_pure hx; subst x
    cases kx; rfl
  subst a28
  obtain ⟨_, a29, ha29, ka29⟩ := bind_ok_elim ka28; have ⟨_, hsa29⟩ := require_ok_elim ha29; subst a29
  obtain ⟨_, a30, ha30, ka30⟩ := bind_ok_elim ka29; have ⟨hsa30, hMpNeP⟩ := requireKeyNe_ok_pure ha30; subst a30
  obtain ⟨_, a31, ha31, ka31⟩ := bind_ok_elim ka30; have ⟨hsa31, hMcOwn⟩ := requireKeyEq_ok_pure ha31; subst a31
  obtain ⟨_, a32, ha32, ka32⟩ := bind_ok_elim ka31
  have hsa32 : a32 = s := by unfold AccountView.dataLen at ha32; exact (rawLoadU64_ok_pure ha32).2
  subst a32
  obtain ⟨_, a33, ha33, ka33⟩ := bind_ok_elim ka32; have ⟨_, hsa33⟩ := require_ok_elim ha33; subst a33
  obtain ⟨preSeq, b0, hb0, kb0⟩ := bind_ok_elim ka33; have ⟨_, hsb0⟩ := loadU64_ok_pure hb0; subst b0
  obtain ⟨curSlot, b1, hb1, kb1⟩ := bind_ok_elim kb0
  have ⟨hUb1, _⟩ := getClockSlot_ok_accUnchanged (by omega) hSpHi hb1
  have ⟨hScB1, hDrB1⟩ := stackClean_getClockSlot (by omega) hb1
  obtain ⟨mktArr, b2, hb2, kb2⟩ := bind_ok_elim kb1
  have hAl64 : (((64 : UInt64) + 7) &&& (18446744073709551608 : UInt64)).toNat = 64 := by decide
  have ⟨hUb2, hMaEq⟩ := stackAlloc_ok_accUnchanged (by rw [hAl64]; omega) hb2
  have hMaN : mktArr.toNat = b1.stackSp.toNat - 64 := by
    unfold stackAlloc rawStackAlloc at hb2; dsimp only at hb2; cases hb2
    rw [u64_sub_toNat_noWrap' b1.stackSp _ (by rw [hAl64]; omega), hAl64]
  obtain ⟨reqBuf, b3, hb3, kb3⟩ := bind_ok_elim kb2
  have hAl416 : (((416 : UInt64) + 7) &&& (18446744073709551608 : UInt64)).toNat = 416 := by decide
  have ⟨hUb3, hRbEq⟩ := stackAlloc_ok_accUnchanged (by rw [hAl416, ← hMaEq]; omega) hb3
  have hRbN : reqBuf.toNat = mktArr.toNat - 416 := by
    unfold stackAlloc rawStackAlloc at hb3; dsimp only at hb3; cases hb3
    rw [← hMaEq, u64_sub_toNat_noWrap' mktArr _ (by rw [hAl416]; omega), hAl416]
  obtain ⟨ctxBuf, b4, hb4, kb4⟩ := bind_ok_elim kb3
  have hAl56 : (((56 : UInt64) + 7) &&& (18446744073709551608 : UInt64)).toNat = 56 := by decide
  have ⟨hUb4, hCbEq⟩ := stackAlloc_ok_accUnchanged (by rw [hAl56, ← hRbEq]; omega) hb4
  have hCbN : ctxBuf.toNat = reqBuf.toNat - 56 := by
    unfold stackAlloc rawStackAlloc at hb4; dsimp only at hb4; cases hb4
    rw [← hRbEq, u64_sub_toNat_noWrap' reqBuf _ (by rw [hAl56]; omega), hAl56]
  have hLo : ACC_MEM_LO.toNat = 0x400000000 := rfl; have hHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hSpB1Hi : b1.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hUb1.stackLe hSpHi
  obtain ⟨_, b5, hb5, kb5⟩ := bind_ok_elim kb4; have hsb5 := storeU8_ok_pure hb5
  obtain ⟨_, b6, hb6, kb6⟩ := bind_ok_elim kb5; have hsb6 := storeU8_ok_pure hb6
  obtain ⟨_, b7, hb7, kb7⟩ := bind_ok_elim kb6; have ⟨_, hsb7⟩ := loadU64_ok_pure hb7; subst b7
  obtain ⟨_, b8, hb8, kb8⟩ := bind_ok_elim kb7; have hsb8 := storeU64_ok_pure hb8
  obtain ⟨_, b9, hb9, kb9⟩ := bind_ok_elim kb8; have hsb9 := storeU64_ok_pure hb9
  obtain ⟨_, b10, hb10, kb10⟩ := bind_ok_elim kb9; have hsb10 := storeU64_ok_pure hb10
  obtain ⟨_, b11, hb11, kb11⟩ := bind_ok_elim kb10; have hsb11 := storeU64_ok_pure hb11
  obtain ⟨_, b12, hb12, kb12⟩ := bind_ok_elim kb11; have hsb12 := storeU64_ok_pure hb12
  obtain ⟨_, b13, hb13, kb13⟩ := bind_ok_elim kb12; have hsb13 := storeU64_ok_pure hb13
  obtain ⟨_, b14, hb14, kb14⟩ := bind_ok_elim kb13; have hsb14 := storeU64_ok_pure hb14
  obtain ⟨_, b15, hb15, kb15⟩ := bind_ok_elim kb14; have hsb15 := storeU64_ok_pure hb15
  obtain ⟨_, b16, hb16, kb16⟩ := bind_ok_elim kb15; have hsb16 := storeU64_ok_pure hb16
  obtain ⟨_, b17, hb17, kb17⟩ := bind_ok_elim kb16; have hsb17 := storeU64_ok_pure hb17
  have hWrR8 : ∀ (st : SvmState) (off : UInt64) (v : UInt8), off.toNat < 416 → AccMemUnchanged st (st.writeU8 (reqBuf + off) v) :=
    fun st off v ho => by have := u64_add_toNat_noWrap reqBuf off (by omega); exact writeU8_below_accMemLo_accUnchanged st _ v (by omega)
  have hWrR64 : ∀ (st : SvmState) (off v : UInt64), off.toNat + 8 ≤ 416 → AccMemUnchanged st (st.writeU64 (reqBuf + off) v) :=
    fun st off v ho => by have := u64_add_toNat_noWrap reqBuf off (by omega); exact writeU64_below_accMemLo_accUnchanged st _ v (by omega)
  have hWrC64 : ∀ (st : SvmState) (off v : UInt64), off.toNat + 8 ≤ 56 → AccMemUnchanged st (st.writeU64 (ctxBuf + off) v) :=
    fun st off v ho => by have := u64_add_toNat_noWrap ctxBuf off (by omega); exact writeU64_below_accMemLo_accUnchanged st _ v (by omega)
  have hUb417 : AccMemUnchanged b4 b17 := by
    rw [hsb17, hsb16, hsb15, hsb14, hsb13, hsb12, hsb11, hsb10, hsb9, hsb8, hsb6, hsb5]
    exact (((((((((((hWrR8 b4 0 _ (by decide)).trans (hWrR8 _ 1 _ (by decide))).trans
      (hWrR64 _ 8 _ (by decide))).trans (hWrR64 _ 16 _ (by decide))).trans
      (hWrR64 _ 24 _ (by decide))).trans (hWrC64 _ 0 _ (by decide))).trans
      (hWrC64 _ 8 _ (by decide))).trans (hWrC64 _ 16 _ (by decide))).trans
      (hWrC64 _ 24 _ (by decide))).trans (hWrC64 _ 32 _ (by decide))).trans
      (hWrC64 _ 40 _ (by decide))).trans (hWrC64 _ 48 _ (by decide))
  have hUb17 : AccMemUnchanged s b17 := (((hUb1.trans hUb2).trans hUb3).trans hUb4).trans hUb417
  have hSpB17 : b17.stackSp = ctxBuf := by rw [hsb17, hsb16, hsb15, hsb14, hsb13, hsb12, hsb11, hsb10, hsb9, hsb8, hsb6, hsb5]; exact hCbEq.symm
  have hReqBuf2B17 : b17.mem reqBuf = 2 := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hOutC : ∀ off : UInt64, off.toNat + 8 ≤ 56 → ¬ inSpan (ctxBuf + off) 8 reqBuf := fun off ho hin => by
      have := u64_add_toNat_noWrap ctxBuf off (by omega); unfold inSpan at hin; omega
    have hNwC : ∀ off : UInt64, off.toNat + 8 ≤ 56 → (ctxBuf + off).toNat + 8 < 2 ^ 64 := fun off ho => by
      have := u64_add_toNat_noWrap ctxBuf off (by omega); omega
    have hOutR : ∀ off : UInt64, 1 ≤ off.toNat → off.toNat + 8 ≤ 416 → ¬ inSpan (reqBuf + off) 8 reqBuf := fun off h1' ho hin => by
      have := u64_add_toNat_noWrap reqBuf off (by omega); unfold inSpan at hin; omega
    have hNwR : ∀ off : UInt64, off.toNat + 8 ≤ 416 → (reqBuf + off).toNat + 8 < 2 ^ 64 := fun off ho => by
      have := u64_add_toNat_noWrap reqBuf off (by omega); omega
    have hNe1 : reqBuf ≠ reqBuf + 1 := fun heq => by
      have := u64_add_toNat_noWrap reqBuf 1 (by omega); have := congrArg UInt64.toNat heq; omega
    rw [hsb17, mem_writeU64_outside_pure b16 _ _ _ (hNwC 48 (by decide)) (hOutC 48 (by decide)),
        hsb16, mem_writeU64_outside_pure b15 _ _ _ (hNwC 40 (by decide)) (hOutC 40 (by decide)),
        hsb15, mem_writeU64_outside_pure b14 _ _ _ (hNwC 32 (by decide)) (hOutC 32 (by decide)),
        hsb14, mem_writeU64_outside_pure b13 _ _ _ (hNwC 24 (by decide)) (hOutC 24 (by decide)),
        hsb13, mem_writeU64_outside_pure b12 _ _ _ (hNwC 16 (by decide)) (hOutC 16 (by decide)),
        hsb12, mem_writeU64_outside_pure b11 _ _ _ (hNwC 8  (by decide)) (hOutC 8  (by decide)),
        hsb11, mem_writeU64_outside_pure b10 _ _ _ (hNwC 0  (by decide)) (hOutC 0  (by decide)),
        hsb10, mem_writeU64_outside_pure b9  _ _ _ (hNwR 24 (by decide)) (hOutR 24 (by decide) (by decide)),
        hsb9,  mem_writeU64_outside_pure b8  _ _ _ (hNwR 16 (by decide)) (hOutR 16 (by decide) (by decide)),
        hsb8,  mem_writeU64_outside_pure b6  _ _ _ (hNwR 8  (by decide)) (hOutR 8  (by decide) (by decide)),
        hsb6,  mem_writeU8_other b5 _ _ _ hNe1,
        hsb5,  UInt64.add_zero reqBuf]
    simp [SvmState.writeU8]
  have hCtxRd : ∀ (off1 off2 : UInt64), off1.toNat + 8 ≤ 56 → off2.toNat + 8 ≤ 56 → off1.toNat + 8 ≤ off2.toNat ∨ off2.toNat + 8 ≤ off1.toNat →
      ∀ (st : SvmState) (v : UInt64), (st.writeU64 (ctxBuf + off2) v).readU64 (ctxBuf + off1) = st.readU64 (ctxBuf + off1) :=
    fun off1 off2 h1 h2 hdisj st v => by
      have := u64_add_toNat_noWrap ctxBuf off1 (by omega); have := u64_add_toNat_noWrap ctxBuf off2 (by omega)
      exact readU64_writeU64_disjoint_pure st (ctxBuf + off2) (ctxBuf + off1) v (by omega) (by omega)
        (by rcases hdisj with h' | h'
            · exact Or.inr (by omega)
            · exact Or.inl (by omega))
  have hc0  : b17.readU64 (ctxBuf + 0)  = AccountView.keyPtr dex := by
    rw [hsb17, hCtxRd 0 48 (by decide) (by decide) (by decide), hsb16, hCtxRd 0 40 (by decide) (by decide) (by decide),
        hsb15, hCtxRd 0 32 (by decide) (by decide) (by decide), hsb14, hCtxRd 0 24 (by decide) (by decide) (by decide),
        hsb13, hCtxRd 0 16 (by decide) (by decide) (by decide), hsb12, hCtxRd 0 8  (by decide) (by decide) (by decide),
        hsb11, readU64_writeU64_same_pure]
  have hc8  : b17.readU64 (ctxBuf + 8)  = progId := by
    rw [hsb17, hCtxRd 8 48 (by decide) (by decide) (by decide), hsb16, hCtxRd 8 40 (by decide) (by decide) (by decide),
        hsb15, hCtxRd 8 32 (by decide) (by decide) (by decide), hsb14, hCtxRd 8 24 (by decide) (by decide) (by decide),
        hsb13, hCtxRd 8 16 (by decide) (by decide) (by decide), hsb12, readU64_writeU64_same_pure]
  have hc16 : b17.readU64 (ctxBuf + 16) = ix.ptr := by
    rw [hsb17, hCtxRd 16 48 (by decide) (by decide) (by decide), hsb16, hCtxRd 16 40 (by decide) (by decide) (by decide),
        hsb15, hCtxRd 16 32 (by decide) (by decide) (by decide), hsb14, hCtxRd 16 24 (by decide) (by decide) (by decide),
        hsb13, readU64_writeU64_same_pure]
  have hc24 : b17.readU64 (ctxBuf + 24) = mktArr := by
    rw [hsb17, hCtxRd 24 48 (by decide) (by decide) (by decide), hsb16, hCtxRd 24 40 (by decide) (by decide) (by decide),
        hsb15, hCtxRd 24 32 (by decide) (by decide) (by decide), hsb14, readU64_writeU64_same_pure]
  have hc32 : b17.readU64 (ctxBuf + 32) = reqBuf := by
    rw [hsb17, hCtxRd 32 48 (by decide) (by decide) (by decide), hsb16, hCtxRd 32 40 (by decide) (by decide) (by decide),
        hsb15, readU64_writeU64_same_pure]
  have hc40 : b17.readU64 (ctxBuf + 40) = k8.toUInt64 := by
    rw [hsb17, hCtxRd 40 48 (by decide) (by decide) (by decide), hsb16, readU64_writeU64_same_pure]
  have hc48 : b17.readU64 (ctxBuf + 48) = curSlot := by rw [hsb17, readU64_writeU64_same_pure]
  obtain ⟨afterMkts, b18, hb18, kb18⟩ := bind_ok_elim kb17
  -- Construct the exact `mkts` list from `b18`'s populated `mktArr[0..k)`!
  let mkts : List AccountView := (List.range k8.toUInt64.toNat).map (fun l => b18.readU64 (mktArr + UInt64.ofNat l * 8))
  have hLenMkts : mkts.length = k8.toUInt64.toNat := by simp [mkts]
  have hMktsGet : ∀ (l : Nat) (hl : l < k8.toUInt64.toNat),
      mkts[l]'(by rw [hLenMkts]; exact hl) = b18.readU64 (mktArr + UInt64.ofNat l * 8) := fun l hl => by
    simp [mkts]
  have hPmMask := op23_packedMeta_mask k8.toUInt64 hkGe1 (by have : MAX_LEGS.toNat = 8 := rfl; omega)
  have h7kIff : (n ≥ 7 + k8.toUInt64) ↔ 7 + k8.toUInt64.toNat ≤ n.toNat := by
    have h7 : (7 : UInt64).toNat = 7 := rfl
    have hM8 : MAX_LEGS.toNat = 8 := rfl
    have hadd := u64_add_toNat_noWrap 7 k8.toUInt64 (by omega)
    constructor
    · intro hle; have := UInt64.le_iff_toNat_le.mp hle; omega
    · intro hle; exact UInt64.le_iff_toNat_le.mpr (by omega)
  -- Unpack CPI, `validateMatcherHeader`, `freshCtx`, `argsBuf`, `ctxBuf`, and `settleMatcherOffersLoop`:
  have hSplitCpi : ∃ b19 : SvmState,
      (7 + k8.toUInt64.toNat ≤ n.toNat → b18.mem afterMkts = ABI.nonDupMarker) ∧
      (extraReq n k8.toUInt64 lpPfl matcherProg matcherCtx afterMkts progId (s.readU64 (matcherCtx + ABI.accDataLenOffset)) →
       AccMemUnchanged s b18 →
       256 ≤ b18.stackSp.toNat →
       b18.stackSp.toNat ≤ STACK_MEM_HI.toNat →
       b18.stackSp.toNat ≤ reqBuf.toNat →
       b18.mem reqBuf = 2 →
       readPubkey s (AccountView.keyPtr matcherProg) ≠ splTokenProgId ∧
       b19.stackSp.toNat ≤ b18.stackSp.toNat ∧
       b18.stackSp.toNat - 256 ≤ b19.stackSp.toNat ∧
       (∀ a : UInt64, b18.stackSp.toNat ≤ a.toNat → a.toNat < ACC_MEM_LO.toNat → b19.mem a = b18.mem a) ∧
       (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
         ¬ mcDirty matcherCtx (s.readU64 (matcherCtx + ABI.accDataLenOffset)) a →
         b19.mem a = b18.mem a)) ∧
      (do
        Program.validateMatcherHeader (AccountView.dataPtr matcherCtx) (preSeq + 1)
        let trailCnt : UInt64 := if n > 6 + k8.toUInt64 then n - (6 + k8.toUInt64) else 0
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 progId
        storeU64 freshCtx 8 mktArr
        storeU64 freshCtx 16 k8.toUInt64
        storeU64 freshCtx 24 afterMkts
        storeU64 freshCtx 32 trailCnt
        let argsBuf ← stackAlloc 40
        storeU64 argsBuf 32 freshCtx
        storeU64 ctxBuf 0 ix.ptr
        storeU64 ctxBuf 8 mktArr
        storeU64 ctxBuf 16 (AccountView.dataPtr matcherCtx)
        storeU64 ctxBuf 24 k8.toUInt64
        storeU64 ctxBuf 32 argsBuf
        Program.settleMatcherOffersLoop (AccountView.dataPtr dex) (AccountView.dataPtr takerPfl) (AccountView.dataPtr lpPfl) ctxBuf 0) b19 = .ok () s' := by
    dsimp only at kb18
    split at kb18
    · next hge =>
      have hgeN : 7 + k8.toUInt64.toNat ≤ n.toNat := h7kIff.mp hge
      obtain ⟨eb, x1, hx1, kx1⟩ := bind_ok_elim kb18; have ⟨heb, hsx1⟩ := rawLoadU8_ok_pure hx1; subst x1
      obtain ⟨_, x2, hx2, kx2⟩ := bind_ok_elim kx1; have ⟨hebEq, hsx2⟩ := require_ok_elim hx2; subst x2
      have hAfterNd : b18.mem afterMkts = ABI.nonDupMarker := by change b18.readU8 afterMkts = _; rw [← heb]; exact beq_iff_eq.mp hebEq
      obtain ⟨_, b19, hb19, kb19⟩ := bind_ok_elim kx2
      exact ⟨b19, fun _ => hAfterNd,
        fun hEx hU18 hSp1 hSp2 hSpR hR2 =>
          hCpiRule n k8.toUInt64 lpPfl matcherProg matcherCtx afterMkts progId reqBuf _ afterMkts lpPfl b18 b19
            hEx hU18 hSp1 hSp2 hSpR hR2 (Or.inl ⟨hgeN, hPmMask.1, rfl, rfl⟩) hMpNeP hMcOwn hb19,
        kb19⟩
    · next hnge =>
      have hngeN : ¬ (7 + k8.toUInt64.toNat ≤ n.toNat) := fun h => hnge (h7kIff.mpr h)
      obtain ⟨_, b19, hb19, kb19⟩ := bind_ok_elim kb18
      exact ⟨b19, fun h => False.elim (hngeN h),
        fun hEx hU18 hSp1 hSp2 hSpR hR2 =>
          hCpiRule n k8.toUInt64 lpPfl matcherProg matcherCtx afterMkts progId reqBuf _ 0 0 b18 b19
            hEx hU18 hSp1 hSp2 hSpR hR2 (Or.inr ⟨hngeN, hPmMask.2⟩) hMpNeP hMcOwn hb19,
        kb19⟩
  obtain ⟨b19, hAfterNd18, hCpiRes, kb19⟩ := hSplitCpi
  obtain ⟨_, b20, hb20, kb20⟩ := bind_ok_elim kb19; have ⟨hsb20, _, _, _⟩ := validateMatcherHeader_ok_pure hb20; subst b20
  obtain ⟨freshCtx, b21, hb21, kb21⟩ := bind_ok_elim kb20
  obtain ⟨_, b22, hb22, kb22⟩ := bind_ok_elim kb21; have hsb22 := storeU64_ok_pure hb22
  obtain ⟨_, b23, hb23, kb23⟩ := bind_ok_elim kb22; have hsb23 := storeU64_ok_pure hb23
  obtain ⟨_, b24, hb24, kb24⟩ := bind_ok_elim kb23; have hsb24 := storeU64_ok_pure hb24
  obtain ⟨_, b25, hb25, kb25⟩ := bind_ok_elim kb24; have hsb25 := storeU64_ok_pure hb25
  obtain ⟨_, b26, hb26, kb26⟩ := bind_ok_elim kb25; have hsb26 := storeU64_ok_pure hb26
  obtain ⟨argsBuf, b27, hb27, kb27⟩ := bind_ok_elim kb26
  obtain ⟨_, b28, hb28, kb28⟩ := bind_ok_elim kb27; have hsb28 := storeU64_ok_pure hb28
  obtain ⟨_, b29, hb29, kb29⟩ := bind_ok_elim kb28; have hsb29 := storeU64_ok_pure hb29
  obtain ⟨_, b30, hb30, kb30⟩ := bind_ok_elim kb29; have hsb30 := storeU64_ok_pure hb30
  obtain ⟨_, b31, hb31, kb31⟩ := bind_ok_elim kb30; have hsb31 := storeU64_ok_pure hb31
  obtain ⟨_, b32, hb32, kb32⟩ := bind_ok_elim kb31; have hsb32 := storeU64_ok_pure hb32
  obtain ⟨_, b33, hb33, kb33⟩ := bind_ok_elim kb32; have hsb33 := storeU64_ok_pure hb33
  -- Helper: invoke `prepMatcherOffersLoop_spec` once `dex` & `progId` bounds are available!
  have hPrep : ValidAccBuf dex DexOff.size → ACC_MEM_LO.toNat ≤ progId.toNat → progId.toNat + 32 < 2 ^ 64 →
      b18.stackSp = b17.stackSp ∧ b18.cpiHandler = b17.cpiHandler ∧
      (∀ a : UInt64,
        (a.toNat < reqBuf.toNat + 32 ∨ (reqBuf.toNat + 416 ≤ a.toNat ∧ a.toNat < mktArr.toNat) ∨ mktArr.toNat + 64 ≤ a.toNat) →
        b18.mem a = b17.mem a) ∧
      ((∀ d a, d < k8.toUInt64.toNat → CursorReachableN mkt0 b17 d a →
          ACC_MEM_LO.toNat ≤ a.toNat ∧ (b17.mem a = ABI.nonDupMarker → a.toNat + 88 < 2 ^ 64)) →
       CursorReachableN mkt0 b17 k8.toUInt64.toNat afterMkts ∧
       ∀ l : Nat, l < k8.toUInt64.toNat →
         let m := b18.readU64 (mktArr + UInt64.ofNat l * 8)
         CursorReachableN mkt0 b17 l m ∧ b17.readU64 (m + ABI.accDataLenOffset) = MktOff.size ∧
         b17.mem m = ABI.nonDupMarker) ∧
      (∀ l : Nat, l < k8.toUInt64.toNat →
        let m := b18.readU64 (mktArr + UInt64.ofNat l * 8)
        ValidAccBuf m MktOff.size →
        readPubkey b17 (AccountView.ownerPtr m) = readPubkey b17 progId ∧
        b17.readU64 (m + ABI.accDataLenOffset) = MktOff.size ∧
        b17.readU32 (AccountView.dataPtr m) = MAGIC_MARKET ∧
        readPubkey b17 (AccountView.keyPtr dex) = readPubkey b17 (AccountView.dataPtr m + MktOff.dex) ∧
        (∀ l' : Nat, l' < l →
          ValidAccBuf (b18.readU64 (mktArr + UInt64.ofNat l' * 8)) MktOff.size →
          b17.readU64 (AccountView.dataPtr (b18.readU64 (mktArr + UInt64.ofNat l' * 8)) + MktOff.marketId) ≠
          b17.readU64 (AccountView.dataPtr m + MktOff.marketId))) := fun hDexBuf hProgLo hProgHi => by
    have hDexK : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr dex).toNat ∧ (AccountView.keyPtr dex).toNat + 32 < 2 ^ 64 := by
      have := hDexBuf.1; have := hDexBuf.2; have : ABI.accKeyOffset.toNat = 8 := rfl; have : DexOff.size.toNat = 208 := rfl
      have := u64_add_toNat_noWrap dex ABI.accKeyOffset (by omega)
      exact ⟨by unfold AccountView.keyPtr; omega, by unfold AccountView.keyPtr; omega⟩
    have hP := prepMatcherOffersLoop_spec hkLe8 (by omega) (by omega) (by omega) hDexK ⟨hProgLo, hProgHi⟩
      MAX_LEGS.toNat 0 mkt0 afterMkts b17 b18 (by decide) hc0 hc8 hc16 hc24 hc32 hc40 hc48 hb18
    refine ⟨hP.1, hP.2.1, fun a ha => hP.2.2.1 a ?_, fun hSlot => ?_,
      fun l hl => hP.2.2.2.2 l (Nat.zero_le _) hl⟩
    · rcases ha with h1 | ⟨h1, h2⟩ | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨h1, by have : (0 : UInt64).toNat = 0 := rfl; omega⟩)
      · exact Or.inr (Or.inr h1)
    · have ⟨hAf, hMl⟩ := hP.2.2.2.1 hSlot
      exact ⟨hAf, fun l hl => hMl l (Nat.zero_le _) hl⟩
  have hNodupOfLtNe : ∀ {α : Type} (l : List α),
      (∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), i < j → l[i]'hi ≠ l[j]'hj) → l.Nodup := by
    intro α l
    induction l with
    | nil => intro _; exact List.nodup_nil
    | cons x xs ih =>
      intro hlt
      refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih (fun i j hi hj hij => hlt (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij))⟩
      rw [List.mem_iff_getElem] at hmem; obtain ⟨j, hj, hxj⟩ := hmem
      exact hlt 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (Nat.zero_lt_succ _) hxj.symm
  refine ⟨n, k8.toUInt64, dex, takerPfl, takerOwner, lpPfl, matcherProg, matcherCtx, afterMkts, ix, progId, mkts,
    h0, ha1, ha2, ha3, ha4, ha5, hkGe1, hkLe8, hnGe6k, hLenMkts, hSig, hTpNeLp,
    hDexOwn, hDexLen, hDexMag, hTpOwn, hTpLen, hTpMag, hLpOwn, hLpLen, hLpMag,
    hTpDex, hLpDex, hTpOwnKey, hMcKey, hMpNeP, hMcOwn,
    ⟨hNd0, hNd1, hNd2, hNd3, hNd4, hNd5⟩, ?_, ?_, ?_⟩
  · -- Part 0: `afterMkts` + all `k` markets are `CursorReachableN` from `matcherCtx` in `s`, with `nonDupMarker`!
    intro hSlotMc hDexBuf hProgLo hProgHi
    have ⟨_, _, hMemB18, hReach17, _⟩ := hPrep hDexBuf hProgLo hProgHi
    have hM0Reach : CursorReachableN matcherCtx s 1 mkt0 := .next .zero ha6
    have hSlotM0S : ∀ d a, d < k8.toUInt64.toNat → CursorReachableN mkt0 s d a →
        ACC_MEM_LO.toNat ≤ a.toNat ∧ (s.mem a = ABI.nonDupMarker → a.toNat + 88 < 2 ^ 64) :=
      fun d a hd ha => hSlotMc (1 + d) a (by omega) (cursorReachableN_trans hM0Reach ha)
    have hSlotM017 : ∀ d a, d < k8.toUInt64.toNat → CursorReachableN mkt0 b17 d a →
        ACC_MEM_LO.toNat ≤ a.toNat ∧ (b17.mem a = ABI.nonDupMarker → a.toNat + 88 < 2 ^ 64) :=
      fun d a hd ha =>
        let ⟨hL, hH⟩ := hSlotM0S d a hd (cursorReachableN_of_memAbove hSlotM0S hUb17.memAbove (by omega) ha)
        ⟨hL, fun hm => hH (by rw [← hUb17.memAbove a hL]; exact hm)⟩
    have ⟨hAfter17, hMkts17⟩ := hReach17 hSlotM017
    have hAfterS' : CursorReachableN matcherCtx s (1 + k8.toUInt64.toNat) afterMkts :=
      cursorReachableN_trans hM0Reach (cursorReachableN_of_memAbove hSlotM0S hUb17.memAbove (Nat.le_refl _) hAfter17)
    have hAfterS : CursorReachableN matcherCtx s (k8.toUInt64.toNat + 1) afterMkts := by
      simpa [Nat.add_comm] using hAfterS'
    refine ⟨hAfterS, fun h7k hAfLo => ?_, fun m hm => ?_⟩
    · have h1 := hAfterNd18 h7k
      rw [hMemB18 afterMkts (Or.inr (Or.inr (by omega))), hUb17.memAbove afterMkts hAfLo] at h1
      exact h1
    · rw [List.mem_iff_getElem] at hm; obtain ⟨l, hl, rfl⟩ := hm
      rw [hMktsGet l (by omega)]
      have ⟨hR17, hL17, hNd17⟩ := hMkts17 l (by omega)
      have hRS' : CursorReachableN matcherCtx s (1 + l) (b18.readU64 (mktArr + UInt64.ofNat l * 8)) :=
        cursorReachableN_trans hM0Reach (cursorReachableN_of_memAbove hSlotM0S hUb17.memAbove (by omega) hR17)
      have hRS : CursorReachableN matcherCtx s (l + 1) (b18.readU64 (mktArr + UInt64.ofNat l * 8)) := by
        simpa [Nat.add_comm] using hRS'
      have ⟨hmLo, hmHiF⟩ := hSlotMc (l + 1) _ (by omega) hRS
      have hmNdS : s.mem (b18.readU64 (mktArr + UInt64.ofNat l * 8)) = ABI.nonDupMarker := by
        rw [← hUb17.memAbove _ hmLo]; exact hNd17
      have hmHi := hmHiF hmNdS
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have hAdd := u64_add_toNat_noWrap (b18.readU64 (mktArr + UInt64.ofNat l * 8)) ABI.accDataLenOffset (by omega)
      refine ⟨l, by omega, hRS, ?_, hmNdS⟩
      rw [← readU64_eq_of_mem_span_pure b17 s _ (by omega) (fun x hx1 _ => hUb17.memAbove x (by omega))]
      exact hL17
  · -- Part 1: all `k` markets validated + `mkts.Nodup`!
    intro hDexBuf hProgLo hProgHi hMktBufs
    have ⟨_, _, _, _, hMktInfo⟩ := hPrep hDexBuf hProgLo hProgHi
    have hEach : ∀ (l : Nat) (hl : l < k8.toUInt64.toNat),
        let m := b18.readU64 (mktArr + UInt64.ofNat l * 8)
        readPubkey s (AccountView.ownerPtr m) = readPubkey s progId ∧
        s.readU64 (m + ABI.accDataLenOffset) = MktOff.size ∧
        s.readU32 (AccountView.dataPtr m) = MAGIC_MARKET ∧
        readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr m + MktOff.dex) ∧
        (∀ (l' : Nat), l' < l →
          s.readU64 (AccountView.dataPtr (b18.readU64 (mktArr + UInt64.ofNat l' * 8)) + MktOff.marketId) ≠
          s.readU64 (AccountView.dataPtr m + MktOff.marketId)) := fun l hl => by
      have hmIn : b18.readU64 (mktArr + UInt64.ofNat l * 8) ∈ mkts := by
        rw [← hMktsGet l hl]; exact List.getElem_mem ..
      have hMBuf := hMktBufs _ hmIn
      have hMD := validAccBuf_dataPtr hMBuf
      have h416 : MktOff.size.toNat = 416 := rfl; have h208 : DexOff.size.toNat = 208 := rfl
      have hOw := u64_add_toNat_noWrap (b18.readU64 (mktArr + UInt64.ofNat l * 8)) ABI.accOwnerOffset (by have := hMBuf.2; have : ABI.accOwnerOffset.toNat = 40 := rfl; omega)
      have hLn := u64_add_toNat_noWrap (b18.readU64 (mktArr + UInt64.ofNat l * 8)) ABI.accDataLenOffset (by have := hMBuf.2; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
      have hDk := u64_add_toNat_noWrap dex ABI.accKeyOffset (by have := hDexBuf.2; have : ABI.accKeyOffset.toNat = 8 := rfl; omega)
      have hDx := u64_add_toNat_noWrap (AccountView.dataPtr (b18.readU64 (mktArr + UInt64.ofNat l * 8))) MktOff.dex (by have : MktOff.dex.toNat = 16 := rfl; omega)
      have hId := u64_add_toNat_noWrap (AccountView.dataPtr (b18.readU64 (mktArr + UInt64.ofNat l * 8))) MktOff.marketId (by have : MktOff.marketId.toNat = 8 := rfl; omega)
      have : ABI.accOwnerOffset.toNat = 40 := rfl; have : ABI.accDataLenOffset.toNat = 80 := rfl
      have : ABI.accKeyOffset.toNat = 8 := rfl; have : MktOff.dex.toNat = 16 := rfl; have : MktOff.marketId.toNat = 8 := rfl
      have ⟨hO, hLe, hMg, hD, hDs⟩ := hMktInfo l hl hMBuf
      refine ⟨by rw [← hUb17.readPubkey_eq (AccountView.ownerPtr _) (by have := hMBuf.1; unfold AccountView.ownerPtr; omega) (by have := hMBuf.2; unfold AccountView.ownerPtr; omega),
                     ← hUb17.readPubkey_eq progId hProgLo hProgHi]; exact hO,
        by rw [← hUb17.readU64_eq _ (by have := hMBuf.1; omega) (by have := hMBuf.2; omega)]; exact hLe,
        by have hMagEq : b17.readU32 (AccountView.dataPtr (b18.readU64 (mktArr + UInt64.ofNat l * 8))) =
               s.readU32 (AccountView.dataPtr (b18.readU64 (mktArr + UInt64.ofNat l * 8))) := by
             have := readU32_eq_of_memEqRange b17 s rfl rfl (base := AccountView.dataPtr (b18.readU64 (mktArr + UInt64.ofNat l * 8))) (sz := 4)
               (fun a ha => hUb17.memAbove a (by unfold inSpan at ha; omega)) (by have : (4 : UInt64).toNat = 4 := rfl; omega) (off := 0) (by decide)
             simpa using this
           rw [← hMagEq]; exact hMg,
        by rw [← hUb17.readPubkey_eq (AccountView.keyPtr dex) (by have := hDexBuf.1; unfold AccountView.keyPtr; omega) (by have := hDexBuf.2; unfold AccountView.keyPtr; omega),
               ← hUb17.readPubkey_eq _ (by omega) (by omega)]; exact hD,
        fun l' hl' => by
          have hmIn' : b18.readU64 (mktArr + UInt64.ofNat l' * 8) ∈ mkts := by
            rw [← hMktsGet l' (by omega)]; exact List.getElem_mem ..
          have hMBuf' := hMktBufs _ hmIn'
          have hMD' := validAccBuf_dataPtr hMBuf'
          have hId' := u64_add_toNat_noWrap (AccountView.dataPtr (b18.readU64 (mktArr + UInt64.ofNat l' * 8))) MktOff.marketId (by omega)
          rw [← hUb17.readU64_eq _ (by omega) (by omega), ← hUb17.readU64_eq _ (by omega) (by omega)]
          exact hDs l' hl' hMBuf'⟩
    refine ⟨fun m hm => ?_, ?_⟩
    · rw [List.mem_iff_getElem] at hm; obtain ⟨l, hl, rfl⟩ := hm
      rw [hMktsGet l (by omega)]
      have ⟨h1', h2', h3', h4', _⟩ := hEach l (by omega)
      exact ⟨h1', h2', h3', h4'⟩
    · apply hNodupOfLtNe
      intro i1 i2 hi1 hi2 hlt heq
      rw [hMktsGet i1 (by omega), hMktsGet i2 (by omega)] at heq
      have hNe := (hEach i2 (by omega)).2.2.2.2 i1 hlt
      rw [heq] at hNe; exact hNe rfl
  · -- Part 2: Full MultiMkt conservation + frame outside `{dex, takerPfl, lpPfl, mkts}` and `mcDirty`!
    intro mcLen hMcLen hDexBuf hProgLo hProgHi hEx hMktBufs hValidAll hPairDisj
      hMcDisjD hMcDisjTp hMcDisjLp hMcDisjMkts hRewBps
    have ⟨hSpB18, hCpiB18, hMemB18, _, hMktInfo⟩ := hPrep hDexBuf hProgLo hProgHi
    have hUb18 : AccMemUnchanged s b18 :=
      hUb17.trans ⟨fun a ha => hMemB18 a (Or.inr (Or.inr (by omega))), by rw [hSpB18]; exact Nat.le_refl _, hCpiB18⟩
    have hSpB18Eq : b18.stackSp = ctxBuf := hSpB18.trans hSpB17
    have hReqBuf2B18 : b18.mem reqBuf = 2 := by
      rw [hMemB18 reqBuf (Or.inl (by omega))]; exact hReqBuf2B17
    have ⟨hMpNeSplS, hSp19Le, hSp19Dr, hStack19, hAcc19⟩ := hCpiRes (by rw [hMcLen]; exact hEx) hUb18
      (by rw [hSpB18Eq]; omega) (by rw [hSpB18Eq]; omega) (by rw [hSpB18Eq]; omega) hReqBuf2B18
    have hAcc19Out : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
        ¬ mcDirty matcherCtx mcLen a → b19.mem a = s.mem a := fun a ha hNotMc => by
      rw [hAcc19 a ha (by rw [hMcLen]; exact hNotMc), hUb18.memAbove a ha]
    have hAl40 : (((40 : UInt64) + 7) &&& (18446744073709551608 : UInt64)).toNat = 40 := by decide
    have ⟨hUb21, hFcEq⟩ := stackAlloc_ok_accUnchanged (by rw [hAl40]; rw [hSpB18Eq] at hSp19Dr; omega) hb21
    have hFcN : freshCtx.toNat = b19.stackSp.toNat - 40 := by
      unfold stackAlloc rawStackAlloc at hb21; dsimp only at hb21; cases hb21
      rw [u64_sub_toNat_noWrap' b19.stackSp _ (by rw [hAl40]; rw [hSpB18Eq] at hSp19Dr; omega), hAl40]
    have hSpB26 : b26.stackSp = freshCtx := by rw [hsb26, hsb25, hsb24, hsb23, hsb22]; exact hFcEq.symm
    have ⟨hUb27, hAbEq⟩ := stackAlloc_ok_accUnchanged (by rw [hAl40, hSpB26]; rw [hSpB18Eq] at hSp19Dr; omega) hb27
    have hAbN : argsBuf.toNat = freshCtx.toNat - 40 := by
      unfold stackAlloc rawStackAlloc at hb27; dsimp only at hb27; cases hb27
      rw [hSpB26, u64_sub_toNat_noWrap' freshCtx _ (by rw [hAl40]; rw [hSpB18Eq] at hSp19Dr; omega), hAl40]
    have hSpB33 : b33.stackSp = argsBuf := by
      rw [hsb33, hsb32, hsb31, hsb30, hsb29, hsb28]; exact hAbEq.symm
    have hWrF64 : ∀ (st : SvmState) (off v : UInt64), off.toNat + 8 ≤ 40 → AccMemUnchanged st (st.writeU64 (freshCtx + off) v) :=
      fun st off v ho => by have := u64_add_toNat_noWrap freshCtx off (by rw [hSpB18Eq] at hSp19Le; omega); exact writeU64_below_accMemLo_accUnchanged st _ v (by rw [hSpB18Eq] at hSp19Le; omega)
    have hWrA64 : ∀ (st : SvmState) (off v : UInt64), off.toNat + 8 ≤ 40 → AccMemUnchanged st (st.writeU64 (argsBuf + off) v) :=
      fun st off v ho => by have := u64_add_toNat_noWrap argsBuf off (by rw [hSpB18Eq] at hSp19Le; omega); exact writeU64_below_accMemLo_accUnchanged st _ v (by rw [hSpB18Eq] at hSp19Le; omega)
    have hUb1933 : AccMemUnchanged b19 b33 := by
      have h1 : AccMemUnchanged b21 b26 := by
        rw [hsb26, hsb25, hsb24, hsb23, hsb22]
        exact ((((hWrF64 b21 0 _ (by decide)).trans (hWrF64 _ 8 _ (by decide))).trans
          (hWrF64 _ 16 _ (by decide))).trans (hWrF64 _ 24 _ (by decide))).trans (hWrF64 _ 32 _ (by decide))
      have h2 : AccMemUnchanged b27 b33 := by
        rw [hsb33, hsb32, hsb31, hsb30, hsb29, hsb28]
        exact (((((hWrA64 b27 32 _ (by decide)).trans (hWrC64 _ 0 _ (by decide))).trans
          (hWrC64 _ 8 _ (by decide))).trans (hWrC64 _ 16 _ (by decide))).trans
          (hWrC64 _ 24 _ (by decide))).trans (hWrC64 _ 32 _ (by decide))
      exact ((hUb21.trans h1).trans hUb27).trans h2
    have hB33OutMc : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
        ¬ mcDirty matcherCtx mcLen a → b33.mem a = s.mem a := fun a ha hNotMc =>
      (hUb1933.memAbove a ha).trans (hAcc19Out a ha hNotMc)
    -- Verify `b33` reads for `ctxBuf[0..40]` and `mktArr[0..k*8)`:
    have hB33c0 : b33.readU64 (ctxBuf + 0) = ix.ptr := by
      rw [hsb33, hCtxRd 0 32 (by decide) (by decide) (by decide), hsb32, hCtxRd 0 24 (by decide) (by decide) (by decide),
          hsb31, hCtxRd 0 16 (by decide) (by decide) (by decide), hsb30, hCtxRd 0 8  (by decide) (by decide) (by decide),
          hsb29, readU64_writeU64_same_pure]
    have hB33c8 : b33.readU64 (ctxBuf + 8) = mktArr := by
      rw [hsb33, hCtxRd 8 32 (by decide) (by decide) (by decide), hsb32, hCtxRd 8 24 (by decide) (by decide) (by decide),
          hsb31, hCtxRd 8 16 (by decide) (by decide) (by decide), hsb30, readU64_writeU64_same_pure]
    have hB33c16 : b33.readU64 (ctxBuf + 16) = AccountView.dataPtr matcherCtx := by
      rw [hsb33, hCtxRd 16 32 (by decide) (by decide) (by decide), hsb32, hCtxRd 16 24 (by decide) (by decide) (by decide),
          hsb31, readU64_writeU64_same_pure]
    have hB33c24 : b33.readU64 (ctxBuf + 24) = k8.toUInt64 := by
      rw [hsb33, hCtxRd 24 32 (by decide) (by decide) (by decide), hsb32, readU64_writeU64_same_pure]
    have hB33c32 : b33.readU64 (ctxBuf + 32) = argsBuf := by rw [hsb33, readU64_writeU64_same_pure]
    have hB33Arr : ∀ (l : Nat) (hl : l < k8.toUInt64.toNat),
        b33.readU64 (mktArr + UInt64.ofNat l * 8) = mkts[l]'(by rw [hLenMkts]; exact hl) := fun l hl => by
      rw [hMktsGet l hl]
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have hM8 : MAX_LEGS.toNat = 8 := rfl
      have hSp19Le' : b19.stackSp.toNat ≤ ctxBuf.toNat := by rw [← hSpB18Eq]; exact hSp19Le
      have hlN : (UInt64.ofNat l).toNat = l := by
        show (BitVec.ofNat 64 l).toNat = l; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hl8 : (UInt64.ofNat l * 8).toNat = l * 8 := by
        rw [UInt64.toNat_mul, hlN, h8, Nat.mod_eq_of_lt (by omega)]
      have hAdd := u64_add_toNat_noWrap mktArr (UInt64.ofNat l * 8) (by omega)
      have hMemEq : ∀ a : UInt64, (mktArr + UInt64.ofNat l * 8).toNat ≤ a.toNat → a.toNat < (mktArr + UInt64.ofNat l * 8).toNat + 8 →
          b33.mem a = b18.mem a := fun a h1 h2 => by
        have hOutC : ∀ off : UInt64, off.toNat + 8 ≤ 56 → ¬ inSpan (ctxBuf + off) 8 a := fun off ho hin => by
          have := u64_add_toNat_noWrap ctxBuf off (by omega); unfold inSpan at hin; omega
        have hNwC : ∀ off : UInt64, off.toNat + 8 ≤ 56 → (ctxBuf + off).toNat + 8 < 2 ^ 64 := fun off ho => by
          have := u64_add_toNat_noWrap ctxBuf off (by omega); omega
        have hOutA : ¬ inSpan (argsBuf + 32) 8 a := fun hin => by
          have := u64_add_toNat_noWrap argsBuf 32 (by omega); unfold inSpan at hin; omega
        have hOutF : ∀ off : UInt64, off.toNat + 8 ≤ 40 → ¬ inSpan (freshCtx + off) 8 a := fun off ho hin => by
          have := u64_add_toNat_noWrap freshCtx off (by omega); unfold inSpan at hin; omega
        have hNwF : ∀ off : UInt64, off.toNat + 8 ≤ 40 → (freshCtx + off).toNat + 8 < 2 ^ 64 := fun off ho => by
          have := u64_add_toNat_noWrap freshCtx off (by omega); omega
        have hSp27Mem : b27.mem a = b26.mem a := by unfold stackAlloc rawStackAlloc at hb27; dsimp only at hb27; cases hb27; rfl
        have hSp21Mem : b21.mem a = b19.mem a := by unfold stackAlloc rawStackAlloc at hb21; dsimp only at hb21; cases hb21; rfl
        rw [hsb33, mem_writeU64_outside_pure b32 _ a _ (hNwC 32 (by decide)) (hOutC 32 (by decide)),
            hsb32, mem_writeU64_outside_pure b31 _ a _ (hNwC 24 (by decide)) (hOutC 24 (by decide)),
            hsb31, mem_writeU64_outside_pure b30 _ a _ (hNwC 16 (by decide)) (hOutC 16 (by decide)),
            hsb30, mem_writeU64_outside_pure b29 _ a _ (hNwC 8  (by decide)) (hOutC 8  (by decide)),
            hsb29, mem_writeU64_outside_pure b28 _ a _ (hNwC 0  (by decide)) (hOutC 0  (by decide)),
            hsb28, mem_writeU64_outside_pure b27 _ a _ (by have := u64_add_toNat_noWrap argsBuf 32 (by omega); omega) hOutA,
            hSp27Mem,
            hsb26, mem_writeU64_outside_pure b25 _ a _ (hNwF 32 (by decide)) (hOutF 32 (by decide)),
            hsb25, mem_writeU64_outside_pure b24 _ a _ (hNwF 24 (by decide)) (hOutF 24 (by decide)),
            hsb24, mem_writeU64_outside_pure b23 _ a _ (hNwF 16 (by decide)) (hOutF 16 (by decide)),
            hsb23, mem_writeU64_outside_pure b22 _ a _ (hNwF 8  (by decide)) (hOutF 8  (by decide)),
            hsb22, mem_writeU64_outside_pure b21 _ a _ (hNwF 0  (by decide)) (hOutF 0  (by decide)),
            hSp21Mem,
            hStack19 a (by rw [hSpB18Eq]; omega) (by omega)]
      exact readU64_eq_of_mem_span_pure b33 b18 _ (by omega) hMemEq
    have hNodup : mkts.Nodup := by
      apply hNodupOfLtNe
      intro i1 i2 hi1 hi2 hlt heq
      rw [hMktsGet i1 (by omega), hMktsGet i2 (by omega)] at heq
      have hm1 : b18.readU64 (mktArr + UInt64.ofNat i2 * 8) ∈ mkts := by rw [← hMktsGet i2 (by omega)]; exact List.getElem_mem ..
      have hm2 : b18.readU64 (mktArr + UInt64.ofNat i1 * 8) ∈ mkts := by rw [← hMktsGet i1 (by omega)]; exact List.getElem_mem ..
      have hNe := (hMktInfo i2 (by omega) (hMktBufs _ hm1)).2.2.2.2 i1 hlt (hMktBufs _ hm2)
      rw [heq] at hNe; exact hNe rfl
    have hB33Rew : ∀ m ∈ mkts, (b33.readU64 (AccountView.dataPtr m + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat := fun m hm => by
      have hLm := hValidAll m hm
      have h416 : MktOff.size.toNat = 416 := rfl; have h352 : MktOff.rewardBps.toNat = 352 := rfl
      have := u64_add_toNat_noWrap (AccountView.dataPtr m) MktOff.rewardBps (by have := hLm.l1.mHi; omega)
      rw [readU64_eq_of_mem_span_pure b33 s _ (by have := hLm.l1.mHi; omega) (fun a h1 h2 =>
        hB33OutMc a (by have := hLm.l1.mLo; omega)
          (hMcDisjMkts m hm a ⟨by omega, by omega⟩))]
      exact hRewBps m hm
    have hSpB33Le : b33.stackSp.toNat ≤ s.stackSp.toNat :=
      Nat.le_trans hUb1933.stackLe (Nat.le_trans hSp19Le hUb18.stackLe)
    have hSp19Le' : b19.stackSp.toNat ≤ ctxBuf.toNat := by rw [← hSpB18Eq]; exact hSp19Le
    have hSp19Dr' : ctxBuf.toNat - 256 ≤ b19.stackSp.toNat := by rw [← hSpB18Eq]; exact hSp19Dr
    exact ⟨hMpNeSplS, op23_finish_tail hLenMkts hkGe1 hkLe8 hNodup hValidAll hPairDisj
      hMcDisjD hMcDisjTp hMcDisjLp hMcDisjMkts hSpLo hDrB1 hSpB1Hi hMaN hRbN hCbN
      hSp19Le' hSp19Dr' hFcN hAbN hSpB33 hSpB33Le
      hB33c0 hB33c8 hB33c16 hB33c24 hB33c32 hB33Arr hB33Rew hB33OutMc kb33⟩

/-- **Relaxed Agave Op 23 (`handleTradeWithMatcher`) End-to-End Spec (`compiled_op23_tradeWithMatcher_spec_agave`)**:
    Uses the relaxed `AgaveMatcherCpiLaw percProg ACC_MEM_LO s.cpiHandler` (derived directly from
    `LeanSVM.Verify.CpiPolicy`!), allows `matcherCtx` to mutate its own lamports `+72..+80`,
    `dataLen` `+80..+88`, and `+10240` realloc bytes, exposes `afterMkts` and all non-dup markers
    on slots `0..5`, `mkts`, and optional `afterMkts`, and preserves every other account byte! -/
theorem compiled_op23_tradeWithMatcher_spec_agave
    {input : Ptr} {s s' : SvmState} {percProg : Pubkey}
    (hMatcherCpi : AgaveMatcherCpiLaw percProg ACC_MEM_LO s.cpiHandler)
    (hSpLo : 32768 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleTradeWithMatcher input s = .ok () s') :
    ∃ (n k : UInt64) (dex takerPfl takerOwner lpPfl matcherProg matcherCtx afterMkts : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr) (mkts : List AccountView),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      AccountView.nextCursor dex s = .ok takerPfl s ∧
      AccountView.nextCursor takerPfl s = .ok takerOwner s ∧
      AccountView.nextCursor takerOwner s = .ok lpPfl s ∧
      AccountView.nextCursor lpPfl s = .ok matcherProg s ∧
      AccountView.nextCursor matcherProg s = .ok matcherCtx s ∧
      1 ≤ k.toNat ∧ k.toNat ≤ MAX_LEGS.toNat ∧ 6 + k.toNat ≤ n.toNat ∧ mkts.length = k.toNat ∧
      s.readU8 (takerOwner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.keyPtr takerPfl) ≠ readPubkey s (AccountView.keyPtr lpPfl) ∧
      readPubkey s (AccountView.ownerPtr dex) = readPubkey s progId ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU32 (AccountView.dataPtr dex) = MAGIC_DEX ∧
      readPubkey s (AccountView.ownerPtr takerPfl) = readPubkey s progId ∧
      s.readU64 (takerPfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr takerPfl) = MAGIC_PORTFOLIO ∧
      readPubkey s (AccountView.ownerPtr lpPfl) = readPubkey s progId ∧
      s.readU64 (lpPfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr lpPfl) = MAGIC_PORTFOLIO ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr takerPfl + PflOff.dex) ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr lpPfl + PflOff.dex) ∧
      readPubkey s (AccountView.keyPtr takerOwner) = readPubkey s (AccountView.dataPtr takerPfl + PflOff.owner) ∧
      readPubkey s (AccountView.keyPtr matcherCtx) = readPubkey s (AccountView.dataPtr lpPfl + PflOff.matcherCtx) ∧
      readPubkey s (AccountView.keyPtr matcherProg) ≠ readPubkey s progId ∧
      readPubkey s (AccountView.ownerPtr matcherCtx) = readPubkey s (AccountView.keyPtr matcherProg) ∧
      (s.mem dex = ABI.nonDupMarker ∧ s.mem takerPfl = ABI.nonDupMarker ∧
       s.mem takerOwner = ABI.nonDupMarker ∧ s.mem lpPfl = ABI.nonDupMarker ∧
       s.mem matcherProg = ABI.nonDupMarker ∧ s.mem matcherCtx = ABI.nonDupMarker) ∧
      ((∀ d a, d < k.toNat + 1 → CursorReachableN matcherCtx s d a →
          ACC_MEM_LO.toNat ≤ a.toNat ∧ (s.mem a = ABI.nonDupMarker → a.toNat + 88 < 2 ^ 64)) →
       ValidAccBuf dex DexOff.size →
       ACC_MEM_LO.toNat ≤ progId.toNat → progId.toNat + 32 < 2 ^ 64 →
       CursorReachableN matcherCtx s (k.toNat + 1) afterMkts ∧
       (7 + k.toNat ≤ n.toNat → ACC_MEM_LO.toNat ≤ afterMkts.toNat → s.mem afterMkts = ABI.nonDupMarker) ∧
       ∀ m ∈ mkts, ∃ d, d < k.toNat ∧ CursorReachableN matcherCtx s (d + 1) m ∧
         s.readU64 (m + ABI.accDataLenOffset) = MktOff.size ∧ s.mem m = ABI.nonDupMarker) ∧
      (ValidAccBuf dex DexOff.size →
       ACC_MEM_LO.toNat ≤ progId.toNat → progId.toNat + 32 < 2 ^ 64 →
       (∀ m ∈ mkts, ValidAccBuf m MktOff.size) →
       (∀ m ∈ mkts,
         readPubkey s (AccountView.ownerPtr m) = readPubkey s progId ∧
         s.readU64 (m + ABI.accDataLenOffset) = MktOff.size ∧
         s.readU32 (AccountView.dataPtr m) = MAGIC_MARKET ∧
         readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr m + MktOff.dex)) ∧
       mkts.Nodup) ∧
      (∀ (mcLen : UInt64),
        s.readU64 (matcherCtx + ABI.accDataLenOffset) = mcLen →
        ValidAccBuf dex DexOff.size →
        ACC_MEM_LO.toNat ≤ matcherCtx.toNat →
        matcherCtx.toNat + 88 + mcLen.toNat + 10240 < 2 ^ 64 →
        ACC_MEM_LO.toNat ≤ (AccountView.keyPtr matcherProg).toNat →
        (AccountView.keyPtr matcherProg).toNat + 32 < 2 ^ 64 →
        ACC_MEM_LO.toNat ≤ progId.toNat → progId.toNat + 32 < 2 ^ 64 →
        readPubkey s progId = percProg →
        (7 + k.toNat ≤ n.toNat →
          ACC_MEM_LO.toNat ≤ (AccountView.keyPtr afterMkts).toNat ∧
          (AccountView.keyPtr afterMkts).toNat + 32 < 2 ^ 64 ∧
          ACC_MEM_LO.toNat ≤ (AccountView.keyPtr lpPfl).toNat ∧
          (AccountView.keyPtr lpPfl).toNat + 32 < 2 ^ 64 ∧
          readPubkey s (AccountView.keyPtr afterMkts) ≠ readPubkey s (AccountView.keyPtr matcherCtx) ∧
          readPubkey s (AccountView.keyPtr lpPfl) ≠ readPubkey s (AccountView.keyPtr matcherCtx)) →
        (∀ m ∈ mkts, ValidAccBuf m MktOff.size) →
        (∀ m ∈ mkts, ValidLayout2 (AccountView.dataPtr dex) (AccountView.dataPtr m)
          (AccountView.dataPtr takerPfl) (AccountView.dataPtr lpPfl)) →
        (∀ x ∈ mkts, ∀ y ∈ mkts, x ≠ y →
          spansDisjoint (AccountView.dataPtr x) MktOff.size (AccountView.dataPtr y) MktOff.size) →
        (∀ a, inSpan (AccountView.dataPtr dex) DexOff.size a →
          ¬ (matcherCtx.toNat + 72 ≤ a.toNat ∧ a.toNat < matcherCtx.toNat + 88 + mcLen.toNat + 10240)) →
        (∀ a, inSpan (AccountView.dataPtr takerPfl) PflOff.size a →
          ¬ (matcherCtx.toNat + 72 ≤ a.toNat ∧ a.toNat < matcherCtx.toNat + 88 + mcLen.toNat + 10240)) →
        (∀ a, inSpan (AccountView.dataPtr lpPfl) PflOff.size a →
          ¬ (matcherCtx.toNat + 72 ≤ a.toNat ∧ a.toNat < matcherCtx.toNat + 88 + mcLen.toNat + 10240)) →
        (∀ m ∈ mkts, ∀ a, inSpan (AccountView.dataPtr m) MktOff.size a →
          ¬ (matcherCtx.toNat + 72 ≤ a.toNat ∧ a.toNat < matcherCtx.toNat + 88 + mcLen.toNat + 10240)) →
        (∀ m ∈ mkts, (s.readU64 (AccountView.dataPtr m + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat) →
        readPubkey s (AccountView.keyPtr matcherProg) ≠ splTokenProgId ∧
        (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
          ¬ inSpan (AccountView.dataPtr dex) DexOff.size a →
          ¬ inSpan (AccountView.dataPtr takerPfl) PflOff.size a →
          ¬ inSpan (AccountView.dataPtr lpPfl) PflOff.size a →
          (∀ m ∈ mkts, ¬ inSpan (AccountView.dataPtr m) MktOff.size a) →
          ¬ (matcherCtx.toNat + 72 ≤ a.toNat ∧ a.toNat < matcherCtx.toNat + 88 + mcLen.toNat + 10240) →
          s'.mem a = s.mem a) ∧
        DexMetaEq (AccountView.dataPtr dex) s s' ∧
        PflMetaEq (AccountView.dataPtr takerPfl) s s' ∧
        PflMetaEq (AccountView.dataPtr lpPfl) s s' ∧
        (∀ m ∈ mkts, MktMetaEq (AccountView.dataPtr m) s s') ∧
        dexFiveSum s' (AccountView.dataPtr dex) = dexFiveSum s (AccountView.dataPtr dex) ∧
        (s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat +
            pflCap s (AccountView.dataPtr takerPfl) + pflCap s (AccountView.dataPtr lpPfl) =
          (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat +
            pflCap s' (AccountView.dataPtr takerPfl) + pflCap s' (AccountView.dataPtr lpPfl) ∧
        (s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat +
            mkts.foldl (fun acc m => acc + mktIns s (AccountView.dataPtr m)) 0 =
          (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat +
            mkts.foldl (fun acc m => acc + mktIns s' (AccountView.dataPtr m)) 0 ∧
        (s'.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat +
            mkts.foldl (fun acc m => acc + mktRes s (AccountView.dataPtr m)) 0 =
          (s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat +
            mkts.foldl (fun acc m => acc + mktRes s' (AccountView.dataPtr m)) 0 ∧
        (s'.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat +
            mkts.foldl (fun acc m => acc + mktRew s (AccountView.dataPtr m)) 0 =
          (s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat +
            mkts.foldl (fun acc m => acc + mktRew s' (AccountView.dataPtr m)) 0 ∧
        (∀ m ∈ mkts, s.mem (AccountView.dataPtr m + MktOff.status) = STATUS_TOMBSTONED →
          mktIns s' (AccountView.dataPtr m) = mktIns s (AccountView.dataPtr m) ∧
          mktRes s' (AccountView.dataPtr m) = mktRes s (AccountView.dataPtr m) ∧
          mktRew s' (AccountView.dataPtr m) = mktRew s (AccountView.dataPtr m)) ∧
        s'.stackSp.toNat ≤ s.stackSp.toNat ∧
        (∀ m ∈ mkts, MktInsPres (AccountView.dataPtr m) s s')) := by
  let mcDirty : AccountView → UInt64 → UInt64 → Prop := fun mc mcLen a =>
    mc.toNat + 72 ≤ a.toNat ∧ a.toNat < mc.toNat + 88 + mcLen.toNat + 10240
  let extraReq : UInt64 → UInt64 → AccountView → AccountView → AccountView → AccountView → Ptr → UInt64 → Prop :=
    fun n k lpPfl matcherProg matcherCtx afterMkts progId mcLen =>
      ACC_MEM_LO.toNat ≤ matcherCtx.toNat ∧
      matcherCtx.toNat + 88 + mcLen.toNat + 10240 < 2 ^ 64 ∧
      ACC_MEM_LO.toNat ≤ (AccountView.keyPtr matcherProg).toNat ∧
      (AccountView.keyPtr matcherProg).toNat + 32 < 2 ^ 64 ∧
      ACC_MEM_LO.toNat ≤ progId.toNat ∧ progId.toNat + 32 < 2 ^ 64 ∧
      readPubkey s progId = percProg ∧
      (7 + k.toNat ≤ n.toNat →
        ACC_MEM_LO.toNat ≤ (AccountView.keyPtr afterMkts).toNat ∧
        (AccountView.keyPtr afterMkts).toNat + 32 < 2 ^ 64 ∧
        ACC_MEM_LO.toNat ≤ (AccountView.keyPtr lpPfl).toNat ∧
        (AccountView.keyPtr lpPfl).toNat + 32 < 2 ^ 64 ∧
        readPubkey s (AccountView.keyPtr afterMkts) ≠ readPubkey s (AccountView.keyPtr matcherCtx) ∧
        readPubkey s (AccountView.keyPtr lpPfl) ≠ readPubkey s (AccountView.keyPtr matcherCtx))
  obtain ⟨n, k, dex, tp, to, lp, mp, mc, af, ix, pid, mkts,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, hNd, hP0, hP1, hB⟩ :=
    compiled_op23_tradeWithMatcher_core mcDirty extraReq (fun n k lpPfl matcherProg matcherCtx afterMkts progId reqBuf packedMeta extraAcc lpArg b18 b19
        ⟨hMcLo, hMcHi, hMpLo, hMpHi, hProgLo, hProgHi, hProgEq, hEx⟩ hU18 hSp1 hSp2 hSpR hR2 hPm hMpNeP hMcOwn hCall => by
      have h8 : ABI.accKeyOffset.toNat = 8 := rfl
      have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have hMcK := u64_add_toNat_noWrap matcherCtx ABI.accKeyOffset (by omega)
      have hMcO := u64_add_toNat_noWrap matcherCtx ABI.accOwnerOffset (by omega)
      have hMcD := u64_add_toNat_noWrap matcherCtx ABI.accDataLenOffset (by omega)
      have hMcLen18 : b18.readU64 (matcherCtx + ABI.accDataLenOffset) = s.readU64 (matcherCtx + ABI.accDataLenOffset) :=
        hU18.readU64_eq _ (by omega) (by omega)
      have hMpK18 : readPubkey b18 (AccountView.keyPtr matcherProg) = readPubkey s (AccountView.keyPtr matcherProg) :=
        hU18.readPubkey_eq _ hMpLo hMpHi
      have hMcO18 : readPubkey b18 (AccountView.ownerPtr matcherCtx) = readPubkey s (AccountView.ownerPtr matcherCtx) :=
        hU18.readPubkey_eq _ (by unfold AccountView.ownerPtr; omega) (by unfold AccountView.ownerPtr; omega)
      have hMcK18 : readPubkey b18 (AccountView.keyPtr matcherCtx) = readPubkey s (AccountView.keyPtr matcherCtx) :=
        hU18.readPubkey_eq _ (by unfold AccountView.keyPtr; omega) (by unfold AccountView.keyPtr; omega)
      have hPmDisj : packedMeta &&& 3 = 1 ∨
          (packedMeta &&& 3 = 3 ∧
            ACC_MEM_LO.toNat ≤ (AccountView.keyPtr extraAcc).toNat ∧
            (AccountView.keyPtr extraAcc).toNat + 32 ≤ 2 ^ 64 ∧
            ACC_MEM_LO.toNat ≤ (AccountView.keyPtr lpArg).toNat ∧
            (AccountView.keyPtr lpArg).toNat + 32 ≤ 2 ^ 64 ∧
            readPubkey b18 (AccountView.keyPtr extraAcc) ≠ readPubkey b18 (AccountView.keyPtr matcherCtx) ∧
            readPubkey b18 (AccountView.keyPtr lpArg) ≠ readPubkey b18 (AccountView.keyPtr matcherCtx)) := by
        rcases hPm with ⟨h7k, h3, rfl, rfl⟩ | ⟨_, h1⟩
        · obtain ⟨hAfLo, hAfHi, hLpLo, hLpHi, hAfNe, hLpNe⟩ := hEx h7k
          exact Or.inr ⟨h3, hAfLo, by omega, hLpLo, by omega,
            by rw [hU18.readPubkey_eq _ hAfLo hAfHi, hMcK18]; exact hAfNe,
            by rw [hU18.readPubkey_eq _ hLpLo hLpHi, hMcK18]; exact hLpNe⟩
        · exact Or.inl h1
      have ⟨hNeSpl, hSpLe, hSpDr, hSt, hAcc⟩ := hMatcherCpi matcherProg matcherCtx extraAcc lpArg reqBuf packedMeta b18 b19
        hU18.cpiEq hSp1 hSp2 hSpR hR2 hPmDisj hMpLo (by omega) hMcLo (by rw [hMcLen18]; exact hMcHi)
        (by rw [hMpK18, ← hProgEq]; exact hMpNeP) (by rw [hMcO18, hMpK18]; exact hMcOwn) hCall
      exact ⟨by rw [← hMpK18]; exact hNeSpl, hSpLe, hSpDr, hSt, fun a ha hNot =>
        hAcc a ha (fun dl hdl => by rw [hMcLen18] at hdl; subst hdl; exact hNot)⟩) hSpLo hSpHi h
  exact ⟨n, k, dex, tp, to, lp, mp, mc, af, ix, pid, mkts,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, hNd, hP0, hP1,
    fun mcLen hMcLen hDB hMcLo hMcHi hMpLo hMpHi hPLo hPHi hPEq hEx hMB hVL hPD hDD hDT hDL hDM hRB =>
      hB mcLen hMcLen hDB hPLo hPHi ⟨hMcLo, hMcHi, hMpLo, hMpHi, hPLo, hPHi, hPEq, hEx⟩
        hMB hVL hPD hDD hDT hDL hDM hRB⟩

/-- Extended Op 23 (`handleTradeWithMatcher`) spec (backward-compatible legacy `WorldInv` projection). -/
theorem compiled_op23_tradeWithMatcher_spec_ext
    {input : Ptr} {s s' : SvmState}
    (hMatcherCpi : LegacyStrictMatcherCpiLaw ACC_MEM_LO s.cpiHandler)
    (hSpLo : 32768 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleTradeWithMatcher input s = .ok () s') :
    ∃ (n k : UInt64) (dex takerPfl takerOwner lpPfl matcherProg matcherCtx : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr) (mkts : List AccountView),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      AccountView.nextCursor dex s = .ok takerPfl s ∧
      AccountView.nextCursor takerPfl s = .ok takerOwner s ∧
      AccountView.nextCursor takerOwner s = .ok lpPfl s ∧
      AccountView.nextCursor lpPfl s = .ok matcherProg s ∧
      AccountView.nextCursor matcherProg s = .ok matcherCtx s ∧
      1 ≤ k.toNat ∧ k.toNat ≤ MAX_LEGS.toNat ∧ 6 + k.toNat ≤ n.toNat ∧ mkts.length = k.toNat ∧
      s.readU8 (takerOwner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.keyPtr takerPfl) ≠ readPubkey s (AccountView.keyPtr lpPfl) ∧
      readPubkey s (AccountView.ownerPtr dex) = readPubkey s progId ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU32 (AccountView.dataPtr dex) = MAGIC_DEX ∧
      readPubkey s (AccountView.ownerPtr takerPfl) = readPubkey s progId ∧
      s.readU64 (takerPfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr takerPfl) = MAGIC_PORTFOLIO ∧
      readPubkey s (AccountView.ownerPtr lpPfl) = readPubkey s progId ∧
      s.readU64 (lpPfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr lpPfl) = MAGIC_PORTFOLIO ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr takerPfl + PflOff.dex) ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr lpPfl + PflOff.dex) ∧
      readPubkey s (AccountView.keyPtr takerOwner) = readPubkey s (AccountView.dataPtr takerPfl + PflOff.owner) ∧
      readPubkey s (AccountView.keyPtr matcherCtx) = readPubkey s (AccountView.dataPtr lpPfl + PflOff.matcherCtx) ∧
      readPubkey s (AccountView.keyPtr matcherProg) ≠ readPubkey s progId ∧
      readPubkey s (AccountView.ownerPtr matcherCtx) = readPubkey s (AccountView.keyPtr matcherProg) ∧
      ((∀ d a, d < k.toNat + 1 → CursorReachableN matcherCtx s d a → ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 < 2 ^ 64) →
       ValidAccBuf dex DexOff.size →
       ACC_MEM_LO.toNat ≤ progId.toNat → progId.toNat + 32 < 2 ^ 64 →
       ∀ m ∈ mkts, ∃ d, d < k.toNat ∧ CursorReachableN matcherCtx s (d + 1) m ∧ s.readU64 (m + ABI.accDataLenOffset) = MktOff.size) ∧
      (ValidAccBuf dex DexOff.size →
       ACC_MEM_LO.toNat ≤ progId.toNat → progId.toNat + 32 < 2 ^ 64 →
       (∀ m ∈ mkts, ValidAccBuf m MktOff.size) →
       (∀ m ∈ mkts,
         readPubkey s (AccountView.ownerPtr m) = readPubkey s progId ∧
         s.readU64 (m + ABI.accDataLenOffset) = MktOff.size ∧
         s.readU32 (AccountView.dataPtr m) = MAGIC_MARKET ∧
         readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr m + MktOff.dex)) ∧
       mkts.Nodup) ∧
      (∀ (mcLen : UInt64),
        s.readU64 (matcherCtx + ABI.accDataLenOffset) = mcLen →
        ValidAccBuf dex DexOff.size →
        ValidAccBuf matcherCtx mcLen →
        ACC_MEM_LO.toNat ≤ (AccountView.keyPtr matcherProg).toNat →
        (AccountView.keyPtr matcherProg).toNat + 32 < 2 ^ 64 →
        ACC_MEM_LO.toNat ≤ progId.toNat → progId.toNat + 32 < 2 ^ 64 →
        (∀ m ∈ mkts, ValidAccBuf m MktOff.size) →
        (∀ m ∈ mkts, ValidLayout2 (AccountView.dataPtr dex) (AccountView.dataPtr m)
          (AccountView.dataPtr takerPfl) (AccountView.dataPtr lpPfl)) →
        (∀ x ∈ mkts, ∀ y ∈ mkts, x ≠ y →
          spansDisjoint (AccountView.dataPtr x) MktOff.size (AccountView.dataPtr y) MktOff.size) →
        spansDisjoint (AccountView.dataPtr matcherCtx) mcLen (AccountView.dataPtr dex) DexOff.size →
        spansDisjoint (AccountView.dataPtr matcherCtx) mcLen (AccountView.dataPtr takerPfl) PflOff.size →
        spansDisjoint (AccountView.dataPtr matcherCtx) mcLen (AccountView.dataPtr lpPfl) PflOff.size →
        (∀ m ∈ mkts, spansDisjoint (AccountView.dataPtr matcherCtx) mcLen (AccountView.dataPtr m) MktOff.size) →
        (∀ m ∈ mkts, (s.readU64 (AccountView.dataPtr m + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat) →
        readPubkey s (AccountView.keyPtr matcherProg) ≠ splTokenProgId ∧
        (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
          ¬ inSpan (AccountView.dataPtr dex) DexOff.size a →
          ¬ inSpan (AccountView.dataPtr takerPfl) PflOff.size a →
          ¬ inSpan (AccountView.dataPtr lpPfl) PflOff.size a →
          (∀ m ∈ mkts, ¬ inSpan (AccountView.dataPtr m) MktOff.size a) →
          ¬ inSpan (AccountView.dataPtr matcherCtx) mcLen a →
          s'.mem a = s.mem a) ∧
        DexMetaEq (AccountView.dataPtr dex) s s' ∧
        PflMetaEq (AccountView.dataPtr takerPfl) s s' ∧
        PflMetaEq (AccountView.dataPtr lpPfl) s s' ∧
        (∀ m ∈ mkts, MktMetaEq (AccountView.dataPtr m) s s') ∧
        dexFiveSum s' (AccountView.dataPtr dex) = dexFiveSum s (AccountView.dataPtr dex) ∧
        (s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat +
            pflCap s (AccountView.dataPtr takerPfl) + pflCap s (AccountView.dataPtr lpPfl) =
          (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat +
            pflCap s' (AccountView.dataPtr takerPfl) + pflCap s' (AccountView.dataPtr lpPfl) ∧
        (s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat +
            mkts.foldl (fun acc m => acc + mktIns s (AccountView.dataPtr m)) 0 =
          (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat +
            mkts.foldl (fun acc m => acc + mktIns s' (AccountView.dataPtr m)) 0 ∧
        (s'.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat +
            mkts.foldl (fun acc m => acc + mktRes s (AccountView.dataPtr m)) 0 =
          (s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat +
            mkts.foldl (fun acc m => acc + mktRes s' (AccountView.dataPtr m)) 0 ∧
        (s'.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat +
            mkts.foldl (fun acc m => acc + mktRew s (AccountView.dataPtr m)) 0 =
          (s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat +
            mkts.foldl (fun acc m => acc + mktRew s' (AccountView.dataPtr m)) 0 ∧
        (∀ m ∈ mkts, s.mem (AccountView.dataPtr m + MktOff.status) = STATUS_TOMBSTONED →
          mktIns s' (AccountView.dataPtr m) = mktIns s (AccountView.dataPtr m) ∧
          mktRes s' (AccountView.dataPtr m) = mktRes s (AccountView.dataPtr m) ∧
          mktRew s' (AccountView.dataPtr m) = mktRew s (AccountView.dataPtr m)) ∧
        s'.stackSp.toNat ≤ s.stackSp.toNat ∧
        (∀ m ∈ mkts, MktInsPres (AccountView.dataPtr m) s s')) := by
  let mcDirty : AccountView → UInt64 → UInt64 → Prop := fun mc mcLen a =>
    inSpan (AccountView.dataPtr mc) mcLen a
  let extraReq : UInt64 → UInt64 → AccountView → AccountView → AccountView → AccountView → Ptr → UInt64 → Prop :=
    fun _ _ _ matcherProg matcherCtx _ _ mcLen =>
      ValidAccBuf matcherCtx mcLen ∧
      ACC_MEM_LO.toNat ≤ (AccountView.keyPtr matcherProg).toNat ∧
      (AccountView.keyPtr matcherProg).toNat + 32 < 2 ^ 64
  obtain ⟨n, k, dex, tp, to, lp, mp, mc, _, ix, pid, mkts,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, _, hP0, hP1, hB⟩ :=
    compiled_op23_tradeWithMatcher_core mcDirty extraReq (fun _ _ _ matcherProg matcherCtx _ _ reqBuf packedMeta extraAcc lpArg b18 b19
        ⟨hMcBuf, hMpLo, hMpHi⟩ hU18 _ _ _ _ _ _ hMcOwn hCall => by
      have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have := hMcBuf.1; have := hMcBuf.2
      have hMcO := u64_add_toNat_noWrap matcherCtx ABI.accOwnerOffset (by omega)
      have hMcD := u64_add_toNat_noWrap matcherCtx ABI.accDataLenOffset (by omega)
      have hMcLen18 : b18.readU64 (matcherCtx + ABI.accDataLenOffset) = s.readU64 (matcherCtx + ABI.accDataLenOffset) :=
        hU18.readU64_eq _ (by omega) (by omega)
      have hMpK18 : readPubkey b18 (AccountView.keyPtr matcherProg) = readPubkey s (AccountView.keyPtr matcherProg) :=
        hU18.readPubkey_eq _ hMpLo hMpHi
      have hMcO18 : readPubkey b18 (AccountView.ownerPtr matcherCtx) = readPubkey s (AccountView.ownerPtr matcherCtx) :=
        hU18.readPubkey_eq _ (by unfold AccountView.ownerPtr; omega) (by unfold AccountView.ownerPtr; omega)
      have ⟨hNeSpl, hSpLe, hSpDr, hSt, hAcc⟩ := hMatcherCpi matcherProg matcherCtx extraAcc lpArg reqBuf packedMeta b18 b19
        hU18.cpiEq (by rw [hMcO18, hMpK18]; exact hMcOwn) hCall
      exact ⟨by rw [← hMpK18]; exact hNeSpl, hSpLe, hSpDr, hSt, fun a ha hNot =>
        hAcc a ha (fun dl hdl => by rw [hMcLen18] at hdl; subst hdl; exact hNot)⟩) hSpLo hSpHi h
  exact ⟨n, k, dex, tp, to, lp, mp, mc, ix, pid, mkts,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27,
    fun hS hDB hPLo hPHi m hm =>
      let ⟨d, hd, hr, hl, _⟩ := (hP0 (fun d a hd hr => ⟨(hS d a hd hr).1, fun _ => (hS d a hd hr).2⟩) hDB hPLo hPHi).2.2 m hm
      ⟨d, hd, hr, hl⟩,
    hP1,
    fun mcLen hMcLen hDB hMcB hMpLo hMpHi hPLo hPHi hMB hVL hPD hDD hDT hDL hDM hRB =>
      hB mcLen hMcLen hDB hPLo hPHi ⟨hMcB, hMpLo, hMpHi⟩ hMB hVL hPD
        (fun a ha => spansDisjoint_not_inSpan' hDD.symm ha)
        (fun a ha => spansDisjoint_not_inSpan' hDT.symm ha)
        (fun a ha => spansDisjoint_not_inSpan' hDL.symm ha)
        (fun m hm a ha => spansDisjoint_not_inSpan' (hDM m hm).symm ha) hRB⟩

/-- **Op 23 (`handleTradeWithMatcher`) Compiled End-to-End Spec** (backward-compatible projection). -/
theorem compiled_op23_tradeWithMatcher_spec
    {input : Ptr} {s s' : SvmState}
    (hMatcherCpi : LegacyStrictMatcherCpiLaw ACC_MEM_LO s.cpiHandler)
    (hSpLo : 32768 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleTradeWithMatcher input s = .ok () s') :
    ∃ (n k : UInt64) (dex takerPfl takerOwner lpPfl matcherProg matcherCtx : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr) (mkts : List AccountView),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      AccountView.nextCursor dex s = .ok takerPfl s ∧
      AccountView.nextCursor takerPfl s = .ok takerOwner s ∧
      AccountView.nextCursor takerOwner s = .ok lpPfl s ∧
      AccountView.nextCursor lpPfl s = .ok matcherProg s ∧
      AccountView.nextCursor matcherProg s = .ok matcherCtx s ∧
      1 ≤ k.toNat ∧ k.toNat ≤ MAX_LEGS.toNat ∧ 6 + k.toNat ≤ n.toNat ∧ mkts.length = k.toNat ∧
      s.readU8 (takerOwner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.keyPtr takerPfl) ≠ readPubkey s (AccountView.keyPtr lpPfl) ∧
      readPubkey s (AccountView.ownerPtr dex) = readPubkey s progId ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU32 (AccountView.dataPtr dex) = MAGIC_DEX ∧
      readPubkey s (AccountView.ownerPtr takerPfl) = readPubkey s progId ∧
      s.readU64 (takerPfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr takerPfl) = MAGIC_PORTFOLIO ∧
      readPubkey s (AccountView.ownerPtr lpPfl) = readPubkey s progId ∧
      s.readU64 (lpPfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr lpPfl) = MAGIC_PORTFOLIO ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr takerPfl + PflOff.dex) ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr lpPfl + PflOff.dex) ∧
      readPubkey s (AccountView.keyPtr takerOwner) = readPubkey s (AccountView.dataPtr takerPfl + PflOff.owner) ∧
      readPubkey s (AccountView.keyPtr matcherCtx) = readPubkey s (AccountView.dataPtr lpPfl + PflOff.matcherCtx) ∧
      readPubkey s (AccountView.keyPtr matcherProg) ≠ readPubkey s progId ∧
      readPubkey s (AccountView.ownerPtr matcherCtx) = readPubkey s (AccountView.keyPtr matcherProg) ∧
      ((∀ d a, d < k.toNat + 1 → CursorReachableN matcherCtx s d a → ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 < 2 ^ 64) →
       ValidAccBuf dex DexOff.size →
       ACC_MEM_LO.toNat ≤ progId.toNat → progId.toNat + 32 < 2 ^ 64 →
       ∀ m ∈ mkts, ∃ d, d < k.toNat ∧ CursorReachableN matcherCtx s (d + 1) m ∧ s.readU64 (m + ABI.accDataLenOffset) = MktOff.size) ∧
      (ValidAccBuf dex DexOff.size →
       ACC_MEM_LO.toNat ≤ progId.toNat → progId.toNat + 32 < 2 ^ 64 →
       (∀ m ∈ mkts, ValidAccBuf m MktOff.size) →
       (∀ m ∈ mkts,
         readPubkey s (AccountView.ownerPtr m) = readPubkey s progId ∧
         s.readU64 (m + ABI.accDataLenOffset) = MktOff.size ∧
         s.readU32 (AccountView.dataPtr m) = MAGIC_MARKET ∧
         readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr m + MktOff.dex)) ∧
       mkts.Nodup) ∧
      (∀ (mcLen : UInt64),
        s.readU64 (matcherCtx + ABI.accDataLenOffset) = mcLen →
        ValidAccBuf dex DexOff.size →
        ValidAccBuf matcherCtx mcLen →
        ACC_MEM_LO.toNat ≤ (AccountView.keyPtr matcherProg).toNat →
        (AccountView.keyPtr matcherProg).toNat + 32 < 2 ^ 64 →
        ACC_MEM_LO.toNat ≤ progId.toNat → progId.toNat + 32 < 2 ^ 64 →
        (∀ m ∈ mkts, ValidAccBuf m MktOff.size) →
        (∀ m ∈ mkts, ValidLayout2 (AccountView.dataPtr dex) (AccountView.dataPtr m)
          (AccountView.dataPtr takerPfl) (AccountView.dataPtr lpPfl)) →
        (∀ x ∈ mkts, ∀ y ∈ mkts, x ≠ y →
          spansDisjoint (AccountView.dataPtr x) MktOff.size (AccountView.dataPtr y) MktOff.size) →
        spansDisjoint (AccountView.dataPtr matcherCtx) mcLen (AccountView.dataPtr dex) DexOff.size →
        spansDisjoint (AccountView.dataPtr matcherCtx) mcLen (AccountView.dataPtr takerPfl) PflOff.size →
        spansDisjoint (AccountView.dataPtr matcherCtx) mcLen (AccountView.dataPtr lpPfl) PflOff.size →
        (∀ m ∈ mkts, spansDisjoint (AccountView.dataPtr matcherCtx) mcLen (AccountView.dataPtr m) MktOff.size) →
        (∀ m ∈ mkts, (s.readU64 (AccountView.dataPtr m + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat) →
        readPubkey s (AccountView.keyPtr matcherProg) ≠ splTokenProgId ∧
        (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
          ¬ inSpan (AccountView.dataPtr dex) DexOff.size a →
          ¬ inSpan (AccountView.dataPtr takerPfl) PflOff.size a →
          ¬ inSpan (AccountView.dataPtr lpPfl) PflOff.size a →
          (∀ m ∈ mkts, ¬ inSpan (AccountView.dataPtr m) MktOff.size a) →
          ¬ inSpan (AccountView.dataPtr matcherCtx) mcLen a →
          s'.mem a = s.mem a) ∧
        DexMetaEq (AccountView.dataPtr dex) s s' ∧
        PflMetaEq (AccountView.dataPtr takerPfl) s s' ∧
        PflMetaEq (AccountView.dataPtr lpPfl) s s' ∧
        (∀ m ∈ mkts, MktMetaEq (AccountView.dataPtr m) s s') ∧
        dexFiveSum s' (AccountView.dataPtr dex) = dexFiveSum s (AccountView.dataPtr dex) ∧
        (s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat +
            pflCap s (AccountView.dataPtr takerPfl) + pflCap s (AccountView.dataPtr lpPfl) =
          (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat +
            pflCap s' (AccountView.dataPtr takerPfl) + pflCap s' (AccountView.dataPtr lpPfl) ∧
        (s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat +
            mkts.foldl (fun acc m => acc + mktIns s (AccountView.dataPtr m)) 0 =
          (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat +
            mkts.foldl (fun acc m => acc + mktIns s' (AccountView.dataPtr m)) 0 ∧
        (s'.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat +
            mkts.foldl (fun acc m => acc + mktRes s (AccountView.dataPtr m)) 0 =
          (s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat +
            mkts.foldl (fun acc m => acc + mktRes s' (AccountView.dataPtr m)) 0 ∧
        (s'.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat +
            mkts.foldl (fun acc m => acc + mktRew s (AccountView.dataPtr m)) 0 =
          (s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat +
            mkts.foldl (fun acc m => acc + mktRew s' (AccountView.dataPtr m)) 0 ∧
        (∀ m ∈ mkts, s.mem (AccountView.dataPtr m + MktOff.status) = STATUS_TOMBSTONED →
          mktIns s' (AccountView.dataPtr m) = mktIns s (AccountView.dataPtr m) ∧
          mktRes s' (AccountView.dataPtr m) = mktRes s (AccountView.dataPtr m) ∧
          mktRew s' (AccountView.dataPtr m) = mktRew s (AccountView.dataPtr m)) ∧
        s'.stackSp.toNat ≤ s.stackSp.toNat) := by
  obtain ⟨n, k, dex, tp, to, lp, mp, mc, ix, pid, mkts,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, hB⟩ :=
    compiled_op23_tradeWithMatcher_spec_ext hMatcherCpi hSpLo hSpHi h
  exact ⟨n, k, dex, tp, to, lp, mp, mc, ix, pid, mkts,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, fun mcLen a b c d e f g hi hj hk hl hm hn ho hp =>
      let r := hB mcLen a b c d e f g hi hj hk hl hm hn ho hp
      ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1,
       r.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.2.1,
       r.2.2.2.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩

end Percolator.UserSecurity
