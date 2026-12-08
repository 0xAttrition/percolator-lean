/-
  Percolator.Verify.KernelSpecs
  Unified `WritesWithin` / `MemStackOr` + accounting/math specifications for ALL 12 shared
  kernel helpers in `Percolator.Program` directly over `SvmState` using `LeanSVM.Verify`:
    1.  `kernel_creditMarketFromLoser_spec`  (senior `insFronted → I_m` repay + `cumRepaid` + `R_m` credit)
    2.  `kernel_writeOffShortfall_spec`      (bad-debt `buffer` charge + `cumBadDebtPaid` + `creditMarketFromLoser`)
    3.  `kernel_settleFirewallLoss_spec`     (P1 firewall inequality + P4 value identity + 5-bucket + fronting + buffer)
    4.  `kernel_realizeFrontedPnl_spec` & `kernel_realizeWinnerPnl_spec` (U7 escrow + bounded fronting + `cumFronted` + P4 + 5-bucket)
    5.  `kernel_creditTradeFee_spec`         (100% trade fees to rewards + 5-bucket conservation)
    6.  `kernel_sweepResolvedDust_spec`      (S2 dust, `insFronted` write-off, orphanIns & orphanBuf routing + 5-bucket)
    7.  `kernel_syncLegMargins_spec` & `kernel_freeLegIfEmpty_spec` (zero-sum lockedMm rebalance)
    8.  `kernel_settleAndRefreshLeg_spec`    (unified P1 + P4 + 5-bucket + buffer-death winddown + other-7-legs frozen)
    9.  `kernel_applyExecSpread_spec` & `kernel_validateMatcherLeg_spec` (zero-sum + M1–M3 clamp)
    10. `kernel_tradeCore_core_spec` & `kernel_tradeNettedCore_core_spec` (5-bucket + ADL + frontCounter + bufUnchanged + P4)
    11. `kernel_checkFundingCfg_spec`         (S2 funding-rate cap)
    12. `kernel_checkAllLegsFreshLoop_spec` & `kernel_checkAllLegsFlatLoop_spec` (AccMemUnchanged + flat/fresh loops)

  Pure Lean 4 kernel: `[propext, Classical.choice, Quot.sound]` ONLY —
  0 `sorry`, 0 `bv_decide`, 0 `native_decide`, 0 heartbeat bumps, 0 warnings,
  0 `UserSecurity.*` references.
-/
import Percolator.Verify.Spec

namespace Percolator.Verify.KernelSpecs

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator
open Percolator.Verify
open Percolator.Verify.Spec

/-! ===========================================================================
    SECTION 1: GEOMETRY, STACK-BUDGET, WRITE-FOOTPRINT & MATH PRIMITIVE SPECS
    =========================================================================== -/

/-- Valid account-memory span `[base, base + len)` strictly above stack memory without wrap. -/
def SpanValid (base len : Ptr) : Prop :=
  STACK_MEM_HI.toNat ≤ base.toNat ∧ base.toNat + len.toNat < 2 ^ 64

abbrev DexPtrValid (dData : Ptr) : Prop := SpanValid dData DexOff.size
abbrev MktPtrValid (mData : Ptr) : Prop := SpanValid mData MktOff.size
abbrev PflPtrValid (fData : Ptr) : Prop := SpanValid fData PflOff.size

export LeanSVM.Verify.MathSpecs (
  StackRoom StackStep StackRoom.mono StackStep.refl StackStep.trans StackStep.room_after StackStep.of_mulDiv)

/-- Region combining stack memory `[0, STACK_MEM_HI)` with an account-memory footprint `R`. -/
def MemStackOr (R : UInt64 → Prop) : UInt64 → Prop :=
  fun x => x.toNat < STACK_MEM_HI.toNat ∨ R x

/-- Account memory (`≥ STACK_MEM_HI`) is byte-for-byte unchanged. -/
def AccMemUnchanged (s s' : SvmState) : Prop :=
  memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)

theorem stackStep_mono {s1 s2 : SvmState} {k1 k2 : Nat}
    (h : StackStep s1 s2 k1) (hle : k1 ≤ k2) : StackStep s1 s2 k2 :=
  ⟨by have := h.1; omega, h.2⟩

theorem AccMemUnchanged.refl (s : SvmState) : AccMemUnchanged s s :=
  memEqOutside_refl s.mem _

theorem AccMemUnchanged.trans {s1 s2 s3 : SvmState}
    (h12 : AccMemUnchanged s1 s2) (h23 : AccMemUnchanged s2 s3) : AccMemUnchanged s1 s3 :=
  memEqOutside_trans h23 h12

theorem AccMemUnchanged.to_memStackOr {s s' : SvmState} {R : UInt64 → Prop}
    (h : AccMemUnchanged s s') : memEqOutside s'.mem s.mem (MemStackOr R) :=
  DoStep.memEqOutside_union_left h

theorem SpanValid.off_noWrap {base len off : Ptr} {w : Nat}
    (hv : SpanValid base len) (hfit : off.toNat + w ≤ len.toNat) (hw : 0 < w) :
    (base + off).toNat = base.toNat + off.toNat ∧
    (base + off).toNat + w ≤ 2 ^ 64 ∧
    STACK_MEM_HI.toNat ≤ (base + off).toNat := by
  have h1 : (base + off).toNat = base.toNat + off.toNat :=
    u64_add_toNat_noWrap (by have := hv.2; omega)
  exact ⟨h1, by have := hv.2; omega, by have := hv.1; omega⟩

theorem SpanValid.inSpan_sub {base len off w x : UInt64}
    (hv : SpanValid base len) (hfit : off.toNat + w.toNat ≤ len.toNat)
    (hx : inSpan (base + off) w x) : inSpan base len x := by
  by_cases hw : w.toNat = 0
  · unfold inSpan at hx; omega
  · exact DoStep.inSpan_offset_sub_nat (by have := hv.2; omega) hfit hx

theorem SpanValid.memEqOutside_readU8 {s s' : SvmState} {R : UInt64 → Prop}
    {base len off : UInt64} (hv : SpanValid base len) (hfit : off.toNat + 1 ≤ len.toNat)
    (hOut : memEqOutside s'.mem s.mem (MemStackOr R))
    (hDisj : ¬ R (base + off)) :
    s'.readU8 (base + off) = s.readU8 (base + off) :=
  DoStep.readU8_eq_of_mem_eq_outside hOut fun h =>
    h.elim (fun hlt => by have := (hv.off_noWrap hfit (by decide)).2.2; omega) hDisj

theorem SpanValid.memEqOutside_readU16 {s s' : SvmState} {R : UInt64 → Prop}
    {base len off : UInt64} (hv : SpanValid base len) (hfit : off.toNat + 2 ≤ len.toNat)
    (hOut : memEqOutside s'.mem s.mem (MemStackOr R))
    (hDisj : ∀ x, inSpan (base + off) 2 x → ¬ R x) :
    s'.readU16 (base + off) = s.readU16 (base + off) :=
  have ⟨_, hNW, hSt⟩ := hv.off_noWrap hfit (by decide)
  DoStep.readU16_eq_of_mem_eq_outside hNW hOut fun x hx h =>
    h.elim (fun hlt => by unfold inSpan at hx; omega) (hDisj x hx)

theorem SpanValid.memEqOutside_readU64 {s s' : SvmState} {R : UInt64 → Prop}
    {base len off : UInt64} (hv : SpanValid base len) (hfit : off.toNat + 8 ≤ len.toNat)
    (hOut : memEqOutside s'.mem s.mem (MemStackOr R))
    (hDisj : ∀ x, inSpan (base + off) 8 x → ¬ R x) :
    s'.readU64 (base + off) = s.readU64 (base + off) :=
  have ⟨_, hNW, hSt⟩ := hv.off_noWrap hfit (by decide)
  DoStep.readU64_eq_of_mem_eq_outside hNW hOut fun x hx h =>
    h.elim (fun hlt => by unfold inSpan at hx; omega) (hDisj x hx)

theorem SpanValid.memEqOutside_readPubkey {s s' : SvmState} {R : UInt64 → Prop}
    {base len off : UInt64} (hv : SpanValid base len) (hfit : off.toNat + 32 ≤ len.toNat)
    (hOut : memEqOutside s'.mem s.mem (MemStackOr R))
    (hDisj : ∀ x, inSpan (base + off) 32 x → ¬ R x) :
    readPubkey s' (base + off) = readPubkey s (base + off) :=
  have ⟨_, hNW, hSt⟩ := hv.off_noWrap hfit (by decide)
  DoStep.readPubkey_eq_of_mem_eq_outside hNW hOut fun x hx h =>
    h.elim (fun hlt => by unfold inSpan at hx; omega) (hDisj x hx)

theorem memEqOutside_readU64_disj_span {s s' : SvmState} {R : UInt64 → Prop}
    {b1 l1 base len off : UInt64}
    (hv : SpanValid base len) (hfit : off.toNat + 8 ≤ len.toNat)
    (hOut : memEqOutside s'.mem s.mem (MemStackOr R))
    (hSub : ∀ x, R x → inSpan b1 l1 x)
    (hDisj : spansDisjoint b1 l1 base len) :
    s'.readU64 (base + off) = s.readU64 (base + off) :=
  hv.memEqOutside_readU64 hfit hOut fun x hx hr =>
    not_inSpan_of_spansDisjoint hDisj (hv.inSpan_sub hfit hx) (hSub x hr)

theorem memEqOutside_readU8_disj_span {s s' : SvmState} {R : UInt64 → Prop}
    {b1 l1 base len off : UInt64}
    (hv : SpanValid base len) (hfit : off.toNat + 1 ≤ len.toNat)
    (hOut : memEqOutside s'.mem s.mem (MemStackOr R))
    (hSub : ∀ x, R x → inSpan b1 l1 x)
    (hDisj : spansDisjoint b1 l1 base len) :
    s'.readU8 (base + off) = s.readU8 (base + off) :=
  hv.memEqOutside_readU8 hfit hOut fun hr =>
    not_inSpan_of_spansDisjoint hDisj
      (hv.inSpan_sub (w := 1) hfit ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩)
      (hSub _ hr)

theorem spanValid_field_disj {base len off1 w1 off2 w2 x : UInt64}
    (hv : SpanValid base len)
    (h1 : off1.toNat + w1.toNat ≤ len.toNat) (h2 : off2.toNat + w2.toNat ≤ len.toNat)
    (hd : FieldSpan.disjoint ⟨off1, w1⟩ ⟨off2, w2⟩ = true)
    (hx : inSpan (base + off1) w1 x) : ¬ inSpan (base + off2) w2 x := by
  have hsd := FieldSpan.disjoint_sound (f1 := ⟨off1, w1⟩) (f2 := ⟨off2, w2⟩) (base := base) hd
    (by dsimp only; have := hv.2; omega) (by dsimp only; have := hv.2; omega)
  exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hsd) hx

theorem spanValid_disj_other_acct {b1 l1 o1 w1 b2 l2 o2 w2 x : UInt64}
    (hv1 : SpanValid b1 l1) (hv2 : SpanValid b2 l2)
    (h1 : o1.toNat + w1.toNat ≤ l1.toNat) (h2 : o2.toNat + w2.toNat ≤ l2.toNat)
    (hd : spansDisjoint b1 l1 b2 l2)
    (hx : inSpan (b1 + o1) w1 x) : ¬ inSpan (b2 + o2) w2 x := fun hx2 =>
  not_inSpan_of_spansDisjoint hd (hv2.inSpan_sub h2 hx2) (hv1.inSpan_sub h1 hx)

/-! #### 1.1 Portfolio Leg Pointer Geometry (`legPtrAt`) -/

theorem legPtrAt_toNat {fData slotIdx : UInt64}
    (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8) :
    (Program.legPtrAt fData slotIdx).toNat = fData.toNat + 144 + slotIdx.toNat * 104 := by
  unfold Program.legPtrAt
  have hHdr : PflOff.headerSize.toNat = 144 := rfl
  have hStr : PflOff.legStride.toNat = 104 := rfl
  have hSz  : PflOff.size.toNat = 976 := rfl
  have hMul : (slotIdx * PflOff.legStride).toNat = slotIdx.toNat * 104 := by
    rw [UInt64.toNat_mul, hStr, Nat.mod_eq_of_lt (by omega)]
  have hA1 : (fData + PflOff.headerSize).toNat = fData.toNat + 144 := by
    rw [u64_add_toNat_noWrap (by have := hf.2; omega), hHdr]
  rw [u64_add_toNat_noWrap (by rw [hA1, hMul]; have := hf.2; omega), hA1, hMul]

theorem legPtrAt_spanValid {fData slotIdx : UInt64}
    (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8) :
    SpanValid (Program.legPtrAt fData slotIdx) PflOff.legStride := by
  have hLp := legPtrAt_toNat hf hIdx
  have hStr : PflOff.legStride.toNat = 104 := rfl
  have hSz  : PflOff.size.toNat = 976 := rfl
  exact ⟨by have := hf.1; omega, by have := hf.2; omega⟩

theorem legPtrAt_inSpan_pfl {fData slotIdx x : UInt64}
    (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hx : inSpan (Program.legPtrAt fData slotIdx) PflOff.legStride x) :
    inSpan fData PflOff.size x := by
  have hLp := legPtrAt_toNat hf hIdx
  have hStr : PflOff.legStride.toNat = 104 := rfl
  have hSz  : PflOff.size.toNat = 976 := rfl
  unfold inSpan at hx ⊢; omega

theorem legPtrAt_disj_hdr {fData slotIdx : UInt64}
    (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8) :
    spansDisjoint fData PflOff.headerSize (Program.legPtrAt fData slotIdx) PflOff.legStride := by
  have hLp := legPtrAt_toNat hf hIdx
  have hHdr : PflOff.headerSize.toNat = 144 := rfl
  left; omega

theorem legPtrAt_disj_other {fData i j : UInt64}
    (hf : PflPtrValid fData) (hi : i.toNat < 8) (hj : j.toNat < 8) (hne : i ≠ j) :
    spansDisjoint (Program.legPtrAt fData i) PflOff.legStride
                  (Program.legPtrAt fData j) PflOff.legStride := by
  have hLi := legPtrAt_toNat hf hi
  have hLj := legPtrAt_toNat hf hj
  have hStr : PflOff.legStride.toNat = 104 := rfl
  have hneN : i.toNat ≠ j.toNat := fun h => hne (UInt64.toNat_inj.mp h)
  unfold spansDisjoint
  by_cases hlt : i.toNat < j.toNat
  · left; omega
  · right; omega

/-! #### 1.2 Exact `mulHi64`, `mulDiv64Sat`, `mulDiv64CeilSat`, `deriveAdlU64` -/

private theorem u64_and_ff32 (x : UInt64) : (x &&& (0xFFFFFFFF : UInt64)).toNat = x.toNat % 2 ^ 32 := by
  have hEq : x &&& (0xFFFFFFFF : UInt64) = UInt64.ofNat (x.toNat % 2 ^ 32) := by
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hMask : ((0xFFFFFFFF : UInt64).toBitVec.getLsbD i) = decide (i < 32) := by
      have hm : (0xFFFFFFFF : UInt64).toBitVec = BitVec.ofNat 64 (2 ^ 32 - 1) := rfl
      rw [hm, BitVec.getLsbD_ofNat]
      by_cases h32 : i < 32
      · simp only [h32, decide_true, hi]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hlt : 2 ^ i ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
        have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
        have hpos2 : 1 ≤ 2 ^ (32 - i) := Nat.pow_pos (by decide)
        have hdiv : (2 ^ 32 - 1) / 2 ^ i = 2 ^ (32 - i) - 1 := by
          have hdec : 2 ^ 32 - 1 = 2 ^ i * (2 ^ (32 - i) - 1) + (2 ^ i - 1) := by
            have hp : 2 ^ i * 2 ^ (32 - i) = 2 ^ 32 := by rw [← Nat.pow_add]; congr 1; omega
            rw [Nat.mul_sub_left_distrib, Nat.mul_one, hp]; omega
          rw [hdec, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
        rw [hdiv]
        have heven : 2 ∣ 2 ^ (32 - i) := by
          have : 2 ^ (32 - i) = 2 * 2 ^ (32 - i - 1) := by rw [← Nat.pow_succ']; congr 1; omega
          rw [this]; exact Nat.dvd_mul_right 2 _
        rcases heven with ⟨q, hq⟩
        have : (2 ^ (32 - i) - 1) % 2 = 1 := by rw [hq]; omega
        simp [this]
      · simp only [h32, decide_false, hi]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hge : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        have hdiv : (2 ^ 32 - 1) / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
        simp [hdiv]
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, hMask]
    change (x.toBitVec.getLsbD i && decide (i < 32)) = (BitVec.ofNat 64 (x.toNat % 2 ^ 32)).getLsbD i
    rw [BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow]
    by_cases h32 : i < 32
    · simp only [hi, h32, decide_true, Bool.and_true, Bool.true_and]
      rfl
    · simp [hi, h32]
  rw [hEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

private theorem u64_shr32 (x : UInt64) : (x >>> (32 : UInt64)).toNat = x.toNat / 2 ^ 32 := by
  have h32 : (32 : UInt64).toNat = 32 := rfl
  rw [UInt64.toNat_shiftRight, h32]
  change x.toNat >>> 32 = x.toNat / 2 ^ 32
  exact Nat.shiftRight_eq_div_pow x.toNat 32

/-- Exact pure-`Nat` semantics of `Program.mulHi64`: `(mulHi64 a b).toNat = (a * b) / 2^64`. -/
theorem mulHi64_toNat (a b : UInt64) :
    (Program.mulHi64 a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
  unfold Program.mulHi64; dsimp only
  let aLo := a &&& (0xFFFFFFFF : UInt64)
  let aHi := a >>> (32 : UInt64)
  let bLo := b &&& (0xFFFFFFFF : UInt64)
  let bHi := b >>> (32 : UInt64)
  let p0 := aLo * bLo; let p1 := aLo * bHi; let p2 := aHi * bLo; let p3 := aHi * bHi
  let mid := (p0 >>> 32) + (p1 &&& 0xFFFFFFFF) + (p2 &&& 0xFFFFFFFF)
  change (p3 + (p1 >>> 32) + (p2 >>> 32) + (mid >>> 32)).toNat = (a.toNat * b.toNat) / 2 ^ 64
  have haLo : aLo.toNat = a.toNat % 2 ^ 32 := u64_and_ff32 a
  have haHi : aHi.toNat = a.toNat / 2 ^ 32 := u64_shr32 a
  have hbLo : bLo.toNat = b.toNat % 2 ^ 32 := u64_and_ff32 b
  have hbHi : bHi.toNat = b.toNat / 2 ^ 32 := u64_shr32 b
  have haLoLt : aLo.toNat < 2 ^ 32 := by rw [haLo]; exact Nat.mod_lt _ (by decide)
  have hbLoLt : bLo.toNat < 2 ^ 32 := by rw [hbLo]; exact Nat.mod_lt _ (by decide)
  have haHiLt : aHi.toNat < 2 ^ 32 := by rw [haHi]; have := a.toNat_lt; omega
  have hbHiLt : bHi.toNat < 2 ^ 32 := by rw [hbHi]; have := b.toNat_lt; omega
  have haEq : a.toNat = aHi.toNat * 2 ^ 32 + aLo.toNat := by
    rw [haHi, haLo, Nat.mul_comm]; exact (Nat.div_add_mod a.toNat (2 ^ 32)).symm
  have hbEq : b.toNat = bHi.toNat * 2 ^ 32 + bLo.toNat := by
    rw [hbHi, hbLo, Nat.mul_comm]; exact (Nat.div_add_mod b.toNat (2 ^ 32)).symm
  have hProdLt : ∀ x y : Nat, x < 2 ^ 32 → y < 2 ^ 32 → x * y < 2 ^ 64 := fun x y hx hy => by
    calc x * y ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
      _ < 2 ^ 64 := by decide
  have hp0 : p0.toNat = aLo.toNat * bLo.toNat := by
    change (aLo * bLo).toNat = _; rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (hProdLt _ _ haLoLt hbLoLt)]
  have hp1 : p1.toNat = aLo.toNat * bHi.toNat := by
    change (aLo * bHi).toNat = _; rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (hProdLt _ _ haLoLt hbHiLt)]
  have hp2 : p2.toNat = aHi.toNat * bLo.toNat := by
    change (aHi * bLo).toNat = _; rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (hProdLt _ _ haHiLt hbLoLt)]
  have hp3 : p3.toNat = aHi.toNat * bHi.toNat := by
    change (aHi * bHi).toNat = _; rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (hProdLt _ _ haHiLt hbHiLt)]
  have hMidLt1 : (p0 >>> 32).toNat + (p1 &&& 0xFFFFFFFF).toNat < 2 ^ 64 := by
    rw [u64_shr32, u64_and_ff32]; have := p0.toNat_lt; have := Nat.mod_lt p1.toNat (by decide : 0 < 2 ^ 32); omega
  have hMidLt2 : ((p0 >>> 32) + (p1 &&& 0xFFFFFFFF)).toNat + (p2 &&& 0xFFFFFFFF).toNat < 2 ^ 64 := by
    rw [u64_add_toNat_noWrap hMidLt1, u64_shr32, u64_and_ff32, u64_and_ff32]
    have := p0.toNat_lt; have := Nat.mod_lt p1.toNat (by decide : 0 < 2 ^ 32)
    have := Nat.mod_lt p2.toNat (by decide : 0 < 2 ^ 32); omega
  have hMidEq : mid.toNat =
      p0.toNat / 2 ^ 32 + p1.toNat % 2 ^ 32 + p2.toNat % 2 ^ 32 := by
    change ((p0 >>> 32) + (p1 &&& 0xFFFFFFFF) + (p2 &&& 0xFFFFFFFF)).toNat = _
    rw [u64_add_toNat_noWrap hMidLt2, u64_add_toNat_noWrap hMidLt1, u64_shr32, u64_and_ff32, u64_and_ff32]
  have hFull : a.toNat * b.toNat =
      (p3.toNat + p1.toNat / 2 ^ 32 + p2.toNat / 2 ^ 32 +
        (p0.toNat / 2 ^ 32 + p1.toNat % 2 ^ 32 + p2.toNat % 2 ^ 32) / 2 ^ 32) * 2 ^ 64 +
      ((p0.toNat / 2 ^ 32 + p1.toNat % 2 ^ 32 + p2.toNat % 2 ^ 32) % 2 ^ 32 * 2 ^ 32 + p0.toNat % 2 ^ 32) := by
    have hP0d := Nat.div_add_mod p0.toNat (2 ^ 32)
    have hP1d := Nat.div_add_mod p1.toNat (2 ^ 32)
    have hP2d := Nat.div_add_mod p2.toNat (2 ^ 32)
    let M := p0.toNat / 2 ^ 32 + p1.toNat % 2 ^ 32 + p2.toNat % 2 ^ 32
    have hMd := Nat.div_add_mod M (2 ^ 32)
    have hAB : a.toNat * b.toNat = p3.toNat * 2 ^ 64 + (p1.toNat + p2.toNat) * 2 ^ 32 + p0.toNat := by
      rw [haEq, hbEq, hp0, hp1, hp2, hp3]
      have h64 : (2 ^ 32 : Nat) * 2 ^ 32 = 2 ^ 64 := by decide
      calc (aHi.toNat * 2 ^ 32 + aLo.toNat) * (bHi.toNat * 2 ^ 32 + bLo.toNat)
          = aHi.toNat * bHi.toNat * (2 ^ 32 * 2 ^ 32) +
            (aLo.toNat * bHi.toNat + aHi.toNat * bLo.toNat) * 2 ^ 32 +
            aLo.toNat * bLo.toNat := by
              simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
              omega
        _ = aHi.toNat * bHi.toNat * 2 ^ 64 +
            (aLo.toNat * bHi.toNat + aHi.toNat * bLo.toNat) * 2 ^ 32 +
            aLo.toNat * bLo.toNat := by rw [h64]
    rw [hAB]; omega
  have hRemLt :
      ((p0.toNat / 2 ^ 32 + p1.toNat % 2 ^ 32 + p2.toNat % 2 ^ 32) % 2 ^ 32 * 2 ^ 32 +
        p0.toNat % 2 ^ 32) < 2 ^ 64 := by
    have h1 := Nat.mod_lt (p0.toNat / 2 ^ 32 + p1.toNat % 2 ^ 32 + p2.toNat % 2 ^ 32) (by decide : 0 < 2 ^ 32)
    have h2 := Nat.mod_lt p0.toNat (by decide : 0 < 2 ^ 32)
    omega
  have hQeq : (a.toNat * b.toNat) / 2 ^ 64 =
      p3.toNat + p1.toNat / 2 ^ 32 + p2.toNat / 2 ^ 32 +
        (p0.toNat / 2 ^ 32 + p1.toNat % 2 ^ 32 + p2.toNat % 2 ^ 32) / 2 ^ 32 := by
    rw [hFull, Nat.mul_comm _ (2 ^ 64), Nat.mul_add_div (by decide : 0 < 2 ^ 64),
        Nat.div_eq_of_lt hRemLt, Nat.add_zero]
  have hQLt : (a.toNat * b.toNat) / 2 ^ 64 < 2 ^ 64 := by
    have ha := a.toNat_lt; have hb := b.toNat_lt
    apply Nat.div_lt_of_lt_mul
    calc a.toNat * b.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
      _ < 2 ^ 64 * 2 ^ 64 := by decide
  rw [hQeq] at hQLt ⊢
  have hMidShr : (mid >>> 32).toNat = (p0.toNat / 2 ^ 32 + p1.toNat % 2 ^ 32 + p2.toNat % 2 ^ 32) / 2 ^ 32 := by
    rw [u64_shr32, hMidEq]
  have hP1s : (p1 >>> 32).toNat = p1.toNat / 2 ^ 32 := u64_shr32 p1
  have hP2s : (p2 >>> 32).toNat = p2.toNat / 2 ^ 32 := u64_shr32 p2
  rw [u64_add_toNat_noWrap (by
        rw [u64_add_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega), hP1s, hP2s]; omega),
            u64_add_toNat_noWrap (by omega), hP1s, hP2s, hMidShr]; omega),
      u64_add_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega), hP1s, hP2s]; omega),
      u64_add_toNat_noWrap (by omega), hP1s, hP2s, hMidShr]

/-- Exact spec of `Program.mulDiv64Sat`: `min (2^64 - 1) ⌊a * b / denom⌋` + `AccMemUnchanged`. -/
theorem mulDiv64Sat_spec (a b denom r : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 8) (hDen : 0 < denom.toNat)
    (hok : Program.mulDiv64Sat a b denom s = .ok r s') :
    r.toNat = mulDivSatNat a.toNat b.toNat denom.toNat ∧
    AccMemUnchanged s s' ∧ StackStep s s' 8 := by
  unfold Program.mulDiv64Sat at hok
  by_cases hHi : Program.mulHi64 a b ≥ denom
  · simp only [hHi, ↓reduceIte, pure_ok_iff] at hok
    rcases hok with ⟨rfl, rfl⟩
    have hHiGe : denom.toNat ≤ (a.toNat * b.toNat) / 2 ^ 64 := by
      rw [← mulHi64_toNat]; exact UInt64.le_iff_toNat_le.mp hHi
    have hDivGe : 2 ^ 64 ≤ (a.toNat * b.toNat) / denom.toNat :=
      (Nat.le_div_iff_mul_le hDen).mpr (Nat.le_trans (Nat.mul_le_mul_left _ hHiGe) (Nat.mul_div_le _ _))
    refine ⟨?_, AccMemUnchanged.refl s', StackStep.refl s' 8⟩
    unfold mulDivSatNat mulDivNat
    have hMax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
    omega
  · simp only [hHi, ↓reduceIte] at hok
    have ⟨_, hr, _, _, hStep, hMem, _, _⟩ := MathSpecs.mulDiv64_full_spec a b denom r s s' hSp hok
    have hLt : r.toNat < 2 ^ 64 := r.toNat_lt
    rw [MathSpecs.floorMulDiv_eq_mulDivNat] at hr
    exact ⟨by unfold mulDivSatNat; omega, hMem, hStep⟩

private theorem u64_lt_pow32_of_or_le (a b : UInt64) (h : (a ||| b) ≤ 0xFFFFFFFF) :
    a.toNat < 2 ^ 32 ∧ b.toNat < 2 ^ 32 := by
  have hOrLt : (a ||| b).toNat < 2 ^ 32 := by
    have hle := UInt64.le_iff_toNat_le.mp h
    have hff : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := rfl
    omega
  have hOrMask : (a ||| b) &&& (0xFFFFFFFF : UInt64) = (a ||| b) := by
    apply UInt64.toNat_inj.mp; rw [u64_and_ff32, Nat.mod_eq_of_lt hOrLt]
  have hHalf : ∀ x y : UInt64, (x ||| y) &&& (0xFFFFFFFF : UInt64) = (x ||| y) → x.toNat < 2 ^ 32 := by
    intro x y hxy
    have hxMask : x &&& (0xFFFFFFFF : UInt64) = x := by
      apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hbit := congrArg (fun v : UInt64 => v.toBitVec.getLsbD i) hxy
      simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or] at hbit ⊢
      cases hm : (0xFFFFFFFF : UInt64).toBitVec.getLsbD i
      · rw [hm] at hbit; simp only [Bool.and_false] at hbit ⊢
        cases hx : x.toBitVec.getLsbD i
        · rfl
        · simp [hx] at hbit
      · simp
    have hN := congrArg UInt64.toNat hxMask
    rw [u64_and_ff32] at hN
    rw [← hN]; exact Nat.mod_lt _ (by decide)
  have hComm : b ||| a = a ||| b := by
    apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_or, Bool.or_comm]
  exact ⟨hHalf a b hOrMask, hHalf b a (by rw [hComm]; exact hOrMask)⟩

/-- Exact spec of `Program.mulDiv64CeilSat`: `min (2^64 - 1) ⌈a * b / denom⌉` + `AccMemUnchanged`. -/
theorem mulDiv64CeilSat_spec (a b denom r : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 8) (hDen : 0 < denom.toNat)
    (hok : Program.mulDiv64CeilSat a b denom s = .ok r s') :
    r.toNat = mulDivCeilSatNat a.toNat b.toNat denom.toNat ∧
    AccMemUnchanged s s' ∧ StackStep s s' 8 := by
  unfold Program.mulDiv64CeilSat at hok
  have hMax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  by_cases hHi : Program.mulHi64 a b ≥ denom
  · simp only [hHi, ↓reduceIte, pure_ok_iff] at hok
    rcases hok with ⟨rfl, rfl⟩
    have hHiGe : denom.toNat ≤ (a.toNat * b.toNat) / 2 ^ 64 := by
      rw [← mulHi64_toNat]; exact UInt64.le_iff_toNat_le.mp hHi
    have hDivGe : 2 ^ 64 ≤ (a.toNat * b.toNat) / denom.toNat :=
      (Nat.le_div_iff_mul_le hDen).mpr (Nat.le_trans (Nat.mul_le_mul_left _ hHiGe) (Nat.mul_div_le _ _))
    have hCeilGe : 2 ^ 64 ≤ mulDivCeilNat a.toNat b.toNat denom.toNat :=
      Nat.le_trans hDivGe (mulDivNat_le_ceil _ _ _)
    exact ⟨by unfold mulDivCeilSatNat; omega, AccMemUnchanged.refl s', StackStep.refl s' 8⟩
  · simp only [hHi, ↓reduceIte] at hok
    rw [bind_ok_iff] at hok
    rcases hok with ⟨q, s1, hMd, hRest⟩
    have ⟨_, hq, _, _, hStep1, hMem, _, _⟩ := MathSpecs.mulDiv64_full_spec a b denom q s s1 hSp hMd
    have hCeilCases :
        (a.toNat * b.toNat) % denom.toNat = 0 ∧ mulDivCeilNat a.toNat b.toNat denom.toNat = q.toNat ∨
        (a.toNat * b.toNat) % denom.toNat ≠ 0 ∧ mulDivCeilNat a.toNat b.toNat denom.toNat = q.toNat + 1 := by
      rw [← MathSpecs.ceilMulDiv_eq_mulDivCeilNat _ _ _ hDen, hq]
      by_cases hrem : (a.toNat * b.toNat) % denom.toNat = 0
      · exact Or.inl ⟨hrem, MathSpecs.ceilDiv_eq_floor_of_dvd hDen hrem⟩
      · exact Or.inr ⟨hrem, MathSpecs.ceilDiv_eq_floor_add_one_of_mod_pos hDen hrem⟩
    by_cases hQmax : q = 0xFFFFFFFFFFFFFFFF
    · simp only [hQmax, beq_self_eq_true, ↓reduceIte, pure_ok_iff] at hRest
      rcases hRest with ⟨rfl, rfl⟩
      refine ⟨?_, hMem, hStep1⟩
      unfold mulDivCeilSatNat
      rcases hCeilCases with ⟨_, hC⟩ | ⟨_, hC⟩ <;> (rw [hC, hQmax, hMax]; omega)
    · have hQf : (q == 0xFFFFFFFFFFFFFFFF) = false := beq_false_of_ne hQmax
      have hQLt : q.toNat + 1 < 2 ^ 64 := by
        have := q.toNat_lt
        have hne : q.toNat ≠ 2 ^ 64 - 1 := fun heq => hQmax (UInt64.toNat_inj.mp (heq.trans hMax.symm))
        omega
      have hQ1 : (q + 1).toNat = q.toNat + 1 := by
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [u64_add_toNat_noWrap (by omega), h1]
      simp only [hQf, Bool.false_eq_true, ↓reduceIte] at hRest
      by_cases hSm : (a ||| b) ≤ 0xFFFFFFFF
      · simp only [hSm, ↓reduceIte] at hRest
        have ⟨ha32, hb32⟩ := u64_lt_pow32_of_or_le a b hSm
        have habLt : a.toNat * b.toNat < 2 ^ 64 := by
          calc a.toNat * b.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
            _ < 2 ^ 64 := by decide
        have habNat : (a * b).toNat = a.toNat * b.toNat := by
          rw [UInt64.toNat_mul, Nat.mod_eq_of_lt habLt]
        have hModEq : ((a * b) % denom).toNat = (a.toNat * b.toNat) % denom.toNat := by
          rw [UInt64.toNat_mod, habNat]
        by_cases hRem : (a * b) % denom == 0
        · simp only [hRem, ↓reduceIte, pure_ok_iff] at hRest
          rcases hRest with ⟨rfl, rfl⟩
          have hR0 : (a.toNat * b.toNat) % denom.toNat = 0 := by
            have := congrArg UInt64.toNat (beq_iff_eq.mp hRem); rwa [hModEq] at this
          rcases hCeilCases with ⟨_, hC⟩ | ⟨hNe, _⟩
          · refine ⟨by unfold mulDivCeilSatNat; rw [hC]; omega, hMem, hStep1⟩
          · exact absurd hR0 hNe
        · simp only [hRem, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hRest
          rcases hRest with ⟨rfl, rfl⟩
          have hRne : (a.toNat * b.toNat) % denom.toNat ≠ 0 := fun h0 => hRem (beq_iff_eq.mpr
            (UInt64.toNat_inj.mp (by rw [hModEq]; exact h0)))
          rcases hCeilCases with ⟨h0, _⟩ | ⟨_, hC⟩
          · exact absurd h0 hRne
          · refine ⟨by unfold mulDivCeilSatNat; rw [hC, hQ1]; omega, hMem, hStep1⟩
      · simp only [hSm, ↓reduceIte] at hRest
        have hRemLt : (a.toNat * b.toNat) % denom.toNat < 2 ^ 64 :=
          Nat.lt_trans (Nat.mod_lt _ hDen) denom.toNat_lt
        have hModIff : q * denom = a * b ↔ (a.toNat * b.toNat) % denom.toNat = 0 := by
          have hdm : a.toNat * b.toNat = q.toNat * denom.toNat + (a.toNat * b.toNat) % denom.toNat := by
            have hD := Nat.div_add_mod (a.toNat * b.toNat) denom.toNat
            rw [Nat.mul_comm q.toNat denom.toNat, hq]; exact hD.symm
          have hLHS : (q * denom).toNat = (q.toNat * denom.toNat) % 2 ^ 64 := UInt64.toNat_mul q denom
          have hRHS : (a * b).toNat = (q.toNat * denom.toNat + (a.toNat * b.toNat) % denom.toNat) % 2 ^ 64 := by
            rw [UInt64.toNat_mul]; exact congrArg (· % 2 ^ 64) hdm
          constructor
          · intro heq
            have hN := congrArg UInt64.toNat heq
            rw [hLHS, hRHS, Nat.add_mod] at hN
            have hrm : (a.toNat * b.toNat) % denom.toNat % 2 ^ 64 = (a.toNat * b.toNat) % denom.toNat :=
              Nat.mod_eq_of_lt hRemLt
            rw [hrm] at hN
            have hxlt : (q.toNat * denom.toNat) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
            by_cases hsum : (q.toNat * denom.toNat) % 2 ^ 64 + (a.toNat * b.toNat) % denom.toNat < 2 ^ 64
            · rw [Nat.mod_eq_of_lt hsum] at hN; omega
            · have hge : 2 ^ 64 ≤ (q.toNat * denom.toNat) % 2 ^ 64 + (a.toNat * b.toNat) % denom.toNat :=
                Nat.le_of_not_lt hsum
              rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hN; omega
          · intro h0
            apply UInt64.toNat_inj.mp; rw [hLHS, hRHS, h0, Nat.add_zero]
        by_cases hEq : q * denom == a * b
        · simp only [hEq, ↓reduceIte, pure_ok_iff] at hRest
          rcases hRest with ⟨rfl, rfl⟩
          have hR0 := hModIff.mp (beq_iff_eq.mp hEq)
          rcases hCeilCases with ⟨_, hC⟩ | ⟨hNe, _⟩
          · refine ⟨by unfold mulDivCeilSatNat; rw [hC]; omega, hMem, hStep1⟩
          · exact absurd hR0 hNe
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hRest
          rcases hRest with ⟨rfl, rfl⟩
          have hRne : (a.toNat * b.toNat) % denom.toNat ≠ 0 := fun h0 =>
            hEq (beq_iff_eq.mpr (hModIff.mpr h0))
          rcases hCeilCases with ⟨h0, _⟩ | ⟨_, hC⟩
          · exact absurd h0 hRne
          · refine ⟨by unfold mulDivCeilSatNat; rw [hC, hQ1]; omega, hMem, hStep1⟩


/-! #### 1.3 Crisp Monadic Step Combinators & Helper Specs -/

theorem bind_loadU64_ok {α : Type} {p off : UInt64} {f : UInt64 → SolanaM α} {r : α} {s s' : SvmState}
    (h : (loadU64 p off >>= f) s = .ok r s') : f (s.readU64 (p + off)) s = .ok r s' := by
  rcases (DoStep.do_bind_ok_iff ..).mp h with ⟨_, _, hLd, hF⟩
  rcases DoStep.do_readU64_ok hLd with ⟨rfl, rfl⟩; exact hF

theorem bind_loadU8_ok {α : Type} {p off : UInt64} {f : UInt8 → SolanaM α} {r : α} {s s' : SvmState}
    (h : (loadU8 p off >>= f) s = .ok r s') : f (s.readU8 (p + off)) s = .ok r s' := by
  rcases (DoStep.do_bind_ok_iff ..).mp h with ⟨_, _, hLd, hF⟩
  rcases DoStep.do_readU8_ok hLd with ⟨rfl, rfl⟩; exact hF

theorem bind_loadU16_ok {α : Type} {p off : UInt64} {f : UInt16 → SolanaM α} {r : α} {s s' : SvmState}
    (h : (loadU16 p off >>= f) s = .ok r s') : f (s.readU16 (p + off)) s = .ok r s' := by
  rcases (DoStep.do_bind_ok_iff ..).mp h with ⟨_, _, hLd, hF⟩
  rcases DoStep.do_readU16_ok hLd with ⟨rfl, rfl⟩; exact hF

theorem bind_loadU32_ok {α : Type} {p off : UInt64} {f : UInt32 → SolanaM α} {r : α} {s s' : SvmState}
    (h : (loadU32 p off >>= f) s = .ok r s') : f (s.readU32 (p + off)) s = .ok r s' := by
  rcases (DoStep.do_bind_ok_iff ..).mp h with ⟨_, _, hLd, hF⟩
  rcases DoStep.do_readU32_ok hLd with ⟨rfl, rfl⟩; exact hF

theorem bind_require_ok {α : Type} {c : Bool} {err : UInt64} {f : Unit → SolanaM α} {r : α} {s s' : SvmState}
    (h : (SolanaM.require c err >>= f) s = .ok r s') : c = true ∧ f () s = .ok r s' :=
  (DoStep.do_require_bind_ok c err f r s s').mp h

theorem bind_pureM_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {r : β} {s s' : SvmState}
    (hp : PureM m) (h : (m >>= f) s = .ok r s') : ∃ a, m s = .ok a s ∧ f a s = .ok r s' :=
  (DoStep.do_bind_pure_ok_iff hp f r s s').mp h

theorem addU64At_step {b len o v : UInt64} {s s' : SvmState}
    (hv : SpanValid b len) (hfit : o.toNat + 8 ≤ len.toNat)
    (hok : Program.addU64At b o v s = .ok () s') :
    memEqOutside s'.mem s.mem (inSpan (b + o) 8) ∧ s'.stackSp = s.stackSp ∧
    (s'.readU64 (b + o)).toNat = (s.readU64 (b + o)).toNat + v.toNat := by
  have ⟨_, hs', _, hNat, hOut⟩ := DoStep.memLoadAddStoreU64_ok (hv.off_noWrap hfit (by decide)).2.1 hok
  exact ⟨hOut, by rw [hs']; rfl, hNat⟩

theorem subU64At_step {b len o v : UInt64} {s s' : SvmState}
    (hv : SpanValid b len) (hfit : o.toNat + 8 ≤ len.toNat)
    (hok : Program.subU64At b o v s = .ok () s') :
    memEqOutside s'.mem s.mem (inSpan (b + o) 8) ∧ s'.stackSp = s.stackSp ∧
    (s'.readU64 (b + o)).toNat + v.toNat = (s.readU64 (b + o)).toNat := by
  have ⟨hGe, hs', _, hNat, hOut⟩ := DoStep.memLoadSubStoreU64_ok (hv.off_noWrap hfit (by decide)).2.1 hok
  exact ⟨hOut, by rw [hs']; rfl, by omega⟩

theorem do_if_jp_ok {α : Type} {c : Prop} [Decidable c] {m : SolanaM Unit} {jp : Unit → SolanaM α}
    {r : α} {s s' : SvmState}
    (h : (if c then (m >>= jp) else jp ()) s = .ok r s') :
    ∃ s1, (if c then m else pure ()) s = .ok () s1 ∧ jp () s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h ⊢; rcases h with ⟨⟨⟩, s1, h1, h2⟩; exact ⟨s1, h1, h2⟩
  · simp only [hc, ↓reduceIte, pure_ok_iff] at h ⊢; exact ⟨s, ⟨trivial, rfl⟩, h⟩

theorem do_if2_jp_ok {α : Type} {c : Prop} [Decidable c] {m1 m2 : SolanaM Unit} {jp : Unit → SolanaM α}
    {r : α} {s s' : SvmState}
    (h : (if c then (m1 >>= fun _ => m2 >>= jp) else jp ()) s = .ok r s') :
    ∃ s1, (if c then (m1 >>= fun _ => m2) else pure ()) s = .ok () s1 ∧ jp () s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h ⊢
    rcases h with ⟨u1, sa, h1, u2, sb, h2, hjp⟩; exact ⟨sb, ⟨u1, sa, h1, h2⟩, hjp⟩
  · simp only [hc, ↓reduceIte, pure_ok_iff] at h ⊢; exact ⟨s, ⟨trivial, rfl⟩, h⟩

theorem do_if3_jp_ok {α : Type} {c : Prop} [Decidable c] {m1 m2 m3 : SolanaM Unit} {jp : Unit → SolanaM α}
    {r : α} {s s' : SvmState}
    (h : (if c then (m1 >>= fun _ => m2 >>= fun _ => m3 >>= jp) else jp ()) s = .ok r s') :
    ∃ s1, (if c then (m1 >>= fun _ => m2 >>= fun _ => m3) else pure ()) s = .ok () s1 ∧
      jp () s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h ⊢
    rcases h with ⟨u1, s1, h1, u2, s2, h2, u3, s3, h3, hjp⟩
    exact ⟨s3, ⟨u1, s1, h1, u2, s2, h2, h3⟩, hjp⟩
  · simp only [hc, ↓reduceIte, pure_ok_iff] at h ⊢; exact ⟨s, ⟨trivial, rfl⟩, h⟩

theorem do_if4_jp_ok {α : Type} {c : Prop} [Decidable c] {m1 m2 m3 m4 : SolanaM Unit} {jp : Unit → SolanaM α}
    {r : α} {s s' : SvmState}
    (h : (if c then (m1 >>= fun _ => m2 >>= fun _ => m3 >>= fun _ => m4 >>= jp) else jp ()) s = .ok r s') :
    ∃ s1, (if c then (m1 >>= fun _ => m2 >>= fun _ => m3 >>= fun _ => m4) else pure ()) s = .ok () s1 ∧
      jp () s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h ⊢
    rcases h with ⟨u1, s1, h1, u2, s2, h2, u3, s3, h3, u4, s4, h4, hjp⟩
    exact ⟨s4, ⟨u1, s1, h1, u2, s2, h2, u3, s3, h3, h4⟩, hjp⟩
  · simp only [hc, ↓reduceIte, pure_ok_iff] at h ⊢; exact ⟨s, ⟨trivial, rfl⟩, h⟩

theorem do_if3_bind_jp_ok {α β : Type} {c : Prop} [Decidable c]
    {m1 m2 m3 : SolanaM Unit} {m4 : SolanaM β} {m5 : β → SolanaM Unit} {jp : Unit → SolanaM α}
    {r : α} {s s' : SvmState}
    (h : (if c then (m1 >>= fun _ => m2 >>= fun _ => m3 >>= fun _ => m4 >>= fun x => m5 x >>= jp) else jp ()) s = .ok r s') :
    ∃ s1, (if c then (m1 >>= fun _ => m2 >>= fun _ => m3 >>= fun _ => m4 >>= fun x => m5 x) else pure ()) s = .ok () s1 ∧
      jp () s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h ⊢
    rcases h with ⟨u1, s1, h1, u2, s2, h2, u3, s3, h3, x, s4, h4, u5, s5, h5, hjp⟩
    exact ⟨s5, ⟨u1, s1, h1, u2, s2, h2, u3, s3, h3, x, s4, h4, h5⟩, hjp⟩
  · simp only [hc, ↓reduceIte, pure_ok_iff] at h ⊢; exact ⟨s, ⟨trivial, rfl⟩, h⟩

theorem do_if_val_jp_ok {α β : Type} {c : Prop} [Decidable c] {m1 m2 : SolanaM α} {jp : α → SolanaM β}
    {r : β} {s s' : SvmState}
    (h : (if c then (m1 >>= jp) else (m2 >>= jp)) s = .ok r s') :
    ∃ a s1, (if c then m1 else m2) s = .ok a s1 ∧ jp a s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h ⊢; exact h
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h ⊢; exact h

namespace Internal
theorem ite_sol_cases {α : Type} {c : Prop} [Decidable c] {a b : SolanaM α}
    {s s' : SvmState} {r : α}
    (h : (if c then a else b) s = .ok r s') :
    a s = .ok r s' ∨ b s = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact Or.inl h
  · simp only [hc, ↓reduceIte] at h; exact Or.inr h
end Internal
open Internal

theorem pair_add_step {b1 l1 o1 b2 l2 o2 v : UInt64} {s s' : SvmState}
    (hv1 : SpanValid b1 l1) (hv2 : SpanValid b2 l2)
    (hf1 : o1.toNat + 8 ≤ l1.toNat) (hf2 : o2.toNat + 8 ≤ l2.toNat)
    (hDisj : spansDisjoint b1 l1 b2 l2)
    (hok : (do Program.addU64At b1 o1 v; Program.addU64At b2 o2 v) s = .ok () s') :
    memEqOutside s'.mem s.mem (fun x => inSpan (b1 + o1) 8 x ∨ inSpan (b2 + o2) 8 x) ∧
    s'.stackSp = s.stackSp ∧
    (s'.readU64 (b1 + o1)).toNat = (s.readU64 (b1 + o1)).toNat + v.toNat ∧
    (s'.readU64 (b2 + o2)).toNat = (s.readU64 (b2 + o2)).toNat + v.toNat := by
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, h1, h2⟩
  have ⟨hM1, hSp1, hR1⟩ := addU64At_step hv1 hf1 h1
  have ⟨hM2, hSp2, hR2⟩ := addU64At_step hv2 hf2 h2
  have h12 : s1.readU64 (b2 + o2) = s.readU64 (b2 + o2) :=
    DoStep.readU64_eq_of_mem_eq_outside (hv2.off_noWrap hf2 (by decide)).2.1 hM1 fun x hx =>
      spanValid_disj_other_acct hv2 hv1 hf2 hf1 (spansDisjoint_symm hDisj) hx
  have h21 : s'.readU64 (b1 + o1) = s1.readU64 (b1 + o1) :=
    DoStep.readU64_eq_of_mem_eq_outside (hv1.off_noWrap hf1 (by decide)).2.1 hM2 fun x hx =>
      spanValid_disj_other_acct hv1 hv2 hf1 hf2 hDisj hx
  exact ⟨DoStep.memEqOutside_trans_union hM1 hM2, hSp2.trans hSp1, by rw [h21]; exact hR1, by rw [h12] at hR2; exact hR2⟩

theorem pair_sub_step {b1 l1 o1 b2 l2 o2 v : UInt64} {s s' : SvmState}
    (hv1 : SpanValid b1 l1) (hv2 : SpanValid b2 l2)
    (hf1 : o1.toNat + 8 ≤ l1.toNat) (hf2 : o2.toNat + 8 ≤ l2.toNat)
    (hDisj : spansDisjoint b1 l1 b2 l2)
    (hok : (do Program.subU64At b1 o1 v; Program.subU64At b2 o2 v) s = .ok () s') :
    memEqOutside s'.mem s.mem (fun x => inSpan (b1 + o1) 8 x ∨ inSpan (b2 + o2) 8 x) ∧
    s'.stackSp = s.stackSp ∧
    (s'.readU64 (b1 + o1)).toNat + v.toNat = (s.readU64 (b1 + o1)).toNat ∧
    (s'.readU64 (b2 + o2)).toNat + v.toNat = (s.readU64 (b2 + o2)).toNat := by
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, h1, h2⟩
  have ⟨hM1, hSp1, hR1⟩ := subU64At_step hv1 hf1 h1
  have ⟨hM2, hSp2, hR2⟩ := subU64At_step hv2 hf2 h2
  have h12 : s1.readU64 (b2 + o2) = s.readU64 (b2 + o2) :=
    DoStep.readU64_eq_of_mem_eq_outside (hv2.off_noWrap hf2 (by decide)).2.1 hM1 fun x hx =>
      spanValid_disj_other_acct hv2 hv1 hf2 hf1 (spansDisjoint_symm hDisj) hx
  have h21 : s'.readU64 (b1 + o1) = s1.readU64 (b1 + o1) :=
    DoStep.readU64_eq_of_mem_eq_outside (hv1.off_noWrap hf1 (by decide)).2.1 hM2 fun x hx =>
      spanValid_disj_other_acct hv1 hv2 hf1 hf2 hDisj hx
  exact ⟨DoStep.memEqOutside_trans_union hM1 hM2, hSp2.trans hSp1, by rw [h21]; exact hR1, by rw [h12] at hR2; exact hR2⟩

theorem deriveAdlU64_spec (oi rawB r : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 8) (hok : Program.deriveAdlU64 oi rawB s = .ok r s') :
    r.toNat = deriveAdlNat oi.toNat rawB.toNat ∧ AccMemUnchanged s s' ∧ StackStep s s' 8 := by
  unfold Program.deriveAdlU64 at hok
  by_cases hC : (rawB == 0 || oi >= rawB) = true
  · simp only [hC, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨rfl, hs'⟩; subst s'
    have hD : rawB.toNat = 0 ∨ rawB.toNat ≤ oi.toNat := by
      rw [Bool.or_eq_true] at hC
      rcases hC with h0 | hge
      · left; exact congrArg UInt64.toNat (beq_iff_eq.mp h0)
      · right; exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true hge)
    exact ⟨by unfold deriveAdlNat; simp [hD], AccMemUnchanged.refl s, StackStep.refl s 8⟩
  · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hok
    have ⟨_, hr, _, _, hStep, hMem, _, _⟩ := MathSpecs.mulDiv64_full_spec ADL_ONE oi rawB r s s' hSp hok
    have hNot : ¬ (rawB.toNat = 0 ∨ rawB.toNat ≤ oi.toNat) := by
      rintro (h0 | hge)
      · exact hC (by simp [UInt64.toNat_inj.mp (h0.trans (rfl : (0 : UInt64).toNat = 0).symm)])
      · exact hC (Bool.or_eq_true _ _ |>.mpr (Or.inr (decide_eq_true (UInt64.le_iff_toNat_le.mpr hge))))
    exact ⟨by unfold deriveAdlNat; simp [hNot, hr, MathSpecs.floorMulDiv_eq_mulDivNat], hMem, hStep⟩

/-- **Item 5 / P4 Exact 1-ULP Derived-ADL Bracket Spec (`deriveAdlU64_bracket_spec`)**:
    Whenever `oi ≤ rawB`, `deriveAdlU64 oi rawB` satisfies BOTH upper AND lower 1-ULP bounds:
      `r * rawB ≤ ADL_ONE * oi` and `(0 < rawB → ADL_ONE * oi < (r + 1) * rawB)`. -/
theorem deriveAdlU64_bracket_spec (oi rawB r : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 8) (hLe : oi.toNat ≤ rawB.toNat)
    (hok : Program.deriveAdlU64 oi rawB s = .ok r s') :
    r.toNat = deriveAdlNat oi.toNat rawB.toNat ∧
    r.toNat ≤ ADL_ONE.toNat ∧
    r.toNat * rawB.toNat ≤ ADL_ONE.toNat * oi.toNat ∧
    (0 < rawB.toNat → ADL_ONE.toNat * oi.toNat < (r.toNat + 1) * rawB.toNat) ∧
    AccMemUnchanged s s' ∧ StackStep s s' 8 := by
  have ⟨hEq, hAcc, hSt⟩ := deriveAdlU64_spec oi rawB r s s' hSp hok
  have ⟨hUp, hLo⟩ := deriveAdlNat_bracket hLe
  exact ⟨hEq, by rw [hEq]; exact deriveAdlNat_le_adlOne _ _, by rw [hEq]; exact hUp,
    fun hPos => by rw [hEq]; exact hLo hPos, hAcc, hSt⟩

theorem computeMarginReq_spec (effQty markPrice bps r : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 16) (hok : Program.computeMarginReq effQty markPrice bps s = .ok r s') :
    r.toNat = marginReqNat effQty.toNat markPrice.toNat bps.toNat ∧
    AccMemUnchanged s s' ∧ StackStep s s' 16 := by
  unfold Program.computeMarginReq at hok
  by_cases h0 : effQty = 0
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte, pure_ok_iff] at hok
    rcases hok with ⟨rfl, hs'⟩; subst s'
    exact ⟨by unfold marginReqNat; rfl, AccMemUnchanged.refl s, StackStep.refl s 16⟩
  · have hf : (effQty == 0) = false := beq_false_of_ne h0
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hok
    have ⟨hd1, hd2, hEq, _, _, hStep, hMem, _⟩ :=
      MathSpecs.chained_mulDiv64Ceil_rounds_up effQty markPrice POS_SCALE bps BPS_DEN r s s' hSp hok
    have hNe0 : effQty.toNat ≠ 0 := fun hz => h0 (UInt64.toNat_inj.mp hz)
    refine ⟨?_, hMem, hStep⟩
    unfold marginReqNat; simp only [hNe0, ↓reduceIte]
    rw [hEq, MathSpecs.ceilMulDiv_eq_mulDivCeilNat _ _ _ hd2, MathSpecs.ceilMulDiv_eq_mulDivCeilNat _ _ _ hd1]

theorem computeMarginWithFloor_spec (effQty markPrice bps floor r : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 16) (hok : Program.computeMarginWithFloor effQty markPrice bps floor s = .ok r s') :
    r.toNat = marginWithFloorNat effQty.toNat markPrice.toNat bps.toNat floor.toNat ∧
    AccMemUnchanged s s' ∧ StackStep s s' 16 := by
  unfold Program.computeMarginWithFloor at hok
  by_cases h0 : effQty = 0
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte, pure_ok_iff] at hok
    rcases hok with ⟨rfl, hs'⟩; subst s'
    exact ⟨by unfold marginWithFloorNat; rfl, AccMemUnchanged.refl s, StackStep.refl s 16⟩
  · have hf : (effQty == 0) = false := beq_false_of_ne h0
    simp only [hf, Bool.false_eq_true, ↓reduceIte, bind_ok_iff, pure_ok_iff] at hok
    rcases hok with ⟨mReq, s1, hReq, rfl, hs'⟩; subst s'
    have ⟨hm, hMem, hSt⟩ := computeMarginReq_spec effQty markPrice bps mReq s s1 hSp hReq
    have hNe0 : effQty.toNat ≠ 0 := fun hz => h0 (UInt64.toNat_inj.mp hz)
    refine ⟨?_, hMem, hSt⟩
    unfold marginWithFloorNat; simp only [hNe0, ↓reduceIte]
    by_cases hlt : mReq < floor
    · simp only [hlt, ↓reduceIte]; have := UInt64.lt_iff_toNat_lt.mp hlt; omega
    · simp only [hlt, ↓reduceIte]; have : ¬ mReq.toNat < floor.toNat := fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h); omega

theorem legEffectiveQty_spec (mData lp r : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 8) (hok : Program.legEffectiveQty mData lp s = .ok r s') :
    AccMemUnchanged s s' ∧ StackStep s s' 8 := by
  unfold Program.legEffectiveQty at hok
  have hok := bind_loadU64_ok (bind_loadU8_ok hok)
  by_cases hC : (s.readU8 (lp + LegOff.side) == SIDE_FLAT || s.readU64 (lp + LegOff.rawBasis) == 0) = true
  · simp only [hC, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
    exact ⟨AccMemUnchanged.refl s, StackStep.refl s 8⟩
  · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hok
    have ⟨_, _, _, _, hStep, hMem, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ ADL_ONE r s s' hSp (bind_loadU64_ok hok)
    exact ⟨hMem, hStep⟩

theorem proportionalRawRedU64_spec (qty rawLeg rawSide oiSide r : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 8) (hok : Program.proportionalRawRedU64 qty rawLeg rawSide oiSide s = .ok r s') :
    AccMemUnchanged s s' ∧ StackStep s s' 8 ∧
    (oiSide = rawSide → 0 < oiSide.toNat → r = if qty < rawLeg then qty else rawLeg) := by
  unfold Program.proportionalRawRedU64 at hok
  by_cases h0 : (oiSide == 0 || rawSide == 0) = true
  · simp only [h0, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨rfl, hs'⟩; subst s'
    refine ⟨AccMemUnchanged.refl s, StackStep.refl s 8, fun hEq hPos => ?_⟩
    simp only [Bool.or_eq_true, beq_iff_eq] at h0
    rcases h0 with rfl | rfl
    · exact absurd hPos (by decide)
    · rw [hEq] at hPos; exact absurd hPos (by decide)
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hEq : oiSide == rawSide
    · simp only [hEq, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨rfl, hs'⟩; subst s'
      exact ⟨AccMemUnchanged.refl s, StackStep.refl s 8, fun _ _ => rfl⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte, bind_ok_iff, pure_ok_iff] at hok
      rcases hok with ⟨c, s1, hMd, rfl, hs'⟩; subst s'
      have ⟨_, _, _, _, _, hStep, hMem, _, _⟩ := MathSpecs.mulDiv64Ceil_full_spec qty rawSide oiSide c s s1 hSp hMd
      exact ⟨hMem, hStep, fun hE _ => absurd (beq_iff_eq.mpr hE) hEq⟩

/-- Exact case-split companion for `Program.proportionalRawRedU64` (used for Mode 1 non-dilution):
    when `0 < oiSide` and `0 < rawSide`, `r` is either `rawLeg`, `⌈qty * rawSide / oiSide⌉`,
    or `qty` (when `oiSide = rawSide`). -/
theorem proportionalRawRedU64_exact_spec (qty rawLeg rawSide oiSide r : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 8) (hok : Program.proportionalRawRedU64 qty rawLeg rawSide oiSide s = .ok r s') :
    AccMemUnchanged s s' ∧ StackStep s s' 8 ∧
    (oiSide = rawSide → 0 < oiSide.toNat → r = if qty < rawLeg then qty else rawLeg) ∧
    (0 < qty.toNat → 0 < oiSide.toNat → 0 < rawSide.toNat →
      r.toNat = rawLeg.toNat ∨
      (0 < oiSide.toNat ∧ r.toNat = mulDivCeilNat qty.toNat rawSide.toNat oiSide.toNat) ∨
      (oiSide.toNat = rawSide.toNat ∧ r.toNat = qty.toNat)) := by
  unfold Program.proportionalRawRedU64 at hok
  by_cases h0 : (oiSide == 0 || rawSide == 0) = true
  · simp only [h0, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨rfl, hs'⟩; subst s'
    simp only [Bool.or_eq_true, beq_iff_eq] at h0
    refine ⟨AccMemUnchanged.refl s, StackStep.refl s 8, fun hEq hPos => ?_, fun _ hOi hR => ?_⟩
    · rcases h0 with rfl | rfl
      · exact absurd hPos (by decide)
      · rw [hEq] at hPos; exact absurd hPos (by decide)
    · rcases h0 with rfl | rfl
      · exact absurd hOi (by decide)
      · exact absurd hR (by decide)
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hEq : oiSide == rawSide
    · simp only [hEq, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨rfl, hs'⟩; subst s'
      have hEqN : oiSide.toNat = rawSide.toNat := congrArg UInt64.toNat (beq_iff_eq.mp hEq)
      refine ⟨AccMemUnchanged.refl s, StackStep.refl s 8, fun _ _ => rfl, fun _ _ _ => ?_⟩
      by_cases hlt : qty < rawLeg
      · exact Or.inr (Or.inr ⟨hEqN, by simp [hlt]⟩)
      · exact Or.inl (by simp [hlt])
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte, bind_ok_iff, pure_ok_iff] at hok
      rcases hok with ⟨c, s1, hMd, rfl, hs'⟩; subst s'
      have ⟨hDenPos, hc, _, _, _, hStep, hMem, _, _⟩ := MathSpecs.mulDiv64Ceil_full_spec qty rawSide oiSide c s s1 hSp hMd
      rw [MathSpecs.ceilMulDiv_eq_mulDivCeilNat _ _ _ hDenPos] at hc
      refine ⟨hMem, hStep, fun hE _ => absurd (beq_iff_eq.mpr hE) hEq, fun hQPos hOiPos hRPos => ?_⟩
      have hcPos : 0 < c.toNat := by
        rw [hc]; unfold mulDivCeilNat
        have hMulPos : 0 < qty.toNat * rawSide.toNat := Nat.mul_pos hQPos hRPos
        exact Nat.div_pos (by omega) hOiPos
      have hcNe0 : (c == 0) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; rw [heq] at hcPos; exact absurd hcPos (by decide)
      simp only [hcNe0, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : c < rawLeg
      · exact Or.inr (Or.inl ⟨hDenPos, by simp [hlt, hc]⟩)
      · exact Or.inl (by simp [hlt])

/-- **Factored Close Cap & Raw Reduction Spec (`kernel_sideCapAndRedU64_spec` — Refactor #2)**:
    Single reusable spec for `Program.sideCapAndRedU64 oiSide rMktSide rLeg qty`, proving:
    - `AccMemUnchanged s s' ∧ StackStep s s' 16`,
    - `qty ≤ oiSide`, `0 < rLeg`, `0 < rMktSide`, `0 < red ≤ rLeg`, `red ≤ rMktSide`,
    - `oiSide = rMktSide → red = qty` (S1(a) `NoBankruptcyNoAdl` preservation),
    - `qty * rMktSide ≤ red * oiSide` (directly discharges `adl' ≥ adl` non-dilution!). -/
theorem kernel_sideCapAndRedU64_spec (oiSide rMktSide rLeg qty red : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 16)
    (hok : Program.sideCapAndRedU64 oiSide rMktSide rLeg qty s = .ok red s') :
    AccMemUnchanged s s' ∧ StackStep s s' 16 ∧
    qty.toNat ≤ oiSide.toNat ∧ 0 < rLeg.toNat ∧ 0 < rMktSide.toNat ∧
    0 < red.toNat ∧ red.toNat ≤ rLeg.toNat ∧ red.toNat ≤ rMktSide.toNat ∧
    (oiSide = rMktSide → red = qty) ∧
    qty.toNat * rMktSide.toNat ≤ red.toNat * oiSide.toNat := by
  unfold Program.sideCapAndRedU64 at hok
  have ⟨hReq1, hok⟩ := bind_require_ok hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hReq1
  have hQtyLeOi : qty.toNat ≤ oiSide.toNat := UInt64.le_iff_toNat_le.mp hReq1.1.1
  have hRLegPos : 0 < rLeg.toNat := UInt64.lt_iff_toNat_lt.mp hReq1.1.2
  have hRMktPos : 0 < rMktSide.toNat := UInt64.lt_iff_toNat_lt.mp hReq1.2
  have hCapSpec : ∃ cap s1, AccMemUnchanged s s1 ∧ StackStep s s1 8 ∧
      ((oiSide = rMktSide ∧ cap.toNat = min rLeg.toNat oiSide.toNat) ∨
       (oiSide ≠ rMktSide ∧ cap.toNat = min (mulDivNat rLeg.toNat oiSide.toNat rMktSide.toNat) oiSide.toNat)) ∧
      (do SolanaM.require (decide (qty ≤ cap)) PErr.invalidParams
          let red0 ← Program.proportionalRawRedU64 qty rLeg rMktSide oiSide
          let red := if (qty == cap) = true then rLeg else red0
          SolanaM.require (decide (red > 0) && decide (rLeg ≥ red) && decide (rMktSide ≥ red)) PErr.invalidParams
          pure red) s1 = .ok red s' := by
    by_cases hEq : (oiSide == rMktSide) = true
    · simp only [hEq, ↓reduceIte] at hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨cap, s1, hP, hRest⟩
      rw [pure_ok_iff] at hP; rcases hP with ⟨rfl, hs1⟩; subst s1
      refine ⟨_, s, AccMemUnchanged.refl s, StackStep.refl s 8, Or.inl ⟨beq_iff_eq.mp hEq, ?_⟩, hRest⟩
      by_cases hlt : rLeg < oiSide
      · simp only [hlt, ↓reduceIte]; have := UInt64.lt_iff_toNat_lt.mp hlt; omega
      · simp only [hlt, ↓reduceIte]; have : ¬ rLeg.toNat < oiSide.toNat := fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h); omega
    · have hEqF : (oiSide == rMktSide) = false := Bool.eq_false_iff.mpr hEq
      simp only [hEqF, Bool.false_eq_true, ↓reduceIte] at hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨q, s1a, hMd, hok⟩
      rw [bind_ok_iff] at hok; rcases hok with ⟨cap, s1, hP, hRest⟩
      rw [pure_ok_iff] at hP; rcases hP with ⟨rfl, hs1⟩; subst s1
      have ⟨_, hqNat, _, _, hSt1, hAcc1, _, _⟩ := MathSpecs.mulDiv64_full_spec rLeg oiSide rMktSide q s s1a (hSp.mono (by omega)) hMd
      rw [MathSpecs.floorMulDiv_eq_mulDivNat] at hqNat
      refine ⟨_, s1a, hAcc1, hSt1, Or.inr ⟨beq_eq_false_iff_ne.mp hEqF, ?_⟩, hRest⟩
      by_cases hlt : q < oiSide
      · simp only [hlt, ↓reduceIte]; have := UInt64.lt_iff_toNat_lt.mp hlt; omega
      · simp only [hlt, ↓reduceIte]; have : ¬ q.toNat < oiSide.toNat := fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h); omega
  rcases hCapSpec with ⟨cap, s1, hAcc1, hSt1, hCapVal, hok⟩
  have ⟨hReqCap, hok⟩ := bind_require_ok hok
  have hQtyLeCap : qty.toNat ≤ cap.toNat := UInt64.le_iff_toNat_le.mp (decide_eq_true_eq.mp hReqCap)
  rw [bind_ok_iff] at hok; rcases hok with ⟨red0, s2, hProp, hok⟩
  have ⟨hAcc2, hSt2, hPropEq, hPropEx⟩ :=
    proportionalRawRedU64_exact_spec qty rLeg rMktSide oiSide red0 s1 s2 (hSt1.room_after (need := 8) hSp) hProp
  have ⟨hReq2, hok⟩ := bind_require_ok hok
  rw [pure_ok_iff] at hok; rcases hok with ⟨rfl, hs'⟩; subst s'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hReq2
  have hRedPos : 0 < (if (qty == cap) = true then rLeg else red0).toNat := UInt64.lt_iff_toNat_lt.mp hReq2.1.1
  have hRedLeLeg : (if (qty == cap) = true then rLeg else red0).toNat ≤ rLeg.toNat := UInt64.le_iff_toNat_le.mp hReq2.1.2
  have hRedLeMkt : (if (qty == cap) = true then rLeg else red0).toNat ≤ rMktSide.toNat := UInt64.le_iff_toNat_le.mp hReq2.2
  have hEqBranch : oiSide = rMktSide → (if (qty == cap) = true then rLeg else red0) = qty := fun hEq => by
    have hOiPos : 0 < oiSide.toNat := by rw [hEq]; exact hRMktPos
    have hCapEq : cap.toNat = min rLeg.toNat oiSide.toNat := hCapVal.elim (fun h => h.2) (fun h => absurd hEq h.1)
    by_cases hQC : (qty == cap) = true
    · simp only [hQC, ↓reduceIte] at hRedLeMkt ⊢
      have hQEqC : qty.toNat = cap.toNat := congrArg UInt64.toNat (beq_iff_eq.mp hQC)
      have hRL : rLeg.toNat ≤ oiSide.toNat := by rw [hEq]; exact hRedLeMkt
      exact UInt64.toNat_inj.mp (by omega)
    · simp only [hQC, Bool.false_eq_true, ↓reduceIte] at hRedPos ⊢
      have hR0 := hPropEq hEq hOiPos
      rw [hR0] at hRedPos ⊢
      by_cases hlt : qty < rLeg
      · simp only [hlt, ↓reduceIte]
      · simp only [hlt, ↓reduceIte]
        have hNotLt : ¬ qty.toNat < rLeg.toNat := fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
        exact UInt64.toNat_inj.mp (by omega)
  have hCross : qty.toNat * rMktSide.toNat ≤ (if (qty == cap) = true then rLeg else red0).toNat * oiSide.toNat := by
    by_cases hQ0 : qty.toNat = 0
    · rw [hQ0, Nat.zero_mul]; exact Nat.zero_le _
    · have hQPos : 0 < qty.toNat := by omega
      have hOiPos : 0 < oiSide.toNat := by omega
      have hCrossLeg : qty.toNat * rMktSide.toNat ≤ rLeg.toNat * oiSide.toNat := by
        rcases hCapVal with ⟨hEq, hC⟩ | ⟨_, hC⟩
        · rw [hEq]; exact Nat.mul_le_mul_right rMktSide.toNat (by omega)
        · have hFl : qty.toNat ≤ mulDivNat rLeg.toNat oiSide.toNat rMktSide.toNat := by omega
          unfold mulDivNat at hFl
          exact (Nat.le_div_iff_mul_le hRMktPos).mp hFl
      by_cases hQC : (qty == cap) = true
      · simp only [hQC, ↓reduceIte]; exact hCrossLeg
      · simp only [hQC, Bool.false_eq_true, ↓reduceIte]
        rcases hPropEx hQPos hOiPos hRMktPos with hR | ⟨_, hR⟩ | ⟨hEqN, hR⟩
        · rw [hR]; exact hCrossLeg
        · rw [hR]; exact mulDivCeilNat_mul_ge qty.toNat rMktSide.toNat oiSide.toNat hOiPos
        · rw [hR, hEqN]; exact Nat.le_refl _
  exact ⟨hAcc1.trans hAcc2, hSt1.trans hSt2,
    hQtyLeOi, hRLegPos, hRMktPos, hRedPos, hRedLeLeg, hRedLeMkt, hEqBranch, hCross⟩

/-- Exact spec for `Program.postAdlRawAddU64` (floor raw-basis minting with `oiSide < rawSide` check):
    gives `AccMemUnchanged`, `StackStep 8`, `oiSide = rawSide → r = qty`, `qty ≤ r`, AND the exact
    case-split matching `postAdlRawAdd_adl_mono` (ZERO post-ADL rounding dilution on opens!). -/
theorem postAdlRawAddU64_exact_spec (qty oiSide rawSide r : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 8) (hok : Program.postAdlRawAddU64 qty oiSide rawSide s = .ok r s') :
    AccMemUnchanged s s' ∧ StackStep s s' 8 ∧ (oiSide = rawSide → r = qty) ∧ qty.toNat ≤ r.toNat ∧
    ((rawSide.toNat = 0 ∧ r.toNat = qty.toNat) ∨
     (0 < rawSide.toNat ∧ oiSide.toNat = rawSide.toNat ∧ r.toNat = qty.toNat) ∨
     (0 < oiSide.toNat ∧ oiSide.toNat < rawSide.toNat ∧
       r.toNat = max qty.toNat (mulDivNat qty.toNat rawSide.toNat oiSide.toNat))) := by
  unfold Program.postAdlRawAddU64 at hok
  by_cases h0 : rawSide == 0
  · simp only [h0, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨rfl, hs'⟩; subst s'
    have hr0 : rawSide.toNat = 0 := congrArg UInt64.toNat (beq_iff_eq.mp h0)
    exact ⟨AccMemUnchanged.refl s, StackStep.refl s 8, fun _ => rfl, Nat.le_refl _, Or.inl ⟨hr0, rfl⟩⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok
    have hrPos : 0 < rawSide.toNat := by
      by_cases hz : rawSide.toNat = 0
      · exact absurd (beq_iff_eq.mpr (UInt64.toNat_inj.mp hz)) h0
      · omega
    have ⟨hOiPosB, hRest⟩ := bind_require_ok hok
    have hOiPos : 0 < oiSide.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hOiPosB)
    by_cases hEq : oiSide == rawSide
    · simp only [hEq, ↓reduceIte, pure_ok_iff] at hRest; rcases hRest with ⟨rfl, hs'⟩; subst s'
      have hEqN : oiSide.toNat = rawSide.toNat := congrArg UInt64.toNat (beq_iff_eq.mp hEq)
      exact ⟨AccMemUnchanged.refl s, StackStep.refl s 8, fun _ => rfl, Nat.le_refl _,
        Or.inr (Or.inl ⟨hrPos, hEqN, rfl⟩)⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hRest
      have ⟨hLtB, hRest⟩ := bind_require_ok hRest
      have hLtN : oiSide.toNat < rawSide.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLtB)
      rw [bind_ok_iff] at hRest; rcases hRest with ⟨c, s1, hMd, hRet⟩
      rw [pure_ok_iff] at hRet; rcases hRet with ⟨rfl, hs'⟩; subst s'
      have ⟨_, hc, _, _, hStep, hMem, _, _⟩ := MathSpecs.mulDiv64_full_spec qty rawSide oiSide c s s1 hSp hMd
      rw [MathSpecs.floorMulDiv_eq_mulDivNat] at hc
      refine ⟨hMem, hStep, fun hE => absurd (beq_iff_eq.mpr hE) hEq, ?_, Or.inr (Or.inr ⟨hOiPos, hLtN, ?_⟩)⟩
      · by_cases hlt : c < qty
        · simp only [hlt, ↓reduceIte]; exact Nat.le_refl _
        · simp only [hlt, ↓reduceIte]
          exact Nat.le_of_not_lt fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
      · by_cases hlt : c < qty
        · simp only [hlt, ↓reduceIte]
          have hltN := UInt64.lt_iff_toNat_lt.mp hlt; rw [hc] at hltN; omega
        · simp only [hlt, ↓reduceIte]
          have hgeN : qty.toNat ≤ c.toNat := Nat.le_of_not_lt fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
          rw [hc] at hgeN ⊢; omega

theorem postAdlRawAddU64_spec (qty oiSide rawSide r : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 8) (hok : Program.postAdlRawAddU64 qty oiSide rawSide s = .ok r s') :
    AccMemUnchanged s s' ∧ StackStep s s' 8 ∧ (oiSide = rawSide → r = qty) ∧ qty.toNat ≤ r.toNat := by
  have ⟨h1, h2, h3, h4, _⟩ := postAdlRawAddU64_exact_spec qty oiSide rawSide r s s' hSp hok
  exact ⟨h1, h2, h3, h4⟩

theorem creditSatGain_spec (mData posPnl rawGain posPnl' : UInt64) (s s' : SvmState)
    (hm : MktPtrValid mData)
    (hok : Program.creditSatGain mData posPnl rawGain s = .ok posPnl' s') :
    let gain := Program.satAddGain rawGain posPnl (s.readU64 (mData + MktOff.totalPosPnl))
    gain.toNat ≤ rawGain.toNat ∧
    posPnl'.toNat = posPnl.toNat + gain.toNat ∧
    (s'.readU64 (mData + MktOff.totalPosPnl)).toNat =
      (s.readU64 (mData + MktOff.totalPosPnl)).toNat + gain.toNat ∧
    s'.stackSp = s.stackSp ∧
    memEqOutside s'.mem s.mem (inSpan (mData + MktOff.totalPosPnl) 8) := by
  unfold Program.creditSatGain at hok
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, hSt, hRet⟩
  rw [storeU64_ok_iff] at hSt; rw [pure_ok_iff] at hRet; rcases hRet with ⟨rfl, hs'⟩; subst s'; subst hSt
  dsimp only
  let curTot := s.readU64 (mData + MktOff.totalPosPnl)
  have hMax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have hSatBounds : (Program.satAddGain rawGain posPnl curTot).toNat ≤ rawGain.toNat ∧
      posPnl.toNat + (Program.satAddGain rawGain posPnl curTot).toNat < 2 ^ 64 ∧
      curTot.toNat + (Program.satAddGain rawGain posPnl curTot).toNat < 2 ^ 64 := by
    unfold Program.satAddGain; dsimp only
    have hpLt := posPnl.toNat_lt; have htLt := curTot.toNat_lt
    have hr1 : (0xFFFFFFFFFFFFFFFF - posPnl).toNat = 2 ^ 64 - 1 - posPnl.toNat := by
      rw [u64_sub_toNat_noWrap (by rw [hMax]; omega), hMax]
    have hr2 : (0xFFFFFFFFFFFFFFFF - curTot).toNat = 2 ^ 64 - 1 - curTot.toNat := by
      rw [u64_sub_toNat_noWrap (by rw [hMax]; omega), hMax]
    by_cases h1 : (0xFFFFFFFFFFFFFFFF - posPnl) < (0xFFFFFFFFFFFFFFFF - curTot)
    · simp only [h1, ↓reduceIte]
      have h1N := UInt64.lt_iff_toNat_lt.mp h1
      by_cases h2 : rawGain < 0xFFFFFFFFFFFFFFFF - posPnl
      · simp only [h2, ↓reduceIte]; have h2N := UInt64.lt_iff_toNat_lt.mp h2; omega
      · simp only [h2, ↓reduceIte]; have h2N : ¬ rawGain.toNat < (0xFFFFFFFFFFFFFFFF - posPnl).toNat := fun h => h2 (UInt64.lt_iff_toNat_lt.mpr h); omega
    · simp only [h1, ↓reduceIte]
      have h1N : ¬ (0xFFFFFFFFFFFFFFFF - posPnl).toNat < (0xFFFFFFFFFFFFFFFF - curTot).toNat := fun h => h1 (UInt64.lt_iff_toNat_lt.mpr h)
      by_cases h2 : rawGain < 0xFFFFFFFFFFFFFFFF - curTot
      · simp only [h2, ↓reduceIte]; have h2N := UInt64.lt_iff_toNat_lt.mp h2; omega
      · simp only [h2, ↓reduceIte]; have h2N : ¬ rawGain.toNat < (0xFFFFFFFFFFFFFFFF - curTot).toNat := fun h => h2 (UInt64.lt_iff_toNat_lt.mpr h); omega
  have ⟨_, hNW, _⟩ := hm.off_noWrap (off := MktOff.totalPosPnl) (w := 8) (by decide) (by decide)
  refine ⟨hSatBounds.1, u64_add_toNat_noWrap hSatBounds.2.1, ?_, rfl,
    fun x hx => mem_writeU64_outside_span s _ x _ hNW hx⟩
  rw [SvmState.readU64_writeU64_same, u64_add_toNat_noWrap hSatBounds.2.2]

theorem zeroWordsLoop_writesWithin (base off nWords : UInt64)
    (hNW : (base + off).toNat + nWords.toNat * 8 ≤ 2 ^ 64)
    (hONW : off.toNat + nWords.toNat * 8 < 2 ^ 64) :
    WritesWithin (inSpanNat (base + off) (nWords.toNat * 8)) (Program.zeroWordsLoop base off nWords) := by
  suffices ∀ n : Nat, ∀ (o nw : UInt64), nw.toNat = n →
      (base + o).toNat + nw.toNat * 8 ≤ 2 ^ 64 → o.toNat + nw.toNat * 8 < 2 ^ 64 →
      WritesWithin (inSpanNat (base + o) (nw.toNat * 8)) (Program.zeroWordsLoop base o nw) from
    this nWords.toNat off nWords rfl hNW hONW
  intro n
  induction n with
  | zero =>
    intro o nw hnw _ _ s u s' hok x _
    have h0 : nw = 0 := UInt64.toNat_inj.mp hnw; subst h0
    unfold Program.zeroWordsLoop at hok; simp only [beq_self_eq_true, ↓reduceDIte, Pure.pure, SolanaM.pure] at hok
    cases hok; rfl
  | succ k ih =>
    intro o nw hnw hN hON s u s' hok x hx
    have hne : ¬ (nw == 0) = true := fun h => by have h0 := beq_iff_eq.mp h; subst h0; simp at hnw
    unfold Program.zeroWordsLoop at hok; simp only [hne] at hok
    rcases (bind_ok_iff _ _ u s s').mp hok with ⟨u1, s1, hst, hrec⟩
    have hs1 := (storeU64_ok_iff base o 0 u1 s s1).mp hst
    have h1 : (1 : UInt64).toNat = 1 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
    have hSub : (nw - 1).toNat = k := by rw [u64_sub_toNat_noWrap (by omega), h1]; omega
    have ho8 : (o + 8).toNat = o.toNat + 8 := by rw [u64_add_toNat_noWrap (by omega), h8]
    have hMemRec : s'.mem x = s1.mem x := by
      cases k with
      | zero =>
        have hnw1 : nw - 1 = 0 := UInt64.toNat_inj.mp hSub
        rw [hnw1] at hrec; unfold Program.zeroWordsLoop at hrec
        simp only [beq_self_eq_true, ↓reduceDIte, Pure.pure, SolanaM.pure] at hrec; cases hrec; rfl
      | succ k' =>
        have hbo8 : (base + (o + 8)).toNat = (base + o).toNat + 8 := by
          rw [← u64_add_assoc, u64_add_toNat_noWrap (by rw [h8]; omega), h8]
        exact ih (o + 8) (nw - 1) hSub (by rw [hbo8, hSub]; omega) (by rw [ho8, hSub]; omega) s1 u s' hrec x
          (fun hin => hx (by unfold inSpanNat at hin ⊢; rw [hbo8, hSub] at hin; omega))
    rw [hMemRec, hs1]
    exact mem_writeU64_outside_span s (base + o) x 0 (by omega)
      (fun hin => hx (by unfold inSpan at hin; unfold inSpanNat; rw [h8] at hin; omega))

theorem zeroWordsLoop_stackSp (base off nWords : UInt64) (s s' : SvmState)
    (hok : Program.zeroWordsLoop base off nWords s = .ok () s') : s'.stackSp = s.stackSp := by
  suffices ∀ n : Nat, ∀ (o nw : UInt64) (st st' : SvmState), nw.toNat = n →
      Program.zeroWordsLoop base o nw st = .ok () st' → st'.stackSp = st.stackSp from
    this nWords.toNat off nWords s s' rfl hok
  intro n
  induction n with
  | zero =>
    intro o nw st st' hnw h
    have h0 : nw = 0 := UInt64.toNat_inj.mp hnw; subst h0
    unfold Program.zeroWordsLoop at h; simp only [beq_self_eq_true, ↓reduceDIte, Pure.pure, SolanaM.pure] at h
    cases h; rfl
  | succ k ih =>
    intro o nw st st' hnw h
    have hne : ¬ (nw == 0) = true := fun hb => by have h0 := beq_iff_eq.mp hb; subst h0; simp at hnw
    unfold Program.zeroWordsLoop at h; simp only [hne] at h
    rcases (bind_ok_iff _ _ () st st').mp h with ⟨u1, s1, hst, hrec⟩
    have hs1 := (storeU64_ok_iff base o 0 u1 st s1).mp hst
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hSp1 : s1.stackSp = st.stackSp := by rw [hs1]; rfl
    exact (ih (o + 8) (nw - 1) s1 st' (by rw [u64_sub_toNat_noWrap (by omega), h1]; omega) hrec).trans hSp1

theorem findLegLoop_pure (pflData mid idx : UInt64) : PureM (Program.findLegLoop pflData mid idx) := by
  suffices ∀ n : Nat, ∀ i : UInt64, (MAX_LEGS - i).toNat = n → PureM (Program.findLegLoop pflData mid i) from
    this (MAX_LEGS - idx).toNat idx rfl
  intro n; induction n with
  | zero =>
    intro i hn s r s' hok; unfold Program.findLegLoop at hok
    by_cases hge : i ≥ MAX_LEGS
    · simp only [hge, ↓reduceDIte, pure_ok_iff] at hok; exact hok.2
    · exfalso; have hlt : i.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge (fun h => hge (UInt64.le_iff_toNat_le.mpr h))
      rw [u64_sub_toNat_noWrap (by omega)] at hn; omega
  | succ k ih =>
    intro i hn s r s' hok; unfold Program.findLegLoop at hok
    by_cases hge : i ≥ MAX_LEGS
    · simp only [hge, ↓reduceDIte, pure_ok_iff] at hok; exact hok.2
    · simp only [hge, ↓reduceDIte] at hok; have hok := bind_loadU8_ok hok
      have hlt : i.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge (fun h => hge (UInt64.le_iff_toNat_le.mpr h))
      have h1 : (1 : UInt64).toNat = 1 := rfl; have h8 : MAX_LEGS.toNat = 8 := rfl
      have hAdd : (i + 1).toNat = i.toNat + 1 := by rw [u64_add_toNat_noWrap (by omega), h1]
      have hNext : (MAX_LEGS - (i + 1)).toNat = k := by
        rw [u64_sub_toNat_noWrap (by omega), hAdd]; rw [u64_sub_toNat_noWrap (by omega)] at hn; omega
      by_cases hAct : (s.readU8 (Program.legPtrAt pflData i + LegOff.active) != 0) = true
      · simp only [hAct, ↓reduceIte] at hok; have hok := bind_loadU64_ok hok
        by_cases hMid : s.readU64 (Program.legPtrAt pflData i + LegOff.marketId) == mid
        · simp only [hMid, ↓reduceIte, pure_ok_iff] at hok; exact hok.2
        · simp only [hMid, Bool.false_eq_true, ↓reduceIte] at hok; exact ih (i + 1) hNext s r s' hok
      · simp only [hAct, Bool.false_eq_true, ↓reduceIte] at hok; exact ih (i + 1) hNext s r s' hok

theorem findEmptySlotLoop_pure (pflData idx : UInt64) : PureM (Program.findEmptySlotLoop pflData idx) := by
  suffices ∀ n : Nat, ∀ i : UInt64, (MAX_LEGS - i).toNat = n → PureM (Program.findEmptySlotLoop pflData i) from
    this (MAX_LEGS - idx).toNat idx rfl
  intro n; induction n with
  | zero =>
    intro i hn s r s' hok; unfold Program.findEmptySlotLoop at hok
    by_cases hge : i ≥ MAX_LEGS
    · simp only [hge, ↓reduceDIte, pure_ok_iff] at hok; exact hok.2
    · exfalso; have hlt : i.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge (fun h => hge (UInt64.le_iff_toNat_le.mpr h))
      rw [u64_sub_toNat_noWrap (by omega)] at hn; omega
  | succ k ih =>
    intro i hn s r s' hok; unfold Program.findEmptySlotLoop at hok
    by_cases hge : i ≥ MAX_LEGS
    · simp only [hge, ↓reduceDIte, pure_ok_iff] at hok; exact hok.2
    · simp only [hge, ↓reduceDIte] at hok; have hok := bind_loadU8_ok hok
      by_cases hAct : s.readU8 (Program.legPtrAt pflData i + LegOff.active) == 0
      · simp only [hAct, ↓reduceIte, pure_ok_iff] at hok; exact hok.2
      · simp only [hAct, Bool.false_eq_true, ↓reduceIte] at hok
        have hlt : i.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge (fun h => hge (UInt64.le_iff_toNat_le.mpr h))
        have h1 : (1 : UInt64).toNat = 1 := rfl; have h8 : MAX_LEGS.toNat = 8 := rfl
        have hAdd : (i + 1).toNat = i.toNat + 1 := by rw [u64_add_toNat_noWrap (by omega), h1]
        have hNext : (MAX_LEGS - (i + 1)).toNat = k := by
          rw [u64_sub_toNat_noWrap (by omega), hAdd]; rw [u64_sub_toNat_noWrap (by omega)] at hn; omega
        exact ih (i + 1) hNext s r s' hok

theorem findLegLoop_found (pflData mid idx slot : UInt64) (s s' : SvmState)
    (hok : Program.findLegLoop pflData mid idx s = .ok slot s')
    (hLt : slot.toNat < 8) :
    s' = s ∧
    s.readU8 (Program.legPtrAt pflData slot + LegOff.active) ≠ 0 ∧
    s.readU64 (Program.legPtrAt pflData slot + LegOff.marketId) = mid := by
  have hAux : ∀ (n : Nat) (i : UInt64), (MAX_LEGS - i).toNat = n →
      Program.findLegLoop pflData mid i s = .ok slot s' →
      s' = s ∧
      s.readU8 (Program.legPtrAt pflData slot + LegOff.active) ≠ 0 ∧
      s.readU64 (Program.legPtrAt pflData slot + LegOff.marketId) = mid := by
    intro n
    induction n with
    | zero =>
      intro i hn h
      unfold Program.findLegLoop at h
      split at h
      · rw [pure_ok_iff] at h; rcases h with ⟨rfl, _⟩; exact absurd hLt (by decide)
      · rename_i hge
        have hlt : i.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge fun hc => hge (UInt64.le_iff_toNat_le.mpr hc)
        rw [u64_sub_toNat_noWrap (Nat.le_of_lt hlt)] at hn; omega
    | succ k ih =>
      intro i hn h
      unfold Program.findLegLoop at h
      split at h
      · rw [pure_ok_iff] at h; rcases h with ⟨rfl, _⟩; exact absurd hLt (by decide)
      · rename_i hge
        have hlt : i.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge fun hc => hge (UInt64.le_iff_toNat_le.mpr hc)
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hmax : MAX_LEGS.toNat = 8 := rfl
        have hNext : (MAX_LEGS - (i + 1)).toNat = k := by
          have ha : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (by omega)
          rw [u64_sub_toNat_noWrap (by rw [ha]; omega), ha]
          rw [u64_sub_toNat_noWrap (Nat.le_of_lt hlt)] at hn; omega
        have h := bind_loadU8_ok h
        by_cases hAct : (s.readU8 (Program.legPtrAt pflData i + LegOff.active) != 0) = true
        · simp only [hAct, ↓reduceIte] at h
          have h := bind_loadU64_ok h
          by_cases hMid : (s.readU64 (Program.legPtrAt pflData i + LegOff.marketId) == mid) = true
          · simp only [hMid, ↓reduceIte, pure_ok_iff] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨rfl, bne_iff_ne.mp hAct, beq_iff_eq.mp hMid⟩
          · simp only [hMid, Bool.false_eq_true, ↓reduceIte] at h
            exact ih (i + 1) hNext h
        · simp only [hAct, Bool.false_eq_true, ↓reduceIte] at h
          exact ih (i + 1) hNext h
  exact hAux (MAX_LEGS - idx).toNat idx rfl hok

/-- Minimal-index property of `Program.findLegLoop`: every slot `k` with `idx ≤ k < slot`
    is either inactive (`active = 0`) or holds a different `marketId ≠ mid`. -/
theorem findLegLoop_min_idx (pflData mid idx slot : UInt64) (s s' : SvmState)
    (hok : Program.findLegLoop pflData mid idx s = .ok slot s')
    (hLt : slot.toNat < 8) :
    ∀ k : UInt64, idx.toNat ≤ k.toNat → k.toNat < slot.toNat →
      s.readU8 (Program.legPtrAt pflData k + LegOff.active) ≠ 0 →
      s.readU64 (Program.legPtrAt pflData k + LegOff.marketId) ≠ mid := by
  have hAux : ∀ (n : Nat) (i : UInt64), (MAX_LEGS - i).toNat = n →
      Program.findLegLoop pflData mid i s = .ok slot s' →
      ∀ k : UInt64, i.toNat ≤ k.toNat → k.toNat < slot.toNat →
        s.readU8 (Program.legPtrAt pflData k + LegOff.active) ≠ 0 →
        s.readU64 (Program.legPtrAt pflData k + LegOff.marketId) ≠ mid := by
    intro n
    induction n with
    | zero =>
      intro i hn h
      unfold Program.findLegLoop at h
      split at h
      · rw [pure_ok_iff] at h; rcases h with ⟨rfl, _⟩; exact absurd hLt (by decide)
      · rename_i hge
        have hlt : i.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge fun hc => hge (UInt64.le_iff_toNat_le.mpr hc)
        rw [u64_sub_toNat_noWrap (Nat.le_of_lt hlt)] at hn; omega
    | succ m ih =>
      intro i hn h k hLo hHi hKAct
      unfold Program.findLegLoop at h
      split at h
      · rw [pure_ok_iff] at h; rcases h with ⟨rfl, _⟩; exact absurd hLt (by decide)
      · rename_i hge
        have hlt : i.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge fun hc => hge (UInt64.le_iff_toNat_le.mpr hc)
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hmax : MAX_LEGS.toNat = 8 := rfl
        have hNext : (MAX_LEGS - (i + 1)).toNat = m := by
          have ha : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (by omega)
          rw [u64_sub_toNat_noWrap (by rw [ha]; omega), ha]
          rw [u64_sub_toNat_noWrap (Nat.le_of_lt hlt)] at hn; omega
        have h := bind_loadU8_ok h
        by_cases hAct : (s.readU8 (Program.legPtrAt pflData i + LegOff.active) != 0) = true
        · simp only [hAct, ↓reduceIte] at h
          have h := bind_loadU64_ok h
          by_cases hMid : (s.readU64 (Program.legPtrAt pflData i + LegOff.marketId) == mid) = true
          · simp only [hMid, ↓reduceIte, pure_ok_iff] at h
            rcases h with ⟨rfl, _⟩; omega
          · simp only [hMid, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hKi : k = i
            · subst hKi; exact fun hEq => hMid (beq_iff_eq.mpr hEq)
            · have hHa : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (by omega)
              have hNeN : k.toNat ≠ i.toNat := fun he => hKi (UInt64.toNat_inj.mp he)
              exact ih (i + 1) hNext h k (by rw [hHa]; omega) hHi hKAct
        · simp only [hAct, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hKi : k = i
          · subst hKi; exact absurd (bne_iff_ne.mpr hKAct) hAct
          · have hHa : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (by omega)
            have hNeN : k.toNat ≠ i.toNat := fun he => hKi (UInt64.toNat_inj.mp he)
            exact ih (i + 1) hNext h k (by rw [hHa]; omega) hHi hKAct
  exact hAux (MAX_LEGS - idx).toNat idx rfl hok

theorem findEmptySlotLoop_found (pflData idx emp : UInt64) (s s' : SvmState)
    (hok : Program.findEmptySlotLoop pflData idx s = .ok emp s')
    (hLt : emp.toNat < 8) :
    s' = s ∧ s.readU8 (Program.legPtrAt pflData emp + LegOff.active) = 0 := by
  have hAux : ∀ (n : Nat) (i : UInt64), (MAX_LEGS - i).toNat = n →
      Program.findEmptySlotLoop pflData i s = .ok emp s' →
      s' = s ∧ s.readU8 (Program.legPtrAt pflData emp + LegOff.active) = 0 := by
    intro n
    induction n with
    | zero =>
      intro i hn h
      unfold Program.findEmptySlotLoop at h
      split at h
      · rw [pure_ok_iff] at h; rcases h with ⟨rfl, _⟩; exact absurd hLt (by decide)
      · rename_i hge
        have hlt : i.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge fun hc => hge (UInt64.le_iff_toNat_le.mpr hc)
        rw [u64_sub_toNat_noWrap (Nat.le_of_lt hlt)] at hn; omega
    | succ k ih =>
      intro i hn h
      unfold Program.findEmptySlotLoop at h
      split at h
      · rw [pure_ok_iff] at h; rcases h with ⟨rfl, _⟩; exact absurd hLt (by decide)
      · rename_i hge
        have hlt : i.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge fun hc => hge (UInt64.le_iff_toNat_le.mpr hc)
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hmax : MAX_LEGS.toNat = 8 := rfl
        have hNext : (MAX_LEGS - (i + 1)).toNat = k := by
          have ha : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (by omega)
          rw [u64_sub_toNat_noWrap (by rw [ha]; omega), ha]
          rw [u64_sub_toNat_noWrap (Nat.le_of_lt hlt)] at hn; omega
        have h := bind_loadU8_ok h
        by_cases hAct : (s.readU8 (Program.legPtrAt pflData i + LegOff.active) == 0) = true
        · simp only [hAct, ↓reduceIte, pure_ok_iff] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨rfl, beq_iff_eq.mp hAct⟩
        · simp only [hAct, Bool.false_eq_true, ↓reduceIte] at h
          exact ih (i + 1) hNext h
  exact hAux (MAX_LEGS - idx).toNat idx rfl hok

theorem checkOracleFresh_pure (mData curSlot : UInt64) : PureM (Program.checkOracleFresh mData curSlot) := by
  intro s _ s' hok; unfold Program.checkOracleFresh at hok
  have hok := bind_loadU64_ok (bind_loadU64_ok hok)
  exact (require_ok_iff _ _ () s s').mp hok |>.2

/-- Pure read-only spec of `Program.checkAllLegsFlatLoop`:
    leaves `s' = s` and guarantees every leg slot `j ∈ [idx, 8)` has `active = 0 ∧ side = SIDE_FLAT`. -/
theorem kernel_checkAllLegsFlatLoop_spec (pflData idx : UInt64) (s s' : SvmState)
    (hok : Program.checkAllLegsFlatLoop pflData idx s = .ok () s') :
    s' = s ∧
    ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      let lp := Program.legPtrAt pflData j
      s.readU8 (lp + LegOff.active) = 0 ∧ s.readU8 (lp + LegOff.side) = SIDE_FLAT := by
  have hAux : ∀ (n : Nat) (i : UInt64), (MAX_LEGS - i).toNat = n →
      Program.checkAllLegsFlatLoop pflData i s = .ok () s' →
      s' = s ∧ ∀ j : UInt64, i.toNat ≤ j.toNat → j.toNat < 8 →
        s.readU8 (Program.legPtrAt pflData j + LegOff.active) = 0 ∧
        s.readU8 (Program.legPtrAt pflData j + LegOff.side) = SIDE_FLAT := by
    intro n
    induction n with
    | zero =>
      intro i hn h
      unfold Program.checkAllLegsFlatLoop at h
      split at h
      · rename_i hge
        rw [pure_ok_iff] at h
        have hGeN : MAX_LEGS.toNat ≤ i.toNat := UInt64.le_iff_toNat_le.mp hge
        have hmax : MAX_LEGS.toNat = 8 := rfl
        exact ⟨h.2, fun j hle hj => by omega⟩
      · rename_i hlt
        have hltN : i.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge fun hc => hlt (UInt64.le_iff_toNat_le.mpr hc)
        rw [u64_sub_toNat_noWrap (Nat.le_of_lt hltN)] at hn; omega
    | succ k ih =>
      intro i hn h
      unfold Program.checkAllLegsFlatLoop at h
      split at h
      · rename_i hge
        rw [pure_ok_iff] at h
        have hGeN : MAX_LEGS.toNat ≤ i.toNat := UInt64.le_iff_toNat_le.mp hge
        have hmax : MAX_LEGS.toNat = 8 := rfl
        exact ⟨h.2, fun j hle hj => by omega⟩
      · rename_i hlt
        have hltN : i.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge fun hc => hlt (UInt64.le_iff_toNat_le.mpr hc)
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hmax : MAX_LEGS.toNat = 8 := rfl
        have ha : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (by omega)
        have hNext : (MAX_LEGS - (i + 1)).toNat = k := by
          rw [u64_sub_toNat_noWrap (by rw [ha]; omega), ha]
          rw [u64_sub_toNat_noWrap (Nat.le_of_lt hltN)] at hn; omega
        have h := bind_loadU8_ok h
        have h := bind_loadU8_ok h
        have ⟨hReq, hRest⟩ := bind_require_ok h
        simp only [Bool.and_eq_true, beq_iff_eq] at hReq
        have ⟨hs', hRec⟩ := ih (i + 1) hNext hRest
        refine ⟨hs', fun j hle hj => ?_⟩
        by_cases heq : j.toNat = i.toNat
        · have hjEq : j = i := UInt64.toNat_inj.mp heq
          subst hjEq; exact hReq
        · exact hRec j (by rw [ha]; omega) hj
  exact hAux (MAX_LEGS - idx).toNat idx rfl hok

theorem checkAllLegsFlatLoop_pure (pflData idx : UInt64) :
    PureM (Program.checkAllLegsFlatLoop pflData idx) := fun s _ s' hok =>
  (kernel_checkAllLegsFlatLoop_spec pflData idx s s' hok).1

theorem findOrAllocLegSlot_spec (fData mktKey mid slot : UInt64) (s s' : SvmState)
    (hf : PflPtrValid fData)
    (hok : Program.findOrAllocLegSlot fData mktKey mid s = .ok slot s') :
    slot.toNat < 8 ∧ s'.stackSp = s.stackSp ∧
    memEqOutside s'.mem s.mem (fun x =>
      inSpan (Program.legPtrAt fData slot) PflOff.legStride x) := by
  unfold Program.findOrAllocLegSlot at hok
  rcases bind_pureM_ok (findLegLoop_pure fData mid 0) hok with ⟨ex, _, hRest⟩
  by_cases hEx : ex < MAX_LEGS
  · simp only [hEx, ↓reduceIte] at hRest
    rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRest with ⟨_, _, hRet⟩
    rw [pure_ok_iff] at hRet; rcases hRet with ⟨rfl, hs'⟩; subst s'
    exact ⟨UInt64.lt_iff_toNat_lt.mp hEx, rfl, memEqOutside_refl _ _⟩
  · simp only [hEx, ↓reduceIte] at hRest
    rcases bind_pureM_ok (findEmptySlotLoop_pure fData 0) hRest with ⟨emp, _, hRest2⟩
    have ⟨hEmpLtB, hWrites⟩ := bind_require_ok hRest2
    have hEmpLt : emp.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hEmpLtB)
    have hLpV := legPtrAt_spanValid hf hEmpLt
    let lp := Program.legPtrAt fData emp
    have hSub : ∀ off w : UInt64, off.toNat + w.toNat ≤ PflOff.legStride.toNat →
        ∀ x, inSpan (lp + off) w x → inSpan lp PflOff.legStride x :=
      fun off w hfit x hx => hLpV.inSpan_sub hfit hx
    have hNW : ∀ off w : UInt64, off.toNat + w.toNat ≤ PflOff.legStride.toNat → 0 < w.toNat →
        (lp + off).toNat + w.toNat ≤ 2 ^ 64 := fun off w hf' hw => (hLpV.off_noWrap hf' hw).2.1
    have hW : WritesWithin (fun x => inSpan lp PflOff.legStride x)
        (do
          storeU8 lp LegOff.active 1; storeU8 lp LegOff.side SIDE_FLAT
          storeU64 lp LegOff.marketId mid; pubkeyCopy (lp + LegOff.market) mktKey
          storeU64 lp LegOff.rawBasis 0; storeU64 lp LegOff.entryK K_ZERO
          storeU64 lp LegOff.posPnl 0; storeU64 lp LegOff.cachedMm 0
          storeU64 lp LegOff.cachedIm 0; storeU64 lp LegOff.lastRefreshSlot 0
          storeU64 lp LegOff.lockedMm 0
          return emp) :=
      WritesWithin.bind (WritesWithin.weaken (hSub LegOff.active 1 (by decide)) (WritesWithin.storeU8 lp _ _)) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (hSub LegOff.side 1 (by decide)) (WritesWithin.storeU8 lp _ _)) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (hSub LegOff.marketId 8 (by decide)) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (hSub LegOff.market 32 (by decide)) (WritesWithin.pubkeyCopy _ _ (hNW _ 32 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (hSub LegOff.rawBasis 8 (by decide)) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (hSub LegOff.entryK 8 (by decide)) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (hSub LegOff.posPnl 8 (by decide)) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (hSub LegOff.cachedMm 8 (by decide)) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (hSub LegOff.cachedIm 8 (by decide)) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (hSub LegOff.lastRefreshSlot 8 (by decide)) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (hSub LegOff.lockedMm 8 (by decide)) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.pure _ emp
    have hSlotEq : slot = emp ∧ s'.stackSp = s.stackSp := by
      have hStSp : ∀ {m1 : SolanaM Unit} {m2 : SolanaM UInt64} {a : UInt64} {st st' : SvmState},
          (∀ x y, m1 x = .ok () y → y.stackSp = x.stackSp) →
          (∀ x y, m2 x = .ok a y → a = emp ∧ y.stackSp = x.stackSp) →
          (m1 >>= fun _ => m2) st = .ok a st' → a = emp ∧ st'.stackSp = st.stackSp := by
        intro _ _ _ _ st' h1 h2 hb
        rw [bind_ok_iff] at hb; rcases hb with ⟨⟨⟩, sm, hm1, hm2⟩
        have ⟨he, hsp2⟩ := h2 sm st' hm2; exact ⟨he, hsp2.trans (h1 _ _ hm1)⟩
      have hU8 : ∀ p o v x y, storeU8 p o v x = .ok () y → y.stackSp = x.stackSp := fun _ _ _ _ _ h => by
        rw [storeU8_ok_iff] at h; rw [h]; rfl
      have hU64 : ∀ p o v x y, storeU64 p o v x = .ok () y → y.stackSp = x.stackSp := fun _ _ _ _ _ h => by
        rw [storeU64_ok_iff] at h; rw [h]; rfl
      have hPc : ∀ dst src x y, pubkeyCopy dst src x = .ok () y → y.stackSp = x.stackSp := fun dst src x y h => by
        unfold pubkeyCopy at h
        rw [bind_ok_iff] at h; rcases h with ⟨_, _, h1, h⟩; rw [rawLoadU64_ok_iff] at h1; rcases h1 with ⟨_, rfl⟩
        rw [bind_ok_iff] at h; rcases h with ⟨_, _, h1, h⟩; rw [rawStoreU64_ok_iff] at h1; subst h1
        rw [bind_ok_iff] at h; rcases h with ⟨_, _, h1, h⟩; rw [rawLoadU64_ok_iff] at h1; rcases h1 with ⟨_, rfl⟩
        rw [bind_ok_iff] at h; rcases h with ⟨_, _, h1, h⟩; rw [rawStoreU64_ok_iff] at h1; subst h1
        rw [bind_ok_iff] at h; rcases h with ⟨_, _, h1, h⟩; rw [rawLoadU64_ok_iff] at h1; rcases h1 with ⟨_, rfl⟩
        rw [bind_ok_iff] at h; rcases h with ⟨_, _, h1, h⟩; rw [rawStoreU64_ok_iff] at h1; subst h1
        rw [bind_ok_iff] at h; rcases h with ⟨_, _, h1, h⟩; rw [rawLoadU64_ok_iff] at h1; rcases h1 with ⟨_, rfl⟩
        rw [rawStoreU64_ok_iff] at h; rw [h]; rfl
      refine hStSp (hU8 _ _ _) (fun _ _ h => hStSp (hU8 _ _ _) (fun _ _ h =>
        hStSp (hU64 _ _ _) (fun _ _ h => hStSp (hPc _ _) (fun _ _ h =>
        hStSp (hU64 _ _ _) (fun _ _ h => hStSp (hU64 _ _ _) (fun _ _ h =>
        hStSp (hU64 _ _ _) (fun _ _ h => hStSp (hU64 _ _ _) (fun _ _ h =>
        hStSp (hU64 _ _ _) (fun _ _ h => hStSp (hU64 _ _ _) (fun _ _ h =>
        hStSp (hU64 _ _ _) (fun _ _ h => by
          rw [pure_ok_iff] at h; exact ⟨h.1, by rw [h.2]⟩) h) h) h) h) h) h) h) h) h) h) hWrites
    rw [hSlotEq.1]; exact ⟨hEmpLt, hSlotEq.2, hW s slot s' hWrites⟩

/-- Exact leg-slot postcondition of `Program.findOrAllocLegSlot`:
    either reuses an existing active slot for `mid` (`s' = s`), OR initializes a previously
    inactive slot (`active = 0`) with `active = 1`, `side = SIDE_FLAT`, `marketId = mid`, `rawBasis = 0`. -/
theorem findOrAllocLegSlot_leg_props (fData mktKey mid slot : UInt64) (s s' : SvmState)
    (hf : PflPtrValid fData)
    (hok : Program.findOrAllocLegSlot fData mktKey mid s = .ok slot s') :
    let lp := Program.legPtrAt fData slot
    slot.toNat < 8 ∧
    s'.readU8 (lp + LegOff.active) ≠ 0 ∧
    s'.readU64 (lp + LegOff.marketId) = mid ∧
    (s' = s ∨ (s.readU8 (lp + LegOff.active) = 0 ∧
      s'.readU8 (lp + LegOff.side) = SIDE_FLAT ∧
      s'.readU64 (lp + LegOff.rawBasis) = 0)) := by
  unfold Program.findOrAllocLegSlot at hok
  rcases bind_pureM_ok (findLegLoop_pure fData mid 0) hok with ⟨ex, hFind, hRest⟩
  by_cases hEx : ex < MAX_LEGS
  · simp only [hEx, ↓reduceIte] at hRest
    rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRest with ⟨_, _, hRet⟩
    rw [pure_ok_iff] at hRet; rcases hRet with ⟨rfl, hs'⟩; subst s'
    have hLt : slot.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hEx
    have ⟨_, hAct, hMid⟩ := findLegLoop_found fData mid 0 slot s s hFind hLt
    exact ⟨hLt, hAct, hMid, Or.inl rfl⟩
  · simp only [hEx, ↓reduceIte] at hRest
    rcases bind_pureM_ok (findEmptySlotLoop_pure fData 0) hRest with ⟨emp, hEmpF, hRest2⟩
    have ⟨hEmpLtB, hWrites⟩ := bind_require_ok hRest2
    have hEmpLt : emp.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hEmpLtB)
    have ⟨_, hPreAct0⟩ := findEmptySlotLoop_found fData 0 emp s s hEmpF hEmpLt
    have hLpV := legPtrAt_spanValid hf hEmpLt
    let lp := Program.legPtrAt fData emp
    have hNW : ∀ off w : UInt64, off.toNat + w.toNat ≤ PflOff.legStride.toNat → 0 < w.toNat →
        (lp + off).toNat + w.toNat ≤ 2 ^ 64 := fun off w hf' hw => (hLpV.off_noWrap hf' hw).2.1
    rw [bind_ok_iff] at hWrites; rcases hWrites with ⟨_, s1, hW1, hWrites⟩; rw [storeU8_ok_iff] at hW1; subst s1
    rw [bind_ok_iff] at hWrites; rcases hWrites with ⟨_, s2, hW2, hWrites⟩; rw [storeU8_ok_iff] at hW2; subst s2
    rw [bind_ok_iff] at hWrites; rcases hWrites with ⟨_, s3, hW3, hWrites⟩; rw [storeU64_ok_iff] at hW3; subst s3
    rw [bind_ok_iff] at hWrites; rcases hWrites with ⟨_, s4, hW4, hWrites⟩
    have hW4Out := WritesWithin.pubkeyCopy (lp + LegOff.market) mktKey (hNW LegOff.market 32 (by decide) (by decide)) _ _ _ hW4
    rw [bind_ok_iff] at hWrites; rcases hWrites with ⟨_, s5, hW5, hWrites⟩; rw [storeU64_ok_iff] at hW5; subst s5
    have hTailW : WritesWithin (fun x =>
        inSpan (lp + LegOff.entryK) 8 x ∨ inSpan (lp + LegOff.posPnl) 8 x ∨
        inSpan (lp + LegOff.cachedMm) 8 x ∨ inSpan (lp + LegOff.cachedIm) 8 x ∨
        inSpan (lp + LegOff.lastRefreshSlot) 8 x ∨ inSpan (lp + LegOff.lockedMm) 8 x)
        (do
          storeU64 lp LegOff.entryK K_ZERO
          storeU64 lp LegOff.posPnl 0
          storeU64 lp LegOff.cachedMm 0
          storeU64 lp LegOff.cachedIm 0
          storeU64 lp LegOff.lastRefreshSlot 0
          storeU64 lp LegOff.lockedMm 0
          return emp) :=
      WritesWithin.bind (WritesWithin.weaken (fun _ h => Or.inl h) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (fun _ h => Or.inr (Or.inl h)) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (fun _ h => Or.inr (Or.inr (Or.inl h))) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (fun _ h => Or.inr (Or.inr (Or.inr (Or.inl h)))) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (fun _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (fun _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.pure _ emp
    have hTailMem := hTailW _ slot s' hWrites
    have hSlotEq : slot = emp := by
      rw [bind_ok_iff] at hWrites; rcases hWrites with ⟨_, _, _, hWrites⟩
      rw [bind_ok_iff] at hWrites; rcases hWrites with ⟨_, _, _, hWrites⟩
      rw [bind_ok_iff] at hWrites; rcases hWrites with ⟨_, _, _, hWrites⟩
      rw [bind_ok_iff] at hWrites; rcases hWrites with ⟨_, _, _, hWrites⟩
      rw [bind_ok_iff] at hWrites; rcases hWrites with ⟨_, _, _, hWrites⟩
      rw [bind_ok_iff] at hWrites; rcases hWrites with ⟨_, _, _, hWrites⟩
      rw [pure_ok_iff] at hWrites; exact hWrites.1
    subst hSlotEq
    have hNotInTail : ∀ o w : UInt64, o.toNat + w.toNat ≤ PflOff.legStride.toNat →
        ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.entryK, size := 8 } = true →
        ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.posPnl, size := 8 } = true →
        ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.cachedMm, size := 8 } = true →
        ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.cachedIm, size := 8 } = true →
        ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.lastRefreshSlot, size := 8 } = true →
        ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.lockedMm, size := 8 } = true →
        ∀ x, inSpan (lp + o) w x →
          ¬ (inSpan (lp + LegOff.entryK) 8 x ∨ inSpan (lp + LegOff.posPnl) 8 x ∨
             inSpan (lp + LegOff.cachedMm) 8 x ∨ inSpan (lp + LegOff.cachedIm) 8 x ∨
             inSpan (lp + LegOff.lastRefreshSlot) 8 x ∨ inSpan (lp + LegOff.lockedMm) 8 x) := fun o w hf' d1 d2 d3 d4 d5 d6 x hx => by
      rintro (h | h | h | h | h | h)
      · exact spanValid_field_disj hLpV hf' (by decide) d1 hx h
      · exact spanValid_field_disj hLpV hf' (by decide) d2 hx h
      · exact spanValid_field_disj hLpV hf' (by decide) d3 hx h
      · exact spanValid_field_disj hLpV hf' (by decide) d4 hx h
      · exact spanValid_field_disj hLpV hf' (by decide) d5 hx h
      · exact spanValid_field_disj hLpV hf' (by decide) d6 hx h
    have hIn1 : ∀ o : UInt64, inSpan (lp + o) 1 (lp + o) := fun o =>
      ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
    have hRaw' : s'.readU64 (lp + LegOff.rawBasis) = 0 := by
      have h1 := readU64_eq_of_memEqRange (hNW LegOff.rawBasis 8 (by decide) (by decide)) fun x hx =>
        hTailMem x (hNotInTail LegOff.rawBasis 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) x hx)
      rw [h1, SvmState.readU64_writeU64_same]
    have hMid' : s'.readU64 (lp + LegOff.marketId) = mid := by
      have h1 := readU64_eq_of_memEqRange (hNW LegOff.marketId 8 (by decide) (by decide)) fun x hx =>
        hTailMem x (hNotInTail LegOff.marketId 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) x hx)
      have h2 := readU64_eq_of_memEqRange (hNW LegOff.marketId 8 (by decide) (by decide)) fun x hx =>
        mem_writeU64_outside_span s4 (lp + LegOff.rawBasis) x 0 (hNW LegOff.rawBasis 8 (by decide) (by decide))
          (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)
      have h3 := readU64_eq_of_memEqRange (hNW LegOff.marketId 8 (by decide) (by decide)) fun x hx =>
        hW4Out x (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)
      rw [h1, h2, h3, SvmState.readU64_writeU64_same]
    have hSide' : s'.readU8 (lp + LegOff.side) = SIDE_FLAT := by
      have h1 : s'.readU8 (lp + LegOff.side) = (s4.writeU64 (lp + LegOff.rawBasis) 0).readU8 (lp + LegOff.side) :=
        DoStep.readU8_eq_of_mem_eq_outside hTailMem (hNotInTail LegOff.side 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ (hIn1 _))
      have h2 : (s4.writeU64 (lp + LegOff.rawBasis) 0).readU8 (lp + LegOff.side) = s4.readU8 (lp + LegOff.side) :=
        mem_writeU64_outside_span s4 _ _ 0 (hNW LegOff.rawBasis 8 (by decide) (by decide))
          (spanValid_field_disj hLpV (by decide) (by decide) (by decide) (hIn1 _))
      have h3 : s4.readU8 (lp + LegOff.side) =
          (((s.writeU8 (lp + LegOff.active) 1).writeU8 (lp + LegOff.side) SIDE_FLAT).writeU64 (lp + LegOff.marketId) mid).readU8 (lp + LegOff.side) :=
        hW4Out _ (spanValid_field_disj hLpV (by decide) (by decide) (by decide) (hIn1 _))
      have h4 : (((s.writeU8 (lp + LegOff.active) 1).writeU8 (lp + LegOff.side) SIDE_FLAT).writeU64 (lp + LegOff.marketId) mid).readU8 (lp + LegOff.side) =
          ((s.writeU8 (lp + LegOff.active) 1).writeU8 (lp + LegOff.side) SIDE_FLAT).readU8 (lp + LegOff.side) :=
        mem_writeU64_outside_span _ _ _ mid (hNW LegOff.marketId 8 (by decide) (by decide))
          (spanValid_field_disj hLpV (by decide) (by decide) (by decide) (hIn1 _))
      rw [h1, h2, h3, h4]; exact mem_writeU8_same _ _ _
    have hAct' : s'.readU8 (lp + LegOff.active) = 1 := by
      have h1 : s'.readU8 (lp + LegOff.active) = (s4.writeU64 (lp + LegOff.rawBasis) 0).readU8 (lp + LegOff.active) :=
        DoStep.readU8_eq_of_mem_eq_outside hTailMem (hNotInTail LegOff.active 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ (hIn1 _))
      have h2 : (s4.writeU64 (lp + LegOff.rawBasis) 0).readU8 (lp + LegOff.active) = s4.readU8 (lp + LegOff.active) :=
        mem_writeU64_outside_span s4 _ _ 0 (hNW LegOff.rawBasis 8 (by decide) (by decide))
          (spanValid_field_disj hLpV (by decide) (by decide) (by decide) (hIn1 _))
      have h3 : s4.readU8 (lp + LegOff.active) =
          (((s.writeU8 (lp + LegOff.active) 1).writeU8 (lp + LegOff.side) SIDE_FLAT).writeU64 (lp + LegOff.marketId) mid).readU8 (lp + LegOff.active) :=
        hW4Out _ (spanValid_field_disj hLpV (by decide) (by decide) (by decide) (hIn1 _))
      have h4 : (((s.writeU8 (lp + LegOff.active) 1).writeU8 (lp + LegOff.side) SIDE_FLAT).writeU64 (lp + LegOff.marketId) mid).readU8 (lp + LegOff.active) =
          ((s.writeU8 (lp + LegOff.active) 1).writeU8 (lp + LegOff.side) SIDE_FLAT).readU8 (lp + LegOff.active) :=
        mem_writeU64_outside_span _ _ _ mid (hNW LegOff.marketId 8 (by decide) (by decide))
          (spanValid_field_disj hLpV (by decide) (by decide) (by decide) (hIn1 _))
      have h5 : ((s.writeU8 (lp + LegOff.active) 1).writeU8 (lp + LegOff.side) SIDE_FLAT).readU8 (lp + LegOff.active) =
          (s.writeU8 (lp + LegOff.active) 1).readU8 (lp + LegOff.active) :=
        mem_writeU8_outside _ _ _ _ (spanValid_field_disj hLpV (by decide) (by decide) (by decide) (hIn1 _))
      rw [h1, h2, h3, h4, h5]; exact mem_writeU8_same _ _ _
    exact ⟨hEmpLt, by rw [hAct']; decide, hMid', Or.inr ⟨hPreAct0, hSide', hRaw'⟩⟩


end Percolator.Verify.KernelSpecs
