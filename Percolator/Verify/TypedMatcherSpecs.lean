/-
  Percolator.Verify.TypedMatcherSpecs — handler proofs for `Percolator/Matcher.lean`.

  Directly on compiled `SolanaM` (`handleInitPropAmm`, `handleUpdatePropAmm`, `handlePropAmmQuote`).
  The LP authority is the signer copied into `PropOff.owner` (there is no `lpPfl` field).
  `percProg` is the executing `progId`, required as `ctx.owner` and not stored.
  Op 2 clamps `execPrice` by the offer `maxMove` band around `markP`. Configured
  `halfSpreadBps` and `impactBps` are folded into `effBps` and then capped by `maxMove`.
  `k = 1` uses that half-spread on both sides. `k ≥ 2` runs `scanBatchNotionals` and
  `batchHalfSpreads` to choose `(effLong, effShort)`. The proved band is the offer `maxMove`.
  The quote handler does not read offer `limitPrice`.

  Pure kernel: `[propext, Classical.choice, Quot.sound]`. 0 sorry, 0 custom axioms.
-/
import LeanSVM.Verify
import Percolator.Matcher

namespace Percolator.Verify.TypedMatcherSpecs

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable
  requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Verify.DoStep
open LeanSVM.Input
open LeanSVM.CPI
open LeanSVM.Math
open Percolator
open Percolator.Matcher

private theorem bind_storeU32_ok {α : Type} {p off : UInt64} {v : UInt32}
    {f : Unit → SolanaM α} {r : α} {s s' : SvmState}
    (h : (storeU32 p off v >>= f) s = .ok r s') :
    f () (s.writeU32 (p + off) v) = .ok r s' := by
  rw [bind_ok_iff] at h; rcases h with ⟨_, s1, hw, hk⟩; rw [storeU32_ok_iff] at hw; subst s1; exact hk

private theorem step1 (i : UInt64) (hi : i.toNat + 1 < 2 ^ 64) : (i + 1).toNat = i.toNat + 1 := by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt hi]

private theorem mulN (a : UInt64) (c : Nat) (hc : (UInt64.ofNat c).toNat = c)
    (h : a.toNat * c < 2 ^ 64) : (a * UInt64.ofNat c).toNat = a.toNat * c := by
  rw [UInt64.toNat_mul, hc, Nat.mod_eq_of_lt h]

private theorem addN (a b : UInt64) (n : Nat) (hb : b.toNat = n) (h : a.toNat + n < 2 ^ 64) :
    (a + b).toNat = a.toNat + n := by
  rw [u64_add_toNat_noWrap (by rw [hb]; exact h), hb]

private theorem nat272 : PropOff.size.toNat = 272 := by decide
private theorem nat34 : (PropOff.size >>> 3).toNat = 34 := by decide
private theorem natBps : BPS_DEN.toNat = 10000 := by decide
private theorem stack_lt_acc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide

private theorem signerNz (acc : AccountView) {b : Bool} {s : SvmState}
    (h : AccountView.isSigner acc s = .ok b s) (hb : b = true) :
    s.readU8 (acc + ABI.accIsSignerOffset) ≠ 0 := by
  unfold AccountView.isSigner at h
  rw [bind_ok_iff] at h; rcases h with ⟨v, _, hv, hp⟩
  rcases do_rawReadU8_ok hv with ⟨rfl, rfl⟩
  rcases (do_pure_ok_iff ..).mp hp with ⟨rfl, _⟩
  simpa [bne_iff_ne] using hb

private theorem writableNz (acc : AccountView) {b : Bool} {s : SvmState}
    (h : AccountView.isWritable acc s = .ok b s) (hb : b = true) :
    s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0 := by
  unfold AccountView.isWritable at h
  rw [bind_ok_iff] at h; rcases h with ⟨v, _, hv, hp⟩
  rcases do_rawReadU8_ok hv with ⟨rfl, rfl⟩
  rcases (do_pure_ok_iff ..).mp hp with ⟨rfl, _⟩
  simpa [bne_iff_ne] using hb

private theorem dataLenEq (acc : AccountView) {n : UInt64} {s : SvmState}
    (h : AccountView.dataLen acc s = .ok n s) : n = s.readU64 (acc + ABI.accDataLenOffset) := by
  unfold AccountView.dataLen at h; exact (do_rawReadU64_ok h).1

private theorem pkDecide {p1 p2 : Ptr} {b : Bool} {s : SvmState}
    (h : pubkeyEq p1 p2 s = .ok b s) (hb : b = true) : readPubkey s p1 = readPubkey s p2 :=
  of_decide_eq_true (by rw [← (do_pubkeyEq_ok h).1, hb])

private theorem effLe (raw maxMove : UInt64) :
    (if raw > maxMove then maxMove else raw).toNat ≤ maxMove.toNat := by
  by_cases h : maxMove < raw
  · simp only [h, ↓reduceIte]; exact Nat.le_refl _
  · simp only [h, ↓reduceIte]
    have : ¬ maxMove.toNat < raw.toNat := fun hlt => h ((UInt64.lt_iff_toNat_lt).mpr hlt)
    omega

private theorem fillLe (maxQty maxFill : UInt64) :
    (if maxQty < maxFill then maxQty else maxFill).toNat ≤ maxQty.toNat ∧
    (if maxQty < maxFill then maxQty else maxFill).toNat ≤ maxFill.toNat := by
  by_cases h : maxQty < maxFill
  · simp only [h, ↓reduceIte]
    exact ⟨Nat.le_refl _, Nat.le_of_lt ((UInt64.lt_iff_toNat_lt).mp h)⟩
  · simp only [h, ↓reduceIte]
    have : ¬ maxQty.toNat < maxFill.toNat := fun hlt => h ((UInt64.lt_iff_toNat_lt).mpr hlt)
    exact ⟨by omega, Nat.le_refl _⟩

private theorem spreadBuy (mark eff maxMove delta exec : Nat)
    (he : eff ≤ maxMove) (hd : delta = mark * eff / 10000) (hx : exec = mark + delta) :
    mark ≤ exec ∧ exec - mark ≤ mark * maxMove / 10000 := by
  have hdiv := Nat.div_le_div_right (c := 10000) (Nat.mul_le_mul_left mark he)
  omega

private theorem spreadSell (mark eff maxMove delta exec : Nat)
    (hm : 1 ≤ mark) (he : eff ≤ maxMove) (hd : delta = mark * eff / 10000)
    (hx : (delta < mark ∧ exec = mark - delta) ∨ (mark ≤ delta ∧ exec = 1)) :
    exec ≤ mark ∧ mark - exec ≤ mark * maxMove / 10000 := by
  have hdiv := Nat.div_le_div_right (c := 10000) (Nat.mul_le_mul_left mark he)
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩ <;> omega

/-! Memory frames: a write whose bytes sit inside `[base, base + len)` preserves the outside. -/

private theorem frameU8 (base : UInt64) (len : Nat) (s : SvmState) (a : UInt64) (v : UInt8)
    (hLo : base.toNat ≤ a.toNat) (hHi : a.toNat + 1 ≤ base.toNat + len) :
    memEqOutside (s.writeU8 a v).mem s.mem (inSpanNat base len) := by
  intro x hx; exact mem_writeU8_outside s a x v (by
    intro hin; apply hx; unfold inSpan at hin; unfold inSpanNat
    have h1 : (1 : UInt64).toNat = 1 := rfl; rw [h1] at hin; omega)

private theorem frameU32 (base : UInt64) (len : Nat) (s : SvmState) (a : UInt64) (v : UInt32)
    (hLo : base.toNat ≤ a.toNat) (hHi : a.toNat + 4 ≤ base.toNat + len) (hNW : a.toNat + 4 ≤ 2 ^ 64) :
    memEqOutside (s.writeU32 a v).mem s.mem (inSpanNat base len) := by
  intro x hx; exact mem_writeU32_outside s a x v hNW (by
    intro hin; apply hx; unfold inSpan at hin; unfold inSpanNat
    have h4 : (4 : UInt64).toNat = 4 := rfl; rw [h4] at hin; omega)

private theorem frameU64 (base : UInt64) (len : Nat) (s : SvmState) (a v : UInt64)
    (hLo : base.toNat ≤ a.toNat) (hHi : a.toNat + 8 ≤ base.toNat + len) (hNW : a.toNat + 8 ≤ 2 ^ 64) :
    memEqOutside (s.writeU64 a v).mem s.mem (inSpanNat base len) := by
  intro x hx; exact mem_writeU64_outside_span s a x v hNW (by
    intro hin; apply hx; unfold inSpan at hin; unfold inSpanNat
    have h8 : (8 : UInt64).toNat = 8 := rfl; rw [h8] at hin; omega)

private theorem framePk (base : UInt64) (len : Nat) (s : SvmState) (a : UInt64) (k : Pubkey)
    (hLo : base.toNat ≤ a.toNat) (hHi : a.toNat + 32 ≤ base.toNat + len) (hNW : a.toNat + 32 ≤ 2 ^ 64) :
    memEqOutside (writePubkey s a k).mem s.mem (inSpanNat base len) := by
  intro x hx; exact mem_writePubkey_outside_span s a x k hNW (by
    intro hin; apply hx; unfold inSpan at hin; unfold inSpanNat
    have h32 : (32 : UInt64).toNat = 32 := rfl; rw [h32] at hin; omega)

private theorem readU64_u64 (s : SvmState) (a b v : UInt64)
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64) (hd : spansDisjoint b 8 a 8) :
    (s.writeU64 b v).readU64 a = s.readU64 a :=
  readU64_writeU64_disjoint_span s b a v hb ha hd

private theorem readU64_u8 (s : SvmState) (a b : UInt64) (v : UInt8)
    (ha : a.toNat + 8 ≤ 2 ^ 64) (h : a.toNat + 8 ≤ b.toNat) :
    (s.writeU8 b v).readU64 a = s.readU64 a := by
  apply readU64_eq_of_mem_eq_outside ha (frameU8 b 1 s b v (Nat.le_refl _) (by omega))
  intro x hx hin; unfold inSpan at hx; unfold inSpanNat at hin
  have h8 : (8 : UInt64).toNat = 8 := rfl; rw [h8] at hx; omega

private theorem readU64_u32 (s : SvmState) (a b : UInt64) (v : UInt32)
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 4 ≤ 2 ^ 64) (h : b.toNat + 4 ≤ a.toNat) :
    (s.writeU32 b v).readU64 a = s.readU64 a := by
  apply readU64_eq_of_mem_eq_outside ha (frameU32 b 4 s b v (Nat.le_refl _) (by omega) hb)
  intro x hx hin; unfold inSpan at hx; unfold inSpanNat at hin
  have h8 : (8 : UInt64).toNat = 8 := rfl; rw [h8] at hx; omega

private theorem readU32_u32 (s : SvmState) (a b : UInt64) (v : UInt32)
    (ha : a.toNat + 4 ≤ 2 ^ 64) (hb : b.toNat + 4 ≤ 2 ^ 64) (hd : spansDisjoint b 4 a 4) :
    (s.writeU32 b v).readU32 a = s.readU32 a :=
  readU32_eq_of_mem_eq_outside ha (frameU32 b 4 s b v (Nat.le_refl _) (by omega) hb)
    (fun _ hx => not_inSpan_of_spansDisjoint hd hx)

private theorem readU32_u64 (s : SvmState) (a b v : UInt64)
    (ha : a.toNat + 4 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64) (h : a.toNat + 4 ≤ b.toNat) :
    (s.writeU64 b v).readU32 a = s.readU32 a := by
  apply readU32_eq_of_mem_eq_outside ha (frameU64 b 8 s b v (Nat.le_refl _) (by omega) hb)
  intro x hx hin; unfold inSpan at hx; unfold inSpanNat at hin
  have h4 : (4 : UInt64).toNat = 4 := rfl; rw [h4] at hx; omega

private theorem readU32_u8 (s : SvmState) (a b : UInt64) (v : UInt8)
    (ha : a.toNat + 4 ≤ 2 ^ 64) (h : a.toNat + 4 ≤ b.toNat) :
    (s.writeU8 b v).readU32 a = s.readU32 a := by
  apply readU32_eq_of_mem_eq_outside ha (frameU8 b 1 s b v (Nat.le_refl _) (by omega))
  intro x hx hin; unfold inSpan at hx; unfold inSpanNat at hin
  have h4 : (4 : UInt64).toNat = 4 := rfl; rw [h4] at hx; omega

private theorem readU32_pk (s : SvmState) (a b : UInt64) (k : Pubkey)
    (ha : a.toNat + 4 ≤ 2 ^ 64) (hb : b.toNat + 32 ≤ 2 ^ 64) (h : a.toNat + 4 ≤ b.toNat) :
    (writePubkey s b k).readU32 a = s.readU32 a := by
  apply readU32_eq_of_mem_eq_outside ha (framePk b 32 s b k (Nat.le_refl _) (by omega) hb)
  intro x hx hin; unfold inSpan at hx; unfold inSpanNat at hin
  have h4 : (4 : UInt64).toNat = 4 := rfl; rw [h4] at hx; omega

private theorem readPk_u64 (s : SvmState) (a b v : UInt64)
    (ha : a.toNat + 32 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64) (h : a.toNat + 32 ≤ b.toNat) :
    readPubkey (s.writeU64 b v) a = readPubkey s a := by
  apply readPubkey_eq_of_mem_eq_outside ha (frameU64 b 8 s b v (Nat.le_refl _) (by omega) hb)
  intro x hx hin; unfold inSpan at hx; unfold inSpanNat at hin
  have h32 : (32 : UInt64).toNat = 32 := rfl; rw [h32] at hx; omega

private theorem readPk_u8 (s : SvmState) (a b : UInt64) (v : UInt8)
    (ha : a.toNat + 32 ≤ 2 ^ 64) (h : a.toNat + 32 ≤ b.toNat) :
    readPubkey (s.writeU8 b v) a = readPubkey s a := by
  apply readPubkey_eq_of_mem_eq_outside ha (frameU8 b 1 s b v (Nat.le_refl _) (by omega))
  intro x hx hin; unfold inSpan at hx; unfold inSpanNat at hin
  have h32 : (32 : UInt64).toNat = 32 := rfl; rw [h32] at hx; omega

private theorem mulDiv_step (a b den q : UInt64) (s s' : SvmState)
    (hLo : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : mulDiv64 a b den s = .ok q s') :
    q.toNat = a.toNat * b.toNat / den.toNat ∧
    s.stackSp.toNat ≤ s'.stackSp.toNat + 8 ∧
    s'.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by
  have spec := mulDiv64_ok_spec a b den q s s' hLo h
  have h8 : (8 : UInt64).toNat = 8 := rfl
  refine ⟨spec.2.1, ?_, ?_, WritesWithin.mulDiv64_stack_frame a b den q s s' hLo hHi h⟩
  · rcases spec.2.2.1 with hsp | hsp
    · rw [hsp]; omega
    · have hsub : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 :=
        u64_sub_toNat_noWrap (by rw [h8]; exact hLo)
      rw [hsp, hsub]; omega
  · rcases spec.2.2.1 with hsp | hsp
    · rw [hsp]; exact hHi
    · have hsub : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 :=
        u64_sub_toNat_noWrap (by rw [h8]; exact hLo)
      rw [hsp, hsub]; omega

/-! Loops that do not write account data, and the allowlist copy footprint. -/

private theorem scan_pure (ix k i maxFill : UInt64) (buy sell : Notional) :
    PureM (scanBatchNotionals ix i k maxFill buy sell) := by
  intro s r s' h
  suffices ∀ n (i : UInt64) (buy sell : Notional) (s : SvmState) (r : Notional × Notional)
      (s' : SvmState), k.toNat - i.toNat = n →
      scanBatchNotionals ix i k maxFill buy sell s = .ok r s' → s' = s from
    this (k.toNat - i.toNat) i buy sell s r s' rfl h
  intro n; induction n with
  | zero =>
    intro i buy sell s r s' hn hok
    have hge : ¬ i < k := fun hlt => absurd (UInt64.lt_iff_toNat_lt.mp hlt) (by omega)
    rw [scanBatchNotionals.eq_def] at hok
    simp only [hge, ↓reduceDIte, Pure.pure, SolanaM.pure] at hok
    rcases (pure_ok_iff ..).mp hok with ⟨_, rfl⟩; rfl
  | succ n ih =>
    intro i buy sell s r s' hn hok
    have hlt : i < k := UInt64.lt_iff_toNat_lt.mpr (by omega)
    rw [scanBatchNotionals.eq_def] at hok
    simp only [hlt, ↓reduceDIte] at hok
    first | dsimp only at hok | skip
    svm_peel_all hok
    have hstep := step1 i (by have := k.toNat_lt; omega)
    rcases (do_ite_ok_iff _ _ _ _ _ _).mp hok with ⟨_, hok⟩ | ⟨_, hok⟩
    · exact ih (i + 1) _ _ s r s' (by rw [hstep]; omega) hok
    · exact ih (i + 1) _ _ s r s' (by rw [hstep]; omega) hok

private theorem check_pure (d : Ptr) (mid i count : UInt64) :
    PureM (checkMarketAllowedLoop d mid i count) := by
  intro s r s' h
  suffices ∀ n i s r s', count.toNat - i.toNat = n →
      checkMarketAllowedLoop d mid i count s = .ok r s' → s' = s from
    this (count.toNat - i.toNat) i s r s' rfl h
  intro n; induction n with
  | zero =>
    intro i s r s' hn hok
    have hge : ¬ i < count := fun hlt => absurd (UInt64.lt_iff_toNat_lt.mp hlt) (by omega)
    rw [checkMarketAllowedLoop.eq_def] at hok
    simp only [hge, ↓reduceDIte] at hok
    exact absurd hok (do_fail_ne_ok _ _ _ _)
  | succ n ih =>
    intro i s r s' hn hok
    have hlt : i < count := UInt64.lt_iff_toNat_lt.mpr (by omega)
    rw [checkMarketAllowedLoop.eq_def] at hok
    simp only [hlt, ↓reduceDIte] at hok
    svm_peel hok
    by_cases hv : s.readU64 (d + (PropOff.allowedMarkets + i * 8)) == mid
    · simp only [hv, ↓reduceIte] at hok
      rcases (pure_ok_iff ..).mp hok with ⟨_, rfl⟩; rfl
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hok
      exact ih (i + 1) s r s' (by
        have := count.toNat_lt; rw [step1 i (by omega)]; omega) hok

private theorem copyAllowed_ww (dst src count : UInt64)
    (hc : count.toNat ≤ 8) (hd : dst.toNat + count.toNat * 8 < 2 ^ 64) :
    WritesWithin (inSpanNat dst (count.toNat * 8)) (copyAllowedMarketsLoop dst src 0 count) := by
  suffices ∀ n (i : UInt64), count.toNat - i.toNat = n → i.toNat ≤ count.toNat →
      WritesWithin (inSpanNat (dst + i * 8) (n * 8)) (copyAllowedMarketsLoop dst src i count) by
    have h0 : (0 : UInt64) * 8 = 0 := by decide
    have spec := this count.toNat 0 (by simp) (Nat.zero_le _)
    simp only [h0, u64_add_0] at spec
    exact spec
  intro n; induction n with
  | zero =>
    intro i _ _ s _ s' hok x _
    have hge : ¬ i < count := fun hlt => absurd (UInt64.lt_iff_toNat_lt.mp hlt) (by omega)
    rw [copyAllowedMarketsLoop.eq_def] at hok
    simp only [hge, ↓reduceDIte, Pure.pure, SolanaM.pure] at hok
    rcases (pure_ok_iff ..).mp hok with ⟨_, rfl⟩; rfl
  | succ n ih =>
    intro i hn hi s _ s' hok x hx
    have hlt : i < count := UInt64.lt_iff_toNat_lt.mpr (by omega)
    rw [copyAllowedMarketsLoop.eq_def] at hok
    simp only [hlt, ↓reduceDIte] at hok
    svm_peel hok
    replace hok := bind_storeU64_ok hok
    have hstep := step1 i (by have := count.toNat_lt; omega)
    have hmul := mulN i 8 rfl (by omega)
    have hadd := addN dst (i * 8) (i.toNat * 8) hmul (by omega)
    have hmul' : ((i + 1) * 8).toNat = (i.toNat + 1) * 8 := by
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rw [UInt64.toNat_mul, hstep, h8]
      exact Nat.mod_eq_of_lt (by omega)
    have hnext := addN dst ((i + 1) * 8) ((i.toNat + 1) * 8) hmul' (by omega)
    have hWW := ih (i + 1) (by rw [hstep]; omega) (by rw [hstep]; omega)
    have hxR : ¬ inSpanNat (dst + (i + 1) * 8) (n * 8) x := by
      intro hy; apply hx; unfold inSpanNat at hy ⊢; rw [hnext] at hy; rw [hadd]; omega
    have hEq := hWW (s.writeU64 (dst + i * 8) (s.readU64 (src + i * 8))) () s' hok x hxR
    rw [hEq]
    apply mem_writeU64_outside_span _ _ _ _ (by rw [hadd]; omega)
    intro hin; apply hx; unfold inSpan at hin; unfold inSpanNat; rw [hadd]
    have h8 : (8 : UInt64).toNat = 8 := rfl; rw [h8] at hin; omega

/-! Update / init paint. -/

private def reparam (s : SvmState) (d : Ptr) (paused : UInt8) (half impact maxF : UInt64) : SvmState :=
  (((s.writeU8 (d + PropOff.paused) paused).writeU64 (d + PropOff.halfSpreadBps) half).writeU64
    (d + PropOff.impactBps) impact).writeU64 (d + PropOff.maxFillQty) maxF

private theorem reparam_spec (s : SvmState) (d : Ptr) (paused : UInt8) (half impact maxF : UInt64)
    (hD : d.toNat + 272 ≤ 2 ^ 64) :
    memEqOutside (reparam s d paused half impact maxF).mem s.mem (inSpanNat (d + 176) 25) ∧
    (reparam s d paused half impact maxF).readU64 (d + PropOff.halfSpreadBps) = half ∧
    (reparam s d paused half impact maxF).readU64 (d + PropOff.impactBps) = impact ∧
    (reparam s d paused half impact maxF).readU64 (d + PropOff.maxFillQty) = maxF := by
  have a176 := addN d PropOff.halfSpreadBps 176 rfl (by omega)
  have a184 := addN d PropOff.impactBps 184 rfl (by omega)
  have a192 := addN d PropOff.maxFillQty 192 rfl (by omega)
  have a200 := addN d PropOff.paused 200 rfl (by omega)
  have aBase := addN d 176 176 rfl (by omega)
  unfold reparam
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h1 : (1 : UInt64).toNat = 1 := rfl
    rw [mem_writeU64_outside_span _ (d + PropOff.maxFillQty) x maxF (by rw [a192]; omega) (by
      intro hin; unfold inSpan at hin; rw [h8] at hin; rw [a192] at hin
      apply hx; unfold inSpanNat; rw [aBase]; omega)]
    rw [mem_writeU64_outside_span _ (d + PropOff.impactBps) x impact (by rw [a184]; omega) (by
      intro hin; unfold inSpan at hin; rw [h8] at hin; rw [a184] at hin
      apply hx; unfold inSpanNat; rw [aBase]; omega)]
    rw [mem_writeU64_outside_span _ (d + PropOff.halfSpreadBps) x half (by rw [a176]; omega) (by
      intro hin; unfold inSpan at hin; rw [h8] at hin; rw [a176] at hin
      apply hx; unfold inSpanNat; rw [aBase]; omega)]
    rw [mem_writeU8_outside _ (d + PropOff.paused) x paused (by
      intro hin; unfold inSpan at hin; rw [h1] at hin; rw [a200] at hin
      apply hx; unfold inSpanNat; rw [aBase]; omega)]
  · have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [readU64_u64 _ (d + PropOff.halfSpreadBps) (d + PropOff.maxFillQty) maxF
        (by rw [a176]; omega) (by rw [a192]; omega)
        (Or.inr (by rw [a176, a192, h8]; omega)),
      readU64_u64 _ (d + PropOff.halfSpreadBps) (d + PropOff.impactBps) impact
        (by rw [a176]; omega) (by rw [a184]; omega)
        (Or.inr (by rw [a176, a184, h8]; omega)),
      readU64_writeU64_same']
  · have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [readU64_u64 _ (d + PropOff.impactBps) (d + PropOff.maxFillQty) maxF
        (by rw [a184]; omega) (by rw [a192]; omega)
        (Or.inr (by rw [a184, a192, h8]; omega)),
      readU64_writeU64_same']
  · exact readU64_writeU64_same' _ (d + PropOff.maxFillQty) maxF

private def painted (s : SvmState) (d : Ptr) (k : Pubkey) (half impact maxF : UInt64)
    (paused cnt : UInt8) : SvmState :=
  (writePubkey ((s.writeU32 (d + PropOff.magic) MAGIC_MRET).writeU32 (d + PropOff.status) 0)
      (d + PropOff.owner) k).writeU64 (d + PropOff.halfSpreadBps) half
    |>.writeU64 (d + PropOff.impactBps) impact
    |>.writeU64 (d + PropOff.maxFillQty) maxF
    |>.writeU8 (d + PropOff.paused) paused
    |>.writeU8 (d + PropOff.allowedCount) cnt

private theorem painted_out (s : SvmState) (d : Ptr) (k : Pubkey) (half impact maxF : UInt64)
    (paused cnt : UInt8) (hD : d.toNat + 272 ≤ 2 ^ 64) :
    memEqOutside (painted s d k half impact maxF paused cnt).mem s.mem (inSpanNat d 272) := by
  have a0 := addN d PropOff.magic 0 rfl (by omega)
  have a4 := addN d PropOff.status 4 rfl (by omega)
  have a144 := addN d PropOff.owner 144 rfl (by omega)
  have a176 := addN d PropOff.halfSpreadBps 176 rfl (by omega)
  have a184 := addN d PropOff.impactBps 184 rfl (by omega)
  have a192 := addN d PropOff.maxFillQty 192 rfl (by omega)
  have a200 := addN d PropOff.paused 200 rfl (by omega)
  have a201 := addN d PropOff.allowedCount 201 rfl (by omega)
  unfold painted
  intro x hx
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  rw [mem_writeU8_outside _ (d + PropOff.allowedCount) x cnt (by
    intro hin; unfold inSpan at hin; rw [h1] at hin; rw [a201] at hin
    apply hx; unfold inSpanNat; omega)]
  rw [mem_writeU8_outside _ (d + PropOff.paused) x paused (by
    intro hin; unfold inSpan at hin; rw [h1] at hin; rw [a200] at hin
    apply hx; unfold inSpanNat; omega)]
  rw [mem_writeU64_outside_span _ (d + PropOff.maxFillQty) x maxF (by rw [a192]; omega) (by
    intro hin; unfold inSpan at hin; rw [h8] at hin; rw [a192] at hin
    apply hx; unfold inSpanNat; omega)]
  rw [mem_writeU64_outside_span _ (d + PropOff.impactBps) x impact (by rw [a184]; omega) (by
    intro hin; unfold inSpan at hin; rw [h8] at hin; rw [a184] at hin
    apply hx; unfold inSpanNat; omega)]
  rw [mem_writeU64_outside_span _ (d + PropOff.halfSpreadBps) x half (by rw [a176]; omega) (by
    intro hin; unfold inSpan at hin; rw [h8] at hin; rw [a176] at hin
    apply hx; unfold inSpanNat; omega)]
  rw [mem_writePubkey_outside_span _ (d + PropOff.owner) x k (by rw [a144]; omega) (by
    intro hin; unfold inSpan at hin; rw [h32] at hin; rw [a144] at hin
    apply hx; unfold inSpanNat; omega)]
  rw [mem_writeU32_outside _ (d + PropOff.status) x 0 (by rw [a4]; omega) (by
    intro hin; unfold inSpan at hin; rw [h4] at hin; rw [a4] at hin
    apply hx; unfold inSpanNat; omega)]
  rw [mem_writeU32_outside _ (d + PropOff.magic) x MAGIC_MRET (by rw [a0]; omega) (by
    intro hin; unfold inSpan at hin; rw [h4] at hin; rw [a0] at hin
    apply hx; unfold inSpanNat; omega)]

private theorem painted_magic (s : SvmState) (d : Ptr) (k : Pubkey) (half impact maxF : UInt64)
    (paused cnt : UInt8) (hD : d.toNat + 272 ≤ 2 ^ 64) :
    (painted s d k half impact maxF paused cnt).readU32 (d + PropOff.magic) = MAGIC_MRET := by
  have a0 := addN d PropOff.magic 0 rfl (by omega)
  have a4 := addN d PropOff.status 4 rfl (by omega)
  have a144 := addN d PropOff.owner 144 rfl (by omega)
  have a176 := addN d PropOff.halfSpreadBps 176 rfl (by omega)
  have a184 := addN d PropOff.impactBps 184 rfl (by omega)
  have a192 := addN d PropOff.maxFillQty 192 rfl (by omega)
  have a200 := addN d PropOff.paused 200 rfl (by omega)
  have a201 := addN d PropOff.allowedCount 201 rfl (by omega)
  unfold painted
  rw [readU32_u8 _ (d + PropOff.magic) (d + PropOff.allowedCount) _ (by rw [a0]; omega) (by rw [a201, a0]; omega),
      readU32_u8 _ (d + PropOff.magic) (d + PropOff.paused) _ (by rw [a0]; omega) (by rw [a200, a0]; omega),
      readU32_u64 _ (d + PropOff.magic) (d + PropOff.maxFillQty) _ (by rw [a0]; omega) (by rw [a192]; omega)
        (by rw [a192, a0]; omega),
      readU32_u64 _ (d + PropOff.magic) (d + PropOff.impactBps) _ (by rw [a0]; omega) (by rw [a184]; omega)
        (by rw [a184, a0]; omega),
      readU32_u64 _ (d + PropOff.magic) (d + PropOff.halfSpreadBps) _ (by rw [a0]; omega) (by rw [a176]; omega)
        (by rw [a176, a0]; omega),
      readU32_pk _ (d + PropOff.magic) (d + PropOff.owner) _ (by rw [a0]; omega) (by rw [a144]; omega)
        (by rw [a144, a0]; omega),
      readU32_u32 _ (d + PropOff.magic) (d + PropOff.status) _ (by rw [a0]; omega) (by rw [a4]; omega)
        (Or.inr (by have h4 : (4 : UInt64).toNat = 4 := rfl; rw [a0, a4, h4]; omega)),
      readU32_writeU32_same]

private theorem painted_owner (s : SvmState) (d : Ptr) (k : Pubkey) (half impact maxF : UInt64)
    (paused cnt : UInt8) (hD : d.toNat + 272 ≤ 2 ^ 64) :
    readPubkey (painted s d k half impact maxF paused cnt) (d + PropOff.owner) = k := by
  have a144 := addN d PropOff.owner 144 rfl (by omega)
  have a176 := addN d PropOff.halfSpreadBps 176 rfl (by omega)
  have a184 := addN d PropOff.impactBps 184 rfl (by omega)
  have a192 := addN d PropOff.maxFillQty 192 rfl (by omega)
  have a200 := addN d PropOff.paused 200 rfl (by omega)
  have a201 := addN d PropOff.allowedCount 201 rfl (by omega)
  unfold painted
  rw [readPk_u8 _ (d + PropOff.owner) (d + PropOff.allowedCount) _ (by rw [a144]; omega)
        (by rw [a201, a144]; omega),
      readPk_u8 _ (d + PropOff.owner) (d + PropOff.paused) _ (by rw [a144]; omega)
        (by rw [a200, a144]; omega),
      readPk_u64 _ (d + PropOff.owner) (d + PropOff.maxFillQty) _ (by rw [a144]; omega)
        (by rw [a192]; omega) (by rw [a192, a144]; omega),
      readPk_u64 _ (d + PropOff.owner) (d + PropOff.impactBps) _ (by rw [a144]; omega)
        (by rw [a184]; omega) (by rw [a184, a144]; omega),
      readPk_u64 _ (d + PropOff.owner) (d + PropOff.halfSpreadBps) _ (by rw [a144]; omega)
        (by rw [a176]; omega) (by rw [a176, a144]; omega),
      readPubkey_writePubkey_same _ _ _ (by rw [a144]; omega)]

private theorem painted_u64 (s : SvmState) (d : Ptr) (k : Pubkey) (half impact maxF : UInt64)
    (paused cnt : UInt8) (hD : d.toNat + 272 ≤ 2 ^ 64) :
    (painted s d k half impact maxF paused cnt).readU64 (d + PropOff.halfSpreadBps) = half ∧
    (painted s d k half impact maxF paused cnt).readU64 (d + PropOff.impactBps) = impact ∧
    (painted s d k half impact maxF paused cnt).readU64 (d + PropOff.maxFillQty) = maxF := by
  have a176 := addN d PropOff.halfSpreadBps 176 rfl (by omega)
  have a184 := addN d PropOff.impactBps 184 rfl (by omega)
  have a192 := addN d PropOff.maxFillQty 192 rfl (by omega)
  have a200 := addN d PropOff.paused 200 rfl (by omega)
  have a201 := addN d PropOff.allowedCount 201 rfl (by omega)
  unfold painted
  refine ⟨?_, ?_, ?_⟩
  · rw [readU64_u8 _ _ (d + PropOff.allowedCount) _ (by rw [a176]; omega) (by rw [a201, a176]; omega),
        readU64_u8 _ _ (d + PropOff.paused) _ (by rw [a176]; omega) (by rw [a200, a176]; omega),
        readU64_u64 _ _ (d + PropOff.maxFillQty) _ (by rw [a176]; omega) (by rw [a192]; omega)
          (Or.inr (by have h8 : (8 : UInt64).toNat = 8 := rfl; rw [a176, a192, h8]; omega)),
        readU64_u64 _ _ (d + PropOff.impactBps) _ (by rw [a176]; omega) (by rw [a184]; omega)
          (Or.inr (by have h8 : (8 : UInt64).toNat = 8 := rfl; rw [a176, a184, h8]; omega)),
        readU64_writeU64_same']
  · rw [readU64_u8 _ _ (d + PropOff.allowedCount) _ (by rw [a184]; omega) (by rw [a201, a184]; omega),
        readU64_u8 _ _ (d + PropOff.paused) _ (by rw [a184]; omega) (by rw [a200, a184]; omega),
        readU64_u64 _ _ (d + PropOff.maxFillQty) _ (by rw [a184]; omega) (by rw [a192]; omega)
          (Or.inr (by have h8 : (8 : UInt64).toNat = 8 := rfl; rw [a184, a192, h8]; omega)),
        readU64_writeU64_same']
  · rw [readU64_u8 _ _ (d + PropOff.allowedCount) _ (by rw [a192]; omega) (by rw [a201, a192]; omega),
        readU64_u8 _ _ (d + PropOff.paused) _ (by rw [a192]; omega) (by rw [a200, a192]; omega),
        readU64_writeU64_same']

/-- Quote-leg predicate. `buying` pays the ask (`exec ≥ mark`); selling pays the bid (`exec ≤ mark`).
    Distance from `mark` is at most `mark * maxMove / 10000`. The handler caps `effBps` by the
    offer `maxMove` and does not read `limitPrice`. -/
def legBuying (mode side : UInt8) : Bool :=
  (mode != 1 && side != 0) || (mode == 1 && side == 0)

/-- `offerIsBuying` is the runtime form of `legBuying`. -/
private theorem offerIsBuying_leg (mode side : UInt8) :
    offerIsBuying mode side = legBuying mode side := by
  unfold offerIsBuying legBuying
  have hn1 : (mode != 1) = !(mode == 1) := rfl
  have hn0 : (side != 0) = !(side == 0) := rfl
  rw [hn1, hn0]
  cases h1 : (mode == 1) <;> cases h0 : (side == 0) <;> simp_all

def QuoteLeg (s0 s' : SvmState) (d ix j : UInt64) : Prop :=
  let o := (ix + 32) + j * 48
  let mode := s0.readU8 o
  let side := s0.readU8 (o + 1)
  let maxQty := s0.readU64 (o + 16)
  let mark := s0.readU64 (o + 32)
  let maxMove := s0.readU64 (o + 40)
  let maxFill := s0.readU64 (d + PropOff.maxFillQty)
  let fill := if maxQty < maxFill then maxQty else maxFill
  let exec := s'.readU64 (d + (PropOff.quotesBase + j * 16))
  (mode = 0 ∨ mode = 1 ∨ mode = 4) ∧
  0 < maxQty.toNat ∧ 0 < mark.toNat ∧
  s'.readU64 (d + ((PropOff.quotesBase + j * 16) + 8)) = fill ∧
  fill.toNat ≤ maxQty.toNat ∧ fill.toNat ≤ maxFill.toNat ∧
  ((legBuying mode side = true ∧ mark.toNat ≤ exec.toNat ∧
      exec.toNat - mark.toNat ≤ mark.toNat * maxMove.toNat / 10000) ∨
   (legBuying mode side = false ∧ exec.toNat ≤ mark.toNat ∧
      mark.toNat - exec.toNat ≤ mark.toNat * maxMove.toNat / 10000))

/-- Bytes of an offer sitting in `ix` are outside the quote prefix and the stack. -/
private theorem notInPrefix (d ix ixLen : UInt64) (iLen : Nat)
    (hD : d.toNat + 272 ≤ 2 ^ 64) (hDisj : spansDisjoint d PropOff.size ix ixLen)
    (hi : iLen ≤ 128) (a : UInt64) (n : Nat) (hA : ACC_MEM_LO.toNat ≤ a.toNat)
    (ha : ix.toNat ≤ a.toNat) (hb : a.toNat + n ≤ ix.toNat + ixLen.toNat)
    (x : UInt64) (hx : inSpanNat a n x) :
    ¬ (inSpanNat (d + 16) iLen x ∨ x.toNat < STACK_MEM_HI.toNat) := by
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have hD16 : (d + 16).toNat = d.toNat + 16 := u64_add_toNat_noWrap (by rw [h16]; omega)
  unfold inSpanNat at hx
  intro hor
  rcases hor with hq | hs
  · unfold inSpanNat at hq; rw [hD16] at hq
    rcases hDisj with hd | hd
    · rw [nat272] at hd; omega
    · omega
  · have := stack_lt_acc; omega

private theorem wordIx (s s0 : SvmState) (d ix ixLen a : UInt64) (iLen : Nat)
    (hMem : memEqOutside s.mem s0.mem
      (fun x => inSpanNat (d + 16) iLen x ∨ x.toNat < STACK_MEM_HI.toNat))
    (hD : d.toNat + 272 ≤ 2 ^ 64) (hDisj : spansDisjoint d PropOff.size ix ixLen)
    (hA : ACC_MEM_LO.toNat ≤ a.toNat) (hi : iLen ≤ 128)
    (ha : ix.toNat ≤ a.toNat) (hb : a.toNat + 8 ≤ ix.toNat + ixLen.toNat)
    (hNW : a.toNat + 8 ≤ 2 ^ 64) : s.readU64 a = s0.readU64 a := by
  apply readU64_eq_of_mem_eq_outside hNW hMem
  intro x hx hW
  have h8 : (8 : UInt64).toNat = 8 := rfl
  unfold inSpan at hx; rw [h8] at hx
  exact notInPrefix d ix ixLen iLen hD hDisj hi a 8 hA ha hb x hx hW

private theorem byteIx (s s0 : SvmState) (d ix ixLen a : UInt64) (iLen : Nat)
    (hMem : memEqOutside s.mem s0.mem
      (fun x => inSpanNat (d + 16) iLen x ∨ x.toNat < STACK_MEM_HI.toNat))
    (hD : d.toNat + 272 ≤ 2 ^ 64) (hDisj : spansDisjoint d PropOff.size ix ixLen)
    (hA : ACC_MEM_LO.toNat ≤ a.toNat) (hi : iLen ≤ 128)
    (ha : ix.toNat ≤ a.toNat) (hb : a.toNat < ix.toNat + ixLen.toNat) :
    s.readU8 a = s0.readU8 a := by
  apply readU8_eq_of_mem_eq_outside hMem
  intro hW
  exact notInPrefix d ix ixLen iLen hD hDisj hi a 1 hA ha
    (by omega) a (by unfold inSpanNat; omega) hW

private theorem wordCfg (s s0 : SvmState) (d a : UInt64) (iLen : Nat)
    (hMem : memEqOutside s.mem s0.mem
      (fun x => inSpanNat (d + 16) iLen x ∨ x.toNat < STACK_MEM_HI.toNat))
    (hD : d.toNat + 272 ≤ 2 ^ 64) (hAcc : ACC_MEM_LO.toNat ≤ d.toNat) (hi : iLen ≤ 128)
    (ha : d.toNat + 144 ≤ a.toNat) (hNW : a.toNat + 8 ≤ 2 ^ 64) :
    s.readU64 a = s0.readU64 a := by
  apply readU64_eq_of_mem_eq_outside hNW hMem
  intro x hx hW
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hD16 : (d + 16).toNat = d.toNat + 16 := u64_add_toNat_noWrap (by rw [h16]; omega)
  unfold inSpan at hx; rw [h8] at hx
  rcases hW with hq | hs
  · unfold inSpanNat at hq; rw [hD16] at hq; omega
  · have := stack_lt_acc; omega

/-- Offer words and `maxFillQty` at the start of a leg agree with the pre-state. -/
private theorem reads_at_iter (s s0 : SvmState) (d ix ixLen i : UInt64)
    (hD : d.toNat + 272 ≤ 2 ^ 64) (hIxW : ix.toNat + ixLen.toNat ≤ 2 ^ 64)
    (hLenI : 32 + (i.toNat + 1) * 48 ≤ ixLen.toNat)
    (hDisj : spansDisjoint d PropOff.size ix ixLen)
    (hAcc : ACC_MEM_LO.toNat ≤ d.toNat) (hIxA : ACC_MEM_LO.toNat ≤ ix.toNat)
    (hi : i.toNat ≤ 7)
    (hMem : memEqOutside s.mem s0.mem
      (fun x => inSpanNat (d + 16) (i.toNat * 16) x ∨ x.toNat < STACK_MEM_HI.toNat)) :
    let o := (ix + 32) + i * 48
    s.readU8 o = s0.readU8 o ∧
    s.readU8 (o + 1) = s0.readU8 (o + 1) ∧
    s.readU64 (o + 16) = s0.readU64 (o + 16) ∧
    s.readU64 (o + 32) = s0.readU64 (o + 32) ∧
    s.readU64 (o + 40) = s0.readU64 (o + 40) ∧
    s.readU64 (d + PropOff.maxFillQty) = s0.readU64 (d + PropOff.maxFillQty) := by
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h48 : (48 : UInt64).toNat = 48 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hm : (i * 48).toNat = i.toNat * 48 := by
    rw [UInt64.toNat_mul, h48, Nat.mod_eq_of_lt (by omega)]
  have h32a : (ix + 32).toNat = ix.toNat + 32 := u64_add_toNat_noWrap (by rw [h32]; omega)
  have hO : ((ix + 32) + i * 48).toNat = ix.toNat + 32 + i.toNat * 48 := by
    rw [u64_add_toNat_noWrap (by rw [h32a, hm]; omega), h32a, hm]
  have hFit : ((ix + 32) + i * 48).toNat + 48 ≤ 2 ^ 64 :=
    Nat.le_trans (by rw [hO]; omega) hIxW
  have hO1 : (((ix + 32) + i * 48) + 1).toNat = ((ix + 32) + i * 48).toNat + 1 :=
    u64_add_toNat_noWrap (by rw [hO, h1]; omega)
  have hO16 : (((ix + 32) + i * 48) + 16).toNat = ((ix + 32) + i * 48).toNat + 16 :=
    u64_add_toNat_noWrap (by rw [hO, h16]; omega)
  have hO32 : (((ix + 32) + i * 48) + 32).toNat = ((ix + 32) + i * 48).toNat + 32 :=
    u64_add_toNat_noWrap (by rw [hO, h32]; omega)
  have hO40 : (((ix + 32) + i * 48) + 40).toNat = ((ix + 32) + i * 48).toNat + 40 :=
    u64_add_toNat_noWrap (by rw [hO, h40]; omega)
  have hMF : (d + PropOff.maxFillQty).toNat = d.toNat + 192 := by
    have : PropOff.maxFillQty.toNat = 192 := rfl
    rw [u64_add_toNat_noWrap (by rw [this]; omega), this]
  have hP : i.toNat * 16 ≤ 128 := by omega
  have hAccO : ACC_MEM_LO.toNat ≤ ((ix + 32) + i * 48).toNat := by rw [hO]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact byteIx s s0 d ix ixLen _ _ hMem hD hDisj hAccO hP (by rw [hO]; omega)
      (by rw [hO]; omega)
  · exact byteIx s s0 d ix ixLen _ _ hMem hD hDisj (by rw [hO1, hO]; omega) hP
      (by rw [hO1, hO]; omega) (by rw [hO1, hO]; omega)
  · exact wordIx s s0 d ix ixLen _ _ hMem hD hDisj (by rw [hO16, hO]; omega) hP
      (by rw [hO16, hO]; omega) (by rw [hO16, hO]; omega) (by rw [hO16]; omega)
  · exact wordIx s s0 d ix ixLen _ _ hMem hD hDisj (by rw [hO32, hO]; omega) hP
      (by rw [hO32, hO]; omega) (by rw [hO32, hO]; omega) (by rw [hO32]; omega)
  · exact wordIx s s0 d ix ixLen _ _ hMem hD hDisj (by rw [hO40, hO]; omega) hP
      (by rw [hO40, hO]; omega) (by rw [hO40, hO]; omega) (by rw [hO40]; omega)
  · exact wordCfg s s0 d _ _ hMem hD hAcc hP (by rw [hMF]; omega) (by rw [hMF]; omega)

private theorem quote_step (d ix effLong effShort maxFill nAl k : UInt64)
    (s0 s s2 : SvmState) (i : UInt64) (n : Nat)
    (exec : UInt64) (sR : SvmState)
    (hD : d.toNat + 272 ≤ 2 ^ 64) (hAcc : ACC_MEM_LO.toNat ≤ d.toNat) (hk : k.toNat ≤ 8)
    (hn : k.toNat - i.toNat = n + 1) (hi : i.toNat ≤ k.toNat)
    (hSt : 16 * n ≤ s2.stackSp.toNat) (hHi : s2.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hFr : memEqOutside s2.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hMem : memEqOutside s.mem s0.mem
      (fun x => inSpanNat (d + 16) (i.toNat * 16) x ∨ x.toNat < STACK_MEM_HI.toNat))
    (hFillEq :
      (if s.readU64 (((ix + 32) + i * 48) + 16) < maxFill
        then s.readU64 (((ix + 32) + i * 48) + 16) else maxFill) =
      (if s0.readU64 (((ix + 32) + i * 48) + 16) < s0.readU64 (d + PropOff.maxFillQty)
        then s0.readU64 (((ix + 32) + i * 48) + 16) else s0.readU64 (d + PropOff.maxFillQty)))
    (hModes : s0.readU8 ((ix + 32) + i * 48) = 0 ∨ s0.readU8 ((ix + 32) + i * 48) = 1 ∨
      s0.readU8 ((ix + 32) + i * 48) = 4)
    (hQty : 0 < (s0.readU64 (((ix + 32) + i * 48) + 16)).toNat)
    (hMark : 0 < (s0.readU64 (((ix + 32) + i * 48) + 32)).toNat)
    (hSpread :
      let o := (ix + 32) + i * 48
      let mode := s0.readU8 o; let side := s0.readU8 (o + 1)
      let mark := s0.readU64 (o + 32); let maxMove := s0.readU64 (o + 40)
      (legBuying mode side = true ∧ mark.toNat ≤ exec.toNat ∧
          exec.toNat - mark.toNat ≤ mark.toNat * maxMove.toNat / 10000) ∨
      (legBuying mode side = false ∧ exec.toNat ≤ mark.toNat ∧
          mark.toNat - exec.toNat ≤ mark.toNat * maxMove.toNat / 10000))
    (hok :
      (storeU64 d (PropOff.quotesBase + i * 16) exec >>= fun _ =>
        storeU64 d ((PropOff.quotesBase + i * 16) + 8)
          (if s.readU64 (((ix + 32) + i * 48) + 16) < maxFill
            then s.readU64 (((ix + 32) + i * 48) + 16) else maxFill) >>= fun _ =>
          quoteBatchOffersLoop d ix effLong effShort maxFill nAl (i + 1) k) s2 = .ok () sR)
    (ih : ∀ (i' : UInt64) (st stR : SvmState),
      k.toNat - i'.toNat = n → i'.toNat ≤ k.toNat →
      16 * n ≤ st.stackSp.toNat → st.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      memEqOutside st.mem s0.mem
        (fun x => inSpanNat (d + 16) (i'.toNat * 16) x ∨ x.toNat < STACK_MEM_HI.toNat) →
      quoteBatchOffersLoop d ix effLong effShort maxFill nAl i' k st = .ok () stR →
      memEqOutside stR.mem st.mem
        (fun x => inSpanNat (d + (16 + i' * 16)) (n * 16) x ∨ x.toNat < STACK_MEM_HI.toNat) ∧
      ∀ j : UInt64, i' ≤ j → j < k → QuoteLeg s0 stR d ix j) :
    memEqOutside sR.mem s.mem
      (fun x => inSpanNat (d + (16 + i * 16)) ((n + 1) * 16) x ∨ x.toNat < STACK_MEM_HI.toNat) ∧
    ∀ j : UInt64, i ≤ j → j < k → QuoteLeg s0 sR d ix j := by
  replace hok := bind_storeU64_ok hok
  replace hok := bind_storeU64_ok hok
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hi7 : i.toNat ≤ 7 := by omega
  have hmul : (i * 16).toNat = i.toNat * 16 := by
    rw [UInt64.toNat_mul, h16, Nat.mod_eq_of_lt (by omega)]
  have hstep := step1 i (by have := k.toNat_lt; omega)
  have hmul1 : ((i + 1) * 16).toNat = (i.toNat + 1) * 16 := by
    rw [UInt64.toNat_mul, hstep, h16]; exact Nat.mod_eq_of_lt (by omega)
  have hQB : PropOff.quotesBase.toNat = 16 := rfl
  have hOff : (PropOff.quotesBase + i * 16).toNat = 16 + i.toNat * 16 := by
    rw [u64_add_toNat_noWrap (by rw [hQB, hmul]; omega), hQB, hmul]
  have hExecA : (d + (PropOff.quotesBase + i * 16)).toNat = d.toNat + 16 + i.toNat * 16 := by
    rw [u64_add_toNat_noWrap (by rw [hOff]; omega), hOff]; omega
  have hOff8 : ((PropOff.quotesBase + i * 16) + 8).toNat = 16 + i.toNat * 16 + 8 := by
    rw [u64_add_toNat_noWrap (by rw [hOff, h8]; omega), hOff, h8]
  have hFillA : (d + ((PropOff.quotesBase + i * 16) + 8)).toNat =
      d.toNat + 16 + i.toNat * 16 + 8 := by
    rw [u64_add_toNat_noWrap (by rw [hOff8]; omega), hOff8]; omega
  have hD16 : (d + 16).toNat = d.toNat + 16 := u64_add_toNat_noWrap (by rw [h16]; omega)
  have h16i : (16 + i * 16).toNat = 16 + i.toNat * 16 := by
    rw [u64_add_toNat_noWrap (by rw [h16, hmul]; omega), h16, hmul]
  have hBase : (d + (16 + i * 16)).toNat = d.toNat + 16 + i.toNat * 16 := by
    rw [u64_add_toNat_noWrap (by rw [h16i]; omega), h16i]; omega
  have h16s : (16 + (i + 1) * 16).toNat = 16 + (i.toNat + 1) * 16 := by
    rw [u64_add_toNat_noWrap (by rw [h16, hmul1]; omega), h16, hmul1]
  have hNext : (d + (16 + (i + 1) * 16)).toNat = d.toNat + 16 + (i.toNat + 1) * 16 := by
    rw [u64_add_toNat_noWrap (by rw [h16s]; omega), h16s]; omega
  let fill :=
    if s.readU64 (((ix + 32) + i * 48) + 16) < maxFill
    then s.readU64 (((ix + 32) + i * 48) + 16) else maxFill
  let qE := d + (PropOff.quotesBase + i * 16)
  let qF := d + ((PropOff.quotesBase + i * 16) + 8)
  let s3 := (s2.writeU64 qE exec).writeU64 qF fill
  have hS3s : memEqOutside s3.mem s.mem
      (fun x => inSpanNat (d + (16 + i * 16)) ((n + 1) * 16) x ∨
        x.toNat < STACK_MEM_HI.toNat) := by
    intro x hx
    have hN1 : ¬ inSpan qF 8 x := by
      intro hin; apply hx; left
      unfold inSpan at hin; unfold inSpanNat; rw [h8] at hin; rw [hFillA] at hin; rw [hBase]; omega
    have hN2 : ¬ inSpan qE 8 x := by
      intro hin; apply hx; left
      unfold inSpan at hin; unfold inSpanNat; rw [h8] at hin; rw [hExecA] at hin; rw [hBase]; omega
    rw [mem_writeU64_outside_span _ qF x fill (by rw [hFillA]; omega) hN1,
        mem_writeU64_outside_span _ qE x exec (by rw [hExecA]; omega) hN2]
    exact hFr x (fun hst => hx (Or.inr hst))
  have hS30 : memEqOutside s3.mem s0.mem
      (fun x => inSpanNat (d + 16) ((i.toNat + 1) * 16) x ∨ x.toNat < STACK_MEM_HI.toNat) := by
    intro x hx
    have hN1 : ¬ inSpan qF 8 x := by
      intro hin; apply hx; left
      unfold inSpan at hin; unfold inSpanNat; rw [h8] at hin; rw [hFillA] at hin; rw [hD16]; omega
    have hN2 : ¬ inSpan qE 8 x := by
      intro hin; apply hx; left
      unfold inSpan at hin; unfold inSpanNat; rw [h8] at hin; rw [hExecA] at hin; rw [hD16]; omega
    rw [mem_writeU64_outside_span _ qF x fill (by rw [hFillA]; omega) hN1,
        mem_writeU64_outside_span _ qE x exec (by rw [hExecA]; omega) hN2]
    have hOld : ¬ (inSpanNat (d + 16) (i.toNat * 16) x ∨ x.toNat < STACK_MEM_HI.toNat) := by
      intro hor; apply hx
      rcases hor with h | h
      · left; unfold inSpanNat at h ⊢; rw [hD16] at h ⊢; omega
      · exact Or.inr h
    rw [hFr x (fun hst => hOld (Or.inr hst)), hMem x hOld]
  have hS30' : memEqOutside s3.mem s0.mem
      (fun x => inSpanNat (d + 16) ((i + 1).toNat * 16) x ∨ x.toNat < STACK_MEM_HI.toNat) := by
    rw [hstep]; exact hS30
  have hRec := ih (i + 1) s3 sR (by rw [hstep]; omega) (by rw [hstep]; omega)
    (by simp only [s3, writeU64_stackSp]; exact hSt)
    (by simp only [s3, writeU64_stackSp]; exact hHi) hS30' hok
  have hSub : ∀ x, (inSpanNat (d + (16 + (i + 1) * 16)) (n * 16) x ∨
      x.toNat < STACK_MEM_HI.toNat) →
      (inSpanNat (d + (16 + i * 16)) ((n + 1) * 16) x ∨ x.toNat < STACK_MEM_HI.toNat) := by
    intro x hx
    rcases hx with h | h
    · left; unfold inSpanNat at h ⊢; rw [hNext] at h; rw [hBase]; omega
    · exact Or.inr h
  refine ⟨memEqOutside_trans (memEqOutside_weaken hRec.1 hSub) hS3s, ?_⟩
  intro j hle hlt
  by_cases hji : j = i
  · rw [hji]
    have hSlot : ∀ x, inSpan qE 16 x →
        ¬ (inSpanNat (d + (16 + (i + 1) * 16)) (n * 16) x ∨ x.toNat < STACK_MEM_HI.toNat) := by
      intro x hx hor
      have h16u : (16 : UInt64).toNat = 16 := rfl
      unfold inSpan at hx; rw [h16u] at hx; rw [hExecA] at hx
      rcases hor with h | h
      · unfold inSpanNat at h; rw [hNext] at h; omega
      · have := stack_lt_acc; exact absurd h (by omega)
    have hRE : sR.readU64 qE = s3.readU64 qE :=
      readU64_eq_of_mem_eq_outside (by rw [hExecA]; omega) hRec.1 (fun x hx hs =>
        hSlot x (by
          have h8u : (8 : UInt64).toNat = 8 := rfl
          have h16u : (16 : UInt64).toNat = 16 := rfl
          unfold inSpan at hx ⊢; rw [h8u] at hx; rw [h16u]; omega) hs)
    have hRF : sR.readU64 qF = s3.readU64 qF :=
      readU64_eq_of_mem_eq_outside (by rw [hFillA]; omega) hRec.1 (fun x hx hs =>
        hSlot x (by
          have h8u : (8 : UInt64).toNat = 8 := rfl
          have h16u : (16 : UInt64).toNat = 16 := rfl
          unfold inSpan at hx ⊢
          rw [h8u] at hx; rw [hFillA] at hx; rw [hExecA]; rw [h16u]; omega) hs)
    have hVE : s3.readU64 qE = exec := by
      rw [readU64_u64 _ qE qF fill (by rw [hExecA]; omega) (by rw [hFillA]; omega)
          (Or.inr (by rw [hExecA, hFillA, h8]; omega)), readU64_writeU64_same']
    have hVF : s3.readU64 qF = fill := readU64_writeU64_same' _ qF fill
    unfold QuoteLeg; dsimp only
    refine ⟨hModes, hQty, hMark, ?_, ?_, ?_, ?_⟩
    · rw [hRF, hVF]; simpa [fill] using hFillEq
    · exact (fillLe (s0.readU64 (((ix + 32) + i * 48) + 16))
        (s0.readU64 (d + PropOff.maxFillQty))).1
    · exact (fillLe (s0.readU64 (((ix + 32) + i * 48) + 16))
        (s0.readU64 (d + PropOff.maxFillQty))).2
    · rw [hRE, hVE]; exact hSpread
  · have hNj : (i + 1) ≤ j := by
      have hleN := UInt64.le_iff_toNat_le.mp hle
      have hne : i.toNat ≠ j.toNat := fun h => hji (UInt64.toNat_inj.mp h).symm
      exact UInt64.le_iff_toNat_le.mpr (by rw [hstep]; omega)
    exact hRec.2 j hNj hlt

private theorem quote_loop (d ix ixLen effLong effShort maxFill nAl k : UInt64) (s0 : SvmState)
    (hD : d.toNat + 272 ≤ 2 ^ 64)
    (hIxW : ix.toNat + ixLen.toNat ≤ 2 ^ 64)
    (hLen : 32 + k.toNat * 48 ≤ ixLen.toNat)
    (hDisj : spansDisjoint d PropOff.size ix ixLen)
    (hAcc : ACC_MEM_LO.toNat ≤ d.toNat)
    (hIxA : ACC_MEM_LO.toNat ≤ ix.toNat)
    (hk : k.toNat ≤ 8)
    (hMF : maxFill = s0.readU64 (d + PropOff.maxFillQty)) :
    ∀ (i : UInt64) (s sR : SvmState),
      i.toNat ≤ k.toNat →
      16 * (k.toNat - i.toNat) ≤ s.stackSp.toNat →
      s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      memEqOutside s.mem s0.mem
        (fun x => inSpanNat (d + 16) (i.toNat * 16) x ∨ x.toNat < STACK_MEM_HI.toNat) →
      quoteBatchOffersLoop d ix effLong effShort maxFill nAl i k s = .ok () sR →
      memEqOutside sR.mem s.mem
        (fun x => inSpanNat (d + (16 + i * 16)) ((k.toNat - i.toNat) * 16) x ∨
          x.toNat < STACK_MEM_HI.toNat) ∧
      (∀ j : UInt64, i ≤ j → j < k → QuoteLeg s0 sR d ix j) := by
  intro i s sR hi hLo hHi hMem hok
  -- Re-index the induction on the number of legs still to quote.
  suffices ∀ n (i : UInt64) (s sR : SvmState), k.toNat - i.toNat = n → i.toNat ≤ k.toNat →
      16 * n ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      memEqOutside s.mem s0.mem
        (fun x => inSpanNat (d + 16) (i.toNat * 16) x ∨ x.toNat < STACK_MEM_HI.toNat) →
      quoteBatchOffersLoop d ix effLong effShort maxFill nAl i k s = .ok () sR →
      memEqOutside sR.mem s.mem
        (fun x => inSpanNat (d + (16 + i * 16)) (n * 16) x ∨ x.toNat < STACK_MEM_HI.toNat) ∧
      (∀ j : UInt64, i ≤ j → j < k → QuoteLeg s0 sR d ix j) from
    this (k.toNat - i.toNat) i s sR rfl hi hLo hHi hMem hok
  intro n; induction n with
  | zero =>
    intro i s sR hn hi _ _ _ hok
    have hge : ¬ i < k := fun hlt => absurd (UInt64.lt_iff_toNat_lt.mp hlt) (by omega)
    rw [quoteBatchOffersLoop.eq_def] at hok
    simp only [hge, ↓reduceDIte, Pure.pure, SolanaM.pure] at hok
    rcases (pure_ok_iff ..).mp hok with ⟨_, rfl⟩
    refine ⟨fun _ _ => rfl, ?_⟩
    intro j hle hlt
    exact absurd (UInt64.lt_iff_toNat_lt.mp hlt) (by
      have := UInt64.le_iff_toNat_le.mp hle; omega)
  | succ n ih =>
    intro i s sR hn hi hLo hHi hMem hok
    have hltI : i < k := UInt64.lt_iff_toNat_lt.mpr (by omega)
    rw [quoteBatchOffersLoop.eq_def] at hok
    simp only [hltI, ↓reduceDIte] at hok
    first | dsimp only at hok | skip
    replace hok := bind_loadU8_ok hok; replace hok := bind_loadU8_ok hok
    replace hok := bind_loadU64_ok hok; replace hok := bind_loadU64_ok hok
    replace hok := bind_loadU64_ok hok; replace hok := bind_loadU64_ok hok
    obtain ⟨hReq, hok⟩ := bind_require_ok hok
    obtain ⟨_, hok⟩ := bind_pureM_unit_ok (check_pure d _ 0 nAl) hok
    replace hok := bind_loadU64_ok hok
    simp only [offerIsBuying_leg, cappedFill, u64_add_0] at hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨imp, s1, hmd1, hok⟩
    have h8s : 8 ≤ s.stackSp.toNat := by omega
    obtain ⟨_, hSp1, hHi1, hFr1⟩ := mulDiv_step _ _ _ _ _ _ h8s hHi hmd1
    obtain ⟨⟨_, _⟩, hok⟩ := bind_checkedAdd64_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨delta, s2, hmd2, hok⟩
    have h8s1 : 8 ≤ s1.stackSp.toNat := by omega
    obtain ⟨hDelta, hSp2, hHi2, hFr2⟩ := mulDiv_step _ _ _ _ _ _ h8s1 hHi1 hmd2
    have hFr : memEqOutside s2.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) :=
      memEqOutside_trans hFr2 hFr1
    have hStack : 16 * n ≤ s2.stackSp.toNat := by omega
    have hi7 : i.toNat ≤ 7 := by omega
    have hLenI : 32 + (i.toNat + 1) * 48 ≤ ixLen.toNat := by omega
    obtain ⟨hModeS, hSideS, hQtyS, hMarkS, hMoveS, _⟩ :=
      reads_at_iter s s0 d ix ixLen i hD hIxW hLenI hDisj hAcc hIxA hi7 hMem
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hReq
    rcases hReq with ⟨⟨⟨hOr, hQtyP⟩, hMarkP⟩, _⟩
    have hModes : s0.readU8 ((ix + 32) + i * 48) = 0 ∨
        s0.readU8 ((ix + 32) + i * 48) = 1 ∨
        s0.readU8 ((ix + 32) + i * 48) = 4 := by
      rw [u64_add_0] at hOr
      rw [← hModeS]
      rcases hOr with (h0 | h1) | h4
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h4)
    have hQty0 : 0 < (s0.readU64 (((ix + 32) + i * 48) + 16)).toNat := by
      rw [← hQtyS]; exact (UInt64.lt_iff_toNat_lt).mp hQtyP
    have hMark0 : 0 < (s0.readU64 (((ix + 32) + i * 48) + 32)).toNat := by
      rw [← hMarkS]; exact (UInt64.lt_iff_toNat_lt).mp hMarkP
    have hFillEq :
        (if s.readU64 (((ix + 32) + i * 48) + 16) < maxFill
          then s.readU64 (((ix + 32) + i * 48) + 16) else maxFill) =
        (if s0.readU64 (((ix + 32) + i * 48) + 16) < s0.readU64 (d + PropOff.maxFillQty)
          then s0.readU64 (((ix + 32) + i * 48) + 16)
          else s0.readU64 (d + PropOff.maxFillQty)) := by rw [hQtyS, hMF]
    let sideHalf :=
      if legBuying (s.readU8 ((ix + 32) + i * 48))
          (s.readU8 (((ix + 32) + i * 48) + 1)) = true then effLong else effShort
    rcases (do_ite_ok_iff _ _ _ _ _ _).mp hok with ⟨hb, hRun⟩ | ⟨hb, hRun⟩
    · obtain ⟨⟨_, hExNat⟩, hok⟩ := bind_checkedAdd64_ok hRun
      let exec := s.readU64 (((ix + 32) + i * 48) + 32) + delta
      have hBuy : legBuying (s0.readU8 ((ix + 32) + i * 48))
          (s0.readU8 (((ix + 32) + i * 48) + 1)) = true := by
        rw [hModeS, hSideS] at hb; exact hb
      have hSpB := spreadBuy _ _ _ delta.toNat exec.toNat
        (effLe (sideHalf + imp) (s.readU64 (((ix + 32) + i * 48) + 40)))
        (by rw [hDelta, natBps]) hExNat
      rw [hMarkS, hMoveS] at hSpB
      exact quote_step d ix effLong effShort maxFill nAl k s0 s s2 i n exec sR hD hAcc hk hn hi hStack hHi2 hFr hMem
        hFillEq hModes hQty0 hMark0 (Or.inl ⟨hBuy, hSpB⟩) hok ih
    · replace hRun := bind_pure_ok hRun
      let mark := s.readU64 (((ix + 32) + i * 48) + 32)
      let maxMove := s.readU64 (((ix + 32) + i * 48) + 40)
      let effBps := if (sideHalf + imp) > maxMove then maxMove else (sideHalf + imp)
      let exec := if mark > delta then mark - delta else 1
      have hSell : legBuying (s0.readU8 ((ix + 32) + i * 48))
          (s0.readU8 (((ix + 32) + i * 48) + 1)) = false := by
        rw [hModeS, hSideS] at hb
        exact (Bool.not_eq_true _).mp hb
      by_cases hgt : delta < mark
      · have hExV : exec = mark - delta := by dsimp only [exec]; simp only [hgt, ↓reduceIte]
        have hExN : exec.toNat = mark.toNat - delta.toNat := by
          rw [hExV, u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mpr
            (Nat.le_of_lt ((UInt64.lt_iff_toNat_lt).mp hgt)))]
        have hSpS := spreadSell mark.toNat effBps.toNat maxMove.toNat delta.toNat exec.toNat
          (by dsimp only [mark]; rw [hMarkS]; exact Nat.succ_le_of_lt hMark0)
          (effLe (sideHalf + imp) maxMove) (by dsimp only [mark, maxMove, effBps]; rw [hDelta, natBps])
          (Or.inl ⟨(UInt64.lt_iff_toNat_lt).mp hgt, hExN⟩)
        dsimp only [mark, maxMove] at hSpS
        rw [hMarkS, hMoveS] at hSpS
        exact quote_step d ix effLong effShort maxFill nAl k s0 s s2 i n exec sR hD hAcc hk hn hi hStack hHi2 hFr
          hMem hFillEq hModes hQty0 hMark0 (Or.inr ⟨hSell, hSpS⟩) hRun ih
      · have hExV : exec = 1 := by dsimp only [exec]; simp only [hgt, ↓reduceIte]
        have hExN : exec.toNat = 1 := by rw [hExV]; rfl
        have hLe : mark.toNat ≤ delta.toNat := by
          dsimp only [mark]
          exact Nat.le_of_not_lt (fun h => hgt ((UInt64.lt_iff_toNat_lt).mpr h))
        have hSpS := spreadSell mark.toNat effBps.toNat maxMove.toNat delta.toNat exec.toNat
          (by dsimp only [mark]; rw [hMarkS]; exact Nat.succ_le_of_lt hMark0)
          (effLe (sideHalf + imp) maxMove) (by dsimp only [mark, maxMove, effBps]; rw [hDelta, natBps])
          (Or.inr ⟨hLe, hExN⟩)
        dsimp only [mark, maxMove] at hSpS
        rw [hMarkS, hMoveS] at hSpS
        exact quote_step d ix effLong effShort maxFill nAl k s0 s s2 i n exec sR hD hAcc hk hn hi hStack hHi2 hFr
          hMem hFillEq hModes hQty0 hMark0 (Or.inr ⟨hSell, hSpS⟩) hRun ih

/-! Handler theorems. `authority` is `PropOff.owner`. `percProg` is `progId`, checked as the
    account owner of `ctx` and not stored in the matcher. -/

private theorem cfgRead32 (s s' : SvmState) (d a : UInt64)
    (hFr : memEqOutside s'.mem s.mem (inSpanNat (d + 176) 25))
    (hD : d.toNat + 272 ≤ 2 ^ 64) (ha : a.toNat + 4 ≤ d.toNat + 176) :
    s'.readU32 a = s.readU32 a := by
  apply readU32_eq_of_mem_eq_outside (by omega) hFr
  intro x hx hIn
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have a176 := addN d 176 176 rfl (by omega)
  unfold inSpan at hx; rw [h4] at hx
  unfold inSpanNat at hIn; rw [a176] at hIn
  omega

private theorem cfgReadPk (s s' : SvmState) (d a : UInt64)
    (hFr : memEqOutside s'.mem s.mem (inSpanNat (d + 176) 25))
    (hD : d.toNat + 272 ≤ 2 ^ 64) (ha : a.toNat + 32 ≤ d.toNat + 176) :
    readPubkey s' a = readPubkey s a := by
  apply readPubkey_eq_of_mem_eq_outside (by omega) hFr
  intro x hx hIn
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have a176 := addN d 176 176 rfl (by omega)
  unfold inSpan at hx; rw [h32] at hx
  unfold inSpanNat at hIn; rw [a176] at hIn
  omega

/-- Op 1 (`handleUpdatePropAmm`). The pinned owner must sign. `magic`, `owner`, and the
    program-owner check are unchanged. Risk params are replaced by the instruction words.
    Bytes outside `[d + 176, d + 201)` are unchanged. -/
theorem matcher_config_requires_authority
    (input : Ptr) (s s' : SvmState) (ctx authority : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (hParse : Input.parseStrict2 input PErr.aliasedAccounts s =
      .ok (ctx, authority, ix, progId) s)
    (hOk : handleUpdatePropAmm input s = .ok () s')
    (hCtx : ctx.toNat + 360 < 2 ^ 64) :
    s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
    s.readU8 (ctx + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (AccountView.keyPtr authority) =
      readPubkey s (AccountView.dataPtr ctx + PropOff.owner) ∧
    readPubkey s (AccountView.ownerPtr ctx) = readPubkey s progId ∧
    s.readU32 (AccountView.dataPtr ctx + PropOff.magic) = MAGIC_MRET ∧
    s.readU64 (ctx + ABI.accDataLenOffset) = PropOff.size ∧
    28 ≤ ix.len.toNat ∧
    (s.readU64 (ix.ptr + 4)).toNat ≤ 10000 ∧
    0 < (s.readU64 (ix.ptr + 20)).toNat ∧
    s'.readU32 (AccountView.dataPtr ctx + PropOff.magic) = MAGIC_MRET ∧
    readPubkey s' (AccountView.dataPtr ctx + PropOff.owner) =
      readPubkey s (AccountView.dataPtr ctx + PropOff.owner) ∧
    readPubkey s' (AccountView.ownerPtr ctx) = readPubkey s progId ∧
    s'.readU64 (AccountView.dataPtr ctx + PropOff.halfSpreadBps) = s.readU64 (ix.ptr + 4) ∧
    s'.readU64 (AccountView.dataPtr ctx + PropOff.impactBps) = s.readU64 (ix.ptr + 12) ∧
    s'.readU64 (AccountView.dataPtr ctx + PropOff.maxFillQty) = s.readU64 (ix.ptr + 20) ∧
    memEqOutside s'.mem s.mem (inSpanNat (AccountView.dataPtr ctx + 176) 25) := by
  unfold handleUpdatePropAmm at hOk
  rw [do_bind_pure_ok_iff (PureM.parseStrict2 input PErr.aliasedAccounts)] at hOk
  rcases hOk with ⟨quad, hP, hOk⟩
  rw [hParse] at hP
  simp only [SvmStep.ok.injEq] at hP
  rcases hP with ⟨⟨rfl, rfl, rfl, rfl⟩, _⟩
  obtain ⟨hLenB, hOk⟩ := bind_require_ok hOk
  obtain ⟨bS, hIs, hOk⟩ := bind_pureM_ok (PureM.isSigner authority) hOk
  obtain ⟨hbS, hOk⟩ := bind_require_ok hOk
  have hSigner := signerNz authority hIs hbS
  obtain ⟨bW, hIw, hOk⟩ := bind_pureM_ok (PureM.isWritable ctx) hOk
  obtain ⟨hbW, hOk⟩ := bind_require_ok hOk
  have hWritable := writableNz ctx hIw hbW
  obtain ⟨bO, hOw, hOk⟩ := bind_pureM_ok (PureM.pubkeyEq (AccountView.ownerPtr ctx) progId) hOk
  obtain ⟨hbO, hOk⟩ := bind_require_ok hOk
  have hProg := pkDecide hOw hbO
  obtain ⟨nLen, hDL, hOk⟩ := bind_pureM_ok (PureM.dataLen ctx) hOk
  obtain ⟨hLenEqB, hOk⟩ := bind_require_ok hOk
  have hDLV := dataLenEq ctx hDL
  have hLenEq : nLen = PropOff.size := beq_iff_eq.mp hLenEqB
  dsimp only at hOk
  let d := AccountView.dataPtr ctx
  obtain ⟨mag, hMag, hOk⟩ := bind_pureM_ok (PureM.loadU32 d PropOff.magic) hOk
  obtain ⟨hMagB, hOk⟩ := bind_require_ok hOk
  have hMagV := (do_readU32_ok hMag).1
  obtain ⟨bK, hPk, hOk⟩ := bind_pureM_ok
    (PureM.pubkeyEq (AccountView.keyPtr authority) (d + PropOff.owner)) hOk
  obtain ⟨hbK, hOk⟩ := bind_require_ok hOk
  have hKey := pkDecide hPk hbK
  obtain ⟨paused, _, hOk⟩ := bind_pureM_ok (PureM.loadU8 ix.ptr 1) hOk
  obtain ⟨half, hHalf, hOk⟩ := bind_pureM_ok (PureM.loadU64 ix.ptr 4) hOk
  have hHalfV := (do_readU64_ok hHalf).1
  obtain ⟨impact, hImp, hOk⟩ := bind_pureM_ok (PureM.loadU64 ix.ptr 12) hOk
  have hImpV := (do_readU64_ok hImp).1
  obtain ⟨maxF, hMF, hOk⟩ := bind_pureM_ok (PureM.loadU64 ix.ptr 20) hOk
  have hMFV := (do_readU64_ok hMF).1
  obtain ⟨hRisk, hOk⟩ := bind_require_ok hOk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hRisk
  rcases hRisk with ⟨hHalfLe, hMaxPos⟩
  replace hOk := bind_storeU8_ok hOk
  replace hOk := bind_storeU64_ok hOk
  replace hOk := bind_storeU64_ok hOk
  replace hOk := bind_storeU64_ok hOk
  rcases (pure_ok_iff () () _ _).mp hOk with ⟨_, hS'⟩
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have hd : d.toNat = ctx.toNat + 88 := by
    dsimp only [d, AccountView.dataPtr]
    rw [u64_add_toNat_noWrap (by rw [h88]; omega), h88]
  have hD : d.toNat + 272 ≤ 2 ^ 64 := by rw [hd]; omega
  have hEqS : s' = reparam s d paused half impact maxF := by rw [hS']; rfl
  rw [hEqS]
  obtain ⟨hFr, hH, hI, hM⟩ := reparam_spec s d paused half impact maxF hD
  have h28 : 28 ≤ ix.len.toNat :=
    (UInt64.le_iff_toNat_le).mp (of_decide_eq_true hLenB)
  have hHalfN : half.toNat ≤ 10000 := by
    simpa [natBps] using (UInt64.le_iff_toNat_le).mp hHalfLe
  have hMaxN : 0 < maxF.toNat := (UInt64.lt_iff_toNat_lt).mp hMaxPos
  have a0 := addN d PropOff.magic 0 rfl (by omega)
  have a144 := addN d PropOff.owner 144 rfl (by omega)
  have aOwn : (AccountView.ownerPtr ctx).toNat = ctx.toNat + 40 := by
    unfold AccountView.ownerPtr
    rw [u64_add_toNat_noWrap (by rw [h40]; omega), h40]
  refine ⟨hSigner, hWritable, hKey, hProg, ?_, ?_, h28, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hFr⟩
  · rw [← hMagV]; exact beq_iff_eq.mp hMagB
  · rw [← hDLV]; exact hLenEq
  · rw [← hHalfV]; exact hHalfN
  · rw [← hMFV]; exact hMaxN
  · rw [cfgRead32 _ _ d (d + PropOff.magic) hFr hD (by rw [a0]; omega), ← hMagV]
    exact beq_iff_eq.mp hMagB
  · rw [cfgReadPk _ _ d (d + PropOff.owner) hFr hD (by rw [a144]; omega)]
  · rw [cfgReadPk _ _ d (AccountView.ownerPtr ctx) hFr hD (by rw [aOwn, hd]; omega), hProg]
  · rw [hH, ← hHalfV]
  · rw [hI, ← hImpV]
  · rw [hM, ← hMFV]

/-- Op 0 (`handleInitPropAmm`). Sets `MAGIC_MRET`, copies the signer into `PropOff.owner`,
    and stores the instruction risk params. `percProg` is the checked `ctx.owner == progId`
    and is not written. Bytes outside the 272-byte context, including the signer key, stay. -/
theorem matcher_init_pins_authorities
    (input : Ptr) (s s' : SvmState) (ctx authority : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (hParse : Input.parseStrict2 input PErr.aliasedAccounts s =
      .ok (ctx, authority, ix, progId) s)
    (hOk : handleInitPropAmm input s = .ok () s')
    (hCtx : ctx.toNat + 360 < 2 ^ 64)
    (hKeyDisj : spansDisjoint (AccountView.dataPtr ctx) PropOff.size
      (AccountView.keyPtr authority) 32)
    (hKeyFit : (AccountView.keyPtr authority).toNat + 32 ≤ 2 ^ 64) :
    s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
    s.readU8 (ctx + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (AccountView.ownerPtr ctx) = readPubkey s progId ∧
    s.readU64 (ctx + ABI.accDataLenOffset) = PropOff.size ∧
    s.readU32 (AccountView.dataPtr ctx + PropOff.magic) = 0 ∧
    36 ≤ ix.len.toNat ∧
    1 ≤ (s.readU8 (ix.ptr + 2)).toUInt64.toNat ∧
    (s.readU8 (ix.ptr + 2)).toUInt64.toNat ≤ 8 ∧
    (s.readU64 (ix.ptr + 4)).toNat ≤ 10000 ∧
    0 < (s.readU64 (ix.ptr + 20)).toNat ∧
    s'.readU32 (AccountView.dataPtr ctx + PropOff.magic) = MAGIC_MRET ∧
    readPubkey s' (AccountView.dataPtr ctx + PropOff.owner) =
      readPubkey s (AccountView.keyPtr authority) ∧
    readPubkey s' (AccountView.keyPtr authority) =
      readPubkey s (AccountView.keyPtr authority) ∧
    s'.readU64 (AccountView.dataPtr ctx + PropOff.halfSpreadBps) = s.readU64 (ix.ptr + 4) ∧
    s'.readU64 (AccountView.dataPtr ctx + PropOff.impactBps) = s.readU64 (ix.ptr + 12) ∧
    s'.readU64 (AccountView.dataPtr ctx + PropOff.maxFillQty) = s.readU64 (ix.ptr + 20) ∧
    readPubkey s' (AccountView.ownerPtr ctx) = readPubkey s progId ∧
    memEqOutside s'.mem s.mem (inSpanNat (AccountView.dataPtr ctx) 272) := by
  unfold handleInitPropAmm at hOk
  rw [do_bind_pure_ok_iff (PureM.parseStrict2 input PErr.aliasedAccounts)] at hOk
  rcases hOk with ⟨quad, hP, hOk⟩
  rw [hParse] at hP
  simp only [SvmStep.ok.injEq] at hP
  rcases hP with ⟨⟨rfl, rfl, rfl, rfl⟩, _⟩
  obtain ⟨h36B, hOk⟩ := bind_require_ok hOk
  obtain ⟨bS, hIs, hOk⟩ := bind_pureM_ok (PureM.isSigner authority) hOk
  obtain ⟨hbS, hOk⟩ := bind_require_ok hOk
  have hSigner := signerNz authority hIs hbS
  obtain ⟨bW, hIw, hOk⟩ := bind_pureM_ok (PureM.isWritable ctx) hOk
  obtain ⟨hbW, hOk⟩ := bind_require_ok hOk
  have hWritable := writableNz ctx hIw hbW
  obtain ⟨bO, hOw, hOk⟩ := bind_pureM_ok (PureM.pubkeyEq (AccountView.ownerPtr ctx) progId) hOk
  obtain ⟨hbO, hOk⟩ := bind_require_ok hOk
  have hProg := pkDecide hOw hbO
  obtain ⟨nLen, hDL, hOk⟩ := bind_pureM_ok (PureM.dataLen ctx) hOk
  obtain ⟨hLenEqB, hOk⟩ := bind_require_ok hOk
  have hDLV := dataLenEq ctx hDL
  have hLenEq : nLen = PropOff.size := beq_iff_eq.mp hLenEqB
  obtain ⟨mag0, hM0, hOk⟩ := bind_pureM_ok (PureM.loadU32 (AccountView.dataPtr ctx) 0) hOk
  obtain ⟨hM0B, hOk⟩ := bind_require_ok hOk
  have hM0V := (do_readU32_ok hM0).1
  obtain ⟨paused, _, hOk⟩ := bind_pureM_ok (PureM.loadU8 ix.ptr 1) hOk
  obtain ⟨n8, hN8, hOk⟩ := bind_pureM_ok (PureM.loadU8 ix.ptr 2) hOk
  have hN8V := (do_readU8_ok hN8).1
  dsimp only at hOk
  let nAl := n8.toUInt64
  obtain ⟨half, hHalf, hOk⟩ := bind_pureM_ok (PureM.loadU64 ix.ptr 4) hOk
  have hHalfV := (do_readU64_ok hHalf).1
  obtain ⟨impact, hImp, hOk⟩ := bind_pureM_ok (PureM.loadU64 ix.ptr 12) hOk
  have hImpV := (do_readU64_ok hImp).1
  obtain ⟨maxF, hMF, hOk⟩ := bind_pureM_ok (PureM.loadU64 ix.ptr 20) hOk
  have hMFV := (do_readU64_ok hMF).1
  obtain ⟨hAllow, hOk⟩ := bind_require_ok hOk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hAllow
  rcases hAllow with ⟨⟨hGe, hLe⟩, _⟩
  obtain ⟨hRisk, hOk⟩ := bind_require_ok hOk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hRisk
  rcases hRisk with ⟨hHalfLe, hMaxPos⟩
  let d := AccountView.dataPtr ctx
  let key := AccountView.keyPtr authority
  rw [bind_ok_iff] at hOk
  rcases hOk with ⟨_, sZ, hZw, hOk⟩
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have hd : d.toNat = ctx.toNat + 88 := by
    dsimp only [d, AccountView.dataPtr]
    rw [u64_add_toNat_noWrap (by rw [h88]; omega), h88]
  have hDlt : d.toNat + 272 < 2 ^ 64 := by rw [hd]; omega
  have hD : d.toNat + 272 ≤ 2 ^ 64 := Nat.le_of_lt hDlt
  have hvalid : d.toNat + (0 : UInt64).toNat + (PropOff.size >>> 3).toNat * 8 < 2 ^ 64 := by
    have hz : (0 : UInt64).toNat = 0 := rfl
    rw [hz, nat34]; exact hDlt
  obtain ⟨_, _, hOut⟩ := zeroWords_exact d 0 (PropOff.size >>> 3) s sZ hvalid hZw
  replace hOk := bind_storeU32_ok hOk
  replace hOk := bind_storeU32_ok hOk
  let s2 := (sZ.writeU32 (d + PropOff.magic) MAGIC_MRET).writeU32 (d + PropOff.status) 0
  have hFrZ : memEqOutside sZ.mem s.mem (inSpanNat d 272) := by
    intro x hx
    have hz : (0 : UInt64).toNat = 0 := rfl
    have hmul : (PropOff.size >>> 3).toNat * 8 = 272 := by rw [nat34]
    exact hOut x (by unfold inSpanNat at hx; rw [hz, hmul]; omega)
  have hFr2 : memEqOutside s2.mem sZ.mem (inSpanNat d 8) := by
    intro x hx
    have a0 := addN d PropOff.magic 0 rfl (by omega)
    have a4 := addN d PropOff.status 4 rfl (by omega)
    have h4 : (4 : UInt64).toNat = 4 := rfl
    dsimp only [s2]
    rw [mem_writeU32_outside _ (d + PropOff.status) x 0 (by rw [a4]; omega) (by
      intro hin; unfold inSpan at hin; rw [h4] at hin; rw [a4] at hin
      apply hx; unfold inSpanNat; omega)]
    rw [mem_writeU32_outside _ (d + PropOff.magic) x MAGIC_MRET (by rw [a0]; omega) (by
      intro hin; unfold inSpan at hin; rw [h4] at hin; rw [a0] at hin
      apply hx; unfold inSpanNat; omega)]
  have hFr2b : memEqOutside s2.mem sZ.mem (inSpanNat d 272) :=
    memEqOutside_weaken hFr2 (fun x hx => by unfold inSpanNat at hx ⊢; omega)
  have hS2s : memEqOutside s2.mem s.mem (inSpanNat d 272) := memEqOutside_trans hFr2b hFrZ
  have hDD : d = AccountView.dataPtr ctx := rfl
  have hKK : key = AccountView.keyPtr authority := rfl
  have hPk0 : readPubkey s2 key = readPubkey s key := by
    apply readPubkey_eq_of_mem_eq_outside hKeyFit hS2s
    intro x hx hBad
    have h32 : (32 : UInt64).toNat = 32 := rfl
    unfold inSpan at hx; rw [h32] at hx
    unfold inSpanNat at hBad
    rw [hDD] at hBad
    rcases hKeyDisj with h | h
    · rw [nat272] at h; omega
    · omega
  have a144 := addN d PropOff.owner 144 rfl (by omega)
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hSub : spansDisjoint (d + PropOff.owner) 32 key 32 := by
    rcases hKeyDisj with h | h
    · rw [nat272] at h
      exact Or.inl (by rw [a144, h32, hDD, hKK]; omega)
    · exact Or.inr (by rw [a144, hDD, hKK]; omega)
  have hDst : (d + PropOff.owner).toNat + 32 ≤ 2 ^ 64 := by rw [a144]; omega
  rw [bind_ok_iff] at hOk
  rcases hOk with ⟨_, s3, hCp, hOk⟩
  have hCpEq := (pubkeyCopy_ok_iff (d + PropOff.owner) key s2 s3 hSub hDst hKeyFit).mp hCp
  rw [hPk0] at hCpEq
  rw [hCpEq] at hOk
  replace hOk := bind_storeU64_ok hOk
  replace hOk := bind_storeU64_ok hOk
  replace hOk := bind_storeU64_ok hOk
  replace hOk := bind_storeU8_ok hOk
  replace hOk := bind_storeU8_ok hOk
  let k := readPubkey s key
  have hcnt : nAl.toNat ≤ 8 := by
    dsimp only [nAl]
    simpa [show MAX_LEGS.toNat = 8 from rfl] using (UInt64.le_iff_toNat_le).mp hLe
  have hgeN : 1 ≤ nAl.toNat := by
    dsimp only [nAl]
    have h1 : (1 : UInt64).toNat = 1 := rfl
    simpa [h1] using (UInt64.le_iff_toNat_le).mp hGe
  have a208 := addN d PropOff.allowedMarkets 208 rfl (by omega)
  have hDstM : (d + PropOff.allowedMarkets).toNat + nAl.toNat * 8 < 2 ^ 64 := by
    rw [a208]; omega
  have hWW := copyAllowed_ww (d + PropOff.allowedMarkets) (ix.ptr + 28) nAl hcnt hDstM
  have hRun : copyAllowedMarketsLoop (d + PropOff.allowedMarkets) (ix.ptr + 28) 0 nAl
      (painted sZ d k half impact maxF paused n8) = .ok () s' := by
    unfold painted; exact hOk
  have hFrC := hWW (painted sZ d k half impact maxF paused n8) () s' hRun
  have hSubC : ∀ x, inSpanNat (d + PropOff.allowedMarkets) (nAl.toNat * 8) x → inSpanNat d 272 x := by
    intro x hx; unfold inSpanNat at hx ⊢; rw [a208] at hx; omega
  have hPaint := painted_out sZ d k half impact maxF paused n8 hD
  have hFinal : memEqOutside s'.mem s.mem (inSpanNat d 272) :=
    memEqOutside_trans (memEqOutside_trans (memEqOutside_weaken hFrC hSubC) hPaint) hFrZ
  have hRead (a : UInt64) (ha : a.toNat + 8 ≤ d.toNat + 208) (hnw : a.toNat + 8 ≤ 2 ^ 64) :
      s'.readU64 a = (painted sZ d k half impact maxF paused n8).readU64 a := by
    apply readU64_eq_of_mem_eq_outside hnw hFrC
    intro x hx hIn
    have h8 : (8 : UInt64).toNat = 8 := rfl
    unfold inSpan at hx; rw [h8] at hx
    unfold inSpanNat at hIn; rw [a208] at hIn; omega
  have hRead32 (a : UInt64) (ha : a.toNat + 4 ≤ d.toNat + 208) (hnw : a.toNat + 4 ≤ 2 ^ 64) :
      s'.readU32 a = (painted sZ d k half impact maxF paused n8).readU32 a := by
    apply readU32_eq_of_mem_eq_outside hnw hFrC
    intro x hx hIn
    have h4 : (4 : UInt64).toNat = 4 := rfl
    unfold inSpan at hx; rw [h4] at hx
    unfold inSpanNat at hIn; rw [a208] at hIn; omega
  have hReadPk (a : UInt64) (ha : a.toNat + 32 ≤ d.toNat + 208) (hnw : a.toNat + 32 ≤ 2 ^ 64) :
      readPubkey s' a = readPubkey (painted sZ d k half impact maxF paused n8) a := by
    apply readPubkey_eq_of_mem_eq_outside hnw hFrC
    intro x hx hIn
    unfold inSpan at hx; rw [h32] at hx
    unfold inSpanNat at hIn; rw [a208] at hIn; omega
  have a0 := addN d PropOff.magic 0 rfl (by omega)
  have a176 := addN d PropOff.halfSpreadBps 176 rfl (by omega)
  have a184 := addN d PropOff.impactBps 184 rfl (by omega)
  have a192 := addN d PropOff.maxFillQty 192 rfl (by omega)
  have hOwnA : (AccountView.ownerPtr ctx).toNat = ctx.toNat + 40 := by
    unfold AccountView.ownerPtr
    rw [u64_add_toNat_noWrap (by rw [h40]; omega), h40]
  have hMagP := painted_magic sZ d k half impact maxF paused n8 hD
  have hOwnP := painted_owner sZ d k half impact maxF paused n8 hD
  obtain ⟨hHP, hIP, hMP⟩ := painted_u64 sZ d k half impact maxF paused n8 hD
  have h36 : 36 ≤ ix.len.toNat := (UInt64.le_iff_toNat_le).mp (of_decide_eq_true h36B)
  have hHalfN : half.toNat ≤ 10000 := by simpa [natBps] using (UInt64.le_iff_toNat_le).mp hHalfLe
  have hMaxN : 0 < maxF.toNat := (UInt64.lt_iff_toNat_lt).mp hMaxPos
  have hPre0 : s.readU32 (d + PropOff.magic) = 0 := by
    have hm : PropOff.magic = 0 := rfl
    rw [hDD, hm, ← hM0V]
    exact beq_iff_eq.mp hM0B
  refine ⟨hSigner, hWritable, hProg, ?_, hPre0, h36, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hFinal⟩
  · rw [← hDLV]; exact hLenEq
  · rw [← hN8V]; exact hgeN
  · rw [← hN8V]; exact hcnt
  · rw [← hHalfV]; exact hHalfN
  · rw [← hMFV]; exact hMaxN
  · rw [hRead32 (d + PropOff.magic) (by rw [a0]; omega) (by rw [a0]; omega), hMagP]
  · rw [hReadPk (d + PropOff.owner) (by rw [a144]; omega) (by rw [a144]; omega), hOwnP]
  · apply readPubkey_eq_of_mem_eq_outside hKeyFit hFinal
    intro x hx hBad
    unfold inSpan at hx; rw [h32] at hx
    unfold inSpanNat at hBad
    rw [hDD] at hBad
    rcases hKeyDisj with h | h
    · rw [nat272] at h; omega
    · omega
  · rw [hRead (d + PropOff.halfSpreadBps) (by rw [a176]; omega) (by rw [a176]; omega), hHP, ← hHalfV]
  · rw [hRead (d + PropOff.impactBps) (by rw [a184]; omega) (by rw [a184]; omega), hIP, ← hImpV]
  · rw [hRead (d + PropOff.maxFillQty) (by rw [a192]; omega) (by rw [a192]; omega), hMP, ← hMFV]
  · rw [readPubkey_eq_of_mem_eq_outside (by rw [hOwnA]; omega) hFinal (fun x hx hBad => by
      unfold inSpan at hx; rw [h32] at hx; unfold inSpanNat at hBad
      rw [hOwnA] at hx; rw [hd] at hBad; omega), hProg]

private def retHead (s : SvmState) (d seqv : UInt64) : SvmState :=
  ((s.writeU32 (d + PropOff.magic) MAGIC_MRET).writeU32 (d + PropOff.status) 0).writeU64
    (d + PropOff.seq) seqv

private theorem retHead_spec (s : SvmState) (d seqv : UInt64) (hD : d.toNat + 16 ≤ 2 ^ 64) :
    memEqOutside (retHead s d seqv).mem s.mem (inSpanNat d 16) ∧
    (retHead s d seqv).readU32 (d + PropOff.magic) = MAGIC_MRET ∧
    (retHead s d seqv).readU32 (d + PropOff.status) = 0 ∧
    (retHead s d seqv).readU64 (d + PropOff.seq) = seqv := by
  have a0 := addN d PropOff.magic 0 rfl (by omega)
  have a4 := addN d PropOff.status 4 rfl (by omega)
  have a8 := addN d PropOff.seq 8 rfl (by omega)
  unfold retHead
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h4 : (4 : UInt64).toNat = 4 := rfl
    rw [mem_writeU64_outside_span _ (d + PropOff.seq) x seqv (by rw [a8]; omega) (by
      intro hin; unfold inSpan at hin; rw [h8] at hin; rw [a8] at hin
      apply hx; unfold inSpanNat; omega)]
    rw [mem_writeU32_outside _ (d + PropOff.status) x 0 (by rw [a4]; omega) (by
      intro hin; unfold inSpan at hin; rw [h4] at hin; rw [a4] at hin
      apply hx; unfold inSpanNat; omega)]
    rw [mem_writeU32_outside _ (d + PropOff.magic) x MAGIC_MRET (by rw [a0]; omega) (by
      intro hin; unfold inSpan at hin; rw [h4] at hin; rw [a0] at hin
      apply hx; unfold inSpanNat; omega)]
  · rw [readU32_u64 _ (d + PropOff.magic) (d + PropOff.seq) _ (by rw [a0]; omega) (by rw [a8]; omega)
        (by rw [a0, a8]; omega),
      readU32_u32 _ (d + PropOff.magic) (d + PropOff.status) _ (by rw [a0]; omega) (by rw [a4]; omega)
        (Or.inr (by have h4 : (4 : UInt64).toNat = 4 := rfl; rw [a0, a4, h4]; omega)),
      readU32_writeU32_same]
  · rw [readU32_u64 _ (d + PropOff.status) (d + PropOff.seq) _ (by rw [a4]; omega) (by rw [a8]; omega)
        (by rw [a4, a8]; omega),
      readU32_writeU32_same]
  · exact readU64_writeU64_same' _ (d + PropOff.seq) seqv

private theorem stableU64 (s s' : SvmState) (d a : UInt64)
    (hFr : memEqOutside s'.mem s.mem
      (fun x => inSpanNat d 144 x ∨ x.toNat < STACK_MEM_HI.toNat))
    (hAcc : ACC_MEM_LO.toNat ≤ d.toNat) (ha : d.toNat + 144 ≤ a.toNat)
    (hn : a.toNat + 8 ≤ 2 ^ 64) : s'.readU64 a = s.readU64 a := by
  apply readU64_eq_of_mem_eq_outside hn hFr
  intro x hx hor
  have h8 : (8 : UInt64).toNat = 8 := rfl
  unfold inSpan at hx; rw [h8] at hx
  rcases hor with h | h
  · unfold inSpanNat at h; omega
  · have := stack_lt_acc; omega

private theorem stableU8 (s s' : SvmState) (d a : UInt64)
    (hFr : memEqOutside s'.mem s.mem
      (fun x => inSpanNat d 144 x ∨ x.toNat < STACK_MEM_HI.toNat))
    (hAcc : ACC_MEM_LO.toNat ≤ d.toNat) (ha : d.toNat + 144 ≤ a.toNat) :
    s'.readU8 a = s.readU8 a := by
  apply readU8_eq_of_mem_eq_outside hFr
  intro hor
  rcases hor with h | h
  · unfold inSpanNat at h; omega
  · have := stack_lt_acc; omega

private theorem stablePk (s s' : SvmState) (d a : UInt64)
    (hFr : memEqOutside s'.mem s.mem
      (fun x => inSpanNat d 144 x ∨ x.toNat < STACK_MEM_HI.toNat))
    (hAcc : ACC_MEM_LO.toNat ≤ d.toNat) (ha : d.toNat + 144 ≤ a.toNat)
    (hn : a.toNat + 32 ≤ 2 ^ 64) : readPubkey s' a = readPubkey s a := by
  apply readPubkey_eq_of_mem_eq_outside hn hFr
  intro x hx hor
  have h32 : (32 : UInt64).toNat = 32 := rfl
  unfold inSpan at hx; rw [h32] at hx
  rcases hor with h | h
  · unfold inSpanNat at h; omega
  · have := stack_lt_acc; omega

/-- Op 2 (`handlePropAmmQuote`). Caller checks, return header, and per-leg fill and spread bounds.
    `execPrice` stays inside the offer `maxMove` band around `markP`. The handler does not read
    `limitPrice`. Writes in account memory are the 144-byte return area. -/
theorem matcher_match_return_header_and_bounds
    (input : Ptr) (s s' : SvmState) (n : UInt64) (ctx : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (hParse : Input.parseIxOnly input s = .ok (n, ctx, ix, progId) s)
    (hOk : handlePropAmmQuote input s = .ok () s')
    (hCtx : ctx.toNat + 360 < 2 ^ 64)
    (hAcc : ACC_MEM_LO.toNat ≤ ctx.toNat)
    (hIxA : ACC_MEM_LO.toNat ≤ ix.ptr.toNat)
    (hIxW : ix.ptr.toNat + ix.len.toNat ≤ 2 ^ 64)
    (hDisj : spansDisjoint (AccountView.dataPtr ctx) PropOff.size ix.ptr ix.len)
    (hLo : 128 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    s.mem ctx = ABI.nonDupMarker ∧
    s.readU8 (ctx + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (AccountView.ownerPtr ctx) = readPubkey s progId ∧
    s.readU64 (ctx + ABI.accDataLenOffset) = PropOff.size ∧
    s.readU32 (AccountView.dataPtr ctx + PropOff.magic) = MAGIC_MRET ∧
    s.readU8 (AccountView.dataPtr ctx + PropOff.paused) = 0 ∧
    1 ≤ n.toNat ∧ 80 ≤ ix.len.toNat ∧
    1 ≤ (s.readU8 (ix.ptr + 1)).toUInt64.toNat ∧
    (s.readU8 (ix.ptr + 1)).toUInt64.toNat ≤ 8 ∧
    1 ≤ (s.readU8 (AccountView.dataPtr ctx + PropOff.allowedCount)).toUInt64.toNat ∧
    (s.readU8 (AccountView.dataPtr ctx + PropOff.allowedCount)).toUInt64.toNat ≤ 8 ∧
    s'.readU32 (AccountView.dataPtr ctx + PropOff.magic) = MAGIC_MRET ∧
    s'.readU32 (AccountView.dataPtr ctx + PropOff.status) = 0 ∧
    s'.readU64 (AccountView.dataPtr ctx + PropOff.seq) = s.readU64 (ix.ptr + 24) ∧
    (∀ j : UInt64, j < (s.readU8 (ix.ptr + 1)).toUInt64 →
      QuoteLeg s s' (AccountView.dataPtr ctx) ix.ptr j) ∧
    readPubkey s' (AccountView.dataPtr ctx + PropOff.owner) =
      readPubkey s (AccountView.dataPtr ctx + PropOff.owner) ∧
    s'.readU64 (AccountView.dataPtr ctx + PropOff.halfSpreadBps) =
      s.readU64 (AccountView.dataPtr ctx + PropOff.halfSpreadBps) ∧
    s'.readU64 (AccountView.dataPtr ctx + PropOff.impactBps) =
      s.readU64 (AccountView.dataPtr ctx + PropOff.impactBps) ∧
    s'.readU64 (AccountView.dataPtr ctx + PropOff.maxFillQty) =
      s.readU64 (AccountView.dataPtr ctx + PropOff.maxFillQty) ∧
    s'.readU8 (AccountView.dataPtr ctx + PropOff.paused) =
      s.readU8 (AccountView.dataPtr ctx + PropOff.paused) ∧
    s'.readU8 (AccountView.dataPtr ctx + PropOff.allowedCount) =
      s.readU8 (AccountView.dataPtr ctx + PropOff.allowedCount) ∧
    (∀ i : UInt64, i.toNat < 8 →
      s'.readU64 (AccountView.dataPtr ctx + (PropOff.allowedMarkets + i * 8)) =
        s.readU64 (AccountView.dataPtr ctx + (PropOff.allowedMarkets + i * 8))) ∧
    (∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (AccountView.dataPtr ctx) 144 x → s'.mem x = s.mem x) := by
  unfold handlePropAmmQuote at hOk
  rw [do_bind_pure_ok_iff (PureM.parseIxOnly input)] at hOk
  rcases hOk with ⟨quad, hP, hOk⟩
  rw [hParse] at hP
  simp only [SvmStep.ok.injEq] at hP
  rcases hP with ⟨⟨rfl, rfl, rfl, rfl⟩, _⟩
  first | dsimp only at hOk | skip
  obtain ⟨hNIx, hOk⟩ := bind_require_ok hOk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hNIx
  rcases hNIx with ⟨hNGe, h80⟩
  obtain ⟨hND, hOk⟩ := bind_pureM_unit_ok (PureM.requireNonDup ctx PErr.aliasedAccounts) hOk
  have hMark : s.mem ctx = ABI.nonDupMarker :=
    ((AccountView.requireNonDup_ok_iff ctx PErr.aliasedAccounts s s).mp hND).1
  obtain ⟨bW, hIw, hOk⟩ := bind_pureM_ok (PureM.isWritable ctx) hOk
  obtain ⟨hbW, hOk⟩ := bind_require_ok hOk
  have hWritable := writableNz ctx hIw hbW
  obtain ⟨bO, hOw, hOk⟩ := bind_pureM_ok (PureM.pubkeyEq (AccountView.ownerPtr ctx) progId) hOk
  obtain ⟨hbO, hOk⟩ := bind_require_ok hOk
  have hProg := pkDecide hOw hbO
  obtain ⟨nLen, hDL, hOk⟩ := bind_pureM_ok (PureM.dataLen ctx) hOk
  obtain ⟨hLenEqB, hOk⟩ := bind_require_ok hOk
  have hDLV := dataLenEq ctx hDL
  have hLenEq : nLen = PropOff.size := beq_iff_eq.mp hLenEqB
  first | dsimp only at hOk | skip
  let d := AccountView.dataPtr ctx
  obtain ⟨mag, hMag, hOk⟩ := bind_pureM_ok (PureM.loadU32 d PropOff.magic) hOk
  obtain ⟨hMagB, hOk⟩ := bind_require_ok hOk
  have hMagV := (do_readU32_ok hMag).1
  obtain ⟨pau, hPau, hOk⟩ := bind_pureM_ok (PureM.loadU8 d PropOff.paused) hOk
  obtain ⟨hPauB, hOk⟩ := bind_require_ok hOk
  have hPauV := (do_readU8_ok hPau).1
  obtain ⟨kb, hKB, hOk⟩ := bind_pureM_ok (PureM.loadU8 ix.ptr 1) hOk
  have hKBV := (do_readU8_ok hKB).1
  first | dsimp only at hOk | skip
  let k := kb.toUInt64
  obtain ⟨hKB2, hOk⟩ := bind_require_ok hOk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hKB2
  rcases hKB2 with ⟨⟨hKGe, hKLe⟩, hFit⟩
  obtain ⟨nb, hNB, hOk⟩ := bind_pureM_ok (PureM.loadU8 d PropOff.allowedCount) hOk
  have hNBV := (do_readU8_ok hNB).1
  first | dsimp only at hOk | skip
  let nAl := nb.toUInt64
  obtain ⟨hAlB, hOk⟩ := bind_require_ok hOk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hAlB
  rcases hAlB with ⟨hAlGe, hAlLe⟩
  obtain ⟨seqv, hSeq, hOk⟩ := bind_pureM_ok (PureM.loadU64 ix.ptr 24) hOk
  have hSeqV := (do_readU64_ok hSeq).1
  obtain ⟨half, _, hOk⟩ := bind_pureM_ok (PureM.loadU64 d PropOff.halfSpreadBps) hOk
  obtain ⟨_, hOk⟩ := bind_require_ok hOk
  obtain ⟨maxFill, hMFLoad, hOk⟩ := bind_pureM_ok (PureM.loadU64 d PropOff.maxFillQty) hOk
  have hMF : maxFill = s.readU64 (d + PropOff.maxFillQty) := (do_readU64_ok hMFLoad).1
  first | dsimp only at hOk | skip
  have hGo : ∃ effLong effShort,
      (quoteBatchOffersLoop d ix.ptr effLong effShort maxFill nAl 0 k >>= fun _ =>
        storeU32 d PropOff.magic MAGIC_MRET >>= fun _ =>
          storeU32 d PropOff.status 0 >>= fun _ =>
            storeU64 d PropOff.seq seqv) s = .ok () s' := by
    rcases (do_ite_ok_iff ((k == 1) = true) _ _ () s s').mp hOk with ⟨_, hOk⟩ | ⟨_, hOk⟩
    · replace hOk := bind_pure_ok hOk
      first | dsimp only at hOk | skip
      exact ⟨half, half, hOk⟩
    · obtain ⟨ns, _, hOk⟩ := bind_pureM_ok
        (scan_pure ix.ptr k 0 maxFill ⟨0, 0⟩ ⟨0, 0⟩) hOk
      rcases ns with ⟨buyN, sellN⟩
      first | dsimp only at hOk | skip
      replace hOk := bind_pure_ok hOk
      rcases hSp : batchHalfSpreads half buyN sellN with ⟨effLong, effShort⟩
      rw [hSp] at hOk
      first | dsimp only at hOk | skip
      exact ⟨effLong, effShort, hOk⟩
  rcases hGo with ⟨effLong, effShort, hOk⟩
  rw [bind_ok_iff] at hOk
  rcases hOk with ⟨_, sR, hLoop, hOk⟩
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hd : d.toNat = ctx.toNat + 88 := by
    dsimp only [d, AccountView.dataPtr]
    rw [u64_add_toNat_noWrap (by rw [h88]; omega), h88]
  have hD : d.toNat + 272 ≤ 2 ^ 64 := by rw [hd]; omega
  have hAccD : ACC_MEM_LO.toNat ≤ d.toNat := by rw [hd]; omega
  have hk8 : k.toNat ≤ 8 := by
    dsimp only [k]
    simpa [show MAX_LEGS.toNat = 8 from rfl] using (UInt64.le_iff_toNat_le).mp hKLe
  have hk1 : 1 ≤ k.toNat := by
    dsimp only [k]
    have h1 : (1 : UInt64).toNat = 1 := rfl
    simpa [h1] using (UInt64.le_iff_toNat_le).mp hKGe
  have h48 : (48 : UInt64).toNat = 48 := rfl
  have h32n : (32 : UInt64).toNat = 32 := rfl
  have hmul : (k * 48).toNat = k.toNat * 48 := by
    rw [UInt64.toNat_mul, h48, Nat.mod_eq_of_lt (by have := k.toNat_lt; omega)]
  have hadd : ((32 : UInt64) + k * 48).toNat = 32 + k.toNat * 48 := by
    rw [u64_add_toNat_noWrap (by rw [hmul, h32n]; omega), hmul, h32n]
  have hLen : 32 + k.toNat * 48 ≤ ix.len.toNat := by
    have h := (UInt64.le_iff_toNat_le).mp hFit
    rwa [hadd] at h
  have hStk : 16 * k.toNat ≤ s.stackSp.toNat := by
    have h16k : 16 * k.toNat ≤ 128 := by omega
    exact Nat.le_trans h16k hLo
  have hQL := quote_loop d ix.ptr ix.len effLong effShort maxFill nAl k s
    hD hIxW hLen hDisj hAccD hIxA hk8 hMF
    0 s sR (Nat.zero_le _) hStk hHi (fun _ _ => rfl) hLoop
  rcases hQL with ⟨hFrQ, hLegs⟩
  replace hOk := bind_storeU32_ok hOk
  replace hOk := bind_storeU32_ok hOk
  replace hOk := bind_storeU64_ok hOk
  rcases (pure_ok_iff () () _ _).mp hOk with ⟨_, hS'⟩
  have hEq : s' = retHead sR d seqv := by rw [hS']; rfl
  have h16D : d.toNat + 16 ≤ 2 ^ 64 := by omega
  have hHead := retHead_spec sR d seqv h16D
  rw [hEq]
  have hAll : memEqOutside (retHead sR d seqv).mem s.mem
      (fun x => inSpanNat d 144 x ∨ x.toNat < STACK_MEM_HI.toNat) := by
    have hU := memEqOutside_trans_union hFrQ hHead.1
    apply memEqOutside_weaken hU
    intro x hx
    rcases hx with (hq | hs) | hh
    · left
      have hz : (0 : UInt64).toNat = 0 := rfl
      have h0 : ((0 : UInt64) * 16).toNat = 0 := by decide
      have h16 : (16 : UInt64).toNat = 16 := rfl
      have hAdd : (16 + (0 : UInt64) * 16).toNat = 16 := by
        rw [u64_add_toNat_noWrap (by rw [h0, h16]; omega), h0, h16]
      have hBase : (d + (16 + (0 : UInt64) * 16)).toNat = d.toNat + 16 := by
        rw [u64_add_toNat_noWrap (by rw [hAdd]; omega), hAdd]
      unfold inSpanNat at hq ⊢
      rw [hBase, hz] at hq
      omega
    · exact Or.inr hs
    · left; unfold inSpanNat at hh ⊢; omega
  have hN1 : 1 ≤ n.toNat := by
    have h1 : (1 : UInt64).toNat = 1 := rfl
    simpa [h1] using (UInt64.le_iff_toNat_le).mp hNGe
  have h80N : 80 ≤ ix.len.toNat := (UInt64.le_iff_toNat_le).mp h80
  have hAl1 : 1 ≤ nAl.toNat := by
    dsimp only [nAl]
    have h1 : (1 : UInt64).toNat = 1 := rfl
    simpa [h1] using (UInt64.le_iff_toNat_le).mp hAlGe
  have hAl8 : nAl.toNat ≤ 8 := by
    dsimp only [nAl]
    simpa [show MAX_LEGS.toNat = 8 from rfl] using (UInt64.le_iff_toNat_le).mp hAlLe
  have a144 := addN d PropOff.owner 144 rfl (by omega)
  have a176 := addN d PropOff.halfSpreadBps 176 rfl (by omega)
  have a184 := addN d PropOff.impactBps 184 rfl (by omega)
  have a192 := addN d PropOff.maxFillQty 192 rfl (by omega)
  have a200 := addN d PropOff.paused 200 rfl (by omega)
  have a201 := addN d PropOff.allowedCount 201 rfl (by omega)
  refine ⟨hMark, hWritable, hProg, ?_, ?_, ?_, hN1, h80N, ?_, ?_, ?_, ?_,
      hHead.2.1, hHead.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hDLV]; exact hLenEq
  · rw [← hMagV]; exact beq_iff_eq.mp hMagB
  · rw [← hPauV]; exact beq_iff_eq.mp hPauB
  · rw [← hKBV]; exact hk1
  · rw [← hKBV]; exact hk8
  · rw [← hNBV]; exact hAl1
  · rw [← hNBV]; exact hAl8
  · rw [hHead.2.2.2, ← hSeqV]
  · intro j hj
    have hjK : j < k := by
      dsimp only [k]
      rw [← hKBV] at hj
      exact hj
    have hjN : j.toNat < k.toNat := (UInt64.lt_iff_toNat_lt).mp hjK
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hm : (j * 16).toNat = j.toNat * 16 := by
      rw [UInt64.toNat_mul, h16, Nat.mod_eq_of_lt (by omega)]
    have hQB : (PropOff.quotesBase + j * 16).toNat = 16 + j.toNat * 16 := by
      have : PropOff.quotesBase.toNat = 16 := rfl
      rw [u64_add_toNat_noWrap (by rw [this, hm]; omega), this, hm]
    have hE : (d + (PropOff.quotesBase + j * 16)).toNat = d.toNat + 16 + j.toNat * 16 := by
      rw [u64_add_toNat_noWrap (by rw [hQB]; omega), hQB]; omega
    have h8a : ((PropOff.quotesBase + j * 16) + 8).toNat = (PropOff.quotesBase + j * 16).toNat + 8 :=
      u64_add_toNat_noWrap (by rw [hQB, h8]; omega)
    have hF : (d + ((PropOff.quotesBase + j * 16) + 8)).toNat =
        d.toNat + 16 + j.toNat * 16 + 8 := by
      rw [u64_add_toNat_noWrap (by rw [h8a, hQB]; omega), h8a, hQB]; omega
    have hRE : (retHead sR d seqv).readU64 (d + (PropOff.quotesBase + j * 16)) =
        sR.readU64 (d + (PropOff.quotesBase + j * 16)) :=
      readU64_eq_of_mem_eq_outside (by rw [hE]; omega) hHead.1 (fun x hx hIn => by
        unfold inSpan at hx; rw [h8] at hx; rw [hE] at hx
        unfold inSpanNat at hIn; omega)
    have hRF : (retHead sR d seqv).readU64 (d + ((PropOff.quotesBase + j * 16) + 8)) =
        sR.readU64 (d + ((PropOff.quotesBase + j * 16) + 8)) :=
      readU64_eq_of_mem_eq_outside (by rw [hF]; omega) hHead.1 (fun x hx hIn => by
        unfold inSpan at hx; rw [h8] at hx; rw [hF] at hx
        unfold inSpanNat at hIn; omega)
    have hLeg := hLegs j (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)) hjK
    unfold QuoteLeg at hLeg ⊢
    rw [hRE, hRF]
    exact hLeg
  · exact stablePk s (retHead sR d seqv) d (d + PropOff.owner) hAll hAccD
      (by rw [a144]; omega) (by rw [a144]; omega)
  · exact stableU64 s (retHead sR d seqv) d (d + PropOff.halfSpreadBps) hAll hAccD
      (by rw [a176]; omega) (by rw [a176]; omega)
  · exact stableU64 s (retHead sR d seqv) d (d + PropOff.impactBps) hAll hAccD
      (by rw [a184]; omega) (by rw [a184]; omega)
  · exact stableU64 s (retHead sR d seqv) d (d + PropOff.maxFillQty) hAll hAccD
      (by rw [a192]; omega) (by rw [a192]; omega)
  · exact stableU8 s (retHead sR d seqv) d (d + PropOff.paused) hAll hAccD (by rw [a200]; omega)
  · exact stableU8 s (retHead sR d seqv) d (d + PropOff.allowedCount) hAll hAccD
      (by rw [a201]; omega)
  · intro i hi
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hm : (i * 8).toNat = i.toNat * 8 := by
      rw [UInt64.toNat_mul, h8, Nat.mod_eq_of_lt (by omega)]
    have hSum : (PropOff.allowedMarkets + i * 8).toNat = 208 + i.toNat * 8 := by
      have : PropOff.allowedMarkets.toNat = 208 := rfl
      rw [u64_add_toNat_noWrap (by rw [this, hm]; omega), this, hm]
    have hA : (d + (PropOff.allowedMarkets + i * 8)).toNat = d.toNat + 208 + i.toNat * 8 := by
      rw [u64_add_toNat_noWrap (by rw [hSum]; omega), hSum]; omega
    exact stableU64 s (retHead sR d seqv) d _ hAll hAccD (by rw [hA]; omega) (by rw [hA]; omega)
  · intro x hxAcc hxOut
    exact hAll x (fun hor => by
      rcases hor with h | h
      · exact hxOut h
      · have := stack_lt_acc; omega)

end Percolator.Verify.TypedMatcherSpecs
