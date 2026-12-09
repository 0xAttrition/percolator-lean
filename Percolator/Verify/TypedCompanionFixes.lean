import Percolator.Verify.TypedKernelSpecs
import Percolator.Layout
import LeanSVM.Verify
import Percolator.Matcher
import Percolator.OracleAdapter
import Percolator.PercolatorVault
import Percolator.RewardModule
import Percolator.EwmaOracle
import LeanSVM.Verify.Token2022Specs
import Percolator.LimitMatcher
import LeanSVM.Verify.DoStep

namespace Percolator.Verify.TypedCompanionFixes

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep
open Percolator.OracleAdapter

/-! ### Notional-weighted discount -/

/-- The matched portion of either side gets half the base spread. Integer rounding
    can only reduce the discount, including when the side total is zero. -/
theorem matcher_notional_weighted_discount_bound (B S h : Nat) (isBuy : Bool) :
    let sideTotal := if isBuy then B else S
    let discount := Matcher.notionalDiscountNat h (min B S) sideTotal
    discount ≤ h / 2 ∧
    (B = S → 0 < B → discount = h / 2) ∧
    discount * sideTotal ≤ (h / 2) * min B S := by
  dsimp only [Matcher.notionalDiscountNat]
  let total := if isBuy then B else S
  change ((h / 2) * min B S) / total ≤ h / 2 ∧
    (B = S → 0 < B → ((h / 2) * min B S) / total = h / 2) ∧
    ((h / 2) * min B S) / total * total ≤ (h / 2) * min B S
  have hMatched : min B S ≤ total := by
    cases isBuy
    · exact Nat.min_le_right _ _
    · exact Nat.min_le_left _ _
  refine ⟨?_, ?_, Nat.div_mul_le_self _ _⟩
  · by_cases hZero : total = 0
    · simp [hZero]
    · exact (Nat.div_le_iff_le_mul (Nat.pos_of_ne_zero hZero)).2 (by
        have hMul := Nat.mul_le_mul_left (h / 2) hMatched
        omega)
  · intro hEq hPos
    subst S
    have hTotal : total = B := by cases isBuy <;> rfl
    rw [hTotal, Nat.min_self, Nat.mul_div_cancel _ hPos]

theorem matcher_one_atom_opposite (h : Nat) (hBps : h ≤ 10_000) :
    Matcher.notionalDiscountNat h (min 1_000_000 1) 1_000_000 = 0 := by
  change ((h / 2) * 1) / 1_000_000 = 0
  apply Nat.div_eq_of_lt
  omega

/-! #### Arithmetic used by the executable quote path -/

private def notionalValue (n : Matcher.Notional) : Nat :=
  n.hi.toNat * 2 ^ 64 + n.lo.toNat

private theorem mulHiNat (a b : UInt64) :
    (Core.Kernels.mulHi64 a b).toNat = a.toNat * b.toNat / 2 ^ 64 :=
  Core.Kernels.Specs.mulHi64_spec a b

private theorem notional_compare (a b : Matcher.Notional) :
    a.le b = true ↔ notionalValue a ≤ notionalValue b := by
  unfold Matcher.Notional.le notionalValue
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj]
  have := a.lo.toNat_lt
  have := b.lo.toNat_lt
  omega

private theorem notional_scale (a : Matcher.Notional) (factor : UInt64)
    (fits : notionalValue a * factor.toNat < 2 ^ 128) :
    notionalValue (a.scale factor) = notionalValue a * factor.toNat := by
  let loProduct := a.lo.toNat * factor.toNat
  let hiProduct := a.hi.toNat * factor.toNat
  have heq : notionalValue a * factor.toNat = hiProduct * 2 ^ 64 + loProduct := by
    simp only [notionalValue, Nat.add_mul, hiProduct, loProduct]
    rw [Nat.mul_right_comm a.hi.toNat]
  rw [heq] at fits
  have hHi : hiProduct < 2 ^ 64 := by omega
  have hAdd : hiProduct + loProduct / 2 ^ 64 < 2 ^ 64 := by omega
  have hHiWord : (a.hi * factor).toNat = hiProduct := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt hHi]
  unfold Matcher.Notional.scale notionalValue
  rw [u64_add_toNat_noWrap (by rw [hHiWord, mulHiNat]; exact hAdd), hHiWord, mulHiNat,
    UInt64.toNat_mul]
  change (hiProduct + loProduct / 2 ^ 64) * 2 ^ 64 + loProduct % 2 ^ 64 = notionalValue a * factor.toNat
  rw [heq]
  have hSplit := Nat.div_add_mod loProduct (2 ^ 64)
  omega

private theorem notional_add_product (a : Matcher.Notional) (qty mark : UInt64)
    (fits : notionalValue a + qty.toNat * mark.toNat < 2 ^ 128) :
    notionalValue (a.addProduct qty mark) = notionalValue a + qty.toNat * mark.toNat := by
  let product := qty.toNat * mark.toNat
  let low := product % 2 ^ 64
  let high := product / 2 ^ 64
  have splitProduct : 2 ^ 64 * high + low = product := Nat.div_add_mod _ _
  have hLow : (qty * mark).toNat = low := UInt64.toNat_mul _ _
  let lo := (a.lo + qty * mark).toNat
  have hLo : lo = (a.lo.toNat + low) % 2 ^ 64 := by
    dsimp only [lo]
    rw [UInt64.toNat_add, hLow]
  have hCarry : (if a.lo + qty * mark < a.lo then (1 : UInt64) else 0).toNat =
      (a.lo.toNat + low) / 2 ^ 64 := by
    have hLowLt : low < 2 ^ 64 := Nat.mod_lt _ (by decide)
    have hWord := a.lo.toNat_lt
    by_cases h : a.lo + qty * mark < a.lo
    · rw [ite_eq_left h]
      have hc : lo < a.lo.toNat := UInt64.lt_iff_toNat_lt.mp h
      change 1 = _
      omega
    · rw [ite_eq_right h]
      have hc : a.lo.toNat ≤ lo := Nat.le_of_not_gt (fun ht => h (UInt64.lt_iff_toNat_lt.mpr ht))
      change 0 = _
      omega
  have highWord : (Core.Kernels.mulHi64 qty mark).toNat = high := mulHiNat qty mark
  have hWide : a.hi.toNat + high + (a.lo.toNat + low) / 2 ^ 64 < 2 ^ 64 := by
    change a.hi.toNat * 2 ^ 64 + a.lo.toNat + product < 2 ^ 128 at fits
    omega
  have hUpper : (a.hi + Core.Kernels.mulHi64 qty mark).toNat = a.hi.toNat + high := by
    rw [u64_add_toNat_noWrap (by rw [highWord]; omega), highWord]
  unfold Matcher.Notional.addProduct notionalValue
  simp only [UInt64.lt_iff_toNat_lt] at hCarry ⊢
  rw [u64_add_toNat_noWrap (by rw [hUpper, hCarry]; exact hWide), hUpper, hCarry]
  change (a.hi.toNat + high + (a.lo.toNat + low) / 2 ^ 64) * 2 ^ 64 + lo =
    a.hi.toNat * 2 ^ 64 + a.lo.toNat + product
  rw [hLo]
  have hSplit := Nat.div_add_mod (a.lo.toNat + low) (2 ^ 64)
  omega

private theorem searchDiscount_correct
    (side numerator : Matcher.Notional) (limit : UInt64) (q : Nat)
    (limitBound : limit.toNat ≤ 5000) (qBound : q ≤ limit.toNat)
    (accept : ∀ candidate : UInt64, candidate.toNat ≤ limit.toNat →
      ((side.scale candidate).le numerator = true ↔ candidate.toNat ≤ q)) :
    ∀ (n : Nat) (discount bit : UInt64), bit.toNat = 2 ^ n → bit.toNat ≤ 4096 →
      discount.toNat ≤ q → q < discount.toNat + 2 * bit.toNat →
      (Matcher.searchDiscount side numerator limit discount bit).toNat = q := by
  intro n
  induction n with
  | zero =>
    intro discount bit bitValue _ lower upper
    have hb : bit = 1 := UInt64.toNat_inj.mp bitValue
    subst bit
    rw [Matcher.searchDiscount]
    have hNext : (discount + 1).toNat = discount.toNat + 1 := u64_add_toNat_noWrap (by
      change discount.toNat + 1 < 2 ^ 64
      omega)
    by_cases fit : (discount + 1).toNat ≤ q
    · have hLimit := Nat.le_trans fit qBound
      have hAccept := (accept _ hLimit).2 fit
      simp only [show (1 : UInt64) > 0 by decide, ↓reduceDIte, UInt64.le_iff_toNat_le,
        hLimit, decide_true, hAccept, Bool.true_and, ↓reduceIte]
      change (Matcher.searchDiscount side numerator limit (discount + 1) 0).toNat = q
      rw [Matcher.searchDiscount]
      simp only [show ¬ (0 : UInt64) > 0 by decide, ↓reduceDIte]
      rw [hNext]
      change q < discount.toNat + 2 at upper
      omega
    · have reject : ¬ ((discount + 1) ≤ limit && (side.scale (discount + 1)).le numerator) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le]
        exact fun ⟨hLimit, hAccept⟩ => fit ((accept _ hLimit).1 hAccept)
      simp only [show (1 : UInt64) > 0 by decide, ↓reduceDIte, reject, Bool.false_eq_true, ↓reduceIte]
      change (Matcher.searchDiscount side numerator limit discount 0).toNat = q
      rw [Matcher.searchDiscount]
      simp only [show ¬ (0 : UInt64) > 0 by decide, ↓reduceDIte]
      omega
  | succ n ih =>
    intro discount bit bitValue bitBound lower upper
    have hBit : bit > 0 := UInt64.lt_iff_toNat_lt.mpr (by
      change 0 < bit.toNat
      rw [bitValue]
      exact Nat.pow_pos (by decide))
    have halfValue : (bit / 2).toNat = 2 ^ n := by
      rw [UInt64.toNat_div, bitValue, Nat.pow_succ, show (2 : UInt64).toNat = 2 by rfl,
        Nat.mul_div_cancel _ (by decide)]
    have halfBound : (bit / 2).toNat ≤ 4096 := by
      rw [UInt64.toNat_div]
      exact Nat.le_trans (Nat.div_le_self _ _) bitBound
    have hNext : (discount + bit).toNat = discount.toNat + bit.toNat :=
      u64_add_toNat_noWrap (by omega)
    have hTwice : bit.toNat = 2 * (bit / 2).toNat := by
      rw [halfValue, bitValue, Nat.pow_succ, Nat.mul_comm]
    rw [Matcher.searchDiscount]
    simp only [hBit, ↓reduceDIte]
    by_cases fit : (discount + bit).toNat ≤ q
    · have hLimit := Nat.le_trans fit qBound
      have hAccept := (accept _ hLimit).2 fit
      simp only [UInt64.le_iff_toNat_le, hLimit, decide_true, hAccept, Bool.true_and, ↓reduceIte]
      exact ih _ _ halfValue halfBound fit (by omega)
    · have reject : ¬ ((discount + bit) ≤ limit && (side.scale (discount + bit)).le numerator) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le]
        exact fun ⟨hLimit, hAccept⟩ => fit ((accept _ hLimit).1 hAccept)
      simp only [reject, Bool.false_eq_true, ↓reduceIte]
      exact ih _ _ halfValue halfBound lower (by omega)

/-- The executable bps search computes the same floor as the natural-number
    specification. The operands here are the original two-word notionals. -/
theorem matcher_searchDiscount_exact (side matched : Matcher.Notional) (halfSp : UInt64)
    (sidePositive : 0 < notionalValue side)
    (matchedBound : notionalValue matched ≤ notionalValue side)
    (spreadBound : halfSp.toNat ≤ 10_000)
    (wideBound : notionalValue side * 5000 < 2 ^ 128) :
    (Matcher.searchDiscount side (matched.scale (halfSp / 2)) (halfSp / 2) 0 4096).toNat =
      Matcher.notionalDiscountNat halfSp.toNat (notionalValue matched) (notionalValue side) := by
  let half := halfSp / 2
  let q := Matcher.notionalDiscountNat halfSp.toNat (notionalValue matched) (notionalValue side)
  have hHalf : half.toNat = halfSp.toNat / 2 := rfl
  have hHalfBound : half.toNat ≤ 5000 := by omega
  have hNumerator : notionalValue (matched.scale half) = half.toNat * notionalValue matched := by
    rw [notional_scale, Nat.mul_comm]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul matchedBound hHalfBound) wideBound
  have hQ : q ≤ half.toNat := by
    unfold q Matcher.notionalDiscountNat
    rw [← hHalf]
    apply (Nat.div_le_iff_le_mul sidePositive).2
    have hMul := Nat.mul_le_mul_left half.toNat matchedBound
    omega
  have hAccept (candidate : UInt64) (bounded : candidate.toNat ≤ half.toNat) :
      (side.scale candidate).le (matched.scale half) = true ↔ candidate.toNat ≤ q := by
    rw [notional_compare, notional_scale side candidate, hNumerator]
    · unfold q Matcher.notionalDiscountNat
      rw [← hHalf, Nat.le_div_iff_mul_le sidePositive, Nat.mul_comm (notionalValue side)]
    · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_trans bounded hHalfBound)) wideBound
  exact searchDiscount_correct side (matched.scale half) half q hHalfBound hQ hAccept
    12 0 4096 rfl (by decide) (Nat.zero_le q) (by change q < 8192; omega)

/-! ### Hybrid carry gate -/

theorem basePublicationId_pure (feed : AccountView) (feedType : UInt8) :
    PureM (basePublicationId feed feedType) := by
  unfold basePublicationId
  repeat first
    | apply PureM.ite <;> intro _
    | apply PureM.loadU64
    | apply PureM.bind (PureM.loadU32 _ _) <;> intro _
    | apply PureM.pure

theorem prepareHybridBase_pure (adp mkt feed percProg : AccountView) (adpLen curSlot : UInt64)
    (feedType : UInt8) (baseValid : Bool) :
    PureM (prepareHybridBase adp mkt feed percProg adpLen curSlot feedType baseValid) := by
  unfold prepareHybridBase requireHybridFallback
  repeat first
    | apply PureM.ite <;> intro _
    | apply PureM.bind (PureM.require _ _) <;> intro _
    | apply PureM.bind (PureM.loadU64 _ _) <;> intro _
    | apply PureM.bind (PureM.pubkeyEq _ _) <;> intro _
    | apply PureM.bind (PureM.dataLen _) <;> intro _
    | apply PureM.bind (basePublicationId_pure _ _) <;> intro _
    | apply PureM.pure

/-- The executed fallback guard rejects an expired carry before any continuation
    can run, regardless of the continuation's CPI handler or its writes. -/
private theorem hybrid_fallback_guard_expired {α : Type}
    (curSlot lastValidBaseSlot horizon : UInt64) (s : SvmState)
    (continueCrank : Unit → SolanaM α)
    (expired : curSlot.toNat - lastValidBaseSlot.toNat > horizon.toNat) :
    (requireHybridFallback curSlot lastValidBaseSlot horizon >>= continueCrank) s =
      .err OErr.feedStale s := by
  have hOrder : lastValidBaseSlot ≤ curSlot :=
    UInt64.le_iff_toNat_le.mpr (by omega)
  have hAge : ¬ curSlot - lastValidBaseSlot ≤ horizon := by
    intro hLe
    have hNat := UInt64.le_iff_toNat_le.mp hLe
    rw [UInt64.toNat_sub_of_le _ _ hOrder] at hNat
    omega
  simp [requireHybridFallback, hAge, SolanaM.require, Bind.bind, SolanaM.bind, SolanaM.fail]

/-- The carry branch reads the validated market's horizon and the adapter's
    persisted base clock. The caller supplies the rest of the crank as the
    continuation, so rejection leaves the CPI trace and market bytes intact. -/
theorem oracleAdapter_hybrid_ah_horizon_bounded {α : Type}
    (adp mkt feed percProg : AccountView) (curSlot : UInt64) (feedType : UInt8)
    (baseValid : Bool) (s : SvmState) (continueCrank : UInt64 → SolanaM α)
    (ownerOk : pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg) s = .ok true s)
    (sizeOk : AccountView.dataLen mkt s = .ok MktOff.size s)
    (noNewBase : baseValid = false ∨ ∃ id,
      basePublicationId feed feedType s = .ok id s ∧
      id ≠ 0xffffffffffffffff ∧
      id + 1 ≤ s.readU64 (AccountView.dataPtr adp + AdpOff.lastBaseId))
    (expired : curSlot.toNat -
        (s.readU64 (AccountView.dataPtr adp + AdpOff.lastValidBaseSlot)).toNat >
        (s.readU64 (AccountView.dataPtr mkt + MktOff.maxStaleness)).toNat) :
    (prepareHybridBase adp mkt feed percProg AdpOff.hybridSize curSlot feedType baseValid >>=
        continueCrank) s = .err OErr.feedStale s := by
  have hReject : prepareHybridBase adp mkt feed percProg AdpOff.hybridSize curSlot feedType
      false s = .err OErr.feedStale s := by
    unfold prepareHybridBase
    by_cases hId : s.readU64 (AccountView.dataPtr adp + AdpOff.lastBaseId) = 0
    · simp [Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.fail, SolanaM.pure,
        loadU64, rawLoadU64, hId]
    · have hAge := hybrid_fallback_guard_expired curSlot
        (s.readU64 (AccountView.dataPtr adp + AdpOff.lastValidBaseSlot))
        (s.readU64 (AccountView.dataPtr mkt + MktOff.maxStaleness)) s
        (fun _ => pure (0 : UInt64)) expired
      simp [Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure,
        loadU64, rawLoadU64, hId, ownerOk, sizeOk]
      exact hAge
  have hPrepare : prepareHybridBase adp mkt feed percProg AdpOff.hybridSize curSlot
      feedType baseValid s = .err OErr.feedStale s := by
    rcases noNewBase with hInvalid | ⟨id, hRead, hId, hOld⟩
    · rwa [hInvalid]
    · cases baseValid
      · exact hReject
      · have hNotNew : ¬ id + 1 > s.readU64 (AccountView.dataPtr adp + AdpOff.lastBaseId) := by
          intro hNew
          have hLt := UInt64.lt_iff_toNat_lt.mp hNew
          have hLe := UInt64.le_iff_toNat_le.mp hOld
          omega
        unfold prepareHybridBase at hReject ⊢
        simp [Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, loadU64, rawLoadU64] at hReject
        simpa [Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, loadU64, rawLoadU64,
          hRead, hId, hNotNew] using hReject
  simp only [Bind.bind, SolanaM.bind, hPrepare]

/-- Carries and quote-only changes yield the zero sentinel. The post-CPI commit
    leaves all adapter state unchanged for that sentinel. -/
theorem oracleAdapter_carry_preserves_base_clock (aData : Ptr) (curSlot : UInt64) (s : SvmState) :
    commitBasePublication aData 0 curSlot s = .ok () s := by
  simp [commitBasePublication, Pure.pure, SolanaM.pure]

/-- Only the appended hybrid state may be written by the post-CPI commit. -/
theorem commitBasePublication_preserves_config
    {aData : Ptr} {newId curSlot off : UInt64} {s s' : SvmState}
    (committed : commitBasePublication aData newId curSlot s = .ok () s')
    (fits : aData.toNat + AdpOff.hybridSize.toNat < 2 ^ 64)
    (config : off.toNat < AdpOff.size.toNat) :
    s'.mem (aData + off) = s.mem (aData + off) := by
  by_cases hId : newId = 0
  · subst newId
    rw [oracleAdapter_carry_preserves_base_clock] at committed
    cases committed
    rfl
  · unfold commitBasePublication at committed
    simp only [bne_iff_ne, ite_eq_left hId] at committed
    obtain ⟨u, mid, hSlot, hIdWrite⟩ := (do_bind_ok_iff ..).mp committed
    cases u
    have hMid := (storeU64_ok_iff ..).mp hSlot
    have hEnd := (storeU64_ok_iff ..).mp hIdWrite
    have hLegacy : AdpOff.size.toNat = 312 := rfl
    have hHybrid : AdpOff.hybridSize.toNat = 328 := rfl
    have hSlotOff : AdpOff.lastValidBaseSlot.toNat = 312 := rfl
    have hIdOff : AdpOff.lastBaseId.toNat = 320 := rfl
    have hOff := u64_add_toNat_noWrap (a := aData) (b := off) (by omega)
    have hSlotAddr := u64_add_toNat_noWrap (a := aData) (b := AdpOff.lastValidBaseSlot) (by omega)
    have hIdAddr := u64_add_toNat_noWrap (a := aData) (b := AdpOff.lastBaseId) (by omega)
    rw [hEnd, hMid, mem_writeU64_outside_span _ _ _ _ (by omega),
      mem_writeU64_outside_span _ _ _ _ (by omega)]
    all_goals unfold inSpan; omega

/-! ### Fresh vault receipt authorization -/

private theorem vaultNonDup_pure (acc : AccountView) :
    PureM (PercolatorVault.requireNonDup acc) :=
  PureM.bind (PureM.rawLoadU8 _) fun _ => PureM.require _ _

private theorem vaultAccountCheck_pure (vault : AccountView) (progId : Ptr) :
    PureM (PercolatorVault.checkPvVault vault progId) := by
  unfold PercolatorVault.checkPvVault
  apply PureM.bind (PureM.pubkeyEq _ _)
  intro
  apply PureM.seqRight (PureM.require _ _)
  apply PureM.bind (PureM.dataLen _)
  intro
  apply PureM.seqRight (PureM.require _ _)
  apply PureM.bind (PureM.loadU32 _ _)
  intro
  exact PureM.require _ _

private theorem vaultTokenProgramCheck_pure (tokProg : AccountView) :
    PureM (PercolatorVault.checkSplTokenProg tokProg) := by
  unfold PercolatorVault.checkSplTokenProg
  apply PureM.bind (PureM.loadU64 _ _)
  intro
  apply PureM.bind (PureM.loadU64 _ _)
  intro
  apply PureM.bind (PureM.loadU64 _ _)
  intro
  apply PureM.bind (PureM.loadU64 _ _)
  intro
  exact PureM.require _ _

/-- Successful fresh initialization of the actual deposit handler implies that
    its second account signed in the incoming state. Both account identity and
    fresh magic are tied to the handler's own parser and receipt cursor. -/
theorem percolatorVault_fresh_receipt_requires_signer
    {input : Ptr} {s s' : SvmState}
    {n : UInt64} {vault receipt : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (parsed : parseIxOnly input s = .ok (n, vault, ix, progId) s)
    (cursor : AccountView.nextCursor vault s = .ok receipt s)
    (fresh : s.readU32 (AccountView.dataPtr receipt + PercolatorVault.PvRecOff.magic) = 0)
    (success : PercolatorVault.handleDepositVault input s = .ok () s') :
    AccountView.isSigner receipt s = .ok true s := by
  unfold PercolatorVault.handleDepositVault at success
  obtain ⟨⟨n', vault', ix', progId'⟩, hParse, run⟩ :=
    (do_bind_pure_ok_iff (PureM.parseIxOnly input) ..).mp success
  rw [parsed] at hParse
  cases hParse
  obtain ⟨_, run⟩ := (do_require_bind_ok ..).mp run
  obtain ⟨receipt', hCursor, run⟩ := (do_bind_pure_ok_iff (PureM.nextCursor _) ..).mp run
  rw [cursor] at hCursor
  cases hCursor
  obtain ⟨depositor, _, run⟩ := (do_bind_pure_ok_iff (PureM.nextCursor _) ..).mp run
  obtain ⟨depositorTok, _, run⟩ := (do_bind_pure_ok_iff (PureM.nextCursor _) ..).mp run
  obtain ⟨dex, _, run⟩ := (do_bind_pure_ok_iff (PureM.nextCursor _) ..).mp run
  obtain ⟨vaultPfl, _, run⟩ := (do_bind_pure_ok_iff (PureM.nextCursor _) ..).mp run
  obtain ⟨mint, _, run⟩ := (do_bind_pure_ok_iff (PureM.nextCursor _) ..).mp run
  obtain ⟨dexVault, _, run⟩ := (do_bind_pure_ok_iff (PureM.nextCursor _) ..).mp run
  obtain ⟨tokProg, _, run⟩ := (do_bind_pure_ok_iff (PureM.nextCursor _) ..).mp run
  obtain ⟨percProg, _, run⟩ := (do_bind_pure_ok_iff (PureM.nextCursor _) ..).mp run
  repeat first
    | obtain ⟨_, _, run⟩ := (do_bind_pure_ok_iff (vaultNonDup_pure _) ..).mp run
    | obtain ⟨_, _, run⟩ := (do_bind_pure_ok_iff (PureM.isSigner depositor) ..).mp run
    | obtain ⟨_, _, run⟩ := (do_bind_pure_ok_iff (PureM.isWritable _) ..).mp run
    | obtain ⟨_, _, run⟩ := (do_bind_pure_ok_iff (vaultAccountCheck_pure _ _) ..).mp run
    | obtain ⟨_, _, run⟩ := (do_bind_pure_ok_iff (PureM.pubkeyEq _ _) ..).mp run
    | obtain ⟨_, _, run⟩ := (do_bind_pure_ok_iff (vaultTokenProgramCheck_pure _) ..).mp run
    | obtain ⟨_, _, run⟩ := (do_bind_pure_ok_iff (PureM.loadU64 _ _) ..).mp run
    | obtain ⟨_, _, run⟩ := (do_bind_pure_ok_iff (PureM.dataLen _) ..).mp run
    | obtain ⟨_, run⟩ := (do_require_bind_ok ..).mp run
  obtain ⟨rMagic, hRead, run⟩ := (do_bind_pure_ok_iff (PureM.loadU32 _ _) ..).mp run
  have hZero : rMagic = 0 := (do_readU32_ok hRead).1.trans fresh
  simp only [hZero, beq_self_eq_true, ↓reduceIte] at run
  obtain ⟨signer, hSigner, run⟩ := (do_bind_pure_ok_iff (PureM.isSigner _) ..).mp run
  have hTrue := ((do_require_bind_ok ..).mp run).1
  rwa [hTrue] at hSigner

#print axioms matcher_notional_weighted_discount_bound
#print axioms matcher_one_atom_opposite
#print axioms notional_add_product
#print axioms matcher_searchDiscount_exact
#print axioms oracleAdapter_hybrid_ah_horizon_bounded
#print axioms oracleAdapter_carry_preserves_base_clock
#print axioms commitBasePublication_preserves_config
#print axioms percolatorVault_fresh_receipt_requires_signer

/-! ### Grok F3/F6/F7/F8 companion guards -/

/-- **F7:** `computeVirtBidsU64` never saturates: success ⇒ the exact `ceil(Q·r/10^6)` is `≤ MAX_VIRT_BIDS`
    (over-cap inputs are rejected with `PErr.invalidParams` instead of inflating `quotePaid`). -/
theorem rewardModule_virtBids_rejects_overcap (p r v : UInt64) (s s' : SvmState)
    (h : RewardModule.computeVirtBidsU64 p r s = .ok v s') : v ≤ RewardModule.MAX_VIRT_BIDS := by
  unfold RewardModule.computeVirtBidsU64 at h
  split at h
  · svm_peel_all h
    rw [bind_ok_iff] at h
    obtain ⟨w, s1, _, h⟩ := h
    svm_peel_all h
    cases h; exact hg
  · dsimp only at h
    rw [bind_ok_iff] at h
    obtain ⟨w, s1, _, h⟩ := h
    svm_peel_all h
    cases h; exact hg

theorem oracleAdapter_maxOracleStaleness_rejects_extremes :
    OracleAdapter.MAX_ORACLE_STALENESS = MAX_STALENESS ∧
    ¬ (200_000 ≤ OracleAdapter.MAX_ORACLE_STALENESS) ∧
    ¬ (0xFFFFFFFFFFFFFFFF ≤ OracleAdapter.MAX_ORACLE_STALENESS) := by decide

/-- **F6:** a successful `CrankTrailing` read `status == STATUS_ACTIVE` from the pinned market
    (resolved / wind-down markets are rejected with `PErr.invalidStatus`). -/
theorem limitMatcher_crankTrailing_requires_active (input : Ptr) (s s' : SvmState)
    (h : LimitMatcher.handleCrankTrailing input s = .ok () s') :
    ∃ (ctx mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s1 : SvmState),
      parseStrict2 input PErr.aliasedAccounts s = .ok (ctx, mkt, ix, progId) s1 ∧
      s1.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE := by
  unfold LimitMatcher.handleCrankTrailing at h
  rw [bind_ok_iff] at h
  obtain ⟨⟨ctx, mkt, ix, progId⟩, s1, hParse, h⟩ := h
  dsimp only at h
  svm_peel_all h
  exact ⟨ctx, mkt, ix, progId, s1, hParse, by assumption⟩

/-- **F8:** a successful `checkAmmNoCustomFeedLoop` at slot `i` implies `1 ≤ maxFeedAge ≤ 300`
    (the canonical `OracleAmmMatcher` `InitOracleAmm` range). -/
theorem percolatorVault_ammSlot_feedAge_bounded (mcData : Ptr) (i mcCount : UInt64) (s s' : SvmState)
    (h : PercolatorVault.checkAmmNoCustomFeedLoop mcData i mcCount s = .ok () s') (hi : i < mcCount) :
    let sPtr := mcData + OracleAmmMatcher.AmmOff.slotsBase + i * OracleAmmMatcher.AmmOff.slotStride
    1 ≤ s.readU64 (sPtr + OracleAmmMatcher.AmmSlotOff.maxFeedAge) ∧
    s.readU64 (sPtr + OracleAmmMatcher.AmmSlotOff.maxFeedAge) ≤ 300 := by
  rw [PercolatorVault.checkAmmNoCustomFeedLoop] at h
  simp only [hi, dite_true] at h
  svm_peel_all h
  exact ⟨hg.1.2, hg.2⟩

private theorem getClockSlotAndTs_ok {slot ts : UInt64} {s s' : SvmState}
    (h : getClockSlotAndTs s = .ok (slot, ts) s') :
    slot = s.slot ∧ ts = s.unixTimestamp := by
  unfold getClockSlotAndTs at h
  obtain ⟨buf, sAlloc, hAlloc, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨_, rfl⟩ := (stackAlloc_ok_iff _ _ _ _).mp hAlloc
  obtain ⟨rc, sClock, hClock, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hRc, h⟩ := bind_require_ok h
  have hZero : rc = 0 := beq_iff_eq.mp hRc
  subst rc
  have hBuf : buf ≠ 0 := by
    intro hNull
    rw [hNull, (sysGetClock_spec 0 _).1 rfl] at hClock
    cases hClock
  have hValid : buf.toNat < ACC_MEM_LO.toNat ∧ buf.toNat % 8 = 0 := by
    by_cases hBad : buf.toNat ≥ ACC_MEM_LO.toNat ∨ buf.toNat % 8 ≠ 0
    · rw [sysGetClock_abort buf _ hBad] at hClock
      cases hClock
    · omega
  obtain ⟨sWritten, hWritten, hSlot, _, _, _, hTs⟩ :=
    (sysGetClock_spec buf { s with stackSp := buf }).2 hBuf hValid.1 hValid.2
  rw [hWritten] at hClock
  injection hClock with _ hState
  rw [← hState] at h
  svm_peel_all h
  rw [UInt64.add_zero, hSlot, hTs] at h
  have ⟨hPair, _⟩ := (pure_ok_iff _ _ _ _).mp h
  exact ⟨congrArg Prod.fst hPair, congrArg Prod.snd hPair⟩

private theorem parseOracleFeed_pyth_fresh (feed : AccountView) (ek eo ef : Ptr) (pinFid : Bool)
    (maxAge curSlot curTs : UInt64) (quote : UInt64 × UInt64) (s s' : SvmState)
    (h : parseOracleFeed feed ek eo ef FEED_PYTH_V2 pinFid false maxAge curSlot curTs s = .ok quote s') :
    let pubTime := s.readU64 (AccountView.dataPtr feed + PythOff.publishTime)
    (pubTime >>> 63) = 0 ∧ (curTs >>> 63) = 0 ∧
    ((pubTime ≤ curTs ∧ curTs - pubTime ≤ maxAge) ∨
      (curTs < pubTime ∧ pubTime - curTs ≤ 30)) ∧
    s.readU64 (AccountView.dataPtr feed + PythOff.postedSlot) ≤ curSlot := by
  unfold parseOracleFeed at h
  simp only [show (FEED_PYTH_V2 == FEED_CUSTOM) = false by decide, beq_self_eq_true,
    Bool.false_eq_true, ↓reduceIte] at h
  svm_peel_all h
  cases pinFid <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> svm_peel_all h
  all_goals
    have hFresh : ¬ _ := fun hStale => do_fail_ne_ok _ _ _ _ (hg hStale)
    simpa only [Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq, decide_eq_true_eq, Bool.not_eq_false, and_assoc] using hFresh

open EwmaOracle in
/-- Successful settlement requires an active market (F2) and a strict parse at the smaller configured age
    limit (F1). For Pyth V2, the published timestamp must be fresh against the clock's Unix timestamp,
    including the parser's 30-second tolerance for future timestamps. -/
theorem ewmaOracle_triggerSettle_requires_active_and_fresh_pyth (input : Ptr) (s s' : SvmState)
    (h : EwmaOracle.handleTriggerSettle input s = .ok () s') :
    ∃ (n : UInt64) (cfg mkt settleFeed : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (sClock sFeed : SvmState) (quote : UInt64 × UInt64),
      let d := AccountView.dataPtr cfg
      let feedKind := sClock.readU8 (d + EwoOff.settleFeedKind)
      let flags := sClock.readU8 (d + EwoOff.flags)
      let settleMaxAge := sClock.readU64 (d + EwoOff.settleMaxAge)
      let maxFeedAge := sClock.readU64 (d + EwoOff.maxFeedAge)
      let maxAge := min settleMaxAge maxFeedAge
      let pubTime := sClock.readU64 (AccountView.dataPtr settleFeed + PythOff.publishTime)
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok settleFeed s ∧
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
      getClockSlotAndTs s = .ok (s.slot, s.unixTimestamp) sClock ∧
      parseOracleFeed settleFeed (d + EwoOff.settleFeed) (d + EwoOff.settleFeedOwner)
        (d + EwoOff.settleFeedId) feedKind ((flags &&& FLAG_PIN_SETTLE_FID) != 0) false
        maxAge s.slot s.unixTimestamp sClock = .ok quote sFeed ∧
      (feedKind = FEED_PYTH_V2 →
        (pubTime >>> 63) = 0 ∧ (s.unixTimestamp >>> 63) = 0 ∧
        ((pubTime ≤ s.unixTimestamp ∧ s.unixTimestamp - pubTime ≤ maxAge) ∨
          (s.unixTimestamp < pubTime ∧ pubTime - s.unixTimestamp ≤ 30)) ∧
        sClock.readU64 (AccountView.dataPtr settleFeed + PythOff.postedSlot) ≤ s.slot) := by
  unfold EwmaOracle.handleTriggerSettle at h
  rw [do_bind_pure_ok_iff (PureM.parseIxOnly input)] at h
  obtain ⟨⟨n, cfg, ix, progId⟩, hParse, h⟩ := h
  dsimp only at h
  obtain ⟨_, h⟩ := bind_require_ok h
  rw [do_bind_pure_ok_iff (PureM.nextCursor cfg)] at h
  obtain ⟨mkt, hMkt, h⟩ := h
  rw [do_bind_pure_ok_iff (PureM.nextCursor mkt)] at h
  obtain ⟨settleFeed, hFeed, h⟩ := h
  svm_peel_all h
  have hActive : s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE := hg
  obtain ⟨⟨curSlot, curTs⟩, sClock, hClock, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨rfl, rfl⟩ := getClockSlotAndTs_ok hClock
  dsimp only at h
  svm_peel_all h
  obtain ⟨quote, sFeed, hOracle, _⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have minAge (a b : UInt64) : (if a < b then a else b) = min a b := by
    by_cases hLt : a < b
    · simp only [hLt, ↓reduceIte, UInt64.min_def, UInt64.le_of_lt hLt]
    · by_cases hEq : a = b
      · subst b
        simp [UInt64.min_def]
      · have hLe : ¬ a ≤ b := fun h => hLt (UInt64.lt_of_le_of_ne h hEq)
        simp only [hLt, hLe, ↓reduceIte, UInt64.min_def]
  rw [minAge] at hOracle
  refine ⟨n, cfg, mkt, settleFeed, ix, progId, sClock, sFeed, quote,
    hParse, hMkt, hFeed, hActive, hClock, hOracle, ?_⟩
  intro hPyth
  rw [hPyth] at hOracle
  exact parseOracleFeed_pyth_fresh _ _ _ _ _ _ _ _ _ _ _ hOracle

private theorem rejectMintExt_ok {tm len : UInt64} {ty : UInt16} {s s' : SvmState}
    (h : RewardModule.rejectMintExt tm len ty s = .ok () s') :
    s' = s ∧ LeanSVM.Token2022.findExtensionOffset tm len ty s = .ok 0 s := by
  unfold RewardModule.rejectMintExt at h
  obtain ⟨off, s1, hf, hr⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs1 : s1 = s := (LeanSVM.Verify.Token2022Specs.findExtensionOffset_ok_iff.mp hf).1
  rw [hs1] at hf hr
  obtain ⟨hc, hs⟩ := bind_require_ok (f := fun _ => (pure () : SolanaM Unit)) (by simpa using hr)
  have : off = 0 := by simpa using hc
  subst this
  have e : s' = s := by
    simp [pure, SolanaM.pure] at hs
    first | exact hs | exact hs.symm
  exact ⟨e, hs1 ▸ hf⟩

private theorem rejectMintExt_bind {tm len : UInt64} {ty : UInt16} {β : Type} {f : Unit → SolanaM β}
    {r : β} {s s' : SvmState}
    (h : (RewardModule.rejectMintExt tm len ty >>= f) s = .ok r s') :
    LeanSVM.Token2022.findExtensionOffset tm len ty s = .ok 0 s ∧ f () s = .ok r s' := by
  obtain ⟨u, s1, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  cases u
  obtain ⟨rfl, hf⟩ := rejectMintExt_ok h1
  exact ⟨hf, h2⟩

/-- **F3:** a successful `RewardModule.checkToken2022MintTlv` is state-preserving, rejects the
    multisig length `355`, and found none of the unsafe extension types (via the verified
    `LeanSVM.Token2022.findExtensionOffset` walk, which itself rejects unknown types `> 28` and bad
    tails). `TransferFeeConfig (1)` is intentionally absent from the list. -/
theorem rewardModule_token2022_rejects_unsafe_extensions (tm len : UInt64) (s s' : SvmState)
    (h : RewardModule.checkToken2022MintTlv tm len s = .ok () s') :
    s' = s ∧ len ≠ 355 ∧
    ∀ ty ∈ [3, 4, 6, 9, 10, 12, 14, 16, 24, 25, 26, 28],
      LeanSVM.Token2022.findExtensionOffset tm len ty s = .ok 0 s := by
  unfold RewardModule.checkToken2022MintTlv at h
  obtain ⟨hc, h⟩ := bind_require_ok h
  obtain ⟨h3, h⟩ := rejectMintExt_bind h
  obtain ⟨h4, h⟩ := rejectMintExt_bind h
  obtain ⟨h6, h⟩ := rejectMintExt_bind h
  obtain ⟨h9, h⟩ := rejectMintExt_bind h
  obtain ⟨h10, h⟩ := rejectMintExt_bind h
  obtain ⟨h12, h⟩ := rejectMintExt_bind h
  obtain ⟨h14, h⟩ := rejectMintExt_bind h
  obtain ⟨h16, h⟩ := rejectMintExt_bind h
  obtain ⟨h24, h⟩ := rejectMintExt_bind h
  obtain ⟨h25, h⟩ := rejectMintExt_bind h
  obtain ⟨h26, h⟩ := rejectMintExt_bind h
  obtain ⟨rfl, h28⟩ := rejectMintExt_ok h
  refine ⟨rfl, by simpa using hc, ?_⟩
  intro ty hty
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- **V1:** a successful `SetVaultMatcher` only binds an OracleAmm ctx pinned to the vault's own
    portfolio: the 6th account's `ctx.lpPfl` equals the 3rd account's key, which is
    `vault.vaultPortfolio`. -/
theorem percolatorVault_setVaultMatcher_pins_lpPfl (input : Ptr) (s s' : SvmState)
    (h : PercolatorVault.handleSetVaultMatcher input s = .ok () s') :
    ∃ (n : UInt64) (vault payer vaultPfl vaultAuthPda percProg mc : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr) (s1 : SvmState),
      parseIxOnly input s = .ok (n, vault, ix, progId) s1 ∧
      AccountView.nextCursor vault s1 = .ok payer s1 ∧
      AccountView.nextCursor payer s1 = .ok vaultPfl s1 ∧
      AccountView.nextCursor vaultPfl s1 = .ok vaultAuthPda s1 ∧
      AccountView.nextCursor vaultAuthPda s1 = .ok percProg s1 ∧
      AccountView.nextCursor percProg s1 = .ok mc s1 ∧
      readPubkey s1 (AccountView.keyPtr vaultPfl) =
        readPubkey s1 (AccountView.dataPtr vault + PercolatorVault.PvOff.vaultPortfolio) ∧
      readPubkey s1 (AccountView.dataPtr mc + OracleAmmMatcher.AmmOff.lpPfl) =
        readPubkey s1 (AccountView.keyPtr vaultPfl) := by
  unfold PercolatorVault.handleSetVaultMatcher at h
  rw [bind_ok_iff] at h
  obtain ⟨⟨n, vault, ix, progId⟩, s1, hParse, h⟩ := h
  dsimp only at h
  svm_peel_all h
  unfold PercolatorVault.checkPvVault at h
  svm_peel_all h
  refine ⟨n, vault, ?payer, ?pfl, ?auth, ?pp, ?mc, ix, progId, s1, hParse, ?c1, ?c2, ?c3, ?c4, ?c5, ?e1, ?e2⟩
  case c1 => assumption
  case c2 => assumption
  case c3 => assumption
  case c4 => assumption
  case c5 => assumption
  case e1 => assumption
  case e2 => assumption

#print axioms rewardModule_virtBids_rejects_overcap
#print axioms oracleAdapter_maxOracleStaleness_rejects_extremes
#print axioms limitMatcher_crankTrailing_requires_active
#print axioms percolatorVault_ammSlot_feedAge_bounded
#print axioms percolatorVault_setVaultMatcher_pins_lpPfl
#print axioms ewmaOracle_triggerSettle_requires_active_and_fresh_pyth
#print axioms rewardModule_token2022_rejects_unsafe_extensions

end Percolator.Verify.TypedCompanionFixes
