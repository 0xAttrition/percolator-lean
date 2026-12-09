import Percolator.InsuranceModule
import Percolator.Verify.TypedAdlSafety
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedInsuranceSpecs

namespace Percolator.Verify.TypedInsSlippageAndNoSat

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open InsuranceModule Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedAdlSafety (ceilDivN ceilDivN_le_of_le_mul le_ceilDivN_mul)

/-- Existing-pool minting and cash redemption, with `retained / scale` a lower
    bound on the pre-deposit cash fraction. -/
private theorem deposit_cash_floor {cash fronted total amount k retained scale : Nat}
    (hTotal : 0 < total) (hNav : 0 < cash + fronted) (hScale : 0 < scale)
    (hRetained : retained ≤ scale) (hBacking : (cash + fronted) * retained ≤ cash * scale)
    (hMint : k ≤ insDepositMintNat total (cash + fronted) amount) :
    let mint := insDepositMintNat total (cash + fronted) amount
    let payout := insWithdrawPayoutNat mint (cash + amount) (total + mint)
    (k * amount * retained) / ((k + 1) * scale) ≤ payout := by
  intro mint payout
  have hShares : 0 < total + mint := Nat.lt_of_lt_of_le hTotal (Nat.le_add_right _ _)
  have hMintDef : mint = amount * total / (cash + fronted) := by
    simp only [mint, insDepositMintNat, ite_eq_right (Nat.ne_of_gt hTotal), ite_eq_right (Nat.ne_of_gt hNav)]
  have hPayoutDef : payout = mint * (cash + amount) / (total + mint) := by
    simp only [payout, insWithdrawPayoutNat, ite_eq_right (Nat.ne_of_gt hShares)]
  have hMintRound : amount * total < (mint + 1) * (cash + fronted) := by
    rw [hMintDef]
    exact (floorMulDiv_exact_sandwich _ _ _ hNav).2
  have hPayoutRound : mint * (cash + amount) < (payout + 1) * (total + mint) := by
    rw [hPayoutDef]
    exact (floorMulDiv_exact_sandwich _ _ _ hShares).2
  have hPostMint : amount * (total + mint) ≤ (mint + 1) * (cash + fronted + amount) := by
    rw [Nat.mul_add amount, Nat.mul_add (mint + 1), Nat.mul_comm amount mint]
    exact Nat.add_le_add (Nat.le_of_lt hMintRound) (Nat.mul_le_mul_right amount (Nat.le_succ mint))
  have hPostBacking : (cash + fronted + amount) * retained ≤ (cash + amount) * scale := by
    rw [Nat.add_mul (cash + fronted) amount retained, Nat.add_mul cash amount scale]
    exact Nat.add_le_add hBacking (Nat.mul_le_mul_left amount hRetained)
  have hRatio : k * (mint + 1) ≤ mint * (k + 1) := by
    change k ≤ mint at hMint
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one, Nat.mul_comm k mint]
    exact Nat.add_le_add_left hMint _
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos (Nat.succ_pos k) hScale)).mpr
  apply Nat.lt_of_mul_lt_mul_right (a := total + mint)
  calc
    k * amount * retained * (total + mint) = k * (amount * (total + mint)) * retained := by ac_rfl
    _ ≤ k * ((mint + 1) * (cash + fronted + amount)) * retained :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hPostMint)
    _ = (k * (mint + 1)) * ((cash + fronted + amount) * retained) := by ac_rfl
    _ ≤ (mint * (k + 1)) * ((cash + amount) * scale) := Nat.mul_le_mul hRatio hPostBacking
    _ = (mint * (cash + amount)) * ((k + 1) * scale) := by ac_rfl
    _ < ((payout + 1) * (total + mint)) * ((k + 1) * scale) :=
      Nat.mul_lt_mul_of_pos_right hPayoutRound (Nat.mul_pos (Nat.succ_pos k) hScale)
    _ = (payout + 1) * ((k + 1) * scale) * (total + mint) := by ac_rfl

/-- With at least `k` minted shares, the payout is at least `k / (k + 1)`
    times the deposit's cash-backed amount, minus one cash atom. -/
theorem ins_deposit_exact_truncation_floor {cash fronted total amount maxFrontBps k : Nat}
    (hTotal : 0 < total) (hNav : 0 < cash + fronted)
    (hCap : fronted * 10_000 ≤ (cash + fronted) * maxFrontBps)
    (hMint : k ≤ insDepositMintNat total (cash + fronted) amount) :
    let mint := insDepositMintNat total (cash + fronted) amount
    let payout := insWithdrawPayoutNat mint (cash + amount) (total + mint)
    k * (10_000 - maxFrontBps) * amount - (k + 1) * 10_000 ≤ payout * (k + 1) * 10_000 := by
  intro mint payout
  have hBacking : (cash + fronted) * (10_000 - maxFrontBps) ≤ cash * 10_000 := by
    rw [Nat.mul_sub, Nat.add_mul]
    omega
  have hFloor := deposit_cash_floor hTotal hNav (by decide : 0 < (10_000 : Nat))
    (Nat.sub_le 10_000 maxFrontBps) hBacking hMint
  change (k * amount * (10_000 - maxFrontBps)) / ((k + 1) * 10_000) ≤ payout at hFloor
  have hRound := (Nat.div_lt_iff_lt_mul (Nat.mul_pos (Nat.succ_pos k) (by decide : 0 < (10_000 : Nat)))).mp
    (Nat.lt_succ_of_le hFloor)
  change _ < (payout + 1) * ((k + 1) * 10_000) at hRound
  rw [Nat.add_mul payout, Nat.one_mul, ← Nat.mul_assoc payout, Nat.mul_right_comm k amount] at hRound
  exact Nat.sub_le_iff_le_add.mpr (Nat.le_of_lt hRound)

open LeanSVM.Input TypedInsuranceSpecs in
/-- **On-chain `minShares` floor (compiled `InsuranceModule.handleDeposit`).** A successful deposit
    whose instruction carries the optional `minShares = k` (17+ bytes) into an initialized pool mints
    at least `k` shares, so the depositor's immediately withdrawable cash is at least
    `k / (k + 1)` of the `(10⁴ − maxFrontBps)/10⁴` cash floor minus one atom — enforced by the
    program, not by an off-chain check against a state the transaction may not run against. -/
theorem compiled_deposit_min_shares_floor {input : Ptr} {s s' : SvmState}
    (hSp : MathSpecs.StackRoom s 16) (h : InsuranceModule.handleDeposit input s = .ok () s') :
    ∃ (n : UInt64) (pool receipt owner dex mkt : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧
      AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
      (inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
       inAccMem (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 →
       spansDisjoint (AccountView.dataPtr receipt) InsRecOff.size (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 →
       17 ≤ ix.len.toNat →
       let amount := (s.readU64 (ix.ptr + 1)).toNat
       let k := (s.readU64 (ix.ptr + 9)).toNat
       let cash := (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat
       let fronted := (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
       let total := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
       let cap := (s.readU16 (AccountView.dataPtr mkt + MktOff.maxFrontBps)).toNat
       let minted := insDepositMintNat total (cash + fronted) amount
       let payout := insWithdrawPayoutNat minted (cash + amount) (total + minted)
       0 < total →
       k ≤ minted ∧ k * (10_000 - cap) * amount - (k + 1) * 10_000 ≤ payout * (k + 1) * 10_000) := by
  obtain ⟨n, pool, receipt, owner, dex, mkt, -, -, -, -, -, ix, progId,
    h0, -, -, c1, c2, c3, c4, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCap, hMintImp, -⟩ :=
    TypedInsuranceSpecs.compiled_deposit_pricing_and_cpi hSp h
  refine ⟨n, pool, receipt, owner, dex, mkt, ix, progId,
    h0, c1, c2, c3, c4, fun hRec hTot hDisj h17 => ?_⟩
  intro amount k cash fronted total cap minted payout hTotal
  obtain ⟨m, _, hGuard, hCase⟩ := hMintImp hRec hTot hDisj
  rcases hCase with ⟨hz, _⟩ | ⟨_, hNav, _, hmEq, _⟩
  · exact absurd (show total = 0 by change (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat = 0; rw [hz]; rfl) (Nat.ne_of_gt hTotal)
  · have hMintEq : minted = m.toNat := by
      change insDepositMintNat total (cash + fronted) amount = m.toNat
      rw [hmEq]
      have h1 : ¬ total = 0 := Nat.ne_of_gt hTotal
      have h2 : ¬ cash + fronted = 0 := Nat.ne_of_gt hNav
      unfold insDepositMintNat
      simp only [h1, h2, ↓reduceIte]
      rfl
    have hk : k ≤ minted := hMintEq ▸ hGuard h17
    exact ⟨hk, ins_deposit_exact_truncation_floor hTotal hNav hCap hk⟩

/-- Cash payout floors at 1,000 and 10,000 minted shares, for fronting caps of
    zero and 5,000 basis points. The mint factors are `1000 / 1001` and
    `10000 / 10001` before the final cash-atom rounding. -/
theorem ins_deposit_min_shares_bound {cash fronted total amount maxFrontBps : Nat}
    (hTotal : 0 < total) (hNav : 0 < cash + fronted)
    (hCap : fronted * 10_000 ≤ (cash + fronted) * maxFrontBps) :
    let mint := insDepositMintNat total (cash + fronted) amount
    let payout := insWithdrawPayoutNat mint (cash + amount) (total + mint)
    (maxFrontBps = 0 →
      (1_000 ≤ mint → 1_000 * amount / 1_001 ≤ payout) ∧
      (10_000 ≤ mint → 10_000 * amount / 10_001 ≤ payout)) ∧
    (maxFrontBps = 5_000 →
      (1_000 ≤ mint → 1_000 * amount / 2_002 ≤ payout) ∧
      (10_000 ≤ mint → 10_000 * amount / 20_002 ≤ payout)) := by
  intro mint payout
  constructor
  · intro hBps
    have hBacking : (cash + fronted) * 1 ≤ cash * 1 := by
      simp only [hBps, Nat.mul_zero] at hCap
      omega
    constructor <;> intro hMint <;>
      simpa only [Nat.mul_one] using
        deposit_cash_floor hTotal hNav (by decide) (Nat.le_refl 1) hBacking hMint
  · intro hBps
    have hBacking : (cash + fronted) * 1 ≤ cash * 2 := by
      rw [hBps, Nat.add_mul] at hCap
      omega
    constructor <;> intro hMint <;>
      simpa only [Nat.mul_one] using deposit_cash_floor hTotal hNav (by decide) (by decide) hBacking hMint

/-! ### Exact loss arithmetic -/

-- This is the denominator in the Typed NoSatLoss product bound.
local notation "D_PNL" => (POS_SCALE.toNat * K_SCALE.toNat)

private theorem maxRaw_priceDrift_below_max {rawB dK : Nat}
    (hRaw : rawB ≤ MAX_RAW.toNat) (hDrift : dK ≤ 18_446_744_073_709) :
    rawB * dK ≤ (UInt64.size - 2) * D_PNL :=
  calc
    rawB * dK ≤ MAX_RAW.toNat * 18_446_744_073_709 := Nat.mul_le_mul hRaw hDrift
    _ ≤ (UInt64.size - 2) * D_PNL := by decide

/-- The arithmetic obligation of Typed NoSatLoss at the full raw-basis cap.
    The drift bound is in K units, scaled by `POS_SCALE * K_SCALE`. -/
theorem noSatLoss_of_maxRaw_and_priceDrift {rawB dK : Nat}
    (hRaw : rawB ≤ MAX_RAW.toNat) (hDrift : dK ≤ 18_446_744_073_709) :
    rawB * dK ≤ (UInt64.size - 1) * D_PNL :=
  Nat.le_trans (maxRaw_priceDrift_below_max hRaw hDrift) (by decide)

/-- The full-cap drift bound is sharp for the Typed NoSatLoss inequality. -/
theorem noSatLoss_maxRaw_priceDrift_iff {dK : Nat} :
    (∀ rawB ≤ MAX_RAW.toNat, rawB * dK ≤ (UInt64.size - 1) * D_PNL) ↔
      dK ≤ 18_446_744_073_709 := by
  constructor
  · intro h
    have hCap := h MAX_RAW.toNat (Nat.le_refl _)
    rw [Nat.mul_comm] at hCap
    exact (Nat.le_div_iff_mul_le (by decide : 0 < MAX_RAW.toNat)).mpr hCap
  · intro hDrift _ hRaw
    exact noSatLoss_of_maxRaw_and_priceDrift hRaw hDrift

/-- Under the `ADL_MIN` ratio bound `rawB ≤ 1000 * oi`, this is the exact
    product threshold for a uniform loss bound. It also applies at `oi = 0`
    and throughout `oi ≤ MAX_OI`. -/
theorem noSatLoss_adl_oiDrift_iff {oi dK : Nat} :
    (∀ rawB ≤ 1_000 * oi, rawB * dK ≤ (UInt64.size - 1) * D_PNL) ↔
      oi * dK ≤ 184_467_440_737_095_516_150_000_000 := by
  change _ ↔ oi * dK ≤ ((UInt64.size - 1) * D_PNL) / 1_000
  rw [Nat.le_div_iff_mul_le (by decide : 0 < (1_000 : Nat))]
  constructor
  · intro h
    simpa only [Nat.mul_assoc, Nat.mul_comm _ 1_000] using h (1_000 * oi) (Nat.le_refl _)
  · intro h rawB hRaw
    calc
      rawB * dK ≤ (1_000 * oi) * dK := Nat.mul_le_mul_right _ hRaw
      _ = (oi * dK) * 1_000 := by ac_rfl
      _ ≤ (UInt64.size - 1) * D_PNL := h

/-- The market notional is `ceil(oi * markPrice / POS_SCALE)`, as in the Core
    cap. The absolute drift limit applies at `MAX_RAW`. Under the `ADL_MIN`
    ratio bound, a drift of at most 18.44% of the mark price in K units also
    guarantees exact ceiling division below `u64::MAX`. -/
theorem noSatLoss_concrete_bounds {oi markPrice : Nat} {rawB dK loss : UInt64} {s t : SvmState}
    (hNotional : ceilDivN (oi * markPrice) POS_SCALE.toNat ≤ MAX_MKT_NOTIONAL.toNat)
    (hBounds : (rawB.toNat ≤ MAX_RAW.toNat ∧ dK.toNat ≤ 18_446_744_073_709) ∨
      (rawB.toNat ≤ 1_000 * oi ∧ dK.toNat * 10_000 ≤ markPrice * K_SCALE.toNat * 1_844))
    (sp : StackRoom s 8) (run : mulDiv64CeilSat rawB dK (POS_SCALE * K_SCALE) s = .ok loss t) :
    loss.toNat = ceilDivN (rawB.toNat * dK.toNat) D_PNL ∧ loss < 0xFFFFFFFFFFFFFFFF := by
  have hProduct : rawB.toNat * dK.toNat ≤ (UInt64.size - 2) * D_PNL := by
    rcases hBounds with ⟨hRaw, hAbs⟩ | ⟨hRaw, hRel⟩
    · exact maxRaw_priceDrift_below_max hRaw hAbs
    · have hNotionalMul : oi * markPrice ≤ MAX_MKT_NOTIONAL.toNat * POS_SCALE.toNat :=
        Nat.le_trans (le_ceilDivN_mul (by decide : 0 < POS_SCALE.toNat))
          (Nat.mul_le_mul_right _ hNotional)
      apply Nat.le_of_mul_le_mul_right (c := 10_000) _ (by decide)
      calc
        rawB.toNat * dK.toNat * 10_000 ≤ (1_000 * oi) * (markPrice * K_SCALE.toNat * 1_844) := by
          rw [Nat.mul_assoc rawB.toNat]
          exact Nat.mul_le_mul hRaw hRel
        _ = (oi * markPrice) * (1_000 * K_SCALE.toNat * 1_844) := by ac_rfl
        _ ≤ (MAX_MKT_NOTIONAL.toNat * POS_SCALE.toNat) * (1_000 * K_SCALE.toNat * 1_844) :=
          Nat.mul_le_mul_right _ hNotionalMul
        _ ≤ (UInt64.size - 2) * D_PNL * 10_000 := by decide
  have hCeil := ceilDivN_le_of_le_mul (by decide : 0 < D_PNL) hProduct
  have hBelow : ceilDivN (rawB.toNat * dK.toNat) D_PNL < UInt64.size - 1 :=
    Nat.lt_of_le_of_lt hCeil (by decide)
  obtain ⟨hLoss, _⟩ := mulDiv64CeilSat_spec (by decide) sp run
  change loss.toNat = min (UInt64.size - 1) (ceilDivN (rawB.toNat * dK.toNat) D_PNL) at hLoss
  rw [Nat.min_eq_right (Nat.le_of_lt hBelow)] at hLoss
  exact ⟨hLoss, UInt64.lt_iff_toNat_lt.mpr (hLoss.symm ▸ hBelow)⟩

#print axioms ins_deposit_exact_truncation_floor
#print axioms ins_deposit_min_shares_bound
#print axioms compiled_deposit_min_shares_floor
#print axioms noSatLoss_of_maxRaw_and_priceDrift
#print axioms noSatLoss_maxRaw_priceDrift_iff
#print axioms noSatLoss_adl_oiDrift_iff
#print axioms noSatLoss_concrete_bounds

end Percolator.Verify.TypedInsSlippageAndNoSat
