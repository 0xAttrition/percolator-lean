/-
  Percolator.Verify.ChainPnlSolventRefreshed
  **Non-Flat Gap C (`§2.C`) & Round-5 `maxFront5000` Generic Bounty Arithmetic**:

  Extends `Percolator.Verify.ChainPnlSolvent` beyond flat (`oi = 0`) states:
  1. **Refreshed-Snapshot Zero-Loss at Arbitrary Standing `OI > 0`**:
     Whenever all live legs on `mktKey` have `entryK = kSide` (e.g., after cranking `Op 10`
     across active legs, with NO requirement that traders close or `oi = 0`), unrealized PnL
     sums to `0`, so `ChainMktPnlSolventInv` + `ChainMktPotMutex` proves:
       - `acctMktInsFronted m = 0` (100% of insurance fronting already repaid),
       - `acctMktTotalPosPnl m ≤ acctMktRealizedPool m` (100% 1:1 winner pot covered),
       - `acctMktCumRepaid m = acctMktCumFronted m`,
       - `I_0 * S_N ≤ I_N * S_0` and `∀ sh, (sh * I_0) / S_0 ≤ (sh * I_N) / S_N` (exact multi-LP zero loss!).
  2. **Unrefreshed / Mid-Flight Backing Bound (`F_N > 0`, `OI > 0`)**:
     Even when legs are unrefreshed and `insFronted > 0`, `realizedPool = 0` and
     `(totalPosPnl + insFronted) * D_PNL ≤ unrealLong + unrealShort`: every fronted dollar
     is 100% backed by live unrealized loser debts on-chain.
  3. **Round-5 `maxFrontBps ≤ 5000` Instantaneous 50% Floor & Repaid Zero-Loss**:
     At ANY state (even unrefreshed, `F_N > 0`, `OI > 0`), `I_0 * S_N ≤ 2 * I_N * S_0`,
     and whenever `F_N = 0` (flat OR refreshed), `I_0 * S_N ≤ I_N * S_0` and per-share value
     never drops.

  Pure Lean 4 kernel: `[propext, Classical.choice, Quot.sound]` ONLY —
  0 `sorry`, 0 warnings, 0 heartbeat bumps.
-/
import Percolator.Verify.ChainPnlSolvent

namespace Percolator.Verify.ChainPnlSolvent

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum
open Percolator Percolator.Verify Percolator.Verify.Spec

/-- **Refreshed-side unrealized PnL vanishes (`legSideUnrealInt_zero_of_entryK_eq_kSide_all`)**:
    When every live leg on `(mktKey, side)` has `entryK = kSide`, the side's signed unrealized
    PnL sum is identically `0` regardless of how large standing `rawBasis` / `OI` is. -/
theorem legSideUnrealInt_zero_of_entryK_eq_kSide_all
    {df : DeploymentFacts} {c : Chain} {mktKey : Pubkey} {pflKeys : List Pubkey}
    {side : UInt8} {kSide : Nat}
    (hRef : ∀ pKey ∈ pflKeys, ∀ p, c.accts pKey = some p →
      isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey →
      ∀ i < MAX_LEGS.toNat,
        acctLegActive p i ≠ 0 → acctLegMarket p i = mktKey → acctLegSide p i = side →
        (acctLegEntryK p i).toNat = kSide) :
    sumChainLegsInt (legSideUnrealInt df c mktKey side kSide) MAX_LEGS.toNat pflKeys = 0 := by
  apply sumChainLegsInt_zero_of_all_zero
  intro k hk i hi
  unfold legSideUnrealInt
  cases hGet : c.accts k with
  | none => rfl
  | some p =>
    by_cases hC : (isLiveDexPflBool df p && acctLegActive p i != 0 &&
        acctLegMarket p i == mktKey && acctLegSide p i == side) = true
    · simp only [hC, ↓reduceIte]
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hC
      obtain ⟨⟨⟨hL, hA⟩, hM⟩, hS⟩ := hC
      obtain ⟨hLive, hDex⟩ := isLiveDexPflBool_eq_true_iff.mp hL
      have hK := hRef k hk p hGet hLive hDex i hi hA hM hS
      rw [hK]
      simp
    · simp only [hC, Bool.false_eq_true, ↓reduceIte]

/-- **Refreshed active market pool covers `totalPosPnl + insFronted` at arbitrary `OI > 0`**:
    No flat (`oi = 0`) hypothesis needed! -/
theorem active_refreshed_market_pool_ge_totPnl_plus_fronted
    {df : DeploymentFacts} {c : Chain} {mktKey : Pubkey} {pflKeys : List Pubkey} {m : ChainAcct}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hMkt : c.accts mktKey = some m) (hLive : isLiveMktAcct df.percProgId m)
    (hDex : acctMktDex m = df.dexKey) (hAct : acctMktStatus m = STATUS_ACTIVE)
    (hRefL : ∀ pKey ∈ pflKeys, ∀ p, c.accts pKey = some p →
      isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey →
      ∀ i < MAX_LEGS.toNat,
        acctLegActive p i ≠ 0 → acctLegMarket p i = mktKey → acctLegSide p i = SIDE_LONG →
        (acctLegEntryK p i).toNat = (acctMktKLong m).toNat)
    (hRefS : ∀ pKey ∈ pflKeys, ∀ p, c.accts pKey = some p →
      isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey →
      ∀ i < MAX_LEGS.toNat,
        acctLegActive p i ≠ 0 → acctLegMarket p i = mktKey → acctLegSide p i = SIDE_SHORT →
        (acctLegEntryK p i).toNat = (acctMktKShort m).toNat) :
    (acctMktTotalPosPnl m).toNat + (acctMktInsFronted m).toNat ≤ (acctMktRealizedPool m).toNat ∧
    (acctMktTotalPosPnl m).toNat ≤ (acctMktRealizedPool m).toNat := by
  obtain ⟨_, _, hBody⟩ := hInv
  obtain ⟨_, _, _, _, _, _, _, hSolv⟩ := hBody m hMkt hLive hDex hAct
  have hUnL0 := legSideUnrealInt_zero_of_entryK_eq_kSide_all hRefL
  have hUnS0 := legSideUnrealInt_zero_of_entryK_eq_kSide_all hRefS
  rw [hUnL0, hUnS0] at hSolv
  exact gap4_zero_unreal_implies_pool_ge_totPnl_plus_fronted
    (acctMktRealizedPool m).toNat (acctMktInsFronted m).toNat (acctMktTotalPosPnl m).toNat
    D_PNL D_PNL_pos (by omega)

/-- **Refreshed active market (`entryK = kSide`, arbitrary `OI > 0`) has `insFronted = 0`,
    full 1:1 winner pot coverage, exact `cumRepaid = cumFronted`, and zero insurance loss.** -/
theorem active_refreshed_market_zero_fronted_full_pot_and_ins_noloss
    {df : DeploymentFacts} {c : Chain} {mktKey : Pubkey} {pflKeys : List Pubkey} {m : ChainAcct}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hMkt : c.accts mktKey = some m) (hLive : isLiveMktAcct df.percProgId m)
    (hDex : acctMktDex m = df.dexKey) (hAct : acctMktStatus m = STATUS_ACTIVE)
    (hRefL : ∀ pKey ∈ pflKeys, ∀ p, c.accts pKey = some p →
      isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey →
      ∀ i < MAX_LEGS.toNat,
        acctLegActive p i ≠ 0 → acctLegMarket p i = mktKey → acctLegSide p i = SIDE_LONG →
        (acctLegEntryK p i).toNat = (acctMktKLong m).toNat)
    (hRefS : ∀ pKey ∈ pflKeys, ∀ p, c.accts pKey = some p →
      isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey →
      ∀ i < MAX_LEGS.toNat,
        acctLegActive p i ≠ 0 → acctLegMarket p i = mktKey → acctLegSide p i = SIDE_SHORT →
        (acctLegEntryK p i).toNat = (acctMktKShort m).toNat)
    (hMutex : ChainMktPotMutex df.percProgId m)
    (hCounter : ChainMktFrontCounterInv df.percProgId m)
    (ins0 insFronted0 deposits withdrawals : Nat)
    (hCon : (acctMktInsurance m).toNat + (acctMktInsFronted m).toNat + withdrawals ≥
      ins0 + insFronted0 + deposits)
    (hF0 : insFronted0 = 0) (hW : withdrawals = 0) :
    acctMktInsFronted m = 0 ∧
    (acctMktTotalPosPnl m).toNat ≤ (acctMktRealizedPool m).toNat ∧
    acctMktCumRepaid m = acctMktCumFronted m ∧
    (acctMktInsurance m).toNat ≥ ins0 := by
  have ⟨hSum, hGap4⟩ := active_refreshed_market_pool_ge_totPnl_plus_fronted
    hInv hMkt hLive hDex hAct hRefL hRefS
  have hFrontNat0 : (acctMktInsFronted m).toNat = 0 := by
    rcases hMutex hLive with hP | hF
    · rw [hP, UInt64.toNat_zero] at hSum; omega
    · rw [hF, UInt64.toNat_zero]
  have hFront0 : acctMktInsFronted m = 0 := UInt64.toNat_inj.mp hFrontNat0
  have hCnt : acctMktInsFronted m + acctMktCumRepaid m = acctMktCumFronted m :=
    hCounter hLive (Or.inl hAct)
  rw [hFront0, UInt64.zero_add] at hCnt
  have hIns : (acctMktInsurance m).toNat ≥ ins0 :=
    ins_noloss_at_5000_when_fronted_repaid
      ins0 insFronted0 (acctMktInsurance m).toNat (acctMktInsFronted m).toNat
      deposits withdrawals hCon hF0 hFrontNat0 hW
  exact ⟨hFront0, hGap4, hCnt, hIns⟩

/-- **Multi-LP Non-Flat Refreshed Zero-Loss Per Share (`active_refreshed_multi_lp_zero_loss_per_share`)**:
    Closes Gap C (`§2.C`): at ANY refreshed active snapshot (`entryK = kSide`, arbitrary standing
    `OI > 0` without ever closing or going flat), `insFronted = 0`, `totalPosPnl ≤ realizedPool`,
    `I_0 * S_N ≤ I_N * S_0`, and every LP share `sh` has non-decreasing exact redemption value
    `(sh * I_0) / S_0 ≤ (sh * I_N) / S_N`. -/
theorem active_refreshed_multi_lp_zero_loss_per_share
    {df : DeploymentFacts} {c : Chain} {mktKey : Pubkey} {pflKeys : List Pubkey} {mN : ChainAcct}
    {I0 S0 SN : Nat}
    (hS0 : 0 < S0) (hSN : 0 < SN)
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hMN : c.accts mktKey = some mN) (hLN : isLiveMktAcct df.percProgId mN)
    (hDexN : acctMktDex mN = df.dexKey) (hActN : acctMktStatus mN = STATUS_ACTIVE)
    (hRefL : ∀ pKey ∈ pflKeys, ∀ p, c.accts pKey = some p →
      isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey →
      ∀ i < MAX_LEGS.toNat,
        acctLegActive p i ≠ 0 → acctLegMarket p i = mktKey → acctLegSide p i = SIDE_LONG →
        (acctLegEntryK p i).toNat = (acctMktKLong mN).toNat)
    (hRefS : ∀ pKey ∈ pflKeys, ∀ p, c.accts pKey = some p →
      isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey →
      ∀ i < MAX_LEGS.toNat,
        acctLegActive p i ≠ 0 → acctLegMarket p i = mktKey → acctLegSide p i = SIDE_SHORT →
        (acctLegEntryK p i).toNat = (acctMktKShort mN).toNat)
    (hMutexN : ChainMktPotMutex df.percProgId mN)
    (hNav : I0 * SN ≤ ((acctMktInsurance mN).toNat + (acctMktInsFronted mN).toNat) * S0) :
    acctMktInsFronted mN = 0 ∧
    (acctMktTotalPosPnl mN).toNat ≤ (acctMktRealizedPool mN).toNat ∧
    I0 * SN ≤ (acctMktInsurance mN).toNat * S0 ∧
    ∀ sh : Nat, (sh * I0) / S0 ≤ (sh * (acctMktInsurance mN).toNat) / SN := by
  have ⟨hSum, hPot⟩ := active_refreshed_market_pool_ge_totPnl_plus_fronted
    hInv hMN hLN hDexN hActN hRefL hRefS
  have hFrontNat0 : (acctMktInsFronted mN).toNat = 0 := by
    rcases hMutexN hLN with hP | hF
    · rw [hP, UInt64.toNat_zero] at hSum; omega
    · rw [hF, UInt64.toNat_zero]
  have hFront0 : acctMktInsFronted mN = 0 := UInt64.toNat_inj.mp hFrontNat0
  have hKey : I0 * SN ≤ (acctMktInsurance mN).toNat * S0 := by
    rw [hFrontNat0, Nat.add_zero] at hNav
    exact hNav
  exact ⟨hFront0, hPot, hKey, fun sh =>
    calc (sh * I0) / S0
      = sh * I0 * SN / (S0 * SN) := (Nat.mul_div_mul_right (sh * I0) S0 hSN).symm
    _ ≤ sh * (acctMktInsurance mN).toNat * S0 / (S0 * SN) :=
      Nat.div_le_div_right (by
        calc sh * I0 * SN = sh * (I0 * SN) := Nat.mul_assoc _ _ _
        _ ≤ sh * ((acctMktInsurance mN).toNat * S0) := Nat.mul_le_mul_left sh hKey
        _ = sh * (acctMktInsurance mN).toNat * S0 := (Nat.mul_assoc _ _ _).symm)
    _ = sh * (acctMktInsurance mN).toNat / SN := by
      rw [Nat.mul_comm (sh * (acctMktInsurance mN).toNat) S0]
      exact Nat.mul_div_mul_left _ SN hS0⟩

/-- **Unrefreshed / Mid-Flight Backing Bound (`active_unrefreshed_fronted_backed_by_unrealized_losses`)**:
    At ANY unrefreshed active state with `insFronted > 0` (`OI > 0`), `realizedPool = 0` and
    `(totalPosPnl + insFronted) * D_PNL ≤ unrealLong + unrealShort`: every single fronted
    dollar is strictly backed by on-chain unrealized loser debts awaiting `Op 10` refresh. -/
theorem active_unrefreshed_fronted_backed_by_unrealized_losses
    {df : DeploymentFacts} {c : Chain} {mktKey : Pubkey} {pflKeys : List Pubkey} {m : ChainAcct}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hMkt : c.accts mktKey = some m) (hLive : isLiveMktAcct df.percProgId m)
    (hDex : acctMktDex m = df.dexKey) (hAct : acctMktStatus m = STATUS_ACTIVE)
    (hMutex : ChainMktPotMutex df.percProgId m)
    (hFrontPos : 0 < (acctMktInsFronted m).toNat) :
    acctMktRealizedPool m = 0 ∧
    (((acctMktTotalPosPnl m).toNat : Int) + (acctMktInsFronted m).toNat) * D_PNL ≤
      sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_LONG (acctMktKLong m).toNat) MAX_LEGS.toNat pflKeys +
      sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_SHORT (acctMktKShort m).toNat) MAX_LEGS.toNat pflKeys := by
  have hPool : acctMktRealizedPool m = 0 := by
    rcases hMutex hLive with h | h
    · exact h
    · exfalso; rw [h, UInt64.toNat_zero] at hFrontPos; omega
  have ⟨_, _, _, _, _, _, _, hSolv⟩ := hInv.2.2 m hMkt hLive hDex hAct
  rw [hPool, UInt64.toNat_zero] at hSolv
  exact ⟨hPool, by omega⟩

/-- **Round-5 `maxFrontBps ≤ 5000` Instantaneous Floor & Repaid Per-Share Zero-Loss**:
    At ANY active state (even unrefreshed with `OI > 0` and `F_N > 0`), `maxFrontBps ≤ 5000`
    guarantees `I_0 * S_N ≤ 2 * I_N * S_0` (at least 50% of initial per-share backing is
    immediately liquid cash in `I_N`, with the rest backed by recoverable `F_N`); and
    whenever `F_N = 0` (at any flat OR refreshed state), `I_0 * S_N ≤ I_N * S_0` and
    `(sh * I_0) / S_0 ≤ (sh * I_N) / S_N`. -/
theorem maxFront5000_bounty_not_claimable_arith
    {maxFrontBps I0 S0 IN FN SN : Nat}
    (hBps : maxFrontBps ≤ 5000) (hS0 : 0 < S0) (hSN : 0 < SN)
    (hNav : I0 * SN ≤ (IN + FN) * S0)
    (hCap : FN * 10_000 ≤ (IN + FN) * maxFrontBps) :
    I0 * SN ≤ 2 * IN * S0 ∧
    (FN = 0 → I0 * SN ≤ IN * S0 ∧ ∀ sh : Nat, (sh * I0) / S0 ≤ (sh * IN) / SN) := by
  have hFNleIN : FN ≤ IN := by
    have h2 : (IN + FN) * maxFrontBps ≤ (IN + FN) * 5000 := Nat.mul_le_mul_left _ hBps
    have h3 : FN * 10_000 ≤ (IN + FN) * 5000 := Nat.le_trans hCap h2
    have h4 : (IN + FN) * 5000 = IN * 5000 + FN * 5000 := Nat.add_mul IN FN 5000
    omega
  have h1 : I0 * SN ≤ 2 * IN * S0 :=
    Nat.le_trans hNav (Nat.mul_le_mul_right _ (by omega))
  refine ⟨h1, fun hFN0 => ?_⟩
  have h2 : I0 * SN ≤ IN * S0 := by
    rw [hFN0, Nat.add_zero] at hNav
    exact hNav
  refine ⟨h2, fun sh => ?_⟩
  have h3 : (sh * I0) * SN ≤ (sh * IN) * S0 := by
    have h4 : sh * (I0 * SN) ≤ sh * (IN * S0) := Nat.mul_le_mul_left _ h2
    rwa [← Nat.mul_assoc, ← Nat.mul_assoc] at h4
  have h5 : (sh * I0) / S0 * SN ≤ sh * IN := by
    have h6 : (sh * I0) / S0 * S0 ≤ sh * I0 := Nat.div_mul_le_self _ _
    have h7 : ((sh * I0) / S0 * SN) * S0 ≤ (sh * I0) * SN := by
      have h8 : ((sh * I0) / S0 * SN) * S0 = ((sh * I0) / S0 * S0) * SN := by
        rw [Nat.mul_assoc, Nat.mul_comm SN S0, ← Nat.mul_assoc]
      rw [h8]
      exact Nat.mul_le_mul_right _ h6
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans h7 h3) hS0
  exact (Nat.le_div_iff_mul_le hSN).mpr h5

end Percolator.Verify.ChainPnlSolvent
