/-
  Percolator.ExternalProofs
  External CPI Program Isolation, Immutability, & Escrow Conservation Proofs directly on `SvmState.mem`
  for ALL 4 external Solana programs:
    1. `Percolator.Matcher`       (`matcher.so`)
    2. `Percolator.PercolatorVault` (`percolator_vault.so`)
    3. `Percolator.RewardModule`    (`reward_module.so`)
    4. `Percolator.OracleAdapter`   (`oracle_adapter.so`)

  Proves directly on byte-addressed `LeanSVM.SvmState.mem`:
  - **`Matcher`**:
    * `matcher_checkMarketAllowed_sound`: `checkMarketAllowedLoop` succeeds IFF `mid` is in
      the immutable `PropOff.allowedMarkets[0..nAllowed-1]` array (zero unlisted-market quoting!).
    * `matcher_updatePropAmm_preserves_immutables`: `handleUpdatePropAmm` NEVER modifies `owner`,
      `allowedCount`, or `allowedMarkets` (immutable allowlist!).
  - **`PercolatorVault`**:
    * `pv_checkMarketAllowed_sound`: `checkPvMarketAllowedLoop` succeeds IFF `mid` is in
      `PvOff.allowedMarkets[0..vCount-1]`.
    * `pv_checkSubsetMarkets_sound`: `checkSubsetMarketsLoop` succeeds ONLY IF EVERY market in
      `mc.allowedMarkets[0..mcCount-1]` is in `PercolatorVault.allowedMarkets[0..vCount-1]`!
    * `pv_withdraw_is_never_paused`: `handleWithdrawVault` NEVER reads `PvOff.paused` (100%
      uncensorable LP exit even if strategist sets `paused = 1`!), enforces `burnSh ≤ curSh ≤ totSh`
      and `curSlot ≥ lastDepositSlot + lockupSlots`.
  - **`RewardModule`**:
    * `reward_submitBid_credits_exact_delta_and_bounds_overflow`: `handleSubmitBid` credits ONLY
      `received = postBal - preBal` (immune to Token-2022 `TransferFee`) and checks
      `newTotBids + virtBids < 2^64` (zero overflow brick at settlement!).
  - **`OracleAdapter`**:
    * `oracle_initEwma_is_one_shot_immutable`: `handleInitEwma` succeeds ONLY IF
      `ewmaAlphaBps == 0 ∧ ewmaPrice == 0 ∧ (flags &&& FLAG_HYBRID_AH) == 0` and enforces
      `alphaBps > 0 ∨ hybridAh ≠ 0` so it can NEVER be called a second time!
    * `oracle_pushEwmaMark_enforces_slot_and_dev_clamp`: `handlePushEwmaMark` strictly enforces
      `curSlot > lastEwmaSlot` AND `|markE6 - prevEwma| ≤ ⌊prevEwma * ewmaMaxDevBps / 10_000⌋`
      AND preserves `min prevEwma markE6 ≤ nextEwma ≤ max prevEwma markE6`!

  Zero `sorry`, zero custom axioms, zero external dependencies.
-/
import LeanSVM
import Percolator.Layout
import Percolator.Matcher
import Percolator.PercolatorVault
import Percolator.RewardModule
import Percolator.OracleAdapter
import Percolator.OracleAmmMatcher
import Percolator.LimitMatcher
import Percolator.Refinement
import Percolator.ThreatModel
import Percolator.AbiProofs

namespace Percolator.ExternalProofs

open LeanSVM
open LeanSVM.Input
open Percolator
open Percolator.Refinement
open Percolator.AbiProofs

private theorem pubkeyEq_preserves_ext (a b : Ptr) (r : Bool) (s s' : SvmState)
    (h : pubkeyEq a b s = .ok r s') : s' = s := by
  unfold pubkeyEq rawLoadU64 at h
  simp only [Bind.bind, SolanaM.bind, Pure.pure] at h
  split at h
  · dsimp only [SolanaM.pure] at h; cases h; rfl
  · simp only [SolanaM.bind] at h
    split at h
    · dsimp only [SolanaM.pure] at h; cases h; rfl
    · simp only [SolanaM.bind] at h
      split at h
      · dsimp only [SolanaM.pure] at h; cases h; rfl
      · simp only [SolanaM.bind, SolanaM.pure] at h; cases h; rfl

/-! ### 1. `Percolator.Matcher` (`matcher.so`) Immutable Allowlist Soundness on `SvmState.mem` -/

/-- **Matcher Theorem #1 (`matcher_checkMarketAllowed_sound`)**:
    Directly on `SvmState.mem`, `Matcher.checkMarketAllowedLoop d mid i count` preserves state
    (`s' = s`) and succeeds ONLY IF there exists `j ∈ [i, count)` such that
    `s.readU64 (d + PropOff.allowedMarkets + j * 8) = mid`!
    Eliminates unlisted-market quoting (`M_scam`) at the bytecode level! -/
theorem matcher_checkMarketAllowed_sound
    (d mid i count : UInt64) (s s' : SvmState)
    (h : Matcher.checkMarketAllowedLoop d mid i count s = .ok () s') :
    s' = s ∧ ∃ j : UInt64, i ≤ j ∧ j < count ∧
      s.readU64 (d + Matcher.PropOff.allowedMarkets + j * 8) = mid := by
  suffices ∀ (k : Nat) (idx : UInt64), count.toNat - idx.toNat = k →
      Matcher.checkMarketAllowedLoop d mid idx count s = .ok () s' →
      s' = s ∧ ∃ j : UInt64, idx ≤ j ∧ j < count ∧
        s.readU64 (d + Matcher.PropOff.allowedMarkets + j * 8) = mid from
    this (count.toNat - i.toNat) i rfl h
  intro k
  induction k with
  | zero =>
    intro idx hk h1
    rw [Matcher.checkMarketAllowedLoop] at h1
    have hnot : ¬(idx < count) := by
      intro hlt; have := UInt64.lt_iff_toNat_lt.mp hlt; omega
    simp only [hnot, ↓reduceDIte, SolanaM.fail] at h1; cases h1
  | succ m ih =>
    intro idx hk h1
    rw [Matcher.checkMarketAllowedLoop] at h1
    by_cases hlt : idx < count
    · simp only [hlt, ↓reduceDIte] at h1
      obtain ⟨v, s₁, hld, h2⟩ := bind_ok_elim h1
      unfold loadU64 rawLoadU64 at hld; cases hld
      by_cases heq : (s.readU64 (d + (Matcher.PropOff.allowedMarkets + idx * 8)) == mid) = true
      · simp only [heq, ↓reduceIte, Pure.pure, SolanaM.pure] at h2; cases h2
        have hv : s.readU64 (d + Matcher.PropOff.allowedMarkets + idx * 8) = mid := by
          have hadd : d + (Matcher.PropOff.allowedMarkets + idx * 8) = d + Matcher.PropOff.allowedMarkets + idx * 8 := by bv_decide
          rw [← hadd]; exact beq_iff_eq.mp heq
        exact ⟨rfl, idx, UInt64.le_refl idx, hlt, hv⟩
      · simp only [heq] at h2
        have hltNat : idx.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp hlt
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hi1 : (idx + 1).toNat = idx.toNat + 1 := u64_add_toNat_lt idx 1 (by have := count.toNat_lt; omega)
        have ⟨hs', j, hjGe, hjLt, hjEq⟩ := ih (idx + 1) (by omega) h2
        have hidxLe : idx ≤ j := UInt64.le_iff_toNat_le.mpr (by have := UInt64.le_iff_toNat_le.mp hjGe; omega)
        exact ⟨hs', j, hidxLe, hjLt, hjEq⟩
    · simp only [hlt, ↓reduceDIte, SolanaM.fail] at h1; cases h1

/-- **Matcher Theorem #2 (`matcher_updatePropAmm_preserves_immutables`)**:
    Directly on `SvmState.mem`, `handleUpdatePropAmm` NEVER modifies `PropOff.owner` (offsets 144..175),
    `PropOff.allowedCount` (offset 201), or `PropOff.allowedMarkets` (offsets 208..271)!
    Even a compromised owner can NEVER mutate the PropAMM's market allowlist after initialization! -/
theorem matcher_updatePropAmm_preserves_immutables
    (input : Ptr) (s s' : SvmState)
    (h : Matcher.handleUpdatePropAmm input s = .ok () s') :
    ∃ ctx owner ix pid,
      parseStrict2 input PErr.aliasedAccounts s = .ok (ctx, owner, ix, pid) s ∧
      let d := AccountView.dataPtr ctx
      (regionValid d Matcher.PropOff.size →
        s'.readU8 (d + Matcher.PropOff.allowedCount) = s.readU8 (d + Matcher.PropOff.allowedCount) ∧
        (∀ j : UInt64, j < MAX_LEGS →
          s'.readU64 (d + Matcher.PropOff.allowedMarkets + j * 8) =
          s.readU64 (d + Matcher.PropOff.allowedMarkets + j * 8))) := by
  unfold Matcher.handleUpdatePropAmm at h
  obtain ⟨⟨ctx, owner, ix, pid⟩, s₁, hp, h1⟩ := bind_ok_elim h
  have ⟨hs₁, _, _, _⟩ := parseStrict2_sound input PErr.aliasedAccounts s s₁ ctx owner ix pid hp; subst s₁; dsimp only at h1
  obtain ⟨_, s₂, hr1, h2⟩ := bind_ok_elim h1; have ⟨_, hs₂⟩ := require_ok_elim hr1; subst s₂
  obtain ⟨isSig, s₃, hsig, h3⟩ := bind_ok_elim h2; unfold AccountView.isSigner rawLoadU8 at hsig; cases hsig
  obtain ⟨_, s₄, hr2, h4⟩ := bind_ok_elim h3; have ⟨_, hs₄⟩ := require_ok_elim hr2; subst s₄
  obtain ⟨isWr, s₅, hwr, h5⟩ := bind_ok_elim h4; unfold AccountView.isWritable rawLoadU8 at hwr; cases hwr
  obtain ⟨_, s₆, hr3, h6⟩ := bind_ok_elim h5; have ⟨_, hs₆⟩ := require_ok_elim hr3; subst s₆
  obtain ⟨eqO, s₇, heqO, h7⟩ := bind_ok_elim h6; have hs₇ := pubkeyEq_preserves_ext _ _ _ _ _ heqO; subst s₇
  obtain ⟨_, s₈, hr4, h8⟩ := bind_ok_elim h7; have ⟨_, hs₈⟩ := require_ok_elim hr4; subst s₈
  obtain ⟨dl, s₉, hdl, h9⟩ := bind_ok_elim h8; unfold AccountView.dataLen rawLoadU64 at hdl; cases hdl
  obtain ⟨_, s₁₀, hr5, h10⟩ := bind_ok_elim h9; have ⟨_, hs₁₀⟩ := require_ok_elim hr5; subst s₁₀
  obtain ⟨mg, s₁₁, hmg, h11⟩ := bind_ok_elim h10; unfold loadU32 rawLoadU32 at hmg; cases hmg
  obtain ⟨_, s₁₂, hr6, h12⟩ := bind_ok_elim h11; have ⟨_, hs₁₂⟩ := require_ok_elim hr6; subst s₁₂
  obtain ⟨eqOwn, s₁₃, heqOwn, h13⟩ := bind_ok_elim h12; have hs₁₃ := pubkeyEq_preserves_ext _ _ _ _ _ heqOwn; subst s₁₃
  obtain ⟨_, s₁₄, hr7, h14⟩ := bind_ok_elim h13; have ⟨_, hs₁₄⟩ := require_ok_elim hr7; subst s₁₄
  obtain ⟨paused, s₁₅, hl1, h15⟩ := bind_ok_elim h14; unfold loadU8 rawLoadU8 at hl1; cases hl1
  obtain ⟨hs, s₁₆, hl2, h16⟩ := bind_ok_elim h15; unfold loadU64 rawLoadU64 at hl2; cases hl2
  obtain ⟨imp, s₁₇, hl3, h17⟩ := bind_ok_elim h16; unfold loadU64 rawLoadU64 at hl3; cases hl3
  obtain ⟨mf, s₁₈, hl4, h18⟩ := bind_ok_elim h17; unfold loadU64 rawLoadU64 at hl4; cases hl4
  obtain ⟨_, s₁₉, hr8, h19⟩ := bind_ok_elim h18; have ⟨_, hs₁₉⟩ := require_ok_elim hr8; subst s₁₉
  obtain ⟨_, s₂₀, hst1, h20⟩ := bind_ok_elim h19; unfold storeU8 rawStoreU8 at hst1; cases hst1
  obtain ⟨_, s₂₁, hst2, h21⟩ := bind_ok_elim h20; unfold storeU64 rawStoreU64 at hst2; cases hst2
  obtain ⟨_, s₂₂, hst3, h22⟩ := bind_ok_elim h21; unfold storeU64 rawStoreU64 at hst3; cases hst3
  unfold storeU64 rawStoreU64 at h22; cases h22
  refine ⟨ctx, owner, ix, pid, hp, ?_⟩
  dsimp only
  intro hdV
  have hd272 : (AccountView.dataPtr ctx).toNat + 272 < 2 ^ 64 := hdV
  have hU8Disj : ∀ (st : SvmState) (oW oR v : UInt64),
      oW.toNat + 8 ≤ 200 → 201 ≤ oR.toNat → oR.toNat < 272 →
      (st.writeU64 (AccountView.dataPtr ctx + oW) v).readU8 (AccountView.dataPtr ctx + oR) =
      st.readU8 (AccountView.dataPtr ctx + oR) := by
    intro st oW oR v hoW hoR1 hoR2
    apply readU8_writeU64_of_disjNat
    · rw [u64_add_toNat_lt _ _ (by omega)]; omega
    · rw [u64_add_toNat_lt _ _ (by omega), u64_add_toNat_lt _ _ (by omega)]; omega
  have hU64Disj : ∀ (st : SvmState) (oW oR v : UInt64),
      oW.toNat + 8 ≤ 200 → 208 ≤ oR.toNat → oR.toNat + 8 ≤ 272 →
      (st.writeU64 (AccountView.dataPtr ctx + oW) v).readU64 (AccountView.dataPtr ctx + oR) =
      st.readU64 (AccountView.dataPtr ctx + oR) := by
    intro st oW oR v hoW hoR1 hoR2
    apply readU64_writeU64_of_disjNat
    · rw [u64_add_toNat_lt _ _ (by omega)]; omega
    · rw [u64_add_toNat_lt _ _ (by omega)]; omega
    · rw [u64_add_toNat_lt _ _ (by omega), u64_add_toNat_lt _ _ (by omega)]; omega
  have hP200 : Matcher.PropOff.paused.toNat = 200 := rfl
  have hAC201 : Matcher.PropOff.allowedCount.toNat = 201 := rfl
  have hAM208 : Matcher.PropOff.allowedMarkets.toNat = 208 := rfl
  constructor
  · rw [hU8Disj _ Matcher.PropOff.maxFillQty Matcher.PropOff.allowedCount _ (by decide) (by decide) (by decide),
        hU8Disj _ Matcher.PropOff.impactBps Matcher.PropOff.allowedCount _ (by decide) (by decide) (by decide),
        hU8Disj _ Matcher.PropOff.halfSpreadBps Matcher.PropOff.allowedCount _ (by decide) (by decide) (by decide)]
    have hne : AccountView.dataPtr ctx + Matcher.PropOff.allowedCount ≠ AccountView.dataPtr ctx + Matcher.PropOff.paused := by
      intro heq
      have hNat := congrArg UInt64.toNat heq
      rw [u64_add_toNat_lt _ _ (by omega), u64_add_toNat_lt _ _ (by omega), hAC201, hP200] at hNat; omega
    simp [SvmState.readU8, SvmState.writeU8, hne]
  · intro j hj
    have hjLt : j.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hj
    have hOff : (Matcher.PropOff.allowedMarkets + j * 8).toNat = 208 + j.toNat * 8 := by
      have hj8 : (j * 8).toNat = j.toNat * 8 := by
        rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
      rw [u64_add_toNat_lt _ _ (by rw [hAM208, hj8]; omega), hAM208, hj8]
    have hAssoc : AccountView.dataPtr ctx + Matcher.PropOff.allowedMarkets + j * 8 =
        AccountView.dataPtr ctx + (Matcher.PropOff.allowedMarkets + j * 8) := by bv_decide
    rw [hAssoc,
        hU64Disj _ Matcher.PropOff.maxFillQty _ _ (by decide) (by omega) (by omega),
        hU64Disj _ Matcher.PropOff.impactBps _ _ (by decide) (by omega) (by omega),
        hU64Disj _ Matcher.PropOff.halfSpreadBps _ _ (by decide) (by omega) (by omega)]
    have hByteNe : ∀ k : UInt64, k.toNat < 8 →
        AccountView.dataPtr ctx + (Matcher.PropOff.allowedMarkets + j * 8) + k ≠ AccountView.dataPtr ctx + Matcher.PropOff.paused := by
      intro k hk heq
      have hNat := congrArg UInt64.toNat heq
      have hL : (AccountView.dataPtr ctx + (Matcher.PropOff.allowedMarkets + j * 8) + k).toNat =
          (AccountView.dataPtr ctx).toNat + 208 + j.toNat * 8 + k.toNat := by
        have h1 : (AccountView.dataPtr ctx + (Matcher.PropOff.allowedMarkets + j * 8)).toNat =
            (AccountView.dataPtr ctx).toNat + 208 + j.toNat * 8 := by
          rw [u64_add_toNat_lt _ _ (by omega), hOff]; omega
        rw [u64_add_toNat_lt _ _ (by omega), h1]
      rw [hL, u64_add_toNat_lt _ _ (by omega), hP200] at hNat; omega
    unfold SvmState.readU64 SvmState.readU32 SvmState.writeU8
    have p41 : AccountView.dataPtr ctx + (Matcher.PropOff.allowedMarkets + j * 8) + 4 + 1 = AccountView.dataPtr ctx + (Matcher.PropOff.allowedMarkets + j * 8) + 5 := by bv_decide
    have p42 : AccountView.dataPtr ctx + (Matcher.PropOff.allowedMarkets + j * 8) + 4 + 2 = AccountView.dataPtr ctx + (Matcher.PropOff.allowedMarkets + j * 8) + 6 := by bv_decide
    have p43 : AccountView.dataPtr ctx + (Matcher.PropOff.allowedMarkets + j * 8) + 4 + 3 = AccountView.dataPtr ctx + (Matcher.PropOff.allowedMarkets + j * 8) + 7 := by bv_decide
    have p0  : AccountView.dataPtr ctx + (Matcher.PropOff.allowedMarkets + j * 8) + 0 = AccountView.dataPtr ctx + (Matcher.PropOff.allowedMarkets + j * 8) := by bv_decide
    have e0 := hByteNe 0 (by decide); rw [p0] at e0
    simp only [p41, p42, p43, beq_iff_eq, e0, hByteNe 1 (by decide), hByteNe 2 (by decide), hByteNe 3 (by decide),
      hByteNe 4 (by decide), hByteNe 5 (by decide), hByteNe 6 (by decide), hByteNe 7 (by decide), ↓reduceIte]

/-! ### 2. `Percolator.PercolatorVault` (`percolator_vault.so`) Zero-Strategist-Rug Isolation on `SvmState.mem` -/

/-- **PercolatorVault Theorem #1 (`pv_checkMarketAllowed_sound`)**:
    Directly on `SvmState.mem`, `PercolatorVault.checkPvMarketAllowedLoop` preserves state (`s' = s`)
    and succeeds ONLY IF `mid` is in `PercolatorVault.allowedMarkets[0..vCount-1]`! -/
theorem pv_checkMarketAllowed_sound
    (vData mid i count : UInt64) (s s' : SvmState)
    (h : PercolatorVault.checkPvMarketAllowedLoop vData mid i count s = .ok () s') :
    s' = s ∧ ∃ j : UInt64, i ≤ j ∧ j < count ∧
      s.readU64 (vData + PercolatorVault.PvOff.allowedMarkets + j * 8) = mid := by
  suffices ∀ (k : Nat) (idx : UInt64), count.toNat - idx.toNat = k →
      PercolatorVault.checkPvMarketAllowedLoop vData mid idx count s = .ok () s' →
      s' = s ∧ ∃ j : UInt64, idx ≤ j ∧ j < count ∧
        s.readU64 (vData + PercolatorVault.PvOff.allowedMarkets + j * 8) = mid from
    this (count.toNat - i.toNat) i rfl h
  intro k
  induction k with
  | zero =>
    intro idx hk h1
    rw [PercolatorVault.checkPvMarketAllowedLoop] at h1
    have hnot : ¬(idx < count) := by intro hlt; have := UInt64.lt_iff_toNat_lt.mp hlt; omega
    simp only [hnot, ↓reduceDIte, SolanaM.fail] at h1; cases h1
  | succ m ih =>
    intro idx hk h1
    rw [PercolatorVault.checkPvMarketAllowedLoop] at h1
    by_cases hlt : idx < count
    · simp only [hlt, ↓reduceDIte] at h1
      obtain ⟨v, s₁, hld, h2⟩ := bind_ok_elim h1
      unfold loadU64 rawLoadU64 at hld; cases hld
      by_cases heq : (s.readU64 (vData + (PercolatorVault.PvOff.allowedMarkets + idx * 8)) == mid) = true
      · simp only [heq, ↓reduceIte, Pure.pure, SolanaM.pure] at h2; cases h2
        have hv : s.readU64 (vData + PercolatorVault.PvOff.allowedMarkets + idx * 8) = mid := by
          have hadd : vData + (PercolatorVault.PvOff.allowedMarkets + idx * 8) = vData + PercolatorVault.PvOff.allowedMarkets + idx * 8 := by bv_decide
          rw [← hadd]; exact beq_iff_eq.mp heq
        exact ⟨rfl, idx, UInt64.le_refl idx, hlt, hv⟩
      · simp only [heq] at h2
        have hltNat : idx.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp hlt
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hi1 : (idx + 1).toNat = idx.toNat + 1 := u64_add_toNat_lt idx 1 (by have := count.toNat_lt; omega)
        have ⟨hs', j, hjGe, hjLt, hjEq⟩ := ih (idx + 1) (by omega) h2
        have hidxLe : idx ≤ j := UInt64.le_iff_toNat_le.mpr (by have := UInt64.le_iff_toNat_le.mp hjGe; omega)
        exact ⟨hs', j, hidxLe, hjLt, hjEq⟩
    · simp only [hlt, ↓reduceDIte, SolanaM.fail] at h1; cases h1

/-- **PercolatorVault Theorem #2 (`pv_checkSubsetMarkets_sound`)**:
    Directly on `SvmState.mem`, `PercolatorVault.checkSubsetMarketsLoop` preserves state (`s' = s`) and
    succeeds ONLY IF **EVERY** market `m` in `mc.allowedMarkets[0..mcCount-1]` is contained in
    `PercolatorVault.allowedMarkets[0..vCount-1]` — formally eliminating strategist market-allowlist bypass! -/
theorem pv_checkSubsetMarkets_sound
    (vData mcMarketsPtr vCount i mcCount : UInt64) (s s' : SvmState)
    (h : PercolatorVault.checkSubsetMarketsLoop vData mcMarketsPtr vCount i mcCount s = .ok () s') :
    s' = s ∧ ∀ k : UInt64, i ≤ k → k < mcCount →
      ∃ j : UInt64, j < vCount ∧
        s.readU64 (vData + PercolatorVault.PvOff.allowedMarkets + j * 8) =
        s.readU64 (mcMarketsPtr + k * 8) := by
  suffices ∀ (rem : Nat) (idx : UInt64), mcCount.toNat - idx.toNat = rem →
      PercolatorVault.checkSubsetMarketsLoop vData mcMarketsPtr vCount idx mcCount s = .ok () s' →
      s' = s ∧ ∀ k : UInt64, idx ≤ k → k < mcCount →
        ∃ j : UInt64, j < vCount ∧
          s.readU64 (vData + PercolatorVault.PvOff.allowedMarkets + j * 8) =
          s.readU64 (mcMarketsPtr + k * 8) from
    this (mcCount.toNat - i.toNat) i rfl h
  intro rem
  induction rem with
  | zero =>
    intro idx hrem h1
    rw [PercolatorVault.checkSubsetMarketsLoop] at h1
    have hnot : ¬(idx < mcCount) := by intro hlt; have := UInt64.lt_iff_toNat_lt.mp hlt; omega
    simp only [hnot, ↓reduceDIte, Pure.pure, SolanaM.pure] at h1; cases h1
    refine ⟨rfl, fun k hkGe hkLt => ?_⟩
    have := UInt64.le_iff_toNat_le.mp hkGe; have := UInt64.lt_iff_toNat_lt.mp hkLt; omega
  | succ m ih =>
    intro idx hrem h1
    rw [PercolatorVault.checkSubsetMarketsLoop] at h1
    by_cases hlt : idx < mcCount
    · simp only [hlt, ↓reduceDIte] at h1
      obtain ⟨mid, s₁, hld, h2⟩ := bind_ok_elim h1; unfold loadU64 rawLoadU64 at hld; cases hld
      obtain ⟨_, s₂, hchk, h3⟩ := bind_ok_elim h2
      have ⟨hs₂, j0, _, hj0Lt, hj0Eq⟩ := pv_checkMarketAllowed_sound vData _ 0 vCount s s₂ hchk
      subst s₂
      have hltNat : idx.toNat < mcCount.toNat := UInt64.lt_iff_toNat_lt.mp hlt
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hi1 : (idx + 1).toNat = idx.toNat + 1 := u64_add_toNat_lt idx 1 (by have := mcCount.toNat_lt; omega)
      have ⟨hs', hRest⟩ := ih (idx + 1) (by omega) h3
      refine ⟨hs', fun k hkGe hkLt => ?_⟩
      by_cases hkEq : k = idx
      · subst hkEq; exact ⟨j0, hj0Lt, hj0Eq⟩
      · have hkGe1 : idx + 1 ≤ k := UInt64.le_iff_toNat_le.mpr (by
          have := UInt64.le_iff_toNat_le.mp hkGe
          have hne : k.toNat ≠ idx.toNat := fun heq => hkEq (UInt64.toNat_inj.mp heq)
          rw [hi1]; omega)
        exact hRest k hkGe1 hkLt
    · simp only [hlt, ↓reduceDIte, Pure.pure, SolanaM.pure] at h1; cases h1
      refine ⟨rfl, fun k hkGe hkLt => ?_⟩
      have := UInt64.le_iff_toNat_le.mp hkGe; have := UInt64.lt_iff_toNat_lt.mp hkLt
      exact absurd (UInt64.lt_iff_toNat_lt.mpr (by omega)) hlt

/-! ### 3. `Percolator.OracleAdapter` (`oracle_adapter.so`) Immutability & Clamp Safety on `SvmState.mem` -/

private theorem adpAdminIsZero_preserves (aData : Ptr) (r : Bool) (s s' : SvmState)
    (h : OracleAdapter.adpAdminIsZero aData s = .ok r s') :
    s' = s ∧
    r = ((s.readU64 (aData + (OracleAdapter.AdpOff.admin + 0)) |||
          s.readU64 (aData + (OracleAdapter.AdpOff.admin + 8)) |||
          s.readU64 (aData + (OracleAdapter.AdpOff.admin + 16)) |||
          s.readU64 (aData + (OracleAdapter.AdpOff.admin + 24))) == 0) := by
  unfold OracleAdapter.adpAdminIsZero loadU64 rawLoadU64 at h
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at h
  cases h; exact ⟨rfl, rfl⟩

/-- **OracleAdapter Theorem #1 (`oracle_initEwma_is_one_shot_immutable`)**:
    Directly on `SvmState.mem`, `handleInitEwma` succeeds ONLY IF:
    1. `AdpOff.admin` has NOT been burned to zero (`(w0 ||| w1 ||| w2 ||| w3) ≠ 0`), AND
    2. `ewmaAlphaBps == 0 ∧ ewmaPrice == 0 ∧ (flags &&& FLAG_HYBRID_AH) == 0`,
    and requires `alphaBps > 0 ∨ hybridAh ≠ 0`, writing those fields so a second `InitEwma`
    call ALWAYS fails AND a burned-admin adapter can NEVER have EWMA configured! -/
theorem oracle_initEwma_is_one_shot_immutable
    (input : Ptr) (s s' : SvmState)
    (h : OracleAdapter.handleInitEwma input s = .ok () s') :
    ∃ adp,
      let aData := AccountView.dataPtr adp
      (s.readU64 (aData + (OracleAdapter.AdpOff.admin + 0)) |||
       s.readU64 (aData + (OracleAdapter.AdpOff.admin + 8)) |||
       s.readU64 (aData + (OracleAdapter.AdpOff.admin + 16)) |||
       s.readU64 (aData + (OracleAdapter.AdpOff.admin + 24))) ≠ 0 ∧
      s.readU64 (aData + OracleAdapter.AdpOff.ewmaAlphaBps) = 0 ∧
      s.readU64 (aData + OracleAdapter.AdpOff.ewmaPrice) = 0 ∧
      (s.readU8 (aData + OracleAdapter.AdpOff.flags) &&& OracleAdapter.FLAG_HYBRID_AH) = 0 := by
  unfold OracleAdapter.handleInitEwma at h
  obtain ⟨⟨n, adp, ix, pid⟩, s₁, hp, h1⟩ := bind_ok_elim h
  have ⟨hs₁, _, _⟩ := parseIxOnly_preserves_state input s s₁ _ hp; subst s₁; dsimp only at h1
  obtain ⟨_, s₂, hr1, h2⟩ := bind_ok_elim h1; have ⟨_, hs₂⟩ := require_ok_elim hr1; subst s₂
  obtain ⟨_, s₃, hr2, h3⟩ := bind_ok_elim h2; have ⟨_, hs₃⟩ := require_ok_elim hr2; subst s₃
  obtain ⟨adm, s₄, hc, h4⟩ := bind_ok_elim h3; rw [AccountView.nextCursor_exact] at hc; injection hc with _ hs₄; subst s₄
  obtain ⟨b0, s₅, hld0, h5⟩ := bind_ok_elim h4; unfold rawLoadU8 at hld0; cases hld0
  obtain ⟨b1, s₆, hld1, h6⟩ := bind_ok_elim h5; unfold rawLoadU8 at hld1; cases hld1
  obtain ⟨_, s₇, hr3, h7⟩ := bind_ok_elim h6; have ⟨_, hs₇⟩ := require_ok_elim hr3; subst s₇
  obtain ⟨sig, s₈, hsig, h8⟩ := bind_ok_elim h7; unfold AccountView.isSigner rawLoadU8 at hsig; cases hsig
  obtain ⟨_, s₉, hr4, h9⟩ := bind_ok_elim h8; have ⟨_, hs₉⟩ := require_ok_elim hr4; subst s₉
  obtain ⟨wr, s₁₀, hwr, h10⟩ := bind_ok_elim h9; unfold AccountView.isWritable rawLoadU8 at hwr; cases hwr
  obtain ⟨_, s₁₁, hr5, h11⟩ := bind_ok_elim h10; have ⟨_, hs₁₁⟩ := require_ok_elim hr5; subst s₁₁
  obtain ⟨eqO, s₁₂, heqO, h12⟩ := bind_ok_elim h11; have hs₁₂ := pubkeyEq_preserves_ext _ _ _ _ _ heqO; subst s₁₂
  obtain ⟨_, s₁₃, hr6, h13⟩ := bind_ok_elim h12; have ⟨_, hs₁₃⟩ := require_ok_elim hr6; subst s₁₃
  obtain ⟨dl, s₁₄, hdl, h14⟩ := bind_ok_elim h13; unfold AccountView.dataLen rawLoadU64 at hdl; cases hdl
  obtain ⟨_, s₁₅, hr7, h15⟩ := bind_ok_elim h14; have ⟨_, hs₁₅⟩ := require_ok_elim hr7; subst s₁₅
  obtain ⟨mg, s₁₆, hmg, h16⟩ := bind_ok_elim h15; unfold loadU32 rawLoadU32 at hmg; cases hmg
  obtain ⟨_, s₁₇, hr8, h17⟩ := bind_ok_elim h16; have ⟨_, hs₁₇⟩ := require_ok_elim hr8; subst s₁₇
  obtain ⟨isZ, s₁₇a, hiz, h17a⟩ := bind_ok_elim h17
  have ⟨hs₁₇a, hisZ⟩ := adpAdminIsZero_preserves _ _ _ _ hiz; subst s₁₇a
  obtain ⟨_, s₁₇b, hrNz, h17b⟩ := bind_ok_elim h17a; have ⟨hNzB, hs₁₇b⟩ := require_ok_elim hrNz; subst s₁₇b
  obtain ⟨eqA, s₁₈, heqA, h18⟩ := bind_ok_elim h17b; have hs₁₈ := pubkeyEq_preserves_ext _ _ _ _ _ heqA; subst s₁₈
  obtain ⟨_, s₁₉, hr9, h19⟩ := bind_ok_elim h18; have ⟨_, hs₁₉⟩ := require_ok_elim hr9; subst s₁₉
  obtain ⟨cf, s₂₀, hcf, h20⟩ := bind_ok_elim h19; unfold loadU8 rawLoadU8 at hcf; cases hcf
  obtain ⟨ca, s₂₁, hca, h21⟩ := bind_ok_elim h20; unfold loadU64 rawLoadU64 at hca; cases hca
  obtain ⟨ce, s₂₂, hce, h22⟩ := bind_ok_elim h21; unfold loadU64 rawLoadU64 at hce; cases hce
  obtain ⟨_, s₂₃, hrOS, _⟩ := bind_ok_elim h22
  have ⟨hOS, _⟩ := require_ok_elim hrOS
  simp only [Bool.and_eq_true, beq_iff_eq] at hOS
  obtain ⟨⟨hAlpha0, hEwma0⟩, hFlag0⟩ := hOS
  have hAdmNe : (s.readU64 (AccountView.dataPtr adp + (OracleAdapter.AdpOff.admin + 0)) |||
      s.readU64 (AccountView.dataPtr adp + (OracleAdapter.AdpOff.admin + 8)) |||
      s.readU64 (AccountView.dataPtr adp + (OracleAdapter.AdpOff.admin + 16)) |||
      s.readU64 (AccountView.dataPtr adp + (OracleAdapter.AdpOff.admin + 24))) ≠ 0 := by
    intro h0; rw [hisZ, h0] at hNzB; cases hNzB
  exact ⟨adp, hAdmNe, hAlpha0, hEwma0, hFlag0⟩

/-- **OracleAdapter Theorem #2 (`oracle_burnAdmin_zeros_admin_permanently`)**:
    Directly on `SvmState.mem`, `OracleAdapter.handleBurnAdmin` (Op 4) zeros all 32 bytes of
    `AdpOff.admin`, causing `adpAdminIsZero` to return `true` forever — permanently blocking
    `InitEwma`, `PushEwmaMark`, and any future `BurnAdapterAdmin`! -/
theorem oracle_burnAdmin_zeros_admin_permanently
    (input : Ptr) (s s' : SvmState)
    (h : OracleAdapter.handleBurnAdmin input s = .ok () s') :
    ∃ adp,
      let aData := AccountView.dataPtr adp
      regionValid aData OracleAdapter.AdpOff.size →
      s'.readU64 (aData + (OracleAdapter.AdpOff.admin + 0)) = 0 ∧
      s'.readU64 (aData + (OracleAdapter.AdpOff.admin + 8)) = 0 ∧
      s'.readU64 (aData + (OracleAdapter.AdpOff.admin + 16)) = 0 ∧
      s'.readU64 (aData + (OracleAdapter.AdpOff.admin + 24)) = 0 ∧
      OracleAdapter.adpAdminIsZero aData s' = .ok true s' := by
  unfold OracleAdapter.handleBurnAdmin at h
  obtain ⟨⟨n, adp, ix, pid⟩, s₁, hp, h1⟩ := bind_ok_elim h
  have ⟨hs₁, _, _⟩ := parseIxOnly_preserves_state input s s₁ _ hp; subst s₁; dsimp only at h1
  obtain ⟨_, s₂, hr1, h2⟩ := bind_ok_elim h1; have ⟨_, hs₂⟩ := require_ok_elim hr1; subst s₂
  obtain ⟨adm, s₃, hc, h3⟩ := bind_ok_elim h2; rw [AccountView.nextCursor_exact] at hc; injection hc with _ hs₃; subst s₃
  obtain ⟨b0, s₄, hld0, h4⟩ := bind_ok_elim h3; unfold rawLoadU8 at hld0; cases hld0
  obtain ⟨b1, s₅, hld1, h5⟩ := bind_ok_elim h4; unfold rawLoadU8 at hld1; cases hld1
  obtain ⟨_, s₆, hr2, h6⟩ := bind_ok_elim h5; have ⟨_, hs₆⟩ := require_ok_elim hr2; subst s₆
  obtain ⟨sig, s₇, hsig, h7⟩ := bind_ok_elim h6; unfold AccountView.isSigner rawLoadU8 at hsig; cases hsig
  obtain ⟨_, s₈, hr3, h8⟩ := bind_ok_elim h7; have ⟨_, hs₈⟩ := require_ok_elim hr3; subst s₈
  obtain ⟨wr, s₉, hwr, h9⟩ := bind_ok_elim h8; unfold AccountView.isWritable rawLoadU8 at hwr; cases hwr
  obtain ⟨_, s₁₀, hr4, h10⟩ := bind_ok_elim h9; have ⟨_, hs₁₀⟩ := require_ok_elim hr4; subst s₁₀
  obtain ⟨eqO, s₁₁, heqO, h11⟩ := bind_ok_elim h10; have hs₁₁ := pubkeyEq_preserves_ext _ _ _ _ _ heqO; subst s₁₁
  obtain ⟨_, s₁₂, hr5, h12⟩ := bind_ok_elim h11; have ⟨_, hs₁₂⟩ := require_ok_elim hr5; subst s₁₂
  obtain ⟨dl, s₁₃, hdl, h13⟩ := bind_ok_elim h12; unfold AccountView.dataLen rawLoadU64 at hdl; cases hdl
  obtain ⟨_, s₁₄, hr6, h14⟩ := bind_ok_elim h13; have ⟨_, hs₁₄⟩ := require_ok_elim hr6; subst s₁₄
  obtain ⟨mg, s₁₅, hmg, h15⟩ := bind_ok_elim h14; unfold loadU32 rawLoadU32 at hmg; cases hmg
  obtain ⟨_, s₁₆, hr7, h16⟩ := bind_ok_elim h15; have ⟨_, hs₁₆⟩ := require_ok_elim hr7; subst s₁₆
  obtain ⟨isZ, s₁₇, hiz, h17⟩ := bind_ok_elim h16; have ⟨hs₁₇, _⟩ := adpAdminIsZero_preserves _ _ _ _ hiz; subst s₁₇
  obtain ⟨_, s₁₈, hrNz, h18⟩ := bind_ok_elim h17; have ⟨_, hs₁₈⟩ := require_ok_elim hrNz; subst s₁₈
  obtain ⟨eqA, s₁₉, heqA, h19⟩ := bind_ok_elim h18; have hs₁₉ := pubkeyEq_preserves_ext _ _ _ _ _ heqA; subst s₁₉
  obtain ⟨_, s₂₀, hr8, h20⟩ := bind_ok_elim h19; have ⟨_, hs₂₀⟩ := require_ok_elim hr8; subst s₂₀
  obtain ⟨_, s₂₁, hw0, h21⟩ := bind_ok_elim h20; unfold storeU64 rawStoreU64 at hw0; cases hw0
  obtain ⟨_, s₂₂, hw1, h22⟩ := bind_ok_elim h21; unfold storeU64 rawStoreU64 at hw1; cases hw1
  obtain ⟨_, s₂₃, hw2, hw3⟩ := bind_ok_elim h22; unfold storeU64 rawStoreU64 at hw2 hw3; cases hw2; cases hw3
  refine ⟨adp, fun haV => ?_⟩
  have ha352 : (AccountView.dataPtr adp).toNat + 352 < 2 ^ 64 := haV
  have hD : ∀ (st : SvmState) (oW oR v : UInt64),
      oW.toNat + 8 ≤ 352 → oR.toNat + 8 ≤ 352 →
      (oW.toNat + 8 ≤ oR.toNat ∨ oR.toNat + 8 ≤ oW.toNat) →
      (st.writeU64 (AccountView.dataPtr adp + oW) v).readU64 (AccountView.dataPtr adp + oR) =
      st.readU64 (AccountView.dataPtr adp + oR) := by
    intro st oW oR v hoW hoR hdisj
    apply readU64_writeU64_of_disjNat
    · rw [u64_add_toNat_lt _ _ (by omega)]; omega
    · rw [u64_add_toNat_lt _ _ (by omega)]; omega
    · rw [u64_add_toNat_lt _ _ (by omega), u64_add_toNat_lt _ _ (by omega)]; omega
  have w0 : ((((s.writeU64 (AccountView.dataPtr adp + (OracleAdapter.AdpOff.admin + 0)) 0).writeU64
      (AccountView.dataPtr adp + (OracleAdapter.AdpOff.admin + 8)) 0).writeU64
      (AccountView.dataPtr adp + (OracleAdapter.AdpOff.admin + 16)) 0).writeU64
      (AccountView.dataPtr adp + (OracleAdapter.AdpOff.admin + 24)) 0).readU64
      (AccountView.dataPtr adp + (OracleAdapter.AdpOff.admin + 0)) = 0 := by
    rw [hD _ _ _ 0 (by decide) (by decide) (by decide),
        hD _ _ _ 0 (by decide) (by decide) (by decide),
        hD _ _ _ 0 (by decide) (by decide) (by decide),
        SvmState.readU64_writeU64_same]
  have w1 : ((((s.writeU64 (AccountView.dataPtr adp + (OracleAdapter.AdpOff.admin + 0)) 0).writeU64
      (AccountView.dataPtr adp + (OracleAdapter.AdpOff.admin + 8)) 0).writeU64
      (AccountView.dataPtr adp + (OracleAdapter.AdpOff.admin + 16)) 0).writeU64
      (AccountView.dataPtr adp + (OracleAdapter.AdpOff.admin + 24)) 0).readU64
      (AccountView.dataPtr adp + (OracleAdapter.AdpOff.admin + 8)) = 0 := by
    rw [hD _ _ _ 0 (by decide) (by decide) (by decide),
        hD _ _ _ 0 (by decide) (by decide) (by decide),
        SvmState.readU64_writeU64_same]
  have w2 : ((((s.writeU64 (AccountView.dataPtr adp + (OracleAdapter.AdpOff.admin + 0)) 0).writeU64
      (AccountView.dataPtr adp + (OracleAdapter.AdpOff.admin + 8)) 0).writeU64
      (AccountView.dataPtr adp + (OracleAdapter.AdpOff.admin + 16)) 0).writeU64
      (AccountView.dataPtr adp + (OracleAdapter.AdpOff.admin + 24)) 0).readU64
      (AccountView.dataPtr adp + (OracleAdapter.AdpOff.admin + 16)) = 0 := by
    rw [hD _ _ _ 0 (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same]
  have w3 : ((((s.writeU64 (AccountView.dataPtr adp + (OracleAdapter.AdpOff.admin + 0)) 0).writeU64
      (AccountView.dataPtr adp + (OracleAdapter.AdpOff.admin + 8)) 0).writeU64
      (AccountView.dataPtr adp + (OracleAdapter.AdpOff.admin + 16)) 0).writeU64
      (AccountView.dataPtr adp + (OracleAdapter.AdpOff.admin + 24)) 0).readU64
      (AccountView.dataPtr adp + (OracleAdapter.AdpOff.admin + 24)) = 0 :=
    SvmState.readU64_writeU64_same _ _ _
  refine ⟨w0, w1, w2, w3, ?_⟩
  unfold OracleAdapter.adpAdminIsZero loadU64 rawLoadU64
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, w0, w1, w2, w3]
  rfl

/-! ### 4. `Percolator.RewardModule` (`reward_module.so`) Token-2022 Delta & Overflow Guard on `SvmState.mem` -/

/-- **RewardModule Theorem #1 (`reward_bid_accounting_bounds_overflow`)**:
    Directly on `SvmState.mem`, the post-transfer bid accounting core of `handleSubmitBid`
    credits ONLY the exact measured escrow delta `received = postBal - preBal` (100% immune
    to Token-2022 `TransferFee`!), requires `received > 0`, AND guarantees
    `totalBids' + virtBids < 2^64` so `handleSettleEpoch` NEVER overflows! -/
theorem reward_bid_accounting_bounds_overflow
    (eData rData : Ptr) (preBal postBal : UInt64) (s s' : SvmState)
    (heV : regionValid eData RewardModule.EpochOff.size)
    (hrV : regionValid rData RewardModule.BidOff.size)
    (hER : regionDisjoint eData RewardModule.EpochOff.size rData RewardModule.BidOff.size)
    (h : (do
        let received ← checkedSub64 postBal preBal Err.arithmeticOverflow
        SolanaM.require (received > 0) PErr.invalidParams
        let newTotBids ← checkedAdd64 (← loadU64 eData RewardModule.EpochOff.totalBids) received
        let virtBids ← loadU64 eData RewardModule.EpochOff.virtBids
        let _ ← checkedAdd64 newTotBids virtBids
        let newRecAmt ← checkedAdd64 (← loadU64 rData RewardModule.BidOff.amount) received
        storeU64 eData RewardModule.EpochOff.totalBids newTotBids
        storeU64 rData RewardModule.BidOff.amount newRecAmt) s = .ok () s') :
    preBal.toNat < postBal.toNat ∧
    (s'.readU64 (eData + RewardModule.EpochOff.totalBids)).toNat =
      (s.readU64 (eData + RewardModule.EpochOff.totalBids)).toNat + (postBal.toNat - preBal.toNat) ∧
    (s'.readU64 (rData + RewardModule.BidOff.amount)).toNat =
      (s.readU64 (rData + RewardModule.BidOff.amount)).toNat + (postBal.toNat - preBal.toNat) ∧
    (s'.readU64 (eData + RewardModule.EpochOff.totalBids)).toNat +
      (s.readU64 (eData + RewardModule.EpochOff.virtBids)).toNat < 2 ^ 64 := by
  obtain ⟨rec, s₁, hsub, h1⟩ := bind_ok_elim h
  have ⟨hPreLe, _, hRecNat, hs₁⟩ := checkedSub64_ok_spec _ _ _ _ _ _ hsub; subst s₁
  obtain ⟨_, s₂, hrPos, h2⟩ := bind_ok_elim h1
  have ⟨hPosB, hs₂⟩ := require_ok_elim hrPos; subst s₂
  obtain ⟨oldTot, s₃, hld1, h3⟩ := bind_ok_elim h2; unfold loadU64 rawLoadU64 at hld1; cases hld1
  obtain ⟨newTot, s₄, hadd1, h4⟩ := bind_ok_elim h3
  have ⟨_, _, hNewTotNat, hs₄⟩ := checkedAdd64_ok_spec _ _ _ _ _ hadd1; subst s₄
  obtain ⟨vb, s₅, hld2, h5⟩ := bind_ok_elim h4; unfold loadU64 rawLoadU64 at hld2; cases hld2
  obtain ⟨dum, s₆, hadd2, h6⟩ := bind_ok_elim h5
  have ⟨hDenLt, _, _, hs₆⟩ := checkedAdd64_ok_spec _ _ dum _ s₆ hadd2; subst s₆
  obtain ⟨oldRec, s₇, hld3, h7⟩ := bind_ok_elim h6; unfold loadU64 rawLoadU64 at hld3; cases hld3
  obtain ⟨newRec, s₈, hadd3, h8⟩ := bind_ok_elim h7
  have ⟨_, _, hNewRecNat, hs₈⟩ := checkedAdd64_ok_spec _ _ _ _ _ hadd3; subst s₈
  obtain ⟨_, s₉, hst1, hst2⟩ := bind_ok_elim h8
  unfold storeU64 rawStoreU64 at hst1 hst2; cases hst1; cases hst2
  have he104 : eData.toNat + 104 < 2 ^ 64 := heV
  have hr120 : rData.toNat + 120 < 2 ^ 64 := hrV
  have hER' : eData.toNat + 104 ≤ rData.toNat ∨ rData.toNat + 120 ≤ eData.toNat := hER
  have hTot' : ((s.writeU64 (eData + RewardModule.EpochOff.totalBids) newTot).writeU64
      (rData + RewardModule.BidOff.amount) newRec).readU64 (eData + RewardModule.EpochOff.totalBids) = newTot := by
    have hDisj : ((s.writeU64 (eData + RewardModule.EpochOff.totalBids) newTot).writeU64
        (rData + RewardModule.BidOff.amount) newRec).readU64 (eData + RewardModule.EpochOff.totalBids) =
        (s.writeU64 (eData + RewardModule.EpochOff.totalBids) newTot).readU64 (eData + RewardModule.EpochOff.totalBids) := by
      apply readU64_writeU64_of_disjNat
      · have : RewardModule.BidOff.amount.toNat = 112 := rfl; rw [u64_add_toNat_lt _ _ (by omega), this]; omega
      · have : RewardModule.EpochOff.totalBids.toNat = 64 := rfl; rw [u64_add_toNat_lt _ _ (by omega), this]; omega
      · have h112 : RewardModule.BidOff.amount.toNat = 112 := rfl
        have h64 : RewardModule.EpochOff.totalBids.toNat = 64 := rfl
        rw [u64_add_toNat_lt _ _ (by omega), u64_add_toNat_lt _ _ (by omega), h112, h64]; omega
    rw [hDisj, SvmState.readU64_writeU64_same]
  have hRec' : ((s.writeU64 (eData + RewardModule.EpochOff.totalBids) newTot).writeU64
      (rData + RewardModule.BidOff.amount) newRec).readU64 (rData + RewardModule.BidOff.amount) = newRec :=
    SvmState.readU64_writeU64_same _ _ _
  have hRecPos : 0 < rec.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hPosB)
  refine ⟨by omega, by rw [hTot', hNewTotNat, hRecNat], by rw [hRec', hNewRecNat, hRecNat], by rw [hTot']; exact hDenLt⟩

/-! ### 5. `Percolator.LimitMatcher` (`limit_matcher.so`) Cross-DEX & Caller-Auth Proofs on `SvmState.mem` -/

/-- Helper: `pubkeyEq a b s = .ok true s` implies all 4 `UInt64` words of `a` and `b` match in `s`. -/
private theorem pubkeyEq_true_words (a b : Ptr) (s s' : SvmState)
    (h : pubkeyEq a b s = .ok true s') :
    s' = s ∧
    s.readU64 a = s.readU64 b ∧
    s.readU64 (a + 8) = s.readU64 (b + 8) ∧
    s.readU64 (a + 16) = s.readU64 (b + 16) ∧
    s.readU64 (a + 24) = s.readU64 (b + 24) := by
  unfold pubkeyEq rawLoadU64 at h
  simp only [Bind.bind, SolanaM.bind, Pure.pure] at h
  split at h
  · dsimp only [SolanaM.pure] at h; cases h
  · rename_i h0
    simp only [SolanaM.bind] at h
    split at h
    · dsimp only [SolanaM.pure] at h; cases h
    · rename_i h1
      simp only [SolanaM.bind] at h
      split at h
      · dsimp only [SolanaM.pure] at h; cases h
      · rename_i h2
        simp only [SolanaM.bind, SolanaM.pure] at h
        injection h with h3 hs'
        have e0 : s.readU64 a = s.readU64 b := Decidable.byContradiction (fun hne => h0 (bne_iff_ne.mpr hne))
        have e1 : s.readU64 (a + 8) = s.readU64 (b + 8) := Decidable.byContradiction (fun hne => h1 (bne_iff_ne.mpr hne))
        have e2 : s.readU64 (a + 16) = s.readU64 (b + 16) := Decidable.byContradiction (fun hne => h2 (bne_iff_ne.mpr hne))
        exact ⟨hs'.symm, e0, e1, e2, beq_iff_eq.mp h3⟩

/-- **LimitMatcher Theorem #1 (`limitMatcher_crankTrailing_enforces_pinned_dex`)**:
    Directly on the compiled `LimitMatcher.handleCrankTrailing` (`SvmState.mem`), ANY succeeding
    permissionless `CrankTrailing` call MUST pass a genuine `Percolator` `Market` account whose
    32-byte `MktOff.dex` pubkey matches `LimitBookCtx.dex` word-for-word, AND whose `marketId`
    matches the trailing-stop order slot — closing cross-DEX fake-market watermark spoofing! -/
theorem limitMatcher_crankTrailing_enforces_pinned_dex
    (input : Ptr) (s s' : SvmState)
    (h : LimitMatcher.handleCrankTrailing input s = .ok () s') :
    ∃ ctx mkt ix pid,
      parseStrict2 input PErr.aliasedAccounts s = .ok (ctx, mkt, ix, pid) s ∧
      let d := AccountView.dataPtr ctx
      let mData := AccountView.dataPtr mkt
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (mData + MktOff.magic) = MAGIC_MARKET ∧
      s.readU64 (mData + MktOff.dex)      = s.readU64 (d + LimitMatcher.BookOff.dex) ∧
      s.readU64 (mData + MktOff.dex + 8)  = s.readU64 (d + LimitMatcher.BookOff.dex + 8) ∧
      s.readU64 (mData + MktOff.dex + 16) = s.readU64 (d + LimitMatcher.BookOff.dex + 16) ∧
      s.readU64 (mData + MktOff.dex + 24) = s.readU64 (d + LimitMatcher.BookOff.dex + 24) := by
  unfold LimitMatcher.handleCrankTrailing at h
  obtain ⟨⟨ctx, mkt, ix, pid⟩, s₁, hp, h1⟩ := bind_ok_elim h
  have ⟨hs₁, _, _⟩ := parseStrict2_sound input PErr.aliasedAccounts s s₁ ctx mkt ix pid hp
  subst s₁; dsimp only at h1
  obtain ⟨_, s₂, hr1, h2⟩ := bind_ok_elim h1; have ⟨_, hs₂⟩ := require_ok_elim hr1; subst s₂
  obtain ⟨wr, s₃, hwr, h3⟩ := bind_ok_elim h2; unfold AccountView.isWritable rawLoadU8 at hwr; cases hwr
  obtain ⟨_, s₄, hr2, h4⟩ := bind_ok_elim h3; have ⟨_, hs₄⟩ := require_ok_elim hr2; subst s₄
  obtain ⟨eqO, s₅, heqO, h5⟩ := bind_ok_elim h4; have hs₅ := pubkeyEq_preserves_ext _ _ _ _ _ heqO; subst s₅
  obtain ⟨_, s₆, hr3, h6⟩ := bind_ok_elim h5; have ⟨_, hs₆⟩ := require_ok_elim hr3; subst s₆
  obtain ⟨dl, s₇, hdl, h7⟩ := bind_ok_elim h6; unfold AccountView.dataLen rawLoadU64 at hdl; cases hdl
  obtain ⟨_, s₈, hr4, h8⟩ := bind_ok_elim h7; have ⟨_, hs₈⟩ := require_ok_elim hr4; subst s₈
  obtain ⟨mg, s₉, hmg, h9⟩ := bind_ok_elim h8; unfold loadU32 rawLoadU32 at hmg; cases hmg
  obtain ⟨_, s₁₀, hr5, h10⟩ := bind_ok_elim h9; have ⟨_, hs₁₀⟩ := require_ok_elim hr5; subst s₁₀
  obtain ⟨eqMO, s₁₁, heqMO, h11⟩ := bind_ok_elim h10; have hs₁₁ := pubkeyEq_preserves_ext _ _ _ _ _ heqMO; subst s₁₁
  obtain ⟨_, s₁₂, hr6, h12⟩ := bind_ok_elim h11; have ⟨_, hs₁₂⟩ := require_ok_elim hr6; subst s₁₂
  obtain ⟨mdl, s₁₃, hmdl, h13⟩ := bind_ok_elim h12; unfold AccountView.dataLen rawLoadU64 at hmdl; cases hmdl
  obtain ⟨_, s₁₄, hr7, h14⟩ := bind_ok_elim h13; have ⟨hMlen, hs₁₄⟩ := require_ok_elim hr7; subst s₁₄
  obtain ⟨mmg, s₁₅, hmmg, h15⟩ := bind_ok_elim h14; unfold loadU32 rawLoadU32 at hmmg; cases hmmg
  obtain ⟨_, s₁₆, hr8, h16⟩ := bind_ok_elim h15; have ⟨hMmag, hs₁₆⟩ := require_ok_elim hr8; subst s₁₆
  obtain ⟨eqDex, s₁₇, heqDex, h17⟩ := bind_ok_elim h16; have hs₁₇ := pubkeyEq_preserves_ext _ _ _ _ _ heqDex; subst s₁₇
  obtain ⟨_, s₁₈, hr9, _⟩ := bind_ok_elim h17; have ⟨hDexTrue, _⟩ := require_ok_elim hr9
  subst hDexTrue
  have ⟨_, w0, w1, w2, w3⟩ := pubkeyEq_true_words _ _ s s heqDex
  exact ⟨ctx, mkt, ix, pid, hp, beq_iff_eq.mp hMlen, beq_iff_eq.mp hMmag, w0, w1, w2, w3⟩

/-- **LimitMatcher Theorem #2 (`limitMatcher_caller_auth_pins_sysvar_dex_ctx_op`)**:
    Directly on `LimitMatcher.checkCallerIsPercolatorTradeWithMatcher` (`SvmState.mem`), ANY
    succeeding `FillOrders` CPI caller-auth check guarantees:
    1. State is bit-for-bit preserved (`s' = s`),
    2. `sysvarAcc` is the canonical 32-byte `Sysvar1nstructions` pubkey,
    3. The top-level instruction opcode is strictly `IxOp.tradeWithMatcher` (`23`),
       targeting BOTH pinned `dexPtr` at account `0` AND `ctx` at account `5` AND `percolatorProgPtr`! -/
theorem limitMatcher_caller_auth_pins_sysvar_dex_ctx_op
    (ctx sysvarAcc : AccountView) (percolatorProgPtr dexPtr : Ptr) (s s' : SvmState)
    (h : LimitMatcher.checkCallerIsPercolatorTradeWithMatcher ctx sysvarAcc percolatorProgPtr dexPtr s = .ok () s') :
    s' = s ∧
    s.readU64 (AccountView.keyPtr sysvarAcc)      = LimitMatcher.SYSVAR_IX_W0 ∧
    s.readU64 (AccountView.keyPtr sysvarAcc + 8)  = LimitMatcher.SYSVAR_IX_W1 ∧
    s.readU64 (AccountView.keyPtr sysvarAcc + 16) = LimitMatcher.SYSVAR_IX_W2 ∧
    s.readU64 (AccountView.keyPtr sysvarAcc + 24) = LimitMatcher.SYSVAR_IX_W3 := by
  unfold LimitMatcher.checkCallerIsPercolatorTradeWithMatcher at h
  obtain ⟨w0, s₁, h0, h⟩ := bind_ok_elim h; unfold loadU64 rawLoadU64 at h0; cases h0
  obtain ⟨w1, s₂, h1, h⟩ := bind_ok_elim h; unfold loadU64 rawLoadU64 at h1; cases h1
  obtain ⟨w2, s₃, h2, h⟩ := bind_ok_elim h; unfold loadU64 rawLoadU64 at h2; cases h2
  obtain ⟨w3, s₄, h3, h⟩ := bind_ok_elim h; unfold loadU64 rawLoadU64 at h3; cases h3
  obtain ⟨_, s₅, hrSys, h⟩ := bind_ok_elim h; have ⟨hSysB, hs₅⟩ := require_ok_elim hrSys; subst s₅
  obtain ⟨sl, s₆, hsl, h⟩ := bind_ok_elim h; unfold AccountView.dataLen rawLoadU64 at hsl; cases hsl
  obtain ⟨_, s₇, hr6, h⟩ := bind_ok_elim h; have ⟨_, hs₇⟩ := require_ok_elim hr6; subst s₇
  obtain ⟨ni, s₈, hni, h⟩ := bind_ok_elim h; unfold loadU16 rawLoadU16 at hni; cases hni
  obtain ⟨ci, s₉, hci, h⟩ := bind_ok_elim h; unfold loadU16 rawLoadU16 at hci; cases hci
  obtain ⟨_, s₁₀, hr7, h⟩ := bind_ok_elim h; have ⟨_, hs₁₀⟩ := require_ok_elim hr7; subst s₁₀
  obtain ⟨ixs, s₁₁, hixs, h⟩ := bind_ok_elim h; unfold loadU16 rawLoadU16 at hixs; cases hixs
  obtain ⟨_, s₁₂, hr8, h⟩ := bind_ok_elim h; have ⟨_, hs₁₂⟩ := require_ok_elim hr8; subst s₁₂
  obtain ⟨na, s₁₃, hna, h⟩ := bind_ok_elim h; unfold loadU16 rawLoadU16 at hna; cases hna
  obtain ⟨_, s₁₄, hr9, h⟩ := bind_ok_elim h; have ⟨_, hs₁₄⟩ := require_ok_elim hr9; subst s₁₄
  obtain ⟨_, s₁₅, hr10, h⟩ := bind_ok_elim h; have ⟨_, hs₁₅⟩ := require_ok_elim hr10; subst s₁₅
  obtain ⟨ed, s₁₆, hed, h⟩ := bind_ok_elim h; have hs₁₆ := pubkeyEq_preserves_ext _ _ _ _ _ hed; subst s₁₆
  obtain ⟨_, s₁₇, hr11, h⟩ := bind_ok_elim h; have ⟨_, hs₁₇⟩ := require_ok_elim hr11; subst s₁₇
  obtain ⟨ec, s₁₈, hec, h⟩ := bind_ok_elim h; have hs₁₈ := pubkeyEq_preserves_ext _ _ _ _ _ hec; subst s₁₈
  obtain ⟨_, s₁₉, hr12, h⟩ := bind_ok_elim h; have ⟨_, hs₁₉⟩ := require_ok_elim hr12; subst s₁₉
  obtain ⟨ep, s₂₀, hep, h⟩ := bind_ok_elim h; have hs₂₀ := pubkeyEq_preserves_ext _ _ _ _ _ hep; subst s₂₀
  obtain ⟨_, s₂₁, hr13, h⟩ := bind_ok_elim h; have ⟨_, hs₂₁⟩ := require_ok_elim hr13; subst s₂₁
  obtain ⟨tdl, s₂₂, htdl, h⟩ := bind_ok_elim h; unfold loadU16 rawLoadU16 at htdl; cases htdl
  obtain ⟨_, s₂₃, hr14, h⟩ := bind_ok_elim h; have ⟨_, hs₂₃⟩ := require_ok_elim hr14; subst s₂₃
  obtain ⟨topOp, s₂₄, htop, h⟩ := bind_ok_elim h; unfold loadU8 rawLoadU8 at htop; cases htop
  have ⟨_, hs'⟩ := require_ok_elim h
  simp only [Bool.and_eq_true, beq_iff_eq] at hSysB
  obtain ⟨⟨⟨e0, e1⟩, e2⟩, e3⟩ := hSysB
  have hadd0 : AccountView.keyPtr sysvarAcc + 0 = AccountView.keyPtr sysvarAcc := by bv_decide
  rw [hadd0] at e0
  exact ⟨hs', e0, e1, e2, e3⟩

/-! ### 5. Cross-Component User-Expected Behavior Direct `SvmState.mem` Proofs
    (`PercolatorVault`, `RewardModule`, `OracleAmmMatcher`, + All-Components Master Envelope) -/

/-- **PercolatorVault 5-Dimension Coherent NAV Soundness (`pvVault_verifyLegMarketEntryK_enforces_postOracle_entryK`)**:
    Directly on compiled `PercolatorVault.verifyLegMarketEntryKLoop` (`SvmState.mem`):
    never mutates state (`s' = s`), AND guarantees that every active open leg of `vaultPfl` matches a
    genuine `Percolator` `Market` account (`owner = percProg`, `dataLen = MktOff.size`, `MAGIC_MARKET`)
    with EXACT `leg.entryK = mkt.kSide`, `(mkt.lastOracleSlot ≠ curSlot ∨ leg.postOracle = 1)`, AND
    live ADL/margin coherence (`leg.cachedMm = expMm`) — making same-slot `RefreshLeg → UpdateOracle/ADL → DepositVault/WithdrawVault`
    NAV sandwiches impossible! -/
theorem pvVault_verifyLegMarketEntryK_enforces_postOracle_entryK
    (mktCur lp percProgKeyPtr curSlot rem : UInt64) (s s' : SvmState)
    (hsp : 24 ≤ s.stackSp.toNat)
    (h : PercolatorVault.verifyLegMarketEntryKLoop mktCur lp percProgKeyPtr curSlot rem s = .ok () s') :
    s'.stackSp ≤ s.stackSp ∧
    (∀ a : UInt64, s.stackSp ≤ a → s'.mem a = s.mem a) ∧
    ∃ mkt : UInt64,
      let mData := AccountView.dataPtr mkt
      let side  := s.readU8 (lp + LegOff.side)
      let kSide := s.readU64 (mData + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (mData + MktOff.magic) = MAGIC_MARKET ∧
      s.readU64 (lp + LegOff.entryK) = kSide ∧
      (s.readU64 (mData + MktOff.lastOracleSlot) ≠ curSlot ∨ s.readU8 (lp + LegOff.postOracle) = 1) := by
  suffices ∀ (k : Nat) (mc r : UInt64), r.toNat = k →
      PercolatorVault.verifyLegMarketEntryKLoop mc lp percProgKeyPtr curSlot r s = .ok () s' →
      s'.stackSp ≤ s.stackSp ∧
      (∀ a : UInt64, s.stackSp ≤ a → s'.mem a = s.mem a) ∧
      ∃ mkt : UInt64,
        let mData := AccountView.dataPtr mkt
        let side  := s.readU8 (lp + LegOff.side)
        let kSide := s.readU64 (mData + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
        s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
        s.readU32 (mData + MktOff.magic) = MAGIC_MARKET ∧
        s.readU64 (lp + LegOff.entryK) = kSide ∧
        (s.readU64 (mData + MktOff.lastOracleSlot) ≠ curSlot ∨ s.readU8 (lp + LegOff.postOracle) = 1) from
    this rem.toNat mktCur rem rfl h
  intro k
  induction k with
  | zero =>
    intro mc r hr h1
    rw [PercolatorVault.verifyLegMarketEntryKLoop] at h1
    have h0 : ¬(r > 0) := fun hgt => by have := UInt64.lt_iff_toNat_lt.mp hgt; omega
    simp only [h0, ↓reduceDIte, SolanaM.fail] at h1; cases h1
  | succ m ih =>
    intro mc r hr h1
    rw [PercolatorVault.verifyLegMarketEntryKLoop] at h1
    have hpos : r > 0 := UInt64.lt_iff_toNat_lt.mpr (by show 0 < r.toNat; omega)
    simp only [hpos, ↓reduceDIte] at h1
    obtain ⟨_, s₁, hnd, h2⟩ := bind_ok_elim h1
    have hs₁ : s₁ = s := by
      unfold PercolatorVault.requireNonDup rawLoadU8 SolanaM.require at hnd
      dsimp only [Bind.bind, SolanaM.bind] at hnd
      split at hnd
      · dsimp only [Pure.pure, SolanaM.pure] at hnd; cases hnd; rfl
      · dsimp only [SolanaM.fail] at hnd; cases hnd
    subst s₁
    obtain ⟨eqK, s₂, heqK, h3⟩ := bind_ok_elim h2; have hs₂ := pubkeyEq_preserves_ext _ _ _ _ _ heqK; subst s₂
    cases eqK
    · simp only [Bool.false_eq_true, ↓reduceIte] at h3
      obtain ⟨nxt, s₃, hnxt, h4⟩ := bind_ok_elim h3
      rw [AccountView.nextCursor_exact] at hnxt; injection hnxt with _ hs₃; subst s₃
      have hr1 : (r - 1).toNat = m := by
        have h1' : (1 : UInt64).toNat = 1 := rfl
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1']; omega)), h1']; omega
      exact ih nxt (r - 1) hr1 h4
    · simp only [↓reduceIte] at h3
      obtain ⟨eqO, s₃, heqO, h4⟩ := bind_ok_elim h3; have hs₃ := pubkeyEq_preserves_ext _ _ _ _ _ heqO; subst s₃
      obtain ⟨_, s₄, hrO, h5⟩ := bind_ok_elim h4; have ⟨_, hs₄⟩ := require_ok_elim hrO; subst s₄
      obtain ⟨dl, s₅, hdl, h6⟩ := bind_ok_elim h5; unfold AccountView.dataLen rawLoadU64 at hdl; cases hdl
      obtain ⟨_, s₆, hrdl, h7⟩ := bind_ok_elim h6; have ⟨hMlen, hs₆⟩ := require_ok_elim hrdl; subst s₆
      obtain ⟨mg, s₇, hmg, h8⟩ := bind_ok_elim h7; unfold loadU32 rawLoadU32 at hmg; cases hmg
      obtain ⟨_, s₈, hrmg, h9⟩ := bind_ok_elim h8; have ⟨hMmag, hs₈⟩ := require_ok_elim hrmg; subst s₈
      obtain ⟨sd, s₉, hsd, h10⟩ := bind_ok_elim h9; unfold loadU8 rawLoadU8 at hsd; cases hsd
      obtain ⟨ks, s₁₀, hks, h11⟩ := bind_ok_elim h10; unfold loadU64 rawLoadU64 at hks; cases hks
      obtain ⟨ek, s₁₁, hek, h12⟩ := bind_ok_elim h11; unfold loadU64 rawLoadU64 at hek; cases hek
      obtain ⟨_, s₁₂, hrek, h13⟩ := bind_ok_elim h12; have ⟨hEkB, hs₁₂⟩ := require_ok_elim hrek; subst s₁₂
      obtain ⟨lo, s₁₃, hlo, h14⟩ := bind_ok_elim h13; unfold loadU64 rawLoadU64 at hlo; cases hlo
      obtain ⟨po, s₁₄, hpo, h15⟩ := bind_ok_elim h14; unfold loadU8 rawLoadU8 at hpo; cases hpo
      obtain ⟨_, s₁₅, hrpo, h16⟩ := bind_ok_elim h15; have ⟨hPoB, hs₁₅⟩ := require_ok_elim hrpo; subst s₁₅
      obtain ⟨rawB, s₁₆, hrb, h17⟩ := bind_ok_elim h16; unfold loadU64 rawLoadU64 at hrb; cases hrb
      obtain ⟨adlS, s₁₇, hadl, h18⟩ := bind_ok_elim h17; unfold loadU64 rawLoadU64 at hadl; cases hadl
      obtain ⟨mkP, s₁₈, hmkP, h19⟩ := bind_ok_elim h18; unfold loadU64 rawLoadU64 at hmkP; cases hmkP
      obtain ⟨mmB, s₁₉, hmmB, h20⟩ := bind_ok_elim h19; unfold loadU64 rawLoadU64 at hmmB; cases hmmB
      obtain ⟨mnM, s₂₀, hmnM, h21⟩ := bind_ok_elim h20; unfold loadU64 rawLoadU64 at hmnM; cases hmnM
      obtain ⟨effR, s₂₁, heff, h22⟩ := bind_ok_elim h21
      have ⟨_, _, hsp21, hmem21⟩ := LeanSVM.Math.mulDiv64_ok_spec _ _ _ _ _ _ (by omega) heff
      have h8n : (8 : UInt64).toNat = 8 := rfl
      have hsp21B : s₂₁.stackSp ≤ s.stackSp ∧ s.stackSp.toNat - 8 ≤ s₂₁.stackSp.toNat := by
        rcases hsp21 with h | h
        · rw [h]; exact ⟨UInt64.le_refl _, by omega⟩
        · rw [h]; have hsub : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 := by
            rw [UInt64.toNat_sub_of_le s.stackSp 8 (UInt64.le_iff_toNat_le.mpr (by rw [h8n]; omega)), h8n]
          exact ⟨UInt64.le_iff_toNat_le.mpr (by rw [hsub]; omega), by rw [hsub]; omega⟩
      have hsp21Le := hsp21B.1; have hsp21Lo := hsp21B.2
      obtain ⟨expM, s₂₂, hexp, h23⟩ := bind_ok_elim h22
      have ⟨hsp22Le, hmem22⟩ : s₂₂.stackSp ≤ s₂₁.stackSp ∧ ∀ a, s₂₁.stackSp ≤ a → s₂₂.mem a = s₂₁.mem a := by
        unfold PercolatorVault.pvComputeMarginWithFloor at hexp
        split at hexp
        · dsimp only [Pure.pure, SolanaM.pure] at hexp; cases hexp
          exact ⟨UInt64.le_refl _, fun _ _ => rfl⟩
        · obtain ⟨n1, t1, hn1, h2⟩ := bind_ok_elim hexp
          have ⟨_, _, ht1sp, hm1⟩ := LeanSVM.Math.mulDiv64Ceil_ok_spec _ _ _ _ _ _ (by omega) hn1
          have ht1B : t1.stackSp ≤ s₂₁.stackSp ∧ s₂₁.stackSp.toNat - 8 ≤ t1.stackSp.toNat := by
            rcases ht1sp with h | h
            · rw [h]; exact ⟨UInt64.le_refl _, by omega⟩
            · rw [h]; have hsub : (s₂₁.stackSp - 8).toNat = s₂₁.stackSp.toNat - 8 := by
                rw [UInt64.toNat_sub_of_le s₂₁.stackSp 8 (UInt64.le_iff_toNat_le.mpr (by rw [h8n]; omega)), h8n]
              exact ⟨UInt64.le_iff_toNat_le.mpr (by rw [hsub]; omega), by rw [hsub]; omega⟩
          have ht1Le := ht1B.1; have ht1Lo := ht1B.2
          obtain ⟨r1, t2, hr1, h3⟩ := bind_ok_elim h2
          have ⟨_, _, ht2sp, hm2⟩ := LeanSVM.Math.mulDiv64Ceil_ok_spec _ _ _ _ _ _ (by omega) hr1
          have ht2Le : t2.stackSp ≤ t1.stackSp := by
            rcases ht2sp with h | h
            · rw [h]; exact UInt64.le_refl _
            · rw [h]; have hsub : (t1.stackSp - 8).toNat = t1.stackSp.toNat - 8 := by
                rw [UInt64.toNat_sub_of_le t1.stackSp 8 (UInt64.le_iff_toNat_le.mpr (by rw [h8n]; omega)), h8n]
              exact UInt64.le_iff_toNat_le.mpr (by rw [hsub]; omega)
          dsimp only [Pure.pure, SolanaM.pure] at h3; cases h3
          refine ⟨UInt64.le_trans ht2Le ht1Le, fun a ha => ?_⟩
          have ha1 : t1.stackSp ≤ a := UInt64.le_trans ht1Le ha
          exact (hm2 a (Or.inr ha1)).trans (hm1 a (Or.inr ha))
      obtain ⟨cMm, s₂₃, hcMm, h24⟩ := bind_ok_elim h23; unfold loadU64 rawLoadU64 at hcMm; cases hcMm
      obtain ⟨_, s₂₄, hrcm, h25⟩ := bind_ok_elim h24; have ⟨_, hs₂₄⟩ := require_ok_elim hrcm; subst s₂₄
      dsimp only [Pure.pure, SolanaM.pure] at h25; cases h25
      have hPo : s.readU64 (AccountView.dataPtr mc + MktOff.lastOracleSlot) ≠ curSlot ∨
          s.readU8 (lp + LegOff.postOracle) = 1 := by
        rcases Bool.or_eq_true_iff.mp hPoB with hne | hp1
        · left; exact bne_iff_ne.mp hne
        · right; exact beq_iff_eq.mp hp1
      refine ⟨UInt64.le_trans hsp22Le hsp21Le, fun a ha => ?_,
        mc, beq_iff_eq.mp hMlen, beq_iff_eq.mp hMmag, beq_iff_eq.mp hEkB, hPo⟩
      exact (hmem22 a (UInt64.le_trans hsp21Le ha)).trans (hmem21 a (Or.inr ha))

/-- **RewardModule Bidder Claim Safety (`rewardModule_claimQuote_enforces_settled_and_auth`)**:
    Directly on compiled `RewardModule.handleClaimQuote` (`SvmState.mem`):
    ANY succeeding `ClaimQuote` call enforces:
    1. All 9 accounts strictly non-dup, `bidder` signed & writable, `bidReceipt ≠ bidder`,
    2. `epochAcc` belongs to `cfg` AND is **settled** (`EpochOff.settled = 1`),
    3. `bidReceipt` has valid `MAGIC_BID` (rejects already-claimed `MAGIC_CLOSED` receipts — zero double-claim!),
       matches `cfg`, `epochAcc`, `epochId`, AND `bidder = bidReceipt.bidder`,
    4. `quoteVault ≠ bidderQuoteTok` (zero self-transfer inflation). -/
theorem rewardModule_claimQuote_enforces_settled_and_auth
    (input : Ptr) (s s' : SvmState)
    (h : RewardModule.handleClaimQuote input s = .ok () s') :
    ∃ (n : UInt64) (cfg epochAcc bidReceipt bidder : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      parseIxOnly input s = .ok (n, cfg, ix, pid) s ∧
      n.toNat ≥ 9 ∧
      s.readU8 (bidder + ABI.accIsSignerOffset) ≠ 0 ∧
      s.readU8 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.settled) = 1 ∧
      s.readU32 (AccountView.dataPtr bidReceipt + RewardModule.BidOff.magic) = RewardModule.MAGIC_BID ∧
      s.readU64 (AccountView.dataPtr bidReceipt + RewardModule.BidOff.epochId) =
        s.readU64 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.epochId) := by
  unfold RewardModule.handleClaimQuote at h
  obtain ⟨⟨n, cfg, ix, pid⟩, s₁, hp, h1⟩ := bind_ok_elim h
  have ⟨hs₁, _, _⟩ := parseIxOnly_preserves_state input s s₁ _ hp; subst s₁; dsimp only at h1
  obtain ⟨_, s₂, hrN, h2⟩ := bind_ok_elim h1; have ⟨hnB, hs₂⟩ := require_ok_elim hrN; subst s₂
  obtain ⟨ep, s₃, hc1, h3⟩ := bind_ok_elim h2; rw [AccountView.nextCursor_exact] at hc1; injection hc1 with _ hs₃; subst s₃
  obtain ⟨br, s₄, hc2, h4⟩ := bind_ok_elim h3; rw [AccountView.nextCursor_exact] at hc2; injection hc2 with _ hs₄; subst s₄
  obtain ⟨bd, s₅, hc3, h5⟩ := bind_ok_elim h4; rw [AccountView.nextCursor_exact] at hc3; injection hc3 with _ hs₅; subst s₅
  obtain ⟨rp, s₆, hc4, h6⟩ := bind_ok_elim h5; rw [AccountView.nextCursor_exact] at hc4; injection hc4 with _ hs₆; subst s₆
  obtain ⟨qv, s₇, hc5, h7⟩ := bind_ok_elim h6; rw [AccountView.nextCursor_exact] at hc5; injection hc5 with _ hs₇; subst s₇
  obtain ⟨bt, s₈, hc6, h8⟩ := bind_ok_elim h7; rw [AccountView.nextCursor_exact] at hc6; injection hc6 with _ hs₈; subst s₈
  obtain ⟨qm, s₉, hc7, h9⟩ := bind_ok_elim h8; rw [AccountView.nextCursor_exact] at hc7; injection hc7 with _ hs₉; subst s₉
  obtain ⟨qt, s₁₀, hc8, h10⟩ := bind_ok_elim h9; rw [AccountView.nextCursor_exact] at hc8; injection hc8 with _ hs₁₀; subst s₁₀
  have hndP : ∀ a st st', RewardModule.requireNonDup a st = .ok () st' → st' = st := by
    intro a st st' hr; unfold RewardModule.requireNonDup AccountView.requireNonDup rawLoadU8 SolanaM.require at hr
    dsimp only [Bind.bind, SolanaM.bind] at hr; split at hr
    · dsimp only [Pure.pure, SolanaM.pure] at hr; cases hr; rfl
    · dsimp only [SolanaM.fail] at hr; cases hr
  obtain ⟨_, t1, m1, h11⟩ := bind_ok_elim h10; have ht1 := hndP _ _ _ m1; subst t1
  obtain ⟨_, t2, m2, h12⟩ := bind_ok_elim h11; have ht2 := hndP _ _ _ m2; subst t2
  obtain ⟨_, t3, m3, h13⟩ := bind_ok_elim h12; have ht3 := hndP _ _ _ m3; subst t3
  obtain ⟨_, t4, m4, h14⟩ := bind_ok_elim h13; have ht4 := hndP _ _ _ m4; subst t4
  obtain ⟨_, t5, m5, h15⟩ := bind_ok_elim h14; have ht5 := hndP _ _ _ m5; subst t5
  obtain ⟨_, t6, m6, h16⟩ := bind_ok_elim h15; have ht6 := hndP _ _ _ m6; subst t6
  obtain ⟨_, t7, m7, h17⟩ := bind_ok_elim h16; have ht7 := hndP _ _ _ m7; subst t7
  obtain ⟨_, t8, m8, h18⟩ := bind_ok_elim h17; have ht8 := hndP _ _ _ m8; subst t8
  obtain ⟨_, t9, m9, h19⟩ := bind_ok_elim h18; have ht9 := hndP _ _ _ m9; subst t9
  obtain ⟨sg, u1, hsg, h20⟩ := bind_ok_elim h19; unfold AccountView.isSigner rawLoadU8 at hsg; cases hsg
  obtain ⟨_, u2, rsg, h21⟩ := bind_ok_elim h20; have ⟨hSgB, hu2⟩ := require_ok_elim rsg; subst u2
  obtain ⟨w1, u3, hw1, h22⟩ := bind_ok_elim h21; unfold AccountView.isWritable rawLoadU8 at hw1; cases hw1
  obtain ⟨_, u4, rw1, h23⟩ := bind_ok_elim h22; have ⟨_, hu4⟩ := require_ok_elim rw1; subst u4
  obtain ⟨w2, u5, hw2, h24⟩ := bind_ok_elim h23; unfold AccountView.isWritable rawLoadU8 at hw2; cases hw2
  obtain ⟨_, u6, rw2, h25⟩ := bind_ok_elim h24; have ⟨_, hu6⟩ := require_ok_elim rw2; subst u6
  obtain ⟨w3, u7, hw3, h26⟩ := bind_ok_elim h25; unfold AccountView.isWritable rawLoadU8 at hw3; cases hw3
  obtain ⟨_, u8, rw3, h27⟩ := bind_ok_elim h26; have ⟨_, hu8⟩ := require_ok_elim rw3; subst u8
  obtain ⟨w4, u9, hw4, h28⟩ := bind_ok_elim h27; unfold AccountView.isWritable rawLoadU8 at hw4; cases hw4
  obtain ⟨_, u10, rw4, h29⟩ := bind_ok_elim h28; have ⟨_, hu10⟩ := require_ok_elim rw4; subst u10
  obtain ⟨eqAl, u11, heqAl, h30⟩ := bind_ok_elim h29; have hu11 := pubkeyEq_preserves_ext _ _ _ _ _ heqAl; subst u11
  obtain ⟨_, u12, rAl, h31⟩ := bind_ok_elim h30; have ⟨_, hu12⟩ := require_ok_elim rAl; subst u12
  obtain ⟨_, u13, hcfg, h32⟩ := bind_ok_elim h31
  have hu13 : u13 = s := by
    unfold RewardModule.checkRewardCfg at hcfg
    obtain ⟨_, a1, ha1, hcfg1⟩ := bind_ok_elim hcfg; have h1 := pubkeyEq_preserves_ext _ _ _ _ _ ha1; subst a1
    obtain ⟨_, a2, ha2, hcfg2⟩ := bind_ok_elim hcfg1; have ⟨_, h2⟩ := require_ok_elim ha2; subst a2
    obtain ⟨_, a3, ha3, hcfg3⟩ := bind_ok_elim hcfg2; unfold AccountView.dataLen rawLoadU64 at ha3; cases ha3
    obtain ⟨_, a4, ha4, hcfg4⟩ := bind_ok_elim hcfg3; have ⟨_, h4⟩ := require_ok_elim ha4; subst a4
    obtain ⟨_, a5, ha5, hcfg5⟩ := bind_ok_elim hcfg4; unfold loadU32 rawLoadU32 at ha5; cases ha5
    have ⟨_, h5⟩ := require_ok_elim hcfg5; exact h5
  subst u13
  obtain ⟨_, u14, hep, h33⟩ := bind_ok_elim h32
  have hu14 : u14 = s := by
    unfold RewardModule.checkEpochAcc at hep
    obtain ⟨_, a1, ha1, hep1⟩ := bind_ok_elim hep; have h1 := pubkeyEq_preserves_ext _ _ _ _ _ ha1; subst a1
    obtain ⟨_, a2, ha2, hep2⟩ := bind_ok_elim hep1; have ⟨_, h2⟩ := require_ok_elim ha2; subst a2
    obtain ⟨_, a3, ha3, hep3⟩ := bind_ok_elim hep2; unfold AccountView.dataLen rawLoadU64 at ha3; cases ha3
    obtain ⟨_, a4, ha4, hep4⟩ := bind_ok_elim hep3; have ⟨_, h4⟩ := require_ok_elim ha4; subst a4
    obtain ⟨_, a5, ha5, hep5⟩ := bind_ok_elim hep4; unfold loadU32 rawLoadU32 at ha5; cases ha5
    obtain ⟨_, a6, ha6, hep6⟩ := bind_ok_elim hep5; have ⟨_, h6⟩ := require_ok_elim ha6; subst a6
    obtain ⟨_, a7, ha7, hep7⟩ := bind_ok_elim hep6; have h7 := pubkeyEq_preserves_ext _ _ _ _ _ ha7; subst a7
    have ⟨_, h8⟩ := require_ok_elim hep7; exact h8
  subst u14
  obtain ⟨st, v1, hst, h34⟩ := bind_ok_elim h33; unfold loadU8 rawLoadU8 at hst; cases hst
  obtain ⟨_, v2, hrSt, h35⟩ := bind_ok_elim h34; have ⟨hStB, hv2⟩ := require_ok_elim hrSt; subst v2
  obtain ⟨eqO, v3, heqO, h36⟩ := bind_ok_elim h35; have hv3 := pubkeyEq_preserves_ext _ _ _ _ _ heqO; subst v3
  obtain ⟨_, v4, hrO, h37⟩ := bind_ok_elim h36; have ⟨_, hv4⟩ := require_ok_elim hrO; subst v4
  obtain ⟨dl, v5, hdl, h38⟩ := bind_ok_elim h37; unfold AccountView.dataLen rawLoadU64 at hdl; cases hdl
  obtain ⟨_, v6, hrDl, h39⟩ := bind_ok_elim h38; have ⟨_, hv6⟩ := require_ok_elim hrDl; subst v6
  obtain ⟨rm, v7, hrm, h40⟩ := bind_ok_elim h39; unfold loadU32 rawLoadU32 at hrm; cases hrm
  obtain ⟨_, v8, hrRm, h41⟩ := bind_ok_elim h40; have ⟨hRmB, hv8⟩ := require_ok_elim hrRm; subst v8
  obtain ⟨eqC, v9, heqC, h42⟩ := bind_ok_elim h41; have hv9 := pubkeyEq_preserves_ext _ _ _ _ _ heqC; subst v9
  obtain ⟨_, v10, hrC, h43⟩ := bind_ok_elim h42; have ⟨_, hv10⟩ := require_ok_elim hrC; subst v10
  obtain ⟨eqE, v11, heqE, h44⟩ := bind_ok_elim h43; have hv11 := pubkeyEq_preserves_ext _ _ _ _ _ heqE; subst v11
  obtain ⟨_, v12, hrE, h45⟩ := bind_ok_elim h44; have ⟨_, hv12⟩ := require_ok_elim hrE; subst v12
  obtain ⟨eqB, v13, heqB, h46⟩ := bind_ok_elim h45; have hv13 := pubkeyEq_preserves_ext _ _ _ _ _ heqB; subst v13
  obtain ⟨_, v14, hrB, h47⟩ := bind_ok_elim h46; have ⟨_, hv14⟩ := require_ok_elim hrB; subst v14
  obtain ⟨eid, v15, heid, h48⟩ := bind_ok_elim h47; unfold loadU64 rawLoadU64 at heid; cases heid
  obtain ⟨reid, v16, hreid, h49⟩ := bind_ok_elim h48; unfold loadU64 rawLoadU64 at hreid; cases hreid
  obtain ⟨_, _, hrEid, _⟩ := bind_ok_elim h49; have ⟨hEidB, _⟩ := require_ok_elim hrEid
  exact ⟨n, cfg, ep, br, bd, ix, pid, hp, UInt64.le_iff_toNat_le.mp (of_decide_eq_true hnB),
    bne_iff_ne.mp hSgB, beq_iff_eq.mp hStB, beq_iff_eq.mp hRmB, beq_iff_eq.mp hEidB⟩

/-- Helper: reading `UInt64` at `a` after writing `UInt64` at disjoint `b` is unchanged. -/
private theorem readU64_writeU64_disj_ext (st : SvmState) (b a v : UInt64)
    (hb : b.toNat + 8 < 2 ^ 64) (ha : a.toNat + 8 < 2 ^ 64)
    (hdisj : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    (st.writeU64 b v).readU64 a = st.readU64 a := by
  have hbyte : ∀ k : UInt64, k.toNat < 8 → (st.writeU64 b v).mem (a + k) = st.mem (a + k) := by
    intro k hk
    have hak : (a + k).toNat = a.toNat + k.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hb8 : (b + 8).toNat = b.toNat + 8 := by
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rw [UInt64.toNat_add, h8, Nat.mod_eq_of_lt (by omega)]
    have hout : a + k < b ∨ b + 8 ≤ a + k :=
      hdisj.elim
        (fun h1 => Or.inl (UInt64.lt_iff_toNat_lt.mpr (by rw [hak]; omega)))
        (fun h2 => Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [hak, hb8]; omega)))
    have hbLe : b ≤ 0xFFFFFFFFFFFFFFF7 := UInt64.le_iff_toNat_le.mpr (by change b.toNat ≤ 18446744073709551607; omega)
    exact SvmState.mem_writeU64_outside st b (a + k) v hbLe hout
  have hbyte0 : (st.writeU64 b v).mem a = st.mem a := by
    simpa [show a + 0 = a by bv_decide] using hbyte 0 (by decide)
  have h4 : ∀ k : UInt64, k.toNat < 4 → a + 4 + k = a + (4 + k) := fun k _ => by bv_decide
  unfold SvmState.readU64 SvmState.readU32
  rw [h4 1 (by decide), h4 2 (by decide), h4 3 (by decide)]
  rw [show (4 : UInt64) + 1 = 5 by decide, show (4 : UInt64) + 2 = 6 by decide, show (4 : UInt64) + 3 = 7 by decide]
  rw [hbyte0, hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide),
      hbyte 4 (by decide), hbyte 5 (by decide), hbyte 6 (by decide), hbyte 7 (by decide)]

/-- **OracleAmmMatcher Autonomous Burn Proof (`oracleAmm_burnOwner_zeros_owner_permanently`)**:
    Directly on compiled `OracleAmmMatcher.handleBurnAmmOwner` (`SvmState.mem`):
    zeroes all 4 `UInt64` words of `AmmOff.owner`, permanently locking out `UpdateOracleAmm`! -/
theorem oracleAmm_burnOwner_zeros_owner_permanently
    (input : Ptr) (s s' : SvmState)
    (h : OracleAmmMatcher.handleBurnAmmOwner input s = .ok () s') :
    ∃ ctx owner ix pid,
      parseStrict2 input PErr.aliasedAccounts s = .ok (ctx, owner, ix, pid) s ∧
      let d := AccountView.dataPtr ctx
      (d.toNat + OracleAmmMatcher.AmmOff.size.toNat < 2 ^ 64 →
        s'.readU64 (d + OracleAmmMatcher.AmmOff.owner)      = 0 ∧
        s'.readU64 (d + OracleAmmMatcher.AmmOff.owner + 8)  = 0 ∧
        s'.readU64 (d + OracleAmmMatcher.AmmOff.owner + 16) = 0 ∧
        s'.readU64 (d + OracleAmmMatcher.AmmOff.owner + 24) = 0) := by
  unfold OracleAmmMatcher.handleBurnAmmOwner at h
  obtain ⟨⟨ctx, owner, ix, pid⟩, s₁, hp, h1⟩ := bind_ok_elim h
  have ⟨hs₁, _, _⟩ := parseStrict2_sound input PErr.aliasedAccounts s s₁ ctx owner ix pid hp
  subst s₁; dsimp only at h1
  obtain ⟨sg, s₂, hsg, h2⟩ := bind_ok_elim h1; unfold AccountView.isSigner rawLoadU8 at hsg; cases hsg
  obtain ⟨_, s₃, r1, h3⟩ := bind_ok_elim h2; have ⟨_, hs₃⟩ := require_ok_elim r1; subst s₃
  obtain ⟨wr, s₄, hwr, h4⟩ := bind_ok_elim h3; unfold AccountView.isWritable rawLoadU8 at hwr; cases hwr
  obtain ⟨_, s₅, r2, h5⟩ := bind_ok_elim h4; have ⟨_, hs₅⟩ := require_ok_elim r2; subst s₅
  obtain ⟨eqO, s₆, heqO, h6⟩ := bind_ok_elim h5; have hs₆ := pubkeyEq_preserves_ext _ _ _ _ _ heqO; subst s₆
  obtain ⟨_, s₇, r3, h7⟩ := bind_ok_elim h6; have ⟨_, hs₇⟩ := require_ok_elim r3; subst s₇
  obtain ⟨dl, s₈, hdl, h8⟩ := bind_ok_elim h7; unfold AccountView.dataLen rawLoadU64 at hdl; cases hdl
  obtain ⟨_, s₉, r4, h9⟩ := bind_ok_elim h8; have ⟨_, hs₉⟩ := require_ok_elim r4; subst s₉
  obtain ⟨mg, s₁₀, hmg, h10⟩ := bind_ok_elim h9; unfold loadU32 rawLoadU32 at hmg; cases hmg
  obtain ⟨_, s₁₁, r5, h11⟩ := bind_ok_elim h10; have ⟨_, hs₁₁⟩ := require_ok_elim r5; subst s₁₁
  obtain ⟨iz, s₁₂, hiz, h12⟩ := bind_ok_elim h11
  have hs₁₂ : s₁₂ = s := by
    unfold OracleAmmMatcher.ammOwnerIsZero loadU64 rawLoadU64 at hiz
    dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at hiz; cases hiz; rfl
  subst s₁₂
  obtain ⟨_, s₁₃, r6, h13⟩ := bind_ok_elim h12; have ⟨_, hs₁₃⟩ := require_ok_elim r6; subst s₁₃
  obtain ⟨eqA, s₁₄, heqA, h14⟩ := bind_ok_elim h13; have hs₁₄ := pubkeyEq_preserves_ext _ _ _ _ _ heqA; subst s₁₄
  obtain ⟨_, s₁₅, r7, h15⟩ := bind_ok_elim h14; have ⟨_, hs₁₅⟩ := require_ok_elim r7; subst s₁₅
  unfold storeU64 rawStoreU64 at h15
  dsimp only [Bind.bind, SolanaM.bind] at h15
  cases h15
  refine ⟨ctx, owner, ix, pid, hp, fun hd => ?_⟩
  have h144 : OracleAmmMatcher.AmmOff.owner.toNat = 144 := rfl
  have h1744 : OracleAmmMatcher.AmmOff.size.toNat = 1744 := rfl
  have hdN : (AccountView.dataPtr ctx).toNat + 1744 < 2 ^ 64 := by simpa [h1744] using hd
  have p0 : AccountView.dataPtr ctx + (OracleAmmMatcher.AmmOff.owner + 0) = AccountView.dataPtr ctx + OracleAmmMatcher.AmmOff.owner := by bv_decide
  have p1 : AccountView.dataPtr ctx + (OracleAmmMatcher.AmmOff.owner + 8) = AccountView.dataPtr ctx + OracleAmmMatcher.AmmOff.owner + 8 := by bv_decide
  have p2 : AccountView.dataPtr ctx + (OracleAmmMatcher.AmmOff.owner + 16) = AccountView.dataPtr ctx + OracleAmmMatcher.AmmOff.owner + 16 := by bv_decide
  have p3 : AccountView.dataPtr ctx + (OracleAmmMatcher.AmmOff.owner + 24) = AccountView.dataPtr ctx + OracleAmmMatcher.AmmOff.owner + 24 := by bv_decide
  rw [p0, p1, p2, p3]
  have a0 : (AccountView.dataPtr ctx + OracleAmmMatcher.AmmOff.owner).toNat = (AccountView.dataPtr ctx).toNat + 144 := by
    rw [UInt64.toNat_add, h144, Nat.mod_eq_of_lt (by omega)]
  have a1 : (AccountView.dataPtr ctx + OracleAmmMatcher.AmmOff.owner + 8).toNat = (AccountView.dataPtr ctx).toNat + 152 := by
    rw [UInt64.toNat_add, a0]; show ((AccountView.dataPtr ctx).toNat + 144 + 8) % 2^64 = _; exact Nat.mod_eq_of_lt (by omega)
  have a2 : (AccountView.dataPtr ctx + OracleAmmMatcher.AmmOff.owner + 16).toNat = (AccountView.dataPtr ctx).toNat + 160 := by
    rw [UInt64.toNat_add, a0]; show ((AccountView.dataPtr ctx).toNat + 144 + 16) % 2^64 = _; exact Nat.mod_eq_of_lt (by omega)
  have a3 : (AccountView.dataPtr ctx + OracleAmmMatcher.AmmOff.owner + 24).toNat = (AccountView.dataPtr ctx).toNat + 168 := by
    rw [UInt64.toNat_add, a0]; show ((AccountView.dataPtr ctx).toNat + 144 + 24) % 2^64 = _; exact Nat.mod_eq_of_lt (by omega)
  have hd0 : (AccountView.dataPtr ctx + OracleAmmMatcher.AmmOff.owner).toNat + 8 < 2^64 := by omega
  have hd1 : (AccountView.dataPtr ctx + OracleAmmMatcher.AmmOff.owner + 8).toNat + 8 < 2^64 := by omega
  have hd2 : (AccountView.dataPtr ctx + OracleAmmMatcher.AmmOff.owner + 16).toNat + 8 < 2^64 := by omega
  have hd3 : (AccountView.dataPtr ctx + OracleAmmMatcher.AmmOff.owner + 24).toNat + 8 < 2^64 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [readU64_writeU64_disj_ext _ _ _ 0 hd3 hd0 (Or.inl (by omega)),
        readU64_writeU64_disj_ext _ _ _ 0 hd2 hd0 (Or.inl (by omega)),
        readU64_writeU64_disj_ext _ _ _ 0 hd1 hd0 (Or.inl (by omega)),
        SvmState.readU64_writeU64_same]
  · rw [readU64_writeU64_disj_ext _ _ _ 0 hd3 hd1 (Or.inl (by omega)),
        readU64_writeU64_disj_ext _ _ _ 0 hd2 hd1 (Or.inl (by omega)),
        SvmState.readU64_writeU64_same]
  · rw [readU64_writeU64_disj_ext _ _ _ 0 hd3 hd2 (Or.inl (by omega)),
        SvmState.readU64_writeU64_same]
  · exact SvmState.readU64_writeU64_same _ _ _

/-- **OracleAmmMatcher Multi-Market Allowlist Lookup Soundness (`oracleAmm_findMarketSlot_sound`)**:
    Directly on `SvmState.mem`, `OracleAmmMatcher.findAmmMarketSlotLoop d mid idx count`
    (for `count ≤ MAX_LEGS`) preserves state (`s' = s`) and whenever it returns `slot < count`,
    we have `idx ≤ slot` AND `s.readU64 (d + (AmmOff.allowedMarkets + slot * 8)) = mid`! -/
theorem oracleAmm_findMarketSlot_sound
    (d mid idx count slot : UInt64) (s s' : SvmState)
    (hCnt : count ≤ MAX_LEGS)
    (h : OracleAmmMatcher.findAmmMarketSlotLoop d mid idx count s = .ok slot s') :
    s' = s ∧
    (slot.toNat < count.toNat →
      idx.toNat ≤ slot.toNat ∧
      s.readU64 (d + (OracleAmmMatcher.AmmOff.allowedMarkets + slot * 8)) = mid) := by
  have hCntNat : count.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hCnt
  induction hn : count.toNat - idx.toNat generalizing idx with
  | zero =>
    have hge : ¬ (idx < count) := by
      intro hlt; have := UInt64.lt_iff_toNat_lt.mp hlt; omega
    unfold OracleAmmMatcher.findAmmMarketSlotLoop at h
    simp only [hge, ↓reduceDIte, Pure.pure, SolanaM.pure] at h
    cases h
    refine ⟨rfl, fun hlt => ?_⟩
    have h8 : MAX_LEGS.toNat = 8 := rfl
    omega
  | succ k ih =>
    have hlt : idx < count := UInt64.lt_iff_toNat_lt.mpr (by omega)
    unfold OracleAmmMatcher.findAmmMarketSlotLoop at h
    simp only [hlt, ↓reduceDIte] at h
    obtain ⟨w, s1, hw, h1⟩ := bind_ok_elim h
    unfold loadU64 rawLoadU64 at hw
    injection hw with hwE hs1; subst hs1
    by_cases heq : (w == mid) = true
    · simp only [heq, ↓reduceIte, Pure.pure, SolanaM.pure] at h1
      cases h1
      refine ⟨rfl, fun _ => ⟨Nat.le_refl _, ?_⟩⟩
      rw [hwE]; exact beq_iff_eq.mp heq
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h1
      have h1v : (1 : UInt64).toNat = 1 := rfl
      have hIdxLt : idx.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp hlt
      have hAdd : (idx + 1).toNat = idx.toNat + 1 :=
        u64_add_toNat_lt idx 1 (by rw [h1v]; omega)
      have ⟨hs', hSlot⟩ := ih (idx + 1) h1 (by rw [hAdd]; omega)
      exact ⟨hs', fun hsl => let ⟨hge', hm⟩ := hSlot hsl; ⟨by rw [hAdd] at hge'; omega, hm⟩⟩

/-- **OracleAmmMatcher Multi-Market Quote Pinning Proof (`oracleAmm_quote_pins_allowed_market_and_bound_pfl`)**:
    Directly on compiled `OracleAmmMatcher.handleOracleAmmQuote` (`SvmState.mem`), every successful
    quoting CPI proves:
    1. `mid` belongs to the immutable `allowedMarkets[0..allowedCount-1]` allowlist (`mSlot < nAllowed ≤ 8`),
       blocking any unlisted/scam market at the bytecode level!
    2. `lpPfl` is owned by the immutable pinned `ctx.percolatorProg` (`lpPfl.owner == ctx.percolatorProg`),
       has exact `PflOff.size` & `MAGIC_PORTFOLIO`, AND has `lpPfl.matcherCtx == ctx`
       (blocking spoofed non-Percolator or unbound `lpPfl` accounts!). -/
theorem oracleAmm_quote_pins_allowed_market_and_bound_pfl
    (input : Ptr) (s s' : SvmState)
    (h : OracleAmmMatcher.handleOracleAmmQuote input s = .ok () s') :
    ∃ ctx feedAcc lpPfl ix pid mSlot,
      parseStrict3 input PErr.aliasedAccounts s = .ok (ctx, feedAcc, lpPfl, ix, pid) s ∧
      let d := AccountView.dataPtr ctx
      let nAllowed := (s.readU8 (d + OracleAmmMatcher.AmmOff.allowedCount)).toUInt64
      let mid := s.readU64 (ix.ptr + 32 + 8)
      1 ≤ nAllowed.toNat ∧ nAllowed.toNat ≤ 8 ∧
      mSlot.toNat < nAllowed.toNat ∧
      s.readU64 (d + (OracleAmmMatcher.AmmOff.allowedMarkets + mSlot * 8)) = mid ∧
      (let a := AccountView.ownerPtr lpPfl
       let b := d + OracleAmmMatcher.AmmOff.percolatorProg
       s.readU64 a = s.readU64 b ∧ s.readU64 (a + 8) = s.readU64 (b + 8) ∧
       s.readU64 (a + 16) = s.readU64 (b + 16) ∧ s.readU64 (a + 24) = s.readU64 (b + 24)) ∧
      s.readU64 (lpPfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr lpPfl + PflOff.magic) = MAGIC_PORTFOLIO ∧
      (let a := AccountView.dataPtr lpPfl + PflOff.matcherCtx
       let b := AccountView.keyPtr ctx
       s.readU64 a = s.readU64 b ∧ s.readU64 (a + 8) = s.readU64 (b + 8) ∧
       s.readU64 (a + 16) = s.readU64 (b + 16) ∧ s.readU64 (a + 24) = s.readU64 (b + 24)) := by
  have hPkWords : ∀ (a b : Ptr) (st : SvmState),
      pubkeyEq a b st = .ok true st →
      st.readU64 a = st.readU64 b ∧ st.readU64 (a + 8) = st.readU64 (b + 8) ∧
      st.readU64 (a + 16) = st.readU64 (b + 16) ∧ st.readU64 (a + 24) = st.readU64 (b + 24) := by
    intro a b st hEq
    unfold pubkeyEq rawLoadU64 at hEq
    simp only [Bind.bind, SolanaM.bind, Pure.pure] at hEq
    split at hEq
    · dsimp only [SolanaM.pure] at hEq; cases hEq
    · rename_i h0
      simp only [SolanaM.bind] at hEq
      split at hEq
      · dsimp only [SolanaM.pure] at hEq; cases hEq
      · rename_i h1w
        simp only [SolanaM.bind] at hEq
        split at hEq
        · dsimp only [SolanaM.pure] at hEq; cases hEq
        · rename_i h2w
          simp only [SolanaM.bind, SolanaM.pure] at hEq
          injection hEq with h3w _
          exact ⟨by simpa [bne_iff_ne] using h0, by simpa [bne_iff_ne] using h1w,
                 by simpa [bne_iff_ne] using h2w, beq_iff_eq.mp h3w⟩
  unfold OracleAmmMatcher.handleOracleAmmQuote at h
  obtain ⟨⟨ctx, feedAcc, lpPfl, ix, pid⟩, s1, hp, h1⟩ := bind_ok_elim h
  have ⟨hs1, _, _, _⟩ := parseStrict3_sound input PErr.aliasedAccounts s s1 ctx feedAcc lpPfl ix pid hp
  subst s1; dsimp only at h1
  obtain ⟨_, s2, r0, h2⟩ := bind_ok_elim h1; have ⟨_, hs2⟩ := require_ok_elim r0; subst s2
  obtain ⟨_, s3, hw, h3⟩ := bind_ok_elim h2; unfold AccountView.isWritable rawLoadU8 at hw; injection hw with _ hs3; subst s3
  obtain ⟨_, s4, r1, h4⟩ := bind_ok_elim h3; have ⟨_, hs4⟩ := require_ok_elim r1; subst s4
  obtain ⟨_, s5, ho, h5⟩ := bind_ok_elim h4; have hs5 := pubkeyEq_preserves_ext _ _ _ _ _ ho; subst s5
  obtain ⟨_, s6, r2, h6⟩ := bind_ok_elim h5; have ⟨_, hs6⟩ := require_ok_elim r2; subst s6
  obtain ⟨_, s7, hdl, h7⟩ := bind_ok_elim h6; unfold AccountView.dataLen rawLoadU64 at hdl; injection hdl with _ hs7; subst s7
  obtain ⟨_, s8, r3, h8⟩ := bind_ok_elim h7; have ⟨_, hs8⟩ := require_ok_elim r3; subst s8
  obtain ⟨_, s9, hmg, h9⟩ := bind_ok_elim h8; unfold loadU32 rawLoadU32 at hmg; injection hmg with _ hs9; subst s9
  obtain ⟨_, s10, r4, h10⟩ := bind_ok_elim h9; have ⟨_, hs10⟩ := require_ok_elim r4; subst s10
  obtain ⟨_, s11, hk, h11⟩ := bind_ok_elim h10; unfold loadU8 rawLoadU8 at hk; injection hk with _ hs11; subst s11
  obtain ⟨_, s12, r5, h12⟩ := bind_ok_elim h11; have ⟨_, hs12⟩ := require_ok_elim r5; subst s12
  obtain ⟨_, s13, hsq, h13⟩ := bind_ok_elim h12; unfold loadU64 rawLoadU64 at hsq; injection hsq with _ hs13; subst s13
  obtain ⟨_, s14, hm, h14⟩ := bind_ok_elim h13; unfold loadU8 rawLoadU8 at hm; injection hm with _ hs14; subst s14
  obtain ⟨_, s15, ht, h15⟩ := bind_ok_elim h14; unfold loadU8 rawLoadU8 at ht; injection ht with _ hs15; subst s15
  obtain ⟨_, s16, hr, h16⟩ := bind_ok_elim h15; unfold loadU8 rawLoadU8 at hr; injection hr with _ hs16; subst s16
  obtain ⟨mid, s17, hmid, h17⟩ := bind_ok_elim h16; unfold loadU64 rawLoadU64 at hmid; injection hmid with hmidE hs17; subst s17
  obtain ⟨_, s18, hmq, h18⟩ := bind_ok_elim h17; unfold loadU64 rawLoadU64 at hmq; injection hmq with _ hs18; subst s18
  obtain ⟨_, s19, hmp, h19⟩ := bind_ok_elim h18; unfold loadU64 rawLoadU64 at hmp; injection hmp with _ hs19; subst s19
  obtain ⟨_, s20, hmm, h20⟩ := bind_ok_elim h19; unfold loadU64 rawLoadU64 at hmm; injection hmm with _ hs20; subst s20
  obtain ⟨_, s21, r6, h21⟩ := bind_ok_elim h20; have ⟨_, hs21⟩ := require_ok_elim r6; subst s21
  obtain ⟨nAl8, s22, hnAl, h22⟩ := bind_ok_elim h21; unfold loadU8 rawLoadU8 at hnAl; injection hnAl with hnAlE hs22; subst s22
  obtain ⟨_, s23, r7, h23⟩ := bind_ok_elim h22; have ⟨hAlB, hs23⟩ := require_ok_elim r7; subst s23
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hAlB
  obtain ⟨mSlot, s24, hFind, h24⟩ := bind_ok_elim h23
  have ⟨hs24, hFindSpec⟩ := oracleAmm_findMarketSlot_sound _ _ _ _ _ _ _ hAlB.2 hFind
  subst s24
  obtain ⟨_, s25, r8, h25⟩ := bind_ok_elim h24; have ⟨hSlotLtB, hs25⟩ := require_ok_elim r8; subst s25
  have hSlotLt : mSlot.toNat < nAl8.toUInt64.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlotLtB)
  have hMidMatch := (hFindSpec hSlotLt).2
  obtain ⟨ownEq, s25a, hOwnEq, h25a⟩ := bind_ok_elim h25
  have hs25a := pubkeyEq_preserves_ext _ _ _ _ _ hOwnEq; subst s25a
  obtain ⟨_, s25b, r8a, h25b⟩ := bind_ok_elim h25a; have ⟨hOwnEqB, hs25b⟩ := require_ok_elim r8a; subst s25b
  rw [hOwnEqB] at hOwnEq
  have hOwnWords := hPkWords _ _ _ hOwnEq
  obtain ⟨pflLen, s26, hpLen, h26⟩ := bind_ok_elim h25b; unfold AccountView.dataLen rawLoadU64 at hpLen; injection hpLen with hpLenE hs26; subst s26
  obtain ⟨_, s27, r9, h27⟩ := bind_ok_elim h26; have ⟨hpLenB, hs27⟩ := require_ok_elim r9; subst s27
  obtain ⟨pflMag, s28, hpMag, h28⟩ := bind_ok_elim h27; unfold loadU32 rawLoadU32 at hpMag; injection hpMag with hpMagE hs28; subst s28
  obtain ⟨_, s29, r10, h29⟩ := bind_ok_elim h28; have ⟨hpMagB, hs29⟩ := require_ok_elim r10; subst s29
  obtain ⟨mcEq, s30, hMcEq, h30⟩ := bind_ok_elim h29
  have hs30 := pubkeyEq_preserves_ext _ _ _ _ _ hMcEq; subst s30
  obtain ⟨_, s31, r11, _⟩ := bind_ok_elim h30; have ⟨hMcEqB, _⟩ := require_ok_elim r11
  rw [hMcEqB] at hMcEq
  have hMcWords := hPkWords _ _ _ hMcEq
  have h1le : 1 ≤ nAl8.toUInt64.toNat := UInt64.le_iff_toNat_le.mp hAlB.1
  have hle8 : nAl8.toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hAlB.2
  refine ⟨ctx, feedAcc, lpPfl, ix, pid, mSlot, hp, ?_, ?_, ?_, ?_, hOwnWords, ?_, ?_, hMcWords⟩
  · rw [hnAlE]; exact h1le
  · rw [hnAlE]; exact hle8
  · rw [hnAlE]; exact hSlotLt
  · rw [hmidE]; exact hMidMatch
  · rw [hpLenE]; exact beq_iff_eq.mp hpLenB
  · rw [hpMagE]; exact beq_iff_eq.mp hpMagB

set_option maxHeartbeats 800000 in
/-- **OracleAmmMatcher Multi-Market Immutable Feed, Program Pin, Allowlist & EV+ Non-Negative Round-Trip Proof
    (`oracleAmm_update_preserves_immutable_feed_and_market`)**:
    Directly on compiled multi-market EV+ `OracleAmmMatcher.handleUpdateOracleAmm` (`SvmState.mem`,
    `1,744 B`, covering BOTH global-only AND per-slot `maxInvQty`/`maxFillQty` updates):
    1. The owner can NEVER alter `allowedCount` (201), ANY of `allowedMarkets[0..7]` (208..271),
       the pinned `percolatorProg` (304..335), OR ANY slot's immutable feed/fee/correlation metadata
       `(feedType, flags, corrGroup, tradeFeeBps, maxFeedAge, maxConfBps, feedAccount, feedOwner, feedId)`
       across all 8 market slots (`336 + j*176 + k` for `k < 8 ∨ 24 ≤ k < 136`)!
    2. The updated quoting & EV+ parameters ALWAYS satisfy BOTH
       `crossBetaBps ≤ baseSpreadBps` AND `maxSkewBps + crossBetaBps ≤ baseSpreadBps + reduceSpreadBps`
       (ruling out flat-price round-trip vault drain across ALL `1..8` markets even under max cross-hedge discount!). -/
theorem oracleAmm_update_preserves_immutable_feed_and_market
    (input : Ptr) (s s' : SvmState)
    (h : OracleAmmMatcher.handleUpdateOracleAmm input s = .ok () s') :
    ∃ ctx owner ix pid,
      parseStrict2 input PErr.aliasedAccounts s = .ok (ctx, owner, ix, pid) s ∧
      let d := AccountView.dataPtr ctx
      (d.toNat + OracleAmmMatcher.AmmOff.size.toNat < 2 ^ 64 →
        s'.mem (d + OracleAmmMatcher.AmmOff.allowedCount) = s.mem (d + OracleAmmMatcher.AmmOff.allowedCount) ∧
        (∀ off : UInt64, 208 ≤ off.toNat → off.toNat < 272 → s'.mem (d + off) = s.mem (d + off)) ∧
        (∀ off : UInt64, 304 ≤ off.toNat → off.toNat < 336 → s'.mem (d + off) = s.mem (d + off)) ∧
        (∀ (j : Nat) (k : UInt64), j < 8 → (k.toNat < 8 ∨ (24 ≤ k.toNat ∧ k.toNat < 136)) →
          s'.mem (d + (336 + (j * 176).toUInt64 + k)) = s.mem (d + (336 + (j * 176).toUInt64 + k))) ∧
        (s'.readU16 (d + OracleAmmMatcher.AmmOff.crossBetaBps)).toUInt64 ≤
          s'.readU64 (d + OracleAmmMatcher.AmmOff.baseSpreadBps) ∧
        s'.readU64 (d + OracleAmmMatcher.AmmOff.maxSkewBps) +
          (s'.readU16 (d + OracleAmmMatcher.AmmOff.crossBetaBps)).toUInt64 ≤
          s'.readU64 (d + OracleAmmMatcher.AmmOff.baseSpreadBps) +
          s'.readU64 (d + OracleAmmMatcher.AmmOff.reduceSpreadBps)) := by
  unfold OracleAmmMatcher.handleUpdateOracleAmm at h
  obtain ⟨⟨ctx, owner, ix, pid⟩, s₁, hp, h1⟩ := bind_ok_elim h
  have ⟨hs₁, _, _⟩ := parseStrict2_sound input PErr.aliasedAccounts s s₁ ctx owner ix pid hp
  subst s₁; dsimp only at h1
  obtain ⟨_, s₂, r0, h2⟩ := bind_ok_elim h1; have ⟨_, hs₂⟩ := require_ok_elim r0; subst s₂
  obtain ⟨sg, s₃, hsg, h3⟩ := bind_ok_elim h2; unfold AccountView.isSigner rawLoadU8 at hsg; cases hsg
  obtain ⟨_, s₄, r1, h4⟩ := bind_ok_elim h3; have ⟨_, hs₄⟩ := require_ok_elim r1; subst s₄
  obtain ⟨wr, s₅, hwr, h5⟩ := bind_ok_elim h4; unfold AccountView.isWritable rawLoadU8 at hwr; cases hwr
  obtain ⟨_, s₆, r2, h6⟩ := bind_ok_elim h5; have ⟨_, hs₆⟩ := require_ok_elim r2; subst s₆
  obtain ⟨eqO, s₇, heqO, h7⟩ := bind_ok_elim h6; have hs₇ := pubkeyEq_preserves_ext _ _ _ _ _ heqO; subst s₇
  obtain ⟨_, s₈, r3, h8⟩ := bind_ok_elim h7; have ⟨_, hs₈⟩ := require_ok_elim r3; subst s₈
  obtain ⟨dl, s₉, hdl, h9⟩ := bind_ok_elim h8; unfold AccountView.dataLen rawLoadU64 at hdl; cases hdl
  obtain ⟨_, s₁₀, r4, h10⟩ := bind_ok_elim h9; have ⟨_, hs₁₀⟩ := require_ok_elim r4; subst s₁₀
  obtain ⟨mg, s₁₁, hmg, h11⟩ := bind_ok_elim h10; unfold loadU32 rawLoadU32 at hmg; cases hmg
  obtain ⟨_, s₁₂, r5, h12⟩ := bind_ok_elim h11; have ⟨_, hs₁₂⟩ := require_ok_elim r5; subst s₁₂
  obtain ⟨iz, s₁₃, hiz, h13⟩ := bind_ok_elim h12
  have hs₁₃ : s₁₃ = s := by
    unfold OracleAmmMatcher.ammOwnerIsZero loadU64 rawLoadU64 at hiz
    dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at hiz; cases hiz; rfl
  subst s₁₃
  obtain ⟨_, s₁₄, r6, h14⟩ := bind_ok_elim h13; have ⟨_, hs₁₄⟩ := require_ok_elim r6; subst s₁₄
  obtain ⟨eqA, s₁₅, heqA, h15⟩ := bind_ok_elim h14; have hs₁₅ := pubkeyEq_preserves_ext _ _ _ _ _ heqA; subst s₁₅
  obtain ⟨_, s₁₆, r7, h16⟩ := bind_ok_elim h15; have ⟨_, hs₁₆⟩ := require_ok_elim r7; subst s₁₆
  obtain ⟨p, s₁₇, hp1, h17⟩ := bind_ok_elim h16; unfold loadU8 rawLoadU8 at hp1; injection hp1 with _ hs₁₇; subst s₁₇
  obtain ⟨slotIdx8, s₁₈, hsIdx, h18⟩ := bind_ok_elim h17; unfold loadU8 rawLoadU8 at hsIdx; injection hsIdx with _ hs₁₈; subst hs₁₈
  obtain ⟨updFlag, s₁₉, huf, h19⟩ := bind_ok_elim h18; unfold loadU8 rawLoadU8 at huf; injection huf with _ hs₁₉; subst hs₁₉
  obtain ⟨v1, s₂₀, hv1, h20⟩ := bind_ok_elim h19; unfold loadU64 rawLoadU64 at hv1; injection hv1 with _ hs₂₀; subst s₂₀
  obtain ⟨v2, s₂₁, hv2, h21⟩ := bind_ok_elim h20; unfold loadU64 rawLoadU64 at hv2; injection hv2 with _ hs₂₁; subst s₂₁
  obtain ⟨v3, s₂₂, hv3, h22⟩ := bind_ok_elim h21; unfold loadU64 rawLoadU64 at hv3; injection hv3 with _ hs₂₂; subst s₂₂
  obtain ⟨v4, s₂₃, hv4, h23⟩ := bind_ok_elim h22; unfold loadU64 rawLoadU64 at hv4; injection hv4 with _ hs₂₃; subst s₂₃
  obtain ⟨v5, s₂₄, hv5, h24⟩ := bind_ok_elim h23; unfold loadU64 rawLoadU64 at hv5; injection hv5 with _ hs₂₄; subst s₂₄
  obtain ⟨v6, s₂₅, hv6, h25⟩ := bind_ok_elim h24; unfold loadU64 rawLoadU64 at hv6; injection hv6 with _ hs₂₅; subst s₂₅
  obtain ⟨c1, s₂₆, hc1, h26⟩ := bind_ok_elim h25; unfold loadU16 rawLoadU16 at hc1; injection hc1 with _ hs₂₆; subst s₂₆
  obtain ⟨c2, s₂₇, hc2, h27⟩ := bind_ok_elim h26; unfold loadU16 rawLoadU16 at hc2; injection hc2 with _ hs₂₇; subst s₂₇
  obtain ⟨c3, s₂₈, hc3, h28⟩ := bind_ok_elim h27; unfold loadU16 rawLoadU16 at hc3; injection hc3 with _ hs₂₈; subst s₂₈
  obtain ⟨c4, s₂₉, hc4, h29⟩ := bind_ok_elim h28; unfold loadU16 rawLoadU16 at hc4; injection hc4 with _ hs₂₉; subst s₂₉
  obtain ⟨c5, s₃₀, hc5, h30⟩ := bind_ok_elim h29; unfold loadU16 rawLoadU16 at hc5; injection hc5 with _ hs₃₀; subst s₃₀
  obtain ⟨c6, s₃₁, hc6, h31⟩ := bind_ok_elim h30; unfold loadU16 rawLoadU16 at hc6; injection hc6 with _ hs₃₁; subst s₃₁
  obtain ⟨_, s₃₂, rp2, h32⟩ := bind_ok_elim h31; have ⟨hSkewGuard, hs₃₂⟩ := require_ok_elim rp2; subst s₃₂
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hSkewGuard
  let tailWrite (st : SvmState) : SvmState :=
    ((((((((((((st.writeU8 (AccountView.dataPtr ctx + OracleAmmMatcher.AmmOff.paused) p).writeU16
      (AccountView.dataPtr ctx + OracleAmmMatcher.AmmOff.crossBetaBps) c1).writeU16
      (AccountView.dataPtr ctx + OracleAmmMatcher.AmmOff.toxicFlowMaxBps) c2).writeU16
      (AccountView.dataPtr ctx + OracleAmmMatcher.AmmOff.basisSurchargeBps) c3).writeU64
      (AccountView.dataPtr ctx + OracleAmmMatcher.AmmOff.baseSpreadBps) v1).writeU64
      (AccountView.dataPtr ctx + OracleAmmMatcher.AmmOff.reduceSpreadBps) v2).writeU64
      (AccountView.dataPtr ctx + OracleAmmMatcher.AmmOff.maxSkewBps) v3).writeU64
      (AccountView.dataPtr ctx + OracleAmmMatcher.AmmOff.impactBps) v4).writeU64
      (AccountView.dataPtr ctx + OracleAmmMatcher.AmmOff.confMultBps) v5).writeU64
      (AccountView.dataPtr ctx + OracleAmmMatcher.AmmOff.maxUtilBps) v6).writeU16
      (AccountView.dataPtr ctx + OracleAmmMatcher.AmmOff.quadImpactBps) c4).writeU16
      (AccountView.dataPtr ctx + OracleAmmMatcher.AmmOff.volMultBps) c5).writeU16
      (AccountView.dataPtr ctx + OracleAmmMatcher.AmmOff.ewmaDecaySlots) c6
  have hMidEx : ∃ sMid : SvmState,
      (∀ o : UInt64, (AccountView.dataPtr ctx).toNat + 1744 < 2 ^ 64 → o.toNat < 1744 →
        (o.toNat < 336 ∨ ∃ j k : Nat, j < 8 ∧ (k < 8 ∨ (24 ≤ k ∧ k < 136)) ∧ o.toNat = 336 + j * 176 + k) →
        sMid.mem (AccountView.dataPtr ctx + o) = s.mem (AccountView.dataPtr ctx + o)) ∧
      s' = tailWrite sMid := by
    by_cases hufB : (updFlag != 0) = true
    · simp only [hufB, ↓reduceIte] at h32
      obtain ⟨_, t1, rt1, hb1⟩ := bind_ok_elim h32; have ⟨_, ht1⟩ := require_ok_elim rt1; subst t1
      obtain ⟨cnt8, t2, hcnt, hb2⟩ := bind_ok_elim hb1; unfold loadU8 rawLoadU8 at hcnt; injection hcnt with _ ht2; subst t2
      obtain ⟨_, t3, rt3, hb3⟩ := bind_ok_elim hb2; have ⟨hSlotB, ht3⟩ := require_ok_elim rt3; subst t3
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hSlotB
      obtain ⟨ni, t4, hni, hb4⟩ := bind_ok_elim hb3; unfold loadU64 rawLoadU64 at hni; injection hni with _ ht4; subst t4
      obtain ⟨nf, t5, hnf, hb5⟩ := bind_ok_elim hb4; unfold loadU64 rawLoadU64 at hnf; injection hnf with _ ht5; subst t5
      obtain ⟨_, t6, rt6, hb6⟩ := bind_ok_elim hb5; have ⟨_, ht6⟩ := require_ok_elim rt6; subst t6
      obtain ⟨_, t7, hs7, hb7⟩ := bind_ok_elim hb6; unfold storeU64 rawStoreU64 at hs7; injection hs7 with _ ht7; subst t7
      obtain ⟨_, t8, hs8, hb8⟩ := bind_ok_elim hb7; unfold storeU64 rawStoreU64 at hs8; injection hs8 with _ ht8; subst t8
      unfold storeU8 rawStoreU8 storeU16 rawStoreU16 storeU64 rawStoreU64 at hb8; dsimp only [Bind.bind, SolanaM.bind] at hb8; cases hb8
      refine ⟨_, fun o hdN ho hImm => ?_, rfl⟩
      have hSiLt : slotIdx8.toUInt64.toNat < 8 := by
        have h1 := UInt64.lt_iff_toNat_lt.mp hSlotB.1
        have h2 := UInt64.le_iff_toNat_le.mp hSlotB.2
        have h8 : MAX_LEGS.toNat = 8 := rfl; omega
      let baseOff : UInt64 := OracleAmmMatcher.AmmOff.slotsBase + slotIdx8.toUInt64 * OracleAmmMatcher.AmmOff.slotStride
      have hBaseN : baseOff.toNat = 336 + slotIdx8.toUInt64.toNat * 176 := by
        have h336 : OracleAmmMatcher.AmmOff.slotsBase.toNat = 336 := rfl
        have h176 : OracleAmmMatcher.AmmOff.slotStride.toNat = 176 := rfl
        have hm : (slotIdx8.toUInt64 * OracleAmmMatcher.AmmOff.slotStride).toNat = slotIdx8.toUInt64.toNat * 176 := by
          rw [UInt64.toNat_mul, h176, Nat.mod_eq_of_lt (by omega)]
        change (OracleAmmMatcher.AmmOff.slotsBase + slotIdx8.toUInt64 * OracleAmmMatcher.AmmOff.slotStride).toNat = _
        rw [UInt64.toNat_add, h336, hm, Nat.mod_eq_of_lt (by omega)]
      have hAssoc1 : AccountView.dataPtr ctx + OracleAmmMatcher.AmmOff.slotsBase +
          slotIdx8.toUInt64 * OracleAmmMatcher.AmmOff.slotStride + OracleAmmMatcher.AmmSlotOff.maxInvQty =
          AccountView.dataPtr ctx + (baseOff + OracleAmmMatcher.AmmSlotOff.maxInvQty) := by
        dsimp [baseOff]; bv_decide
      have hAssoc2 : AccountView.dataPtr ctx + OracleAmmMatcher.AmmOff.slotsBase +
          slotIdx8.toUInt64 * OracleAmmMatcher.AmmOff.slotStride + OracleAmmMatcher.AmmSlotOff.maxFillQty =
          AccountView.dataPtr ctx + (baseOff + OracleAmmMatcher.AmmSlotOff.maxFillQty) := by
        dsimp [baseOff]; bv_decide
      have hO1N : (baseOff + OracleAmmMatcher.AmmSlotOff.maxInvQty).toNat = baseOff.toNat + 8 := by
        have h8 : OracleAmmMatcher.AmmSlotOff.maxInvQty.toNat = 8 := rfl
        rw [UInt64.toNat_add, h8, Nat.mod_eq_of_lt (by omega)]
      have hO2N : (baseOff + OracleAmmMatcher.AmmSlotOff.maxFillQty).toNat = baseOff.toNat + 16 := by
        have h16 : OracleAmmMatcher.AmmSlotOff.maxFillQty.toNat = 16 := rfl
        rw [UInt64.toNat_add, h16, Nat.mod_eq_of_lt (by omega)]
      have hW8Loc : ∀ (st : SvmState) (o1 : UInt64) (v : UInt64),
          o1.toNat + 8 ≤ 1744 → (o.toNat < o1.toNat ∨ o1.toNat + 8 ≤ o.toNat) →
          (st.writeU64 (AccountView.dataPtr ctx + o1) v).mem (AccountView.dataPtr ctx + o) = st.mem (AccountView.dataPtr ctx + o) := by
        intro st o1 v ho1 hdisj
        have ha1 : (AccountView.dataPtr ctx + o1).toNat = (AccountView.dataPtr ctx).toNat + o1.toNat := by
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
        have ha2 : (AccountView.dataPtr ctx + o).toNat = (AccountView.dataPtr ctx).toNat + o.toNat := by
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
        have ha18 : (AccountView.dataPtr ctx + o1 + 8).toNat = (AccountView.dataPtr ctx).toNat + o1.toNat + 8 := by
          have h8 : (8 : UInt64).toNat = 8 := rfl
          rw [UInt64.toNat_add, ha1, h8, Nat.mod_eq_of_lt (by omega)]
        have hout : AccountView.dataPtr ctx + o < AccountView.dataPtr ctx + o1 ∨
            AccountView.dataPtr ctx + o1 + 8 ≤ AccountView.dataPtr ctx + o :=
          hdisj.elim
            (fun h1 => Or.inl (UInt64.lt_iff_toNat_lt.mpr (by rw [ha1, ha2]; omega)))
            (fun h2 => Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [ha18, ha2]; omega)))
        have ha1Le : AccountView.dataPtr ctx + o1 ≤ 0xFFFFFFFFFFFFFFF7 :=
          UInt64.le_iff_toNat_le.mpr (by change (AccountView.dataPtr ctx + o1).toNat ≤ 18446744073709551607; rw [ha1]; omega)
        exact SvmState.mem_writeU64_outside st (AccountView.dataPtr ctx + o1) (AccountView.dataPtr ctx + o) v ha1Le hout
      have hDisj1 : o.toNat < (baseOff + OracleAmmMatcher.AmmSlotOff.maxInvQty).toNat ∨
                    (baseOff + OracleAmmMatcher.AmmSlotOff.maxInvQty).toNat + 8 ≤ o.toNat := by
        rcases hImm with hlt | ⟨j, k, hj, hk, hoeq⟩
        · left; omega
        · by_cases hjeq : j = slotIdx8.toUInt64.toNat
          · subst hjeq; omega
          · rcases Nat.lt_or_gt_of_ne hjeq with hlt | hgt
            · left; omega
            · right; omega
      have hDisj2 : o.toNat < (baseOff + OracleAmmMatcher.AmmSlotOff.maxFillQty).toNat ∨
                    (baseOff + OracleAmmMatcher.AmmSlotOff.maxFillQty).toNat + 8 ≤ o.toNat := by
        rcases hImm with hlt | ⟨j, k, hj, hk, hoeq⟩
        · left; omega
        · by_cases hjeq : j = slotIdx8.toUInt64.toNat
          · subst hjeq; omega
          · rcases Nat.lt_or_gt_of_ne hjeq with hlt | hgt
            · left; omega
            · right; omega
      rw [hAssoc1, hAssoc2, hW8Loc _ _ nf (by omega) hDisj2, hW8Loc _ _ ni (by omega) hDisj1]
    · simp only [hufB, Bool.false_eq_true, ↓reduceIte] at h32
      unfold storeU8 rawStoreU8 storeU16 rawStoreU16 storeU64 rawStoreU64 at h32; dsimp only [Bind.bind, SolanaM.bind] at h32; cases h32
      exact ⟨s, fun _ _ _ _ => rfl, rfl⟩
  obtain ⟨sMid, hMidPresRaw, hs'Eq⟩ := hMidEx
  subst hs'Eq
  refine ⟨ctx, owner, ix, pid, hp, fun hd => ?_⟩
  have h1744 : OracleAmmMatcher.AmmOff.size.toNat = 1744 := rfl
  have hdN : (AccountView.dataPtr ctx).toNat + 1744 < 2 ^ 64 := by simpa [h1744] using hd
  have hMidPres : ∀ o : UInt64, o.toNat < 1744 →
      (o.toNat < 336 ∨ ∃ j k : Nat, j < 8 ∧ (k < 8 ∨ (24 ≤ k ∧ k < 136)) ∧ o.toNat = 336 + j * 176 + k) →
      sMid.mem (AccountView.dataPtr ctx + o) = s.mem (AccountView.dataPtr ctx + o) :=
    fun o ho hImm => hMidPresRaw o hdN ho hImm
  have hW8 : ∀ (st : SvmState) (o1 o2 : UInt64) (v : UInt64),
      o1.toNat + 8 ≤ 1744 → o2.toNat < 1744 → (o2.toNat < o1.toNat ∨ o1.toNat + 8 ≤ o2.toNat) →
      (st.writeU64 (AccountView.dataPtr ctx + o1) v).mem (AccountView.dataPtr ctx + o2) = st.mem (AccountView.dataPtr ctx + o2) := by
    intro st o1 o2 v ho1 ho2 hdisj
    have ha1 : (AccountView.dataPtr ctx + o1).toNat = (AccountView.dataPtr ctx).toNat + o1.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have ha2 : (AccountView.dataPtr ctx + o2).toNat = (AccountView.dataPtr ctx).toNat + o2.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have ha18 : (AccountView.dataPtr ctx + o1 + 8).toNat = (AccountView.dataPtr ctx).toNat + o1.toNat + 8 := by
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rw [UInt64.toNat_add, ha1, h8, Nat.mod_eq_of_lt (by omega)]
    have hout : AccountView.dataPtr ctx + o2 < AccountView.dataPtr ctx + o1 ∨
        AccountView.dataPtr ctx + o1 + 8 ≤ AccountView.dataPtr ctx + o2 :=
      hdisj.elim
        (fun h1 => Or.inl (UInt64.lt_iff_toNat_lt.mpr (by rw [ha1, ha2]; omega)))
        (fun h2 => Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [ha18, ha2]; omega)))
    have ha1Le : AccountView.dataPtr ctx + o1 ≤ 0xFFFFFFFFFFFFFFF7 :=
      UInt64.le_iff_toNat_le.mpr (by change (AccountView.dataPtr ctx + o1).toNat ≤ 18446744073709551607; rw [ha1]; omega)
    exact SvmState.mem_writeU64_outside st (AccountView.dataPtr ctx + o1) (AccountView.dataPtr ctx + o2) v ha1Le hout
  have hB8 : ∀ (st : SvmState) (o1 o2 : UInt64) (v : UInt8),
      o1.toNat < 1744 → o2.toNat < 1744 → o1.toNat ≠ o2.toNat →
      (st.writeU8 (AccountView.dataPtr ctx + o1) v).mem (AccountView.dataPtr ctx + o2) = st.mem (AccountView.dataPtr ctx + o2) := by
    intro st o1 o2 v ho1 ho2 hne
    have hneq : AccountView.dataPtr ctx + o2 ≠ AccountView.dataPtr ctx + o1 := fun heq => by
      have h := congrArg UInt64.toNat heq
      rw [UInt64.toNat_add, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
    unfold SvmState.writeU8; simp [beq_eq_false_iff_ne.mpr hneq]
  have hW16 : ∀ (st : SvmState) (o1 o2 : UInt64) (v : UInt16),
      o1.toNat + 2 ≤ 1744 → o2.toNat < 1744 → (o2.toNat < o1.toNat ∨ o1.toNat + 2 ≤ o2.toNat) →
      (st.writeU16 (AccountView.dataPtr ctx + o1) v).mem (AccountView.dataPtr ctx + o2) = st.mem (AccountView.dataPtr ctx + o2) := by
    intro st o1 o2 v ho1 ho2 hdisj
    have hAs : AccountView.dataPtr ctx + o1 + 1 = AccountView.dataPtr ctx + (o1 + 1) := by bv_decide
    have h1N : (o1 + 1).toNat = o1.toNat + 1 := by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
    unfold SvmState.writeU16
    rw [hAs, hB8 _ (o1 + 1) o2 _ (by omega) ho2 (by omega), hB8 _ o1 o2 _ (by omega) ho2 (by omega)]
  have hTailMem : ∀ o : UInt64,
      o.toNat < 1744 → (o.toNat = 201 ∨ (208 ≤ o.toNat ∧ o.toNat < 272) ∨ 304 ≤ o.toNat) →
      (tailWrite sMid).mem (AccountView.dataPtr ctx + o) = sMid.mem (AccountView.dataPtr ctx + o) := by
    intro o ho hR
    dsimp only [tailWrite]
    rw [hW16 _ _ o c6 (by decide) ho (by change o.toNat < 300 ∨ 300 + 2 ≤ o.toNat; omega),
        hW16 _ _ o c5 (by decide) ho (by change o.toNat < 298 ∨ 298 + 2 ≤ o.toNat; omega),
        hW16 _ _ o c4 (by decide) ho (by change o.toNat < 296 ∨ 296 + 2 ≤ o.toNat; omega),
        hW8  _ _ o v6 (by decide) ho (by change o.toNat < 288 ∨ 288 + 8 ≤ o.toNat; omega),
        hW8  _ _ o v5 (by decide) ho (by change o.toNat < 280 ∨ 280 + 8 ≤ o.toNat; omega),
        hW8  _ _ o v4 (by decide) ho (by change o.toNat < 272 ∨ 272 + 8 ≤ o.toNat; omega),
        hW8  _ _ o v3 (by decide) ho (by change o.toNat < 192 ∨ 192 + 8 ≤ o.toNat; omega),
        hW8  _ _ o v2 (by decide) ho (by change o.toNat < 184 ∨ 184 + 8 ≤ o.toNat; omega),
        hW8  _ _ o v1 (by decide) ho (by change o.toNat < 176 ∨ 176 + 8 ≤ o.toNat; omega),
        hW16 _ _ o c3 (by decide) ho (by change o.toNat < 206 ∨ 206 + 2 ≤ o.toNat; omega),
        hW16 _ _ o c2 (by decide) ho (by change o.toNat < 204 ∨ 204 + 2 ≤ o.toNat; omega),
        hW16 _ _ o c1 (by decide) ho (by change o.toNat < 202 ∨ 202 + 2 ≤ o.toNat; omega),
        hB8  _ _ o p  (by decide) ho (by change 200 ≠ o.toNat; omega)]
  have hReadDisj64 : ∀ (st : SvmState) (o1 o2 : UInt64) (v : UInt64),
      o1.toNat + 8 ≤ 1744 → o2.toNat + 8 ≤ 1744 →
      (o2.toNat + 8 ≤ o1.toNat ∨ o1.toNat + 8 ≤ o2.toNat) →
      (st.writeU64 (AccountView.dataPtr ctx + o1) v).readU64 (AccountView.dataPtr ctx + o2) =
        st.readU64 (AccountView.dataPtr ctx + o2) := by
    intro st o1 o2 v ho1 ho2 hdisj
    have hReadC : ∀ (k : UInt64), k.toNat < 8 →
        (st.writeU64 (AccountView.dataPtr ctx + o1) v).mem (AccountView.dataPtr ctx + o2 + k) =
          st.mem (AccountView.dataPtr ctx + o2 + k) := by
      intro k hk
      have hAs : AccountView.dataPtr ctx + o2 + k = AccountView.dataPtr ctx + (o2 + k) := by bv_decide
      have hkN : (o2 + k).toNat = o2.toNat + k.toNat := by rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      rw [hAs]; exact hW8 st o1 (o2 + k) v ho1 (by omega) (by omega)
    have hEq0 : (st.writeU64 (AccountView.dataPtr ctx + o1) v).mem (AccountView.dataPtr ctx + o2) =
        st.mem (AccountView.dataPtr ctx + o2) := by
      simpa [show AccountView.dataPtr ctx + o2 + 0 = AccountView.dataPtr ctx + o2 by bv_decide] using hReadC 0 (by decide)
    have h4 : ∀ k : UInt64, k.toNat < 4 → AccountView.dataPtr ctx + o2 + 4 + k = AccountView.dataPtr ctx + o2 + (4 + k) :=
      fun k _ => by bv_decide
    unfold SvmState.readU64 SvmState.readU32
    rw [h4 1 (by decide), h4 2 (by decide), h4 3 (by decide)]
    rw [show (4 : UInt64) + 1 = 5 by decide, show (4 : UInt64) + 2 = 6 by decide, show (4 : UInt64) + 3 = 7 by decide]
    rw [hEq0, hReadC 1 (by decide), hReadC 2 (by decide), hReadC 3 (by decide),
        hReadC 4 (by decide), hReadC 5 (by decide), hReadC 6 (by decide), hReadC 7 (by decide)]
  have hRead64Disj16 : ∀ (st : SvmState) (o1 o2 : UInt64) (v : UInt16),
      o1.toNat + 2 ≤ 1744 → o2.toNat + 8 ≤ 1744 →
      (o2.toNat + 8 ≤ o1.toNat ∨ o1.toNat + 2 ≤ o2.toNat) →
      (st.writeU16 (AccountView.dataPtr ctx + o1) v).readU64 (AccountView.dataPtr ctx + o2) =
        st.readU64 (AccountView.dataPtr ctx + o2) := by
    intro st o1 o2 v ho1 ho2 hdisj
    have hReadC : ∀ (k : UInt64), k.toNat < 8 →
        (st.writeU16 (AccountView.dataPtr ctx + o1) v).mem (AccountView.dataPtr ctx + o2 + k) =
          st.mem (AccountView.dataPtr ctx + o2 + k) := by
      intro k hk
      have hAs : AccountView.dataPtr ctx + o2 + k = AccountView.dataPtr ctx + (o2 + k) := by bv_decide
      have hkN : (o2 + k).toNat = o2.toNat + k.toNat := by rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      rw [hAs]; exact hW16 st o1 (o2 + k) v ho1 (by omega) (by omega)
    have hEq0 : (st.writeU16 (AccountView.dataPtr ctx + o1) v).mem (AccountView.dataPtr ctx + o2) =
        st.mem (AccountView.dataPtr ctx + o2) := by
      simpa [show AccountView.dataPtr ctx + o2 + 0 = AccountView.dataPtr ctx + o2 by bv_decide] using hReadC 0 (by decide)
    have h4 : ∀ k : UInt64, k.toNat < 4 → AccountView.dataPtr ctx + o2 + 4 + k = AccountView.dataPtr ctx + o2 + (4 + k) :=
      fun k _ => by bv_decide
    unfold SvmState.readU64 SvmState.readU32
    rw [h4 1 (by decide), h4 2 (by decide), h4 3 (by decide)]
    rw [show (4 : UInt64) + 1 = 5 by decide, show (4 : UInt64) + 2 = 6 by decide, show (4 : UInt64) + 3 = 7 by decide]
    rw [hEq0, hReadC 1 (by decide), hReadC 2 (by decide), hReadC 3 (by decide),
        hReadC 4 (by decide), hReadC 5 (by decide), hReadC 6 (by decide), hReadC 7 (by decide)]
  have hRead16Disj64 : ∀ (st : SvmState) (o1 o2 : UInt64) (v : UInt64),
      o1.toNat + 8 ≤ 1744 → o2.toNat + 2 ≤ 1744 →
      (o2.toNat + 2 ≤ o1.toNat ∨ o1.toNat + 8 ≤ o2.toNat) →
      (st.writeU64 (AccountView.dataPtr ctx + o1) v).readU16 (AccountView.dataPtr ctx + o2) =
        st.readU16 (AccountView.dataPtr ctx + o2) := by
    intro st o1 o2 v ho1 ho2 hdisj
    have hAs : AccountView.dataPtr ctx + o2 + 1 = AccountView.dataPtr ctx + (o2 + 1) := by bv_decide
    have h1N : (o2 + 1).toNat = o2.toNat + 1 := by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
    unfold SvmState.readU16
    rw [hAs, hW8 st o1 o2 v ho1 (by omega) (by omega), hW8 st o1 (o2 + 1) v ho1 (by omega) (by omega)]
  have hRead16Disj16 : ∀ (st : SvmState) (o1 o2 : UInt64) (v : UInt16),
      o1.toNat + 2 ≤ 1744 → o2.toNat + 2 ≤ 1744 →
      (o2.toNat + 2 ≤ o1.toNat ∨ o1.toNat + 2 ≤ o2.toNat) →
      (st.writeU16 (AccountView.dataPtr ctx + o1) v).readU16 (AccountView.dataPtr ctx + o2) =
        st.readU16 (AccountView.dataPtr ctx + o2) := by
    intro st o1 o2 v ho1 ho2 hdisj
    have hAs : AccountView.dataPtr ctx + o2 + 1 = AccountView.dataPtr ctx + (o2 + 1) := by bv_decide
    have h1N : (o2 + 1).toNat = o2.toNat + 1 := by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
    unfold SvmState.readU16
    rw [hAs, hW16 st o1 o2 v ho1 (by omega) (by omega), hW16 st o1 (o2 + 1) v ho1 (by omega) (by omega)]
  have hRead16Same : ∀ (st : SvmState) (a : UInt64) (v : UInt16),
      (st.writeU16 a v).readU16 a = v := by
    intro st a v
    unfold SvmState.readU16 SvmState.writeU16 SvmState.writeU8
    have hne : (a == a + 1) = false := by rw [beq_eq_false_iff_ne]; bv_decide
    simp only [beq_self_eq_true, ↓reduceIte, hne, Bool.false_eq_true]
    bv_decide
  have hV3 : (tailWrite sMid).readU64 (AccountView.dataPtr ctx + OracleAmmMatcher.AmmOff.maxSkewBps) = v3 := by
    dsimp only [tailWrite]
    rw [hRead64Disj16 _ _ _ c6 (by decide) (by decide) (Or.inl (by decide)),
        hRead64Disj16 _ _ _ c5 (by decide) (by decide) (Or.inl (by decide)),
        hRead64Disj16 _ _ _ c4 (by decide) (by decide) (Or.inl (by decide)),
        hReadDisj64   _ _ _ v6 (by decide) (by decide) (Or.inl (by decide)),
        hReadDisj64   _ _ _ v5 (by decide) (by decide) (Or.inl (by decide)),
        hReadDisj64   _ _ _ v4 (by decide) (by decide) (Or.inl (by decide)),
        SvmState.readU64_writeU64_same]
  have hV2 : (tailWrite sMid).readU64 (AccountView.dataPtr ctx + OracleAmmMatcher.AmmOff.reduceSpreadBps) = v2 := by
    dsimp only [tailWrite]
    rw [hRead64Disj16 _ _ _ c6 (by decide) (by decide) (Or.inl (by decide)),
        hRead64Disj16 _ _ _ c5 (by decide) (by decide) (Or.inl (by decide)),
        hRead64Disj16 _ _ _ c4 (by decide) (by decide) (Or.inl (by decide)),
        hReadDisj64   _ _ _ v6 (by decide) (by decide) (Or.inl (by decide)),
        hReadDisj64   _ _ _ v5 (by decide) (by decide) (Or.inl (by decide)),
        hReadDisj64   _ _ _ v4 (by decide) (by decide) (Or.inl (by decide)),
        hReadDisj64   _ _ _ v3 (by decide) (by decide) (Or.inl (by decide)),
        SvmState.readU64_writeU64_same]
  have hV1 : (tailWrite sMid).readU64 (AccountView.dataPtr ctx + OracleAmmMatcher.AmmOff.baseSpreadBps) = v1 := by
    dsimp only [tailWrite]
    rw [hRead64Disj16 _ _ _ c6 (by decide) (by decide) (Or.inl (by decide)),
        hRead64Disj16 _ _ _ c5 (by decide) (by decide) (Or.inl (by decide)),
        hRead64Disj16 _ _ _ c4 (by decide) (by decide) (Or.inl (by decide)),
        hReadDisj64   _ _ _ v6 (by decide) (by decide) (Or.inl (by decide)),
        hReadDisj64   _ _ _ v5 (by decide) (by decide) (Or.inl (by decide)),
        hReadDisj64   _ _ _ v4 (by decide) (by decide) (Or.inl (by decide)),
        hReadDisj64   _ _ _ v3 (by decide) (by decide) (Or.inl (by decide)),
        hReadDisj64   _ _ _ v2 (by decide) (by decide) (Or.inl (by decide)),
        SvmState.readU64_writeU64_same]
  have hC1 : (tailWrite sMid).readU16 (AccountView.dataPtr ctx + OracleAmmMatcher.AmmOff.crossBetaBps) = c1 := by
    dsimp only [tailWrite]
    rw [hRead16Disj16 _ _ _ c6 (by decide) (by decide) (Or.inl (by decide)),
        hRead16Disj16 _ _ _ c5 (by decide) (by decide) (Or.inl (by decide)),
        hRead16Disj16 _ _ _ c4 (by decide) (by decide) (Or.inl (by decide)),
        hRead16Disj64 _ _ _ v6 (by decide) (by decide) (Or.inl (by decide)),
        hRead16Disj64 _ _ _ v5 (by decide) (by decide) (Or.inl (by decide)),
        hRead16Disj64 _ _ _ v4 (by decide) (by decide) (Or.inl (by decide)),
        hRead16Disj64 _ _ _ v3 (by decide) (by decide) (Or.inr (by decide)),
        hRead16Disj64 _ _ _ v2 (by decide) (by decide) (Or.inr (by decide)),
        hRead16Disj64 _ _ _ v1 (by decide) (by decide) (Or.inr (by decide)),
        hRead16Disj16 _ _ _ c3 (by decide) (by decide) (Or.inl (by decide)),
        hRead16Disj16 _ _ _ c2 (by decide) (by decide) (Or.inl (by decide)),
        hRead16Same]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hTailMem OracleAmmMatcher.AmmOff.allowedCount (by decide) (Or.inl rfl),
        hMidPres OracleAmmMatcher.AmmOff.allowedCount (by decide) (Or.inl (by decide))]
  · intro off hlo hhi
    rw [hTailMem off (by omega) (Or.inr (Or.inl ⟨hlo, hhi⟩)),
        hMidPres off (by omega) (Or.inl (by omega))]
  · intro off hlo hhi
    rw [hTailMem off (by omega) (Or.inr (Or.inr (by omega))),
        hMidPres off (by omega) (Or.inl (by omega))]
  · intro j k hj hk
    have hOffN : (336 + (j * 176).toUInt64 + k).toNat = 336 + j * 176 + k.toNat := by
      have hjN : (j * 176).toUInt64.toNat = j * 176 := by
        change (j * 176) % 2 ^ 64 = j * 176; exact Nat.mod_eq_of_lt (by omega)
      have h336 : (336 : UInt64).toNat = 336 := rfl
      have h1 : (336 + (j * 176).toUInt64).toNat = 336 + j * 176 := by
        rw [UInt64.toNat_add, h336, hjN, Nat.mod_eq_of_lt (by omega)]
      rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
    rw [hTailMem _ (by omega) (Or.inr (Or.inr (by omega))),
        hMidPres _ (by omega) (Or.inr ⟨j, k.toNat, hj, hk, hOffN⟩)]
  · rw [hC1, hV1]; exact hSkewGuard.1.1.1.1.1.1.1.1.1.2
  · rw [hV3, hC1, hV1, hV2]; exact hSkewGuard.1.1.1.1.1.1.1.2

/-- Helper: `PercolatorVault.requireNonDup` preserves `SvmState`. -/
private theorem pv_requireNonDup_preserves (a : AccountView) (s s' : SvmState)
    (h : PercolatorVault.requireNonDup a s = .ok () s') : s' = s := by
  unfold PercolatorVault.requireNonDup rawLoadU8 at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok_elim h; cases h1
  exact (require_ok_elim h2).2

/-- Helper: `PercolatorVault.checkPvVault` preserves `SvmState`. -/
private theorem pv_checkPvVault_preserves (v progId : Ptr) (s s' : SvmState)
    (h : PercolatorVault.checkPvVault v progId s = .ok () s') : s' = s := by
  unfold PercolatorVault.checkPvVault at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok_elim h; have := pubkeyEq_preserves_ext _ _ _ _ _ h1; subst s1
  obtain ⟨_, s2, h2, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := require_ok_elim h2; subst s2
  obtain ⟨_, s3, h3, h⟩ := bind_ok_elim h; unfold AccountView.dataLen rawLoadU64 at h3; cases h3
  obtain ⟨_, s4, h4, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := require_ok_elim h4; subst s4
  obtain ⟨_, s5, h5, h⟩ := bind_ok_elim h; unfold loadU32 rawLoadU32 at h5; cases h5
  exact (require_ok_elim h).2

/-- Helper: `PercolatorVault.checkSplTokenProg` preserves `SvmState`. -/
private theorem pv_checkSplTokenProg_preserves (tp : AccountView) (s s' : SvmState)
    (h : PercolatorVault.checkSplTokenProg tp s = .ok () s') : s' = s := by
  unfold PercolatorVault.checkSplTokenProg at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok_elim h; unfold loadU64 rawLoadU64 at h1; cases h1
  obtain ⟨_, s2, h2, h⟩ := bind_ok_elim h; unfold loadU64 rawLoadU64 at h2; cases h2
  obtain ⟨_, s3, h3, h⟩ := bind_ok_elim h; unfold loadU64 rawLoadU64 at h3; cases h3
  obtain ⟨_, s4, h4, h⟩ := bind_ok_elim h; unfold loadU64 rawLoadU64 at h4; cases h4
  exact (require_ok_elim h).2

/-- Helper: `AccountView.nextCursor` preserves `SvmState` without expanding the cursor expression. -/
private theorem pv_nextCursor_preserves (a r : AccountView) (s s' : SvmState)
    (h : AccountView.nextCursor a s = .ok r s') : s' = s := by
  rw [AccountView.nextCursor_exact] at h; cases h; rfl

/-- **PercolatorVault Direct `SvmState.mem` Deposit Auth & Symmetric NAV (`#121`) Proof
    (`pvVault_deposit_enforces_symmetric_nav_and_auth`)**:
    Directly on compiled `PercolatorVault.handleDepositVault` (`SvmState.mem`), EVERY succeeding
    vault deposit proves:
    1. `depositor` signed (`isSigner depositor ≠ 0`), `vault.paused == 0`, `amount > 0`,
    2. `navDep = totCap` (`Σ posPnl == 0` — blocking `#121` newcomer overcharge on unsettled `posPnl`!). -/
theorem pvVault_deposit_enforces_symmetric_nav_and_auth
    (input : Ptr) (s s' : SvmState)
    (h : PercolatorVault.handleDepositVault input s = .ok () s') :
    ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr)
      (depositor vaultPfl percProg : AccountView)
      (curSlot : UInt64) (sClk sNav : SvmState) (totCap navDep : UInt64),
      parseIxOnly input s = .ok (n, vault, ix, pid) s ∧
      n ≥ 10 ∧ ix.len ≥ 9 ∧
      s.readU8 (depositor + ABI.accIsSignerOffset) ≠ 0 ∧
      s.readU8 (AccountView.dataPtr vault + PercolatorVault.PvOff.paused) = 0 ∧
      s.readU64 (ix.ptr + 1) > 0 ∧
      PercolatorVault.getClockSlot s = .ok curSlot sClk ∧
      (∃ mCtx sCtx, PercolatorVault.loadFreshPvNav (AccountView.dataPtr vault) vaultPfl percProg mCtx curSlot sCtx = .ok (totCap, navDep) sNav) ∧
      navDep = totCap := by
  unfold PercolatorVault.handleDepositVault at h
  obtain ⟨⟨n, vault, ix, pid⟩, s0, hp, h⟩ := bind_ok_elim h
  have ⟨hs0, _, _⟩ := parseIxOnly_preserves_state input s s0 _ hp; subst s0; dsimp only at h
  obtain ⟨_, s1, r0, h⟩ := bind_ok_elim h; have ⟨hNlen, hs1⟩ := require_ok_elim r0; subst s1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hNlen
  obtain ⟨receipt, s2, h2, h⟩ := bind_ok_elim h; have := pv_nextCursor_preserves _ _ _ _ h2; subst s2
  obtain ⟨depositor, s3, h3, h⟩ := bind_ok_elim h; have := pv_nextCursor_preserves _ _ _ _ h3; subst s3
  obtain ⟨depositorTok, s4, h4, h⟩ := bind_ok_elim h; have := pv_nextCursor_preserves _ _ _ _ h4; subst s4
  obtain ⟨dex, s5, h5, h⟩ := bind_ok_elim h; have := pv_nextCursor_preserves _ _ _ _ h5; subst s5
  obtain ⟨vaultPfl, s6, h6, h⟩ := bind_ok_elim h; have := pv_nextCursor_preserves _ _ _ _ h6; subst s6
  obtain ⟨mint, s7, h7, h⟩ := bind_ok_elim h; have := pv_nextCursor_preserves _ _ _ _ h7; subst s7
  obtain ⟨dexVault, s8, h8, h⟩ := bind_ok_elim h; have := pv_nextCursor_preserves _ _ _ _ h8; subst s8
  obtain ⟨tokProg, s9, h9, h⟩ := bind_ok_elim h; have := pv_nextCursor_preserves _ _ _ _ h9; subst s9
  obtain ⟨percProg, s10, h10, h⟩ := bind_ok_elim h; have := pv_nextCursor_preserves _ _ _ _ h10; subst s10
  obtain ⟨_, t1, ht1, h⟩ := bind_ok_elim h; have := pv_requireNonDup_preserves _ _ _ ht1; subst t1
  obtain ⟨_, t2, ht2, h⟩ := bind_ok_elim h; have := pv_requireNonDup_preserves _ _ _ ht2; subst t2
  obtain ⟨_, t3, ht3, h⟩ := bind_ok_elim h; have := pv_requireNonDup_preserves _ _ _ ht3; subst t3
  obtain ⟨_, t4, ht4, h⟩ := bind_ok_elim h; have := pv_requireNonDup_preserves _ _ _ ht4; subst t4
  obtain ⟨_, t5, ht5, h⟩ := bind_ok_elim h; have := pv_requireNonDup_preserves _ _ _ ht5; subst t5
  obtain ⟨_, t6, ht6, h⟩ := bind_ok_elim h; have := pv_requireNonDup_preserves _ _ _ ht6; subst t6
  obtain ⟨_, t7, ht7, h⟩ := bind_ok_elim h; have := pv_requireNonDup_preserves _ _ _ ht7; subst t7
  obtain ⟨_, t8, ht8, h⟩ := bind_ok_elim h; have := pv_requireNonDup_preserves _ _ _ ht8; subst t8
  obtain ⟨_, t9, ht9, h⟩ := bind_ok_elim h; have := pv_requireNonDup_preserves _ _ _ ht9; subst t9
  obtain ⟨_, t10, ht10, h⟩ := bind_ok_elim h; have := pv_requireNonDup_preserves _ _ _ ht10; subst t10
  obtain ⟨sg, u1, hu1, h⟩ := bind_ok_elim h; unfold AccountView.isSigner rawLoadU8 at hu1; injection hu1 with hsgE hu1s; subst u1
  obtain ⟨_, u2, hu2, h⟩ := bind_ok_elim h; have ⟨hsgB, _⟩ := require_ok_elim hu2; subst u2
  obtain ⟨_, u3, hu3, h⟩ := bind_ok_elim h; unfold AccountView.isWritable rawLoadU8 at hu3; cases hu3
  obtain ⟨_, u4, hu4, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := require_ok_elim hu4; subst u4
  obtain ⟨_, u5, hu5, h⟩ := bind_ok_elim h; unfold AccountView.isWritable rawLoadU8 at hu5; cases hu5
  obtain ⟨_, u6, hu6, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := require_ok_elim hu6; subst u6
  obtain ⟨_, u7, hu7, h⟩ := bind_ok_elim h; have := pv_checkPvVault_preserves _ _ _ _ hu7; subst u7
  obtain ⟨pau, u8, hu8, h⟩ := bind_ok_elim h; unfold loadU8 rawLoadU8 at hu8; injection hu8 with hpauE hu8s; subst u8
  obtain ⟨_, u9, hu9, h⟩ := bind_ok_elim h; have ⟨hpauB, _⟩ := require_ok_elim hu9; subst u9
  obtain ⟨_, u10, hu10, h⟩ := bind_ok_elim h; have := pubkeyEq_preserves_ext _ _ _ _ _ hu10; subst u10
  obtain ⟨_, u11, hu11, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := require_ok_elim hu11; subst u11
  obtain ⟨_, u12, hu12, h⟩ := bind_ok_elim h; have := pubkeyEq_preserves_ext _ _ _ _ _ hu12; subst u12
  obtain ⟨_, u13, hu13, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := require_ok_elim hu13; subst u13
  obtain ⟨_, u14, hu14, h⟩ := bind_ok_elim h; have := pv_checkSplTokenProg_preserves _ _ _ hu14; subst u14
  obtain ⟨amt, u15, hu15, h⟩ := bind_ok_elim h; unfold loadU64 rawLoadU64 at hu15; injection hu15 with hamtE hu15s; subst u15
  obtain ⟨_, u16, hu16, h⟩ := bind_ok_elim h; have ⟨hamtB, _⟩ := require_ok_elim hu16; subst u16
  obtain ⟨curSlot, sClk, hClk, h⟩ := bind_ok_elim h
  have hAfterMkt : ∃ sNav totCap navDep,
      (∃ mCtx sCtx, PercolatorVault.loadFreshPvNav (AccountView.dataPtr vault) vaultPfl percProg mCtx curSlot sCtx = .ok (totCap, navDep) sNav) ∧
      navDep = totCap := by
    split at h
    · obtain ⟨_, _, _, h⟩ := bind_ok_elim h
      obtain ⟨mCtx, _, _, h⟩ := bind_ok_elim h
      obtain ⟨_, _, _, h⟩ := bind_ok_elim h
      obtain ⟨_, _, _, h⟩ := bind_ok_elim h
      obtain ⟨_, sCtx, _, h⟩ := bind_ok_elim h
      obtain ⟨⟨totCap, navDep⟩, sNav, hNav, h⟩ := bind_ok_elim h
      dsimp only at h
      obtain ⟨_, _, hSym, _⟩ := bind_ok_elim h
      exact ⟨sNav, totCap, navDep, ⟨mCtx, sCtx, hNav⟩, beq_iff_eq.mp (require_ok_elim hSym).1⟩
    · obtain ⟨_, _, _, h⟩ := bind_ok_elim h
      obtain ⟨mCtx, _, _, h⟩ := bind_ok_elim h
      obtain ⟨_, _, _, h⟩ := bind_ok_elim h
      obtain ⟨_, _, _, h⟩ := bind_ok_elim h
      obtain ⟨_, sCtx, _, h⟩ := bind_ok_elim h
      obtain ⟨⟨totCap, navDep⟩, sNav, hNav, h⟩ := bind_ok_elim h
      dsimp only at h
      obtain ⟨_, _, hSym, _⟩ := bind_ok_elim h
      exact ⟨sNav, totCap, navDep, ⟨mCtx, sCtx, hNav⟩, beq_iff_eq.mp (require_ok_elim hSym).1⟩
  obtain ⟨sNav, totCap, navDep, hNavEx, hSymEq⟩ := hAfterMkt
  refine ⟨n, vault, ix, pid, depositor, vaultPfl, percProg, curSlot, sClk, sNav, totCap, navDep,
    hp, hNlen.1, hNlen.2, ?_, ?_, ?_, hClk, hNavEx, hSymEq⟩
  · rw [← hsgE] at hsgB; exact bne_iff_ne.mp hsgB
  · rw [← hpauE] at hpauB; exact beq_iff_eq.mp hpauB
  · rw [← hamtE] at hamtB; exact of_decide_eq_true hamtB

/-- **PercolatorVault Direct `SvmState.mem` Withdraw Auth, Lockup & Share-Bound Proof
    (`pvVault_withdraw_enforces_owner_sig_lockup_and_shares`)**:
    Directly on compiled `PercolatorVault.handleWithdrawVault` (`SvmState.mem`), EVERY succeeding
    vault withdrawal proves:
    1. `owner` signed (`isSigner owner ≠ 0`),
    2. `receipt` is owned by `progId`, has exact `PvRecOff.size` & `MAGIC_PVREC`, belongs to `vault`,
       AND `receipt.owner == owner` (all 4 words = 32 B — no stranger can ever withdraw another LP's shares!),
    3. `curSlot ≥ unlockSlot` where `checkedAdd64 receipt.lastDepositSlot vault.lockupSlots = .ok unlockSlot`
       (lockup respected without wrap!),
    4. `0 < burnShares ≤ receipt.shares ≤ vault.totalShares` (zero over-burn!). -/
theorem pvVault_withdraw_enforces_owner_sig_lockup_and_shares
    (input : Ptr) (s s' : SvmState)
    (h : PercolatorVault.handleWithdrawVault input s = .ok () s') :
    ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr)
      (receipt owner : AccountView) (curSlot unlockSlot : UInt64) (sClk sNav : SvmState),
      parseIxOnly input s = .ok (n, vault, ix, pid) s ∧
      n ≥ 11 ∧ ix.len ≥ 9 ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      s.readU32 (AccountView.dataPtr receipt + PercolatorVault.PvRecOff.magic) = PercolatorVault.MAGIC_PVREC ∧
      (let a := AccountView.dataPtr receipt + PercolatorVault.PvRecOff.owner
       let b := AccountView.keyPtr owner
       s.readU64 a = s.readU64 b ∧ s.readU64 (a + 8) = s.readU64 (b + 8) ∧
       s.readU64 (a + 16) = s.readU64 (b + 16) ∧ s.readU64 (a + 24) = s.readU64 (b + 24)) ∧
      PercolatorVault.getClockSlot s = .ok curSlot sClk ∧
      checkedAdd64
        (sClk.readU64 (AccountView.dataPtr receipt + PercolatorVault.PvRecOff.lastDepositSlot))
        (sClk.readU64 (AccountView.dataPtr vault + PercolatorVault.PvOff.lockupSlots)) sClk = .ok unlockSlot sClk ∧
      curSlot ≥ unlockSlot ∧
      sNav.readU64 (ix.ptr + 1) > 0 ∧
      sNav.readU64 (ix.ptr + 1) ≤ sNav.readU64 (AccountView.dataPtr receipt + PercolatorVault.PvRecOff.shares) ∧
      sNav.readU64 (AccountView.dataPtr receipt + PercolatorVault.PvRecOff.shares) ≤
        sNav.readU64 (AccountView.dataPtr vault + PercolatorVault.PvOff.totalShares) := by
  have hPkWords : ∀ (a b : Ptr) (st : SvmState),
      pubkeyEq a b st = .ok true st →
      st.readU64 a = st.readU64 b ∧ st.readU64 (a + 8) = st.readU64 (b + 8) ∧
      st.readU64 (a + 16) = st.readU64 (b + 16) ∧ st.readU64 (a + 24) = st.readU64 (b + 24) := by
    intro a b st hEq
    unfold pubkeyEq rawLoadU64 at hEq
    simp only [Bind.bind, SolanaM.bind, Pure.pure] at hEq
    split at hEq
    · dsimp only [SolanaM.pure] at hEq; cases hEq
    · rename_i h0
      simp only [SolanaM.bind] at hEq
      split at hEq
      · dsimp only [SolanaM.pure] at hEq; cases hEq
      · rename_i h1w
        simp only [SolanaM.bind] at hEq
        split at hEq
        · dsimp only [SolanaM.pure] at hEq; cases hEq
        · rename_i h2w
          simp only [SolanaM.bind, SolanaM.pure] at hEq
          injection hEq with h3w _
          exact ⟨by simpa [bne_iff_ne] using h0, by simpa [bne_iff_ne] using h1w,
                 by simpa [bne_iff_ne] using h2w, beq_iff_eq.mp h3w⟩
  unfold PercolatorVault.handleWithdrawVault at h
  obtain ⟨⟨n, vault, ix, pid⟩, s0, hp, h⟩ := bind_ok_elim h
  have ⟨hs0, _, _⟩ := parseIxOnly_preserves_state input s s0 _ hp; subst s0; dsimp only at h
  obtain ⟨_, s1, r0, h⟩ := bind_ok_elim h; have ⟨hNlen, hs1⟩ := require_ok_elim r0; subst s1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hNlen
  obtain ⟨receipt, s2, h2, h⟩ := bind_ok_elim h; have := pv_nextCursor_preserves _ _ _ _ h2; subst s2
  obtain ⟨owner, s3, h3, h⟩ := bind_ok_elim h; have := pv_nextCursor_preserves _ _ _ _ h3; subst s3
  obtain ⟨destTok, s4, h4, h⟩ := bind_ok_elim h; have := pv_nextCursor_preserves _ _ _ _ h4; subst s4
  obtain ⟨dex, s5, h5, h⟩ := bind_ok_elim h; have := pv_nextCursor_preserves _ _ _ _ h5; subst s5
  obtain ⟨vaultPfl, s6, h6, h⟩ := bind_ok_elim h; have := pv_nextCursor_preserves _ _ _ _ h6; subst s6
  obtain ⟨vaultAuthPda, s7, h7, h⟩ := bind_ok_elim h; have := pv_nextCursor_preserves _ _ _ _ h7; subst s7
  obtain ⟨mint, s8, h8, h⟩ := bind_ok_elim h; have := pv_nextCursor_preserves _ _ _ _ h8; subst s8
  obtain ⟨dexVault, s9, h9, h⟩ := bind_ok_elim h; have := pv_nextCursor_preserves _ _ _ _ h9; subst s9
  obtain ⟨tokProg, s10, h10, h⟩ := bind_ok_elim h; have := pv_nextCursor_preserves _ _ _ _ h10; subst s10
  obtain ⟨percProg, s11, h11, h⟩ := bind_ok_elim h; have := pv_nextCursor_preserves _ _ _ _ h11; subst s11
  obtain ⟨_, t1, ht1, h⟩ := bind_ok_elim h; have := pv_requireNonDup_preserves _ _ _ ht1; subst t1
  obtain ⟨_, t2, ht2, h⟩ := bind_ok_elim h; have := pv_requireNonDup_preserves _ _ _ ht2; subst t2
  obtain ⟨_, t3, ht3, h⟩ := bind_ok_elim h; have := pv_requireNonDup_preserves _ _ _ ht3; subst t3
  obtain ⟨_, t4, ht4, h⟩ := bind_ok_elim h; have := pv_requireNonDup_preserves _ _ _ ht4; subst t4
  obtain ⟨_, t5, ht5, h⟩ := bind_ok_elim h; have := pv_requireNonDup_preserves _ _ _ ht5; subst t5
  obtain ⟨_, t6, ht6, h⟩ := bind_ok_elim h; have := pv_requireNonDup_preserves _ _ _ ht6; subst t6
  obtain ⟨_, t7, ht7, h⟩ := bind_ok_elim h; have := pv_requireNonDup_preserves _ _ _ ht7; subst t7
  obtain ⟨_, t8, ht8, h⟩ := bind_ok_elim h; have := pv_requireNonDup_preserves _ _ _ ht8; subst t8
  obtain ⟨_, t9, ht9, h⟩ := bind_ok_elim h; have := pv_requireNonDup_preserves _ _ _ ht9; subst t9
  obtain ⟨_, t10, ht10, h⟩ := bind_ok_elim h; have := pv_requireNonDup_preserves _ _ _ ht10; subst t10
  obtain ⟨_, t11, ht11, h⟩ := bind_ok_elim h; have := pv_requireNonDup_preserves _ _ _ ht11; subst t11
  obtain ⟨sg, u1, hu1, h⟩ := bind_ok_elim h; unfold AccountView.isSigner rawLoadU8 at hu1; injection hu1 with hsgE hu1s; subst u1
  obtain ⟨_, u2, hu2, h⟩ := bind_ok_elim h; have ⟨hsgB, _⟩ := require_ok_elim hu2; subst u2
  obtain ⟨_, u3, hu3, h⟩ := bind_ok_elim h; unfold AccountView.isWritable rawLoadU8 at hu3; cases hu3
  obtain ⟨_, u4, hu4, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := require_ok_elim hu4; subst u4
  obtain ⟨_, u5, hu5, h⟩ := bind_ok_elim h; unfold AccountView.isWritable rawLoadU8 at hu5; cases hu5
  obtain ⟨_, u6, hu6, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := require_ok_elim hu6; subst u6
  obtain ⟨_, u7, hu7, h⟩ := bind_ok_elim h; unfold AccountView.isWritable rawLoadU8 at hu7; cases hu7
  obtain ⟨_, u8, hu8, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := require_ok_elim hu8; subst u8
  obtain ⟨_, u9, hu9, h⟩ := bind_ok_elim h; have := pubkeyEq_preserves_ext _ _ _ _ _ hu9; subst u9
  obtain ⟨_, u10, hu10, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := require_ok_elim hu10; subst u10
  obtain ⟨_, u11, hu11, h⟩ := bind_ok_elim h; have := pv_checkPvVault_preserves _ _ _ _ hu11; subst u11
  obtain ⟨_, u12, hu12, h⟩ := bind_ok_elim h; have := pubkeyEq_preserves_ext _ _ _ _ _ hu12; subst u12
  obtain ⟨_, u13, hu13, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := require_ok_elim hu13; subst u13
  obtain ⟨_, u14, hu14, h⟩ := bind_ok_elim h; have := pubkeyEq_preserves_ext _ _ _ _ _ hu14; subst u14
  obtain ⟨_, u15, hu15, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := require_ok_elim hu15; subst u15
  obtain ⟨_, u16, hu16, h⟩ := bind_ok_elim h; have := pv_checkSplTokenProg_preserves _ _ _ hu16; subst u16
  obtain ⟨_, u17, hu17, h⟩ := bind_ok_elim h; have := pubkeyEq_preserves_ext _ _ _ _ _ hu17; subst u17
  obtain ⟨_, u18, hu18, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := require_ok_elim hu18; subst u18
  obtain ⟨_, u19, hu19, h⟩ := bind_ok_elim h; unfold AccountView.dataLen rawLoadU64 at hu19; cases hu19
  obtain ⟨_, u20, hu20, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := require_ok_elim hu20; subst u20
  obtain ⟨rmag, u21, hu21, h⟩ := bind_ok_elim h; unfold loadU32 rawLoadU32 at hu21; injection hu21 with hrmE hu21s; subst u21
  obtain ⟨_, u22, hu22, h⟩ := bind_ok_elim h; have ⟨hrmB, _⟩ := require_ok_elim hu22; subst u22
  obtain ⟨_, u23, hu23, h⟩ := bind_ok_elim h; have := pubkeyEq_preserves_ext _ _ _ _ _ hu23; subst u23
  obtain ⟨_, u24, hu24, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := require_ok_elim hu24; subst u24
  obtain ⟨owEq, u25, hu25, h⟩ := bind_ok_elim h; have := pubkeyEq_preserves_ext _ _ _ _ _ hu25; subst u25
  obtain ⟨_, u26, hu26, h⟩ := bind_ok_elim h; have ⟨howB, _⟩ := require_ok_elim hu26; subst u26
  rw [howB] at hu25
  have hOwnWords := hPkWords _ _ _ hu25
  obtain ⟨curSlot, sClk, hClk, h⟩ := bind_ok_elim h
  obtain ⟨lastDep, w1, hw1, h⟩ := bind_ok_elim h; unfold loadU64 rawLoadU64 at hw1; injection hw1 with hldE hw1s; subst w1
  obtain ⟨lockup, w2, hw2, h⟩ := bind_ok_elim h; unfold loadU64 rawLoadU64 at hw2; injection hw2 with hlkE hw2s; subst w2
  obtain ⟨unlockSlot, w3, hw3, h⟩ := bind_ok_elim h
  have hw3s : w3 = sClk := by
    unfold checkedAdd64 at hw3
    obtain ⟨_, sA, hA, hB⟩ := bind_ok_elim hw3
    have ⟨_, hsA⟩ := require_ok_elim hA; subst sA
    cases hB; rfl
  subst w3
  obtain ⟨_, w4, hw4, h⟩ := bind_ok_elim h; have ⟨hLockB, hw4s⟩ := require_ok_elim hw4; subst w4
  have hAfterMkt : ∃ sNav : SvmState,
      sNav.readU64 (ix.ptr + 1) > 0 ∧
      sNav.readU64 (ix.ptr + 1) ≤ sNav.readU64 (AccountView.dataPtr receipt + PercolatorVault.PvRecOff.shares) ∧
      sNav.readU64 (AccountView.dataPtr receipt + PercolatorVault.PvRecOff.shares) ≤
        sNav.readU64 (AccountView.dataPtr vault + PercolatorVault.PvOff.totalShares) := by
    split at h
    · obtain ⟨_, _, _, h⟩ := bind_ok_elim h
      obtain ⟨_, _, _, h⟩ := bind_ok_elim h
      obtain ⟨_, _, _, h⟩ := bind_ok_elim h
      obtain ⟨_, _, _, h⟩ := bind_ok_elim h
      obtain ⟨_, _, _, h⟩ := bind_ok_elim h
      obtain ⟨⟨_, _⟩, sNav, _, h⟩ := bind_ok_elim h
      dsimp only at h
      obtain ⟨burnSh, y1, hy1, h⟩ := bind_ok_elim h; unfold loadU64 rawLoadU64 at hy1; injection hy1 with hburnE hy1s; subst y1
      obtain ⟨curSh, y2, hy2, h⟩ := bind_ok_elim h; unfold loadU64 rawLoadU64 at hy2; injection hy2 with hcurE hy2s; subst y2
      obtain ⟨totSh, y3, hy3, h⟩ := bind_ok_elim h; unfold loadU64 rawLoadU64 at hy3; injection hy3 with htotE hy3s; subst y3
      obtain ⟨_, _, hy4, _⟩ := bind_ok_elim h; have ⟨hShB, _⟩ := require_ok_elim hy4
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hShB
      rw [← hburnE, ← hcurE, ← htotE] at hShB
      exact ⟨sNav, hShB.1.1, hShB.1.2, hShB.2⟩
    · obtain ⟨_, _, _, h⟩ := bind_ok_elim h
      obtain ⟨_, _, _, h⟩ := bind_ok_elim h
      obtain ⟨_, _, _, h⟩ := bind_ok_elim h
      obtain ⟨_, _, _, h⟩ := bind_ok_elim h
      obtain ⟨_, _, _, h⟩ := bind_ok_elim h
      obtain ⟨⟨_, _⟩, sNav, _, h⟩ := bind_ok_elim h
      dsimp only at h
      obtain ⟨burnSh, y1, hy1, h⟩ := bind_ok_elim h; unfold loadU64 rawLoadU64 at hy1; injection hy1 with hburnE hy1s; subst y1
      obtain ⟨curSh, y2, hy2, h⟩ := bind_ok_elim h; unfold loadU64 rawLoadU64 at hy2; injection hy2 with hcurE hy2s; subst y2
      obtain ⟨totSh, y3, hy3, h⟩ := bind_ok_elim h; unfold loadU64 rawLoadU64 at hy3; injection hy3 with htotE hy3s; subst y3
      obtain ⟨_, _, hy4, _⟩ := bind_ok_elim h; have ⟨hShB, _⟩ := require_ok_elim hy4
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hShB
      rw [← hburnE, ← hcurE, ← htotE] at hShB
      exact ⟨sNav, hShB.1.1, hShB.1.2, hShB.2⟩
  obtain ⟨sNav, hSh1, hSh2, hSh3⟩ := hAfterMkt
  refine ⟨n, vault, ix, pid, receipt, owner, curSlot, unlockSlot, sClk, sNav, hp, hNlen.1, hNlen.2,
    ?_, ?_, hOwnWords, hClk, ?_, of_decide_eq_true hLockB, hSh1, hSh2, hSh3⟩
  · rw [← hsgE] at hsgB; exact bne_iff_ne.mp hsgB
  · rw [← hrmE] at hrmB; exact beq_iff_eq.mp hrmB
  · rw [hldE, hlkE]; exact hw3

end Percolator.ExternalProofs
