/-
  Percolator.Verify.WindDownReachability.LifecycleOps
  Account Creation, Market Creation, & Account Close (`Op 0`, `Op 2`, `Op 5`, `Op 19`).
  Pure Lean 4 kernel ONLY: `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 warnings.
-/
import Percolator.Verify.WindDownReachability.Common

namespace Percolator.Verify.WindDownReachability

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachabilityInternal

private theorem op2_createMarket_pres {df : DeploymentFacts} {pflKeys : List Pubkey} {c c' : Chain}
    {mk1 : Pubkey} {dPre d' m1 : ChainAcct}
    (hInv : ChainDexLifecycleInv df pflKeys c) (hGlob' : ChainGlobalInv df c')
    (hDPre : c.accts df.dexKey = some dPre) (hLD : isLiveDexAcct df.percProgId dPre)
    (hD' : c'.accts df.dexKey = some d') (hLD' : isLiveDexAcct df.percProgId d')
    (hDBktEq : acctDexNextMarketId d' = acctDexNextMarketId dPre + 1 ∧ (acctDexNextMarketId dPre).toNat + 1 < 2 ^ 64 ∧
      acctDexTotalResidual d' = acctDexTotalResidual dPre ∧ acctDexTotalInsurance d' = acctDexTotalInsurance dPre ∧
      acctDexTotalBuffer d' = acctDexTotalBuffer dPre ∧ acctDexTotalRewards d' = acctDexTotalRewards dPre ∧
      acctDexTotalCapital d' = acctDexTotalCapital dPre)
    (hNe : mk1 ≠ df.dexKey) (hNotLive0 : ∀ a, c.accts mk1 = some a → a.owner = df.percProgId → acctMagic a = 0)
    (h1' : c'.accts mk1 = some m1) (hLM1 : isLiveMktAcct df.percProgId m1) (hDM1 : acctMktDex m1 = df.dexKey)
    (hM1F : acctMktMarketId m1 = acctDexNextMarketId dPre ∧ acctMktStatus m1 = STATUS_ACTIVE ∧
      acctMktOiLong m1 = 0 ∧ acctMktOiShort m1 = 0 ∧ acctMktRawBasisLong m1 = 0 ∧ acctMktRawBasisShort m1 = 0 ∧
      acctMktActiveLegs m1 = 0 ∧ acctMktRealizedPool m1 = 0 ∧ acctMktInsurance m1 = 0 ∧
      acctMktBuffer m1 = 0 ∧ acctMktRewardAccrued m1 = 0 ∧ acctMktTotalPosPnl m1 = 0)
    (hClean : ∀ k a, k ≠ df.dexKey → k ≠ mk1 → (c.accts k = some a → a.owner = df.percProgId → acctMagic a ≠ 0 → c'.accts k = some a) ∧
      (c'.accts k = some a → a.owner = df.percProgId → (acctMagic a = MAGIC_MARKET ∨ acctMagic a = MAGIC_PORTFOLIO ∨ k = df.dexKey) → c.accts k = some a)) :
    ChainDexLifecycleInv df pflKeys c' := by
  obtain ⟨_, hSide, hCoh, hId, hStr, hSt, mktKeys, d0, hD0, _, hNdM, hMK, hMCov, hPK, hR, hI, hB, hRew, hCap, hPnl⟩ := hInv
  rw [hDPre] at hD0; cases hD0; obtain ⟨dId, hDId, _, hNxtGe, hIdRng, hIdInj⟩ := hId; rw [hDPre] at hDId; cases hDId
  have hNxtNat : (acctDexNextMarketId d').toNat = (acctDexNextMarketId dPre).toNat + 1 := by
    rw [hDBktEq.1]; exact u64_add_toNat_noWrap hDBktEq.2.1
  have hNotMK : mk1 ∉ mktKeys := fun hm => let ⟨a, ha, ho, hmag⟩ := hMK mk1 hm; hmag (hNotLive0 a ha ho)
  have hNoLegPre : ∀ pk p, c.accts pk = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey →
      ∀ j < MAX_LEGS.toNat, acctLegActive p j ≠ 0 → acctLegMarket p j ≠ mk1 := fun pk p hP hLP hDP j hj hAct hEq => by
    obtain ⟨a, hA, ⟨hLA, _, _⟩ | ⟨hClA, _⟩⟩ := ((hStr pk p hP hLP hDP).2.2 j hj hAct).2.2.1
    · rw [hEq] at hA; exact absurd (hNotLive0 a hA hLA.1) (by rw [hLA.2.2]; decide)
    · rw [hEq] at hA; exact absurd (hNotLive0 a hA hClA.1) (by rw [hClA.2.2]; decide)
  have hCovP' : ∀ pk p', c'.accts pk = some p' → isLivePflAcct df.percProgId p' → acctPflDex p' = df.dexKey → pk ∈ pflKeys := fun pk p' hP' hLP' hDP' => by
    have hnd : pk ≠ df.dexKey := fun e => by subst e; rw [hD'] at hP'; cases hP'; exact isLiveDexAcct_not_pfl hLD' hLP'
    have hnm : pk ≠ mk1 := fun e => by subst e; rw [h1'] at hP'; cases hP'; exact isLiveMktAcct_not_pfl hLM1 hLP'
    exact hSide.2.1 pk p' ((hClean pk p' hnd hnm).2 hP' hLP'.1 (Or.inr (Or.inl hLP'.2.2))) hLP' hDP'
  have hBackP : ∀ pk p', c'.accts pk = some p' → isLivePflAcct df.percProgId p' → acctPflDex p' = df.dexKey → c.accts pk = some p' := fun pk p' hP' hLP' hDP' =>
    (hClean pk p' (fun e => by subst e; rw [hD'] at hP'; cases hP'; exact isLiveDexAcct_not_pfl hLD' hLP')
      (fun e => by subst e; rw [h1'] at hP'; cases hP'; exact isLiveMktAcct_not_pfl hLM1 hLP')).2 hP' hLP'.1 (Or.inr (Or.inl hLP'.2.2))
  have hKeepP : ∀ pk p, c.accts pk = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → c'.accts pk = some p := fun pk p hP hLP _ =>
    (hClean pk p (fun e => by subst e; rw [hDPre] at hP; cases hP; exact isLiveDexAcct_not_pfl hLD hLP)
      (fun e => by subst e; exact absurd (hNotLive0 p hP hLP.1) (by rw [hLP.2.2]; decide))).1 hP hLP.1 (by rw [hLP.2.2]; decide)
  have hLegEq : ∀ mk k i, legSideRawBasis df c' mk SIDE_LONG k i = legSideRawBasis df c mk SIDE_LONG k i ∧
      legSideRawBasis df c' mk SIDE_SHORT k i = legSideRawBasis df c mk SIDE_SHORT k i ∧
      legOpenBool df c' mk k i = legOpenBool df c mk k i ∧
      legMktPosPnl df c' mk k i = legMktPosPnl df c mk k i := fun mk k i => by
    by_cases hC : ∃ p, c.accts k = some p ∧ isLivePflAcct df.percProgId p ∧ acctPflDex p = df.dexKey
    · obtain ⟨p, hP, hLP, hDP⟩ := hC; unfold legSideRawBasis legOpenBool legMktPosPnl; rw [hP, hKeepP k p hP hLP hDP]; exact ⟨rfl, rfl, rfl, rfl⟩
    · have b0 : ∀ a, c.accts k = some a → isLiveDexPflBool df a = false := fun a ha =>
        Bool.eq_false_iff.mpr fun h => let hp := isLiveDexPflBool_eq_true_iff.mp h; hC ⟨a, ha, hp.1, hp.2⟩
      have b1 : ∀ a', c'.accts k = some a' → isLiveDexPflBool df a' = false := fun a' ha' =>
        Bool.eq_false_iff.mpr fun h => let hp := isLiveDexPflBool_eq_true_iff.mp h; hC ⟨a', hBackP k a' ha' hp.1 hp.2, hp.1, hp.2⟩
      unfold legSideRawBasis legOpenBool legMktPosPnl; cases hc : c.accts k <;> cases hc' : c'.accts k <;> simp [hc, hc', b0, b1]
  have hBackM : ∀ mk m', mk ≠ mk1 → c'.accts mk = some m' → isLiveMktAcct df.percProgId m' → acctMktDex m' = df.dexKey → c.accts mk = some m' := fun mk m' hnm hM' hLM' _ =>
    (hClean mk m' (fun e => by subst e; rw [hD'] at hM'; cases hM'; exact isLiveDexAcct_not_mkt hLD' hLM') hnm).2 hM' hLM'.1 (Or.inl hLM'.2.2)
  have hSide' : ChainAllMktsSideRawSumInv df c' pflKeys := ⟨hSide.1, hCovP', fun mk m' hM' hLM' hDM' => by
    by_cases hmk : mk = mk1
    · subst hmk; rw [h1'] at hM'; cases hM'
      exact sideRawSumInv_established_at_createMarket hSide.1 hCovP' h1' hLM1 hDM1 hM1F.2.2.2.2.1 hM1F.2.2.2.2.2.1
        hM1F.2.2.1 hM1F.2.2.2.1 hM1F.2.2.2.2.2.2.1 fun pk _ p hP hLP hDP => hNoLegPre pk p (hBackP pk p hP hLP hDP) hLP hDP
    · exact sideRawSumInv_preserved_by_frame (hSide.2.2 mk m' (hBackM mk m' hmk hM' hLM' hDM') hLM' hDM') hCovP'
        ⟨m', hM', hLM', hDM', fun m0 h0 => by rw [hBackM mk m' hmk hM' hLM' hDM'] at h0; cases h0; exact ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
        fun k _ i _ => ⟨(hLegEq mk k i).1, (hLegEq mk k i).2.1, (hLegEq mk k i).2.2.1⟩⟩
  have hCoh' : ChainAllPflLegCoherent df c' := fun pk p' i hP' hLP' hDP' hi hAct =>
    hCoh pk p' i (hBackP pk p' hP' hLP' hDP') hLP' hDP' hi hAct
  have hAllId' : ChainAllMktsIdInv df c' := ⟨d', hD', hLD', by omega, fun mk m' hM' hLM' hDM' => by
    by_cases hmk : mk = mk1
    · subst hmk; rw [h1'] at hM'; cases hM'; rw [hM1F.1, hNxtNat]; exact ⟨by omega, by omega⟩
    · have hm := hIdRng mk m' (hBackM mk m' hmk hM' hLM' hDM') hLM' hDM'; omega,
    fun mk1' mk2' m1' m2' hA1 hLA1 hDA1 hA2 hLA2 hDA2 hEq => by
      by_cases e1 : mk1' = mk1 <;> by_cases e2 : mk2' = mk1
      · exact e1.trans e2.symm
      · subst e1; rw [h1'] at hA1; cases hA1; have := hIdRng mk2' m2' (hBackM mk2' m2' e2 hA2 hLA2 hDA2) hLA2 hDA2; rw [← hEq, hM1F.1] at this; omega
      · subst e2; rw [h1'] at hA2; cases hA2; have := hIdRng mk1' m1' (hBackM mk1' m1' e1 hA1 hLA1 hDA1) hLA1 hDA1; rw [hEq, hM1F.1] at this; omega
      · exact hIdInj mk1' mk2' m1' m2' (hBackM _ _ e1 hA1 hLA1 hDA1) hLA1 hDA1 (hBackM _ _ e2 hA2 hLA2 hDA2) hLA2 hDA2 hEq⟩
  have hAllStr' : ChainAllPflStructInv df c' := fun pk p' hP' hLP' hDP' => by
    have hP0 := hBackP pk p' hP' hLP' hDP'; have hPS := hStr pk p' hP0 hLP' hDP'
    refine ⟨hPS.1, hPS.2.1, fun j hj hAct => ?_⟩
    have hS := hPS.2.2 j hj hAct; obtain ⟨d0, hD0, hLt⟩ := hS.1; rw [hDPre] at hD0; cases hD0
    have hNeMk1 : acctLegMarket p' j ≠ mk1 := hNoLegPre pk p' hP0 hLP' hDP' j hj hAct
    obtain ⟨a, hA, hCase⟩ := hS.2.2.1
    refine ⟨⟨d', hD', by omega⟩, hS.2.1, ⟨a, ?_, hCase⟩,
      fun mk m' hM' hLM' hDM' hEq => by
        by_cases hmk : mk = mk1
        · rw [hmk] at hM' ⊢; rw [h1'] at hM'; cases hM'
          have hEqN := congrArg UInt64.toNat hEq; rw [hM1F.1] at hEqN; omega
        · exact hS.2.2.2.1 mk m' (hBackM mk m' hmk hM' hLM' hDM') hLM' hDM' hEq,
      fun mk m' hM' hLM' hDM' hEq => by
        by_cases hmk : mk = mk1
        · exact absurd (hEq.trans hmk) hNeMk1
        · exact hS.2.2.2.2 mk m' (hBackM mk m' hmk hM' hLM' hDM') hLM' hDM' hEq⟩
    rcases hCase with ⟨hLA, _, _⟩ | ⟨hClA, _⟩
    · exact (hClean _ a (fun e => by rw [e, hDPre] at hA; cases hA; exact isLiveDexAcct_not_mkt hLD hLA) hNeMk1).1 hA hLA.1 (by rw [hLA.2.2]; decide)
    · exact (hClean _ a (fun e => by rw [e, hDPre] at hA; cases hA; exact isLiveDexAcct_not_closed hLD hClA) hNeMk1).1 hA hClA.1 (by rw [hClA.2.2]; decide)
  have hAllSt' : ChainAllMktsStatusInv df c' := fun mk m' hM' hLM' hDM' => by
    by_cases hmk : mk = mk1
    · subst hmk; rw [h1'] at hM'; cases hM'; exact Or.inl hM1F.2.1
    · exact hSt mk m' (hBackM mk m' hmk hM' hLM' hDM') hLM' hDM'
  have hBktC : ∀ {f : ChainAcct → UInt64}, (f m1).toNat = 0 → (∀ k ∈ mktKeys, mktBucketNat df f c' k = mktBucketNat df f c k) ∧
      sumListMap (mktBucketNat df f c') (mk1 :: mktKeys) = sumListMap (mktBucketNat df f c) mktKeys := fun {f} hf0 => by
    have hOth : ∀ k ∈ mktKeys, mktBucketNat df f c' k = mktBucketNat df f c k := fun k hk => by
      obtain ⟨a, hA, hO, hM⟩ := hMK k hk; have hne1 : k ≠ mk1 := fun e => hNotMK (e ▸ hk)
      by_cases hkd : k = df.dexKey
      · subst hkd; rw [hDPre] at hA; cases hA
        have b0 : isLiveDexMktBool df dPre = false := Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_mkt hLD (isLiveDexMktBool_eq_true_iff.mp h).1
        have b1 : isLiveDexMktBool df d' = false := Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_mkt hLD' (isLiveDexMktBool_eq_true_iff.mp h).1
        unfold mktBucketNat; rw [hDPre, hD']; simp [b0, b1]
      · unfold mktBucketNat; rw [hA, (hClean k a hkd hne1).1 hA hO hM]
    refine ⟨hOth, ?_⟩
    have hz : mktBucketNat df f c' mk1 = 0 := by unfold mktBucketNat; rw [h1']; simp [hf0]
    simp only [sumListMap, hz, Nat.zero_add]; exact sumListMap_congr _ _ mktKeys hOth
  have ⟨_, _, _, _, _, _, _, hM1R, hM1I, hM1B, hM1Rew, _⟩ := hM1F
  refine ⟨hGlob', hSide', hCoh', hAllId', hAllStr', hAllSt', mk1 :: mktKeys, d', hD', hLD',
    List.nodup_cons.mpr ⟨hNotMK, hNdM⟩, fun k hk => by
      rcases List.mem_cons.mp hk with rfl | hk'
      · exact ⟨m1, h1', hLM1.1, by rw [hLM1.2.2]; decide⟩
      · obtain ⟨a, hA, hO, hM⟩ := hMK k hk'; have hne1 : k ≠ mk1 := fun e => hNotMK (e ▸ hk')
        by_cases hkd : k = df.dexKey
        · subst hkd; rw [hDPre] at hA; cases hA; exact ⟨d', hD', hLD'.1, by rw [hLD'.2.2]; decide⟩
        · exact ⟨a, (hClean k a hkd hne1).1 hA hO hM, hO, hM⟩,
    fun mk m' hM' hLM' hDM' => by
      by_cases hmk : mk = mk1; · subst hmk; exact List.mem_cons_self
      · exact List.mem_cons_of_mem mk1 (hMCov mk m' (hBackM mk m' hmk hM' hLM' hDM') hLM' hDM'),
    fun k hk => by
      obtain ⟨a, hA, hO, hM⟩ := hPK k hk
      have hne1 : k ≠ mk1 := fun e => by subst e; exact hM (hNotLive0 a hA hO)
      by_cases hkd : k = df.dexKey
      · subst hkd; rw [hDPre] at hA; cases hA; exact ⟨d', hD', hLD'.1, by rw [hLD'.2.2]; decide⟩
      · exact ⟨a, (hClean k a hkd hne1).1 hA hO hM, hO, hM⟩,
    by rw [(hBktC (f := acctMktRealizedPool) (by simp [hM1R])).2, hDBktEq.2.2.1]; exact hR,
    by rw [(hBktC (f := acctMktInsurance) (by simp [hM1I])).2, hDBktEq.2.2.2.1]; exact hI,
    by rw [(hBktC (f := acctMktBuffer) (by simp [hM1B])).2, hDBktEq.2.2.2.2.1]; exact hB,
    by rw [(hBktC (f := acctMktRewardAccrued) (by simp [hM1Rew])).2, hDBktEq.2.2.2.2.2.1]; exact hRew,
    by rw [sumListMap_congr (pflTotalCapNat df c') (pflTotalCapNat df c) pflKeys fun k hk => by
          obtain ⟨a, hA, hO, hM⟩ := hPK k hk; have hne1 : k ≠ mk1 := fun e => by subst e; exact hM (hNotLive0 a hA hO)
          by_cases hkd : k = df.dexKey
          · subst hkd; rw [hDPre] at hA; cases hA
            have b0 : isLiveDexPflBool df dPre = false := Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_pfl hLD (isLiveDexPflBool_eq_true_iff.mp h).1
            have b1 : isLiveDexPflBool df d' = false := Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_pfl hLD' (isLiveDexPflBool_eq_true_iff.mp h).1
            unfold pflTotalCapNat; rw [hDPre, hD']; simp [b0, b1]
          · unfold pflTotalCapNat; rw [hA, (hClean k a hkd hne1).1 hA hO hM],
        hDBktEq.2.2.2.2.2.2]; exact hCap,
    fun mk m' hM' hLM' hDM' => by
      have hEqP : sumChainLegs (legMktPosPnl df c' mk) MAX_LEGS.toNat pflKeys = sumChainLegs (legMktPosPnl df c mk) MAX_LEGS.toNat pflKeys :=
        sumChainLegs_congr _ _ _ _ fun k _ i _ => (hLegEq mk k i).2.2.2
      rw [hEqP]; by_cases hmk : mk = mk1
      · rw [hmk] at hM' ⊢; rw [h1'] at hM'; cases hM'
        have hz : ∀ pKey ∈ pflKeys, ∀ p, c.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey →
            ∀ i < MAX_LEGS.toNat, legMktPosPnl df c mk1 pKey i = 0 := fun pk _ p hP hLP hDP i hi => by
          unfold legMktPosPnl; rw [hP]; dsimp only; rw [isLiveDexPflBool_eq_true_iff.mpr ⟨hLP, hDP⟩]
          split
          · next hC => simp only [Bool.true_and, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hC; exact absurd hC.2 (hNoLegPre pk p hP hLP hDP i hi hC.1)
          · rfl
        have : sumChainLegs (legMktPosPnl df c mk1) MAX_LEGS.toNat pflKeys = 0 :=
          (sumChainLegs_eq_zero_iff _ _ _).mpr fun pk hk i hi => by
            cases hG : c.accts pk with
            | none => unfold legMktPosPnl; rw [hG]
            | some a =>
              by_cases hLP : isLivePflAcct df.percProgId a ∧ acctPflDex a = df.dexKey
              · exact hz pk hk a hG hLP.1 hLP.2 i hi
              · unfold legMktPosPnl; rw [hG]; simp [Bool.eq_false_iff.mpr fun h => hLP (isLiveDexPflBool_eq_true_iff.mp h)]
        rw [this]; exact Nat.zero_le _
      · exact hPnl mk m' (hBackM mk m' hmk hM' hLM' hDM') hLM' hDM'⟩

private theorem op5_initPortfolio_pres {df : DeploymentFacts} {pflKeys : List Pubkey} {c c' : Chain}
    {pk1 : Pubkey} {p1 : ChainAcct}
    (hInv : ChainDexLifecycleInv df pflKeys c) (hGlob' : ChainGlobalInv df c')
    (hNotLive0 : ∀ a, c.accts pk1 = some a → a.owner = df.percProgId → acctMagic a = 0)
    (h1' : c'.accts pk1 = some p1) (hLP1 : isLivePflAcct df.percProgId p1) (_hDP1 : acctPflDex p1 = df.dexKey)
    (hP1F : acctPflCapital p1 = 0 ∧ acctPflTotalLockedMm p1 = 0 ∧
      ∀ j < MAX_LEGS.toNat, acctLegActive p1 j = 0 ∧ acctLegSide p1 j = SIDE_FLAT ∧
        acctLegRawBasis p1 j = 0 ∧ acctLegPosPnl p1 j = 0 ∧ acctLegLockedMm p1 j = 0)
    (hClean : ∀ k a, k ≠ pk1 → (c.accts k = some a → a.owner = df.percProgId → acctMagic a ≠ 0 → c'.accts k = some a) ∧
      (c'.accts k = some a → a.owner = df.percProgId → (acctMagic a = MAGIC_MARKET ∨ acctMagic a = MAGIC_PORTFOLIO ∨ k = df.dexKey) → c.accts k = some a)) :
    ChainDexLifecycleInv df (pk1 :: pflKeys) c' := by
  obtain ⟨_, hSide, hCoh, hId, hStr, hSt, mktKeys, d, hD, hLD, hNdM, hMK, hMCov, hPK, hR, hI, hB, hRew, hCap, hPnl⟩ := hInv
  have hNeD : pk1 ≠ df.dexKey := fun e => by subst e; exact absurd (hNotLive0 d hD hLD.1) (by rw [hLD.2.2]; decide)
  have hD' : c'.accts df.dexKey = some d := (hClean df.dexKey d hNeD.symm).1 hD hLD.1 (by rw [hLD.2.2]; decide)
  have hNotPK : pk1 ∉ pflKeys := fun hp => let ⟨a, ha, ho, hm⟩ := hPK pk1 hp; hm (hNotLive0 a ha ho)
  have hBackP : ∀ pk p', pk ≠ pk1 → c'.accts pk = some p' → isLivePflAcct df.percProgId p' → c.accts pk = some p' := fun pk p' hne hP' hLP' =>
    (hClean pk p' hne).2 hP' hLP'.1 (Or.inr (Or.inl hLP'.2.2))
  have hKeepP : ∀ pk p, c.accts pk = some p → isLivePflAcct df.percProgId p → c'.accts pk = some p := fun pk p hP hLP =>
    (hClean pk p (fun e => by subst e; exact absurd (hNotLive0 p hP hLP.1) (by rw [hLP.2.2]; decide))).1 hP hLP.1 (by rw [hLP.2.2]; decide)
  have hBackM : ∀ mk m', c'.accts mk = some m' → isLiveMktAcct df.percProgId m' → c.accts mk = some m' := fun mk m' hM' hLM' =>
    (hClean mk m' (fun e => by subst e; rw [h1'] at hM'; cases hM'; exact isLiveMktAcct_not_pfl hLM' hLP1)).2 hM' hLM'.1 (Or.inl hLM'.2.2)
  have hCovP' : ∀ pk p', c'.accts pk = some p' → isLivePflAcct df.percProgId p' → acctPflDex p' = df.dexKey → pk ∈ (pk1 :: pflKeys) := fun pk p' hP' hLP' hDP' => by
    by_cases h : pk = pk1; · exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem pk1 (hSide.2.1 pk p' (hBackP pk p' h hP' hLP') hLP' hDP')
  have hLegEq : ∀ mk sd k i, k ≠ pk1 → legSideRawBasis df c' mk sd k i = legSideRawBasis df c mk sd k i ∧
      legOpenBool df c' mk k i = legOpenBool df c mk k i ∧ legMktPosPnl df c' mk k i = legMktPosPnl df c mk k i := fun mk sd k i hne => by
    by_cases hC : ∃ p, c.accts k = some p ∧ isLivePflAcct df.percProgId p ∧ acctPflDex p = df.dexKey
    · obtain ⟨p, hP, hLP, _⟩ := hC; unfold legSideRawBasis legOpenBool legMktPosPnl; rw [hP, hKeepP k p hP hLP]; exact ⟨rfl, rfl, rfl⟩
    · have b0 : ∀ a, c.accts k = some a → isLiveDexPflBool df a = false := fun a ha =>
        Bool.eq_false_iff.mpr fun h => let hp := isLiveDexPflBool_eq_true_iff.mp h; hC ⟨a, ha, hp.1, hp.2⟩
      have b1 : ∀ a', c'.accts k = some a' → isLiveDexPflBool df a' = false := fun a' ha' =>
        Bool.eq_false_iff.mpr fun h => let hp := isLiveDexPflBool_eq_true_iff.mp h; hC ⟨a', hBackP k a' hne ha' hp.1, hp.1, hp.2⟩
      unfold legSideRawBasis legOpenBool legMktPosPnl; cases hc : c.accts k <;> cases hc' : c'.accts k <;> simp [hc, hc', b0, b1]
  have hSide' : ChainAllMktsSideRawSumInv df c' (pk1 :: pflKeys) := ⟨List.nodup_cons.mpr ⟨hNotPK, hSide.1⟩, hCovP', fun mk m' hM' hLM' hDM' => by
    obtain ⟨_, _, m0, hM0, _, _, hSL, hSS, hCnt, hOL, hOS⟩ := hSide.2.2 mk m' (hBackM mk m' hM' hLM') hLM' hDM'
    rw [hBackM mk m' hM' hLM'] at hM0; cases hM0
    have hZ0 : ∀ f : Pubkey → Nat → Nat, (∀ i < MAX_LEGS.toNat, f pk1 i = 0) → sumChainLegs f MAX_LEGS.toNat (pk1 :: pflKeys) = sumChainLegs f MAX_LEGS.toNat pflKeys := fun f hf => by
      unfold sumChainLegs; simp only [sumListMap]; change sumN (f pk1) MAX_LEGS.toNat + sumChainLegs f MAX_LEGS.toNat pflKeys = sumChainLegs f MAX_LEGS.toNat pflKeys
      rw [(sumN_eq_zero_iff (f pk1) MAX_LEGS.toNat).mpr hf, Nat.zero_add]
    have hSL' : sumChainLegs (legSideRawBasis df c' mk SIDE_LONG) MAX_LEGS.toNat (pk1 :: pflKeys) = (acctMktRawBasisLong m').toNat := by
      rw [hZ0 _ fun i hi => by unfold legSideRawBasis; rw [h1']; dsimp only; simp [(hP1F.2.2 i hi).1],
          sumChainLegs_congr _ (legSideRawBasis df c mk SIDE_LONG) _ _ fun k hk i _ => (hLegEq mk SIDE_LONG k i fun e => hNotPK (e ▸ hk)).1, ← hSL]
    have hSS' : sumChainLegs (legSideRawBasis df c' mk SIDE_SHORT) MAX_LEGS.toNat (pk1 :: pflKeys) = (acctMktRawBasisShort m').toNat := by
      rw [hZ0 _ fun i hi => by unfold legSideRawBasis; rw [h1']; dsimp only; simp [(hP1F.2.2 i hi).1],
          sumChainLegs_congr _ (legSideRawBasis df c mk SIDE_SHORT) _ _ fun k hk i _ => (hLegEq mk SIDE_SHORT k i fun e => hNotPK (e ▸ hk)).1, ← hSS]
    have hCnt' : countChainLegs (legOpenBool df c' mk) MAX_LEGS.toNat (pk1 :: pflKeys) = (acctMktActiveLegs m').toNat := by
      have hz : countN (legOpenBool df c' mk pk1) MAX_LEGS.toNat = 0 := (countN_eq_zero_iff _ _).mpr fun i hi => by
        unfold legOpenBool; rw [h1']; dsimp only; simp [(hP1F.2.2 i hi).1]
      unfold countChainLegs; simp only [sumListMap]; rw [hz, Nat.zero_add]; change countChainLegs (legOpenBool df c' mk) MAX_LEGS.toNat pflKeys = _
      rw [countChainLegs_congr _ (legOpenBool df c mk) _ _ fun k hk i _ => (hLegEq mk SIDE_LONG k i fun e => hNotPK (e ▸ hk)).2.1, ← hCnt]
    exact ⟨List.nodup_cons.mpr ⟨hNotPK, hSide.1⟩, hCovP', m', hM', hLM', hDM', hSL'.symm, hSS'.symm, hCnt'.symm, hOL, hOS⟩⟩
  have hCoh' : ChainAllPflLegCoherent df c' := fun pk p' i hP' hLP' hDP' hi hAct => by
    by_cases h : pk = pk1
    · subst h; rw [h1'] at hP'; cases hP'; exact absurd (hP1F.2.2 i hi).1 hAct
    · exact hCoh pk p' i (hBackP pk p' h hP' hLP') hLP' hDP' hi hAct
  obtain ⟨dId, hDId, _, hNxtGe, hIdRng, hIdInj⟩ := hId; rw [hD] at hDId; cases hDId
  have hAllId' : ChainAllMktsIdInv df c' := ⟨d, hD', hLD, hNxtGe,
    fun mk m' hM' hLM' hDM' => hIdRng mk m' (hBackM mk m' hM' hLM') hLM' hDM',
    fun mk1 mk2 m1 m2 hA1 hLA1 hDA1 hA2 hLA2 hDA2 => hIdInj mk1 mk2 m1 m2 (hBackM _ _ hA1 hLA1) hLA1 hDA1 (hBackM _ _ hA2 hLA2) hLA2 hDA2⟩
  have hAllStr' : ChainAllPflStructInv df c' := fun pk p' hP' hLP' hDP' => by
    by_cases h : pk = pk1
    · subst h; rw [h1'] at hP'; cases hP'
      have hLSum : pflLockedMmSumNat p1 = 0 := (sumN_eq_zero_iff _ _).mpr fun j hj => by rw [(hP1F.2.2 j hj).2.2.2.2]; rfl
      refine ⟨by rw [hLSum, hP1F.2.1]; exact Nat.le_refl _, fun j hj _ => (hP1F.2.2 j hj).2, fun j hj hAct => absurd (hP1F.2.2 j hj).1 hAct⟩
    · have hPS := hStr pk p' (hBackP pk p' h hP' hLP') hLP' hDP'
      refine ⟨hPS.1, hPS.2.1, fun j hj hAct => ?_⟩
      have hS := hPS.2.2 j hj hAct; obtain ⟨d0, hD0, hLt⟩ := hS.1; rw [hD] at hD0; cases hD0
      obtain ⟨a, hA, hCase⟩ := hS.2.2.1
      have hNe1 : acctLegMarket p' j ≠ pk1 := fun e => by
        rw [e] at hA; rcases hCase with ⟨hLA, _, _⟩ | ⟨hClA, _⟩
        · exact absurd (hNotLive0 a hA hLA.1) (by rw [hLA.2.2]; decide)
        · exact absurd (hNotLive0 a hA hClA.1) (by rw [hClA.2.2]; decide)
      refine ⟨⟨d, hD', hLt⟩, hS.2.1, ⟨a, ?_, hCase⟩,
        fun mk m' hM' hLM' => hS.2.2.2.1 mk m' (hBackM mk m' hM' hLM') hLM',
        fun mk m' hM' hLM' => hS.2.2.2.2 mk m' (hBackM mk m' hM' hLM') hLM'⟩
      rcases hCase with ⟨hLA, _, _⟩ | ⟨hClA, _⟩
      · exact (hClean _ a hNe1).1 hA hLA.1 (by rw [hLA.2.2]; decide)
      · exact (hClean _ a hNe1).1 hA hClA.1 (by rw [hClA.2.2]; decide)
  have hAllSt' : ChainAllMktsStatusInv df c' := fun mk m' hM' hLM' hDM' => hSt mk m' (hBackM mk m' hM' hLM') hLM' hDM'
  have hMKOth : ∀ f k, k ∈ mktKeys → mktBucketNat df f c' k = mktBucketNat df f c k := fun f k hk => by
    obtain ⟨a, hA, hO, hM⟩ := hMK k hk
    have hne1 : k ≠ pk1 := fun e => by subst e; exact hM (hNotLive0 a hA hO)
    unfold mktBucketNat; rw [hA, (hClean k a hne1).1 hA hO hM]
  have hCap' : sumListMap (pflTotalCapNat df c') (pk1 :: pflKeys) ≤ (acctDexTotalCapital d).toNat := by
    have hz : pflTotalCapNat df c' pk1 = 0 := by unfold pflTotalCapNat; rw [h1']; dsimp only; rw [hP1F.1, hP1F.2.1]; simp
    have hOth : sumListMap (pflTotalCapNat df c') pflKeys = sumListMap (pflTotalCapNat df c) pflKeys :=
      sumListMap_congr _ _ pflKeys fun k hk => by
        obtain ⟨a, hA, hO, hM⟩ := hPK k hk; unfold pflTotalCapNat; rw [hA, (hClean k a fun e => hNotPK (e ▸ hk)).1 hA hO hM]
    simp only [sumListMap, hz, Nat.zero_add]; rw [hOth]; exact hCap
  refine ⟨hGlob', hSide', hCoh', hAllId', hAllStr', hAllSt', mktKeys, d, hD', hLD, hNdM,
    fun k hk => let ⟨a, hA, hO, hM⟩ := hMK k hk; ⟨a, (hClean k a fun e => by subst e; exact hM (hNotLive0 a hA hO)).1 hA hO hM, hO, hM⟩,
    fun mk m' hM' hLM' => hMCov mk m' (hBackM mk m' hM' hLM') hLM',
    fun k hk => by
      rcases List.mem_cons.mp hk with rfl | hk'
      · exact ⟨p1, h1', hLP1.1, by rw [hLP1.2.2]; decide⟩
      · obtain ⟨a, hA, hO, hM⟩ := hPK k hk'; exact ⟨a, (hClean k a fun e => hNotPK (e ▸ hk')).1 hA hO hM, hO, hM⟩,
    by rw [sumListMap_congr _ _ _ fun k hk => hMKOth _ k hk]; exact hR,
    by rw [sumListMap_congr _ _ _ fun k hk => hMKOth _ k hk]; exact hI,
    by rw [sumListMap_congr _ _ _ fun k hk => hMKOth _ k hk]; exact hB,
    by rw [sumListMap_congr _ _ _ fun k hk => hMKOth _ k hk]; exact hRew,
    hCap', fun mk m' hM' hLM' hDM' => by
      have hz : sumN (legMktPosPnl df c' mk pk1) MAX_LEGS.toNat = 0 := (sumN_eq_zero_iff _ _).mpr fun i hi => by
        unfold legMktPosPnl; rw [h1']; simp [(hP1F.2.2 i hi).1]
      have hOth : sumChainLegs (legMktPosPnl df c' mk) MAX_LEGS.toNat pflKeys = sumChainLegs (legMktPosPnl df c mk) MAX_LEGS.toNat pflKeys :=
        sumChainLegs_congr _ _ _ _ fun k hk i _ => (hLegEq mk SIDE_LONG k i fun e => hNotPK (e ▸ hk)).2.2
      unfold sumChainLegs; simp only [sumListMap]; change sumN (legMktPosPnl df c' mk pk1) MAX_LEGS.toNat + sumChainLegs (legMktPosPnl df c' mk) MAX_LEGS.toNat pflKeys ≤ _
      rw [hz, Nat.zero_add, hOth]; exact hPnl mk m' (hBackM mk m' hM' hLM') hLM' hDM'⟩

private theorem op19_closeAccount_pres {df : DeploymentFacts} {pflKeys : List Pubkey} {c c' : Chain}
    {accKey : Pubkey} {acc acc' : ChainAcct}
    (hInv : ChainDexLifecycleInv df pflKeys c) (hGlob' : ChainGlobalInv df c')
    (hSideCoh' : ChainAllMktsSideRawSumInv df c' pflKeys ∧ ChainAllPflLegCoherent df c')
    (hNeD : accKey ≠ df.dexKey) (h0 : c.accts accKey = some acc) (h0' : c'.accts accKey = some acc')
    (hClosed' : isClosedAcct df.percProgId acc')
    (hRaw0 : isLiveMktAcct df.percProgId acc → acctMktRawBasisLong acc = 0 ∧ acctMktRawBasisShort acc = 0)
    (hClean : ∀ k, k ≠ accKey →
      (∀ a, c.accts k = some a → a.owner = df.percProgId → acctMagic a ≠ 0 →
        ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) ∧
      (∀ a', c'.accts k = some a' →
        ((isLiveMktAcct df.percProgId a' ∧ acctMktDex a' = df.dexKey) ∨
         (isLivePflAcct df.percProgId a' ∧ acctPflDex a' = df.dexKey) ∨ k = df.dexKey) →
        ∃ a, c.accts k = some a ∧ a.owner = a'.owner ∧ a.data = a'.data)) :
    ChainDexLifecycleInv df pflKeys c' := by
  obtain ⟨_, hSide, hCoh, hId, hStr, hSt, mktKeys, d, hD, hLD, hNdM, hMK, hMCov, hPK, hR, hI, hB, hRew, hCap, hPnl⟩ := hInv
  obtain ⟨d', hD', hDO, hDD⟩ := (hClean df.dexKey hNeD.symm).1 d hD hLD.1 (by rw [hLD.2.2]; decide)
  have hed := acct_eq_data_fields (progId := df.percProgId) hDO hDD
  have hLD' : isLiveDexAcct df.percProgId d' := hed.liveDex.mpr hLD
  have hNeCl : ∀ a', c'.accts accKey = some a' → ¬ isLiveMktAcct df.percProgId a' ∧ ¬ isLivePflAcct df.percProgId a' := fun a' hA' => by
    rw [h0'] at hA'; cases hA'; exact ⟨fun h => absurd (hClosed'.2.2.symm.trans h.2.2) (by decide), fun h => absurd (hClosed'.2.2.symm.trans h.2.2) (by decide)⟩
  have hBackM : ∀ mk m', c'.accts mk = some m' → isLiveMktAcct df.percProgId m' → acctMktDex m' = df.dexKey →
      ∃ m, c.accts mk = some m ∧ m.owner = m'.owner ∧ m.data = m'.data := fun mk m' hM' hLM' hDM' =>
    (hClean mk (fun e => by subst e; exact (hNeCl m' hM').1 hLM')).2 m' hM' (Or.inl ⟨hLM', hDM'⟩)
  have hBackP : ∀ pk p', c'.accts pk = some p' → isLivePflAcct df.percProgId p' → acctPflDex p' = df.dexKey →
      ∃ p, c.accts pk = some p ∧ p.owner = p'.owner ∧ p.data = p'.data := fun pk p' hP' hLP' hDP' =>
    (hClean pk (fun e => by subst e; exact (hNeCl p' hP').2 hLP')).2 p' hP' (Or.inr (Or.inl ⟨hLP', hDP'⟩))
  obtain ⟨dId, hDId, _, hNxtGe, hIdRng, hIdInj⟩ := hId; rw [hD] at hDId; cases hDId
  have hAllId' : ChainAllMktsIdInv df c' := ⟨d', hD', hLD', by rw [hed.nxtId]; exact hNxtGe,
    fun mk m' hM' hLM' hDM' => by
      obtain ⟨m, hM, hO, hDt⟩ := hBackM mk m' hM' hLM' hDM'; have he := acct_eq_data_fields (progId := df.percProgId) hO hDt
      rw [← he.mktId, hed.nxtId]; exact hIdRng mk m hM (he.liveMkt.mpr hLM') (he.mktDex.symm ▸ hDM'),
    fun mk1 mk2 m1 m2 h1 hL1 hD1 h2 hL2 hD2 hEq => by
      obtain ⟨m1P, h1P, hO1, hDt1⟩ := hBackM mk1 m1 h1 hL1 hD1; obtain ⟨m2P, h2P, hO2, hDt2⟩ := hBackM mk2 m2 h2 hL2 hD2
      have he1 := acct_eq_data_fields (progId := df.percProgId) hO1 hDt1; have he2 := acct_eq_data_fields (progId := df.percProgId) hO2 hDt2
      exact hIdInj mk1 mk2 m1P m2P h1P (he1.liveMkt.mpr hL1) (he1.mktDex.symm ▸ hD1) h2P (he2.liveMkt.mpr hL2) (he2.mktDex.symm ▸ hD2)
        (he1.mktId.trans (hEq.trans he2.mktId.symm))⟩
  have hAllStr' : ChainAllPflStructInv df c' := fun pk p' hP' hLP' hDP' => by
    obtain ⟨p, hP, hO, hDt⟩ := hBackP pk p' hP' hLP' hDP'; have he := acct_eq_data_fields (progId := df.percProgId) hO hDt
    have hPS := hStr pk p hP (he.livePfl.mpr hLP') (he.pflDex.symm ▸ hDP')
    have hLSum : pflLockedMmSumNat p' = pflLockedMmSumNat p := sumN_congr _ _ 8 fun j _ => by rw [he.legLk j]
    refine ⟨by rw [hLSum, ← he.lk]; exact hPS.1,
      fun j hj hA0 => by rw [← he.legSide j, ← he.legRaw j, ← he.legPnl j, ← he.legLk j]; exact hPS.2.1 j hj (by rw [he.legAct j]; exact hA0),
      fun j hj hAct => ?_⟩
    have hS := hPS.2.2 j hj (by rw [he.legAct j]; exact hAct); obtain ⟨d0, hD0, hLt⟩ := hS.1; rw [hD] at hD0; cases hD0
    obtain ⟨a, hA, hCase⟩ := hS.2.2.1
    refine ⟨⟨d', hD', by rw [← he.legMid j, hed.nxtId]; exact hLt⟩,
      fun i hi hAi hEq => hS.2.1 i hi (by rw [he.legAct i]; exact hAi) (by rw [he.legMid i, he.legMid j]; exact hEq),
      ?_,
      fun mk m' hM' hLM' hDM' hEq => by
        obtain ⟨m, hM, hOm, hDtm⟩ := hBackM mk m' hM' hLM' hDM'; have hem := acct_eq_data_fields (progId := df.percProgId) hOm hDtm
        rw [← he.legMkt j]; exact hS.2.2.2.1 mk m hM (hem.liveMkt.mpr hLM') (hem.mktDex.symm ▸ hDM') (by rw [he.legMid j, hem.mktId]; exact hEq),
      fun mk m' hM' hLM' hDM' hEq => by
        obtain ⟨m, hM, hOm, hDtm⟩ := hBackM mk m' hM' hLM' hDM'; have hem := acct_eq_data_fields (progId := df.percProgId) hOm hDtm
        rw [← he.legMid j, ← hem.mktId]; exact hS.2.2.2.2 mk m hM (hem.liveMkt.mpr hLM') (hem.mktDex.symm ▸ hDM') (by rw [he.legMkt j]; exact hEq)⟩
    by_cases hEq : acctLegMarket p' j = accKey
    · have hEq0 : acctLegMarket p j = accKey := by rw [he.legMkt j]; exact hEq
      rw [hEq0] at hA; rw [h0] at hA; cases hA
      have hSideFl : acctLegSide p j = SIDE_FLAT := by
        rcases hCase with ⟨hLA, hDA, _⟩ | ⟨_, hFl⟩
        · obtain ⟨hRL0, hRS0⟩ := hRaw0 hLA
          obtain ⟨_, _, m0, hM0, _, _, hSL, hSS, _⟩ := hSide.2.2 accKey acc h0 hLA hDA; rw [h0] at hM0; cases hM0
          have hMem := hSide.2.1 pk p hP (he.livePfl.mpr hLP') (he.pflDex.symm ▸ hDP')
          rcases hCoh pk p j hP (he.livePfl.mpr hLP') (he.pflDex.symm ▸ hDP') hj (by rw [he.legAct j]; exact hAct) with ⟨hFl, _⟩ | ⟨hL | hS, hRawPos⟩
          · exact hFl
          · have hLe := sumChainLegs_mem_le (legSideRawBasis df c accKey SIDE_LONG) MAX_LEGS.toNat pflKeys hMem hj
            rw [legSideRawBasis_of_live hP (he.livePfl.mpr hLP') (he.pflDex.symm ▸ hDP') (by rw [he.legAct j]; exact hAct) hEq0 hL, ← hSL, hRL0] at hLe; simp at hLe; omega
          · have hLe := sumChainLegs_mem_le (legSideRawBasis df c accKey SIDE_SHORT) MAX_LEGS.toNat pflKeys hMem hj
            rw [legSideRawBasis_of_live hP (he.livePfl.mpr hLP') (he.pflDex.symm ▸ hDP') (by rw [he.legAct j]; exact hAct) hEq0 hS, ← hSS, hRS0] at hLe; simp at hLe; omega
        · exact hFl
      exact ⟨acc', by rw [← he.legMkt j, hEq0]; exact h0', Or.inr ⟨hClosed', by rw [← he.legSide j]; exact hSideFl⟩⟩
    · have hEq0 : acctLegMarket p j ≠ accKey := by rw [he.legMkt j]; exact hEq
      obtain ⟨a', hA', hOa, hDta⟩ : ∃ a', c'.accts (acctLegMarket p j) = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data := by
        rcases hCase with ⟨hLA, _, _⟩ | ⟨hClA, _⟩
        · exact (hClean _ hEq0).1 a hA hLA.1 (by rw [hLA.2.2]; decide)
        · exact (hClean _ hEq0).1 a hA hClA.1 (by rw [hClA.2.2]; decide)
      have hea := acct_eq_data_fields (progId := df.percProgId) hOa hDta
      refine ⟨a', by rw [← he.legMkt j]; exact hA', ?_⟩
      rcases hCase with ⟨hLA, hDA, hIdA⟩ | ⟨hClA, hFl⟩
      · exact Or.inl ⟨hea.liveMkt.mpr hLA, hea.mktDex.symm ▸ hDA, by rw [← he.legMid j, hea.mktId]; exact hIdA⟩
      · exact Or.inr ⟨hea.closed.mpr hClA, by rw [← he.legSide j]; exact hFl⟩
  have hAllSt' : ChainAllMktsStatusInv df c' := fun mk m' hM' hLM' hDM' => by
    obtain ⟨m, hM, hO, hDt⟩ := hBackM mk m' hM' hLM' hDM'; have he := acct_eq_data_fields (progId := df.percProgId) hO hDt
    rw [← he.status]; exact hSt mk m hM (he.liveMkt.mpr hLM') (he.mktDex.symm ▸ hDM')
  have hMKBkt : ∀ (f : ChainAcct → UInt64), (∀ a' a, a'.owner = a.owner → a'.data = a.data → f a' = f a) →
      ∀ k ∈ mktKeys, mktBucketNat df f c' k ≤ mktBucketNat df f c k := fun f hf k hk => by
    by_cases he : k = accKey
    · subst he; unfold mktBucketNat; rw [h0']; simp [Bool.eq_false_iff.mpr fun h => (hNeCl acc' h0').1 (isLiveDexMktBool_eq_true_iff.mp h).1]
    · obtain ⟨a, hA, hO, hM⟩ := hMK k hk; obtain ⟨a', hA', hO', hDt'⟩ := (hClean k he).1 a hA hO hM
      unfold mktBucketNat isLiveDexMktBool acctMagic acctMktDex; rw [hA, hA']; dsimp only; rw [hO', hDt', hf a' a hO' hDt']; exact Nat.le_refl _
  have hPBCap : ∀ k ∈ pflKeys, pflTotalCapNat df c' k ≤ pflTotalCapNat df c k := fun k hk => by
    by_cases he : k = accKey
    · subst he; unfold pflTotalCapNat; rw [h0']; simp [Bool.eq_false_iff.mpr fun h => (hNeCl acc' h0').2 (isLiveDexPflBool_eq_true_iff.mp h).1]
    · obtain ⟨a, hA, hO, hM⟩ := hPK k hk; obtain ⟨a', hA', hO', hDt'⟩ := (hClean k he).1 a hA hO hM
      unfold pflTotalCapNat isLiveDexPflBool acctMagic acctPflDex acctPflCapital acctPflTotalLockedMm; rw [hA, hA']; dsimp only; rw [hO', hDt']; exact Nat.le_refl _
  have hSumLe : ∀ {α : Type} (f g : α → Nat) (l : List α), (∀ x ∈ l, f x ≤ g x) → sumListMap f l ≤ sumListMap g l := by
    intro α f g l hl; induction l with | nil => exact Nat.le_refl _ | cons x xs ih => simp only [sumListMap]; exact Nat.add_le_add (hl x (by simp)) (ih fun y hy => hl y (by simp [hy]))
  refine ⟨hGlob', hSideCoh'.1, hSideCoh'.2, hAllId', hAllStr', hAllSt', mktKeys, d', hD', hLD', hNdM,
    fun k hk => by
      by_cases he : k = accKey; · subst he; exact ⟨acc', h0', hClosed'.1, by rw [hClosed'.2.2]; decide⟩
      · obtain ⟨a, hA, hO, hM⟩ := hMK k hk; obtain ⟨a', hA', hO', hDt'⟩ := (hClean k he).1 a hA hO hM
        exact ⟨a', hA', hO'.trans hO, (acct_eq_data_fields (progId := df.percProgId) hO' hDt').magic.symm ▸ hM⟩,
    fun mk m' hM' hLM' hDM' => by
      obtain ⟨m, hM, hO, hDt⟩ := hBackM mk m' hM' hLM' hDM'; have he := acct_eq_data_fields (progId := df.percProgId) hO hDt
      exact hMCov mk m hM (he.liveMkt.mpr hLM') (he.mktDex.symm ▸ hDM'),
    fun k hk => by
      by_cases he : k = accKey; · subst he; exact ⟨acc', h0', hClosed'.1, by rw [hClosed'.2.2]; decide⟩
      · obtain ⟨a, hA, hO, hM⟩ := hPK k hk; obtain ⟨a', hA', hO', hDt'⟩ := (hClean k he).1 a hA hO hM
        exact ⟨a', hA', hO'.trans hO, (acct_eq_data_fields (progId := df.percProgId) hO' hDt').magic.symm ▸ hM⟩,
    Nat.le_trans (hSumLe _ _ mktKeys fun k hk => hMKBkt _ (fun _ _ _ hd => by unfold acctMktRealizedPool; rw [hd]) k hk) (by rw [hed.dRes]; exact hR),
    Nat.le_trans (hSumLe _ _ mktKeys fun k hk => hMKBkt _ (fun _ _ _ hd => by unfold acctMktInsurance; rw [hd]) k hk) (by rw [hed.dIns]; exact hI),
    Nat.le_trans (hSumLe _ _ mktKeys fun k hk => hMKBkt _ (fun _ _ _ hd => by unfold acctMktBuffer; rw [hd]) k hk) (by rw [hed.dBuf]; exact hB),
    Nat.le_trans (hSumLe _ _ mktKeys fun k hk => hMKBkt _ (fun _ _ _ hd => by unfold acctMktRewardAccrued; rw [hd]) k hk) (by rw [hed.dRew]; exact hRew),
    Nat.le_trans (hSumLe _ _ pflKeys hPBCap) (by rw [hed.dCap]; exact hCap),
    fun mk m' hM' hLM' hDM' => by
      obtain ⟨m, hM, hO, hDt⟩ := hBackM mk m' hM' hLM' hDM'; have he := acct_eq_data_fields (progId := df.percProgId) hO hDt
      have hL : sumChainLegs (legMktPosPnl df c' mk) MAX_LEGS.toNat pflKeys ≤ sumChainLegs (legMktPosPnl df c mk) MAX_LEGS.toNat pflKeys := by
        unfold sumChainLegs; refine hSumLe _ _ pflKeys fun k hk => sumN_le_of_pointwise _ _ _ fun i _ => ?_
        by_cases hek : k = accKey
        · subst hek; unfold legMktPosPnl; rw [h0']; simp [Bool.eq_false_iff.mpr fun h => (hNeCl acc' h0').2 (isLiveDexPflBool_eq_true_iff.mp h).1]
        · obtain ⟨a, hA, hO0, hM0⟩ := hPK k hk; obtain ⟨a', hA', hO', hDt'⟩ := (hClean k hek).1 a hA hO0 hM0
          have hek' := acct_eq_data_fields (progId := df.percProgId) hO' hDt'
          by_cases hLP : isLivePflAcct df.percProgId a ∧ acctPflDex a = df.dexKey
          · unfold legMktPosPnl; rw [hA, hA']; dsimp only
            rw [isLiveDexPflBool_eq_true_iff.mpr hLP, isLiveDexPflBool_eq_true_iff.mpr ⟨hek'.livePfl.mpr hLP.1, hek'.pflDex.symm ▸ hLP.2⟩]
            rw [hek'.legAct i, hek'.legMkt i, hek'.legPnl i]; exact Nat.le_refl _
          · have b0 : isLiveDexPflBool df a = false := Bool.eq_false_iff.mpr fun h => hLP (isLiveDexPflBool_eq_true_iff.mp h)
            have b1 : isLiveDexPflBool df a' = false := Bool.eq_false_iff.mpr fun h =>
              let hp := isLiveDexPflBool_eq_true_iff.mp h; hLP ⟨hek'.livePfl.mp hp.1, hek'.pflDex ▸ hp.2⟩
            unfold legMktPosPnl; rw [hA, hA']; simp [b0, b1]
      exact Nat.le_trans hL (by rw [← he.tp]; exact hPnl mk m hM (he.liveMkt.mpr hLM') (he.mktDex.symm ▸ hDM'))⟩

theorem op5_dispatch_pres
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c)
    {sPost : SvmState} (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    (hRun : Program.handleInitPortfolio ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ∃ pflKeys', (∀ k ∈ pflKeys, k ∈ pflKeys') ∧ ChainDexLifecycleInv df pflKeys' (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  unfold Program.handleInitPortfolio at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨⟨dex, pfl, owner, ixSl, progId⟩, _, hP, hRun⟩
  obtain ⟨rfl, hLen3, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2⟩ := hv.parseStrict3_ok hP
  have hMLen : 3 ≤ metas.length := by rw [← txAccSpecs_length c metas signers]; exact hLen3
  obtain ⟨h0, h1, h2⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length := ⟨by omega, by omega, by omega⟩
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hRun with ⟨_, _, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hChk0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkFreshAccount _ _ _) hRun with ⟨_, hChk1, hRun⟩
  obtain ⟨dPre, hdPre, hdOwn, hdSz, hdMag, _, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hChk0
  obtain ⟨hWrt1, pPre, hpPre, hpOwn, hpSz, hpMag⟩ := slot_checked_fresh4 hB h1 hnd1 (by decide) hChk1
  let k0 := (metas[0]'h0).key; let k1 := (metas[1]'h1).key
  let p0 := accPtr ACC_MEM_LO specs 0; let p1 := accPtr ACC_MEM_LO specs 1; let p2 := accPtr ACC_MEM_LO specs 2
  let fData := AccountView.dataPtr p1
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hOr1 : c.acctOrEmpty k1 = pPre := by unfold Chain.acctOrEmpty; rw [hpPre]
  have hOrSz : (c.acctOrEmpty k1).data.size = 976 := by rw [hOr1, hpSz]; rfl
  have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hHi1 : p1.toNat + 88 + 976 + 10240 < 2 ^ 64 := by have := hI1.2.1; rw [hOrSz, hMaxP] at this; exact this
  have hPD1 : fData.toNat = p1.toNat + 88 := dataPtr_toNat_of_lt (a := p1) (by dsimp only [p1, specs] at hHi1 ⊢; omega)
  have hFNW : fData.toNat + 976 < 2 ^ 64 := by omega
  rcases (bind_ok_iff ..).mp hRun with ⟨_, s1, hs1, hRun⟩
  rcases (bind_ok_iff ..).mp hRun with ⟨_, s2, hs2, hRun⟩; rw [storeU32_ok_iff] at hs2
  rcases (bind_ok_iff ..).mp hRun with ⟨_, s3, hs3, hs4⟩
  have hZW := zeroWordsLoop_writesWithin fData 0 (PflOff.size >>> 3)
    (by rw [u64_add_0]; have : (PflOff.size >>> 3).toNat * 8 = 976 := (by decide); omega) (by decide) sPre () s1 hs1
  have hZBytes : ∀ x : UInt64, fData.toNat ≤ x.toNat → x.toNat < fData.toNat + 976 → s1.mem x = 0 := fun x hx1 hx2 => by
    have : (PflOff.size >>> 3).toNat = 122 := rfl
    exact zeroWordsLoop_zero_bytes_at 122 fData 0 sPre s1 (by decide) (by rw [u64_add_0]; omega) hs1 x (by rw [u64_add_0]; exact hx1) (by rw [u64_add_0]; omega)
  have hSP : StatePres (fun x => inSpanNat fData 4 x ∨ inSpanNat (fData + 24) 64 x) (storeU32 fData PflOff.magic MAGIC_PORTFOLIO >>= fun _ =>
      LeanSVM.pubkeyCopy (fData + PflOff.dex) (AccountView.keyPtr p0) >>= fun _ =>
      LeanSVM.pubkeyCopy (fData + PflOff.owner) (AccountView.keyPtr p2)) :=
    statePres_bind (statePres_weaken' (fun x hx => by
        left; unfold inSpan at hx; rw [ptr_add (b := fData) PflOff.magic 0 (by omega)] at hx; unfold inSpanNat; have : (4 : UInt64).toNat = 4 := rfl; omega)
        (statePres_storeU32 fData PflOff.magic MAGIC_PORTFOLIO (by rw [ptr_add (b := fData) PflOff.magic 0 (by omega)]; omega)))
      (statePres_bind (statePres_weaken' (fun x hx => by
          right; unfold inSpanNat at hx ⊢; rw [ptr_add (b := fData) PflOff.dex 24 (by omega)] at hx; rw [ptr_add (b := fData) 24 24 (by omega)]; omega)
          (statePres_pubkeyCopy _ _ (by rw [ptr_add (b := fData) PflOff.dex 24 (by omega)]; omega)))
        (statePres_weaken' (fun x hx => by
          right; unfold inSpanNat at hx ⊢; rw [ptr_add (b := fData) PflOff.owner 56 (by omega)] at hx; rw [ptr_add (b := fData) 24 24 (by omega)]; omega)
          (statePres_pubkeyCopy _ _ (by rw [ptr_add (b := fData) PflOff.owner 56 (by omega)]; omega))))
  have hSPOut := (hSP s1 sPost ((bind_ok_iff ..).mpr ⟨(), s2, (storeU32_ok_iff ..).mpr hs2, (bind_ok_iff ..).mpr ⟨(), s3, hs3, hs4⟩⟩)).2.2
  have hMemOut : ∀ x : UInt64, ¬ inSpanNat fData 976 x → sPost.mem x = sPre.mem x := fun x hx =>
    (hSPOut x fun hin => hx (by
      have h24p := ptr_add (b := fData) 24 24 (by omega)
      unfold inSpanNat at hin ⊢; rcases hin with h | h <;> (try rw [h24p] at h) <;> omega)).trans
      (hZW x (by rw [u64_add_0]; have : (PflOff.size >>> 3).toNat * 8 = 976 := (by decide); rw [this]; exact hx))
  have hMemDirty : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length), ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        (metas[i]'hi).key = k1 → ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = sPre.mem x := fun x _ hNo =>
    hMemOut x fun hin => hNo 1 h1 hnd1 rfl (by
      unfold inSlotFull inSpanNat; rw [hOrSz]; unfold inSpanNat at hin; dsimp only [fData, p1, specs] at hin hHi1 hPD1 ⊢; rw [hPD1] at hin; omega)
  have hHdr1 : ∀ x, inSlotOwnerDataLen p1 x → sPost.mem x = sPre.mem x := fun x hx =>
    hMemOut x fun hin => by
      have h40 := ptr_add (b := p1) 40 40 (by dsimp only [p1, specs] at hHi1 ⊢; omega); have h80 := ptr_add (b := p1) 80 80 (by dsimp only [p1, specs] at hHi1 ⊢; omega)
      unfold inSlotOwnerDataLen inSpanNat at hx; unfold inSpanNat at hin
      rcases hx with h | h <;> (first | rw [h40] at h | rw [h80] at h) <;> (dsimp only [fData, p1, specs] at hPD1 h hin; rw [hPD1] at hin; omega)
  obtain ⟨pPost, hpPost, hpPOwn, hpPSz, _, hpPByte, _, hpPU32, hpPU64, hpPPk⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId
    sPost k1 pPre hB hpPre 1 h1 rfl hnd1 hWrt1 (fun x hx => hHdr1 x (Or.inl hx)) (fun x hx => hHdr1 x (Or.inr hx))
  have hDisj01 : spansDisjoint (AccountView.keyPtr p0) 32 (fData + 0) 976 := by
    have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 h1 (by omega) hnd0 hnd1
    have hK0 := keyPtr_toNat_of_lt (a := p0) (by dsimp only [p0, specs]; have := hI0.2.1; omega)
    have hD0 := hI0.2.1; have hD1 := hI1.2.1
    unfold spansDisjoint; rw [u64_add_0]; have : (32 : UInt64).toNat = 32 := rfl; have : (976 : UInt64).toNat = 976 := rfl
    rcases hD with hL | hR
    · left; dsimp only [fData, p0, p1, specs] at hK0 hD0 hL hPD1 ⊢; rw [hPD1]; omega
    · right; dsimp only [fData, p0, p1, specs] at hK0 hD1 hR hPD1 ⊢; rw [hPD1]; omega
  have hMag' : acctMagic pPost = MAGIC_PORTFOLIO := by
    have h32 : sPost.readU32 (fData + 0) = MAGIC_PORTFOLIO := by
      have hW0 : (fData + 0).toNat + 4 ≤ 2 ^ 64 := by rw [u64_add_0]; omega
      have hEq1 : sPost.readU32 (fData + 0) = s2.readU32 (fData + 0) :=
        readU32_eq_of_memEqRange hW0 fun x hx => by
          have hS23 := (statePres_bind (R := inSpanNat (fData + 24) 64)
            (statePres_weaken' (fun x' hx' => by
              dsimp only [inSpanNat] at hx' ⊢; rw [ptr_add (b := fData) PflOff.dex 24 (by omega)] at hx'; rw [ptr_add (b := fData) 24 24 (by omega)]; omega)
              (statePres_pubkeyCopy _ _ (by rw [ptr_add (b := fData) PflOff.dex 24 (by omega)]; omega)))
            (statePres_weaken' (fun x' hx' => by
              dsimp only [inSpanNat] at hx' ⊢; rw [ptr_add (b := fData) PflOff.owner 56 (by omega)] at hx'; rw [ptr_add (b := fData) 24 24 (by omega)]; omega)
              (statePres_pubkeyCopy _ _ (by rw [ptr_add (b := fData) PflOff.owner 56 (by omega)]; omega))) s2 sPost
              ((bind_ok_iff ..).mpr ⟨(), s3, hs3, hs4⟩)).2.2
          exact hS23 x fun h => by
            dsimp only [inSpanNat] at h; unfold inSpan at hx; rw [u64_add_0] at hx
            have h24 : (fData + 24).toNat = fData.toNat + 24 := ptr_add (b := fData) 24 24 (by omega)
            rw [h24] at h; have : (4 : UInt64).toNat = 4 := rfl; omega
      rw [hEq1, hs2]; exact readU32_writeU32_same _ _ _
    unfold acctMagic
    have h0u : byteArrayReadU32 pPost.data 0 = sPost.readU32 (fData + 0) := by simpa [fData, p1, specs] using hpPU32 0 (by rw [hpSz]; decide)
    rw [h0u, h32]
  have hDx' : acctPflDex pPost = k0 := by
    have h4NW : (fData + PflOff.dex).toNat + 32 ≤ 2 ^ 64 := by rw [ptr_add (b := fData) PflOff.dex 24 (by omega)]; omega
    have hEq4 : readPubkey sPost (fData + PflOff.dex) = readPubkey s3 (fData + PflOff.dex) :=
      readPubkey_eq_of_memEqRange h4NW fun x hx =>
        WritesWithin.pubkeyCopy (fData + PflOff.owner) (AccountView.keyPtr p2) (by rw [ptr_add (b := fData) PflOff.owner 56 (by omega)]; omega) s3 () sPost hs4 x fun hin => by
          have h24 : (fData + PflOff.dex).toNat = fData.toNat + 24 := ptr_add (b := fData) PflOff.dex 24 (by omega)
          have h56 : (fData + PflOff.owner).toNat = fData.toNat + 56 := ptr_add (b := fData) PflOff.owner 56 (by omega)
          dsimp only [inSpan, inSpanNat] at hx hin; rw [h24] at hx; rw [h56] at hin; have : (32 : UInt64).toNat = 32 := rfl; omega
    have h24 : (fData + PflOff.dex).toNat = fData.toNat + 24 := ptr_add (b := fData) PflOff.dex 24 (by omega)
    have hK0NW : (AccountView.keyPtr p0).toNat + 32 ≤ 2 ^ 64 := by
      dsimp only [p0, specs]; rw [keyPtr_toNat_of_lt (by have := hI0.2.1; omega)]; have := hI0.2.1; omega
    have hD0S : spansDisjoint (fData + PflOff.dex) 32 (AccountView.keyPtr p0) 32 := by
      unfold spansDisjoint; rw [h24]; unfold spansDisjoint at hDisj01; rw [u64_add_0] at hDisj01
      have : (32 : UInt64).toNat = 32 := rfl; have : (976 : UInt64).toNat = 976 := rfl; omega
    have hs3Eq := (pubkeyCopy_ok_iff (fData + PflOff.dex) (AccountView.keyPtr p0) s2 s3 hD0S h4NW hK0NW).mp hs3
    have hK0S2 : readPubkey s2 (AccountView.keyPtr p0) = readPubkey sPre (AccountView.keyPtr p0) :=
      readPubkey_eq_of_memEqRange hK0NW fun x hx => by
        have hNotF : ¬ inSpanNat fData 976 x := fun hf => by
          unfold spansDisjoint at hDisj01; rw [u64_add_0] at hDisj01; dsimp only [inSpan, inSpanNat] at hx hf
          have : (32 : UInt64).toNat = 32 := rfl; have : (976 : UInt64).toNat = 976 := rfl; omega
        have h0NW : (fData + PflOff.magic).toNat + 4 ≤ 2 ^ 64 := by rw [ptr_add (b := fData) PflOff.magic 0 (by omega)]; omega
        have hNotM : ¬ inSpan (fData + PflOff.magic) 4 x := fun hin => hNotF (by
          unfold inSpan at hin; rw [ptr_add (b := fData) PflOff.magic 0 (by omega)] at hin; unfold inSpanNat; have : (4 : UInt64).toNat = 4 := rfl; omega)
        rw [hs2, mem_writeU32_outside _ _ x _ h0NW hNotM]
        exact hZW x (by rw [u64_add_0]; have : (PflOff.size >>> 3).toNat * 8 = 976 := (by decide); rw [this]; exact hNotF)
    unfold acctPflDex
    have hpk : byteArrayReadPubkey pPost.data PflOff.dex.toNat = readPubkey sPost (fData + PflOff.dex) := by
      simpa [fData, p1, specs] using hpPPk PflOff.dex.toNat (by rw [hpSz]; decide)
    rw [hpk, hEq4, hs3Eq, readPubkey_writePubkey_same s2 (fData + PflOff.dex) _ h4NW, hK0S2]; exact hI0.2.2.2.1
  have hPostZero : ∀ x : UInt64, ((fData.toNat + 4 ≤ x.toNat ∧ x.toNat < fData.toNat + 24) ∨ (fData.toNat + 88 ≤ x.toNat ∧ x.toNat < fData.toNat + 976)) → sPost.mem x = 0 := fun x hx => by
    rw [hSPOut x fun h => by
      have h24p := ptr_add (b := fData) 24 24 (by omega)
      unfold inSpanNat at h; rcases h with h | h
      · rcases hx with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
      · rw [h24p] at h; rcases hx with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega]
    exact hZBytes x (by rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega) (by rcases hx with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega)
  have hZ64 : ∀ {o : Nat}, ((4 ≤ o ∧ o + 8 ≤ 24) ∨ (88 ≤ o ∧ o + 8 ≤ 976)) → byteArrayReadU64 pPost.data o = 0 := fun {o} ho => by
    have hLt9 : o + 8 ≤ 976 := by rcases ho with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have he : byteArrayReadU64 pPost.data o = sPost.readU64 (fData + UInt64.ofNat o) := by
      simpa [fData, p1, specs] using hpPU64 o (by rw [hpSz]; exact hLt9)
    rw [he]
    have hO : (fData + UInt64.ofNat o).toNat = fData.toNat + o := u64_add_ofNat_toNat_noWrap (by omega)
    exact readU64_eq_zero_of_all_zero (by rw [hO]; omega) fun x hx => by
      unfold inSpan at hx; rw [hO] at hx; have : (8 : UInt64).toNat = 8 := rfl
      rcases ho with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hPostZero x (Or.inl ⟨by omega, by omega⟩)
      · exact hPostZero x (Or.inr ⟨by omega, by omega⟩)
  by_cases hDx : k0 = df.dexKey
  · refine ⟨k1 :: pflKeys, fun _ h => List.mem_cons_of_mem _ h, ?_⟩
    have ⟨hC1, hC2⟩ := dirty_mem_clean_data hB (fun k => k = k1) hMemDirty
    have hClean : ∀ k a, k ≠ k1 → (c.accts k = some a → a.owner = df.percProgId → acctMagic a ≠ 0 → (commitTx c metas signers sPost).accts k = some a) ∧
        ((commitTx c metas signers sPost).accts k = some a → a.owner = df.percProgId → (acctMagic a = MAGIC_MARKET ∨ acctMagic a = MAGIC_PORTFOLIO ∨ k = df.dexKey) → c.accts k = some a) := fun k a hne => by
      refine ⟨fun hA _ _ => hC1 k a hne hA, fun hP _ hMg => ?_⟩
      cases hPre : c.accts k with
      | some a0 => rw [hC1 k a0 hne hPre] at hP; cases hP; rfl
      | none =>
        have hSz0 := hC2 k a hne hPre hP
        rcases hMg with h | h | rfl
        · exact absurd h (by unfold acctMagic; simp [byteArrayReadU32, byteArrayRead, hSz0]; decide)
        · exact absurd h (by unfold acctMagic; simp [byteArrayReadU32, byteArrayRead, hSz0]; decide)
        · obtain ⟨d0, hD0, _, _⟩ := hInv.2.2.2.1; rw [hD0] at hPre; cases hPre
    have hNotLive0 : ∀ a, c.accts k1 = some a → a.owner = df.percProgId → acctMagic a = 0 := fun a hA _ => by rw [hpPre] at hA; cases hA; exact hpMag
    have hP1F : acctPflCapital pPost = 0 ∧ acctPflTotalLockedMm pPost = 0 ∧
        ∀ j < MAX_LEGS.toNat, acctLegActive pPost j = 0 ∧ acctLegSide pPost j = SIDE_FLAT ∧
          acctLegRawBasis pPost j = 0 ∧ acctLegPosPnl pPost j = 0 ∧ acctLegLockedMm pPost j = 0 := by
      have hHdr : PflOff.headerSize.toNat = 144 := rfl; have hStr : PflOff.legStride.toNat = 104 := rfl
      have hActO : LegOff.active.toNat = 0 := rfl; have hSdO : LegOff.side.toNat = 1 := rfl
      have hZ8 : ∀ off : Nat, 88 ≤ off → off < 976 → byteArrayRead pPost.data off = 0 := fun off ho1 ho2 => by
        have hbt : byteArrayRead pPost.data off = sPost.mem (fData + UInt64.ofNat off) := by
          simpa [fData, p1, specs] using hpPByte off (by rw [hpSz]; exact ho2)
        rw [hbt]
        have hO : (fData + UInt64.ofNat off).toNat = fData.toNat + off := u64_add_ofNat_toNat_noWrap (by omega)
        exact hPostZero _ (Or.inr (by rw [hO]; exact ⟨Nat.add_le_add_left ho1 _, Nat.add_lt_add_left ho2 _⟩))
      have hMax8 : MAX_LEGS.toNat = 8 := rfl
      refine ⟨hZ64 (o := PflOff.capital.toNat) (Or.inr (by decide)), hZ64 (o := PflOff.totalLockedMm.toNat) (Or.inl (by decide)), fun j hj => by
        have hLO : legOffNat j = 144 + j * 104 := by unfold legOffNat; rw [hHdr, hStr]
        exact ⟨by unfold acctLegActive; rw [hLO, hActO]; exact hZ8 _ (by omega) (by omega),
         by unfold acctLegSide; rw [hLO, hSdO]; exact hZ8 _ (by omega) (by omega),
         by unfold acctLegRawBasis; rw [hLO]; have : LegOff.rawBasis.toNat = 48 := rfl; rw [this]; exact hZ64 (Or.inr (by omega)),
         by unfold acctLegPosPnl; rw [hLO]; have : LegOff.posPnl.toNat = 64 := rfl; rw [this]; exact hZ64 (Or.inr (by omega)),
         by unfold acctLegLockedMm; rw [hLO]; have : LegOff.lockedMm.toNat = 96 := rfl; rw [this]; exact hZ64 (Or.inr (by omega))⟩⟩
    exact op5_initPortfolio_pres hInv hGlob' hNotLive0 hpPost ⟨hpPOwn.trans hpOwn, hpPSz.trans hpSz, hMag'⟩ (hDx'.trans hDx) hP1F hClean
  · refine ⟨pflKeys, fun _ h => h, ?_⟩
    have hEqData := dataEq_of_lamDirty_mem (df := df) hB (fun x => x = k1) (fun _ => False) (fun x hx hDir _ => hMemDirty x hx hDir)
    have hpPre' : c.accts k1 = some pPre := hpPre
    have hNe1D : k1 ≠ df.dexKey := fun e => by obtain ⟨d0, hD0, hLD0, _⟩ := hInv.2.2.2.1; rw [← e] at hD0; rw [hpPre'] at hD0; cases hD0; exact absurd hpMag (by rw [hLD0.2.2]; decide)
    refine dexLifecycleInv_of_df_data_eq hInv hGlob' ?_ ?_ ?_
    · intro k a hA hC
      by_cases hk : k = k1
      · exfalso; rw [hk, hpPre'] at hA; cases hA
        rcases hC with ⟨hL, _⟩ | ⟨hL, _⟩ | hCl | hkD
        · exact absurd hpMag (by rw [hL.2.2]; decide)
        · exact absurd hpMag (by rw [hL.2.2]; decide)
        · exact absurd hpMag (by rw [hCl.2.2]; decide)
        · exact hNe1D (hk.symm.trans hkD)
      · exact hEqData.1 k a hk hA
    · intro k a hA hO hM
      by_cases hk : k = k1
      · exfalso; rw [hk, hpPre'] at hA; cases hA; exact hM hpMag
      · obtain ⟨a', hA', hO', hDt'⟩ := hEqData.1 k a hk hA
        have he := acct_eq_data_fields (progId := df.percProgId) hO' hDt'
        exact ⟨a', hA', hO'.trans hO, he.magic.symm ▸ hM,
          fun hf => Bool.eq_false_iff.mpr fun ht => Bool.eq_false_iff.mp hf (let hp := isLiveDexMktBool_eq_true_iff.mp ht; isLiveDexMktBool_eq_true_iff.mpr ⟨he.liveMkt.mp hp.1, he.mktDex ▸ hp.2⟩),
          fun hf => Bool.eq_false_iff.mpr fun ht => Bool.eq_false_iff.mp hf (let hp := isLiveDexPflBool_eq_true_iff.mp ht; isLiveDexPflBool_eq_true_iff.mpr ⟨he.livePfl.mp hp.1, he.pflDex ▸ hp.2⟩)⟩
    · intro k a' hA' hC'
      by_cases hk : k = k1
      · exfalso; rw [hk, hpPost] at hA'; cases hA'
        rcases hC' with ⟨hL, _⟩ | ⟨_, hD⟩ | hkD
        · exact absurd hMag' (by rw [hL.2.2]; decide)
        · exact hDx (hDx'.symm.trans hD)
        · exact hNe1D (hk.symm.trans hkD)
      · cases hPre : c.accts k with
        | some a => obtain ⟨a2, hA2, hO2, hD2⟩ := hEqData.1 k a hk hPre; rw [hA2] at hA'; cases hA'; exact ⟨a, rfl, hO2.symm, hD2.symm⟩
        | none =>
          have hSz0 := hEqData.2 k a' hk hPre hA'; obtain ⟨d0, hD0, _, _⟩ := hInv.2.2.2.1
          rcases hC' with ⟨hL, _⟩ | ⟨hL, _⟩ | rfl
          · exact absurd hL.2.1 (by rw [hSz0]; decide)
          · exact absurd hL.2.1 (by rw [hSz0]; decide)
          · rw [hD0] at hPre; cases hPre

theorem op19_dispatch_pres
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c)
    {sPost : SvmState} (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    (hRun : Program.handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainDexLifecycleInv df pflKeys (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  have hSideCoh' := ProofC_WindDownLiveness.chainAllMktsSideRawSumInv_preserved_by_op19_closeAccount hB hInv.2.1 hInv.2.2.1
    (hCpi := defaultCpiHandler) (by rw [serializeTxWithCpi_default]; exact hRun)
  unfold Program.handleCloseAccount at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨⟨acc, auth, destRaw, ixSl, progId⟩, _, hP, hRun⟩
  obtain ⟨rfl, hLen3, rfl, rfl, rfl, rfl, rfl⟩ := hv.parse3_ok hP
  have hMLen : 3 ≤ metas.length := by rw [← txAccSpecs_length c metas signers]; exact hLen3
  obtain ⟨h0, h1, h2⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length := ⟨by omega, by omega, by omega⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun with ⟨_, hND0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun with ⟨_, hND1, hRun⟩
  have hnd0 := nonDup_of_marker_on_validInput hv (by rw [txAccSpecs_length]; exact h0) ((prog_requireNonDup_ok_iff ..).mp hND0).1
  have hnd1 := nonDup_of_marker_on_validInput hv (by rw [txAccSpecs_length]; exact h1) ((prog_requireNonDup_ok_iff ..).mp hND1).1
  rcases (bind_ok_iff ..).mp hRun with ⟨dest, sRes, hRes, hRun⟩
  obtain ⟨rfl, destIdx, hDestLtM, hDestOpt, hDestEq, hndD, _⟩ := resolveDup_txAccSpecs_ok hB rfl (by exact h2) (by exact h1) hRes
  subst hDestEq
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hRun with ⟨_, _, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hWDest, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hRun with ⟨_, _, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, hOwn0, hRun⟩
  rcases bind_pureM_ok (PureM.dataLen _) hRun with ⟨dlen, hDLen, hRun⟩
  have hRun := bind_loadU32_ok hRun
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hW0).1
  let k0 := (metas[0]'h0).key; let kDest := (metas[destIdx]'hDestLtM).key
  let p0 := accPtr ACC_MEM_LO specs 0; let data := AccountView.dataPtr p0; let pDest := accPtr ACC_MEM_LO specs destIdx
  dsimp only [sPre, data, p0, specs] at hRun
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hID := serializeTx_slot_info c metas signers ix df.percProgId hB hDestLtM hndD
  have hOrSzLT : (c.acctOrEmpty k0).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := hB.2.1 (metas[0]'h0) (List.getElem_mem h0)
  have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPD0 : data.toNat = p0.toNat + 88 := dataPtr_toNat_of_lt (a := p0) (by have := hI0.2.1; dsimp only [p0, specs] at *; omega)
  have hOwnEq0 : (c.acctOrEmpty k0).owner = df.percProgId :=
    hI0.2.2.2.2.1.symm.trans (((prog_requireKeyEq_ok_iff ..).mp hOwn0).1.trans (serializeTx_progId_eq c metas signers ix df.percProgId hB))
  have hDL : dlen.toNat = (c.acctOrEmpty k0).data.size := by
    unfold AccountView.dataLen at hDLen; rw [rawLoadU64_ok_iff] at hDLen
    have h80 := hI0.2.2.2.2.2.2.1; have hC := congrArg UInt64.toNat (hDLen.1.trans h80)
    have hLt : (c.acctOrEmpty k0).data.size < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ ABI.accStrideRoundAdd.toNat) hOrSzLT
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at hC
  have hMax8 : MAX_LEGS.toNat = 8 := rfl
  have hFlatPure : ∀ n : Nat, ∀ (i : UInt64) (s s' : SvmState), i.toNat + n = 8 →
      Program.checkAllLegsFlatLoop data i s = .ok () s' → s' = s := by
    intro n; induction n with
    | zero =>
      intro i s s' hi hOk; unfold Program.checkAllLegsFlatLoop at hOk
      split at hOk
      · rw [pure_ok_iff] at hOk; exact hOk.2
      · next hN => exact absurd (UInt64.le_iff_toNat_le.mpr (by rw [hMax8]; omega)) hN
    | succ k ih =>
      intro i s s' hi hOk; unfold Program.checkAllLegsFlatLoop at hOk
      split at hOk
      · next hY => have := UInt64.le_iff_toNat_le.mp hY; omega
      · have hOk := bind_loadU8_ok hOk
        have hOk := bind_loadU8_ok hOk
        have ⟨_, hOk⟩ := bind_require_ok hOk
        exact ih (i + 1) s s' (by have : (1 : UInt64).toNat = 1 := rfl; rw [u64_add_toNat_noWrap (by omega), this]; omega) hOk
  have ⟨cw, hCwSz, hPreSome, hMagCase, hRaw0, hTail⟩ : ∃ cw : UInt64,
      ((c.acctOrEmpty k0).data.size = 976 ∧ cw = PflOff.size >>> 3 ∨ (c.acctOrEmpty k0).data.size = 464 ∧ cw = MktOff.size >>> 3) ∧
      (∃ a0, c.accts k0 = some a0 ∧ a0.owner = df.percProgId) ∧
      (acctMagic (c.acctOrEmpty k0) = MAGIC_PORTFOLIO ∨ acctMagic (c.acctOrEmpty k0) = MAGIC_MARKET) ∧
      (isLiveMktAcct df.percProgId (c.acctOrEmpty k0) → acctMktRawBasisLong (c.acctOrEmpty k0) = 0 ∧ acctMktRawBasisShort (c.acctOrEmpty k0) = 0) ∧
      (do Program.zeroWordsLoop data 0 cw; storeU32 data 0 MAGIC_CLOSED
          let accLam ← AccountView.lamports p0; let destLam ← AccountView.lamports pDest
          AccountView.setLamports pDest (← checkedAdd64 destLam accLam); AccountView.setLamports p0 0) sPre = .ok () sPost := by
    by_cases hP : sPre.readU32 (data + 0) = MAGIC_PORTFOLIO
    · have hPt : ((serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) == MAGIC_PORTFOLIO) = true :=
        beq_iff_eq.mpr hP
      simp only [hPt, ↓reduceIte] at hRun
      have ⟨hLenP, hBr⟩ := bind_require_ok hRun
      have h976 : (c.acctOrEmpty k0).data.size = 976 := by rw [← hDL, beq_iff_eq.mp hLenP]; decide
      have ha0 : ∃ a0, c.accts k0 = some a0 ∧ a0.owner = df.percProgId := by
        cases hG : c.accts k0 with
        | none => exfalso; have hZ : (c.acctOrEmpty k0).data.size = 0 := by unfold Chain.acctOrEmpty; rw [hG]; rfl
                  omega
        | some a0 => exact ⟨a0, rfl, by unfold Chain.acctOrEmpty at hOwnEq0; rw [hG] at hOwnEq0; exact hOwnEq0⟩
      rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hBr with ⟨_, _, hBr⟩
      have hBr := bind_loadU64_ok hBr; have hBr := bind_loadU64_ok hBr; have hBr := bind_loadU64_ok hBr; have hBr := bind_loadU64_ok hBr
      have ⟨_, hBr⟩ := bind_require_ok hBr
      rcases (bind_ok_iff ..).mp hBr with ⟨_, sa, hFl, hPure⟩
      have hsa := hFlatPure 8 0 sPre sa rfl hFl; subst sa
      rcases (bind_ok_iff ..).mp hPure with ⟨cw, sc, hCw, hTail⟩; rw [pure_ok_iff] at hCw; rcases hCw with ⟨rfl, rfl⟩
      have hMagP : acctMagic (c.acctOrEmpty k0) = MAGIC_PORTFOLIO := by
        have he := serializeTx_slot_readU32 c metas signers ix df.percProgId hB h0 hnd0 (off := 0) (by rw [h976]; decide)
        unfold acctMagic; rw [← he]; exact hP
      exact ⟨PflOff.size >>> 3, Or.inl ⟨h976, rfl⟩, ha0, Or.inl hMagP, fun hL => absurd (hMagP.symm.trans hL.2.2) (by decide), hTail⟩
    · have hPf : ((serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) == MAGIC_PORTFOLIO) = false :=
        beq_eq_false_iff_ne.mpr hP
      simp only [hPf, Bool.false_eq_true, ↓reduceIte] at hRun
      by_cases hM : sPre.readU32 (data + 0) = MAGIC_MARKET
      · have hMt : ((serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) == MAGIC_MARKET) = true :=
          beq_iff_eq.mpr hM
        simp only [hMt, ↓reduceIte] at hRun
        have ⟨hLenM, hBr⟩ := bind_require_ok hRun
        have h464 : (c.acctOrEmpty k0).data.size = 464 := by rw [← hDL, beq_iff_eq.mp hLenM]; decide
        have ha0 : ∃ a0, c.accts k0 = some a0 ∧ a0.owner = df.percProgId := by
          cases hG : c.accts k0 with
          | none => exfalso; have hZ : (c.acctOrEmpty k0).data.size = 0 := by unfold Chain.acctOrEmpty; rw [hG]; rfl
                    omega
          | some a0 => exact ⟨a0, rfl, by unfold Chain.acctOrEmpty at hOwnEq0; rw [hG] at hOwnEq0; exact hOwnEq0⟩
        have hBr := bind_loadU8_ok hBr; have ⟨_, hBr⟩ := bind_require_ok hBr
        have hBr := bind_loadU64_ok hBr; have hBr := bind_loadU64_ok hBr; have hBr := bind_loadU64_ok hBr; have hBr := bind_loadU64_ok hBr
        have hBr := bind_loadU64_ok hBr; have hBr := bind_loadU64_ok hBr; have hBr := bind_loadU64_ok hBr; have hBr := bind_loadU64_ok hBr
        have hBr := bind_loadU64_ok hBr; have hBr := bind_loadU64_ok hBr; have hBr := bind_loadU64_ok hBr
        have ⟨hAllZ, hBr⟩ := bind_require_ok hBr
        rcases (bind_ok_iff ..).mp hBr with ⟨cw, sc, hCw, hTail⟩; rw [pure_ok_iff] at hCw; rcases hCw with ⟨rfl, rfl⟩
        have hMagM : acctMagic (c.acctOrEmpty k0) = MAGIC_MARKET := by
          have he := serializeTx_slot_readU32 c metas signers ix df.percProgId hB h0 hnd0 (off := 0) (by rw [h464]; decide)
          unfold acctMagic; rw [← he]; exact hM
        simp only [Bool.and_eq_true, beq_iff_eq] at hAllZ
        have hRB : acctMktRawBasisLong (c.acctOrEmpty k0) = 0 ∧ acctMktRawBasisShort (c.acctOrEmpty k0) = 0 := by
          have hl := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 (off := MktOff.rawBasisLong.toNat) (by rw [h464]; decide)
          have hs := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 (off := MktOff.rawBasisShort.toNat) (by rw [h464]; decide)
          rw [UInt64.ofNat_toNat] at hl hs
          exact ⟨by unfold acctMktRawBasisLong; rw [← hl]; exact hAllZ.1.1.1.1.1.1.1.1.2,
                 by unfold acctMktRawBasisShort; rw [← hs]; exact hAllZ.1.1.1.1.1.1.1.2⟩
        exact ⟨MktOff.size >>> 3, Or.inr ⟨h464, rfl⟩, ha0, Or.inr hMagM, fun _ => hRB, hTail⟩
      · have hMf : ((serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) == MAGIC_MARKET) = false :=
          beq_eq_false_iff_ne.mpr hM
        simp only [hMf, Bool.false_eq_true, ↓reduceIte] at hRun; unfold SolanaM.fail at hRun; cases hRun
  obtain ⟨a0, ha0, ha0Own⟩ := hPreSome
  have hOr0 : c.acctOrEmpty k0 = a0 := by unfold Chain.acctOrEmpty; rw [ha0]
  rw [hOr0] at hCwSz hMagCase hRaw0
  have hSzGe4 : 4 ≤ a0.data.size := by rcases hCwSz with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hCw8 : cw.toNat * 8 = a0.data.size := by rcases hCwSz with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> rw [h1', h2'] <;> decide
  have hHi0 : p0.toNat + 88 + a0.data.size + 10240 < 2 ^ 64 := by have := hI0.2.1; rw [hOr0, hMaxP] at this; exact this
  have hDNW : data.toNat + a0.data.size < 2 ^ 64 := by rw [hPD0]; omega
  rcases (bind_ok_iff ..).mp hTail with ⟨_, sZ, hZ, hTail⟩
  rcases (bind_ok_iff ..).mp hTail with ⟨_, sCl, hCl, hTail⟩; rw [storeU32_ok_iff] at hCl; subst sCl
  rcases (bind_ok_iff ..).mp hTail with ⟨accLam, _, hL1, hTail⟩
  unfold AccountView.lamports at hL1; rcases (rawLoadU64_ok_iff ..).mp hL1 with ⟨rfl, rfl⟩
  rcases (bind_ok_iff ..).mp hTail with ⟨destLam, _, hL2, hTail⟩
  unfold AccountView.lamports at hL2; rcases (rawLoadU64_ok_iff ..).mp hL2 with ⟨rfl, rfl⟩
  rcases (bind_ok_iff ..).mp hTail with ⟨_, _, hAdd, hTail⟩
  rcases (checkedAdd64_ok_iff ..).mp hAdd with ⟨_, rfl, _, rfl⟩
  rcases (bind_ok_iff ..).mp hTail with ⟨_, sDL, hDLSet, hALSet⟩
  unfold AccountView.setLamports at hDLSet hALSet; rw [rawStoreU64_ok_iff] at hDLSet hALSet
  have hZOut := zeroWordsLoop_writesWithin data 0 cw (by rw [u64_add_0, hCw8]; omega)
    (by have : (0 : UInt64).toNat = 0 := rfl; rw [this, Nat.zero_add, hCw8]
        have hS0 : a0.data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by rw [← hOr0]; exact hOrSzLT
        exact Nat.lt_of_le_of_lt (Nat.le_add_right _ ABI.accStrideRoundAdd.toNat) hS0) sPre () sZ hZ
  have hClNW : (data + 0).toNat + 4 ≤ 2 ^ 64 := by rw [u64_add_0]; omega
  have hLam0NW : (p0 + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := by rw [ptr_add (b := p0) ABI.accLamportsOffset 72 (by omega)]; omega
  have hPDestHi : pDest.toNat + 88 + (c.acctOrEmpty kDest).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hID.2.1
  have hLamDNW : (pDest + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := by rw [ptr_add (b := pDest) ABI.accLamportsOffset 72 (by omega)]; omega
  have hMemOut : ∀ x : UInt64, ¬ inSpanNat data a0.data.size x → ¬ inSpan (p0 + ABI.accLamportsOffset) 8 x →
      ¬ inSpan (pDest + ABI.accLamportsOffset) 8 x → sPost.mem x = sPre.mem x := fun x hND hN0 hNDest => by
    rw [hALSet, mem_writeU64_outside_span _ _ x _ hLam0NW hN0, hDLSet, mem_writeU64_outside_span _ _ x _ hLamDNW hNDest,
        mem_writeU32_outside _ _ x _ hClNW fun hin => hND (by unfold inSpan at hin; rw [u64_add_0] at hin; unfold inSpanNat; have : (4 : UInt64).toNat = 4 := rfl; omega),
        hZOut x (by rw [u64_add_0, hCw8]; exact hND)]
  have hHdr0 : ∀ x, inSlotOwnerDataLen p0 x → sPost.mem x = sPre.mem x := fun x hx => by
    have h40 := ptr_add (b := p0) 40 40 (by omega); have h80 := ptr_add (b := p0) 80 80 (by omega); have h72 := ptr_add (b := p0) ABI.accLamportsOffset 72 (by omega)
    have hND : ¬ inSpanNat data a0.data.size x := by
      dsimp only [inSlotOwnerDataLen, inSpanNat] at hx ⊢; rcases hx with h | h <;> (first | rw [h40] at h | rw [h80] at h) <;> rw [hPD0] <;> omega
    have hN0 : ¬ inSpan (p0 + ABI.accLamportsOffset) 8 x := by
      unfold inSpan; rw [h72]; dsimp only [inSlotOwnerDataLen, inSpanNat] at hx; have : (8 : UInt64).toNat = 8 := rfl
      rcases hx with h | h <;> (first | rw [h40] at h | rw [h80] at h) <;> omega
    have hNDest : ¬ inSpan (pDest + ABI.accLamportsOffset) 8 x := by
      have hIn0 : inSlotFull p0 a0.data.size x := by
        dsimp only [inSlotOwnerDataLen, inSpanNat] at hx; dsimp only [inSlotFull, inSpanNat]
        rcases hx with h | h <;> (first | rw [h40] at h | rw [h80] at h) <;> omega
      by_cases he : 0 = destIdx
      · subst he; exact hN0
      · exact fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 hDestLtM he hnd0 hndD
          (slot_lamports_in_full (progId := df.percProgId) hB hDestLtM hndD x hin) (by rw [hOr0]; exact hIn0)
    exact hMemOut x hND hN0 hNDest
  obtain ⟨a0', ha0', ha0'Own, ha0'Sz, _, _, _, ha0'U32, _, _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId
    sPost k0 a0 hB ha0 0 h0 rfl hnd0 hWrt0 (fun x hx => hHdr0 x (Or.inl hx)) (fun x hx => hHdr0 x (Or.inr hx))
  have hClosed' : isClosedAcct df.percProgId a0' := by
    refine ⟨ha0'Own.trans ha0Own, by rw [ha0'Sz]; exact hSzGe4, ?_⟩
    have h32 : sPost.readU32 (data + 0) = MAGIC_CLOSED := by
      have hDisj0D : ∀ x, inSpan (data + 0) 4 x → ¬ inSpan (p0 + ABI.accLamportsOffset) 8 x ∧ ¬ inSpan (pDest + ABI.accLamportsOffset) 8 x := fun x hx => by
        have hIn0 : inSlotFull p0 a0.data.size x := by
          unfold inSpan at hx; rw [u64_add_0, hPD0] at hx; unfold inSlotFull inSpanNat; have : (4 : UInt64).toNat = 4 := rfl; omega
        refine ⟨fun hin => ?_, fun hin => ?_⟩
        · have h72 := ptr_add (b := p0) ABI.accLamportsOffset 72 (by omega)
          unfold inSpan at hx hin; rw [u64_add_0, hPD0] at hx; rw [h72] at hin; have : (4 : UInt64).toNat = 4 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
        · by_cases he : 0 = destIdx
          · subst he; have h72 := ptr_add (b := p0) ABI.accLamportsOffset 72 (by omega)
            unfold inSpan at hx hin; rw [u64_add_0, hPD0] at hx; rw [h72] at hin; have : (4 : UInt64).toNat = 4 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
          · exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 hDestLtM he hnd0 hndD
              (slot_lamports_in_full (progId := df.percProgId) hB hDestLtM hndD x hin) (by rw [hOr0]; exact hIn0)
      have hEqCl : sPost.readU32 (data + 0) = (sZ.writeU32 (data + 0) MAGIC_CLOSED).readU32 (data + 0) := by
        refine readU32_eq_of_memEqRange hClNW fun x hx => ?_
        rw [hALSet, mem_writeU64_outside_span _ _ x _ hLam0NW (hDisj0D x hx).1, hDLSet, mem_writeU64_outside_span _ _ x _ hLamDNW (hDisj0D x hx).2]
      rw [hEqCl]; exact readU32_writeU32_same _ _ _
    unfold acctMagic; rw [ha0'U32 0 hSzGe4]; exact h32
  have hNeD : k0 ≠ df.dexKey := fun e => by
    obtain ⟨d0, hD0, hLD0, _⟩ := hInv.2.2.2.1; rw [← e, ha0] at hD0; cases hD0
    rcases hMagCase with h | h <;> rw [hLD0.2.2] at h <;> exact absurd h (by decide)
  have hLamDirtyMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length), ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        (metas[i]'hi).key = k0 → ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      (∀ (i : Nat) (hi : i < metas.length), ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        (metas[i]'hi).key = kDest → ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + ABI.accLamportsOffset) 8 x) →
      sPost.mem x = sPre.mem x := fun x _ hND hNL =>
    hMemOut x (fun hin => hND 0 h0 hnd0 rfl (by
        have hIn : inSlotFull p0 a0.data.size x := by
          dsimp only [inSlotFull, inSpanNat]; dsimp only [inSpanNat, data, p0, specs] at hin; rw [hPD0] at *; omega
        rwa [hOr0]))
      (fun hin => hND 0 h0 hnd0 rfl (slot_lamports_in_full (progId := df.percProgId) hB h0 hnd0 x hin))
      (fun hin => hNL destIdx hDestLtM hndD rfl hin)
  have hEqData := dataEq_of_lamDirty_mem (df := df) hB (fun k => k = k0) (fun k => k = kDest) hLamDirtyMem
  refine op19_closeAccount_pres hInv hGlob' hSideCoh' hNeD ha0 ha0' hClosed' hRaw0 fun k hne =>
    ⟨fun a hA _ _ => hEqData.1 k a hne hA, fun a' hA' _ => by
      cases hPre : c.accts k with
      | some a => obtain ⟨a2, hA2, hO2, hD2⟩ := hEqData.1 k a hne hPre; rw [hA2] at hA'; cases hA'; exact ⟨a, rfl, hO2.symm, hD2.symm⟩
      | none =>
        have hSz0 := hEqData.2 k a' hne hPre hA'; obtain ⟨d0, hD0, _, _⟩ := hInv.2.2.2.1
        rcases ‹(isLiveMktAcct df.percProgId a' ∧ acctMktDex a' = df.dexKey) ∨ (isLivePflAcct df.percProgId a' ∧ acctPflDex a' = df.dexKey) ∨ k = df.dexKey› with
          ⟨hL, _⟩ | ⟨hL, _⟩ | rfl
        · exact absurd hL.2.1 (by rw [hSz0]; decide)
        · exact absurd hL.2.1 (by rw [hSz0]; decide)
        · rw [hD0] at hPre; cases hPre⟩

private theorem cpi_systemTransfer_ok
    (sysProg fromAcc toAcc : AccountView) (lamports : UInt64) (s s' : SvmState)
    (hSpLo : 200 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCpi : s.cpiHandler = defaultCpiHandler) (hSys : accKey s sysProg = Pubkey.zero)
    (hSysOk : ACC_MEM_LO.toNat ≤ sysProg.toNat ∧ sysProg.toNat + 88 < 2 ^ 64)
    (hFromOk : ACC_MEM_LO.toNat ≤ fromAcc.toNat ∧ fromAcc.toNat + 88 < 2 ^ 64)
    (hToOk : ACC_MEM_LO.toNat ≤ toAcc.toNat ∧ toAcc.toNat + 88 < 2 ^ 64)
    (hDisj : fromAcc.toNat + 88 ≤ toAcc.toNat ∨ toAcc.toNat + 88 ≤ fromAcc.toNat)
    (hOk : CPI.systemTransfer sysProg fromAcc toAcc lamports s = .ok () s') :
    s'.cpiHandler = defaultCpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧ StackStep s s' 200 ∧
    s.readU64 (fromAcc + ABI.accDataLenOffset) = 0 ∧ accOwner s fromAcc = Pubkey.zero ∧
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (fromAcc + ABI.accLamportsOffset) 8 x → ¬ inSpan (toAcc + ABI.accLamportsOffset) 8 x → s'.mem x = s.mem x := by
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  unfold CPI.systemTransfer at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨buf, _, hAl, hOk⟩
  rw [stackAlloc_ok_iff, show ((200 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 200 by decide] at hAl; rcases hAl with ⟨hbEq, rfl⟩
  have hbNat : buf.toNat = s.stackSp.toNat - 200 := by rw [hbEq]; exact u64_sub_toNat_noWrap (by change 200 ≤ s.stackSp.toNat; omega)
  have hbHi : buf.toNat + 200 ≤ STACK_MEM_HI.toNat := by omega
  rcases (bind_ok_iff ..).mp hOk with ⟨_, d1, hd1, hOk⟩; rw [storeU32_ok_iff] at hd1
  rcases (bind_ok_iff ..).mp hOk with ⟨_, d2, hd2, hOk⟩; rw [storeU64_ok_iff] at hd2
  rcases (bind_ok_iff ..).mp hOk with ⟨_, m1, hm1, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, m2, hm2, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, a1, ha1, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, a2, ha2, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sMid, hix, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨rc, _, hSysCall, hReq⟩
  rw [require_ok_iff] at hReq; rcases hReq with ⟨hRcB, hs'⟩; subst hs'; have hRc0 : rc = 0 := beq_iff_eq.mp hRcB; subst hRc0
  have hO : ∀ (c : UInt64) (n : Nat), c.toNat = n → n ≤ 200 → (buf + c).toNat = buf.toNat + n := fun c n hc hn => by rw [u64_add_toNat_noWrap (by omega), hc]
  have hO40 := hO 40 40 rfl (by decide); have hO56 := hO 56 56 rfl (by decide); have hO72 := hO 72 72 rfl (by decide); have hO80 := hO 80 80 rfl (by decide)
  have hO88 := hO 88 88 rfl (by decide); have hO104 := hO 104 104 rfl (by decide); have hO128 := hO 128 128 rfl (by decide); have hO136 := hO 136 136 rfl (by decide)
  have hO184 := hO 184 184 rfl (by decide); have hO188 := hO 188 188 rfl (by decide)
  simp only [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, show (72 : UInt64) + 56 = 128 from rfl] at hm2 ha2
  have wm1 := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hm1; have wm2 := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hm2
  have wa1 := writeAccountInfo_ok_spec _ _ _ _ (by omega) ha1; have wa2 := writeAccountInfo_ok_spec _ _ _ _ (by omega) ha2
  have wix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hix
  have hd1' : d1 = { s with stackSp := buf }.writeU32 (buf + 184) 2 := by rw [hd1, u64_add_0]
  have hd2' : d2 = d1.writeU64 (buf + 188) lamports := by rw [hd2, u64_add_assoc, show (184 : UInt64) + 4 = 188 from rfl]
  have hD2Meta : d2.stackSp = buf ∧ d2.cpiHandler = s.cpiHandler ∧ d2.callerProgramId = s.callerProgramId := by rw [hd2', hd1']; exact ⟨rfl, rfl, rfl⟩
  have hMidMeta : sMid.stackSp = buf ∧ sMid.cpiHandler = defaultCpiHandler ∧ sMid.callerProgramId = s.callerProgramId :=
    ⟨by rw [wix.1, wa2.1, wa1.1, wm2.1, wm1.1]; exact hD2Meta.1,
     by rw [wix.2.1, wa2.2.1, wa1.2.1, wm2.2.1, wm1.2.1, hD2Meta.2.1]; exact hCpi,
     by rw [wix.2.2.1, wa2.2.2.1, wa1.2.2.1, wm2.2.2.1, wm1.2.2.1]; exact hD2Meta.2.2⟩
  have hBufLtAcc : buf.toNat + 200 < ACC_MEM_LO.toNat := Nat.lt_of_le_of_lt hbHi hStackLt
  have hBufLt64 : buf.toNat + 200 < 2 ^ 64 := Nat.lt_of_le_of_lt hbHi hStackLt64
  have hOutBuf : ∀ (p : UInt64) (n : Nat) (x : UInt64), p.toNat + n ≤ buf.toNat + 200 → ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat p n x :=
    fun _ _ _ hpn hx hin => Nat.not_lt_of_ge (Nat.le_trans hpn (Nat.le_trans (Nat.le_of_lt hBufLtAcc) hx)) hin.2
  have hAccM2 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → m2.mem x = s.mem x := fun x hx => by
    have hd1NW : (buf + 184).toNat + 4 ≤ 2 ^ 64 := by rw [hO184]; omega
    have hd2NW : (buf + 188).toNat + 8 ≤ 2 ^ 64 := by rw [hO188]; omega
    have hD1M : d1.mem x = s.mem x := by
      rw [hd1']; exact mem_writeU32_outside _ _ x _ hd1NW fun hin => hOutBuf (buf + 184) 4 x (by rw [hO184]; omega) hx (by simpa [inSpan, inSpanNat] using hin)
    have hD2M : d2.mem x = d1.mem x := by
      rw [hd2']; exact mem_writeU64_outside_span _ _ x _ hd2NW fun hin => hOutBuf (buf + 188) 8 x (by rw [hO188]; omega) hx (by simpa [inSpan, inSpanNat] using hin)
    exact (wm2.2.2.2.2.2.2.2 x (hOutBuf _ 10 x (by omega) hx)).trans ((wm1.2.2.2.2.2.2.2 x (hOutBuf _ 10 x (by omega) hx)).trans (hD2M.trans hD1M))
  have hMidOutAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sMid.mem x = s.mem x := fun x hx =>
    (wix.2.2.2.2.2.2.2.2.2 x (hOutBuf _ 40 x (by omega) hx)).trans ((wa2.2.2.2.2.2.2.2.2.2.2.2 x (hOutBuf _ 51 x (by omega) hx)).trans
    ((wa1.2.2.2.2.2.2.2.2.2.2.2 x (hOutBuf _ 51 x (by omega) hx)).trans (hAccM2 x hx)))
  obtain ⟨_, _, _, propMem, hCall, hSpP, hCpiP, hCallerP, _, hMemP⟩ := sysInvokeSignedC_ok0_elim buf (buf + 72) 2 0 0 sMid s' hSysCall
  rw [hMidMeta.2.1] at hCall
  let inv := decodeCpiInvocation sMid.mem buf (buf + 72) 2 0 0 sMid.callerProgramId sMid.txDataAllocated
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr sysProg := by change memReadU64 sMid.mem buf = _; rw [memReadU64_eq_readU64]; exact wix.2.2.2.2.1
  have hInvData : inv.dataPtr = buf + 184 := by change memReadU64 sMid.mem (buf + 24) = _; rw [memReadU64_eq_readU64]; exact wix.2.2.2.2.2.2.2.1
  have hInvDLen : inv.dataLen = 12 := by change memReadU64 sMid.mem (buf + 32) = _; rw [memReadU64_eq_readU64]; exact wix.2.2.2.2.2.2.2.2.1
  have hInvOp : memReadU32 sMid.mem inv.dataPtr = 2 := by
    have hOut184 : ∀ (p : UInt64) (n : Nat) (x : UInt64), p.toNat + n ≤ buf.toNat + 184 → inSpanNat (buf + 184) 4 x → ¬ inSpanNat p n x :=
      fun _ _ _ hpn hx hin => Nat.not_lt_of_ge (Nat.le_trans hpn (hO184 ▸ hx.1)) hin.2
    have h184NW : (buf + 184).toNat + 4 ≤ 2 ^ 64 := by rw [hO184]; exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (show 184 + 4 ≤ 200 by decide) _) hBufLt64)
    have h188NW : (buf + 188).toNat + 8 ≤ 2 ^ 64 := by rw [hO188]; exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (show 188 + 8 ≤ 200 by decide) _) hBufLt64)
    have h184Eq : sMid.readU32 (buf + 184) = d1.readU32 (buf + 184) := by
      refine readU32_eq_of_memEqRange h184NW fun x hx => ?_
      have hD2E : d2.mem x = d1.mem x := by
        rw [hd2']; exact mem_writeU64_outside_span _ _ x _ h188NW fun hin => by
          dsimp only [inSpan] at hin hx; rw [hO188, hO184] at *; have : (8 : UInt64).toNat = 8 := rfl; have : (4 : UInt64).toNat = 4 := rfl; omega
      have hx' : inSpanNat (buf + 184) 4 x := by dsimp only [inSpan] at hx; dsimp only [inSpanNat]; have : (4 : UInt64).toNat = 4 := rfl; omega
      exact (wix.2.2.2.2.2.2.2.2.2 x (hOut184 _ 40 x (Nat.add_le_add_left (show 40 ≤ 184 by decide) _) hx')).trans
        ((wa2.2.2.2.2.2.2.2.2.2.2.2 x (hOut184 _ 51 x (by rw [hO128]; exact Nat.add_le_add_left (show 128 + 51 ≤ 184 by decide) _) hx')).trans
        ((wa1.2.2.2.2.2.2.2.2.2.2.2 x (hOut184 _ 51 x (by rw [hO72]; exact Nat.add_le_add_left (show 72 + 51 ≤ 184 by decide) _) hx')).trans
        ((wm2.2.2.2.2.2.2.2 x (hOut184 _ 10 x (by rw [hO56]; exact Nat.add_le_add_left (show 56 + 10 ≤ 184 by decide) _) hx')).trans
        ((wm1.2.2.2.2.2.2.2 x (hOut184 _ 10 x (by rw [hO40]; exact Nat.add_le_add_left (show 40 + 10 ≤ 184 by decide) _) hx')).trans hD2E))))
    rw [hInvData, memReadU32_eq_readU32, h184Eq, hd1', readU32_writeU32_same]
  have hIsSys : isSystemProgInv sMid.mem inv := by
    rw [isSystemProgInv_iff_readPubkey, hInvProg, readPubkey_eq_of_memEqRange (s2 := s) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
      (fun x hx => hMidOutAcc x (by unfold inSpan at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; omega))]; exact hSys
  let mkI (p : Ptr) : CpiAccountInfo :=
    { infoPtr := p, keyPtr := memReadU64 sMid.mem p, lamportsPtr := memReadU64 sMid.mem (p + 8), dataLen := memReadU64 sMid.mem (p + 16),
      dataPtr := memReadU64 sMid.mem (p + 24), ownerPtr := memReadU64 sMid.mem (p + 32), isSigner := sMid.mem (p + 48) != 0, isWritable := sMid.mem (p + 49) != 0 }
  let i0 := mkI (buf + 72); let i1 := mkI (buf + 128)
  have hMidA1 : ∀ p : UInt64, buf.toNat + 72 ≤ p.toNat → p.toNat + 8 ≤ buf.toNat + 123 → sMid.readU64 p = a1.readU64 p := fun p hp1 hp2 => by
    have hpNW : p.toNat + 8 ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hp2 (Nat.add_le_add_left (show 123 ≤ 200 by decide) _)) hBufLt64)
    refine readU64_eq_of_memEqRange hpNW fun x hx => ?_
    dsimp only [inSpan] at hx
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hp8 : (p + 8).toNat = p.toNat + 8 := by
      rw [u64_add_toNat_noWrap (Nat.lt_of_le_of_lt (Nat.add_le_add_left (show (8 : UInt64).toNat ≤ 8 by decide) _)
        (Nat.lt_of_le_of_lt hp2 (Nat.lt_of_le_of_lt (Nat.add_le_add_left (show 123 ≤ 200 by decide) _) hBufLt64))), h8]
    exact (wix.2.2.2.2.2.2.2.2.2 x (fun hin => Nat.not_lt_of_ge (Nat.le_trans (Nat.add_le_add_left (show 40 ≤ 72 by decide) _) (Nat.le_trans hp1 hx.1)) hin.2)).trans
      (wa2.2.2.2.2.2.2.2.2.2.2.2 x fun hin => by dsimp only [inSpanNat] at hin; rw [hO128] at hin; exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_trans hp2 (Nat.add_le_add_left (show 123 ≤ 128 by decide) _)) hin.1) (hp8 ▸ hx.2))
  have hi0Lam : i0.lamportsPtr = fromAcc + ABI.accLamportsOffset := by
    change memReadU64 sMid.mem _ = _; have h80 : (buf + 72 + 8).toNat = buf.toNat + 80 := by rw [u64_add_assoc, show (72 : UInt64) + 8 = 80 from rfl, hO80]
    rw [memReadU64_eq_readU64, hMidA1 _ (by rw [h80]; exact Nat.add_le_add_left (show 72 ≤ 80 by decide) _) (by rw [h80]; exact Nat.add_le_add_left (show 80 + 8 ≤ 123 by decide) _), wa1.2.2.2.2.2.1]
  have hi0DL : i0.dataLen = s.readU64 (fromAcc + ABI.accDataLenOffset) := by
    have hDL : m2.readU64 (fromAcc + ABI.accDataLenOffset) = s.readU64 (fromAcc + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by rw [ptr_add (b := fromAcc) ABI.accDataLenOffset 80 (by omega)]; omega)
        (fun x hx => hAccM2 x (by unfold inSpan at hx; rw [ptr_add (b := fromAcc) ABI.accDataLenOffset 80 (by omega)] at hx; omega))
    have h88 : (buf + 72 + 16).toNat = buf.toNat + 88 := by rw [u64_add_assoc, show (72 : UInt64) + 16 = 88 from rfl, hO88]
    change memReadU64 sMid.mem _ = _; rw [memReadU64_eq_readU64, hMidA1 _ (by rw [h88]; exact Nat.add_le_add_left (show 72 ≤ 88 by decide) _) (by rw [h88]; exact Nat.add_le_add_left (show 88 + 8 ≤ 123 by decide) _), wa1.2.2.2.2.2.2.1, hDL]
  have hi0Own : i0.ownerPtr = AccountView.ownerPtr fromAcc := by
    have h104 : (buf + 72 + 32).toNat = buf.toNat + 104 := by rw [u64_add_assoc, show (72 : UInt64) + 32 = 104 from rfl, hO104]
    change memReadU64 sMid.mem _ = _; rw [memReadU64_eq_readU64, hMidA1 _ (by rw [h104]; exact Nat.add_le_add_left (show 72 ≤ 104 by decide) _) (by rw [h104]; exact Nat.add_le_add_left (show 104 + 8 ≤ 123 by decide) _), wa1.2.2.2.2.2.2.2.2.1]
  have hi1Lam : i1.lamportsPtr = toAcc + ABI.accLamportsOffset := by
    change memReadU64 sMid.mem _ = _; have h136 : (buf + 128 + 8).toNat = buf.toNat + 136 := by rw [u64_add_assoc, show (128 : UInt64) + 8 = 136 from rfl, hO136]
    have h136NW : (buf + 128 + 8).toNat + 8 ≤ 2 ^ 64 := by rw [h136]; exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (show 136 + 8 ≤ 200 by decide) _) hBufLt64)
    rw [memReadU64_eq_readU64, readU64_eq_of_memEqRange (s2 := a2) h136NW (fun x hx => wix.2.2.2.2.2.2.2.2.2 x (fun hin => by
      dsimp only [inSpan] at hx; rw [h136] at hx; exact Nat.not_lt_of_ge (Nat.le_trans (Nat.add_le_add_left (show 40 ≤ 136 by decide) _) hx.1) hin.2)), wa2.2.2.2.2.2.1]
  have hInfosSys : inv.infos = [i0, i1] := by show decodeCpiInfos sMid.mem (buf + 72) 2 = _; simp only [decodeCpiInfos, i0, i1, mkI, u64_add_assoc, show (72 : UInt64) + 56 = 128 from rfl]
  have hFL := ptr_add (b := fromAcc) ABI.accLamportsOffset 72 (by omega); have hTL := ptr_add (b := toAcc) ABI.accLamportsOffset 72 (by omega)
  rcases defaultCpiHandler_systemTransfer_frame_ok sMid.mem propMem inv i0 i1 [] hIsSys (by rw [hInvDLen]; decide) hInvOp hInfosSys
      (by rw [hi0Lam, hi1Lam]; unfold spansDisjoint; rw [hFL, hTL]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj with h | h <;> omega)
      (by rw [hi0Lam, hFL]; omega) (by rw [hi1Lam, hTL]; omega) hCall with ⟨_, _, _, hDL0, hOwn0, _, _, _, _, hFrame⟩
  have hFromOwn : accOwner s fromAcc = Pubkey.zero := by
    have h1 := (memIsZero32_iff_readPubkey sMid i0.ownerPtr).mp hOwn0
    rwa [hi0Own, readPubkey_eq_of_memEqRange (s2 := s) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (fun x hx => hMidOutAcc x (by unfold inSpan at hx; rw [ownerPtr_toNat_of_lt (by omega)] at hx; omega))] at h1
  exact ⟨hCpiP.trans hMidMeta.2.1, hCallerP.trans hMidMeta.2.2, by unfold StackStep; rw [hSpP, hMidMeta.1, hbNat]; exact ⟨Nat.le_refl _, Nat.sub_le _ _⟩,
    hi0DL.symm.trans hDL0, hFromOwn, fun x hx hNF hNT => by rw [hMemP x, hFrame x (fun h => h.elim (fun h1 => hNF (hi0Lam ▸ h1)) (fun h2 => hNT (hi1Lam ▸ h2))), ite_self]; exact hMidOutAcc x hx⟩

private theorem zeroWordsLoop_cpiHandler (base off nWords : UInt64) (s s' : SvmState)
    (hok : Program.zeroWordsLoop base off nWords s = .ok () s') : s'.cpiHandler = s.cpiHandler := by
  suffices ∀ n : Nat, ∀ (o nw : UInt64) (st st' : SvmState), nw.toNat = n →
      Program.zeroWordsLoop base o nw st = .ok () st' → st'.cpiHandler = st.cpiHandler from
    this nWords.toNat off nWords s s' rfl hok
  intro n; induction n with
  | zero =>
    intro o nw st st' hnw h; have h0 : nw = 0 := UInt64.toNat_inj.mp (hnw.trans rfl); subst h0
    unfold Program.zeroWordsLoop at h; simp only [beq_self_eq_true, ↓reduceDIte, Pure.pure, SolanaM.pure] at h; cases h; rfl
  | succ k ih =>
    intro o nw st st' hnw h
    have hne : ¬ (nw == 0) = true := fun hb => by have h0 := beq_iff_eq.mp hb; subst h0; simp at hnw
    unfold Program.zeroWordsLoop at h; simp only [hne] at h
    rcases (bind_ok_iff _ _ () st st').mp h with ⟨u1, s1, hst, hrec⟩
    have hs1 := (storeU64_ok_iff base o 0 u1 st s1).mp hst
    have h1 : (1 : UInt64).toNat = 1 := rfl
    exact (ih (o + 8) (nw - 1) s1 st' (by rw [u64_sub_toNat_noWrap (by omega), h1]; omega) hrec).trans (by rw [hs1]; rfl)

private theorem statePres_when {R : UInt64 → Prop} {cnd : Prop} [Decidable cnd] {act k : SolanaM Unit}
    (hAct : StatePres R act) (hK : StatePres R k) :
    StatePres R (do
      if cnd then act
      k) := fun s s' h => by
  by_cases hc : cnd <;> simp only [hc, ↓reduceIte] at h
  · exact statePres_bind hAct hK s s' h
  · exact hK s s' h

private theorem op2_writeMkt_core
    {mData kDex kAuth ixPtr ixLen : Ptr} {maxFrontBps : UInt16}
    {mid initPrice maxStaleness imBps mmBps liqFeeBps tradeFeeBps maxMoveBps maxOi minMm fundingCfg : UInt64}
    {s1 sPost : SvmState} (hmV : MktPtrValid mData) (hSp : StackRoom s1 48)
    (hDisjD : spansDisjoint mData 464 kDex 32)
    (hKDNW : kDex.toNat + 32 ≤ 2 ^ 64) (_hKANW : kAuth.toNat + 32 ≤ 2 ^ 64)
    (_hIx81 : ixLen ≥ 113 → (ixPtr + 81).toNat + 32 ≤ 2 ^ 64)
    (_hIx123 : ixLen ≥ 155 → (ixPtr + 123).toNat + 32 ≤ 2 ^ 64)
    (_hIx155 : ixLen ≥ 187 → (ixPtr + 155).toNat + 32 ≤ 2 ^ 64)
    (hRun : (do
      Program.zeroWordsLoop mData 0 (MktOff.size >>> 3)
      storeU32 mData MktOff.magic MAGIC_MARKET
      storeU8  mData MktOff.status STATUS_ACTIVE
      storeU16 mData MktOff.maxFrontBps maxFrontBps
      storeU64 mData MktOff.marketId mid
      LeanSVM.pubkeyCopy (mData + MktOff.dex) kDex
      LeanSVM.pubkeyCopy (mData + MktOff.oracleAuth) kAuth
      storeU64 mData MktOff.markPrice initPrice
      storeU64 mData MktOff.lastOracleSlot (← Program.getClockSlot)
      storeU64 mData MktOff.maxStaleness maxStaleness
      storeU64 mData MktOff.imBps imBps
      storeU64 mData MktOff.mmBps mmBps
      storeU64 mData MktOff.liqFeeBps liqFeeBps
      storeU64 mData MktOff.tradeFeeBps tradeFeeBps
      storeU64 mData MktOff.maxMoveBps maxMoveBps
      storeU64 mData MktOff.maxOi maxOi
      storeU64 mData MktOff.adlLong ADL_ONE
      storeU64 mData MktOff.adlShort ADL_ONE
      storeU64 mData MktOff.kLong K_ZERO
      storeU64 mData MktOff.kShort K_ZERO
      storeU64 mData MktOff.minMm minMm
      if ixLen >= 113 then LeanSVM.pubkeyCopy (mData + MktOff.rewardRecipient) (ixPtr + 81)
      storeU64 mData MktOff.fundingCfg fundingCfg
      if ixLen >= 155 then LeanSVM.pubkeyCopy (mData + MktOff.insuranceAuth) (ixPtr + 123)
      if ixLen >= 187 then LeanSVM.pubkeyCopy (mData + MktOff.bufferAuth) (ixPtr + 155)) s1 = .ok () sPost) :
    memEqOutside sPost.mem s1.mem (MemStackOr (inSpanNat mData 464)) ∧
    sPost.readU32 (mData + 0) = MAGIC_MARKET ∧ sPost.mem (mData + MktOff.status) = STATUS_ACTIVE ∧
    sPost.readU64 (mData + MktOff.marketId) = mid ∧ readPubkey sPost (mData + MktOff.dex) = readPubkey s1 kDex ∧
    sPost.readU64 (mData + MktOff.oiLong) = 0 ∧ sPost.readU64 (mData + MktOff.oiShort) = 0 ∧
    sPost.readU64 (mData + MktOff.rawBasisLong) = 0 ∧ sPost.readU64 (mData + MktOff.rawBasisShort) = 0 ∧
    sPost.readU64 (mData + MktOff.activeLegs) = 0 ∧ sPost.readU64 (mData + MktOff.realizedPool) = 0 ∧
    sPost.readU64 (mData + MktOff.insurance) = 0 ∧ sPost.readU64 (mData + MktOff.buffer) = 0 ∧
    sPost.readU64 (mData + MktOff.rewardAccrued) = 0 ∧ sPost.readU64 (mData + MktOff.totalPosPnl) = 0 := by
  have hmNW : mData.toNat + 464 < 2 ^ 64 := by have := hmV.2; have : MktOff.size.toNat = 464 := rfl; omega
  have hStLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  rcases (bind_ok_iff ..).mp hRun with ⟨_, z0, hZ0, hRun⟩
  rcases (bind_ok_iff ..).mp hRun with ⟨_, t1, ht1, hRun⟩; rw [storeU32_ok_iff] at ht1
  rcases (bind_ok_iff ..).mp hRun with ⟨_, t2, ht2, hRun⟩; rw [storeU8_ok_iff] at ht2
  rcases (bind_ok_iff ..).mp hRun with ⟨_, t3, ht3, hRun⟩; rw [storeU16_ok_iff] at ht3
  rcases (bind_ok_iff ..).mp hRun with ⟨_, t4, ht4, hRun⟩; rw [storeU64_ok_iff] at ht4
  rcases (bind_ok_iff ..).mp hRun with ⟨_, t5, ht5, hRun⟩
  rcases (bind_ok_iff ..).mp hRun with ⟨_, t6, ht6, hRun⟩
  rcases (bind_ok_iff ..).mp hRun with ⟨_, t7, ht7, hRun⟩; rw [storeU64_ok_iff] at ht7
  rcases (bind_ok_iff ..).mp hRun with ⟨curSlot, sClk, hClk, hAfter⟩
  have hPreSP : StatePres (inSpanNat mData 88) (storeU32 mData MktOff.magic MAGIC_MARKET >>= fun _ =>
      storeU8 mData MktOff.status STATUS_ACTIVE >>= fun _ =>
      storeU16 mData MktOff.maxFrontBps maxFrontBps >>= fun _ =>
      storeU64 mData MktOff.marketId mid >>= fun _ =>
      LeanSVM.pubkeyCopy (mData + MktOff.dex) kDex >>= fun _ =>
      LeanSVM.pubkeyCopy (mData + MktOff.oracleAuth) kAuth >>= fun _ =>
      storeU64 mData MktOff.markPrice initPrice) :=
    statePres_bind (statePres_weaken' (fun x hx => by unfold inSpan at hx; rw [ptr_add (b := mData) MktOff.magic 0 (by omega)] at hx; unfold inSpanNat; have : (4 : UInt64).toNat = 4 := rfl; omega)
        (statePres_storeU32 mData MktOff.magic MAGIC_MARKET (by rw [ptr_add (b := mData) MktOff.magic 0 (by omega)]; omega)))
      (statePres_bind (statePres_weaken' (fun x hx => by unfold inSpan at hx; rw [ptr_add (b := mData) MktOff.status 4 (by omega)] at hx; unfold inSpanNat; have : (1 : UInt64).toNat = 1 := rfl; omega)
          (statePres_storeU8 mData MktOff.status STATUS_ACTIVE))
        (statePres_bind (statePres_weaken' (fun x hx => by unfold inSpan at hx; rw [ptr_add (b := mData) MktOff.maxFrontBps 6 (by omega)] at hx; unfold inSpanNat; have : (2 : UInt64).toNat = 2 := rfl; omega)
            (statePres_storeU16 mData MktOff.maxFrontBps maxFrontBps (by rw [ptr_add (b := mData) MktOff.maxFrontBps 6 (by omega)]; omega)))
          (statePres_bind (statePres_weaken' (fun x hx => by unfold inSpan at hx; rw [ptr_add (b := mData) MktOff.marketId 8 (by omega)] at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega)
              (statePres_storeU64 mData MktOff.marketId mid (by rw [ptr_add (b := mData) MktOff.marketId 8 (by omega)]; omega)))
            (statePres_bind (statePres_weaken' (fun x hx => by unfold inSpanNat at hx ⊢; rw [ptr_add (b := mData) MktOff.dex 16 (by omega)] at hx; omega)
                (statePres_pubkeyCopy _ kDex (by rw [ptr_add (b := mData) MktOff.dex 16 (by omega)]; omega)))
              (statePres_bind (statePres_weaken' (fun x hx => by unfold inSpanNat at hx ⊢; rw [ptr_add (b := mData) MktOff.oracleAuth 48 (by omega)] at hx; omega)
                  (statePres_pubkeyCopy _ kAuth (by rw [ptr_add (b := mData) MktOff.oracleAuth 48 (by omega)]; omega)))
                (statePres_weaken' (fun x hx => by unfold inSpan at hx; rw [ptr_add (b := mData) MktOff.markPrice 80 (by omega)] at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega)
                  (statePres_storeU64 mData MktOff.markPrice initPrice (by rw [ptr_add (b := mData) MktOff.markPrice 80 (by omega)]; omega))))))))
  have hPreRun := (hPreSP z0 t7 ((bind_ok_iff ..).mpr ⟨(), t1, (storeU32_ok_iff ..).mpr ht1,
    (bind_ok_iff ..).mpr ⟨(), t2, (storeU8_ok_iff ..).mpr ht2,
      (bind_ok_iff ..).mpr ⟨(), t3, (storeU16_ok_iff ..).mpr ht3,
        (bind_ok_iff ..).mpr ⟨(), t4, (storeU64_ok_iff ..).mpr ht4,
          (bind_ok_iff ..).mpr ⟨(), t5, ht5, (bind_ok_iff ..).mpr ⟨(), t6, ht6, (storeU64_ok_iff ..).mpr ht7⟩⟩⟩⟩⟩⟩))
  have hz0Sp : z0.stackSp = s1.stackSp := zeroWordsLoop_stackSp _ _ _ _ _ hZ0
  have hz0Cpi : z0.cpiHandler = s1.cpiHandler := zeroWordsLoop_cpiHandler _ _ _ _ _ hZ0
  have ⟨_, hAccClk, _⟩ := getClockSlot_step curSlot t7 sClk ⟨by rw [hPreRun.1, hz0Sp]; exact Nat.le_trans (by decide) hSp.1, by rw [hPreRun.1, hz0Sp]; exact hSp.2⟩ hClk
  let R : UInt64 → Prop := fun x =>
    inSpanNat (mData + 88) 88 x ∨ inSpanNat (mData + 240) 32 x ∨ inSpanNat (mData + 296) 8 x ∨
    inSpanNat (mData + 312) 40 x ∨ inSpanNat (mData + 368) 32 x ∨ inSpanNat (mData + 408) 32 x
  have hW8R : ∀ (o : UInt64) (v : UInt64) (ho : o.toNat + 8 ≤ 464) (hIn : ∀ x, inSpanNat (mData + o) 8 x → R x),
      StatePres R (storeU64 mData o v) := fun o v ho hIn =>
    statePres_weaken' (fun x hx => hIn x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact hx))
      (statePres_storeU64 mData o v (by rw [u64_add_toNat_noWrap (by omega)]; omega))
  have h88p : ∀ (o : UInt64) (ho : o.toNat + 8 ≤ 464), (o.toNat ≥ 88 ∧ o.toNat + 8 ≤ 176) ∨ (o.toNat ≥ 240 ∧ o.toNat + 8 ≤ 272) ∨
      (o.toNat ≥ 296 ∧ o.toNat + 8 ≤ 304) ∨ (o.toNat ≥ 344 ∧ o.toNat + 8 ≤ 352) → ∀ x, inSpanNat (mData + o) 8 x → R x := fun o ho hc x hx => by
    unfold inSpanNat at hx; rw [u64_add_toNat_noWrap (by omega)] at hx
    rcases hc with h | h | h | h
    · left; unfold inSpanNat; rw [ptr_add (b := mData) 88 88 (by omega)]; omega
    · right; left; unfold inSpanNat; rw [ptr_add (b := mData) 240 240 (by omega)]; omega
    · right; right; left; unfold inSpanNat; rw [ptr_add (b := mData) 296 296 (by omega)]; omega
    · right; right; right; left; unfold inSpanNat; rw [ptr_add (b := mData) 312 312 (by omega)]; omega
  have hOptPk : ∀ (cnd : Prop) [Decidable cnd] (o src : UInt64) (ho : o.toNat + 32 ≤ 464) (hNW : (mData + o).toNat + 32 ≤ 2 ^ 64)
      (hIn : ∀ x, inSpanNat (mData + o) 32 x → R x),
      StatePres R (if cnd then LeanSVM.pubkeyCopy (mData + o) src else pure ()) := fun cnd _ o src ho hNW hIn s s' h => by
    by_cases hc : cnd <;> simp only [hc, ↓reduceIte, pure_ok_iff] at h
    · exact statePres_weaken' hIn (statePres_pubkeyCopy (mData + o) src hNW) s s' h
    · exact ⟨h.2 ▸ rfl, h.2 ▸ rfl, fun _ _ => h.2 ▸ rfl⟩
  have hAfterSP : StatePres R (do
      storeU64 mData MktOff.lastOracleSlot curSlot; storeU64 mData MktOff.maxStaleness maxStaleness
      storeU64 mData MktOff.imBps imBps; storeU64 mData MktOff.mmBps mmBps; storeU64 mData MktOff.liqFeeBps liqFeeBps
      storeU64 mData MktOff.tradeFeeBps tradeFeeBps; storeU64 mData MktOff.maxMoveBps maxMoveBps; storeU64 mData MktOff.maxOi maxOi
      storeU64 mData MktOff.adlLong ADL_ONE; storeU64 mData MktOff.adlShort ADL_ONE
      storeU64 mData MktOff.kLong K_ZERO; storeU64 mData MktOff.kShort K_ZERO; storeU64 mData MktOff.minMm minMm
      if ixLen >= 113 then LeanSVM.pubkeyCopy (mData + MktOff.rewardRecipient) (ixPtr + 81)
      storeU64 mData MktOff.fundingCfg fundingCfg
      if ixLen >= 155 then LeanSVM.pubkeyCopy (mData + MktOff.insuranceAuth) (ixPtr + 123)
      if ixLen >= 187 then LeanSVM.pubkeyCopy (mData + MktOff.bufferAuth) (ixPtr + 155)) :=
    statePres_bind (hW8R _ _ (by decide) (h88p _ (by decide) (Or.inl (by decide)))) <|
    statePres_bind (hW8R _ _ (by decide) (h88p _ (by decide) (Or.inl (by decide)))) <|
    statePres_bind (hW8R _ _ (by decide) (h88p _ (by decide) (Or.inl (by decide)))) <|
    statePres_bind (hW8R _ _ (by decide) (h88p _ (by decide) (Or.inl (by decide)))) <|
    statePres_bind (hW8R _ _ (by decide) (h88p _ (by decide) (Or.inl (by decide)))) <|
    statePres_bind (hW8R _ _ (by decide) (h88p _ (by decide) (Or.inl (by decide)))) <|
    statePres_bind (hW8R _ _ (by decide) (h88p _ (by decide) (Or.inl (by decide)))) <|
    statePres_bind (hW8R _ _ (by decide) (h88p _ (by decide) (Or.inl (by decide)))) <|
    statePres_bind (hW8R _ _ (by decide) (h88p _ (by decide) (Or.inr (Or.inl (by decide))))) <|
    statePres_bind (hW8R _ _ (by decide) (h88p _ (by decide) (Or.inr (Or.inl (by decide))))) <|
    statePres_bind (hW8R _ _ (by decide) (h88p _ (by decide) (Or.inr (Or.inl (by decide))))) <|
    statePres_bind (hW8R _ _ (by decide) (h88p _ (by decide) (Or.inr (Or.inl (by decide))))) <|
    statePres_bind (hW8R _ _ (by decide) (h88p _ (by decide) (Or.inr (Or.inr (Or.inl (by decide)))))) <|
    statePres_when (cnd := ixLen ≥ 113) (statePres_weaken' (fun x hx => by
        right; right; right; left; unfold inSpanNat at hx ⊢; rw [ptr_add (b := mData) MktOff.rewardRecipient 312 (by omega)] at hx; rw [ptr_add (b := mData) 312 312 (by omega)]; omega)
        (statePres_pubkeyCopy (mData + MktOff.rewardRecipient) (ixPtr + 81) (by rw [ptr_add (b := mData) MktOff.rewardRecipient 312 (by omega)]; omega))) <|
    statePres_bind (hW8R MktOff.fundingCfg fundingCfg (by decide) (h88p MktOff.fundingCfg (by decide) (Or.inr (Or.inr (Or.inr (by decide)))))) <|
    statePres_when (cnd := ixLen ≥ 155) (statePres_weaken' (fun x hx => by
        right; right; right; right; left; unfold inSpanNat at hx ⊢; rw [ptr_add (b := mData) MktOff.insuranceAuth 368 (by omega)] at hx; rw [ptr_add (b := mData) 368 368 (by omega)]; omega)
        (statePres_pubkeyCopy (mData + MktOff.insuranceAuth) (ixPtr + 123) (by rw [ptr_add (b := mData) MktOff.insuranceAuth 368 (by omega)]; omega))) <|
      hOptPk (ixLen ≥ 187) MktOff.bufferAuth (ixPtr + 155) (by decide) (by rw [ptr_add (b := mData) MktOff.bufferAuth 408 (by omega)]; omega) fun x hx => by
        right; right; right; right; right; unfold inSpanNat at hx ⊢; rw [ptr_add (b := mData) MktOff.bufferAuth 408 (by omega)] at hx; rw [ptr_add (b := mData) 408 408 (by omega)]; omega
  have hAfterMem := (hAfterSP sClk sPost hAfter).2.2
  have hRSub : ∀ x, R x → inSpanNat mData 464 x := fun x hx => by
    have h88 := ptr_add (b := mData) 88 88 (by omega); have h240 := ptr_add (b := mData) 240 240 (by omega)
    have h296 := ptr_add (b := mData) 296 296 (by omega); have h312 := ptr_add (b := mData) 312 312 (by omega)
    have h368 := ptr_add (b := mData) 368 368 (by omega); have h408 := ptr_add (b := mData) 408 408 (by omega)
    dsimp only [R, inSpanNat] at hx; unfold inSpanNat; rcases hx with h | h | h | h | h | h <;>
      (first | rw [h88] at h | rw [h240] at h | rw [h296] at h | rw [h312] at h | rw [h368] at h | rw [h408] at h) <;> omega
  have hRDisj88 : ∀ x, inSpanNat mData 88 x → ¬ R x := fun x hx hr => by
    have h88 := ptr_add (b := mData) 88 88 (by omega); have h240 := ptr_add (b := mData) 240 240 (by omega)
    have h296 := ptr_add (b := mData) 296 296 (by omega); have h312 := ptr_add (b := mData) 312 312 (by omega)
    have h368 := ptr_add (b := mData) 368 368 (by omega); have h408 := ptr_add (b := mData) 408 408 (by omega)
    dsimp only [R, inSpanNat] at hr; unfold inSpanNat at hx; rcases hr with h | h | h | h | h | h <;>
      (first | rw [h88] at h | rw [h240] at h | rw [h296] at h | rw [h312] at h | rw [h368] at h | rw [h408] at h) <;> omega
  have hZW := zeroWordsLoop_writesWithin mData 0 (MktOff.size >>> 3)
    (by rw [u64_add_0]; have : (MktOff.size >>> 3).toNat * 8 = 464 := (by decide); omega) (by decide) s1 () z0 hZ0
  have hZBytes : ∀ x, mData.toNat ≤ x.toNat → x.toNat < mData.toNat + 464 → z0.mem x = 0 := fun x hx1 hx2 => by
    have : (MktOff.size >>> 3).toNat = 58 := rfl
    exact zeroWordsLoop_zero_bytes_at 58 mData 0 s1 z0 (by decide) (by rw [u64_add_0]; omega) hZ0 x (by rw [u64_add_0]; exact hx1) (by rw [u64_add_0]; omega)
  have hMemOut : memEqOutside sPost.mem s1.mem (MemStackOr (inSpanNat mData 464)) := fun x hx => by
    have hNSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := fun h => hx (Or.inl h)
    have hNM : ¬ inSpanNat mData 464 x := fun h => hx (Or.inr h)
    rw [hAfterMem x fun hr => hNM (hRSub x hr), hAccClk x hNSt,
        hPreRun.2.2 x fun h88 => hNM ⟨h88.1, Nat.lt_of_lt_of_le h88.2 (by omega)⟩,
        hZW x (by rw [u64_add_0]; have : (MktOff.size >>> 3).toNat * 8 = 464 := (by decide); rw [this]; exact hNM)]
  have hPre88 : ∀ x, inSpanNat mData 88 x → sPost.mem x = t7.mem x := fun x hx =>
    (hAfterMem x (hRDisj88 x hx)).trans (hAccClk x (by unfold inSpanNat at hx; have := hmV.1; omega))
  have hZeroOff : ∀ (o : UInt64), o.toNat + 8 ≤ 464 →
      ((176 ≤ o.toNat ∧ o.toNat + 8 ≤ 240) ∨ (288 ≤ o.toNat ∧ o.toNat + 8 ≤ 296) ∨ (304 ≤ o.toNat ∧ o.toNat + 8 ≤ 312) ∨ (400 ≤ o.toNat ∧ o.toNat + 8 ≤ 408)) →
      sPost.readU64 (mData + o) = 0 := fun o ho hIn => by
    have hoNW := u64_add_toNat_noWrap (a := mData) (b := o) (by omega)
    exact readU64_eq_zero_of_all_zero (by omega) fun x hx => by
      unfold inSpan at hx; rw [hoNW] at hx; have : (8 : UInt64).toNat = 8 := rfl
      have h88 := ptr_add (b := mData) 88 88 (by omega); have h240 := ptr_add (b := mData) 240 240 (by omega)
      have h296 := ptr_add (b := mData) 296 296 (by omega); have h312 := ptr_add (b := mData) 312 312 (by omega)
      have h368 := ptr_add (b := mData) 368 368 (by omega); have h408 := ptr_add (b := mData) 408 408 (by omega)
      have hNotR : ¬ R x := fun hr => by
        dsimp only [R, inSpanNat] at hr; rcases hr with h | h | h | h | h | h <;>
          (first | rw [h88] at h | rw [h240] at h | rw [h296] at h | rw [h312] at h | rw [h368] at h | rw [h408] at h) <;> omega
      rw [hAfterMem x hNotR, hAccClk x (by have := hmV.1; omega), hPreRun.2.2 x (by unfold inSpanNat; omega), hZBytes x (by omega) (by omega)]
  have h32_0 : sPost.readU32 (mData + 0) = MAGIC_MARKET := by
    have hEq : sPost.readU32 (mData + 0) = t1.readU32 (mData + 0) :=
      readU32_eq_of_memEqRange (by rw [u64_add_0]; omega) fun x hx => by
        have hx88 : inSpanNat mData 88 x := by unfold inSpan at hx; rw [u64_add_0] at hx; unfold inSpanNat; have : (4 : UInt64).toNat = 4 := rfl; omega
        rw [hPre88 x hx88]
        have hAfterT1 : StatePres (fun y => inSpanNat (mData + 4) 84 y) (storeU8 mData MktOff.status STATUS_ACTIVE >>= fun _ =>
            storeU16 mData MktOff.maxFrontBps maxFrontBps >>= fun _ => storeU64 mData MktOff.marketId mid >>= fun _ =>
            LeanSVM.pubkeyCopy (mData + MktOff.dex) kDex >>= fun _ => LeanSVM.pubkeyCopy (mData + MktOff.oracleAuth) kAuth >>= fun _ => storeU64 mData MktOff.markPrice initPrice) :=
          statePres_bind (statePres_weaken' (fun y hy => by unfold inSpan at hy; rw [ptr_add (b := mData) MktOff.status 4 (by omega)] at hy; unfold inSpanNat; rw [ptr_add (b := mData) 4 4 (by omega)]; have : (1 : UInt64).toNat = 1 := rfl; omega) (statePres_storeU8 _ _ _)) <|
          statePres_bind (statePres_weaken' (fun y hy => by unfold inSpan at hy; rw [ptr_add (b := mData) MktOff.maxFrontBps 6 (by omega)] at hy; unfold inSpanNat; rw [ptr_add (b := mData) 4 4 (by omega)]; have : (2 : UInt64).toNat = 2 := rfl; omega) (statePres_storeU16 _ _ _ (by rw [ptr_add (b := mData) MktOff.maxFrontBps 6 (by omega)]; omega))) <|
          statePres_bind (statePres_weaken' (fun y hy => by unfold inSpan at hy; rw [ptr_add (b := mData) MktOff.marketId 8 (by omega)] at hy; unfold inSpanNat; rw [ptr_add (b := mData) 4 4 (by omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega) (statePres_storeU64 _ _ _ (by rw [ptr_add (b := mData) MktOff.marketId 8 (by omega)]; omega))) <|
          statePres_bind (statePres_weaken' (fun y hy => by unfold inSpanNat at hy ⊢; rw [ptr_add (b := mData) MktOff.dex 16 (by omega)] at hy; rw [ptr_add (b := mData) 4 4 (by omega)]; omega) (statePres_pubkeyCopy _ _ (by rw [ptr_add (b := mData) MktOff.dex 16 (by omega)]; omega))) <|
          statePres_bind (statePres_weaken' (fun y hy => by unfold inSpanNat at hy ⊢; rw [ptr_add (b := mData) MktOff.oracleAuth 48 (by omega)] at hy; rw [ptr_add (b := mData) 4 4 (by omega)]; omega) (statePres_pubkeyCopy _ _ (by rw [ptr_add (b := mData) MktOff.oracleAuth 48 (by omega)]; omega)))
            (statePres_weaken' (fun y hy => by unfold inSpan at hy; rw [ptr_add (b := mData) MktOff.markPrice 80 (by omega)] at hy; unfold inSpanNat; rw [ptr_add (b := mData) 4 4 (by omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega) (statePres_storeU64 _ _ _ (by rw [ptr_add (b := mData) MktOff.markPrice 80 (by omega)]; omega)))
        exact (hAfterT1 t1 t7 ((bind_ok_iff ..).mpr ⟨(), t2, (storeU8_ok_iff ..).mpr ht2, (bind_ok_iff ..).mpr ⟨(), t3, (storeU16_ok_iff ..).mpr ht3, (bind_ok_iff ..).mpr ⟨(), t4, (storeU64_ok_iff ..).mpr ht4, (bind_ok_iff ..).mpr ⟨(), t5, ht5, (bind_ok_iff ..).mpr ⟨(), t6, ht6, (storeU64_ok_iff ..).mpr ht7⟩⟩⟩⟩⟩)).2.2 x
          fun h => by unfold inSpanNat at h; rw [ptr_add (b := mData) 4 4 (by omega)] at h; unfold inSpan at hx; rw [u64_add_0] at hx; have : (4 : UInt64).toNat = 4 := rfl; omega
    rw [hEq, ht1, show MktOff.magic = 0 from rfl]; exact readU32_writeU32_same _ _ _
  have h4_st : sPost.mem (mData + MktOff.status) = STATUS_ACTIVE := by
    have h4 := ptr_add (b := mData) MktOff.status 4 (by omega)
    rw [hPre88 _ (by unfold inSpanNat; rw [h4]; omega)]
    have hAfterT2 : StatePres (fun y => inSpanNat (mData + 6) 82 y) (storeU16 mData MktOff.maxFrontBps maxFrontBps >>= fun _ => storeU64 mData MktOff.marketId mid >>= fun _ =>
        LeanSVM.pubkeyCopy (mData + MktOff.dex) kDex >>= fun _ => LeanSVM.pubkeyCopy (mData + MktOff.oracleAuth) kAuth >>= fun _ => storeU64 mData MktOff.markPrice initPrice) :=
      statePres_bind (statePres_weaken' (fun y hy => by unfold inSpan at hy; rw [ptr_add (b := mData) MktOff.maxFrontBps 6 (by omega)] at hy; unfold inSpanNat; rw [ptr_add (b := mData) 6 6 (by omega)]; have : (2 : UInt64).toNat = 2 := rfl; omega) (statePres_storeU16 _ _ _ (by rw [ptr_add (b := mData) MktOff.maxFrontBps 6 (by omega)]; omega))) <|
      statePres_bind (statePres_weaken' (fun y hy => by unfold inSpan at hy; rw [ptr_add (b := mData) MktOff.marketId 8 (by omega)] at hy; unfold inSpanNat; rw [ptr_add (b := mData) 6 6 (by omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega) (statePres_storeU64 _ _ _ (by rw [ptr_add (b := mData) MktOff.marketId 8 (by omega)]; omega))) <|
      statePres_bind (statePres_weaken' (fun y hy => by unfold inSpanNat at hy ⊢; rw [ptr_add (b := mData) MktOff.dex 16 (by omega)] at hy; rw [ptr_add (b := mData) 6 6 (by omega)]; omega) (statePres_pubkeyCopy _ _ (by rw [ptr_add (b := mData) MktOff.dex 16 (by omega)]; omega))) <|
      statePres_bind (statePres_weaken' (fun y hy => by unfold inSpanNat at hy ⊢; rw [ptr_add (b := mData) MktOff.oracleAuth 48 (by omega)] at hy; rw [ptr_add (b := mData) 6 6 (by omega)]; omega) (statePres_pubkeyCopy _ _ (by rw [ptr_add (b := mData) MktOff.oracleAuth 48 (by omega)]; omega)))
        (statePres_weaken' (fun y hy => by unfold inSpan at hy; rw [ptr_add (b := mData) MktOff.markPrice 80 (by omega)] at hy; unfold inSpanNat; rw [ptr_add (b := mData) 6 6 (by omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega) (statePres_storeU64 _ _ _ (by rw [ptr_add (b := mData) MktOff.markPrice 80 (by omega)]; omega)))
    rw [(hAfterT2 t2 t7 ((bind_ok_iff ..).mpr ⟨(), t3, (storeU16_ok_iff ..).mpr ht3, (bind_ok_iff ..).mpr ⟨(), t4, (storeU64_ok_iff ..).mpr ht4, (bind_ok_iff ..).mpr ⟨(), t5, ht5, (bind_ok_iff ..).mpr ⟨(), t6, ht6, (storeU64_ok_iff ..).mpr ht7⟩⟩⟩⟩)).2.2 _
      (by dsimp only [inSpanNat]; rw [ptr_add (b := mData) 6 6 (by omega), h4]; omega), ht2]; exact mem_writeU8_same _ _ _
  have hMidEq : sPost.readU64 (mData + MktOff.marketId) = mid := by
    have h8 := ptr_add (b := mData) MktOff.marketId 8 (by omega)
    have hEq : sPost.readU64 (mData + MktOff.marketId) = t4.readU64 (mData + MktOff.marketId) :=
      readU64_eq_of_memEqRange (by rw [h8]; omega) fun x hx => by
        rw [hPre88 x (by unfold inSpan at hx; rw [h8] at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega)]
        have hAfterT4 : StatePres (fun y => inSpanNat (mData + 16) 72 y) (LeanSVM.pubkeyCopy (mData + MktOff.dex) kDex >>= fun _ =>
            LeanSVM.pubkeyCopy (mData + MktOff.oracleAuth) kAuth >>= fun _ => storeU64 mData MktOff.markPrice initPrice) :=
          statePres_bind (statePres_weaken' (fun y hy => by unfold inSpanNat at hy ⊢; rw [ptr_add (b := mData) MktOff.dex 16 (by omega)] at hy; rw [ptr_add (b := mData) 16 16 (by omega)]; omega) (statePres_pubkeyCopy _ _ (by rw [ptr_add (b := mData) MktOff.dex 16 (by omega)]; omega))) <|
          statePres_bind (statePres_weaken' (fun y hy => by unfold inSpanNat at hy ⊢; rw [ptr_add (b := mData) MktOff.oracleAuth 48 (by omega)] at hy; rw [ptr_add (b := mData) 16 16 (by omega)]; omega) (statePres_pubkeyCopy _ _ (by rw [ptr_add (b := mData) MktOff.oracleAuth 48 (by omega)]; omega)))
            (statePres_weaken' (fun y hy => by unfold inSpan at hy; rw [ptr_add (b := mData) MktOff.markPrice 80 (by omega)] at hy; unfold inSpanNat; rw [ptr_add (b := mData) 16 16 (by omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega) (statePres_storeU64 _ _ _ (by rw [ptr_add (b := mData) MktOff.markPrice 80 (by omega)]; omega)))
        exact (hAfterT4 t4 t7 ((bind_ok_iff ..).mpr ⟨(), t5, ht5, (bind_ok_iff ..).mpr ⟨(), t6, ht6, (storeU64_ok_iff ..).mpr ht7⟩⟩)).2.2 x
          fun h => by unfold inSpanNat at h; rw [ptr_add (b := mData) 16 16 (by omega)] at h; unfold inSpan at hx; rw [h8] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega
    rw [hEq, ht4]; exact SvmState.readU64_writeU64_same _ _ _
  have hDexEq : readPubkey sPost (mData + MktOff.dex) = readPubkey s1 kDex := by
    have h16 := ptr_add (b := mData) MktOff.dex 16 (by omega)
    have hEq : readPubkey sPost (mData + MktOff.dex) = readPubkey t5 (mData + MktOff.dex) :=
      readPubkey_eq_of_memEqRange (by rw [h16]; omega) fun x hx => by
        rw [hPre88 x (by dsimp only [inSpan] at hx; unfold inSpanNat; rw [h16] at hx; have : (32 : UInt64).toNat = 32 := rfl; omega)]
        have hAfterT5 : StatePres (fun y => inSpanNat (mData + 48) 40 y) (LeanSVM.pubkeyCopy (mData + MktOff.oracleAuth) kAuth >>= fun _ => storeU64 mData MktOff.markPrice initPrice) :=
          statePres_bind (statePres_weaken' (fun y hy => by unfold inSpanNat at hy ⊢; rw [ptr_add (b := mData) MktOff.oracleAuth 48 (by omega)] at hy; rw [ptr_add (b := mData) 48 48 (by omega)]; omega) (statePres_pubkeyCopy _ _ (by rw [ptr_add (b := mData) MktOff.oracleAuth 48 (by omega)]; omega)))
            (statePres_weaken' (fun y hy => by unfold inSpan at hy; rw [ptr_add (b := mData) MktOff.markPrice 80 (by omega)] at hy; unfold inSpanNat; rw [ptr_add (b := mData) 48 48 (by omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega) (statePres_storeU64 _ _ _ (by rw [ptr_add (b := mData) MktOff.markPrice 80 (by omega)]; omega)))
        exact (hAfterT5 t5 t7 ((bind_ok_iff ..).mpr ⟨(), t6, ht6, (storeU64_ok_iff ..).mpr ht7⟩)).2.2 x
          fun h => by dsimp only [inSpan] at hx; dsimp only [inSpanNat] at h; rw [ptr_add (b := mData) 48 48 (by omega)] at h; rw [h16] at hx; have : (32 : UInt64).toNat = 32 := rfl; omega
    have hDisjSub : spansDisjoint (mData + MktOff.dex) 32 kDex 32 := by
      unfold spansDisjoint at hDisjD ⊢; rw [h16]; have : (32 : UInt64).toNat = 32 := rfl; have : (464 : UInt64).toNat = 464 := rfl; omega
    have ht5Eq := (pubkeyCopy_ok_iff (mData + MktOff.dex) kDex t4 t5 hDisjSub (by rw [h16]; omega) hKDNW).mp ht5
    have hkDexEq : readPubkey t4 kDex = readPubkey s1 kDex := readPubkey_eq_of_memEqRange hKDNW fun x hx => by
      have hDisj : ¬ inSpanNat mData 464 x := fun hm => by
        unfold spansDisjoint at hDisjD; dsimp only [inSpan] at hx; unfold inSpanNat at hm
        have : (32 : UInt64).toNat = 32 := rfl; have : (464 : UInt64).toNat = 464 := rfl; omega
      have hPre4 : StatePres (inSpanNat mData 88) (storeU32 mData MktOff.magic MAGIC_MARKET >>= fun _ =>
          storeU8 mData MktOff.status STATUS_ACTIVE >>= fun _ => storeU16 mData MktOff.maxFrontBps maxFrontBps >>= fun _ =>
          storeU64 mData MktOff.marketId mid) :=
        statePres_bind (statePres_weaken' (fun y hy => by unfold inSpan at hy; rw [ptr_add (b := mData) MktOff.magic 0 (by omega)] at hy; unfold inSpanNat; have : (4 : UInt64).toNat = 4 := rfl; omega)
            (statePres_storeU32 mData MktOff.magic MAGIC_MARKET (by rw [ptr_add (b := mData) MktOff.magic 0 (by omega)]; omega))) <|
        statePres_bind (statePres_weaken' (fun y hy => by unfold inSpan at hy; rw [ptr_add (b := mData) MktOff.status 4 (by omega)] at hy; unfold inSpanNat; have : (1 : UInt64).toNat = 1 := rfl; omega)
            (statePres_storeU8 mData MktOff.status STATUS_ACTIVE)) <|
        statePres_bind (statePres_weaken' (fun y hy => by unfold inSpan at hy; rw [ptr_add (b := mData) MktOff.maxFrontBps 6 (by omega)] at hy; unfold inSpanNat; have : (2 : UInt64).toNat = 2 := rfl; omega)
            (statePres_storeU16 mData MktOff.maxFrontBps maxFrontBps (by rw [ptr_add (b := mData) MktOff.maxFrontBps 6 (by omega)]; omega)))
          (statePres_weaken' (fun y hy => by unfold inSpan at hy; rw [ptr_add (b := mData) MktOff.marketId 8 (by omega)] at hy; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega)
            (statePres_storeU64 mData MktOff.marketId mid (by rw [ptr_add (b := mData) MktOff.marketId 8 (by omega)]; omega)))
      have ht4Eq := (hPre4 z0 t4 ((bind_ok_iff ..).mpr ⟨(), t1, (storeU32_ok_iff ..).mpr ht1,
        (bind_ok_iff ..).mpr ⟨(), t2, (storeU8_ok_iff ..).mpr ht2, (bind_ok_iff ..).mpr ⟨(), t3, (storeU16_ok_iff ..).mpr ht3, (storeU64_ok_iff ..).mpr ht4⟩⟩⟩)).2.2 x
        fun h => hDisj ⟨h.1, Nat.lt_of_lt_of_le h.2 (by omega)⟩
      rw [ht4Eq]; exact hZW x (by rw [u64_add_0]; have : (MktOff.size >>> 3).toNat * 8 = 464 := (by decide); rw [this]; exact hDisj)
    rw [hEq, ht5Eq, readPubkey_writePubkey_same t4 (mData + MktOff.dex) _ (by rw [h16]; omega), hkDexEq]
  exact ⟨hMemOut, h32_0, h4_st, hMidEq, hDexEq,
    hZeroOff MktOff.oiLong (by decide) (Or.inl (by decide)), hZeroOff MktOff.oiShort (by decide) (Or.inl (by decide)),
    hZeroOff MktOff.rawBasisLong (by decide) (Or.inl (by decide)), hZeroOff MktOff.rawBasisShort (by decide) (Or.inl (by decide)),
    hZeroOff MktOff.activeLegs (by decide) (Or.inr (Or.inl (by decide))), hZeroOff MktOff.realizedPool (by decide) (Or.inl (by decide)),
    hZeroOff MktOff.insurance (by decide) (Or.inl (by decide)), hZeroOff MktOff.buffer (by decide) (Or.inr (Or.inr (Or.inr (by decide)))),
    hZeroOff MktOff.rewardAccrued (by decide) (Or.inr (Or.inr (Or.inl (by decide)))), hZeroOff MktOff.totalPosPnl (by decide) (Or.inl (by decide))⟩

private theorem op2_post_cfg_core
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c)
    {sPost : SvmState} (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    {dPre mPre : ChainAcct} (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h3 : 3 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false)
    (hdPre : c.accts (metas[0]'h0).key = some dPre) (hdOwn : dPre.owner = df.percProgId)
    (hdSz : dPre.data.size = DexOff.size.toNat) (hdMag : acctMagic dPre = MAGIC_DEX)
    (hdSpan : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)).toNat ∧
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)).toNat + DexOff.size.toNat < 2 ^ 64)
    (hWrt0 : metaIsWritable metas (metas[0]'h0).key = true) (hWrt1 : metaIsWritable metas (metas[1]'h1).key = true)
    (hmPre : c.accts (metas[1]'h1).key = some mPre) (hmOwn : mPre.owner = df.percProgId)
    (hmSz : mPre.data.size = MktOff.size.toNat) (hmMag : acctMagic mPre = 0)
    (fundingCfg : UInt64) (maxFrontBps : UInt16)
    (hRun : (do
      let sPre := serializeTx c metas signers ix df.percProgId
      let specs := txAccSpecs c metas signers
      let ixPtr := (afterAccsPtr ACC_MEM_LO specs + 8 : Ptr)
      let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
      let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
      let initPrice := sPre.readU64 (ixPtr + 1)
      let imBps := sPre.readU64 (ixPtr + 9)
      let mmBps := sPre.readU64 (ixPtr + 17)
      let liqFeeBps := sPre.readU64 (ixPtr + 25)
      let tradeFeeBps := sPre.readU64 (ixPtr + 33)
      let maxMoveBps := sPre.readU64 (ixPtr + 41)
      let maxOi := sPre.readU64 (ixPtr + 49)
      let maxStaleness := sPre.readU64 (ixPtr + 65)
      let minMm := sPre.readU64 (ixPtr + 73)
      SolanaM.require (minMm > 0) PErr.invalidParams
      SolanaM.require (maxFrontBps.toUInt64 <= BPS_DEN) PErr.invalidParams
      if tradeFeeBps > 0 then
        SolanaM.require (UInt64.ofNat ix.size >= 113) PErr.invalidParams
        SolanaM.require (!(← Program.pubkeyIsZero (ixPtr + 81))) PErr.invalidParams
      SolanaM.require (initPrice > 0 && initPrice <= MAX_PRICE) PErr.invalidParams
      SolanaM.require (maxStaleness >= 1 && maxStaleness <= MAX_STALENESS) PErr.invalidParams
      SolanaM.require (mmBps > 0 && mmBps < imBps && imBps <= BPS_DEN) PErr.invalidParams
      SolanaM.require (liqFeeBps <= mmBps && maxMoveBps <= 1500) PErr.invalidParams
      let k5MoveBps := 5 * maxMoveBps + (maxMoveBps * maxMoveBps * 12 + 9999) / 10000
      let liqAtP5 := liqFeeBps + (liqFeeBps * k5MoveBps + 9999) / 10000
      SolanaM.require ((← checkedAdd64 k5MoveBps liqAtP5) <= mmBps &&
                       (← checkedAdd64 mmBps maxMoveBps) <= imBps) PErr.invalidParams
      SolanaM.require (tradeFeeBps <= 1000 && maxOi > 0 && maxOi <= MAX_OI) PErr.invalidParams
      Program.checkFundingCfg fundingCfg
      let initNot ← Math.mulDiv64Ceil maxOi initPrice POS_SCALE
      SolanaM.require (initNot <= MAX_MKT_NOTIONAL) PErr.invalidParams
      let mid ← loadU64 dData DexOff.nextMarketId
      storeU64 dData DexOff.nextMarketId (← checkedAdd64 mid 1)
      Program.zeroWordsLoop mData 0 (MktOff.size >>> 3)
      storeU32 mData MktOff.magic MAGIC_MARKET
      storeU8 mData MktOff.status STATUS_ACTIVE
      storeU16 mData MktOff.maxFrontBps maxFrontBps
      storeU64 mData MktOff.marketId mid
      LeanSVM.pubkeyCopy (mData + MktOff.dex) (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0))
      LeanSVM.pubkeyCopy (mData + MktOff.oracleAuth) (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3))
      storeU64 mData MktOff.markPrice initPrice
      storeU64 mData MktOff.lastOracleSlot (← Program.getClockSlot)
      storeU64 mData MktOff.maxStaleness maxStaleness
      storeU64 mData MktOff.imBps imBps
      storeU64 mData MktOff.mmBps mmBps
      storeU64 mData MktOff.liqFeeBps liqFeeBps
      storeU64 mData MktOff.tradeFeeBps tradeFeeBps
      storeU64 mData MktOff.maxMoveBps maxMoveBps
      storeU64 mData MktOff.maxOi maxOi
      storeU64 mData MktOff.adlLong ADL_ONE
      storeU64 mData MktOff.adlShort ADL_ONE
      storeU64 mData MktOff.kLong K_ZERO
      storeU64 mData MktOff.kShort K_ZERO
      storeU64 mData MktOff.minMm minMm
      if UInt64.ofNat ix.size >= 113 then LeanSVM.pubkeyCopy (mData + MktOff.rewardRecipient) (ixPtr + 81)
      storeU64 mData MktOff.fundingCfg fundingCfg
      if UInt64.ofNat ix.size >= 155 then LeanSVM.pubkeyCopy (mData + MktOff.insuranceAuth) (ixPtr + 123)
      if UInt64.ofNat ix.size >= 187 then LeanSVM.pubkeyCopy (mData + MktOff.bufferAuth) (ixPtr + 155))
      (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainDexLifecycleInv df pflKeys (commitTx c metas signers sPost) ∧
    ((metas[0]'h0).key = df.dexKey → ∃ mPost, (commitTx c metas signers sPost).accts (metas[1]'h1).key = some mPost ∧
      isLiveMktAcct df.percProgId mPost ∧ acctMktDex mPost = df.dexKey ∧ acctMktStatus mPost = STATUS_ACTIVE) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  have hSp0 : StackRoom sPre 128 := ⟨by change 128 ≤ STACK_MEM_HI.toNat; decide, Nat.le_refl _⟩
  let k0 := (metas[0]'h0).key; let k1 := (metas[1]'h1).key
  let p0 := accPtr ACC_MEM_LO specs 0; let p1 := accPtr ACC_MEM_LO specs 1; let p3 := accPtr ACC_MEM_LO specs 3
  let dData := AccountView.dataPtr p0; let mData := AccountView.dataPtr p1
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hI3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
  have hOr0 : c.acctOrEmpty k0 = dPre := by unfold Chain.acctOrEmpty; rw [hdPre]
  have hOr1 : c.acctOrEmpty k1 = mPre := by unfold Chain.acctOrEmpty; rw [hmPre]
  have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hOrSz0 : (c.acctOrEmpty k0).data.size = 136 := by rw [hOr0, hdSz]; rfl
  have hOrSz1 : (c.acctOrEmpty k1).data.size = 464 := by rw [hOr1, hmSz]; rfl
  have hHi0 : p0.toNat + 88 + 136 + 10240 < 2 ^ 64 := by have := hI0.2.1; rw [hOrSz0, hMaxP] at this; exact this
  have hHi1 : p1.toNat + 88 + 464 + 10240 < 2 ^ 64 := by have := hI1.2.1; rw [hOrSz1, hMaxP] at this; exact this
  have hPD0 : dData.toNat = p0.toNat + 88 := dataPtr_toNat_of_lt (a := p0) (by dsimp only [p0, specs] at hHi0 ⊢; omega)
  have hPD1 : mData.toNat = p1.toNat + 88 := dataPtr_toNat_of_lt (a := p1) (by dsimp only [p1, specs] at hHi1 ⊢; omega)
  have hdV : DexPtrValid (AccountView.dataPtr p0) := ⟨hdSpan.1, hdSpan.2⟩
  have hmV : MktPtrValid (AccountView.dataPtr p1) :=
    ⟨by have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := (by decide); have := hI1.1; dsimp only [mData, p1, specs] at hPD1 hHi1 ⊢; omega,
     by dsimp only [mData, p1, specs] at hPD1 hHi1 ⊢; rw [hPD1]; have : MktOff.size.toNat = 464 := rfl; omega⟩
  let ixPtr := (afterAccsPtr ACC_MEM_LO specs + 8 : Ptr)
  let initPrice := sPre.readU64 (ixPtr + 1)
  let imBps := sPre.readU64 (ixPtr + 9)
  let mmBps := sPre.readU64 (ixPtr + 17)
  let liqFeeBps := sPre.readU64 (ixPtr + 25)
  let tradeFeeBps := sPre.readU64 (ixPtr + 33)
  let maxMoveBps := sPre.readU64 (ixPtr + 41)
  let maxOi := sPre.readU64 (ixPtr + 49)
  let maxStaleness := sPre.readU64 (ixPtr + 65)
  let minMm := sPre.readU64 (ixPtr + 73)
  have ⟨_, hRun⟩ := bind_require_ok hRun; have ⟨_, hRun⟩ := bind_require_ok hRun
  have hRun : (do
      SolanaM.require (initPrice > 0 && initPrice <= MAX_PRICE) PErr.invalidParams
      SolanaM.require (maxStaleness >= 1 && maxStaleness <= MAX_STALENESS) PErr.invalidParams
      SolanaM.require (mmBps > 0 && mmBps < imBps && imBps <= BPS_DEN) PErr.invalidParams
      SolanaM.require (liqFeeBps <= mmBps && maxMoveBps <= 1500) PErr.invalidParams
      let k5MoveBps := 5 * maxMoveBps + (maxMoveBps * maxMoveBps * 12 + 9999) / 10000
      let liqAtP5 := liqFeeBps + (liqFeeBps * k5MoveBps + 9999) / 10000
      SolanaM.require ((← checkedAdd64 k5MoveBps liqAtP5) <= mmBps &&
                       (← checkedAdd64 mmBps maxMoveBps) <= imBps) PErr.invalidParams
      SolanaM.require (tradeFeeBps <= 1000 && maxOi > 0 && maxOi <= MAX_OI) PErr.invalidParams
      Program.checkFundingCfg fundingCfg
      let initNot ← Math.mulDiv64Ceil maxOi initPrice POS_SCALE
      SolanaM.require (initNot <= MAX_MKT_NOTIONAL) PErr.invalidParams
      let mid ← loadU64 dData DexOff.nextMarketId
      storeU64 dData DexOff.nextMarketId (← checkedAdd64 mid 1)
      Program.zeroWordsLoop mData 0 (MktOff.size >>> 3)
      storeU32 mData MktOff.magic MAGIC_MARKET
      storeU8 mData MktOff.status STATUS_ACTIVE
      storeU16 mData MktOff.maxFrontBps maxFrontBps
      storeU64 mData MktOff.marketId mid
      LeanSVM.pubkeyCopy (mData + MktOff.dex) (AccountView.keyPtr p0)
      LeanSVM.pubkeyCopy (mData + MktOff.oracleAuth) (AccountView.keyPtr p3)
      storeU64 mData MktOff.markPrice initPrice
      storeU64 mData MktOff.lastOracleSlot (← Program.getClockSlot)
      storeU64 mData MktOff.maxStaleness maxStaleness
      storeU64 mData MktOff.imBps imBps
      storeU64 mData MktOff.mmBps mmBps
      storeU64 mData MktOff.liqFeeBps liqFeeBps
      storeU64 mData MktOff.tradeFeeBps tradeFeeBps
      storeU64 mData MktOff.maxMoveBps maxMoveBps
      storeU64 mData MktOff.maxOi maxOi
      storeU64 mData MktOff.adlLong ADL_ONE
      storeU64 mData MktOff.adlShort ADL_ONE
      storeU64 mData MktOff.kLong K_ZERO
      storeU64 mData MktOff.kShort K_ZERO
      storeU64 mData MktOff.minMm minMm
      if UInt64.ofNat ix.size >= 113 then LeanSVM.pubkeyCopy (mData + MktOff.rewardRecipient) (ixPtr + 81)
      storeU64 mData MktOff.fundingCfg fundingCfg
      if UInt64.ofNat ix.size >= 155 then LeanSVM.pubkeyCopy (mData + MktOff.insuranceAuth) (ixPtr + 123)
      if UInt64.ofNat ix.size >= 187 then LeanSVM.pubkeyCopy (mData + MktOff.bufferAuth) (ixPtr + 155)) sPre = .ok () sPost := by
    by_cases hTF : (serializeTx c metas signers ix df.percProgId).readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + 33) > 0
    · simp only [hTF, ↓reduceIte] at hRun
      have ⟨_, hRun⟩ := bind_require_ok hRun
      rcases bind_pureM_ok (pureM_prog_pubkeyIsZero _) hRun with ⟨_, _, hRun⟩
      exact (bind_require_ok hRun).2
    · simp only [hTF, ↓reduceIte] at hRun; exact hRun
  have ⟨_, hRun⟩ := bind_require_ok hRun; have ⟨_, hRun⟩ := bind_require_ok hRun
  have ⟨_, hRun⟩ := bind_require_ok hRun; have ⟨_, hRun⟩ := bind_require_ok hRun
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hRun with ⟨_, _, hRun⟩
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hRun with ⟨_, _, hRun⟩
  have ⟨_, hRun⟩ := bind_require_ok hRun; have ⟨_, hRun⟩ := bind_require_ok hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sC, hC, hRun⟩
  have hsC : sC = sPre := by
    unfold Program.checkFundingCfg at hC
    rcases ite_sol_cases hC with hC | hC
    · dsimp only at hC; exact ((require_ok_iff ..).mp hC).2
    · rw [pure_ok_iff] at hC; exact hC.2
  subst sC
  rcases (bind_ok_iff ..).mp hRun with ⟨initNot, sN, hMulN, hRun⟩
  have ⟨_, _, _, _, _, hStN, hAccN, _, _⟩ := MathSpecs.mulDiv64Ceil_full_spec _ _ POS_SCALE initNot sPre sN (hSp0.mono (by omega)) hMulN
  have ⟨_, hRun⟩ := bind_require_ok hRun; have hRun := bind_loadU64_ok hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨mid1, sAdd, hAddM, hRun⟩
  rcases (checkedAdd64_ok_iff _ _ _ _ _).mp hAddM with ⟨hMidOv, hMid1Eq, hMid1Nat, hSAddEq⟩
  rw [hSAddEq] at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, s1, hs1, hWriteM⟩; rw [storeU64_ok_iff] at hs1
  have hSp1 : StackRoom s1 48 := by have := hStN.room_after (need := 48) (hSp0.mono (by omega)); unfold StackRoom at this ⊢; rw [hs1]; exact this
  have hDisj01 : p0.toNat + 88 + (c.acctOrEmpty k0).data.size + ABI.maxPermittedDataIncrease.toNat ≤ p1.toNat ∨
      p1.toNat + 88 + (c.acctOrEmpty k1).data.size + ABI.maxPermittedDataIncrease.toNat ≤ p0.toNat :=
    serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 h1 (by omega) hnd0 hnd1
  have hDisjD : spansDisjoint mData 464 (AccountView.keyPtr p0) 32 := by
    have hK0 : (AccountView.keyPtr p0).toNat = p0.toNat + 8 := keyPtr_toNat_of_lt (a := p0) (by dsimp only [p0, specs]; have := hI0.2.1; omega)
    have h0L : ACC_MEM_LO.toNat ≤ p0.toNat := hI0.1
    have h0R : p0.toNat + 88 + (c.acctOrEmpty k0).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI0.2.1
    have h1L : ACC_MEM_LO.toNat ≤ p1.toNat := hI1.1
    have h1R : p1.toNat + 88 + (c.acctOrEmpty k1).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI1.2.1
    unfold spansDisjoint; have : (464 : UInt64).toNat = 464 := rfl; have : (32 : UInt64).toNat = 32 := rfl
    rcases hDisj01 with hL | hR
    · right; rw [hK0, hPD1]; omega
    · left; rw [hK0, hPD1]; omega
  have hIxOffNW : ∀ (off : UInt64), UInt64.ofNat ix.size ≥ off + 32 → off.toNat + 32 < 2 ^ 64 →
      (afterAccsPtr ACC_MEM_LO specs + 8 + off).toNat + 32 ≤ 2 ^ 64 := fun off hGe hOffNW => by
    have hA : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat =
        ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length :=
      hv.accPtr_toNat (Nat.le_refl (txAccSpecs c metas signers).length)
    have hOffLe := accOffsetNat_le_total (accs := txAccSpecs c metas signers) (Nat.le_refl (txAccSpecs c metas signers).length)
    have hNWv := hv.noWrap
    have hIxSz : (UInt64.ofNat ix.size).toNat = ix.size := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hB.2.2; omega)]
    have hGeN : off.toNat + 32 ≤ ix.size := by
      have h1' := UInt64.le_iff_toNat_le.mp hGe; rw [hIxSz, ptr_add (b := off) 32 32 (by omega)] at h1'; exact h1'
    have hAdd1 := ptr_add (b := afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)) 8 8 (by omega)
    have hAdd2 := u64_add_toNat_noWrap (a := afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) (b := off) (by omega)
    dsimp only [specs]; omega
  have hK0NW : (AccountView.keyPtr p0).toNat + 32 ≤ 2 ^ 64 := by dsimp only [p0, specs]; rw [keyPtr_toNat_of_lt (by have := hI0.2.1; omega)]; have := hI0.2.1; omega
  have hK3NW : (AccountView.keyPtr p3).toNat + 32 ≤ 2 ^ 64 := by dsimp only [p3, specs]; rw [keyPtr_toNat_of_lt (by have := hI3.2.1; omega)]; have := hI3.2.1; omega
  obtain ⟨hWMOut, hM32_0, hM4, hMMid, hMDex, hMOiL, hMOiS, hMRBL, hMRBS, hMAL, hMRP, hMI, hMB, hMRew, hMTP⟩ :=
    op2_writeMkt_core hmV hSp1 hDisjD hK0NW hK3NW
      (fun h => hIxOffNW 81 h (by decide)) (fun h => hIxOffNW 123 h (by decide)) (fun h => hIxOffNW 155 h (by decide)) hWriteM
  have hD72NW : (dData + DexOff.nextMarketId).toNat + 8 ≤ 2 ^ 64 := by rw [ptr_add (b := dData) DexOff.nextMarketId 72 (by rw [hPD0]; dsimp only [p0, specs] at hHi0 ⊢; omega), hPD0]; dsimp only [p0, specs] at hHi0 ⊢; omega
  have hMemOut : ∀ x : UInt64, ¬ (x.toNat < STACK_MEM_HI.toNat) →
      ¬ inSpan (dData + DexOff.nextMarketId) 8 x → ¬ inSpanNat mData 464 x → sPost.mem x = sPre.mem x := fun x hNSt hND hNM => by
    rw [hWMOut x (fun h => h.elim hNSt hNM), hs1, mem_writeU64_outside_span _ _ x _ hD72NW hND, hAccN x hNSt]
  have hMemDirty : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length), ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        (fun k => k = k0 ∨ k = k1) (metas[i]'hi).key → ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = sPre.mem x := fun x hx hNo =>
    hMemOut x (by have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := (by decide); omega)
      (fun hin => hNo 0 h0 hnd0 (Or.inl rfl) (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (off := DexOff.nextMarketId) (w := 8) (by rw [hOrSz0]; decide) hin))
      (fun hin => hNo 1 h1 hnd1 (Or.inr rfl) (by unfold inSlotFull inSpanNat; rw [hOrSz1]; unfold inSpanNat at hin; dsimp only [mData, p1, specs] at hin hHi1 hPD1 ⊢; rw [hPD1] at hin; omega))
  have hHdr01 : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j = 0 ∨ j = 1 → ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO specs j) x → sPost.mem x = sPre.mem x := fun j hj hnd h01 x hx => by
    let pj := accPtr ACC_MEM_LO specs j
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
    have hIj1 : ACC_MEM_LO.toNat ≤ pj.toNat := hIj.1
    have hIj2 : pj.toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hIj.2.1
    have h40 : (pj + 40).toNat = pj.toNat + 40 := ptr_add (b := pj) 40 40 (by omega)
    have h80 : (pj + 80).toNat = pj.toNat + 80 := ptr_add (b := pj) 80 80 (by omega)
    have hNSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := by
      have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := (by decide)
      dsimp only [inSlotOwnerDataLen, inSpanNat] at hx; rcases hx with h | h <;> (first | rw [h40] at h | rw [h80] at h) <;> dsimp only [pj, specs] at h hIj1 <;> omega
    have hInFull : inSlotFull pj (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
      dsimp only [inSlotOwnerDataLen, inSpanNat] at hx; dsimp only [inSlotFull, inSpanNat]; rcases hx with h | h <;> (first | rw [h40] at h | rw [h80] at h) <;> dsimp only [pj, specs] at h hIj2 ⊢ <;> omega
    rcases h01 with rfl | rfl
    · exact hMemOut x hNSt (fun hd => by
        dsimp only [inSpan] at hd; rw [ptr_add (b := dData) DexOff.nextMarketId 72 (by rw [hPD0]; dsimp only [p0, specs] at hHi0 ⊢; omega)] at hd
        dsimp only [inSlotOwnerDataLen, inSpanNat] at hx; have : (8 : UInt64).toNat = 8 := rfl
        rcases hx with h | h <;> (first | rw [h40] at h | rw [h80] at h) <;> (dsimp only [dData, p0, pj, specs] at hPD0 hd h ⊢; rw [hPD0] at hd; omega))
        (fun hm => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h0 (by decide) hnd1 hnd0
          hInFull
          (by dsimp only [inSlotFull, inSpanNat]; change (c.acctOrEmpty k1).data.size = 464 at hOrSz1; rw [hOrSz1]
              dsimp only [inSpanNat] at hm; dsimp only [mData, p1, specs] at hm hPD1 hHi1 ⊢; rw [hPD1] at hm; omega))
    · exact hMemOut x hNSt (fun hd => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h1 (by decide) hnd0 hnd1
          hInFull
          (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (off := DexOff.nextMarketId) (w := 8) (by rw [hOrSz0]; decide) hd))
        (fun hm => by
          dsimp only [inSlotOwnerDataLen, inSpanNat] at hx; dsimp only [inSpanNat] at hm
          rcases hx with h | h <;> (first | rw [h40] at h | rw [h80] at h) <;> (dsimp only [mData, p1, pj, specs] at hPD1 hm hHi1 h ⊢; rw [hPD1] at hm; omega))
  obtain ⟨dPost, hdPost, hdPOwn, hdPSz, _, _, _, hdPU32, hdPU64, _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId
    sPost k0 dPre hB hdPre 0 h0 rfl hnd0 hWrt0 (fun x hx => hHdr01 0 h0 hnd0 (Or.inl rfl) x (Or.inl hx)) (fun x hx => hHdr01 0 h0 hnd0 (Or.inl rfl) x (Or.inr hx))
  obtain ⟨mPost, hmPost, hmPOwn, hmPSz, _, hmPByte, _, hmPU32, hmPU64, hmPPk⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId
    sPost k1 mPre hB hmPre 1 h1 rfl hnd1 hWrt1 (fun x hx => hHdr01 1 h1 hnd1 (Or.inr rfl) x (Or.inl hx)) (fun x hx => hHdr01 1 h1 hnd1 (Or.inr rfl) x (Or.inr hx))
  have hDisj0Data : ∀ (o w : UInt64), o.toNat + w.toNat ≤ 136 → ∀ x, inSpan (dData + o) w x → ¬ inSpanNat mData 464 x := fun o w ho x hx hm => by
    have hIn0 := slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (off := o) (w := w) (by rw [hOrSz0]; exact ho) hx
    have hIn1 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (c.acctOrEmpty (metas[1]'h1).key).data.size x := by
      dsimp only [inSlotFull, inSpanNat]; change (c.acctOrEmpty k1).data.size = 464 at hOrSz1; rw [hOrSz1]
      dsimp only [inSpanNat] at hm; dsimp only [mData, p1, specs] at hm hPD1 hHi1 ⊢; rw [hPD1] at hm; omega
    exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h1 (by decide) hnd0 hnd1 hIn1 hIn0
  have hDt0Eq : (c.acctOrEmpty (metas[0]'h0).key).data = dPre.data := by rw [hOr0]
  have hDOutU64 : ∀ o : UInt64, o.toNat + 8 ≤ 136 → (o.toNat + 8 ≤ 72 ∨ 80 ≤ o.toNat) →
      byteArrayReadU64 dPost.data o.toNat = byteArrayReadU64 dPre.data o.toNat := fun o ho hOut => by
    have he : byteArrayReadU64 dPost.data o.toNat = sPost.readU64 (dData + o) := by
      simpa [dData, p0, specs] using hdPU64 o.toNat (by rw [hdSz]; exact ho)
    have hEq : sPost.readU64 (dData + o) = sPre.readU64 (dData + o) :=
      hdV.memEqOutside_readU64 (R := fun x => inSpan (dData + DexOff.nextMarketId) 8 x ∨ inSpanNat mData 464 x) ho
        (fun x hNot => hMemOut x (fun h => hNot (Or.inl h)) (fun h => hNot (Or.inr (Or.inl h))) (fun h => hNot (Or.inr (Or.inr h))))
        (fun x hx hr => hr.elim
          (fun hd => spanValid_field_disj hdV ho (by decide) (by unfold FieldSpan.disjoint; dsimp only; simp only [Bool.or_eq_true, decide_eq_true_eq]; have : DexOff.nextMarketId.toNat = 72 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega) hx hd)
          (fun hm => hDisj0Data o 8 ho x hx hm))
    have hr : sPre.readU64 (dData + o) = byteArrayReadU64 dPre.data o.toNat := by
      have ht := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 (off := o.toNat) (by rw [hOr0, hdSz]; exact ho)
      have hoNat : UInt64.ofNat o.toNat = o := UInt64.ofNat_toNat
      rw [hDt0Eq, hoNat] at ht; exact ht
    rw [he, hEq, hr]
  have hLDPost : isLiveDexAcct df.percProgId dPost :=
    ⟨hdPOwn.trans hdOwn, hdPSz.trans hdSz, by
      unfold acctMagic
      have h0u : byteArrayReadU32 dPost.data 0 = sPost.readU32 (dData + 0) := by simpa [dData, p0, specs] using hdPU32 0 (by rw [hdSz]; decide)
      have h0nw : (dData + 0).toNat + 4 ≤ 2 ^ 64 := by rw [u64_add_0, hPD0]; dsimp only [p0, specs] at hHi0 ⊢; omega
      have hEq : sPost.readU32 (dData + 0) = sPre.readU32 (dData + 0) := readU32_eq_of_memEqRange h0nw fun x hx =>
        hMemOut x (by have hLo := slot_span_lo_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOrSz0]; decide) hx
                      have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
                      omega)
          (spanValid_field_disj hdV (off1 := 0) (w1 := 4) (by decide) (by decide) (by decide) hx) (hDisj0Data 0 4 (by decide) x hx)
      have hr : sPre.readU32 (dData + 0) = byteArrayReadU32 dPre.data 0 := by
        have ht := serializeTx_slot_readU32 c metas signers ix df.percProgId hB h0 hnd0 (off := 0) (by rw [hOr0, hdSz]; decide)
        rw [hDt0Eq] at ht; exact ht
      rw [h0u, hEq, hr]; exact hdMag⟩
  have hMagM' : acctMagic mPost = MAGIC_MARKET := by
    unfold acctMagic
    have h0u : byteArrayReadU32 mPost.data 0 = sPost.readU32 (mData + 0) := by simpa [mData, p1, specs] using hmPU32 0 (by rw [hmSz]; decide)
    rw [h0u, hM32_0]
  have hK0S1 : readPubkey s1 (AccountView.keyPtr p0) = k0 := by
    have hEq : readPubkey s1 (AccountView.keyPtr p0) = readPubkey sPre (AccountView.keyPtr p0) :=
      readPubkey_eq_of_memEqRange hK0NW fun x hx => by
        have hNSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := by
          have hStLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
          have hK0 : (AccountView.keyPtr p0).toNat = p0.toNat + 8 := keyPtr_toNat_of_lt (a := p0) (by dsimp only [p0, specs] at hHi0 ⊢; omega)
          have h0L := hI0.1; unfold inSpan at hx; dsimp only [p0, specs] at hK0 h0L hx ⊢; omega
        have hND : ¬ inSpan (dData + DexOff.nextMarketId) 8 x := by
          have hK0 : (AccountView.keyPtr p0).toNat = p0.toNat + 8 := keyPtr_toNat_of_lt (a := p0) (by dsimp only [p0, specs] at hHi0 ⊢; omega)
          have h72 : (dData + DexOff.nextMarketId).toNat = dData.toNat + 72 := ptr_add (b := dData) DexOff.nextMarketId 72 (by rw [hPD0]; dsimp only [p0, specs] at hHi0 ⊢; omega)
          have : (8 : UInt64).toNat = 8 := rfl; have : (32 : UInt64).toNat = 32 := rfl
          unfold inSpan at hx ⊢; rw [hK0] at hx; rw [h72, hPD0]; omega
        rw [hs1, mem_writeU64_outside_span _ _ x _ hD72NW hND, hAccN x hNSt]
    exact hEq.trans hI0.2.2.2.1
  have hMDex' : acctMktDex mPost = k0 := by
    unfold acctMktDex
    have hpk : byteArrayReadPubkey mPost.data MktOff.dex.toNat = readPubkey sPost (mData + MktOff.dex) := by
      simpa [mData, p1, specs] using hmPPk MktOff.dex.toNat (by rw [hmSz]; decide)
    rw [hpk, hMDex, hK0S1]
  have hMSt' : acctMktStatus mPost = STATUS_ACTIVE := by
    unfold acctMktStatus; have : MktOff.status.toNat = 4 := rfl; rw [this, hmPByte 4 (by rw [hmSz]; decide)]; exact hM4
  have hMU64Post : ∀ o : UInt64, o.toNat + 8 ≤ 464 → byteArrayReadU64 mPost.data o.toNat = sPost.readU64 (mData + o) := fun o ho => by
    simpa [mData, p1, specs] using hmPU64 o.toNat (by rw [hmSz]; exact ho)
  have hMidPre : sN.readU64 (dData + DexOff.nextMarketId) = acctDexNextMarketId dPre := by
    have hEq : sN.readU64 (dData + DexOff.nextMarketId) = sPre.readU64 (dData + DexOff.nextMarketId) :=
      readU64_eq_of_memEqRange hD72NW fun x hx =>
        hAccN x (by have hLo := slot_span_lo_in_full (progId := df.percProgId) hB h0 hnd0 (off := DexOff.nextMarketId) (w := 8) (by rw [hOrSz0]; decide)
                      (by simpa [dData, p0, specs] using hx)
                    have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
                    omega)
    have hr : sPre.readU64 (dData + DexOff.nextMarketId) = byteArrayReadU64 dPre.data DexOff.nextMarketId.toNat := by
      have ht := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 (off := DexOff.nextMarketId.toNat) (by rw [hOr0, hdSz]; decide)
      have h72Nat : UInt64.ofNat DexOff.nextMarketId.toNat = DexOff.nextMarketId := rfl
      rw [hDt0Eq, h72Nat] at ht; exact ht
    rw [hEq, hr]; rfl
  have hNxtMktPost : acctDexNextMarketId dPost = acctDexNextMarketId dPre + 1 := by
    unfold acctDexNextMarketId
    have he : byteArrayReadU64 dPost.data DexOff.nextMarketId.toNat = sPost.readU64 (dData + DexOff.nextMarketId) := by
      simpa [dData, p0, specs] using hdPU64 DexOff.nextMarketId.toNat (by rw [hdSz]; decide)
    have hEq : sPost.readU64 (dData + DexOff.nextMarketId) = s1.readU64 (dData + DexOff.nextMarketId) :=
      readU64_eq_of_memEqRange hD72NW fun x hx =>
        hWMOut x fun h => by
          rcases h with hS | hM
          · have hLo := slot_span_lo_in_full (progId := df.percProgId) hB h0 hnd0 (off := DexOff.nextMarketId) (w := 8) (by rw [hOrSz0]; decide) hx
            have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
            omega
          · exact hDisj0Data DexOff.nextMarketId 8 (by decide) x hx hM
    rw [he, hEq, hs1, SvmState.readU64_writeU64_same, hMid1Eq, hMidPre]; rfl
  have hMidPreLt : (acctDexNextMarketId dPre).toNat + 1 < 2 ^ 64 := by
    have : (1 : UInt64).toNat = 1 := rfl; rw [← hMidPre]; omega
  by_cases hDx : k0 = df.dexKey
  · have hCleanData := dirty_mem_clean_data hB (fun k => k = k0 ∨ k = k1) hMemDirty
    have hClean : ∀ k a, k ≠ df.dexKey → k ≠ k1 →
        (c.accts k = some a → a.owner = df.percProgId → acctMagic a ≠ 0 → (commitTx c metas signers sPost).accts k = some a) ∧
        ((commitTx c metas signers sPost).accts k = some a → a.owner = df.percProgId →
          (acctMagic a = MAGIC_MARKET ∨ acctMagic a = MAGIC_PORTFOLIO ∨ k = df.dexKey) → c.accts k = some a) := fun k a hnd hnk1 => by
      have hnd0' : ¬ (k = k0 ∨ k = k1) := by rintro (rfl | rfl); exact hnd hDx; exact hnk1 rfl
      refine ⟨fun hA _ _ => hCleanData.1 k a hnd0' hA, fun hP _ hMg => ?_⟩
      cases hPre : c.accts k with
      | some a0 => rw [hCleanData.1 k a0 hnd0' hPre] at hP; cases hP; rfl
      | none =>
        have hSz0 := hCleanData.2 k a hnd0' hPre hP
        rcases hMg with h | h | rfl
        · exact absurd h (by unfold acctMagic; simp [byteArrayReadU32, byteArrayRead, hSz0]; decide)
        · exact absurd h (by unfold acctMagic; simp [byteArrayReadU32, byteArrayRead, hSz0]; decide)
        · exact absurd rfl hnd
    have hNeDM : k1 ≠ df.dexKey := fun e => by rw [← hDx] at e; exact txAccSpecs_nonDup_key_ne c metas signers h0 h1 (by decide) hnd0 hnd1 e.symm
    have hNotLive0 : ∀ a, c.accts k1 = some a → a.owner = df.percProgId → acctMagic a = 0 := fun a hA _ => by rw [hmPre] at hA; cases hA; exact hmMag
    refine ⟨op2_createMarket_pres hInv hGlob' (hDx ▸ hdPre) ⟨hdOwn, hdSz, hdMag⟩ (hDx ▸ hdPost) hLDPost
      ⟨hNxtMktPost, hMidPreLt,
       hDOutU64 DexOff.totalResidual (by decide) (Or.inr (by decide)), hDOutU64 DexOff.totalInsurance (by decide) (Or.inr (by decide)),
       hDOutU64 DexOff.totalBuffer (by decide) (Or.inr (by decide)), hDOutU64 DexOff.totalRewards (by decide) (Or.inr (by decide)),
       hDOutU64 DexOff.totalCapital (by decide) (Or.inr (by decide))⟩
      hNeDM hNotLive0 hmPost ⟨hmPOwn.trans hmOwn, hmPSz.trans hmSz, hMagM'⟩ (hMDex'.trans hDx)
      ⟨by unfold acctMktMarketId; rw [hMU64Post MktOff.marketId (by decide), hMMid, hMidPre], hMSt',
       by unfold acctMktOiLong; rw [hMU64Post MktOff.oiLong (by decide), hMOiL],
       by unfold acctMktOiShort; rw [hMU64Post MktOff.oiShort (by decide), hMOiS],
       by unfold acctMktRawBasisLong; rw [hMU64Post MktOff.rawBasisLong (by decide), hMRBL],
       by unfold acctMktRawBasisShort; rw [hMU64Post MktOff.rawBasisShort (by decide), hMRBS],
       by unfold acctMktActiveLegs; rw [hMU64Post MktOff.activeLegs (by decide), hMAL],
       by unfold acctMktRealizedPool; rw [hMU64Post MktOff.realizedPool (by decide), hMRP],
       by unfold acctMktInsurance; rw [hMU64Post MktOff.insurance (by decide), hMI],
       by unfold acctMktBuffer; rw [hMU64Post MktOff.buffer (by decide), hMB],
       by unfold acctMktRewardAccrued; rw [hMU64Post MktOff.rewardAccrued (by decide), hMRew],
       by unfold acctMktTotalPosPnl; rw [hMU64Post MktOff.totalPosPnl (by decide), hMTP]⟩
      hClean,
      fun _ => ⟨mPost, hmPost, ⟨hmPOwn.trans hmOwn, hmPSz.trans hmSz, hMagM'⟩, hMDex'.trans hDx, hMSt'⟩⟩
  · have hEqData := dataEq_of_lamDirty_mem (df := df) hB (fun x => x = k0 ∨ x = k1) (fun _ => False) (fun x hx hDir _ => hMemDirty x hx hDir)
    have hmPre' : c.accts k1 = some mPre := hmPre
    have hNe1D : k1 ≠ df.dexKey := fun e => by obtain ⟨d0, hD0, hLD0, _⟩ := hInv.2.2.2.1; rw [← e] at hD0; rw [hmPre'] at hD0; cases hD0; exact absurd hmMag (by rw [hLD0.2.2]; decide)
    refine ⟨dexLifecycleInv_of_df_data_eq hInv hGlob' ?_ ?_ ?_, fun hk0 => absurd hk0 hDx⟩
    · intro k a hA hC
      by_cases hDk : k = k0 ∨ k = k1
      · exfalso; rcases hDk with hk0 | hk1
        · rw [hk0, hdPre] at hA; cases hA
          rcases hC with ⟨hL, _⟩ | ⟨hL, _⟩ | hCl | hkD
          · exact isLiveDexAcct_not_mkt ⟨hdOwn, hdSz, hdMag⟩ hL
          · exact isLiveDexAcct_not_pfl ⟨hdOwn, hdSz, hdMag⟩ hL
          · exact isLiveDexAcct_not_closed ⟨hdOwn, hdSz, hdMag⟩ hCl
          · exact hDx (hk0.symm.trans hkD)
        · rw [hk1, hmPre'] at hA; cases hA
          rcases hC with ⟨hL, _⟩ | ⟨hL, _⟩ | hCl | hkD
          · exact absurd hmMag (by rw [hL.2.2]; decide)
          · exact absurd hmMag (by rw [hL.2.2]; decide)
          · exact absurd hmMag (by rw [hCl.2.2]; decide)
          · exact hNe1D (hk1.symm.trans hkD)
      · exact hEqData.1 k a hDk hA
    · intro k a hA hO hM
      by_cases hDk : k = k0 ∨ k = k1
      · rcases hDk with hk0 | hk1
        · rw [hk0, hdPre] at hA; cases hA
          exact ⟨dPost, hk0 ▸ hdPost, hdPOwn.trans hO, by rw [hLDPost.2.2]; decide,
            fun _ => Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_mkt hLDPost (isLiveDexMktBool_eq_true_iff.mp h).1,
            fun _ => Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_pfl hLDPost (isLiveDexPflBool_eq_true_iff.mp h).1⟩
        · exfalso; rw [hk1, hmPre'] at hA; cases hA; exact hM hmMag
      · obtain ⟨a', hA', hO', hDt'⟩ := hEqData.1 k a hDk hA
        have he := acct_eq_data_fields (progId := df.percProgId) hO' hDt'
        exact ⟨a', hA', hO'.trans hO, he.magic.symm ▸ hM,
          fun hf => Bool.eq_false_iff.mpr fun ht => Bool.eq_false_iff.mp hf (let hp := isLiveDexMktBool_eq_true_iff.mp ht; isLiveDexMktBool_eq_true_iff.mpr ⟨he.liveMkt.mp hp.1, he.mktDex ▸ hp.2⟩),
          fun hf => Bool.eq_false_iff.mpr fun ht => Bool.eq_false_iff.mp hf (let hp := isLiveDexPflBool_eq_true_iff.mp ht; isLiveDexPflBool_eq_true_iff.mpr ⟨he.livePfl.mp hp.1, he.pflDex ▸ hp.2⟩)⟩
    · intro k a' hA' hC'
      by_cases hDk : k = k0 ∨ k = k1
      · exfalso; rcases hDk with hk0 | hk1
        · rw [hk0, hdPost] at hA'; cases hA'
          rcases hC' with ⟨hL, _⟩ | ⟨hL, _⟩ | hkD
          · exact isLiveDexAcct_not_mkt hLDPost hL
          · exact isLiveDexAcct_not_pfl hLDPost hL
          · exact hDx (hk0.symm.trans hkD)
        · rw [hk1, hmPost] at hA'; cases hA'
          rcases hC' with ⟨_, hD⟩ | ⟨hL, _⟩ | hkD
          · exact hDx (hMDex'.symm.trans hD)
          · exact isLiveMktAcct_not_pfl ⟨hmPOwn.trans hmOwn, hmPSz.trans hmSz, hMagM'⟩ hL
          · exact hNe1D (hk1.symm.trans hkD)
      · cases hPre : c.accts k with
        | some a => obtain ⟨a2, hA2, hO2, hD2⟩ := hEqData.1 k a hDk hPre; rw [hA2] at hA'; cases hA'; exact ⟨a, rfl, hO2.symm, hD2.symm⟩
        | none =>
          have hSz0 := hEqData.2 k a' hDk hPre hA'; obtain ⟨d0, hD0, _, _⟩ := hInv.2.2.2.1
          rcases hC' with ⟨hL, _⟩ | ⟨hL, _⟩ | rfl
          · exact absurd hL.2.1 (by rw [hSz0]; decide)
          · exact absurd hL.2.1 (by rw [hSz0]; decide)
          · rw [hD0] at hPre; cases hPre

theorem op2_dispatch_pres
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c)
    {sPost : SvmState} (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    (hRun : Program.handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainDexLifecycleInv df pflKeys (commitTx c metas signers sPost) ∧
    (0 < metas.length ∧ 1 < metas.length ∧
      ∀ (h0 : 0 < metas.length) (h1 : 1 < metas.length),
        (metas[0]'h0).key = df.dexKey → ∃ mPost, (commitTx c metas signers sPost).accts (metas[1]'h1).key = some mPost ∧
          isLiveMktAcct df.percProgId mPost ∧ acctMktDex mPost = df.dexKey ∧ acctMktStatus mPost = STATUS_ACTIVE) := by
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  unfold Program.handleCreateMarket at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨⟨dex, mkt, mint, auth, ixSl, progId⟩, _, hP, hRun⟩
  obtain ⟨rfl, hLen4, rfl, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, _, hnd3⟩ := hv.parseStrict4_ok hP
  have hMLen : 4 ≤ metas.length := by rw [← txAccSpecs_length c metas signers]; exact hLen4
  obtain ⟨h0, h1, h3⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 3 < metas.length := ⟨by omega, by omega, by omega⟩
  have ⟨_, hRun⟩ := bind_require_ok hRun
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hChk0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkFreshAccount _ _ _) hRun with ⟨_, hChk1, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, _, hRun⟩
  obtain ⟨dPre, hdPre, hdOwn, hdSz, hdMag, hdSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hChk0
  obtain ⟨hWrt1, mPre, hmPre, hmOwn, hmSz, hmMag⟩ := slot_checked_fresh4 hB h1 hnd1 (by decide) hChk1
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hW0).1
  have hRun := bind_loadU64_ok hRun; have hRun := bind_loadU64_ok hRun; have hRun := bind_loadU64_ok hRun
  have hRun := bind_loadU64_ok hRun; have hRun := bind_loadU64_ok hRun; have hRun := bind_loadU64_ok hRun
  have hRun := bind_loadU64_ok hRun; have hRun := bind_loadU64_ok hRun; have hRun := bind_loadU64_ok hRun
  rcases do_if_val_jp_ok hRun with ⟨_, s121, h121, hRun⟩
  have rfl121 : s121 = serializeTx c metas signers ix df.percProgId := by
    split at h121
    · exact PureM.loadU64 _ _ _ _ _ h121
    · exact ((pure_ok_iff ..).mp h121).2
  subst s121
  rcases do_if_val_jp_ok hRun with ⟨_, s123, h123, hRun⟩
  have rfl123 : s123 = serializeTx c metas signers ix df.percProgId := by
    split at h123
    · exact PureM.loadU16 _ _ _ _ _ h123
    · exact ((pure_ok_iff ..).mp h123).2
  subst s123
  have hCore := op2_post_cfg_core hB hInv hGlob' h0 h1 h3 hnd0 hnd1 hnd3 hdPre hdOwn hdSz hdMag hdSpan hWrt0 hWrt1 hmPre hmOwn hmSz hmMag _ _ hRun
  exact ⟨hCore.1, h0, h1, fun _ _ => hCore.2⟩

theorem op0_post_freeze_facts
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) {sPost : SvmState}
    (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length)
    (h3 : 3 < metas.length) (h4 : 4 < metas.length) (h5 : 5 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false)
    (hnd4 : ((txAccSpecs c metas signers)[4]'(by rw [txAccSpecs_length]; exact h4)).isDup = false)
    (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false)
    {dPre : ChainAcct} (hdPre : c.accts (metas[0]'h0).key = some dPre) (hdSz : dPre.data.size = 136)
    (hWrt0 : metaIsWritable metas (metas[0]'h0).key = true) (hWrt3 : metaIsWritable metas (metas[3]'h3).key = true)
    (hChkTok : accKey (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) = splTokenProgId)
    (hChkSys : accKey (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) = systemProgId)
    (vaultBump decimals allowFreeze : UInt8) (rentLamports : UInt64)
    (hRun : (do
      let curLam ← AccountView.lamports (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)
      if curLam < rentLamports then
        CPI.systemTransfer (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (rentLamports - curLam)
      CPI.systemAllocateSigned (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)
        165 TAG_DEX_VAULT (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) vaultBump
      CPI.systemAssignSigned (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)
        (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)) TAG_DEX_VAULT
        (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) vaultBump
      CPI.tokenInitializeAccount3 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3))
      let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
      Program.zeroWordsLoop dData 0 (DexOff.size >>> 3)
      storeU32 dData DexOff.magic MAGIC_DEX
      storeU8 dData DexOff.vaultBump vaultBump
      storeU8 dData DexOff.decimals decimals
      storeU8 dData DexOff.allowFreeze allowFreeze
      LeanSVM.pubkeyCopy (dData + DexOff.quoteMint) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
      LeanSVM.pubkeyCopy (dData + DexOff.vaultPda) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3))
      storeU64 dData DexOff.nextMarketId 1) (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    let k0 := (metas[0]'h0).key; let k3 := (metas[3]'h3).key
    (∀ a2, (commitTx c metas signers sPost).accts k0 = some a2 → a2.data.size = 136) ∧
    (∀ a2, (commitTx c metas signers sPost).accts k3 = some a2 → a2.data.size = 165) ∧
    (c.acctOrEmpty k3).data.size = 0 ∧
    ((∀ k a, ¬ (k = k0 ∨ k = k3) → c.accts k = some a →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) ∧
     (∀ k a', ¬ (k = k0 ∨ k = k3) → c.accts k = none →
      (commitTx c metas signers sPost).accts k = some a' → a'.data.size = 0)) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  rcases bind_pureM_ok (PureM.lamports _) hRun with ⟨_, _, hRun⟩
  let k0 := (metas[0]'h0).key; let k1 := (metas[1]'h1).key; let k3 := (metas[3]'h3).key
  let p0 := accPtr ACC_MEM_LO specs 0; let p1 := accPtr ACC_MEM_LO specs 1; let p2 := accPtr ACC_MEM_LO specs 2
  let p3 := accPtr ACC_MEM_LO specs 3; let p4 := accPtr ACC_MEM_LO specs 4; let p5 := accPtr ACC_MEM_LO specs 5
  let dData := AccountView.dataPtr p0
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0; have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2; have hI3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
  have hI4 := serializeTx_slot_info c metas signers ix df.percProgId hB h4 hnd4; have hI5 := serializeTx_slot_info c metas signers ix df.percProgId hB h5 hnd5
  have hOr0 : c.acctOrEmpty k0 = dPre := by unfold Chain.acctOrEmpty; rw [hdPre]
  have hOrSz0 : (c.acctOrEmpty k0).data.size = 136 := by rw [hOr0, hdSz]
  have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hHi0 : p0.toNat + 88 + 136 + 10240 < 2 ^ 64 := by have := hI0.2.1; rw [hOrSz0, hMaxP] at this; exact this
  have hPD0 : dData.toNat = p0.toNat + 88 := dataPtr_toNat_of_lt (a := p0) (by dsimp only [p0, specs] at hHi0 ⊢; omega)
  have hDNW : dData.toNat + 136 < 2 ^ 64 := by dsimp only [dData, p0, specs] at hPD0 hHi0 ⊢; omega
  have hDisj13 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 h3 (by omega) hnd1 hnd3
  have hPol := defaultCpiHandler_satisfies_cpiPolicyAgave df.percProgId
  have ⟨sT, hCpiT, hStTLo, hStTHi, hFr1, hOkAfterT⟩ :
      ∃ sT, sT.cpiHandler = defaultCpiHandler ∧ STACK_MEM_HI.toNat - 200 ≤ sT.stackSp.toNat ∧ sT.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
        (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpan (p1 + ABI.accLamportsOffset) 8 x → ¬ inSpan (p3 + ABI.accLamportsOffset) 8 x → sT.mem x = sPre.mem x) ∧
        (do
          CPI.systemAllocateSigned p5 p3 165 TAG_DEX_VAULT (AccountView.keyPtr p0) vaultBump
          CPI.systemAssignSigned p5 p3 (AccountView.keyPtr p4) TAG_DEX_VAULT (AccountView.keyPtr p0) vaultBump
          CPI.tokenInitializeAccount3 p4 p3 p2 (AccountView.keyPtr p3)
          Program.zeroWordsLoop dData 0 (DexOff.size >>> 3)
          storeU32 dData DexOff.magic MAGIC_DEX
          storeU8 dData DexOff.vaultBump vaultBump
          storeU8 dData DexOff.decimals decimals
          storeU8 dData DexOff.allowFreeze allowFreeze
          LeanSVM.pubkeyCopy (dData + DexOff.quoteMint) (AccountView.keyPtr p2)
          LeanSVM.pubkeyCopy (dData + DexOff.vaultPda) (AccountView.keyPtr p3)
          storeU64 dData DexOff.nextMarketId 1) sT = .ok () sPost := by
    rcases ite_sol_cases hRun with hTr | hNoTr
    · rcases (bind_ok_iff ..).mp hTr with ⟨_, sT, hTr, hRest⟩
      have hSys0 : accKey sPre p5 = Pubkey.zero := hChkSys
      have h5a : ACC_MEM_LO.toNat ≤ p5.toNat := hI5.1
      have h5b : p5.toNat + 88 + (c.acctOrEmpty (metas[5]'h5).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI5.2.1
      have h1a : ACC_MEM_LO.toNat ≤ p1.toNat := hI1.1
      have h1b : p1.toNat + 88 + (c.acctOrEmpty k1).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI1.2.1
      have h3a : ACC_MEM_LO.toNat ≤ p3.toNat := hI3.1
      have h3b : p3.toNat + 88 + (c.acctOrEmpty k3).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI3.2.1
      have hDisj13' : p1.toNat + 88 ≤ p3.toNat ∨ p3.toNat + 88 ≤ p1.toNat := by
        have hD : p1.toNat + 88 + (c.acctOrEmpty k1).data.size + ABI.maxPermittedDataIncrease.toNat ≤ p3.toNat ∨
            p3.toNat + 88 + (c.acctOrEmpty k3).data.size + ABI.maxPermittedDataIncrease.toNat ≤ p1.toNat := hDisj13
        rcases hD with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      rcases cpi_systemTransfer_ok p5 p1 p3 _ sPre sT (by change 200 ≤ STACK_MEM_HI.toNat; decide) (by change STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat; exact Nat.le_refl _)
          rfl hSys0 ⟨h5a, by omega⟩ ⟨h1a, by omega⟩ ⟨h3a, by omega⟩ hDisj13' hTr with
        ⟨hcT, _, hStepT, _, _, hFr1⟩
      have hSpLoT : STACK_MEM_HI.toNat - 200 ≤ sT.stackSp.toNat := hStepT.1
      have hSpHiT : sT.stackSp.toNat ≤ STACK_MEM_HI.toNat := hStepT.2
      exact ⟨sT, hcT, hSpLoT, hSpHiT, hFr1, hRest⟩
    · exact ⟨sPre, rfl, Nat.sub_le _ _, Nat.le_refl _, fun _ _ _ _ => rfl, hNoTr⟩
  rcases (bind_ok_iff ..).mp hOkAfterT with ⟨_, sA, hAl, hOkA⟩
  rcases (bind_ok_iff ..).mp hOkA with ⟨_, sAs, hAs, hOkAs⟩
  rcases (bind_ok_iff ..).mp hOkAs with ⟨_, sTok, hTok, hOkDex⟩
  have hKeyOk : ∀ {j : Nat} (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (accPtr ACC_MEM_LO specs j)).toNat ∧ (AccountView.keyPtr (accPtr ACC_MEM_LO specs j)).toNat + 32 < 2 ^ 64 := fun {j} hj hnd => by
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
    have hIa := hI.1; have hIb := hI.2.1; dsimp only [specs] at *
    rw [keyPtr_toNat_of_lt (by omega)]; exact ⟨by omega, by omega⟩
  have hSlotKeyEq : ∀ {j : Nat} (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) {s1 s2 : SvmState},
      (∀ x, inSlotFull (accPtr ACC_MEM_LO specs j) (c.acctOrEmpty (metas[j]'hj).key).data.size x → s1.mem x = s2.mem x) →
      accKey s1 (accPtr ACC_MEM_LO specs j) = accKey s2 (accPtr ACC_MEM_LO specs j) := fun {j} hj hnd {s1 s2} hAg => by
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
    have hIb : (accPtr ACC_MEM_LO specs j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI.2.1
    unfold accKey
    exact readPubkey_eq_of_memEqRange (by have := (hKeyOk hj hnd).2; omega) fun x hx =>
      hAg x (by dsimp only [inSpan] at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; unfold inSlotFull inSpanNat; have : (32 : UInt64).toNat = 32 := rfl; omega)
  have hS1Not13 : ∀ {j : Nat} (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false), j ≠ 1 → j ≠ 3 →
      ∀ x, inSlotFull (accPtr ACC_MEM_LO specs j) (c.acctOrEmpty (metas[j]'hj).key).data.size x → sT.mem x = sPre.mem x := fun hj hnd hn1 hn3 x hx =>
    hFr1 x (Nat.le_trans (serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd).1 hx.1)
      (fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj h1 hn1 hnd hnd1 (slot_lamports_in_full (progId := df.percProgId) hB h1 hnd1 x h) hx)
      (fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj h3 hn3 hnd hnd3 (slot_lamports_in_full (progId := df.percProgId) hB h3 hnd3 x h) hx)
  have hNot3 : ∀ {j : Nat} (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false), j ≠ 3 →
      ∀ x, inSlotFull (accPtr ACC_MEM_LO specs j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        ¬ inSpan (p3 + ABI.accDataLenOffset) 8 x ∧ ¬ inSpanNat (AccountView.dataPtr p3) 165 x ∧ ¬ inSpanNat (AccountView.ownerPtr p3) 32 x := fun {j} hj hnd hne3 x hx => by
    have hD3 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj h3 hne3 hnd hnd3
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
    have hIj1 : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs j).toNat := hIj.1
    have h3_80 : (p3 + ABI.accDataLenOffset).toNat = p3.toNat + 80 := ptr_add (b := p3) ABI.accDataLenOffset 80 (by dsimp only [p3, specs]; have := hI3.2.1; omega)
    have h3_D : (AccountView.dataPtr p3).toNat = p3.toNat + 88 := dataPtr_toNat_of_lt (a := p3) (by dsimp only [p3, specs]; have := hI3.2.1; omega)
    have h3_O : (AccountView.ownerPtr p3).toNat = p3.toNat + 40 := ownerPtr_toNat_of_lt (a := p3) (by dsimp only [p3, specs]; have := hI3.2.1; omega)
    have h3_Lt := hB.2.1 (metas[3]'h3) (List.getElem_mem h3)
    have hD3' : (accPtr ACC_MEM_LO specs j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat ≤ p3.toNat ∨
        p3.toNat + 88 + (c.acctOrEmpty k3).data.size + ABI.maxPermittedDataIncrease.toNat ≤ (accPtr ACC_MEM_LO specs j).toNat := hD3
    unfold inSlotFull inSpanNat at hx
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h165 : (165 : UInt64).toNat = 165 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · dsimp only [inSpan] at h; rw [h3_80] at h; omega
    · dsimp only [inSpanNat] at h; rw [h3_D] at h; omega
    · dsimp only [inSpanNat] at h; rw [h3_O] at h; omega
  have hSys1 : accKey sT p5 = systemProgId :=
    (hSlotKeyEq h5 hnd5 (hS1Not13 h5 hnd5 (by decide) (by decide))).trans hChkSys
  have h3NW : p3.toNat + 88 + (165 : UInt64).toNat < 2 ^ 64 := by
    have : (165 : UInt64).toNat = 165 := rfl; have := hI3.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; dsimp only [p3, specs]; omega
  have h5a : ACC_MEM_LO.toNat ≤ p5.toNat := hI5.1
  have h5b : p5.toNat + 88 + (c.acctOrEmpty (metas[5]'h5).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI5.2.1
  have h3a : ACC_MEM_LO.toNat ≤ p3.toNat := hI3.1
  have h3b : p3.toNat + 88 + (c.acctOrEmpty k3).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI3.2.1
  have h4a : ACC_MEM_LO.toNat ≤ p4.toNat := hI4.1
  have h4b : p4.toNat + 88 + (c.acctOrEmpty (metas[4]'h4).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI4.2.1
  have h2a : ACC_MEM_LO.toNat ≤ p2.toNat := hI2.1
  have h2b : p2.toNat + 88 + (c.acctOrEmpty (metas[2]'h2).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI2.2.1
  rcases SplTokenSpecs.systemAllocateSigned_ok hPol hCpiT (by change 201 ≤ sT.stackSp.toNat; have : 401 ≤ STACK_MEM_HI.toNat := (by decide); omega) hStTHi
      h5a (by omega) hSys1 h3a h3NW (hKeyOk h0 hnd0).1 (hKeyOk h0 hnd0).2 hAl with ⟨hSpA, hCpiA, _, hVaultDL0, _, _, _, _, _, hFr2⟩
  have hSpANat : sA.stackSp.toNat = sT.stackSp.toNat - 200 := by
    rw [hSpA, u64_sub_toNat_noWrap (by change 200 ≤ sT.stackSp.toNat; have : 400 ≤ STACK_MEM_HI.toNat := (by decide); omega)]; rfl
  have hSys2 : accKey sA p5 = systemProgId :=
    (hSlotKeyEq h5 hnd5 fun x hx => have ⟨hN1, hN2, _⟩ := hNot3 h5 hnd5 (by decide) x hx; hFr2 x (Nat.le_trans h5a hx.1) hN1 hN2).trans hSys1
  rcases SplTokenSpecs.systemAssignSigned_ok hPol (hCpiA.trans hCpiT) (by have : 625 ≤ STACK_MEM_HI.toNat := (by decide); omega) (by omega)
      h5a (by omega) hSys2 h3a (by omega) (hKeyOk h4 hnd4).1 (hKeyOk h4 hnd4).2 (hKeyOk h0 hnd0).1 (hKeyOk h0 hnd0).2 hAs with
    ⟨hSpAs, hCpiAs, _, _, _, hFr3⟩
  have hSpAsNat : sAs.stackSp.toNat = sA.stackSp.toNat - 224 := by
    rw [hSpAs, u64_sub_toNat_noWrap (by change 224 ≤ sA.stackSp.toNat; have : 624 ≤ STACK_MEM_HI.toNat := (by decide); omega)]; rfl
  have hTok3 : accKey sAs p4 = splTokenProgId :=
    (hSlotKeyEq h4 hnd4 fun x hx => have ⟨hN1, hN2, hN3⟩ := hNot3 h4 hnd4 (by decide) x hx
      (hFr3 x (Nat.le_trans h4a hx.1) hN3).trans ((hFr2 x (Nat.le_trans h4a hx.1) hN1 hN2).trans (hS1Not13 h4 hnd4 (by decide) (by decide) x hx))).trans
      hChkTok
  rcases SplTokenSpecs.tokenInitializeAccount3_ok hPol (hCpiAs.trans (hCpiA.trans hCpiT)) (by have : 848 ≤ STACK_MEM_HI.toNat := (by decide); omega) (by omega)
      h4a (by omega) hTok3 h3a (by have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega)
      h2a (by have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega) (hKeyOk h3 hnd3).1 (hKeyOk h3 hnd3).2 hTok with
    ⟨_, _, _, _, hVPostDL, _, _, _, _, _, _, _, hFr4⟩
  have hVaultSz0 : (c.acctOrEmpty k3).data.size = 0 := by
    have h80p := ptr_add (b := p3) ABI.accDataLenOffset 80 (by omega)
    have h72p := ptr_add (b := p3) ABI.accLamportsOffset 72 (by omega)
    have hDL3Eq : sT.readU64 (p3 + ABI.accDataLenOffset) = sPre.readU64 (p3 + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by rw [h80p]; omega) fun x hx =>
        hFr1 x (by dsimp only [inSpan] at hx; rw [h80p] at hx; omega)
          (fun h1l => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h3 (by decide) hnd1 hnd3
            (by dsimp only [inSpan] at hx; rw [h80p] at hx; dsimp only [p3, specs] at hx hI3 ⊢; unfold inSlotFull inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega)
            (slot_lamports_in_full (progId := df.percProgId) hB h1 hnd1 x h1l))
          (by dsimp only [inSpan] at hx ⊢; rw [h80p] at hx; rw [h72p]; have : (8 : UInt64).toNat = 8 := rfl; rintro ⟨hL, hR⟩; omega)
    have h1' := congrArg UInt64.toNat (hI3.2.2.2.2.2.2.1.symm.trans (hDL3Eq.symm.trans hVaultDL0))
    have hLt3 := hB.2.1 (metas[3]'h3) (List.getElem_mem h3)
    have : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h1'
  rcases (bind_ok_iff ..).mp hOkDex with ⟨_, z0, hz0, hOkDex⟩
  have hZW := zeroWordsLoop_writesWithin dData 0 (DexOff.size >>> 3) (by rw [u64_add_0]; have : (DexOff.size >>> 3).toNat * 8 = 136 := (by decide); omega) (by decide) sTok () z0 hz0
  have hDexSP : StatePres (inSpanNat dData 136) (storeU32 dData DexOff.magic MAGIC_DEX >>= fun _ =>
      storeU8 dData DexOff.vaultBump vaultBump >>= fun _ => storeU8 dData DexOff.decimals decimals >>= fun _ => storeU8 dData DexOff.allowFreeze allowFreeze >>= fun _ =>
      LeanSVM.pubkeyCopy (dData + DexOff.quoteMint) (AccountView.keyPtr p2) >>= fun _ =>
      LeanSVM.pubkeyCopy (dData + DexOff.vaultPda) (AccountView.keyPtr p3) >>= fun _ =>
      storeU64 dData DexOff.nextMarketId 1) :=
    statePres_bind (statePres_weaken' (fun x hx => by unfold inSpan at hx; rw [ptr_add (b := dData) DexOff.magic 0 (by omega)] at hx; unfold inSpanNat; have : (4 : UInt64).toNat = 4 := rfl; omega)
      (statePres_storeU32 dData DexOff.magic MAGIC_DEX (by rw [ptr_add (b := dData) DexOff.magic 0 (by omega)]; omega))) <|
    statePres_bind (statePres_weaken' (fun x hx => by unfold inSpan at hx; rw [ptr_add (b := dData) DexOff.vaultBump 5 (by omega)] at hx; unfold inSpanNat; have : (1 : UInt64).toNat = 1 := rfl; omega)
      (statePres_storeU8 dData DexOff.vaultBump vaultBump)) <|
    statePres_bind (statePres_weaken' (fun x hx => by unfold inSpan at hx; rw [ptr_add (b := dData) DexOff.decimals 6 (by omega)] at hx; unfold inSpanNat; have : (1 : UInt64).toNat = 1 := rfl; omega)
      (statePres_storeU8 dData DexOff.decimals decimals)) <|
    statePres_bind (statePres_weaken' (fun x hx => by unfold inSpan at hx; rw [ptr_add (b := dData) DexOff.allowFreeze 7 (by omega)] at hx; unfold inSpanNat; have : (1 : UInt64).toNat = 1 := rfl; omega)
      (statePres_storeU8 dData DexOff.allowFreeze allowFreeze)) <|
    statePres_bind (statePres_weaken' (fun x hx => by unfold inSpanNat at hx ⊢; rw [ptr_add (b := dData) DexOff.quoteMint 8 (by omega)] at hx; omega)
      (statePres_pubkeyCopy _ (AccountView.keyPtr p2) (by rw [ptr_add (b := dData) DexOff.quoteMint 8 (by omega)]; omega))) <|
    statePres_bind (statePres_weaken' (fun x hx => by unfold inSpanNat at hx ⊢; rw [ptr_add (b := dData) DexOff.vaultPda 40 (by omega)] at hx; omega)
      (statePres_pubkeyCopy _ (AccountView.keyPtr p3) (by rw [ptr_add (b := dData) DexOff.vaultPda 40 (by omega)]; omega)))
      (statePres_weaken' (fun x hx => by unfold inSpan at hx; rw [ptr_add (b := dData) DexOff.nextMarketId 72 (by omega)] at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega)
        (statePres_storeU64 dData DexOff.nextMarketId 1 (by rw [ptr_add (b := dData) DexOff.nextMarketId 72 (by omega)]; omega)))
  have hDexOut : ∀ x : UInt64, ¬ inSpanNat dData 136 x → sPost.mem x = sTok.mem x := fun x hx =>
    ((hDexSP z0 sPost hOkDex).2.2 x hx).trans (hZW x (by rw [u64_add_0]; have : (DexOff.size >>> 3).toNat * 8 = 136 := (by decide); rw [this]; exact hx))
  have hMemNot3 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat dData 136 x → ¬ inSpan (p1 + ABI.accLamportsOffset) 8 x →
      ¬ inSpan (p3 + ABI.accDataLenOffset) 8 x → ¬ inSpanNat (AccountView.dataPtr p3) 165 x → ¬ inSpanNat (AccountView.ownerPtr p3) 32 x →
      ¬ inSpan (p3 + ABI.accLamportsOffset) 8 x → sPost.mem x = sPre.mem x := fun x hx h0d h1l h3dl h3d h3o h3l => by
    rw [hDexOut x h0d, hFr4 x hx h3d, hFr3 x hx h3o, hFr2 x hx h3dl h3d, hFr1 x hx h1l h3l]
  have hPostSz : ∀ {j : Nat} (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
      (hWrt : metaIsWritable metas (metas[j]'hj).key = true) (sz : UInt64) (hLen : sPost.readU64 (accPtr ACC_MEM_LO specs j + ABI.accDataLenOffset) = sz),
      ∀ a2, (commitTx c metas signers sPost).accts (metas[j]'hj).key = some a2 → a2.data.size = sz.toNat := fun hj hnd hWrt sz hLen a2 ha2 => by
    rw [commitTx_writable_at_slot c metas signers sPost hWrt hj rfl hnd] at ha2; cases ha2; rw [readChainAcctFromSlot_size, hLen]
  have hPostSz0 := hPostSz h0 hnd0 hWrt0 136 <|
    (readU64_eq_of_memEqRange (by have h80 := ptr_add (b := p0) ABI.accDataLenOffset 80 (by dsimp only [p0, specs]; have := hI0.2.1; omega); rw [h80]; dsimp only [p0, specs]; have := hI0.2.1; omega) fun x hx => by
      have h80 := ptr_add (b := p0) ABI.accDataLenOffset 80 (by dsimp only [p0, specs]; have := hI0.2.1; omega)
      have hIn0 : inSlotFull p0 (c.acctOrEmpty k0).data.size x := by
        dsimp only [inSpan] at hx; rw [h80] at hx; unfold inSlotFull inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega
      have ⟨hN3L, hN3D, hN3O⟩ := hNot3 h0 hnd0 (by decide) x hIn0
      exact hMemNot3 x (by dsimp only [inSpan] at hx; rw [h80] at hx; dsimp only [p0, specs] at hx; have := hI0.1; omega)
        (by dsimp only [inSpan] at hx; rw [h80] at hx; unfold inSpanNat; rw [hPD0]; have : (8 : UInt64).toNat = 8 := rfl; omega)
        (fun h1l => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h0 (by decide) hnd1 hnd0 hIn0 (slot_lamports_in_full (progId := df.percProgId) hB h1 hnd1 x h1l))
        hN3L hN3D hN3O
        (fun h3l => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h3 h0 (by decide) hnd3 hnd0 hIn0 (slot_lamports_in_full (progId := df.percProgId) hB h3 hnd3 x h3l))).trans
      (by rw [hI0.2.2.2.2.2.2.1, hOrSz0]; rfl)
  have hPostSz3 := hPostSz h3 hnd3 hWrt3 165 <|
    (readU64_eq_of_memEqRange (by have h80 := ptr_add (b := p3) ABI.accDataLenOffset 80 (by dsimp only [p3, specs]; have := hI3.2.1; omega); rw [h80]; dsimp only [p3, specs]; have := hI3.2.1; omega) fun x hx =>
      hDexOut x fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h3 (by decide) hnd0 hnd3 (x := x)
        (by have h80 := ptr_add (b := p3) ABI.accDataLenOffset 80 (by dsimp only [p3, specs]; have := hI3.2.1; omega)
            dsimp only [inSpan] at hx; rw [h80] at hx; dsimp only [p3, specs] at hx hI3 ⊢; unfold inSlotFull inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega)
        (by unfold inSlotFull inSpanNat; rw [hOrSz0]; unfold inSpanNat at hin; dsimp only [dData, p0, specs] at hin hPD0 hHi0 ⊢; rw [hPD0] at hin; omega)).trans hVPostDL
  exact ⟨hPostSz0, hPostSz3, hVaultSz0, dataEq_of_lamDirty_mem (df := df) hB (fun x => x = k0 ∨ x = k3) (fun x => x = k1 ∨ x = k3) fun x hx hDir hLam =>
    hMemNot3 x hx
      (fun hin => hDir 0 h0 hnd0 (Or.inl rfl) (by unfold inSlotFull inSpanNat; rw [hOrSz0]; unfold inSpanNat at hin; dsimp only [dData, p0, specs] at hin hPD0 hHi0 ⊢; rw [hPD0] at hin; omega))
      (fun hin => hLam 1 h1 hnd1 (Or.inl rfl) hin)
      (fun hin => hDir 3 h3 hnd3 (Or.inr rfl) (by
        have h80 := ptr_add (b := p3) ABI.accDataLenOffset 80 (by dsimp only [p3, specs]; have := hI3.2.1; omega)
        dsimp only [inSpan] at hin; rw [h80] at hin; dsimp only [p3, specs] at hin hI3 ⊢; unfold inSlotFull inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega))
      (fun hin => hDir 3 h3 hnd3 (Or.inr rfl) (by
        have h3_D := dataPtr_toNat_of_lt (a := p3) (by dsimp only [p3, specs]; have := hI3.2.1; omega)
        have hLt3 := hB.2.1 (metas[3]'h3) (List.getElem_mem h3); have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        unfold inSlotFull inSpanNat; unfold inSpanNat at hin; rw [h3_D] at hin; dsimp only [p3, specs] at hin hI3 ⊢; omega))
      (fun hin => hDir 3 h3 hnd3 (Or.inr rfl) (by
        have h3_O := ownerPtr_toNat_of_lt (a := p3) (by dsimp only [p3, specs]; have := hI3.2.1; omega)
        unfold inSlotFull inSpanNat; unfold inSpanNat at hin; rw [h3_O] at hin; dsimp only [p3, specs] at hin hI3 ⊢; omega))
      (fun hin => hLam 3 h3 hnd3 (Or.inr rfl) hin)⟩

private theorem op0_post_freeze_core
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c)
    {sPost : SvmState} (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length)
    (h3 : 3 < metas.length) (h4 : 4 < metas.length) (h5 : 5 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false)
    (hnd4 : ((txAccSpecs c metas signers)[4]'(by rw [txAccSpecs_length]; exact h4)).isDup = false)
    (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false)
    {dPre : ChainAcct} (hdPre : c.accts (metas[0]'h0).key = some dPre) (hdSz : dPre.data.size = 136) (hdMag : acctMagic dPre = 0)
    (hWrt0 : metaIsWritable metas (metas[0]'h0).key = true) (hWrt3 : metaIsWritable metas (metas[3]'h3).key = true)
    (hChkTok : accKey (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) = splTokenProgId)
    (hChkSys : accKey (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) = systemProgId)
    (vaultBump decimals allowFreeze : UInt8) (rentLamports : UInt64)
    (hRun : (do
      let curLam ← AccountView.lamports (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)
      if curLam < rentLamports then
        CPI.systemTransfer (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (rentLamports - curLam)
      CPI.systemAllocateSigned (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)
        165 TAG_DEX_VAULT (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) vaultBump
      CPI.systemAssignSigned (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)
        (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)) TAG_DEX_VAULT
        (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) vaultBump
      CPI.tokenInitializeAccount3 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3))
      let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
      Program.zeroWordsLoop dData 0 (DexOff.size >>> 3)
      storeU32 dData DexOff.magic MAGIC_DEX
      storeU8 dData DexOff.vaultBump vaultBump
      storeU8 dData DexOff.decimals decimals
      storeU8 dData DexOff.allowFreeze allowFreeze
      LeanSVM.pubkeyCopy (dData + DexOff.quoteMint) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
      LeanSVM.pubkeyCopy (dData + DexOff.vaultPda) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3))
      storeU64 dData DexOff.nextMarketId 1) (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainDexLifecycleInv df pflKeys (commitTx c metas signers sPost) := by
  let k0 := (metas[0]'h0).key; let k3 := (metas[3]'h3).key
  obtain ⟨hPostSz0, hPostSz3, hVaultSz0, hEqData⟩ := op0_post_freeze_facts (df := df) hB h0 h1 h2 h3 h4 h5
    hnd0 hnd1 hnd2 hnd3 hnd4 hnd5 hdPre hdSz hWrt0 hWrt3 hChkTok hChkSys vaultBump decimals allowFreeze rentLamports hRun
  obtain ⟨d0, hD0, hLD0, _⟩ := hInv.2.2.2.1
  have hNe0D : k0 ≠ df.dexKey := fun e => by have hdPre' : c.accts k0 = some dPre := hdPre; rw [← e, hdPre'] at hD0; cases hD0; exact absurd hdMag (by rw [hLD0.2.2]; decide)
  have hNe3D : k3 ≠ df.dexKey := fun e => by
    have hSzD : (c.acctOrEmpty df.dexKey).data.size = 136 := by unfold Chain.acctOrEmpty; rw [hD0]; exact hLD0.2.1
    rw [← e, hVaultSz0] at hSzD; cases hSzD
  refine dexLifecycleInv_of_df_data_eq hInv hGlob' ?_ ?_ ?_
  · intro k a hA hC
    by_cases hDk : k = k0 ∨ k = k3
    · exfalso; rcases hDk with rfl | rfl
      · have hdPre' : c.accts k0 = some dPre := hdPre; rw [hdPre'] at hA; cases hA
        rcases hC with ⟨hL, _⟩ | ⟨hL, _⟩ | hCl | hkD
        · exact absurd hdMag (by rw [hL.2.2]; decide)
        · exact absurd hdMag (by rw [hL.2.2]; decide)
        · exact absurd hdMag (by rw [hCl.2.2]; decide)
        · exact hNe0D hkD
      · have hSzA : a.data.size = 0 := by have hE : c.acctOrEmpty k3 = a := by { unfold Chain.acctOrEmpty; rw [hA] }; rw [← hE, hVaultSz0]
        rcases hC with ⟨hL, _⟩ | ⟨hL, _⟩ | hCl | hkD
        · exact absurd hL.2.1 (by rw [hSzA]; decide)
        · exact absurd hL.2.1 (by rw [hSzA]; decide)
        · exact absurd hCl.2.1 (by rw [hSzA]; decide)
        · exact hNe3D hkD
    · exact hEqData.1 k a hDk hA
  · intro k a hA hO hM
    by_cases hDk : k = k0 ∨ k = k3
    · exfalso; rcases hDk with rfl | rfl
      · have hdPre' : c.accts k0 = some dPre := hdPre; rw [hdPre'] at hA; cases hA; exact hM hdMag
      · have hSzA : a.data.size = 0 := by have hE : c.acctOrEmpty k3 = a := by { unfold Chain.acctOrEmpty; rw [hA] }; rw [← hE, hVaultSz0]
        exact hM (by unfold acctMagic; simp [byteArrayReadU32, byteArrayRead, hSzA])
    · obtain ⟨a', hA', hO', hDt'⟩ := hEqData.1 k a hDk hA
      have he := acct_eq_data_fields (progId := df.percProgId) hO' hDt'
      exact ⟨a', hA', hO'.trans hO, he.magic.symm ▸ hM,
        fun hf => Bool.eq_false_iff.mpr fun ht => Bool.eq_false_iff.mp hf (let hp := isLiveDexMktBool_eq_true_iff.mp ht; isLiveDexMktBool_eq_true_iff.mpr ⟨he.liveMkt.mp hp.1, he.mktDex ▸ hp.2⟩),
        fun hf => Bool.eq_false_iff.mpr fun ht => Bool.eq_false_iff.mp hf (let hp := isLiveDexPflBool_eq_true_iff.mp ht; isLiveDexPflBool_eq_true_iff.mpr ⟨he.livePfl.mp hp.1, he.pflDex ▸ hp.2⟩)⟩
  · intro k a' hA' hC'
    by_cases hDk : k = k0 ∨ k = k3
    · exfalso; rcases hDk with rfl | rfl
      · have hSz := hPostSz0 a' hA'
        rcases hC' with ⟨hL, _⟩ | ⟨hL, _⟩ | hkD
        · exact absurd hL.2.1 (by rw [hSz]; decide)
        · exact absurd hL.2.1 (by rw [hSz]; decide)
        · exact hNe0D hkD
      · have hSz := hPostSz3 a' hA'
        rcases hC' with ⟨hL, _⟩ | ⟨hL, _⟩ | hkD
        · exact absurd hL.2.1 (by rw [hSz]; decide)
        · exact absurd hL.2.1 (by rw [hSz]; decide)
        · exact hNe3D hkD
    · cases hPre : c.accts k with
      | some a => obtain ⟨a2, hA2, hO2, hD2⟩ := hEqData.1 k a hDk hPre; rw [hA2] at hA'; cases hA'; exact ⟨a, rfl, hO2.symm, hD2.symm⟩
      | none =>
        have hSz0 := hEqData.2 k a' hDk hPre hA'
        rcases hC' with ⟨hL, _⟩ | ⟨hL, _⟩ | rfl
        · exact absurd hL.2.1 (by rw [hSz0]; decide)
        · exact absurd hL.2.1 (by rw [hSz0]; decide)
        · rw [hD0] at hPre; cases hPre

theorem op0_dispatch_pres
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c)
    {sPost : SvmState} (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    (hRun : Program.handleInitDex ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainDexLifecycleInv df pflKeys (commitTx c metas signers sPost) := by
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  unfold Program.handleInitDex at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨⟨dex, admin, mint, vaultPda, tokProg, sysProg, ixSl, progId⟩, _, hP, hRun⟩
  obtain ⟨rfl, hLen6, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2, hnd3, hnd4, hnd5⟩ := hv.parseStrict6_ok hP
  have hMLen : 6 ≤ metas.length := by rw [← txAccSpecs_length c metas signers]; exact hLen6
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length ∧ 3 < metas.length ∧ 4 < metas.length ∧ 5 < metas.length :=
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have ⟨_, hRun⟩ := bind_require_ok hRun
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hRun with ⟨_, _, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW3, hRun⟩
  rcases bind_pureM_ok (PureM.isSigner _) hRun with ⟨_, _, hRun⟩; have ⟨_, hRun⟩ := bind_require_ok hRun
  rcases bind_pureM_ok (pureM_prog_checkFreshAccount _ _ _) hRun with ⟨_, hChk0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkTokenProg _) hRun with ⟨_, hChkTok, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkSysProg _) hRun with ⟨_, hChkSys, hRun⟩
  obtain ⟨hWrt0, dPre, hdPre, _, hdSz, hdMag⟩ := slot_checked_fresh4 hB h0 hnd0 (by decide) hChk0
  have hWrt3 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h3 hnd3 ((prog_requireWritable_ok_iff ..).mp hW3).1
  have hRun := bind_loadU8_ok hRun; have hRun := bind_loadU8_ok hRun; have hRun := bind_loadU8_ok hRun; have hRun := bind_loadU64_ok hRun
  have ⟨_, hRun⟩ := bind_require_ok hRun
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, _, hRun⟩
  rcases bind_pureM_ok (PureM.dataLen _) hRun with ⟨_, _, hRun⟩; have ⟨_, hRun⟩ := bind_require_ok hRun
  have hRun := bind_loadU8_ok hRun; have ⟨_, hRun⟩ := bind_require_ok hRun
  have hRun := bind_loadU8_ok hRun; have ⟨_, hRun⟩ := bind_require_ok hRun
  have hTokEq := ((prog_checkTokenProg_ok_iff ..).mp hChkTok).1
  have hSysEq := ((prog_checkSysProg_ok_iff ..).mp hChkSys).1
  rcases ite_sol_cases hRun with hFrz | hNoFrz
  · have hFrz := bind_loadU32_ok hFrz
    exact op0_post_freeze_core hB hInv hGlob' h0 h1 h2 h3 h4 h5 hnd0 hnd1 hnd2 hnd3 hnd4 hnd5 hdPre hdSz hdMag hWrt0 hWrt3 hTokEq hSysEq _ _ _ _ (bind_require_ok hFrz).2
  · exact op0_post_freeze_core hB hInv hGlob' h0 h1 h2 h3 h4 h5 hnd0 hnd1 hnd2 hnd3 hnd4 hnd5 hdPre hdSz hdMag hWrt0 hWrt3 hTokEq hSysEq _ _ _ _ hNoFrz

theorem op10_dispatch_pres
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c)
    {sPost : SvmState} (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    (hSideAny : ∃ ks, ChainAllMktsSideRawSumInv df (commitTx c metas signers sPost) ks)
    (hCoh' : ChainAllPflLegCoherent df (commitTx c metas signers sPost))
    (hRun : Program.handleRefreshLeg ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainDexLifecycleInv df pflKeys (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  unfold Program.handleRefreshLeg at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨⟨n, dex, ixSl, progId⟩, _, hP, hRun⟩
  rw [hv.parseIxOnly_valid] at hP; cases hP; dsimp only at hRun
  have ⟨hNGe, hRun⟩ := bind_require_ok hRun
  have hMLen : 3 ≤ metas.length := by
    have hGe3 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hNGe)
    have hLen := hB.1; have hM : MAX_TX_ACCOUNTS < 2 ^ 64 := by decide
    rw [txAccSpecs_length, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hGe3; exact hGe3
  obtain ⟨h0, h1, h2⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length := ⟨by omega, by omega, by omega⟩
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hN1, hRun⟩; rw [hv.nextCursor_at (k := 0) (by rw [txAccSpecs_length]; exact h0)] at hN1; cases hN1
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hN2, hRun⟩; rw [hv.nextCursor_at (k := 1) (by rw [txAccSpecs_length]; exact h1)] at hN2; cases hN2
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun with ⟨_, hND0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun with ⟨_, hND1, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun with ⟨_, hND2, hRun⟩
  have hnd0 := slot_isDup_false_of_nonDup hv (by rw [txAccSpecs_length]; exact h0) ((prog_requireNonDup_ok_iff ..).mp hND0).1
  have hnd1 := slot_isDup_false_of_nonDup hv (by rw [txAccSpecs_length]; exact h1) ((prog_requireNonDup_ok_iff ..).mp hND1).1
  have hnd2 := slot_isDup_false_of_nonDup hv (by rw [txAccSpecs_length]; exact h2) ((prog_requireNonDup_ok_iff ..).mp hND2).1
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW1, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW2, hRun⟩
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hW0).1
  have hWrt1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff ..).mp hW1).1
  have hWrt2 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h2 hnd2 ((prog_requireWritable_ok_iff ..).mp hW2).1
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hC0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hC1, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hC2, hRun⟩
  obtain ⟨dPre, hDGet, hDOwn, hDSz, hDMag, hdSpan, _, hdNW, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hC0
  obtain ⟨mPre, hMGet, hMOwn, hMSz, hMMag, hmSpan, _, hmNW, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h1 hnd1 (by decide) hC1
  obtain ⟨pPre, hPGet, hPOwn, hPSz, hPMag, hpSpan, _, hpNW, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h2 hnd2 (by decide) hC2
  have hLiveD : isLiveDexAcct df.percProgId dPre := ⟨hDOwn, hDSz, hDMag⟩
  have hLiveM : isLiveMktAcct df.percProgId mPre := ⟨hMOwn, hMSz, hMMag⟩
  have hLiveP : isLivePflAcct df.percProgId pPre := ⟨hPOwn, hPSz, hPMag⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, hReqM, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, hReqP, hRun⟩
  let k0 := (metas[0]'h0).key; let k1 := (metas[1]'h1).key; let k2 := (metas[2]'h2).key
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hOrM : c.acctOrEmpty k1 = mPre := by unfold Chain.acctOrEmpty; rw [hMGet]
  have hOrP : c.acctOrEmpty k2 = pPre := by unfold Chain.acctOrEmpty; rw [hPGet]
  have hDexM : acctMktDex mPre = k0 := by
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h1 hnd1 (off := MktOff.dex.toNat) (by rw [hOrM, hMSz]; decide)
    rw [hOrM] at hR; exact hR.symm.trans ((((prog_requireKeyEq_ok_iff ..).mp hReqM).1).symm.trans hI0.2.2.2.1)
  have hDexP : acctPflDex pPre = k0 := by
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h2 hnd2 (off := PflOff.dex.toNat) (by rw [hOrP, hPSz]; decide)
    rw [hOrP] at hR; exact hR.symm.trans ((((prog_requireKeyEq_ok_iff ..).mp hReqP).1).symm.trans hI0.2.2.2.1)
  have hStPre : acctMktStatus mPre = STATUS_ACTIVE ∨ acctMktStatus mPre = STATUS_WINDDOWN := by
    have hRunSt := bind_loadU8_ok hRun; have ⟨hStB, _⟩ := bind_require_ok hRunSt
    have hStR : sPre.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.status) = acctMktStatus mPre := by
      unfold acctMktStatus; have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h1 hnd1 (off := MktOff.status.toNat) (by rw [hOrM, hMSz]; decide)
      rw [hOrM] at hR; exact hR
    rw [hStR] at hStB; simpa [Bool.or_eq_true, beq_iff_eq] using hStB
  have hRun := bind_loadU8_ok hRun; have ⟨_, hRun⟩ := bind_require_ok hRun
  have hSp0 : StackRoom sPre 128 := ⟨by change 128 ≤ STACK_MEM_HI.toNat; decide, Nat.le_refl _⟩
  rcases (bind_ok_iff ..).mp hRun with ⟨curSlot, sClk, hClk, hRun⟩
  have ⟨_, hClkMem, hClkSt⟩ := getClockSlot_step curSlot sPre sClk (hSp0.mono (by omega)) hClk
  have hClkSp := hClkSt.room_after (need := 88) hSp0
  have hRun := bind_loadU64_ok hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨slotIdx, sFind, hFind, hRun⟩
  have rflF := findLegLoop_pure _ _ 0 sClk slotIdx sFind hFind; subst sFind
  have ⟨hIdxB, hRun⟩ := bind_require_ok hRun; have hIdx : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIdxB)
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, hReqMk, hRun⟩
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
  have hdV : DexPtrValid dData := ⟨hdSpan.1, hdSpan.2⟩; have hmV : MktPtrValid mData := ⟨hmSpan.1, hmSpan.2⟩; have hfV : PflPtrValid fData := ⟨hpSpan.1, hpSpan.2⟩
  have hOrD : (c.acctOrEmpty k0).data.size = 136 := by unfold Chain.acctOrEmpty; rw [hDGet, hDSz]; rfl
  have hOrM' : (c.acctOrEmpty k1).data.size = 464 := by rw [hOrM, hMSz]; rfl
  have hOrP' : (c.acctOrEmpty k2).data.size = 976 := by rw [hOrP, hPSz]; rfl
  have hDisjDM := txSlot_disj_data_any df.percProgId hB h0 h1 (by decide) hnd0 hnd1 (li := DexOff.size) (lj := MktOff.size) (by rw [hOrD]; decide) (by rw [hOrM']; decide)
  have hDisjDF := txSlot_disj_data_any df.percProgId hB h0 h2 (by decide) hnd0 hnd2 (li := DexOff.size) (lj := PflOff.size) (by rw [hOrD]; decide) (by rw [hOrP']; decide)
  have hDisjMF := txSlot_disj_data_any df.percProgId hB h1 h2 (by decide) hnd1 hnd2 (li := MktOff.size) (lj := PflOff.size) (by rw [hOrM']; decide) (by rw [hOrP']; decide)
  have hStkLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hAgreeClk : (∀ x, inSpan dData DexOff.size x → sClk.mem x = sPre.mem x) ∧
      (∀ x, inSpan mData MktOff.size x → sClk.mem x = sPre.mem x) ∧ (∀ x, inSpan fData PflOff.size x → sClk.mem x = sPre.mem x) :=
    ⟨fun x hx => hClkMem x (by have := hdV.1; have := hx.1; omega),
     fun x hx => hClkMem x (by have := hmV.1; have := hx.1; omega),
     fun x hx => hClkMem x (by have := hfV.1; have := hx.1; omega)⟩
  have hMidClk : sClk.readU64 (mData + MktOff.marketId) = acctMktMarketId mPre := by
    rw [readU64_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.marketId) (w := 8) (by decide) (by decide)).2.1 fun x hx => hAgreeClk.2.1 x (hmV.inSpan_sub (by decide) hx)]
    unfold acctMktMarketId; exact serializeTx_slot_readU64_at c metas signers ix df.percProgId hB h1 hnd1 hMGet MktOff.marketId (by rw [hMSz]; decide)
  have hSlotClk : readPubkey sClk (Program.legPtrAt fData slotIdx + LegOff.market) = k1 ∧
      sClk.readU64 (Program.legPtrAt fData slotIdx + LegOff.marketId) = sClk.readU64 (mData + MktOff.marketId) := by
    have ⟨_, hAct, hMid⟩ := findLegLoop_found fData (sClk.readU64 (mData + MktOff.marketId)) 0 slotIdx sClk sClk hFind hIdx
    have hK1 : readPubkey sClk (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)) = k1 := by
      have hNW := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 1) (by dsimp only [specs]; have := hI1.2.1; omega)
      exact (readPubkey_eq_of_memEqRange (by rw [hNW]; dsimp only [specs]; have := hI1.2.1; omega) fun x hx =>
        hClkMem x (by unfold inSpan at hx; rw [hNW] at hx; have := hI1.1; dsimp only [specs] at hx ⊢; omega)).trans hI1.2.2.2.1
    exact ⟨((prog_requireKeyEq_ok_iff ..).mp hReqMk).1.symm.trans hK1, hMid⟩
  rcases do_if_val_jp_ok hRun with ⟨optFlag, sOpt, hOptE, hRun⟩
  have hOptEq : sOpt = sClk := by
    split at hOptE
    · rw [loadU8_ok_iff] at hOptE; exact hOptE.2
    · rw [pure_ok_iff] at hOptE; exact hOptE.2
  subst sOpt
  have hBranch : (k0 = df.dexKey → SvmMktStep dData mData k1 (sClk.readU64 (mData + MktOff.marketId)) [fData] sClk sPost) ∧
      memEqOutside sPost.mem sClk.mem (MemStackOr fun x => inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan fData PflOff.size x) ∧
      (sPost.readU32 (dData + 0) = MAGIC_DEX ∧ sPost.readU64 (dData + DexOff.nextMarketId) = acctDexNextMarketId dPre) ∧
      (sPost.readU32 (mData + 0) = MAGIC_MARKET ∧ readPubkey sPost (mData + MktOff.dex) = k0) ∧
      (sPost.readU32 (fData + 0) = MAGIC_PORTFOLIO ∧ readPubkey sPost (fData + PflOff.dex) = k0) ∧
      sPost.readU64 (mData + MktOff.marketId) = sClk.readU64 (mData + MktOff.marketId) ∧
      (sPost.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∨ sPost.readU8 (mData + MktOff.status) = STATUS_WINDDOWN ∨ sPost.readU8 (mData + MktOff.status) = STATUS_RESOLVED) := by
    have hDPre0 : sClk.readU32 (dData + 0) = MAGIC_DEX ∧ sClk.readU64 (dData + DexOff.nextMarketId) = acctDexNextMarketId dPre := by
      have h32 : sClk.readU32 (dData + 0) = sPre.readU32 (dData + 0) :=
        readU32_eq_of_memEqRange (hdV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 fun x hx => hAgreeClk.1 x (hdV.inSpan_sub (by decide) hx)
      have h64 : sClk.readU64 (dData + DexOff.nextMarketId) = sPre.readU64 (dData + DexOff.nextMarketId) :=
        readU64_eq_of_memEqRange (hdV.off_noWrap (off := DexOff.nextMarketId) (w := 8) (by decide) (by decide)).2.1 fun x hx => hAgreeClk.1 x (hdV.inSpan_sub (by decide) hx)
      refine ⟨h32.trans ?_, h64.trans ?_⟩
      · exact (serializeTx_slot_readU32_at c metas signers ix df.percProgId hB h0 hnd0 hDGet 0 (by rw [hDSz]; decide)).trans hDMag
      · unfold acctDexNextMarketId; exact serializeTx_slot_readU64_at c metas signers ix df.percProgId hB h0 hnd0 hDGet DexOff.nextMarketId (by rw [hDSz]; decide)
    have hMPre0 : sClk.readU32 (mData + 0) = MAGIC_MARKET ∧ readPubkey sClk (mData + MktOff.dex) = k0 ∧
        (sClk.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∨ sClk.readU8 (mData + MktOff.status) = STATUS_WINDDOWN) := by
      have h32 : sClk.readU32 (mData + 0) = sPre.readU32 (mData + 0) :=
        readU32_eq_of_memEqRange (hmV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 fun x hx => hAgreeClk.2.1 x (hmV.inSpan_sub (by decide) hx)
      have hpk : readPubkey sClk (mData + MktOff.dex) = readPubkey sPre (mData + MktOff.dex) :=
        readPubkey_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1 fun x hx => hAgreeClk.2.1 x (hmV.inSpan_sub (by decide) hx)
      have hst : sClk.readU8 (mData + MktOff.status) = acctMktStatus mPre := by
        change sClk.mem _ = _; rw [hAgreeClk.2.1 _ (hmV.inSpan_sub (w := 1) (by decide) legSlot_in1)]
        exact serializeTx_slot_readU8_at c metas signers ix df.percProgId hB h1 hnd1 hMGet MktOff.status (by rw [hMSz]; decide)
      refine ⟨h32.trans ?_, hpk.trans ?_, hst ▸ hStPre⟩
      · exact (serializeTx_slot_readU32_at c metas signers ix df.percProgId hB h1 hnd1 hMGet 0 (by rw [hMSz]; decide)).trans hMMag
      · rw [← hDexM]; unfold acctMktDex; exact serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB h1 hnd1 hMGet MktOff.dex (by rw [hMSz]; decide)
    have hPPre0 : sClk.readU32 (fData + 0) = MAGIC_PORTFOLIO ∧ readPubkey sClk (fData + PflOff.dex) = k0 := by
      have h32 : sClk.readU32 (fData + 0) = sPre.readU32 (fData + 0) :=
        readU32_eq_of_memEqRange (hfV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 fun x hx => hAgreeClk.2.2 x (hfV.inSpan_sub (by decide) hx)
      have hpk : readPubkey sClk (fData + PflOff.dex) = readPubkey sPre (fData + PflOff.dex) :=
        readPubkey_eq_of_memEqRange (hfV.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1 fun x hx => hAgreeClk.2.2 x (hfV.inSpan_sub (by decide) hx)
      refine ⟨h32.trans ?_, hpk.trans ?_⟩
      · exact (serializeTx_slot_readU32_at c metas signers ix df.percProgId hB h2 hnd2 hPGet 0 (by rw [hPSz]; decide)).trans hPMag
      · rw [← hDexP]; unfold acctPflDex; exact serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB h2 hnd2 hPGet PflOff.dex (by rw [hPSz]; decide)
    by_cases hOpt2 : (optFlag == 2) = true
    · simp only [hOpt2, ↓reduceIte] at hRun
      have hRun := bind_loadU8_ok hRun; have hRun := bind_loadU64_ok hRun; have ⟨_, hRun⟩ := bind_require_ok hRun
      have hRun := bind_loadU64_ok hRun; have hRun := bind_loadU64_ok hRun; have ⟨_, hRun⟩ := bind_require_ok hRun
      rcases (bind_ok_iff ..).mp hRun with ⟨loss, sL, hL, hRun⟩
      have hLMem : memEqOutside sL.mem sClk.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by
        unfold Program.mulDiv64CeilSat at hL
        rcases ite_sol_cases hL with hHi | hHi
        · rw [pure_ok_iff] at hHi; rw [hHi.2]; exact memEqOutside_refl _ _
        · rcases (bind_ok_iff ..).mp hHi with ⟨_, sQ, hQ, hL'⟩
          have hQm : memEqOutside sQ.mem sClk.mem (fun x => x.toNat < STACK_MEM_HI.toNat) :=
            (MathSpecs.mulDiv64_full_spec _ _ _ _ sClk sQ (hClkSp.mono (by decide)) hQ).2.2.2.2.2.1
          rcases ite_sol_cases hL' with hF | hF
          · rw [pure_ok_iff] at hF; rw [hF.2]; exact hQm
          · rcases ite_sol_cases hF with h1' | h1' <;> rcases ite_sol_cases h1' with h2' | h2' <;> (rw [pure_ok_iff] at h2'; rw [h2'.2]; exact hQm)
      have hRun := bind_loadU64_ok hRun; have hRun := bind_loadU64_ok hRun
      rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hRun with ⟨_, _, hRun⟩; have hRun := bind_loadU64_ok hRun
      rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hRun with ⟨_, _, hRun⟩; have ⟨_, hRun⟩ := bind_require_ok hRun
      rcases (bind_ok_iff ..).mp hRun with ⟨_, sB1, hW1, hW2⟩
      rw [storeU8_ok_iff] at hW1; rw [storeU64_ok_iff] at hW2
      let lp := Program.legPtrAt fData slotIdx; have hLpV := legPtrAt_spanValid hfV hIdx
      have hMemOut : memEqOutside sPost.mem sClk.mem (MemStackOr fun x => inSpan (lp + LegOff.bankruptMark) 1 x ∨ inSpan (lp + LegOff.lastRefreshSlot) 8 x) := fun x hx => by
        have hNSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h)
        rw [hW2, mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (fun h => hx (Or.inr (Or.inr h))),
            hW1, mem_writeU8_outside _ _ x _ (fun h => hx (Or.inr (Or.inl h))), hLMem x hNSt]
      have hInBM : ∀ x, inSpan (lp + LegOff.bankruptMark) 1 x ∨ inSpan (lp + LegOff.lastRefreshSlot) 8 x → inSpan lp PflOff.legStride x := fun x hx =>
        hx.elim (hLpV.inSpan_sub (w := 1) (by decide)) (hLpV.inSpan_sub (by decide))
      have hD_BM : ∀ {o : UInt64}, o.toNat + 8 ≤ DexOff.size.toNat → ∀ x, inSpan (dData + o) 8 x → ¬ (inSpan (lp + LegOff.bankruptMark) 1 x ∨ inSpan (lp + LegOff.lastRefreshSlot) 8 x) :=
        fun ho x hx hr => not_inSpan_of_spansDisjoint hDisjDF (legPtrAt_inSpan_pfl hfV hIdx (hInBM x hr)) (hdV.inSpan_sub ho hx)
      have hM_BM : ∀ {o : UInt64}, o.toNat + 8 ≤ MktOff.size.toNat → ∀ x, inSpan (mData + o) 8 x → ¬ (inSpan (lp + LegOff.bankruptMark) 1 x ∨ inSpan (lp + LegOff.lastRefreshSlot) 8 x) :=
        fun ho x hx hr => not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hfV hIdx (hInBM x hr)) (hmV.inSpan_sub ho hx)
      have hK0 := skp_of_memOut hdV hmV hMemOut
        ⟨hD_BM (by decide), hD_BM (by decide), hD_BM (by decide), hD_BM (by decide), hD_BM (by decide)⟩
        ⟨hM_BM (by decide), hM_BM (by decide), hM_BM (by decide), hM_BM (by decide), hM_BM (by decide)⟩
        (fun _ h => False.elim (List.not_mem_nil h))
      have hDisjH := legPtrAt_disj_hdr hfV hIdx; have hHdrV := hdrValid_of_pfl hfV
      have hFC := hfV.memEqOutside_readU64 (off := PflOff.capital) (by decide) hMemOut fun _ hx hr =>
        not_inSpan_of_spansDisjoint hDisjH (hInBM _ hr) (hHdrV.inSpan_sub (by decide) hx)
      have hFTL := hfV.memEqOutside_readU64 (off := PflOff.totalLockedMm) (by decide) hMemOut fun _ hx hr =>
        not_inSpan_of_spansDisjoint hDisjH (hInBM _ hr) (hHdrV.inSpan_sub (by decide) hx)
      have hDisjS : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ PflOff.legStride.toNat →
          ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.bankruptMark, size := 1 } = true →
          ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.lastRefreshSlot, size := 8 } = true →
          ∀ x, inSpan (lp + o) w x → ¬ (inSpan (lp + LegOff.bankruptMark) 1 x ∨ inSpan (lp + LegOff.lastRefreshSlot) 8 x) :=
        fun ho d1 d2 x hx hr => hr.elim (spanValid_field_disj hLpV ho (by decide) d1 hx) (spanValid_field_disj hLpV ho (by decide) d2 hx)
      have hCore := (⟨hLpV.memEqOutside_readU8 (off := LegOff.active) (by decide) hMemOut (hDisjS (by decide) (by decide) (by decide) _ legSlot_in1),
        hLpV.memEqOutside_readU8 (off := LegOff.side) (by decide) hMemOut (hDisjS (by decide) (by decide) (by decide) _ legSlot_in1),
        hLpV.memEqOutside_readPubkey (off := LegOff.market) (by decide) hMemOut (hDisjS (by decide) (by decide) (by decide)),
        hLpV.memEqOutside_readU64 (off := LegOff.marketId) (by decide) hMemOut (hDisjS (by decide) (by decide) (by decide)),
        hLpV.memEqOutside_readU64 (off := LegOff.rawBasis) (by decide) hMemOut (hDisjS (by decide) (by decide) (by decide)),
        hLpV.memEqOutside_readU64 (off := LegOff.posPnl) (by decide) hMemOut (hDisjS (by decide) (by decide) (by decide)),
        hLpV.memEqOutside_readU64 (off := LegOff.lockedMm) (by decide) hMemOut (hDisjS (by decide) (by decide) (by decide))⟩ : LegCoreEq lp sClk sPost)
      have hKP : SvmKernelPres dData mData [fData] sClk sPost :=
        ⟨{ hK0.1 with cap_dC := by have h1 := hK0.1.cap_dC; simp only [sumListMap, svmPflTotalCap] at h1 ⊢; rw [hFC, hFTL]; omega },
         hK0.2, fun f hf' => by cases List.mem_singleton.mp hf'; exact congrArg UInt64.toNat hFTL,
           fun f hf' j hj => by
             cases List.mem_singleton.mp hf'
             by_cases hjs : j = slotIdx.toNat
             · subst hjs; rw [UInt64.ofNat_toNat]; exact hCore
             · exact legSlot_eq_of_mem hfV hj hMemOut fun _ hx hr =>
                 not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hfV (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj) hIdx
                   fun e => hjs (by rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])) (hInBM _ hr) hx⟩
      have hMemC : memEqOutside sPost.mem sClk.mem (MemStackOr fun x => inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan fData PflOff.size x) :=
        memEqOutside_weaken hMemOut fun _ hx => hx.elim Or.inl fun h => Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_pfl hfV hIdx (hInBM _ h))))
      have hDFz : sPost.readU32 (dData + 0) = MAGIC_DEX ∧ sPost.readU64 (dData + DexOff.nextMarketId) = acctDexNextMarketId dPre :=
        ⟨(span_memEqOutside_readU32 hdV (off := 0) (by decide) hMemOut fun _ hx hr =>
            not_inSpan_of_spansDisjoint hDisjDF (legPtrAt_inSpan_pfl hfV hIdx (hInBM _ hr)) (hdV.inSpan_sub (by decide) hx)).trans hDPre0.1,
         (hdV.memEqOutside_readU64 (off := DexOff.nextMarketId) (by decide) hMemOut fun _ hx hr => hD_BM (by decide) _ hx hr).trans hDPre0.2⟩
      have hMFz : sPost.readU32 (mData + 0) = MAGIC_MARKET ∧ readPubkey sPost (mData + MktOff.dex) = k0 :=
        ⟨(span_memEqOutside_readU32 hmV (off := 0) (by decide) hMemOut fun _ hx hr =>
            not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hfV hIdx (hInBM _ hr)) (hmV.inSpan_sub (by decide) hx)).trans hMPre0.1,
         (hmV.memEqOutside_readPubkey (off := MktOff.dex) (by decide) hMemOut fun _ hx hr =>
            not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hfV hIdx (hInBM _ hr)) (hmV.inSpan_sub (by decide) hx)).trans hMPre0.2.1⟩
      have hPFz : sPost.readU32 (fData + 0) = MAGIC_PORTFOLIO ∧ readPubkey sPost (fData + PflOff.dex) = k0 :=
        ⟨(span_memEqOutside_readU32 hfV (off := 0) (by decide) hMemOut fun _ hx hr => not_inSpan_of_spansDisjoint hDisjH (hInBM _ hr) (hHdrV.inSpan_sub (by decide) hx)).trans hPPre0.1,
         (hfV.memEqOutside_readPubkey (off := PflOff.dex) (by decide) hMemOut fun _ hx hr => not_inSpan_of_spansDisjoint hDisjH (hInBM _ hr) (hHdrV.inSpan_sub (by decide) hx)).trans hPPre0.2⟩
      have hMStP : sPost.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∨ sPost.readU8 (mData + MktOff.status) = STATUS_WINDDOWN ∨ sPost.readU8 (mData + MktOff.status) = STATUS_RESOLVED := by
        have hEqSt : sPost.readU8 (mData + MktOff.status) = sClk.readU8 (mData + MktOff.status) :=
          hmV.memEqOutside_readU8 (off := MktOff.status) (by decide) hMemOut fun hr =>
            not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hfV hIdx (hInBM _ hr)) (hmV.inSpan_sub (w := 1) (by decide) legSlot_in1)
        rcases hMPre0.2.2 with h | h; exact Or.inl (hEqSt.trans h); exact Or.inr (Or.inl (hEqSt.trans h))
      refine ⟨fun hEq => ?_, hMemC, hDFz, hMFz, hPFz, ?_, hMStP⟩
      · have hZClk : SvmPflSlotsZeroClean fData sClk :=
          (svm_pfl_pre_bridge hB h2 hnd2 hPGet hPSz hAgreeClk.2.2).2.2.2.2.1 (hInv.2.2.2.2.1 k2 pPre hPGet hLiveP (hDexP.trans hEq)).2.1
        exact skp_toMktStep hKP k1 (sClk.readU64 (mData + MktOff.marketId)) (fun _ hf' => by cases List.mem_singleton.mp hf'; exact hZClk)
      · exact hmV.memEqOutside_readU64 (off := MktOff.marketId) (by decide) hMemOut fun _ hx hr => hM_BM (by decide) _ hx hr
    · simp only [hOpt2, Bool.false_eq_true, ↓reduceIte] at hRun
      have ⟨_, hRun⟩ := bind_require_ok hRun
      rcases (bind_ok_iff ..).mp hRun with ⟨sf, sSet, hSet, hFree⟩
      have hSetSp := kernel_settleAndRefreshLeg_spec dData mData fData slotIdx curSlot sf false sClk sSet hdV hmV hfV hIdx hDisjDM hDisjDF hDisjMF (hClkSp.mono (by decide)) hSet
      have hSetSlot := settleAndRefreshLeg_preserves_slot_fields hdV hmV hfV hIdx hDisjDM hDisjDF hDisjMF (hClkSp.mono (by decide)) hSet
      have hFreeSp := kernel_freeLegIfEmpty_spec fData slotIdx sSet sPost hfV hIdx hFree
      have hMemC : memEqOutside sPost.mem sClk.mem (MemStackOr fun x => inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan fData PflOff.size x) := fun x hx => by
        have hNSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h)
        have hNFr : ¬ FreeLegFootprint fData slotIdx x := fun h => hx (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_pfl hfV hIdx h))))
        have hNSr : ¬ MemStackOr (SettleRefreshFootprint dData mData fData slotIdx false) x := fun hr =>
          hr.elim hNSt fun hS => by rcases settleRefreshFootprint_sub_accts hdV hmV hfV hIdx hS with h | h | h; exact hx (Or.inr (Or.inl h)); exact hx (Or.inr (Or.inr (Or.inl h))); exact hx (Or.inr (Or.inr (Or.inr h)))
        rw [hFreeSp.1 x hNFr, hSetSp.1 x hNSr]
      have hDisjSR := settleRefresh_hdr_disj (ab := false) hdV hmV hfV hIdx hDisjDM hDisjDF hDisjMF
      have hFr_F := fun {o w : UInt64} (ho : o.toNat + w.toNat ≤ PflOff.headerSize.toNat) x (hx : inSpan (fData + o) w x) hr =>
        not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfV hIdx) hr ((hdrValid_of_pfl hfV).inSpan_sub ho hx)
      have hMem12 : memEqOutside sPost.mem sClk.mem (MemStackOr fun x => SettleRefreshFootprint dData mData fData slotIdx false x ∨ FreeLegFootprint fData slotIdx x) := fun x hx => by
        rw [hFreeSp.1 x (fun h => hx (Or.inr (Or.inr h))), hSetSp.1 x (fun hr => hr.elim (fun h => hx (Or.inl h)) (fun h => hx (Or.inr (Or.inl h))))]
      have hDFz : sPost.readU32 (dData + 0) = MAGIC_DEX ∧ sPost.readU64 (dData + DexOff.nextMarketId) = acctDexNextMarketId dPre :=
        ⟨(span_memEqOutside_readU32 hdV (off := 0) (by decide) hMem12 fun _ hx hr => hr.elim (hDisjSR.1 _ (Or.inl hx)) fun h =>
            spansDisjoint_elim' hDisjDF (hdV.inSpan_sub (by decide) hx) (legPtrAt_inSpan_pfl hfV hIdx h)).trans hDPre0.1,
         (hdV.memEqOutside_readU64 (off := DexOff.nextMarketId) (by decide) hMem12 fun _ hx hr => hr.elim (hDisjSR.1 _ (Or.inr hx)) fun h =>
            spansDisjoint_elim' hDisjDF (hdV.inSpan_sub (by decide) hx) (legPtrAt_inSpan_pfl hfV hIdx h)).trans hDPre0.2⟩
      have hMFz : sPost.readU32 (mData + 0) = MAGIC_MARKET ∧ readPubkey sPost (mData + MktOff.dex) = k0 :=
        ⟨(span_memEqOutside_readU32 hmV (off := 0) (by decide) hMem12 fun _ hx hr => hr.elim (hDisjSR.2.1 _ (Or.inl hx)) fun h =>
            spansDisjoint_elim' hDisjMF (hmV.inSpan_sub (by decide) hx) (legPtrAt_inSpan_pfl hfV hIdx h)).trans hMPre0.1,
         (hmV.memEqOutside_readPubkey (off := MktOff.dex) (by decide) hMem12 fun _ hx hr => hr.elim (hDisjSR.2.1 _ (Or.inr (Or.inl hx))) fun h =>
            spansDisjoint_elim' hDisjMF (hmV.inSpan_sub (by decide) hx) (legPtrAt_inSpan_pfl hfV hIdx h)).trans hMPre0.2.1⟩
      have hPFz : sPost.readU32 (fData + 0) = MAGIC_PORTFOLIO ∧ readPubkey sPost (fData + PflOff.dex) = k0 :=
        ⟨(span_memEqOutside_readU32 hfV (off := 0) (by decide) hMem12 fun _ hx hr => hr.elim (hDisjSR.2.2 _ (Or.inl hx)) (hFr_F (by decide) _ hx)).trans hPPre0.1,
         (hfV.memEqOutside_readPubkey (off := PflOff.dex) (by decide) hMem12 fun _ hx hr => hr.elim (hDisjSR.2.2 _ (Or.inr hx)) (hFr_F (by decide) _ hx)).trans hPPre0.2⟩
      have hMStP : sPost.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∨ sPost.readU8 (mData + MktOff.status) = STATUS_WINDDOWN ∨ sPost.readU8 (mData + MktOff.status) = STATUS_RESOLVED := by
        have hEqSt : sPost.readU8 (mData + MktOff.status) = sClk.readU8 (mData + MktOff.status) :=
          hmV.memEqOutside_readU8 (off := MktOff.status) (by decide) hMem12 fun hr =>
            hr.elim (hDisjSR.2.1 _ (Or.inr (Or.inr (Or.inr ⟨rfl, legSlot_in1⟩)))) fun h =>
              spansDisjoint_elim' hDisjMF (hmV.inSpan_sub (w := 1) (by decide) legSlot_in1) (legPtrAt_inSpan_pfl hfV hIdx h)
        rcases hMPre0.2.2 with h | h; exact Or.inl (hEqSt.trans h); exact Or.inr (Or.inl (hEqSt.trans h))
      refine ⟨fun hEq => ?_, hMemC, hDFz, hMFz, hPFz, ?_, hMStP⟩
      · have hZClk : SvmPflSlotsZeroClean fData sClk :=
          (svm_pfl_pre_bridge hB h2 hnd2 hPGet hPSz hAgreeClk.2.2).2.2.2.2.1 (hInv.2.2.2.2.1 k2 pPre hPGet hLiveP (hDexP.trans hEq)).2.1
        have hK1 := settleAndRefreshLeg_step k1 (sClk.readU64 (mData + MktOff.marketId)) hdV hmV hfV hIdx hDisjDM hDisjDF hDisjMF
          (hClkSp.mono (by decide)) hZClk (fun _ => hSlotClk) hSet
        have hSlotSet : sSet.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0 → readPubkey sSet (Program.legPtrAt fData slotIdx + LegOff.market) = k1 := fun _ =>
          hSetSlot.2.2.1.trans hSlotClk.1
        have hK2 := freeLegIfEmpty_step k1 (sClk.readU64 (mData + MktOff.marketId)) hdV hmV hfV hIdx hDisjDM hDisjDF hDisjMF
          (hK1.zClean _ (by simp)) hSlotSet hFree
        exact hK1.trans hK2
      · have hMidSet : sSet.readU64 (mData + MktOff.marketId) = sClk.readU64 (mData + MktOff.marketId) :=
          hmV.memEqOutside_readU64 (off := MktOff.marketId) (by decide) hSetSp.1 fun _ hx h =>
            hDisjSR.2.1 _ (Or.inr (Or.inr (Or.inl hx))) h
        exact (hmV.memEqOutside_readU64 (off := MktOff.marketId) (by decide) (memEqOutside_weaken hFreeSp.1 (fun _ => Or.inr)) fun _ hx hr =>
          spansDisjoint_elim' hDisjMF (hmV.inSpan_sub (by decide) hx) (legPtrAt_inSpan_pfl hfV hIdx hr)).trans hMidSet
  rcases hBranch with ⟨hStepOpt, hMemC, hDFz, hMFz, hPFz, hMidP, hMStP⟩
  have hClkMemOut : memEqOutside sClk.mem sPre.mem (fun x => x.toNat < STACK_MEM_HI.toNat) :=
    (DoStep.do_getSlot_ok (by have := hSp0.1; omega) hSp0.2 ((prog_getClockSlot_ok_iff_leanSVM ..).mp hClk)).2.2.2.1
  exact threeSlot_post_dexLifecycleInv hB hInv hGlob' hSideAny hCoh' h0 h1 h2 (by decide) (by decide) (by decide)
    hnd0 hnd1 hnd2 hWrt0 hWrt1 hWrt2 hDGet hLiveD hMGet hLiveM hDexM hPGet hLiveP hDexP hAgreeClk hStepOpt
    (fun x hx => (hMemC x hx).trans (hClkMemOut x (fun hlt => hx (Or.inl hlt)))) hDFz hMFz hPFz hMidP hMStP

private theorem sweepDustFootprint_sub_dm {dData mData : Ptr} (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    {x : UInt64} (hx : SweepDustFootprint dData mData x) :
    inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x := by
  rcases hx with h | h | h | h | h | h | h | h | h
  · exact Or.inr (hm.inSpan_sub (by decide) h)
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inr (hm.inSpan_sub (by decide) h)
  · exact Or.inr (hm.inSpan_sub (by decide) h)
  · exact Or.inr (hm.inSpan_sub (by decide) h)
  · exact Or.inr (hm.inSpan_sub (by decide) h)

theorem op17_dispatch_pres
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c)
    {sPost : SvmState} (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    (hSideAny : ∃ ks, ChainAllMktsSideRawSumInv df (commitTx c metas signers sPost) ks)
    (hCoh' : ChainAllPflLegCoherent df (commitTx c metas signers sPost))
    (hRun : Program.handleClaimResolved ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainDexLifecycleInv df pflKeys (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  unfold Program.handleClaimResolved at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨⟨dex, mkt, pfl, ixSl, progId⟩, _, hP, hRun⟩
  obtain ⟨rfl, hLen3, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2⟩ := hv.parseStrict3_ok hP
  have hMLen : 3 ≤ metas.length := by rw [← txAccSpecs_length c metas signers]; exact hLen3
  obtain ⟨h0, h1, h2⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length := ⟨by omega, by omega, by omega⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW1, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW2, hRun⟩
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hW0).1
  have hWrt1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff ..).mp hW1).1
  have hWrt2 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h2 hnd2 ((prog_requireWritable_ok_iff ..).mp hW2).1
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hC0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hC1, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hC2, hRun⟩
  obtain ⟨dPre, hDGet, hDOwn, hDSz, hDMag, hdSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hC0
  obtain ⟨mPre, hMGet, hMOwn, hMSz, hMMag, hmSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h1 hnd1 (by decide) hC1
  obtain ⟨pPre, hPGet, hPOwn, hPSz, hPMag, hpSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h2 hnd2 (by decide) hC2
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, hReqM, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, hReqP, hRun⟩
  let k0 := (metas[0]'h0).key; let k1 := (metas[1]'h1).key; let k2 := (metas[2]'h2).key
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hOrD' : c.acctOrEmpty k0 = dPre := by unfold Chain.acctOrEmpty; rw [hDGet]
  have hOrM' : c.acctOrEmpty k1 = mPre := by unfold Chain.acctOrEmpty; rw [hMGet]
  have hOrP' : c.acctOrEmpty k2 = pPre := by unfold Chain.acctOrEmpty; rw [hPGet]
  have hDexM : acctMktDex mPre = k0 := by
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h1 hnd1 (off := MktOff.dex.toNat) (by rw [hOrM', hMSz]; decide)
    rw [hOrM'] at hR; exact hR.symm.trans ((((prog_requireKeyEq_ok_iff ..).mp hReqM).1).symm.trans hI0.2.2.2.1)
  have hDexP : acctPflDex pPre = k0 := by
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h2 hnd2 (off := PflOff.dex.toNat) (by rw [hOrP', hPSz]; decide)
    rw [hOrP'] at hR; exact hR.symm.trans ((((prog_requireKeyEq_ok_iff ..).mp hReqP).1).symm.trans hI0.2.2.2.1)
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
  have hdV : DexPtrValid dData := ⟨hdSpan.1, hdSpan.2⟩; have hmV : MktPtrValid mData := ⟨hmSpan.1, hmSpan.2⟩; have hfV : PflPtrValid fData := ⟨hpSpan.1, hpSpan.2⟩
  have hSz0 : (c.acctOrEmpty k0).data.size = 136 := by rw [hOrD', hDSz]; rfl
  have hSz1 : (c.acctOrEmpty k1).data.size = 464 := by rw [hOrM', hMSz]; rfl
  have hSz2 : (c.acctOrEmpty k2).data.size = 976 := by rw [hOrP', hPSz]; rfl
  have hDisjDM := txSlot_disj_data_any df.percProgId hB h0 h1 (by decide) hnd0 hnd1 (li := DexOff.size) (lj := MktOff.size) (by rw [hSz0]; decide) (by rw [hSz1]; decide)
  have hDisjDF := txSlot_disj_data_any df.percProgId hB h0 h2 (by decide) hnd0 hnd2 (li := DexOff.size) (lj := PflOff.size) (by rw [hSz0]; decide) (by rw [hSz2]; decide)
  have hDisjMF := txSlot_disj_data_any df.percProgId hB h1 h2 (by decide) hnd1 hnd2 (li := MktOff.size) (lj := PflOff.size) (by rw [hSz1]; decide) (by rw [hSz2]; decide)
  have ⟨hStResB, hRun⟩ := bind_require_ok (bind_loadU8_ok hRun)
  have hStPre : sPre.readU8 (mData + MktOff.status) = STATUS_RESOLVED := beq_iff_eq.mp hStResB
  rcases (bind_ok_iff ..).mp (bind_loadU64_ok hRun) with ⟨slotIdx, sF, hFind, hRun⟩
  rw [findLegLoop_pure _ (sPre.readU64 (mData + MktOff.marketId)) 0 sPre slotIdx sF hFind] at hRun
  have ⟨hIdxB, hRun⟩ := bind_require_ok hRun; have hIdx : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIdxB)
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, hReqMk, hRun⟩
  have ⟨_, hRun⟩ := bind_require_ok (bind_loadU64_ok (bind_loadU8_ok hRun))
  let lp := Program.legPtrAt fData slotIdx; have hLpV := legPtrAt_spanValid hfV hIdx
  have ⟨_, hActPre, hMidPre⟩ := findLegLoop_found fData (sPre.readU64 (mData + MktOff.marketId)) 0 slotIdx sPre sF hFind hIdx
  have hSlotPre : readPubkey sPre (lp + LegOff.market) = k1 ∧ sPre.readU64 (lp + LegOff.marketId) = sPre.readU64 (mData + MktOff.marketId) :=
    ⟨((prog_requireKeyEq_ok_iff ..).mp hReqMk).1.symm.trans hI1.2.2.2.1, hMidPre⟩
  rcases (do_if_val_jp_ok (s := sPre) (bind_loadU64_ok (bind_loadU64_ok (bind_loadU64_ok hRun)))) with ⟨pay, sPay, hPayExec, hRun⟩
  have hSpPre : StackRoom sPre 1024 := ⟨by rw [(serializeTx_resets_runtime c metas signers ix df.percProgId).1]; decide,
    by rw [(serializeTx_resets_runtime c metas signers ix df.percProgId).1]; exact Nat.le_refl _⟩
  have hPayMem : memEqOutside sPay.mem sPre.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by
    split at hPayExec
    · rcases (pure_ok_iff ..).mp hPayExec with ⟨_, rfl⟩; exact fun _ _ => rfl
    · exact fun x hx => (Math.mulDiv64_ok_spec _ _ _ pay sPre sPay (by have := hSpPre.1; omega) hPayExec).2.2.2 x (Or.inr (UInt64.le_iff_toNat_le.mpr (by have := hSpPre.2; omega)))
  rcases (do_if4_jp_ok (s := sPay) hRun) with ⟨sA, hPayBr, hRun⟩
  rcases (do_if_jp_ok (s := sA) hRun) with ⟨sB, hPosBr, hRun⟩
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sC, hSPnl, hRun⟩; rw [storeU64_ok_iff] at hSPnl
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sD, hFree, hSw⟩
  have hFreeSp := kernel_freeLegIfEmpty_spec fData slotIdx sC sD hfV hIdx hFree
  have hSwSp := kernel_sweepResolvedDust_spec dData mData sD sPost hdV hmV hDisjDM hSw
  have hStkLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hBktPA : SvmBktDelta dData mData [fData] sPay sA ∧
      (∀ o w, o.toNat + w.toNat ≤ DexOff.size.toNat → ({ off := o, size := w } : FieldSpan).disjoint { off := DexOff.totalResidual, size := 8 } = true →
        ({ off := o, size := w } : FieldSpan).disjoint { off := DexOff.totalCapital, size := 8 } = true →
        ∀ x, inSpan (dData + o) w x → sA.mem x = sPay.mem x) ∧
      (∀ o w, o.toNat + w.toNat ≤ MktOff.size.toNat → ({ off := o, size := w } : FieldSpan).disjoint { off := MktOff.realizedPool, size := 8 } = true →
        ∀ x, inSpan (mData + o) w x → sA.mem x = sPay.mem x) ∧
      (∀ o w, o.toNat + w.toNat ≤ PflOff.size.toNat → ({ off := o, size := w } : FieldSpan).disjoint { off := PflOff.capital, size := 8 } = true →
        ∀ x, inSpan (fData + o) w x → sA.mem x = sPay.mem x) ∧
      memEqOutside sA.mem sPay.mem (fun x => inSpan (mData + MktOff.realizedPool) 8 x ∨ inSpan (dData + DexOff.totalResidual) 8 x ∨
        inSpan (fData + PflOff.capital) 8 x ∨ inSpan (dData + DexOff.totalCapital) 8 x) := by
    split at hPayBr
    · rcases (bind_ok_iff ..).mp hPayBr with ⟨_, sa1, h1', hRest⟩; rcases (bind_ok_iff ..).mp hRest with ⟨_, sa2, h2', hRest⟩
      rcases (bind_ok_iff ..).mp hRest with ⟨_, sa3, h3', h4'⟩
      have s1 := subU64At_step hmV (by decide) h1'; have s2 := subU64At_step hdV (by decide) h2'
      have s3 := addU64At_step hfV (by decide) h3'; have s4 := addU64At_step hdV (by decide) h4'
      have hMem : memEqOutside sA.mem sPay.mem (fun x => inSpan (mData + MktOff.realizedPool) 8 x ∨ inSpan (dData + DexOff.totalResidual) 8 x ∨
          inSpan (fData + PflOff.capital) 8 x ∨ inSpan (dData + DexOff.totalCapital) 8 x) := fun x hx => by
        rw [s4.1 x (fun hi => hx (Or.inr (Or.inr (Or.inr hi)))), s3.1 x (fun hi => hx (Or.inr (Or.inr (Or.inl hi)))),
            s2.1 x (fun hi => hx (Or.inr (Or.inl hi))), s1.1 x (fun hi => hx (Or.inl hi))]
      have hMR := readU64_eq_of_memEqRange (s1 := sA) (s2 := sa1) (hmV.off_noWrap (off := MktOff.realizedPool) (w := 8) (by decide) (by decide)).2.1 fun x hx => by
        rw [s4.1 x (fun hi => spansDisjoint_elim' hDisjDM (hdV.inSpan_sub (by decide) hi) (hmV.inSpan_sub (by decide) hx)),
            s3.1 x (fun hi => spansDisjoint_elim' hDisjMF (hmV.inSpan_sub (by decide) hx) (hfV.inSpan_sub (by decide) hi)),
            s2.1 x (fun hi => spansDisjoint_elim' hDisjDM (hdV.inSpan_sub (by decide) hi) (hmV.inSpan_sub (by decide) hx))]
      have hDR := readU64_eq_of_memEqRange (s1 := sA) (s2 := sa2) (hdV.off_noWrap (off := DexOff.totalResidual) (w := 8) (by decide) (by decide)).2.1 fun x hx => by
        rw [s4.1 x (fun hi => spanValid_field_disj hdV (by decide) (by decide) (by decide) hx hi),
            s3.1 x (fun hi => spansDisjoint_elim' hDisjDF (hdV.inSpan_sub (by decide) hx) (hfV.inSpan_sub (by decide) hi))]
      have hDR1 := hdV.memEqOutside_readU64 (off := DexOff.totalResidual) (by decide) (memEqOutside_weaken s1.1 (fun _ => Or.inr)) fun _ hx hr =>
        spansDisjoint_elim' hDisjDM (hdV.inSpan_sub (by decide) hx) (hmV.inSpan_sub (by decide) hr)
      have hFC := hfV.memEqOutside_readU64 (off := PflOff.capital) (by decide) (memEqOutside_weaken s4.1 (fun _ => Or.inr)) fun _ hx hr =>
        spansDisjoint_elim' hDisjDF (hdV.inSpan_sub (by decide) hr) (hfV.inSpan_sub (by decide) hx)
      have hFC2 := readU64_eq_of_memEqRange (s1 := sa2) (s2 := sPay) (hfV.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1 fun x hx => by
        rw [s2.1 x (fun hi => spansDisjoint_elim' hDisjDF (hdV.inSpan_sub (by decide) hi) (hfV.inSpan_sub (by decide) hx)),
            s1.1 x (fun hi => spansDisjoint_elim' hDisjMF (hmV.inSpan_sub (by decide) hi) (hfV.inSpan_sub (by decide) hx))]
      have hDC3 := readU64_eq_of_memEqRange (s1 := sa3) (s2 := sPay) (hdV.off_noWrap (off := DexOff.totalCapital) (w := 8) (by decide) (by decide)).2.1 fun x hx => by
        rw [s3.1 x (fun hi => spansDisjoint_elim' hDisjDF (hdV.inSpan_sub (by decide) hx) (hfV.inSpan_sub (by decide) hi)),
            s2.1 x (fun hi => spanValid_field_disj hdV (by decide) (by decide) (by decide) hx hi),
            s1.1 x (fun hi => spansDisjoint_elim' hDisjDM (hdV.inSpan_sub (by decide) hx) (hmV.inSpan_sub (by decide) hi))]
      have hNotM : ∀ {o : UInt64}, o.toNat + 8 ≤ MktOff.size.toNat → ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.realizedPool, size := 8 } = true →
          ∀ x, inSpan (mData + o) 8 x → ¬ (inSpan (mData + MktOff.realizedPool) 8 x ∨ inSpan (dData + DexOff.totalResidual) 8 x ∨ inSpan (fData + PflOff.capital) 8 x ∨ inSpan (dData + DexOff.totalCapital) 8 x) :=
        fun ho hd' x hx hr => hr.elim (spanValid_field_disj hmV ho (by decide) hd' hx) fun h => h.elim
          (fun h1 => spansDisjoint_elim' hDisjDM (hdV.inSpan_sub (by decide) h1) (hmV.inSpan_sub ho hx))
          (fun h => h.elim (fun h2 => spansDisjoint_elim' hDisjMF (hmV.inSpan_sub ho hx) (hfV.inSpan_sub (by decide) h2))
            (fun h3 => spansDisjoint_elim' hDisjDM (hdV.inSpan_sub (by decide) h3) (hmV.inSpan_sub ho hx)))
      have hNotD : ∀ {o : UInt64}, o.toNat + 8 ≤ DexOff.size.toNat → ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalResidual, size := 8 } = true →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalCapital, size := 8 } = true →
          ∀ x, inSpan (dData + o) 8 x → ¬ (inSpan (mData + MktOff.realizedPool) 8 x ∨ inSpan (dData + DexOff.totalResidual) 8 x ∨ inSpan (fData + PflOff.capital) 8 x ∨ inSpan (dData + DexOff.totalCapital) 8 x) :=
        fun ho hd1 hd2 x hx hr => hr.elim (fun h1 => spansDisjoint_elim' hDisjDM (hdV.inSpan_sub ho hx) (hmV.inSpan_sub (by decide) h1)) fun h =>
          h.elim (spanValid_field_disj hdV ho (by decide) hd1 hx) fun h =>
          h.elim (fun h2 => spansDisjoint_elim' hDisjDF (hdV.inSpan_sub ho hx) (hfV.inSpan_sub (by decide) h2)) (spanValid_field_disj hdV ho (by decide) hd2 hx)
      refine ⟨⟨by have := s1.2.2; have := s2.2.2; rw [hMR, hDR, ← hDR1]; omega,
          by rw [hmV.memEqOutside_readU64 (by decide) (memEqOutside_weaken hMem (fun _ => Or.inr)) (hNotM (by decide) (by decide)),
                 hdV.memEqOutside_readU64 (by decide) (memEqOutside_weaken hMem (fun _ => Or.inr)) (hNotD (by decide) (by decide) (by decide))],
          by rw [hmV.memEqOutside_readU64 (by decide) (memEqOutside_weaken hMem (fun _ => Or.inr)) (hNotM (by decide) (by decide)),
                 hdV.memEqOutside_readU64 (by decide) (memEqOutside_weaken hMem (fun _ => Or.inr)) (hNotD (by decide) (by decide) (by decide))],
          by rw [hmV.memEqOutside_readU64 (by decide) (memEqOutside_weaken hMem (fun _ => Or.inr)) (hNotM (by decide) (by decide)),
                 hdV.memEqOutside_readU64 (by decide) (memEqOutside_weaken hMem (fun _ => Or.inr)) (hNotD (by decide) (by decide) (by decide))],
          by unfold svmPflTotalCap; simp only [sumListMap]
             have hFL_A := hfV.memEqOutside_readU64 (off := PflOff.totalLockedMm) (by decide) (memEqOutside_weaken hMem (fun _ => Or.inr)) (fun x hx hr =>
                hr.elim (fun h1 => spansDisjoint_elim' hDisjMF (hmV.inSpan_sub (by decide) h1) (hfV.inSpan_sub (by decide) hx)) fun h =>
                h.elim (fun h2 => spansDisjoint_elim' hDisjDF (hdV.inSpan_sub (by decide) h2) (hfV.inSpan_sub (by decide) hx)) fun h =>
                h.elim (spanValid_field_disj hfV (by decide) (by decide) (by decide) hx) (fun h3 => spansDisjoint_elim' hDisjDF (hdV.inSpan_sub (by decide) h3) (hfV.inSpan_sub (by decide) hx)))
             have := s3.2.2; have := s4.2.2; rw [hFC, ← hFC2, hFL_A, ← hDC3]; omega⟩,
        fun o w ho hd1 hd2 x hx => hMem x fun hr => hr.elim (fun h => spansDisjoint_elim' hDisjDM (hdV.inSpan_sub ho hx) (hmV.inSpan_sub (by decide) h)) fun hr =>
          hr.elim (spanValid_field_disj hdV ho (by decide) hd1 hx) fun hr => hr.elim (fun h => spansDisjoint_elim' hDisjDF (hdV.inSpan_sub ho hx) (hfV.inSpan_sub (by decide) h)) (spanValid_field_disj hdV ho (by decide) hd2 hx),
        fun o w ho hd1 x hx => hMem x fun hr => hr.elim (spanValid_field_disj hmV ho (by decide) hd1 hx) fun hr =>
          hr.elim (fun h => spansDisjoint_elim' hDisjDM (hdV.inSpan_sub (by decide) h) (hmV.inSpan_sub ho hx)) fun hr =>
          hr.elim (fun h => spansDisjoint_elim' hDisjMF (hmV.inSpan_sub ho hx) (hfV.inSpan_sub (by decide) h)) (fun h => spansDisjoint_elim' hDisjDM (hdV.inSpan_sub (by decide) h) (hmV.inSpan_sub ho hx)),
        fun o w ho hd1 x hx => hMem x fun hr => hr.elim (fun h => spansDisjoint_elim' hDisjMF (hmV.inSpan_sub (by decide) h) (hfV.inSpan_sub ho hx)) fun hr =>
          hr.elim (fun h => spansDisjoint_elim' hDisjDF (hdV.inSpan_sub (by decide) h) (hfV.inSpan_sub ho hx)) fun hr =>
          hr.elim (spanValid_field_disj hfV ho (by decide) hd1 hx) (fun h => spansDisjoint_elim' hDisjDF (hdV.inSpan_sub (by decide) h) (hfV.inSpan_sub ho hx)),
        hMem⟩
    · rcases (pure_ok_iff ..).mp hPayBr with ⟨_, rfl⟩
      exact ⟨sbd_refl _ _ _ _, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, memEqOutside_refl _ _⟩
  have hPosB : memEqOutside sB.mem sA.mem (inSpan (mData + MktOff.totalPosPnl) 8) ∧
      (sB.readU64 (mData + MktOff.totalPosPnl)).toNat + (sPre.readU64 (lp + LegOff.posPnl)).toNat = (sPre.readU64 (mData + MktOff.totalPosPnl)).toNat := by
    have hPnlA : sA.readU64 (lp + LegOff.posPnl) = sPre.readU64 (lp + LegOff.posPnl) := by
      have h8n : (8 : UInt64).toNat = 8 := rfl
      have hHdrV := hdrValid_of_pfl hfV; have hDisjH := legPtrAt_disj_hdr hfV hIdx
      dsimp only [lp]
      exact readU64_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.posPnl) (w := 8) (by decide) (by decide)).2.1 fun x hx => by
        have hxf := legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (by decide) hx)
        rw [hBktPA.2.2.2.2 x (fun hr => hr.elim (fun h1 => spansDisjoint_elim' hDisjMF (hmV.inSpan_sub (by decide) h1) hxf) fun hr =>
              hr.elim (fun h2 => spansDisjoint_elim' hDisjDF (hdV.inSpan_sub (by decide) h2) hxf) fun hr =>
              hr.elim (fun h3 => not_inSpan_of_spansDisjoint hDisjH (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h3))
                (fun h4 => spansDisjoint_elim' hDisjDF (hdV.inSpan_sub (by decide) h4) hxf)),
            hPayMem x (by have := hfV.1; have := hxf.1; omega)]
    have hMPA : sA.readU64 (mData + MktOff.totalPosPnl) = sPre.readU64 (mData + MktOff.totalPosPnl) :=
      readU64_eq_of_memEqRange (hmV.off_noWrap (by decide) (by decide)).2.1 fun x hx => by
        rw [hBktPA.2.2.1 _ _ (by decide) (by decide) x hx, hPayMem x (by have := hmV.1; have := (hmV.inSpan_sub (by decide) hx).1; omega)]
    split at hPosBr
    · next hPos =>
      have s5 := subU64At_step hmV (by decide) hPosBr
      change sPre.readU64 (lp + LegOff.posPnl) > 0 at hPos
      exact ⟨s5.1, by rw [s5.2.2, hMPA]⟩
    · next hZ =>
      rcases (pure_ok_iff ..).mp hPosBr with ⟨_, rfl⟩
      change ¬ sPre.readU64 (lp + LegOff.posPnl) > 0 at hZ
      have hz0 : sPre.readU64 (lp + LegOff.posPnl) = 0 :=
        Classical.byContradiction fun hnz => hZ (UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h => hnz (UInt64.toNat_inj.mp h)))
      exact ⟨memEqOutside_refl _ _, by rw [hMPA, hz0, UInt64.toNat_zero, Nat.add_zero]⟩
  have hMemC : memEqOutside sPost.mem sPre.mem (MemStackOr fun x => inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan fData PflOff.size x) := fun x hx => by
    have hNSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h)
    have hND : ¬ inSpan dData DexOff.size x := fun h => hx (Or.inr (Or.inl h))
    have hNM : ¬ inSpan mData MktOff.size x := fun h => hx (Or.inr (Or.inr (Or.inl h)))
    have hNP : ¬ inSpan fData PflOff.size x := fun h => hx (Or.inr (Or.inr (Or.inr h)))
    rw [hSwSp.1 x (fun h => (sweepDustFootprint_sub_dm hdV hmV h).elim hND hNM),
        hFreeSp.1 x (fun h => hNP (legPtrAt_inSpan_pfl hfV hIdx h)),
        hSPnl, mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (fun h => hNP (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (by decide) h))),
        hPosB.1 x (fun h => hNM (hmV.inSpan_sub (by decide) h)),
        hBktPA.2.2.2.2 x (fun hr => hr.elim (fun h => hNM (hmV.inSpan_sub (by decide) h)) fun hr => hr.elim (fun h => hND (hdV.inSpan_sub (by decide) h)) fun hr =>
          hr.elim (fun h => hNP (hfV.inSpan_sub (by decide) h)) (fun h => hND (hdV.inSpan_sub (by decide) h))),
        hPayMem x hNSt]
  have hAgreePre : (∀ x, inSpan dData DexOff.size x → sPre.mem x = sPre.mem x) ∧
      (∀ x, inSpan mData MktOff.size x → sPre.mem x = sPre.mem x) ∧
      (∀ x, inSpan fData PflOff.size x → sPre.mem x = sPre.mem x) := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hDFz : sPost.readU32 (dData + 0) = MAGIC_DEX ∧ sPost.readU64 (dData + DexOff.nextMarketId) = acctDexNextMarketId dPre := by
    have hNotSw : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ DexOff.size.toNat → o.toNat + w.toNat ≤ 80 →
        ∀ x, inSpan (dData + o) w x → ¬ SweepDustFootprint dData mData x := fun ho hb x hx hS => by
      have dj : ∀ {o2 : UInt64}, o2.toNat + 8 ≤ DexOff.size.toNat → 104 ≤ o2.toNat → ¬ inSpan (dData + o2) 8 x := fun ho2 hge h =>
        spanValid_field_disj hdV ho ho2 (by simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq]; change _ ∨ _; omega) hx h
      rcases hS with h | h | h | h | h | h | h | h | h
      · exact spansDisjoint_elim' hDisjDM (hdV.inSpan_sub ho hx) (hmV.inSpan_sub (by decide) h)
      · exact dj (by decide) (by decide) h
      · exact dj (by decide) (by decide) h
      · exact dj (by decide) (by decide) h
      · exact dj (by decide) (by decide) h
      · exact spansDisjoint_elim' hDisjDM (hdV.inSpan_sub ho hx) (hmV.inSpan_sub (by decide) h)
      · exact spansDisjoint_elim' hDisjDM (hdV.inSpan_sub ho hx) (hmV.inSpan_sub (by decide) h)
      · exact spansDisjoint_elim' hDisjDM (hdV.inSpan_sub ho hx) (hmV.inSpan_sub (by decide) h)
      · exact spansDisjoint_elim' hDisjDM (hdV.inSpan_sub ho hx) (hmV.inSpan_sub (by decide) h)
    have hMemD : ∀ {o w : UInt64} (ho : o.toNat + w.toNat ≤ DexOff.size.toNat) (hb : o.toNat + w.toNat ≤ 80),
        ∀ x, inSpan (dData + o) w x → sPost.mem x = sPre.mem x := fun {o w} ho hb x hx => by
      rw [hSwSp.1 x (hNotSw ho hb x hx),
          hFreeSp.1 x (fun h => spansDisjoint_elim' hDisjDF (hdV.inSpan_sub ho hx) (legPtrAt_inSpan_pfl hfV hIdx h)),
          hSPnl, mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1
            (fun h => spansDisjoint_elim' hDisjDF (hdV.inSpan_sub ho hx) (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (by decide) h))),
          hPosB.1 x (fun h => spansDisjoint_elim' hDisjDM (hdV.inSpan_sub ho hx) (hmV.inSpan_sub (by decide) h)),
          hBktPA.2.1 o w ho (by simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq]; change _ ∨ _; have : DexOff.totalResidual.toNat = 112 := rfl; omega)
            (by simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq]; change _ ∨ _; have : DexOff.totalCapital.toNat = 96 := rfl; omega) x hx,
          hPayMem x (by have := hdV.1; have := (hdV.inSpan_sub ho hx).1; omega)]
    refine ⟨(readU32_eq_of_memEqRange (hdV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 (hMemD (by decide) (by decide))).trans ?_,
            (readU64_eq_of_memEqRange (hdV.off_noWrap (off := DexOff.nextMarketId) (w := 8) (by decide) (by decide)).2.1 (hMemD (by decide) (by decide))).trans ?_⟩
    · exact (serializeTx_slot_readU32_at c metas signers ix df.percProgId hB h0 hnd0 hDGet 0 (by rw [hDSz]; decide)).trans hDMag
    · unfold acctDexNextMarketId; exact serializeTx_slot_readU64_at c metas signers ix df.percProgId hB h0 hnd0 hDGet DexOff.nextMarketId (by rw [hDSz]; decide)
  have hMemM_lo : ∀ {o w : UInt64} (ho : o.toNat + w.toNat ≤ MktOff.size.toNat) (hb : o.toNat + w.toNat ≤ 48),
      ∀ x, inSpan (mData + o) w x → sPost.mem x = sPre.mem x := fun {o w} ho hb x hx => by
    have hNSt : ¬ x.toNat < STACK_MEM_HI.toNat := by have := hmV.1; have := (hmV.inSpan_sub ho hx).1; omega
    have hNotSw : ¬ SweepDustFootprint dData mData x := fun hS => by
      have djM : ∀ {o2 : UInt64}, o2.toNat + 8 ≤ MktOff.size.toNat → 176 ≤ o2.toNat → ¬ inSpan (mData + o2) 8 x := fun ho2 hge h =>
        spanValid_field_disj hmV ho ho2 (by simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq]; change _ ∨ _; omega) hx h
      rcases hS with h | h | h | h | h | h | h | h | h
      · exact djM (by decide) (by decide) h
      · exact spansDisjoint_elim' hDisjDM (hdV.inSpan_sub (by decide) h) (hmV.inSpan_sub ho hx)
      · exact spansDisjoint_elim' hDisjDM (hdV.inSpan_sub (by decide) h) (hmV.inSpan_sub ho hx)
      · exact spansDisjoint_elim' hDisjDM (hdV.inSpan_sub (by decide) h) (hmV.inSpan_sub ho hx)
      · exact spansDisjoint_elim' hDisjDM (hdV.inSpan_sub (by decide) h) (hmV.inSpan_sub ho hx)
      · exact djM (by decide) (by decide) h
      · exact djM (by decide) (by decide) h
      · exact djM (by decide) (by decide) h
      · exact djM (by decide) (by decide) h
    rw [hSwSp.1 x hNotSw, hFreeSp.1 x (fun h => spansDisjoint_elim' hDisjMF (hmV.inSpan_sub ho hx) (legPtrAt_inSpan_pfl hfV hIdx h)),
        hSPnl, mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1
          (fun h => spansDisjoint_elim' hDisjMF (hmV.inSpan_sub ho hx) (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (by decide) h))),
        hPosB.1 x (spanValid_field_disj hmV ho (by decide) (by simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq]; change _ ∨ _; have : MktOff.totalPosPnl.toNat = 192 := rfl; omega) hx),
        hBktPA.2.2.1 o w ho (by simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq]; change _ ∨ _; have : MktOff.realizedPool.toNat = 176 := rfl; omega) x hx,
        hPayMem x hNSt]
  have hMFz : sPost.readU32 (mData + 0) = MAGIC_MARKET ∧ readPubkey sPost (mData + MktOff.dex) = k0 :=
    ⟨(readU32_eq_of_memEqRange (hmV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 (hMemM_lo (by decide) (by decide))).trans
        ((serializeTx_slot_readU32_at c metas signers ix df.percProgId hB h1 hnd1 hMGet 0 (by rw [hMSz]; decide)).trans hMMag),
     (readPubkey_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1 (hMemM_lo (by decide) (by decide))).trans
        (by rw [← hDexM]; unfold acctMktDex; exact serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB h1 hnd1 hMGet MktOff.dex (by rw [hMSz]; decide))⟩
  have hMidEqP : sPost.readU64 (mData + MktOff.marketId) = sPre.readU64 (mData + MktOff.marketId) :=
    readU64_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.marketId) (w := 8) (by decide) (by decide)).2.1 (hMemM_lo (by decide) (by decide))
  have hMStP : sPost.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∨ sPost.readU8 (mData + MktOff.status) = STATUS_WINDDOWN ∨ sPost.readU8 (mData + MktOff.status) = STATUS_RESOLVED :=
    Or.inr (Or.inr (by rw [show sPost.readU8 (mData + MktOff.status) = sPre.readU8 (mData + MktOff.status) from hMemM_lo (w := 1) (by decide) (by decide) _ legSlot_in1]; exact hStPre))
  have hMemF_lo : ∀ {o w : UInt64} (ho : o.toNat + w.toNat ≤ PflOff.headerSize.toNat) (_hb : o.toNat + w.toNat ≤ 80),
      ∀ x, inSpan (fData + o) w x → sPost.mem x = sPre.mem x := fun {o w} ho hb x hx => by
    have hSzLe : o.toNat + w.toNat ≤ PflOff.size.toNat := by have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
    have hNSt : ¬ x.toNat < STACK_MEM_HI.toNat := by have := hfV.1; have := (hfV.inSpan_sub hSzLe hx).1; omega
    have hHdrV := hdrValid_of_pfl hfV
    rw [hSwSp.1 x (fun h => (sweepDustFootprint_sub_dm hdV hmV h).elim
          (fun h1 => spansDisjoint_elim' hDisjDF h1 (hfV.inSpan_sub hSzLe hx))
          (fun h2 => spansDisjoint_elim' hDisjMF h2 (hfV.inSpan_sub hSzLe hx))),
        hFreeSp.1 x (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfV hIdx) h (hHdrV.inSpan_sub ho hx)),
        hSPnl, mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1
          (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfV hIdx) (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub ho hx)),
        hPosB.1 x (fun h => spansDisjoint_elim' hDisjMF (hmV.inSpan_sub (by decide) h) (hfV.inSpan_sub hSzLe hx)),
        hBktPA.2.2.2.1 o w hSzLe (by simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq]; change _ ∨ _; have : PflOff.capital.toNat = 88 := rfl; omega) x hx,
        hPayMem x hNSt]
  have hPFz : sPost.readU32 (fData + 0) = MAGIC_PORTFOLIO ∧ readPubkey sPost (fData + PflOff.dex) = k0 :=
    ⟨(readU32_eq_of_memEqRange (hfV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 (hMemF_lo (by decide) (by decide))).trans
        ((serializeTx_slot_readU32_at c metas signers ix df.percProgId hB h2 hnd2 hPGet 0 (by rw [hPSz]; decide)).trans hPMag),
     (readPubkey_eq_of_memEqRange (hfV.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1 (hMemF_lo (by decide) (by decide))).trans
        (by rw [← hDexP]; unfold acctPflDex; exact serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB h2 hnd2 hPGet PflOff.dex (by rw [hPSz]; decide))⟩
  have hStep : k0 = df.dexKey → SvmMktStep dData mData k1 (sPre.readU64 (mData + MktOff.marketId)) [fData] sPre sPost := fun hEq => by
    have hZPre : SvmPflSlotsZeroClean fData sPre :=
      (svm_pfl_pre_bridge hB h2 hnd2 hPGet hPSz hAgreePre.2.2).2.2.2.2.1 (hInv.2.2.2.2.1 k2 pPre hPGet ⟨hPOwn, hPSz, hPMag⟩ (hDexP.trans hEq)).2.1
    have hK0Pay := SvmMktStep.of_accMem k1 (sPre.readU64 (mData + MktOff.marketId)) hdV hmV
      (fun f hf' => by cases List.mem_singleton.mp hf'; exact hfV)
      (fun f hf' => by cases List.mem_singleton.mp hf'; exact hZPre)
      (fun x hx => hPayMem x hx)
    have hBCMem : memEqOutside sC.mem sA.mem (MemStackOr fun x => inSpan (mData + MktOff.totalPosPnl) 8 x ∨ inSpan (lp + LegOff.posPnl) 8 x) := fun x hx => by
      rw [hSPnl, mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (fun h => hx (Or.inr (Or.inr h))),
          hPosB.1 x (fun h => hx (Or.inr (Or.inl h)))]
    have hPayC : memEqOutside sC.mem sPay.mem (MemStackOr fun x => inSpan (mData + MktOff.realizedPool) 8 x ∨ inSpan (dData + DexOff.totalResidual) 8 x ∨
        inSpan (fData + PflOff.capital) 8 x ∨ inSpan (dData + DexOff.totalCapital) 8 x ∨ inSpan (mData + MktOff.totalPosPnl) 8 x ∨ inSpan (lp + LegOff.posPnl) 8 x) := fun x hx => by
      rw [hBCMem x (fun hr => hr.elim (fun h => hx (Or.inl h)) fun hr' => hr'.elim (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))),
          hBktPA.2.2.2.2 x (fun hr => hr.elim (fun h => hx (Or.inr (Or.inl h))) fun hr' => hr'.elim (fun h => hx (Or.inr (Or.inr (Or.inl h)))) fun hr'' => hr''.elim (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))]
    have hDisjH := legPtrAt_disj_hdr hfV hIdx; have hHdrV := hdrValid_of_pfl hfV
    have hPayC_M : ∀ {o : UInt64}, o.toNat + 8 ≤ MktOff.size.toNat → ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.realizedPool, size := 8 } = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.totalPosPnl, size := 8 } = true →
        ∀ x, inSpan (mData + o) 8 x → sC.mem x = sPay.mem x := fun ho d1 d2 x hx => hPayC x fun hr =>
      hr.elim (fun hlt => by have := hmV.1; have := (hmV.inSpan_sub ho hx).1; omega) fun hr =>
      hr.elim (spanValid_field_disj hmV ho (by decide) d1 hx) fun hr =>
      hr.elim (fun h => spansDisjoint_elim' hDisjDM (hdV.inSpan_sub (by decide) h) (hmV.inSpan_sub ho hx)) fun hr =>
      hr.elim (fun h => spansDisjoint_elim' hDisjMF (hmV.inSpan_sub ho hx) (hfV.inSpan_sub (by decide) h)) fun hr =>
      hr.elim (fun h => spansDisjoint_elim' hDisjDM (hdV.inSpan_sub (by decide) h) (hmV.inSpan_sub ho hx)) fun hr =>
      hr.elim (spanValid_field_disj hmV ho (by decide) d2 hx) fun h =>
        spansDisjoint_elim' hDisjMF (hmV.inSpan_sub ho hx) (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (by decide) h))
    have hPayC_D : ∀ {o : UInt64}, o.toNat + 8 ≤ DexOff.size.toNat → ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalResidual, size := 8 } = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalCapital, size := 8 } = true →
        ∀ x, inSpan (dData + o) 8 x → sC.mem x = sPay.mem x := fun ho d1 d2 x hx => hPayC x fun hr =>
      hr.elim (fun hlt => by have := hdV.1; have := (hdV.inSpan_sub ho hx).1; omega) fun hr =>
      hr.elim (fun h => spansDisjoint_elim' hDisjDM (hdV.inSpan_sub ho hx) (hmV.inSpan_sub (by decide) h)) fun hr =>
      hr.elim (spanValid_field_disj hdV ho (by decide) d1 hx) fun hr =>
      hr.elim (fun h => spansDisjoint_elim' hDisjDF (hdV.inSpan_sub ho hx) (hfV.inSpan_sub (by decide) h)) fun hr =>
      hr.elim (spanValid_field_disj hdV ho (by decide) d2 hx) fun hr =>
      hr.elim (fun h => spansDisjoint_elim' hDisjDM (hdV.inSpan_sub ho hx) (hmV.inSpan_sub (by decide) h)) fun h =>
        spansDisjoint_elim' hDisjDF (hdV.inSpan_sub ho hx) (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (by decide) h))
    have hBktPC : SvmBktDelta dData mData [fData] sPay sC :=
      ⟨by rw [hmV.memEqOutside_readU64 (by decide) hBCMem (fun x hx hr => hr.elim (spanValid_field_disj hmV (by decide) (by decide) (by decide) hx)
            (fun h => spansDisjoint_elim' hDisjMF (hmV.inSpan_sub (by decide) hx) (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (by decide) h)))),
            hdV.memEqOutside_readU64 (by decide) hBCMem (fun x hx hr => hr.elim (fun h => spansDisjoint_elim' hDisjDM (hdV.inSpan_sub (by decide) hx) (hmV.inSpan_sub (by decide) h))
              (fun h => spansDisjoint_elim' hDisjDF (hdV.inSpan_sub (by decide) hx) (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (by decide) h))))]; exact hBktPA.1.1,
       by rw [readU64_eq_of_memEqRange (hmV.off_noWrap (by decide) (by decide)).2.1 (hPayC_M (by decide) (by decide) (by decide)),
              readU64_eq_of_memEqRange (hdV.off_noWrap (by decide) (by decide)).2.1 (hPayC_D (by decide) (by decide) (by decide))],
       by rw [readU64_eq_of_memEqRange (hmV.off_noWrap (by decide) (by decide)).2.1 (hPayC_M (by decide) (by decide) (by decide)),
              readU64_eq_of_memEqRange (hdV.off_noWrap (by decide) (by decide)).2.1 (hPayC_D (by decide) (by decide) (by decide))],
       by rw [readU64_eq_of_memEqRange (hmV.off_noWrap (by decide) (by decide)).2.1 (hPayC_M (by decide) (by decide) (by decide)),
              readU64_eq_of_memEqRange (hdV.off_noWrap (by decide) (by decide)).2.1 (hPayC_D (by decide) (by decide) (by decide))],
       by have hFC_BC := hfV.memEqOutside_readU64 (off := PflOff.capital) (by decide) hBCMem fun x hx hr =>
            hr.elim (fun h => spansDisjoint_elim' hDisjMF (hmV.inSpan_sub (by decide) h) (hfV.inSpan_sub (by decide) hx))
              (fun h => not_inSpan_of_spansDisjoint hDisjH (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by decide) hx))
          have hFL_BC := hfV.memEqOutside_readU64 (off := PflOff.totalLockedMm) (by decide) hBCMem fun x hx hr =>
            hr.elim (fun h => spansDisjoint_elim' hDisjMF (hmV.inSpan_sub (by decide) h) (hfV.inSpan_sub (by decide) hx))
              (fun h => not_inSpan_of_spansDisjoint hDisjH (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by decide) hx))
          have hDC_BC := hdV.memEqOutside_readU64 (off := DexOff.totalCapital) (by decide) hBCMem fun x hx hr =>
            hr.elim (fun h => spansDisjoint_elim' hDisjDM (hdV.inSpan_sub (by decide) hx) (hmV.inSpan_sub (by decide) h))
              (fun h => spansDisjoint_elim' hDisjDF (hdV.inSpan_sub (by decide) hx) (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (by decide) h)))
          have hc := hBktPA.1.cap_dC; simp only [sumListMap, svmPflTotalCap] at hc ⊢; rw [hFC_BC, hFL_BC, hDC_BC]; exact hc⟩
    have hDisjS : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ PflOff.legStride.toNat →
        ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.posPnl, size := 8 } = true →
        ∀ x, inSpan (lp + o) w x → ¬ (inSpan (mData + MktOff.realizedPool) 8 x ∨ inSpan (dData + DexOff.totalResidual) 8 x ∨
          inSpan (fData + PflOff.capital) 8 x ∨ inSpan (dData + DexOff.totalCapital) 8 x ∨ inSpan (mData + MktOff.totalPosPnl) 8 x ∨ inSpan (lp + LegOff.posPnl) 8 x) :=
      fun ho hd1 x hx hr =>
      hr.elim (fun h => spansDisjoint_elim' hDisjMF (hmV.inSpan_sub (by decide) h) (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub ho hx))) fun hr =>
      hr.elim (fun h => spansDisjoint_elim' hDisjDF (hdV.inSpan_sub (by decide) h) (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub ho hx))) fun hr =>
      hr.elim (fun h => not_inSpan_of_spansDisjoint hDisjH (hLpV.inSpan_sub ho hx) (hHdrV.inSpan_sub (by decide) h)) fun hr =>
      hr.elim (fun h => spansDisjoint_elim' hDisjDF (hdV.inSpan_sub (by decide) h) (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub ho hx))) fun hr =>
      hr.elim (fun h => spansDisjoint_elim' hDisjMF (hmV.inSpan_sub (by decide) h) (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub ho hx)))
        (spanValid_field_disj hLpV ho (by decide) hd1 hx)
    have hActC : sC.readU8 (lp + LegOff.active) = sPay.readU8 (lp + LegOff.active) :=
      hLpV.memEqOutside_readU8 (off := LegOff.active) (by decide) hPayC (hDisjS (by decide) (by decide) _ legSlot_in1)
    have hMidC : sC.readU64 (lp + LegOff.marketId) = sPay.readU64 (lp + LegOff.marketId) :=
      hLpV.memEqOutside_readU64 (off := LegOff.marketId) (by decide) hPayC (hDisjS (by decide) (by decide))
    have hMktC : readPubkey sC (lp + LegOff.market) = readPubkey sPay (lp + LegOff.market) :=
      hLpV.memEqOutside_readPubkey (off := LegOff.market) (by decide) hPayC (hDisjS (by decide) (by decide))
    have hLkC : sC.readU64 (lp + LegOff.lockedMm) = sPay.readU64 (lp + LegOff.lockedMm) :=
      hLpV.memEqOutside_readU64 (off := LegOff.lockedMm) (by decide) hPayC (hDisjS (by decide) (by decide))
    have hFTL_C : sC.readU64 (fData + PflOff.totalLockedMm) = sPay.readU64 (fData + PflOff.totalLockedMm) :=
      hfV.memEqOutside_readU64 (off := PflOff.totalLockedMm) (by decide) hPayC fun x hx hr => by
        rcases hr with h | h | h | h | h | h
        · exact spansDisjoint_elim' hDisjMF (hmV.inSpan_sub (by decide) h) (hfV.inSpan_sub (by decide) hx)
        · exact spansDisjoint_elim' hDisjDF (hdV.inSpan_sub (by decide) h) (hfV.inSpan_sub (by decide) hx)
        · exact spanValid_field_disj hfV (by decide) (by decide) (by decide) hx h
        · exact spansDisjoint_elim' hDisjDF (hdV.inSpan_sub (by decide) h) (hfV.inSpan_sub (by decide) hx)
        · exact spansDisjoint_elim' hDisjMF (hmV.inSpan_sub (by decide) h) (hfV.inSpan_sub (by decide) hx)
        · exact not_inSpan_of_spansDisjoint hDisjH (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by decide) hx)
    have hOthC : ∀ j < 8, j ≠ slotIdx.toNat → LegCoreEq (Program.legPtrAt fData (UInt64.ofNat j)) sPay sC := fun j hj hne =>
      legSlot_eq_of_mem hfV hj hPayC fun x hx hr => by
        have hjU : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
        rcases hr with h | h | h | h | h | h
        · exact spansDisjoint_elim' hDisjMF (hmV.inSpan_sub (by decide) h) (legPtrAt_inSpan_pfl hfV hjU hx)
        · exact spansDisjoint_elim' hDisjDF (hdV.inSpan_sub (by decide) h) (legPtrAt_inSpan_pfl hfV hjU hx)
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfV hjU) hx (hHdrV.inSpan_sub (by decide) h)
        · exact spansDisjoint_elim' hDisjDF (hdV.inSpan_sub (by decide) h) (legPtrAt_inSpan_pfl hfV hjU hx)
        · exact spansDisjoint_elim' hDisjMF (hmV.inSpan_sub (by decide) h) (legPtrAt_inSpan_pfl hfV hjU hx)
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hfV hjU hIdx fun e => hne (by rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]))
            (hLpV.inSpan_sub (by decide) h) hx
    have hZPay : SvmPflSlotsZeroClean fData sPay := hK0Pay.zClean _ (by simp)
    have hActPay : sPay.readU8 (lp + LegOff.active) ≠ 0 := by
      have h1' : inSpan fData PflOff.size (lp + LegOff.active) := legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (w := 1) (by decide) legSlot_in1)
      change sPay.mem (lp + LegOff.active) ≠ 0; rw [hPayMem _ (by have := hfV.1; have := h1'.1; omega)]; exact hActPre
    have hSlotPay : readPubkey sPay (lp + LegOff.market) = k1 ∧ sPay.readU64 (lp + LegOff.marketId) = sPre.readU64 (mData + MktOff.marketId) := by
      refine ⟨(readPubkey_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1 fun x hx =>
          hPayMem x (by have := hfV.1; have := (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (by decide) hx)).1; omega)).trans hSlotPre.1,
        (readU64_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.marketId) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
          hPayMem x (by have := hfV.1; have := (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (by decide) hx)).1; omega)).trans hSlotPre.2⟩
    have hMTP_C : sC.readU64 (mData + MktOff.totalPosPnl) = sB.readU64 (mData + MktOff.totalPosPnl) :=
      readU64_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.totalPosPnl) (w := 8) (by decide) (by decide)).2.1 fun x hx => by
        rw [hSPnl, mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (fun hr =>
          spansDisjoint_elim' hDisjMF (hmV.inSpan_sub (by decide) hx) (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (by decide) hr)))]
    have hMTP_Pay : sPay.readU64 (mData + MktOff.totalPosPnl) = sPre.readU64 (mData + MktOff.totalPosPnl) :=
      readU64_eq_of_memEqRange (hmV.off_noWrap (by decide) (by decide)).2.1 fun x hx =>
        hPayMem x (by have := hmV.1; have := (hmV.inSpan_sub (by decide) hx).1; omega)
    have hPnlC : sC.readU64 (lp + LegOff.posPnl) = 0 := by rw [hSPnl]; exact SvmState.readU64_writeU64_same _ _ _
    have hPnlPay : sPay.readU64 (lp + LegOff.posPnl) = sPre.readU64 (lp + LegOff.posPnl) :=
      readU64_eq_of_memEqRange (hLpV.off_noWrap (by decide) (by decide)).2.1 fun x hx =>
        hPayMem x (by have := hfV.1; have := (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (by decide) hx)).1; omega)
    have hPnlBndC : (if (sC.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0 &&
            readPubkey sC (Program.legPtrAt fData slotIdx + LegOff.market) == k1) = true then
          (sC.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl)).toNat else 0) +
          (sPay.readU64 (mData + MktOff.totalPosPnl)).toNat ≤
        (if (sPay.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0 &&
            readPubkey sPay (Program.legPtrAt fData slotIdx + LegOff.market) == k1) = true then
          (sPay.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl)).toNat else 0) +
          (sC.readU64 (mData + MktOff.totalPosPnl)).toNat := by
      have hF1 : (if (sPay.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0 &&
            readPubkey sPay (Program.legPtrAt fData slotIdx + LegOff.market) == k1) = true then
          (sPay.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl)).toNat else 0) =
          (sPay.readU64 (lp + LegOff.posPnl)).toNat := by
        dsimp only [lp] at hActPay hSlotPay ⊢
        simp [hActPay, hSlotPay.1]
      have hF2 : (if (sC.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0 &&
            readPubkey sC (Program.legPtrAt fData slotIdx + LegOff.market) == k1) = true then
          (sC.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl)).toNat else 0) = 0 := by
        dsimp only [lp] at hPnlC; rw [hPnlC]; simp
      rw [hF1, hF2, hMTP_C, hMTP_Pay, hPnlPay]; have := hPosB.2; omega
    have hKPayC := sms_of_oneSlot_keepId k1 (sPre.readU64 (mData + MktOff.marketId)) hIdx hZPay hBktPC hOthC
      hPnlBndC (by rw [hLkC, hFTL_C]; exact Nat.le_refl _)
      ⟨hActC, hMidC, hMktC⟩ (fun h0' => absurd h0' hActPay) (fun _ hNe => absurd hSlotPay.1 hNe)
    have hKPreC := hK0Pay.trans hKPayC
    have hSlotC : sC.readU8 (lp + LegOff.active) ≠ 0 → readPubkey sC (lp + LegOff.market) = k1 := fun _ => hMktC.trans hSlotPay.1
    have hKCD := freeLegIfEmpty_step k1 (sPre.readU64 (mData + MktOff.marketId)) hdV hmV hfV hIdx hDisjDM hDisjDF hDisjMF
      (hKPreC.zClean _ (by simp)) hSlotC hFree
    have hKPreD := hKPreC.trans hKCD
    have hSwP := sweepResolvedDust_pres hdV hmV hDisjDM (pPtrs := [fData])
      (fun f hf' => by cases List.mem_singleton.mp hf'; exact ⟨hfV, hDisjDF, hDisjMF⟩) hSw
    exact hKPreD.trans (skp_toMktStep hSwP k1 (sPre.readU64 (mData + MktOff.marketId)) (fun f hf' => hKPreD.zClean f hf'))
  exact threeSlot_post_dexLifecycleInv hB hInv hGlob' hSideAny hCoh' h0 h1 h2 (by decide) (by decide) (by decide)
    hnd0 hnd1 hnd2 hWrt0 hWrt1 hWrt2 hDGet ⟨hDOwn, hDSz, hDMag⟩ hMGet ⟨hMOwn, hMSz, hMMag⟩ hDexM
    hPGet ⟨hPOwn, hPSz, hPMag⟩ hDexP hAgreePre hStep hMemC hDFz hMFz hPFz hMidEqP hMStP


end Percolator.Verify.WindDownReachability
