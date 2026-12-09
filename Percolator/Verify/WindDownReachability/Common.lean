/-
  Percolator.Verify.WindDownReachability.Common
  Lifecycle invariants, SVM delta/multi-market combinators, chain-lift bridges,
  & shared dispatch/SPL/header-preservation helpers.
  Pure Lean 4 kernel ONLY: `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 warnings.
-/
import Percolator.Verify.CrossMarginWindDown
import Percolator.Verify.ProofC_Op12Liquidate
import Percolator.Verify.HandlerFrames
import Percolator.Verify.Op23LegCoherent
import Percolator.Verify.SvmProofKit

namespace Percolator.Verify.WindDownReachabilityInternal
end Percolator.Verify.WindDownReachabilityInternal

namespace Percolator.Verify.WindDownReachability

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachabilityInternal

def isLiveDexMktBool (df : DeploymentFacts) (a : ChainAcct) : Bool :=
  (a.owner == df.percProgId) && (a.data.size == MktOff.size.toNat) && (acctMagic a == MAGIC_MARKET) && (acctMktDex a == df.dexKey)

theorem isLiveDexMktBool_eq_true_iff {df : DeploymentFacts} {a : ChainAcct} :
    isLiveDexMktBool df a = true ↔ isLiveMktAcct df.percProgId a ∧ acctMktDex a = df.dexKey := by
  unfold isLiveDexMktBool isLiveMktAcct; simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]

def mktBucketNat (df : DeploymentFacts) (f : ChainAcct → UInt64) (c : Chain) (mk : Pubkey) : Nat :=
  match c.accts mk with | some m => if isLiveDexMktBool df m then (f m).toNat else 0 | none => 0

def pflLockedMmSumNat (p : ChainAcct) : Nat := sumN (fun j => (acctLegLockedMm p j).toNat) MAX_LEGS.toNat

def ChainAllMktsIdInv (df : DeploymentFacts) (c : Chain) : Prop :=
  ∃ d, c.accts df.dexKey = some d ∧ isLiveDexAcct df.percProgId d ∧ 1 ≤ (acctDexNextMarketId d).toNat ∧
    (∀ mk m, c.accts mk = some m → isLiveMktAcct df.percProgId m → acctMktDex m = df.dexKey →
      0 < (acctMktMarketId m).toNat ∧ (acctMktMarketId m).toNat < (acctDexNextMarketId d).toNat) ∧
    (∀ mk1 mk2 m1 m2, c.accts mk1 = some m1 → isLiveMktAcct df.percProgId m1 → acctMktDex m1 = df.dexKey →
      c.accts mk2 = some m2 → isLiveMktAcct df.percProgId m2 → acctMktDex m2 = df.dexKey → acctMktMarketId m1 = acctMktMarketId m2 → mk1 = mk2)

def ChainAllPflStructInv (df : DeploymentFacts) (c : Chain) : Prop :=
  ∀ pKey p, c.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey →
    pflLockedMmSumNat p ≤ (acctPflTotalLockedMm p).toNat ∧
    (∀ j < MAX_LEGS.toNat, acctLegActive p j = 0 →
      acctLegSide p j = SIDE_FLAT ∧ acctLegRawBasis p j = 0 ∧ acctLegPosPnl p j = 0 ∧ acctLegLockedMm p j = 0) ∧
    ∀ j < MAX_LEGS.toNat, acctLegActive p j ≠ 0 →
      (∃ d, c.accts df.dexKey = some d ∧ (acctLegMarketId p j).toNat < (acctDexNextMarketId d).toNat) ∧
      (∀ i < MAX_LEGS.toNat, acctLegActive p i ≠ 0 → acctLegMarketId p i = acctLegMarketId p j → i = j) ∧
      (∃ a, c.accts (acctLegMarket p j) = some a ∧
        ((isLiveMktAcct df.percProgId a ∧ acctMktDex a = df.dexKey ∧ acctLegMarketId p j = acctMktMarketId a) ∨
         (isClosedAcct df.percProgId a ∧ acctLegSide p j = SIDE_FLAT))) ∧
      (∀ mk m', c.accts mk = some m' → isLiveMktAcct df.percProgId m' → acctMktDex m' = df.dexKey → acctLegMarketId p j = acctMktMarketId m' → acctLegMarket p j = mk) ∧
      (∀ mk m', c.accts mk = some m' → isLiveMktAcct df.percProgId m' → acctMktDex m' = df.dexKey → acctLegMarket p j = mk → acctLegMarketId p j = acctMktMarketId m')

def ChainDexBucketsInv (df : DeploymentFacts) (mktKeys pflKeys : List Pubkey) (c : Chain) : Prop :=
  ∃ d, c.accts df.dexKey = some d ∧ isLiveDexAcct df.percProgId d ∧ mktKeys.Nodup ∧
    (∀ k ∈ mktKeys, ∃ a, c.accts k = some a ∧ a.owner = df.percProgId ∧ acctMagic a ≠ 0) ∧
    (∀ mk m, c.accts mk = some m → isLiveMktAcct df.percProgId m → acctMktDex m = df.dexKey → mk ∈ mktKeys) ∧
    (∀ k ∈ pflKeys, ∃ a, c.accts k = some a ∧ a.owner = df.percProgId ∧ acctMagic a ≠ 0) ∧
    sumListMap (mktBucketNat df acctMktRealizedPool c) mktKeys ≤ (acctDexTotalResidual d).toNat ∧
    sumListMap (mktBucketNat df acctMktInsurance c) mktKeys ≤ (acctDexTotalInsurance d).toNat ∧
    sumListMap (mktBucketNat df acctMktBuffer c) mktKeys ≤ (acctDexTotalBuffer d).toNat ∧
    sumListMap (mktBucketNat df acctMktRewardAccrued c) mktKeys ≤ (acctDexTotalRewards d).toNat ∧
    sumListMap (pflTotalCapNat df c) pflKeys ≤ (acctDexTotalCapital d).toNat ∧
    ∀ mk m', c.accts mk = some m' → isLiveMktAcct df.percProgId m' → acctMktDex m' = df.dexKey →
      sumChainLegs (legMktPosPnl df c mk) MAX_LEGS.toNat pflKeys ≤ (acctMktTotalPosPnl m').toNat

def ChainAllMktsStatusInv (df : DeploymentFacts) (c : Chain) : Prop :=
  ∀ mk m, c.accts mk = some m → isLiveMktAcct df.percProgId m → acctMktDex m = df.dexKey →
    acctMktStatus m = STATUS_ACTIVE ∨ acctMktStatus m = STATUS_WINDDOWN ∨ acctMktStatus m = STATUS_RESOLVED

def ChainDexLifecycleInv (df : DeploymentFacts) (pflKeys : List Pubkey) (c : Chain) : Prop :=
  ChainGlobalInv df c ∧ ChainAllMktsSideRawSumInv df c pflKeys ∧ ChainAllPflLegCoherent df c ∧
  ChainAllMktsIdInv df c ∧ ChainAllPflStructInv df c ∧ ChainAllMktsStatusInv df c ∧
  ∃ mktKeys, ChainDexBucketsInv df mktKeys pflKeys c

def ChainMarketLifecycleInv (df : DeploymentFacts) (mktKey : Pubkey) (pflKeys : List Pubkey) (c : Chain) : Prop :=
  ChainDexLifecycleInv df pflKeys c ∧
  ∃ m, c.accts mktKey = some m ∧ isLiveMktAcct df.percProgId m ∧ acctMktDex m = df.dexKey ∧
    (acctMktStatus m = STATUS_ACTIVE ∨ acctMktStatus m = STATUS_WINDDOWN)

def ChainMktRawMarginNoOv (df : DeploymentFacts) (mktKey : Pubkey) (c : Chain) : Prop :=
  ∀ m pKey p slotIdx, c.accts mktKey = some m → c.accts pKey = some p → isLivePflAcct df.percProgId p →
    acctPflDex p = df.dexKey → slotIdx < MAX_LEGS.toNat → legOpenBool df c mktKey pKey slotIdx = true →
    let rawB := acctLegRawBasis p slotIdx; let markP := acctMktMarkPrice m; let mmBps := acctMktMmBps m; let imBps := acctMktImBps m; let minMm := acctMktMinMm m
    let baseMm := if acctPflTotalMm p ≥ acctLegCachedMm p slotIdx then (acctPflTotalMm p - acctLegCachedMm p slotIdx).toNat else 0
    let baseIm := if acctPflTotalIm p ≥ acctLegCachedIm p slotIdx then (acctPflTotalIm p - acctLegCachedIm p slotIdx).toNat else 0
    (rawB.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64 ∧
    (((rawB.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * mmBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64 ∧
    (((rawB.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * imBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64 ∧
    baseMm + specMarginUpper rawB markP mmBps minMm < 2 ^ 64 ∧ baseIm + specMarginUpper rawB markP imBps minMm < 2 ^ 64

def ChainMktSiblingTrailFresh (df : DeploymentFacts) (mktKey : Pubkey) (c : Chain) : Prop :=
  ∀ pKey p slotIdx, c.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey →
    slotIdx < MAX_LEGS.toNat → legOpenBool df c mktKey pKey slotIdx = true →
    ∀ j < MAX_LEGS.toNat, j ≠ slotIdx → acctLegActive p j ≠ 0 → acctLegSide p j ≠ SIDE_FLAT →
      ∃ mB, c.accts (acctLegMarket p j) = some mB ∧ ChainLegTrailFresh c df.percProgId p mB j

abbrev Op23SideCohPres (df : DeploymentFacts) : Prop :=
  ∀ {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {pflKeys : List Pubkey} {sPost : SvmState},
    AgaveTxBounds c metas signers ix → CpiPolicyAgave df.percProgId hCpi →
    ChainAllMktsSideRawSumInv df c pflKeys → ChainAllPflLegCoherent df c →
    Program.handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost →
    ChainAllMktsSideRawSumInv df (commitTx c metas signers sPost) pflKeys ∧
    ChainAllPflLegCoherent df (commitTx c metas signers sPost)

def dedupPubkeys : List Pubkey → List Pubkey
  | [] => []
  | a :: l => let r := dedupPubkeys l; if a ∈ r then r else a :: r

private theorem dedupPubkeys_length_le (l : List Pubkey) : (dedupPubkeys l).length ≤ l.length := by
  induction l with | nil => simp [dedupPubkeys] | cons a l ih => simp only [dedupPubkeys]; split <;> simp <;> omega

private theorem dedupPubkeys_nodup (l : List Pubkey) : (dedupPubkeys l).Nodup := by
  induction l with
  | nil => simp [dedupPubkeys]
  | cons a l ih => simp only [dedupPubkeys]; split; exact ih; exact List.nodup_cons.mpr ⟨‹_›, ih⟩

private theorem mem_dedupPubkeys {a : Pubkey} {l : List Pubkey} : a ∈ dedupPubkeys l ↔ a ∈ l := by
  induction l with
  | nil => simp [dedupPubkeys]
  | cons b l ih =>
    simp only [dedupPubkeys, List.mem_cons]; split
    · next h => exact ⟨fun ha => Or.inr (ih.mp ha), by rintro (rfl | ha); exact h; exact ih.mpr ha⟩
    · simp [List.mem_cons, ih]

def buildTrailMktKeys (p : ChainAcct) (slotIdx : Nat) : List Pubkey :=
  dedupPubkeys ((List.range MAX_LEGS.toNat).filterMap fun j =>
    if j ≠ slotIdx ∧ acctLegActive p j ≠ 0 ∧ acctLegSide p j ≠ SIDE_FLAT then some (acctLegMarket p j) else none)

theorem sumListMap_update_one_le {α : Type} [DecidableEq α] (f g : α → Nat) (ks : List α) (k0 : α) (tot tot' : Nat)
    (hnd : ks.Nodup) (hm0 : k0 ∈ ks) (hOth : ∀ k ∈ ks, k ≠ k0 → g k = f k)
    (hSum : sumListMap f ks ≤ tot) (hDelta : g k0 + tot ≤ f k0 + tot') : sumListMap g ks ≤ tot' := by
  have : sumListMap g ks = sumListMap (fun k => if k = k0 then g k0 else f k) ks :=
    sumListMap_congr g _ ks fun k hk => by by_cases h : k = k0 <;> simp [h, hOth k hk]
  have := sumListMap_update_nodup f ks k0 (g k0) hnd hm0; omega

theorem sumListMap_update_diff {α : Type} [DecidableEq α] (f g : α → Nat) (ks sub : List α) :
    ks.Nodup → sub.Nodup → (∀ k ∈ sub, k ∈ ks) → (∀ k ∈ ks, k ∉ sub → g k = f k) →
    sumListMap g ks + sumListMap f sub = sumListMap f ks + sumListMap g sub := by
  intro hndK hndS hSub hOut
  induction sub generalizing f with
  | nil => simp only [sumListMap]; rw [sumListMap_congr g f ks fun k hk => hOut k hk (by simp)]
  | cons a rest ih =>
    rw [List.nodup_cons] at hndS
    let f1 : α → Nat := fun k => if k = a then g a else f k
    have hU : sumListMap f1 ks + f a = sumListMap f ks + g a := sumListMap_update_nodup f ks a (g a) hndK (hSub a (by simp))
    have hIh := ih f1 hndS.2 (fun k hk => hSub k (by simp [hk])) fun k hk hnR => by
      by_cases hka : k = a
      · subst hka; simp [f1]
      · simp [f1, hka]; exact hOut k hk (by simp [hka, hnR])
    have hFr : sumListMap f1 rest = sumListMap f rest := sumListMap_congr f1 f rest fun k hk => by simp [f1, ne_of_mem_of_not_mem hk hndS.1]
    rw [hFr] at hIh; simp only [sumListMap] at hIh ⊢; omega

theorem sumChainLegs_update_one_le {α : Type} [DecidableEq α] (f g : α → Nat → Nat) (n : Nat) (ks : List α) (k0 : α) (tot tot' : Nat)
    (hnd : ks.Nodup) (hm0 : k0 ∈ ks) (hOth : ∀ k ∈ ks, k ≠ k0 → ∀ i < n, g k i = f k i)
    (hSum : sumChainLegs f n ks ≤ tot) (hDelta : sumN (g k0) n + tot ≤ sumN (f k0) n + tot') : sumChainLegs g n ks ≤ tot' := by
  have := sumChainLegs_update_one_key f g n ks k0 hnd hm0 hOth; omega

theorem sumChainLegs_update_two_le {α : Type} [DecidableEq α] (f g : α → Nat → Nat) (n : Nat) (ks : List α) (k1 k2 : α) (tot tot' : Nat)
    (hnd : ks.Nodup) (h1 : k1 ∈ ks) (h2 : k2 ∈ ks) (hne : k1 ≠ k2) (hOth : ∀ k ∈ ks, k ≠ k1 → k ≠ k2 → ∀ i < n, g k i = f k i)
    (hSum : sumChainLegs f n ks ≤ tot) (hDelta : sumN (g k1) n + sumN (g k2) n + tot ≤ sumN (f k1) n + sumN (f k2) n + tot') :
    sumChainLegs g n ks ≤ tot' := by
  let f1 : α → Nat → Nat := fun k i => if k = k1 then g k1 i else f k i
  have hU1 := sumChainLegs_update_one_key f f1 n ks k1 hnd h1 (fun k _ hne1 i _ => by simp [f1, hne1])
  have hU2 := sumChainLegs_update_one_key f1 g n ks k2 hnd h2 fun k hk hne2 i hi => by by_cases hne1 : k = k1 <;> simp [f1, hne1, hOth k hk, hne2, hi]
  have hF1 : sumN (f1 k1) n = sumN (g k1) n := sumN_congr _ _ n (fun _ _ => by simp [f1])
  have hF2 : sumN (f1 k2) n = sumN (f k2) n := sumN_congr _ _ n (fun _ _ => by simp [f1, Ne.symm hne])
  omega

theorem sum_buckets_cons_zero_eq {α : Type} (f : α → Nat → Nat) (g : α → Nat) (n : Nat) (ks : List α) (kNew : α)
    (hf0 : ∀ i < n, f kNew i = 0) (hg0 : g kNew = 0) :
    sumChainLegs f n (kNew :: ks) = sumChainLegs f n ks ∧ sumListMap g (kNew :: ks) = sumListMap g ks := by
  refine ⟨?_, by simp only [sumListMap, hg0]; omega⟩
  unfold sumChainLegs; simp only [sumListMap]; have h : sumN (f kNew) n = 0 := (sumN_eq_zero_iff (f kNew) n).mpr hf0; omega

private theorem filterMap_length_le {α β : Type} (f : α → Option β) (l : List α) : (l.filterMap f).length ≤ l.length := by
  induction l with | nil => simp | cons a as ih => simp only [List.filterMap_cons]; split <;> simp <;> omega

theorem buildTrailMktKeys_facts {df : DeploymentFacts} {c : Chain} {mktKey pKey : Pubkey} {m p : ChainAcct}
    {slotIdx : Nat} (hStr : ChainAllPflStructInv df c) (hD : ∃ d, c.accts df.dexKey = some d ∧ isLiveDexAcct df.percProgId d)
    (hM : c.accts mktKey = some m) (hLM : isLiveMktAcct df.percProgId m) (hDM : acctMktDex m = df.dexKey)
    (hP : c.accts pKey = some p) (hLP : isLivePflAcct df.percProgId p) (hDP : acctPflDex p = df.dexKey)
    (hSlot : slotIdx < MAX_LEGS.toNat) (hAct : acctLegActive p slotIdx ≠ 0) (hLegMkt : acctLegMarket p slotIdx = mktKey) :
    let tmk := buildTrailMktKeys p slotIdx
    tmk.length ≤ 8 ∧ (df.dexKey :: mktKey :: pKey :: tmk).Nodup ∧ (∀ mk ∈ tmk, MktOff.size.toNat ≤ (c.acctOrEmpty mk).data.size) ∧
    (∀ j < MAX_LEGS.toNat, j ≠ slotIdx → acctLegActive p j ≠ 0 → acctLegSide p j ≠ SIDE_FLAT → acctLegMarket p j ∈ tmk) := by
  intro tmk; have hPS := hStr pKey p hP hLP hDP
  have hLen : tmk.length ≤ 8 := by
    have h1 := dedupPubkeys_length_le ((List.range MAX_LEGS.toNat).filterMap fun j => if j ≠ slotIdx ∧ acctLegActive p j ≠ 0 ∧ acctLegSide p j ≠ SIDE_FLAT then some (acctLegMarket p j) else none)
    have h2 := filterMap_length_le (fun j => if j ≠ slotIdx ∧ acctLegActive p j ≠ 0 ∧ acctLegSide p j ≠ SIDE_FLAT then some (acctLegMarket p j) else none) (List.range MAX_LEGS.toNat)
    rw [List.length_range] at h2; change tmk.length ≤ _ at h1; have : MAX_LEGS.toNat = 8 := rfl; omega
  have hMem : ∀ j < MAX_LEGS.toNat, j ≠ slotIdx → acctLegActive p j ≠ 0 → acctLegSide p j ≠ SIDE_FLAT → acctLegMarket p j ∈ tmk := fun j hj hne hAJ hSJ => by
    change acctLegMarket p j ∈ dedupPubkeys _; rw [mem_dedupPubkeys, List.mem_filterMap]; exact ⟨j, List.mem_range.mpr hj, by simp [hne, hAJ, hSJ]⟩
  have hEach : ∀ mk ∈ tmk, ∃ j < MAX_LEGS.toNat, j ≠ slotIdx ∧ acctLegActive p j ≠ 0 ∧ acctLegSide p j ≠ SIDE_FLAT ∧ mk = acctLegMarket p j := fun mk hmk => by
    change mk ∈ dedupPubkeys _ at hmk; rw [mem_dedupPubkeys, List.mem_filterMap] at hmk
    rcases hmk with ⟨j, hj, hEq⟩; rw [List.mem_range] at hj; split at hEq <;> cases hEq; rename_i hC; exact ⟨j, hj, hC.1, hC.2.1, hC.2.2, rfl⟩
  have hSz : ∀ mk ∈ tmk, MktOff.size.toNat ≤ (c.acctOrEmpty mk).data.size := fun mk hmk => by
    rcases hEach mk hmk with ⟨j, hj, _, hAJ, hSJ, rfl⟩; obtain ⟨a, hA, ⟨hLA, _, _⟩ | ⟨_, hFl⟩⟩ := (hPS.2.2 j hj hAJ).2.2.1
    · unfold Chain.acctOrEmpty; rw [hA, hLA.2.1]; decide
    · exact absurd hFl hSJ
  obtain ⟨d, hdGet, hLD⟩ := hD
  have hDMNe : df.dexKey ≠ mktKey := fun h => by subst h; rw [hdGet] at hM; cases hM; exact isLiveDexAcct_not_mkt hLD hLM
  have hDPNe : df.dexKey ≠ pKey := fun h => by subst h; rw [hdGet] at hP; cases hP; exact isLiveDexAcct_not_pfl hLD hLP
  have hMPNe : mktKey ≠ pKey := fun h => by subst h; rw [hM] at hP; cases hP; exact isLiveMktAcct_not_pfl hLM hLP
  have hNotD : df.dexKey ∉ tmk := fun h => by rcases hEach _ h with ⟨j, hj, _, hAJ, hSJ, hEq⟩; obtain ⟨a, hA, ⟨hLA, _, _⟩ | ⟨_, hFl⟩⟩ := (hPS.2.2 j hj hAJ).2.2.1; (rw [← hEq, hdGet] at hA; cases hA; exact isLiveDexAcct_not_mkt hLD hLA); exact absurd hFl hSJ
  have hNotP : pKey ∉ tmk := fun h => by rcases hEach _ h with ⟨j, hj, _, hAJ, hSJ, hEq⟩; obtain ⟨a, hA, ⟨hLA, _, _⟩ | ⟨_, hFl⟩⟩ := (hPS.2.2 j hj hAJ).2.2.1; (rw [← hEq, hP] at hA; cases hA; exact isLiveMktAcct_not_pfl hLA hLP); exact absurd hFl hSJ
  have hNotM : mktKey ∉ tmk := fun h => by rcases hEach _ h with ⟨j, hj, hne, hAJ, _, hEq⟩; exact hne ((hPS.2.2 slotIdx hSlot hAct).2.1 j hj hAJ (((hPS.2.2 j hj hAJ).2.2.2.2 mktKey m hM hLM hDM hEq.symm).trans ((hPS.2.2 slotIdx hSlot hAct).2.2.2.2 mktKey m hM hLM hDM hLegMkt).symm))
  refine ⟨hLen, List.nodup_cons.mpr ⟨by simp [hDMNe, hDPNe, hNotD],
    List.nodup_cons.mpr ⟨by simp [hMPNe, hNotM], List.nodup_cons.mpr ⟨hNotP, dedupPubkeys_nodup _⟩⟩⟩, hSz, hMem⟩

private theorem mktBucket_le_dex {df : DeploymentFacts} {c : Chain} {mktKeys : List Pubkey} {mktKey : Pubkey} {m : ChainAcct}
    {f : ChainAcct → UInt64} {dVal : Nat} (hCov : mktKey ∈ mktKeys) (hM : c.accts mktKey = some m)
    (hLiveB : isLiveDexMktBool df m = true) (hSum : sumListMap (mktBucketNat df f c) mktKeys ≤ dVal) : (f m).toNat ≤ dVal := by
  have h1 := sumListMap_mem_le (mktBucketNat df f c) mktKeys hCov; simp only [mktBucketNat, hM, hLiveB, ↓reduceIte] at h1; exact Nat.le_trans h1 hSum

private theorem adlScale_le_one {r oi adl : UInt64} (hAdl : (r.toNat = 0 → oi.toNat = 0 ∧ adl.toNat = ADL_ONE.toNat) ∧
    (0 < r.toNat → oi.toNat ≤ r.toNat ∧ adl.toNat * r.toNat ≤ ADL_ONE.toNat * oi.toNat ∧ ADL_ONE.toNat * oi.toNat < (adl.toNat + 1) * r.toNat))
    (hOi : oi.toNat ≤ r.toNat) : adl.toNat ≤ ADL_ONE.toNat := by
  by_cases h0 : r.toNat = 0; · rw [(hAdl.1 h0).2]; exact Nat.le_refl _
  · have hPos := Nat.pos_of_ne_zero h0; exact Nat.le_of_mul_le_mul_right (Nat.le_trans (hAdl.2 hPos).2.1 (Nat.mul_le_mul_left ADL_ONE.toNat hOi)) hPos

theorem lifecycleInv_to_crossMarginWindDownReady {df : DeploymentFacts} {mktKey : Pubkey} {pflKeys : List Pubkey} {c : Chain}
    (hDB : ChainDataBounded c) (hInv : ChainMarketLifecycleInv df mktKey pflKeys c)
    (hWD : ∀ m, c.accts mktKey = some m → acctMktStatus m = STATUS_WINDDOWN)
    (hNoOv : ChainMktRawMarginNoOv df mktKey c) (hSib : ChainMktSiblingTrailFresh df mktKey c) :
    CrossMarginWindDownReadyInv df mktKey pflKeys c := by
  obtain ⟨⟨hGlob, hAllSide, hAllCoh, _, hStr, _, mktKeys, d, hD, hLD, _, _, hMCov, _, hR, hI, hB, hRew, hCap, hPnl⟩, m, hM, hLM, hDM, _⟩ := hInv
  have hSide := hAllSide.2.2 mktKey m hM hLM hDM; have hCoh := chainAllPflLegCoherent_to_mkt hAllCoh mktKey
  have hAdl := hGlob.mktAdlScaleBound hM hLM; have ⟨_, _, m0, hM0, _, _, _, _, _, hOiL, hOiS⟩ := hSide; rw [hM] at hM0; cases hM0
  have h5 : (acctDexTotalCapital d).toNat + (acctDexTotalInsurance d).toNat + (acctDexTotalResidual d).toNat +
      (acctDexTotalRewards d).toNat + (acctDexTotalBuffer d).toNat < 2 ^ 64 := by
    have ⟨_, d', _, hD', _, _, _, h5B, _⟩ := hGlob.1; rw [hD] at hD'; cases hD'; change acctDexFiveBuckets d < 2 ^ 64; rw [h5B]; exact (acctDexVaultBalance d).toNat_lt
  have hMkIn := hMCov mktKey m hM hLM hDM; have hLB := isLiveDexMktBool_eq_true_iff.mpr ⟨hLM, hDM⟩
  refine ⟨hDB, hSide, hCoh, d, m, hD, hLD, hM, hWD m hM, adlScale_le_one ⟨hAdl.1, hAdl.2.1⟩ hOiL, adlScale_le_one hAdl.2.2 hOiS, h5,
    mktBucket_le_dex hMkIn hM hLB hR, mktBucket_le_dex hMkIn hM hLB hI, mktBucket_le_dex hMkIn hM hLB hB,
    mktBucket_le_dex hMkIn hM hLB hRew, hPnl mktKey m hM hLM hDM, hCap, fun pKey p slotIdx hP hLP hDP hSlot hOpen => ?_⟩
  obtain ⟨p', hP', _, _, hAct, hLegMkt, _, _⟩ := legOpenBool_eq_true_iff.mp hOpen; rw [hP] at hP'; cases hP'
  have hPS := hStr pKey p hP hLP hDP; have hMidEq := (hPS.2.2 slotIdx hSlot hAct).2.2.2.2 mktKey m hM hLM hDM hLegMkt
  have hUniq : ∀ j < MAX_LEGS.toNat, j ≠ slotIdx → legOpenBool df c mktKey pKey j = false := fun j hj hne =>
    Bool.eq_false_iff.mpr fun hT => by
      obtain ⟨p', hP', _, _, hAJ, hLMJ, _, _⟩ := legOpenBool_eq_true_iff.mp hT; rw [hP] at hP'; cases hP'
      exact hne ((hPS.2.2 slotIdx hSlot hAct).2.1 j hj hAJ (((hPS.2.2 j hj hAJ).2.2.2.2 mktKey m hM hLM hDM hLMJ).trans hMidEq.symm))
  have hFirst : ∀ j < slotIdx, acctLegActive p j = 0 ∨ acctLegMarketId p j ≠ acctMktMarketId m := fun j hj => by
    by_cases h0 : acctLegActive p j = 0; · exact Or.inl h0
    · exact Or.inr fun hEq => (Nat.ne_of_lt hj) (Eq.symm ((hPS.2.2 j (Nat.lt_trans hj hSlot) h0).2.1 slotIdx hSlot hAct (hMidEq.trans hEq.symm)))
  have hOv := hNoOv m pKey p slotIdx hM hP hLP hDP hSlot hOpen; have hTmk := buildTrailMktKeys_facts hStr ⟨d, hD, hLD⟩ hM hLM hDM hP hLP hDP hSlot hAct hLegMkt
  exact ⟨⟨hMidEq, hFirst, Nat.le_trans (sumN_le_at (fun j => (acctLegLockedMm p j).toNat) MAX_LEGS.toNat slotIdx hSlot) hPS.1,
    hOv.1, hOv.2.1, hOv.2.2.1, hOv.2.2.2.1, hOv.2.2.2.2⟩, hUniq, buildTrailMktKeys p slotIdx, hTmk.1, hTmk.2.1, hTmk.2.2.1,
    fun j hj hne hAJ hSJ => ⟨hTmk.2.2.2 j hj hne hAJ hSJ, hSib pKey p slotIdx hP hLP hDP hSlot hOpen j hj hne hAJ hSJ⟩⟩

def svmMktPosPnlSum (mktK : Pubkey) (fData : Ptr) (s : SvmState) : Nat :=
  sumN (fun j => let lp := Program.legPtrAt fData (UInt64.ofNat j)
    if s.readU8 (lp + LegOff.active) != 0 && readPubkey s (lp + LegOff.market) == mktK then (s.readU64 (lp + LegOff.posPnl)).toNat else 0) 8

def svmPflLockedSum (fData : Ptr) (s : SvmState) : Nat :=
  sumN (fun j => (s.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.lockedMm)).toNat) 8

def LegCoreEq (lp : Ptr) (s s' : SvmState) : Prop :=
  s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧ s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
  readPubkey s' (lp + LegOff.market) = readPubkey s (lp + LegOff.market) ∧ s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
  s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧ s'.readU64 (lp + LegOff.posPnl) = s.readU64 (lp + LegOff.posPnl) ∧
  s'.readU64 (lp + LegOff.lockedMm) = s.readU64 (lp + LegOff.lockedMm)

structure SvmBktDelta (dData mData : Ptr) (pPtrs : List Ptr) (s s' : SvmState) : Prop where
  mR_dR  : (s'.readU64 (mData + MktOff.realizedPool)).toNat + (s.readU64 (dData + DexOff.totalResidual)).toNat = (s.readU64 (mData + MktOff.realizedPool)).toNat + (s'.readU64 (dData + DexOff.totalResidual)).toNat
  mI_dI  : (s'.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat = (s.readU64 (mData + MktOff.insurance)).toNat + (s'.readU64 (dData + DexOff.totalInsurance)).toNat
  mB_dB  : (s'.readU64 (mData + MktOff.buffer)).toNat + (s.readU64 (dData + DexOff.totalBuffer)).toNat = (s.readU64 (mData + MktOff.buffer)).toNat + (s'.readU64 (dData + DexOff.totalBuffer)).toNat
  mF_dF  : (s'.readU64 (mData + MktOff.rewardAccrued)).toNat + (s.readU64 (dData + DexOff.totalRewards)).toNat = (s.readU64 (mData + MktOff.rewardAccrued)).toNat + (s'.readU64 (dData + DexOff.totalRewards)).toNat
  cap_dC : sumListMap (fun f => svmPflTotalCap f s') pPtrs + (s.readU64 (dData + DexOff.totalCapital)).toNat ≤ sumListMap (fun f => svmPflTotalCap f s) pPtrs + (s'.readU64 (dData + DexOff.totalCapital)).toNat

structure SvmKernelPres (dData mData : Ptr) (pPtrs : List Ptr) (s s' : SvmState) : Prop where
  bkt      : SvmBktDelta dData mData pPtrs s s'
  totPnlEq : s'.readU64 (mData + MktOff.totalPosPnl) = s.readU64 (mData + MktOff.totalPosPnl)
  lockedEq : ∀ f ∈ pPtrs, (s'.readU64 (f + PflOff.totalLockedMm)).toNat = (s.readU64 (f + PflOff.totalLockedMm)).toNat
  slotsEq  : ∀ f ∈ pPtrs, ∀ j < 8, LegCoreEq (Program.legPtrAt f (UInt64.ofNat j)) s s'

end Percolator.Verify.WindDownReachability
namespace Percolator.Verify.WindDownReachabilityInternal
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachability

theorem sbd_refl (d m : Ptr) (p : List Ptr) (s : SvmState) : SvmBktDelta d m p s s := ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩

theorem sbd_trans {d m : Ptr} {p : List Ptr} {s s1 s2 : SvmState} (a : SvmBktDelta d m p s s1) (b : SvmBktDelta d m p s1 s2) : SvmBktDelta d m p s s2 :=
  ⟨by have := a.1; have := b.1; omega, by have := a.2; have := b.2; omega, by have := a.3; have := b.3; omega, by have := a.4; have := b.4; omega, by have := a.5; have := b.5; omega⟩

theorem sbd_swap2 {d m f1 f2 : Ptr} {s s' : SvmState} (h : SvmBktDelta d m [f2, f1] s s') : SvmBktDelta d m [f1, f2] s s' :=
  { h with cap_dC := by have := h.cap_dC; simp only [sumListMap] at this ⊢; omega }

theorem sbd_of_one_left {d m fL fS : Ptr} {s s' : SvmState} (h : SvmBktDelta d m [fL] s s') (hCapS : svmPflTotalCap fS s' = svmPflTotalCap fS s) : SvmBktDelta d m [fL, fS] s s' :=
  { h with cap_dC := by have := h.cap_dC; simp only [sumListMap] at this ⊢; rw [hCapS]; omega }

theorem skp_refl (d m : Ptr) (p : List Ptr) (s : SvmState) : SvmKernelPres d m p s s :=
  ⟨sbd_refl _ _ _ _, rfl, fun _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem skp_trans {d m : Ptr} {p : List Ptr} {s s1 s2 : SvmState} (a : SvmKernelPres d m p s s1) (b : SvmKernelPres d m p s1 s2) : SvmKernelPres d m p s s2 :=
  ⟨sbd_trans a.1 b.1, b.2.trans a.2, fun f hf => (b.3 f hf).trans (a.3 f hf), fun f hf j hj => let x := a.4 f hf j hj; let y := b.4 f hf j hj
    ⟨y.1.trans x.1, y.2.1.trans x.2.1, y.2.2.1.trans x.2.2.1, y.2.2.2.1.trans x.2.2.2.1, y.2.2.2.2.1.trans x.2.2.2.2.1, y.2.2.2.2.2.1.trans x.2.2.2.2.2.1, y.2.2.2.2.2.2.trans x.2.2.2.2.2.2⟩⟩

theorem hdrValid_of_pfl {f : Ptr} (hf : PflPtrValid f) : SpanValid f PflOff.headerSize :=
  ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩

theorem legSlot_in1 {lp o : Ptr} : inSpan (lp + o) 1 (lp + o) := ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩

theorem legSlot_eq_of_mem {fData : Ptr} {s s' : SvmState} {R : UInt64 → Prop} (hf : PflPtrValid fData) {j : Nat} (hj : j < 8)
    (hMem : memEqOutside s'.mem s.mem (MemStackOr R)) (hDisj : ∀ x, inSpan (Program.legPtrAt fData (UInt64.ofNat j)) PflOff.legStride x → ¬ R x) :
    LegCoreEq (Program.legPtrAt fData (UInt64.ofNat j)) s s' := by
  have hjU : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
  have hV := legPtrAt_spanValid hf hjU
  exact ⟨hV.memEqOutside_readU8 (off := LegOff.active) (by decide) hMem (fun hr => hDisj _ (hV.inSpan_sub (w := 1) (by decide) legSlot_in1) hr),
    hV.memEqOutside_readU8 (off := LegOff.side) (by decide) hMem (fun hr => hDisj _ (hV.inSpan_sub (w := 1) (by decide) legSlot_in1) hr),
    hV.memEqOutside_readPubkey (off := LegOff.market) (by decide) hMem (fun x hx hr => hDisj x (hV.inSpan_sub (w := 32) (by decide) hx) hr),
    hV.memEqOutside_readU64 (off := LegOff.marketId) (by decide) hMem (fun x hx hr => hDisj x (hV.inSpan_sub (w := 8) (by decide) hx) hr),
    hV.memEqOutside_readU64 (off := LegOff.rawBasis) (by decide) hMem (fun x hx hr => hDisj x (hV.inSpan_sub (w := 8) (by decide) hx) hr),
    hV.memEqOutside_readU64 (off := LegOff.posPnl) (by decide) hMem (fun x hx hr => hDisj x (hV.inSpan_sub (w := 8) (by decide) hx) hr),
    hV.memEqOutside_readU64 (off := LegOff.lockedMm) (by decide) hMem (fun x hx hr => hDisj x (hV.inSpan_sub (w := 8) (by decide) hx) hr)⟩

end Percolator.Verify.WindDownReachabilityInternal
namespace Percolator.Verify.WindDownReachability
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachabilityInternal

private theorem otherPfl_pres_of_mem {fOth : Ptr} (mktKey : Pubkey) {s s' : SvmState} {R : UInt64 → Prop}
    (hfO : PflPtrValid fOth) (hMem : memEqOutside s'.mem s.mem (MemStackOr R)) (hDisj : ∀ x, inSpan fOth PflOff.size x → ¬ R x) :
    svmPflTotalCap fOth s' = svmPflTotalCap fOth s ∧ svmMktPosPnlSum mktKey fOth s' = svmMktPosPnlSum mktKey fOth s ∧ svmPflLockedSum fOth s' = svmPflLockedSum fOth s := by
  have hR : ∀ {o : UInt64}, o.toNat + 8 ≤ PflOff.size.toNat → s'.readU64 (fOth + o) = s.readU64 (fOth + o) := fun ho => hfO.memEqOutside_readU64 ho hMem (fun x hx hr => hDisj x (hfO.inSpan_sub ho hx) hr)
  have hS := fun j (hj : j < 8) => legSlot_eq_of_mem hfO hj hMem fun x hx => hDisj x (legPtrAt_inSpan_pfl hfO (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj) hx)
  exact ⟨by unfold svmPflTotalCap; rw [hR (by decide), hR (by decide)],
    sumN_congr _ _ 8 (fun j hj => by obtain ⟨h1, _, h3, _, _, h5, _⟩ := hS j hj; dsimp only; rw [h1, h3, h5]),
    sumN_congr _ _ 8 (fun j hj => by obtain ⟨_, _, _, _, _, _, h6⟩ := hS j hj; exact congrArg UInt64.toNat h6)⟩

end Percolator.Verify.WindDownReachability
namespace Percolator.Verify.WindDownReachabilityInternal
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachability

theorem skp_of_memOut {dData mData : Ptr} {pPtrs : List Ptr} {s s' : SvmState} {R : UInt64 → Prop}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hMem : memEqOutside s'.mem s.mem (MemStackOr R))
    (hD : (∀ x, inSpan (dData + DexOff.totalResidual) 8 x → ¬ R x) ∧ (∀ x, inSpan (dData + DexOff.totalInsurance) 8 x → ¬ R x) ∧
          (∀ x, inSpan (dData + DexOff.totalBuffer) 8 x → ¬ R x) ∧ (∀ x, inSpan (dData + DexOff.totalRewards) 8 x → ¬ R x) ∧ (∀ x, inSpan (dData + DexOff.totalCapital) 8 x → ¬ R x))
    (hM : (∀ x, inSpan (mData + MktOff.realizedPool) 8 x → ¬ R x) ∧ (∀ x, inSpan (mData + MktOff.insurance) 8 x → ¬ R x) ∧
          (∀ x, inSpan (mData + MktOff.buffer) 8 x → ¬ R x) ∧ (∀ x, inSpan (mData + MktOff.rewardAccrued) 8 x → ¬ R x) ∧ (∀ x, inSpan (mData + MktOff.totalPosPnl) 8 x → ¬ R x))
    (hP : ∀ f ∈ pPtrs, PflPtrValid f ∧ ∀ x, inSpan f PflOff.size x → ¬ R x) : SvmKernelPres dData mData pPtrs s s' := by
  have dEq := fun {o} ho hr => hd.memEqOutside_readU64 (off := o) ho hMem hr; have mEq := fun {o} ho hr => hm.memEqOutside_readU64 (off := o) ho hMem hr
  exact ⟨⟨by rw [mEq (by decide) hM.1, dEq (by decide) hD.1], by rw [mEq (by decide) hM.2.1, dEq (by decide) hD.2.1],
      by rw [mEq (by decide) hM.2.2.1, dEq (by decide) hD.2.2.1], by rw [mEq (by decide) hM.2.2.2.1, dEq (by decide) hD.2.2.2.1],
      by rw [sumListMap_congr _ _ pPtrs fun f hf => (otherPfl_pres_of_mem default (hP f hf).1 hMem (hP f hf).2).1, dEq (by decide) hD.2.2.2.2]; exact Nat.le_refl _⟩,
    mEq (by decide) hM.2.2.2.2, fun f hf => congrArg UInt64.toNat ((hP f hf).1.memEqOutside_readU64 (by decide) hMem fun x hx => (hP f hf).2 x ((hP f hf).1.inSpan_sub (by decide) hx)),
    fun f hf j hj => legSlot_eq_of_mem (hP f hf).1 hj hMem fun x hx => (hP f hf).2 x (legPtrAt_inSpan_pfl (hP f hf).1 (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj) hx)⟩

theorem skp_of_accMem {d m : Ptr} {p : List Ptr} {s s' : SvmState} (hd : DexPtrValid d) (hm : MktPtrValid m) (hP : ∀ f ∈ p, PflPtrValid f) (hA : AccMemUnchanged s s') : SvmKernelPres d m p s s' :=
  skp_of_memOut hd hm hA.to_memStackOr ⟨fun _ _ => False.elim, fun _ _ => False.elim, fun _ _ => False.elim, fun _ _ => False.elim, fun _ _ => False.elim⟩
    ⟨fun _ _ => False.elim, fun _ _ => False.elim, fun _ _ => False.elim, fun _ _ => False.elim, fun _ _ => False.elim⟩ fun f hf => ⟨hP f hf, fun _ _ => False.elim⟩

end Percolator.Verify.WindDownReachabilityInternal
namespace Percolator.Verify.WindDownReachability
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachabilityInternal

private theorem svmMktPosPnlSum_update_slot (mktK : Pubkey) (fData : Ptr) (s s' : SvmState) (slotIdx : UInt64) (hIdx : slotIdx.toNat < 8)
    (hOth : ∀ j < 8, j ≠ slotIdx.toNat → let lpJ := Program.legPtrAt fData (UInt64.ofNat j)
      s'.readU8 (lpJ + LegOff.active) = s.readU8 (lpJ + LegOff.active) ∧ readPubkey s' (lpJ + LegOff.market) = readPubkey s (lpJ + LegOff.market) ∧ s'.readU64 (lpJ + LegOff.posPnl) = s.readU64 (lpJ + LegOff.posPnl)) :
    let lp := Program.legPtrAt fData slotIdx; let t := fun st : SvmState => if st.readU8 (lp + LegOff.active) != 0 && readPubkey st (lp + LegOff.market) == mktK then (st.readU64 (lp + LegOff.posPnl)).toNat else 0
    svmMktPosPnlSum mktK fData s' + t s = svmMktPosPnlSum mktK fData s + t s' := by
  intro lp t; let f : SvmState → Nat → Nat := fun st j => let lpJ := Program.legPtrAt fData (UInt64.ofNat j); if st.readU8 (lpJ + LegOff.active) != 0 && readPubkey st (lpJ + LegOff.market) == mktK then (st.readU64 (lpJ + LegOff.posPnl)).toNat else 0
  have hU := sumN_update_at (f s) 8 slotIdx.toNat (t s') hIdx
  have hC : sumN (f s') 8 = sumN (fun i => if i = slotIdx.toNat then t s' else f s i) 8 := sumN_congr _ _ 8 fun j hj => by
    by_cases hjs : j = slotIdx.toNat; subst hjs; simp only [↓reduceIte, f, t, lp, UInt64.ofNat_toNat]; simp only [hjs, ↓reduceIte]; obtain ⟨h1, h2, h3⟩ := hOth j hj hjs; simp only [f, h1, h2, h3]
  have hS : f s slotIdx.toNat = t s := by simp only [f, t, lp, UInt64.ofNat_toNat]
  change sumN (f s') 8 + t s = sumN (f s) 8 + t s'; rw [hC, ← hS]; exact hU

private theorem svmPflLockedSum_update_one (fData : Ptr) (s s' : SvmState) (slotIdx : UInt64) (hIdx : slotIdx.toNat < 8)
    (hOth : ∀ j < 8, j ≠ slotIdx.toNat → s'.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.lockedMm) = s.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.lockedMm)) :
    svmPflLockedSum fData s' + (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat = svmPflLockedSum fData s + (s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat := by
  let lp := Program.legPtrAt fData slotIdx; have hU := sumN_update_at (fun j => (s.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.lockedMm)).toNat) 8 slotIdx.toNat (s'.readU64 (lp + LegOff.lockedMm)).toNat hIdx
  have hC : svmPflLockedSum fData s' = sumN (fun i => if i = slotIdx.toNat then (s'.readU64 (lp + LegOff.lockedMm)).toNat else (s.readU64 (Program.legPtrAt fData (UInt64.ofNat i) + LegOff.lockedMm)).toNat) 8 :=
    sumN_congr _ _ 8 fun j hj => by by_cases hjs : j = slotIdx.toNat; subst hjs; simp only [↓reduceIte, lp, UInt64.ofNat_toNat]; simp only [hjs, ↓reduceIte]; exact congrArg UInt64.toNat (hOth j hj hjs)
  rw [hC]; have hEq : Program.legPtrAt fData (UInt64.ofNat slotIdx.toNat) = lp := by dsimp only [lp]; rw [UInt64.ofNat_toNat]
  rw [hEq] at hU; exact hU

end Percolator.Verify.WindDownReachability
namespace Percolator.Verify.WindDownReachabilityInternal
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachability

theorem nonBucket_mkt_pres_rel {dData mData : Ptr} {pPtrs : List Ptr} {s s' : SvmState} {R : UInt64 → Prop}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hP : ∀ f ∈ pPtrs, PflPtrValid f ∧ spansDisjoint mData MktOff.size f PflOff.size)
    (hMem : memEqOutside s'.mem s.mem (MemStackOr R)) (hSub : ∀ x, R x → inSpan mData MktOff.size x)
    (h1 : ∀ x, inSpan (mData + MktOff.realizedPool) 8 x → ¬ R x) (h2 : ∀ x, inSpan (mData + MktOff.insurance) 8 x → ¬ R x)
    (h3 : ∀ x, inSpan (mData + MktOff.buffer) 8 x → ¬ R x) (h4 : ∀ x, inSpan (mData + MktOff.rewardAccrued) 8 x → ¬ R x)
    (h5 : ∀ x, inSpan (mData + MktOff.totalPosPnl) 8 x → ¬ R x) : SvmKernelPres dData mData pPtrs s s' :=
  skp_of_memOut hd hm hMem
    ⟨fun _ hx hr => not_inSpan_of_spansDisjoint hDM (hSub _ hr) (hd.inSpan_sub (by decide) hx),
     fun _ hx hr => not_inSpan_of_spansDisjoint hDM (hSub _ hr) (hd.inSpan_sub (by decide) hx),
     fun _ hx hr => not_inSpan_of_spansDisjoint hDM (hSub _ hr) (hd.inSpan_sub (by decide) hx),
     fun _ hx hr => not_inSpan_of_spansDisjoint hDM (hSub _ hr) (hd.inSpan_sub (by decide) hx),
     fun _ hx hr => not_inSpan_of_spansDisjoint hDM (hSub _ hr) (hd.inSpan_sub (by decide) hx)⟩ ⟨h1, h2, h3, h4, h5⟩
    fun f hf => ⟨(hP f hf).1, fun _ hx hr => not_inSpan_of_spansDisjoint (hP f hf).2 hx (hSub _ hr)⟩

end Percolator.Verify.WindDownReachabilityInternal
namespace Percolator.Verify.WindDownReachability
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachabilityInternal

private theorem nonBucket_mkt_pres {dData mData o w : Ptr} {pPtrs : List Ptr} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hP : ∀ f ∈ pPtrs, PflPtrValid f ∧ spansDisjoint mData MktOff.size f PflOff.size) (hMem : memEqOutside s'.mem s.mem (MemStackOr (inSpan (mData + o) w)))
    (ho : o.toNat + w.toNat ≤ MktOff.size.toNat)
    (h1 : ({ off := MktOff.realizedPool, size := 8 } : FieldSpan).disjoint { off := o, size := w } = true)
    (h2 : ({ off := MktOff.insurance, size := 8 } : FieldSpan).disjoint { off := o, size := w } = true)
    (h3 : ({ off := MktOff.buffer, size := 8 } : FieldSpan).disjoint { off := o, size := w } = true)
    (h4 : ({ off := MktOff.rewardAccrued, size := 8 } : FieldSpan).disjoint { off := o, size := w } = true)
    (h5 : ({ off := MktOff.totalPosPnl, size := 8 } : FieldSpan).disjoint { off := o, size := w } = true) : SvmKernelPres dData mData pPtrs s s' :=
  nonBucket_mkt_pres_rel hd hm hDM hP hMem (fun _ hi => hm.inSpan_sub ho hi)
    (fun _ => @spanValid_field_disj _ _ MktOff.realizedPool 8 o w _ hm (by decide) ho h1)
    (fun _ => @spanValid_field_disj _ _ MktOff.insurance 8 o w _ hm (by decide) ho h2)
    (fun _ => @spanValid_field_disj _ _ MktOff.buffer 8 o w _ hm (by decide) ho h3)
    (fun _ => @spanValid_field_disj _ _ MktOff.rewardAccrued 8 o w _ hm (by decide) ho h4)
    (fun _ => @spanValid_field_disj _ _ MktOff.totalPosPnl 8 o w _ hm (by decide) ho h5)

private theorem pairMove_pres {dData mData mOff dOff v : Ptr} {pPtrs : List Ptr} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hP : ∀ f ∈ pPtrs, PflPtrValid f ∧ spansDisjoint dData DexOff.size f PflOff.size ∧ spansDisjoint mData MktOff.size f PflOff.size)
    (hmFit : mOff.toNat + 8 ≤ MktOff.size.toNat) (hdFit : dOff.toNat + 8 ≤ DexOff.size.toNat)
    (hKind : (mOff = MktOff.realizedPool ∧ dOff = DexOff.totalResidual) ∨ (mOff = MktOff.insurance ∧ dOff = DexOff.totalInsurance) ∨
             (mOff = MktOff.buffer ∧ dOff = DexOff.totalBuffer) ∨ (mOff = MktOff.rewardAccrued ∧ dOff = DexOff.totalRewards)) (isSub : Bool)
    (hok : (if isSub then (Program.subU64At mData mOff v >>= fun _ => Program.subU64At dData dOff v) else (Program.addU64At mData mOff v >>= fun _ => Program.addU64At dData dOff v)) s = .ok () s') :
    SvmKernelPres dData mData pPtrs s s' := by
  have hSteps : ∃ s1 : SvmState, memEqOutside s1.mem s.mem (inSpan (mData + mOff) 8) ∧ memEqOutside s'.mem s1.mem (inSpan (dData + dOff) 8) ∧
      (s'.readU64 (mData + mOff)).toNat + (s.readU64 (dData + dOff)).toNat = (s.readU64 (mData + mOff)).toNat + (s'.readU64 (dData + dOff)).toNat := by
    cases isSub
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok_iff] at hok; rcases hok with ⟨_, s1, h1, h2⟩
      have ⟨hM1, _, hR1⟩ := addU64At_step hm hmFit h1; have ⟨hM2, _, hR2⟩ := addU64At_step hd hdFit h2
      have hD1 := hd.memEqOutside_readU64 (off := dOff) hdFit (memEqOutside_weaken hM1 (fun _ => Or.inr)) (fun _ hx => @spanValid_disj_other_acct _ _ dOff 8 _ _ mOff 8 _ hd hm hdFit hmFit hDM hx)
      have hM2E := hm.memEqOutside_readU64 (off := mOff) hmFit (memEqOutside_weaken hM2 (fun _ => Or.inr)) (fun _ hx => @spanValid_disj_other_acct _ _ mOff 8 _ _ dOff 8 _ hm hd hmFit hdFit hDM.symm hx)
      exact ⟨s1, hM1, hM2, by rw [hM2E, hR1, hR2, hD1]; omega⟩
    · simp only [↓reduceIte, bind_ok_iff] at hok; rcases hok with ⟨_, s1, h1, h2⟩
      have ⟨hM1, _, hR1⟩ := subU64At_step hm hmFit h1; have ⟨hM2, _, hR2⟩ := subU64At_step hd hdFit h2
      have hD1 := hd.memEqOutside_readU64 (off := dOff) hdFit (memEqOutside_weaken hM1 (fun _ => Or.inr)) (fun _ hx => @spanValid_disj_other_acct _ _ dOff 8 _ _ mOff 8 _ hd hm hdFit hmFit hDM hx)
      have hM2E := hm.memEqOutside_readU64 (off := mOff) hmFit (memEqOutside_weaken hM2 (fun _ => Or.inr)) (fun _ hx => @spanValid_disj_other_acct _ _ mOff 8 _ _ dOff 8 _ hm hd hmFit hdFit hDM.symm hx)
      exact ⟨s1, hM1, hM2, by rw [hM2E]; rw [hD1] at hR2; omega⟩
  rcases hSteps with ⟨s1, hM1, hM2, hEqMD⟩
  have hM : memEqOutside s'.mem s.mem (MemStackOr fun x => inSpan (mData + mOff) 8 x ∨ inSpan (dData + dOff) 8 x) := fun x hx => by rw [hM2 x (fun h => hx (Or.inr (Or.inr h))), hM1 x (fun h => hx (Or.inr (Or.inl h)))]
  have dEq := fun o ho hdR => hd.memEqOutside_readU64 (off := o) ho hM fun x hx hr => hr.elim (fun hi => @spanValid_disj_other_acct _ _ o 8 _ _ mOff 8 _ hd hm ho hmFit hDM hx hi) (spanValid_field_disj hd ho hdFit hdR hx)
  have mEq := fun o ho hmR => hm.memEqOutside_readU64 (off := o) ho hM fun x hx hr => hr.elim (spanValid_field_disj hm ho hmFit hmR hx) (fun hi => @spanValid_disj_other_acct _ _ o 8 _ _ dOff 8 _ hm hd ho hdFit hDM.symm hx hi)
  have hP' : ∀ f ∈ pPtrs, PflPtrValid f ∧ ∀ x, inSpan f PflOff.size x → ¬ (inSpan (mData + mOff) 8 x ∨ inSpan (dData + dOff) 8 x) := fun f hf =>
    ⟨(hP f hf).1, fun x hx hr => hr.elim (fun h => not_inSpan_of_spansDisjoint (hP f hf).2.2 hx (hm.inSpan_sub hmFit h)) (fun h => not_inSpan_of_spansDisjoint (hP f hf).2.1 hx (hd.inSpan_sub hdFit h))⟩
  have hCap := sumListMap_congr _ _ pPtrs fun f hf => (otherPfl_pres_of_mem default (hP' f hf).1 hM (hP' f hf).2).1
  have hDCap := dEq DexOff.totalCapital (by decide) (by rcases hKind with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide)
  have hMPnl := mEq MktOff.totalPosPnl (by decide) (by rcases hKind with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide)
  refine ⟨⟨?_, ?_, ?_, ?_, by rw [hCap, hDCap]; exact Nat.le_refl _⟩, hMPnl,
    fun f hf => congrArg UInt64.toNat ((hP' f hf).1.memEqOutside_readU64 (by decide) hM fun x hx => (hP' f hf).2 x ((hP' f hf).1.inSpan_sub (by decide) hx)),
    fun f hf j hj => legSlot_eq_of_mem (hP' f hf).1 hj hM fun x hx => (hP' f hf).2 x (legPtrAt_inSpan_pfl (hP' f hf).1 (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj) hx)⟩ <;>
    rcases hKind with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (first | exact hEqMD | rw [mEq MktOff.realizedPool (by decide) (by decide), dEq DexOff.totalResidual (by decide) (by decide)] |
      rw [mEq MktOff.insurance (by decide) (by decide), dEq DexOff.totalInsurance (by decide) (by decide)] |
      rw [mEq MktOff.buffer (by decide) (by decide), dEq DexOff.totalBuffer (by decide) (by decide)] |
      rw [mEq MktOff.rewardAccrued (by decide) (by decide), dEq DexOff.totalRewards (by decide) (by decide)])

end Percolator.Verify.WindDownReachability
namespace Percolator.Verify.WindDownReachabilityInternal
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachability

theorem zeroWordsLoop_zero_bytes_at (n : Nat) : ∀ (base off : UInt64) (s s' : SvmState),
    off.toNat + n * 8 < 2 ^ 64 → (base + off).toNat + n * 8 < 2 ^ 64 →
    Program.zeroWordsLoop base off (UInt64.ofNat n) s = .ok () s' → ∀ x : UInt64, (base + off).toNat ≤ x.toNat → x.toNat < (base + off).toNat + n * 8 → s'.mem x = 0 := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ x h1 h2; omega
  | succ k ih =>
    intro base off s s' hOff hNW hOk x h1 h2
    have hNe0 : (UInt64.ofNat (k + 1) == 0) = false := beq_eq_false_iff_ne.mpr fun h => by have := congrArg UInt64.toNat h; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this; cases this
    unfold Program.zeroWordsLoop at hOk; simp only [hNe0, Bool.false_eq_true, ↓reduceDIte] at hOk
    rcases (bind_ok_iff ..).mp hOk with ⟨_, s1, hSt, hRest⟩; rw [storeU64_ok_iff] at hSt; subst s1
    have h1' : (1 : UInt64).toNat = 1 := rfl; have h8' : (8 : UInt64).toNat = 8 := rfl
    have hkLt : k < UInt64.size := Nat.lt_of_lt_of_le (by omega : k < 2 ^ 64) (by decide)
    have hSub : UInt64.ofNat (k + 1) - 1 = UInt64.ofNat k := UInt64.toNat_inj.mp (by rw [u64_sub_toNat_noWrap (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), h1']; omega), UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), h1']; omega)
    have hOff8 : (off + 8).toNat = off.toNat + 8 := by rw [u64_add_toNat_noWrap (by omega), h8']
    have hAdd8 : (base + (off + 8)).toNat = (base + off).toNat + 8 := by rw [show base + (off + 8) = (base + off) + 8 from by ac_rfl, u64_add_toNat_noWrap (by omega), h8']
    rw [hSub] at hRest
    by_cases hx8 : x.toNat < (base + off).toNat + 8
    · rw [(zeroWordsLoop_writesWithin base (off + 8) (UInt64.ofNat k) (by rw [hAdd8, UInt64.toNat_ofNat_of_lt' hkLt]; omega) (by rw [UInt64.toNat_ofNat_of_lt' hkLt]; omega) _ () s' hRest) x (by unfold inSpanNat; rw [hAdd8, UInt64.toNat_ofNat_of_lt' hkLt]; omega)]
      exact LeanSVM.CPI.mem_writeU64_zero_inside s (base + off) x (by omega) h1 hx8
    · exact ih base (off + 8) _ s' (by rw [hOff8]; omega) (by rw [hAdd8]; omega) hRest x (by rw [hAdd8]; omega) (by rw [hAdd8]; omega)

theorem readU64_eq_zero_of_all_zero {s : SvmState} {p : Ptr} (hNW : p.toNat + 8 ≤ 2 ^ 64) (h0 : ∀ x : UInt64, inSpan p 8 x → s.mem x = 0) : s.readU64 p = 0 := by
  have hB : ∀ k < 8, s.mem (p + UInt64.ofNat k) = 0 := fun k hk => h0 _ ⟨by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega, by rw [u64_add_ofNat_toNat_noWrap (by omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega⟩
  have hP4 : ∀ k < 4, p + 4 + UInt64.ofNat k = p + UInt64.ofNat (4 + k) := fun k hk => UInt64.toNat_inj.mp (by have h4 : (4 : UInt64).toNat = 4 := rfl; rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega), h4]; omega), u64_add_toNat_noWrap (by omega), h4, u64_add_ofNat_toNat_noWrap (by omega)]; omega)
  have hb0 := hB 0 (by decide); simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at hb0; unfold SvmState.readU64 SvmState.readU32
  rw [hb0, show s.mem (p + 1) = 0 from hB 1 (by decide), show s.mem (p + 2) = 0 from hB 2 (by decide), show s.mem (p + 3) = 0 from hB 3 (by decide),
      show s.mem (p + 4) = 0 from by simpa [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using (hP4 0 (by decide)) ▸ hB 4 (by decide),
      show s.mem (p + 4 + 1) = 0 from (hP4 1 (by decide)) ▸ hB 5 (by decide), show s.mem (p + 4 + 2) = 0 from (hP4 2 (by decide)) ▸ hB 6 (by decide), show s.mem (p + 4 + 3) = 0 from (hP4 3 (by decide)) ▸ hB 7 (by decide)]; decide

end Percolator.Verify.WindDownReachabilityInternal
namespace Percolator.Verify.WindDownReachability
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachabilityInternal

private theorem freeLegIfEmpty_delta {dData mData fData slotIdx : Ptr} {mktK : Pubkey} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (_hDM : spansDisjoint dData DexOff.size mData MktOff.size) (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size) (hok : Program.freeLegIfEmpty fData slotIdx s = .ok () s') :
    SvmBktDelta dData mData [fData] s s' ∧
    sumListMap (fun f => svmMktPosPnlSum mktK f s') [fData] + (s.readU64 (mData + MktOff.totalPosPnl)).toNat ≤
      sumListMap (fun f => svmMktPosPnlSum mktK f s) [fData] + (s'.readU64 (mData + MktOff.totalPosPnl)).toNat ∧
    (s' = s ∨ (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = SIDE_FLAT ∧ s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) = 0 ∧
      s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) = 0 ∧ s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = SIDE_FLAT ∧
      s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) = 0 ∧ s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl) = 0 ∧ s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) = 0)) ∧
    svmPflLockedSum fData s' ≤ svmPflLockedSum fData s ∧ (s'.readU64 (fData + PflOff.totalLockedMm)).toNat = (s.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
    ∀ j < 8, j ≠ slotIdx.toNat → LegCoreEq (Program.legPtrAt fData (UInt64.ofNat j)) s s' := by
  have hSpec := kernel_freeLegIfEmpty_spec fData slotIdx s s' hf hIdx hok; have hSt := kernel_freeLegIfEmpty_state fData slotIdx s s' hf hIdx hok; have hLpV := legPtrAt_spanValid hf hIdx
  have hMem : memEqOutside s'.mem s.mem (MemStackOr (FreeLegFootprint fData slotIdx)) := memEqOutside_weaken hSpec.1 (fun _ => Or.inr)
  have hD := fun {o} ho => memEqOutside_readU64_disj_span (off := o) hd ho hMem (fun _ h => legPtrAt_inSpan_pfl hf hIdx h) hDF.symm
  have hM := fun {o} ho => memEqOutside_readU64_disj_span (off := o) hm ho hMem (fun _ h => legPtrAt_inSpan_pfl hf hIdx h) hMF.symm
  have hOth := fun j (hj : j < 8) (hne : j ≠ slotIdx.toNat) => legSlot_eq_of_mem hf hj hMem fun x hx hr =>
    not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hf (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj) hIdx (fun e => hne (by rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]))).symm hx hr
  have hZero : (s' = s ∨ (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = SIDE_FLAT ∧ s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) = 0 ∧
      s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) = 0 ∧ s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = SIDE_FLAT ∧
      s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) = 0 ∧ s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl) = 0 ∧ s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) = 0)) ∧
      svmPflLockedSum fData s' ≤ svmPflLockedSum fData s := by
    unfold Program.freeLegIfEmpty at hok; have hok := bind_loadU8_ok hok
    by_cases hA : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0) = true
    · simp only [hA, ↓reduceIte] at hok; have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
      by_cases hE : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_FLAT && s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) == 0 && s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl) == 0 && s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) == 0) = true
      · simp only [hE, ↓reduceIte] at hok; simp only [Bool.and_eq_true, beq_iff_eq] at hE
        have hZ := zeroWordsLoop_zero_bytes_at 13 (Program.legPtrAt fData slotIdx) 0 s s' (by decide) (by rw [u64_add_0]; have := hLpV.2; have : PflOff.legStride.toNat = 104 := rfl; omega) (by simpa [show (PflOff.legStride >>> 3) = UInt64.ofNat 13 by decide] using hok)
        rw [u64_add_0] at hZ
        have hZ64 : ∀ {o}, o.toNat + 8 ≤ PflOff.legStride.toNat → s'.readU64 (Program.legPtrAt fData slotIdx + o) = 0 := fun ho =>
          readU64_eq_zero_of_all_zero (hLpV.off_noWrap ho (by decide)).2.1 fun x hx => by have hIn := hLpV.inSpan_sub ho hx; exact hZ x hIn.1 (by have := hIn.2; have : PflOff.legStride.toNat = 104 := rfl; omega)
        have hAct0 : s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) = 0 := hZ _ (by have := (hLpV.off_noWrap (off := LegOff.active) (w := 1) (by decide) (by decide)).1; omega) (by have : LegOff.active.toNat = 0 := rfl; rw [(hLpV.off_noWrap (off := LegOff.active) (w := 1) (by decide) (by decide)).1]; omega)
        have hSd0 : s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = SIDE_FLAT := hZ _ (by have := (hLpV.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).1; omega) (by have : LegOff.side.toNat = 1 := rfl; rw [(hLpV.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).1]; omega)
        refine ⟨Or.inr ⟨hE.1.1.1, hE.1.1.2, hAct0, hSd0, hZ64 (by decide), hZ64 (by decide), hZ64 (by decide)⟩, sumN_le_of_pointwise _ _ 8 fun j hj => ?_⟩
        by_cases hjs : j = slotIdx.toNat; subst hjs; rw [UInt64.ofNat_toNat, hZ64 (o := LegOff.lockedMm) (by decide), UInt64.toNat_zero]; exact Nat.zero_le _; rw [(hOth j hj hjs).2.2.2.2.2.2]; exact Nat.le_refl _
      · simp only [hE, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hok; rw [hok.2]; exact ⟨Or.inl rfl, Nat.le_refl _⟩
    · simp only [hA, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hok; rw [hok.2]; exact ⟨Or.inl rfl, Nat.le_refl _⟩
  have hPnlLe : svmMktPosPnlSum mktK fData s' ≤ svmMktPosPnlSum mktK fData s := by
    rcases hSt with rfl | ⟨_, _, hAct0⟩; · exact Nat.le_refl _
    have hPnlU := svmMktPosPnlSum_update_slot mktK fData s s' slotIdx hIdx fun j hj hne => let s0 := hOth j hj hne; ⟨s0.1, s0.2.2.1, s0.2.2.2.2.2.1⟩
    dsimp only at hPnlU; rw [hAct0] at hPnlU; simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hPnlU; omega
  exact ⟨⟨by rw [hM (by decide), hD (by decide)], by rw [hM (by decide), hD (by decide)], by rw [hM (by decide), hD (by decide)], by rw [hM (by decide), hD (by decide)],
      by unfold svmPflTotalCap; simp only [sumListMap]; rw [hD (by decide), hSpec.2.2.1, hSpec.2.2.2]; exact Nat.le_refl _⟩,
    by simp only [sumListMap]; rw [hM (by decide)]; omega, hZero.1, hZero.2, congrArg UInt64.toNat hSpec.2.2.2, hOth⟩

private theorem creditMarketFromLoser_pres {dData mData capDeb : Ptr} {pPtrs : List Ptr} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hP : ∀ f ∈ pPtrs, PflPtrValid f ∧ spansDisjoint dData DexOff.size f PflOff.size ∧ spansDisjoint mData MktOff.size f PflOff.size)
    (hok : Program.creditMarketFromLoser dData mData capDeb s = .ok () s') : SvmKernelPres dData mData pPtrs s s' := by
  have hP1 : ∀ f ∈ pPtrs, PflPtrValid f ∧ spansDisjoint mData MktOff.size f PflOff.size := fun f hf => ⟨(hP f hf).1, (hP f hf).2.2⟩
  unfold Program.creditMarketFromLoser at hok; have hok := bind_loadU64_ok hok
  have hTail : ∀ (st : SvmState) (repay : Ptr), (if capDeb - repay > 0 then (Program.addU64At mData MktOff.realizedPool (capDeb - repay) >>= fun _ => Program.addU64At dData DexOff.totalResidual (capDeb - repay)) else pure ()) st = .ok () s' → SvmKernelPres dData mData pPtrs st s' := fun st repay hT => by
    rcases ite_sol_cases hT with hPos | hZ; exact pairMove_pres hd hm hDM hP (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) false hPos; rw [pure_ok_iff] at hZ; rw [hZ.2]; exact skp_refl _ _ _ _
  rcases ite_sol_cases hok with hPos | hZ
  · rcases (bind_ok_iff ..).mp hPos with ⟨_, sa, ha, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, sb, hb, k⟩
    rcases (bind_ok_iff ..).mp k with ⟨_, sc, hc, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, sd, hd', k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, se, he, hRest⟩
    have hS1 := nonBucket_mkt_pres (o := MktOff.insFronted) hd hm hDM hP1 (memEqOutside_weaken (subU64At_step hm (by decide) ha).1 (fun _ => Or.inr)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hS2 := pairMove_pres hd hm hDM hP (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, rfl⟩)) false (by simp only [Bool.false_eq_true, ↓reduceIte, bind_ok_iff]; exact ⟨(), sb, hb, hc⟩)
    rw [loadU64_ok_iff] at hd'; rcases hd' with ⟨rfl, hSd⟩; rw [hSd, storeU64_ok_iff] at he
    have hM3 : memEqOutside se.mem sc.mem (MemStackOr (inSpan (mData + MktOff.cumRepaid) 8)) := by rw [he]; exact fun x hx => mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by decide) (by decide)).2.1 (fun h => hx (Or.inr h))
    exact skp_trans (skp_trans (skp_trans hS1 hS2) (nonBucket_mkt_pres (o := MktOff.cumRepaid) hd hm hDM hP1 hM3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (hTail _ _ hRest)
  · exact hTail s _ hZ

private theorem writeOffShortfall_pres {dData mData sf : Ptr} {pPtrs : List Ptr} {allowBankrupt : Bool} {r : UInt64} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hP : ∀ f ∈ pPtrs, PflPtrValid f ∧ spansDisjoint dData DexOff.size f PflOff.size ∧ spansDisjoint mData MktOff.size f PflOff.size)
    (hok : Program.writeOffShortfall dData mData sf allowBankrupt s = .ok r s') : SvmKernelPres dData mData pPtrs s s' ∧ r = sf ∧ (allowBankrupt = false → sf = 0) := by
  have hP1 : ∀ f ∈ pPtrs, PflPtrValid f ∧ spansDisjoint mData MktOff.size f PflOff.size := fun f hf => ⟨(hP f hf).1, (hP f hf).2.2⟩
  unfold Program.writeOffShortfall at hok
  by_cases hSf0 : (sf == 0) = true
  · simp only [hSf0, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨rfl, rfl⟩; exact ⟨skp_refl _ _ _ _, (beq_iff_eq.mp hSf0).symm, fun _ => beq_iff_eq.mp hSf0⟩
  · cases allowBankrupt
    · simp only [hSf0, Bool.false_eq_true, ↓reduceIte, Bool.not_false, bind] at hok; cases hok
    · simp only [hSf0, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hok; have hok := bind_loadU64_ok hok
      rcases ite_sol_cases hok with hPos | hZ
      · rcases (bind_ok_iff ..).mp hPos with ⟨_, s1, h1, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, s2, h2, k⟩
        rcases (bind_ok_iff ..).mp k with ⟨bd, s3, h3, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, s4, h4, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, s5, h5, hR⟩
        rw [pure_ok_iff] at hR; rcases hR with ⟨rfl, rfl⟩
        have hK1 := pairMove_pres hd hm hDM hP (by decide) (by decide) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) true (by simp only [↓reduceIte, bind_ok_iff]; exact ⟨(), s1, h1, h2⟩)
        rw [loadU64_ok_iff] at h3; rcases h3 with ⟨_, hS3⟩; rw [hS3, storeU64_ok_iff] at h4
        have hM3 : memEqOutside s4.mem s2.mem (MemStackOr (inSpan (mData + MktOff.cumBadDebtPaid) 8)) := by rw [h4]; exact fun x hx => mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by decide) (by decide)).2.1 (fun h => hx (Or.inr h))
        exact ⟨skp_trans (skp_trans hK1 (nonBucket_mkt_pres (o := MktOff.cumBadDebtPaid) hd hm hDM hP1 hM3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (creditMarketFromLoser_pres hd hm hDM hP h5), rfl, fun h => by cases h⟩
      · rw [pure_ok_iff] at hZ; rcases hZ with ⟨rfl, rfl⟩; exact ⟨skp_refl _ _ _ _, rfl, fun h => by cases h⟩

def LegBaseEq (lp : Ptr) (s s' : SvmState) : Prop :=
  s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧ s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
  readPubkey s' (lp + LegOff.market) = readPubkey s (lp + LegOff.market) ∧ s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
  s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧ s'.readU64 (lp + LegOff.posPnl) = s.readU64 (lp + LegOff.posPnl)

structure SvmPnlOpen (dData mData : Ptr) (pPtrs : List Ptr) (pnlIn pnlOut : Nat) (s s' : SvmState) : Prop where
  bkt     : SvmBktDelta dData mData pPtrs s s'
  mP_open : pnlOut + (s.readU64 (mData + MktOff.totalPosPnl)).toNat ≤ pnlIn + (s'.readU64 (mData + MktOff.totalPosPnl)).toNat
  locked  : ∀ f ∈ pPtrs, svmPflLockedSum f s' + (s.readU64 (f + PflOff.totalLockedMm)).toNat ≤ svmPflLockedSum f s + (s'.readU64 (f + PflOff.totalLockedMm)).toNat
  slots   : ∀ f ∈ pPtrs, ∀ j < 8, LegBaseEq (Program.legPtrAt f (UInt64.ofNat j)) s s'

private theorem SvmPnlOpen.refl (d m : Ptr) (p : List Ptr) (n : Nat) (s : SvmState) : SvmPnlOpen d m p n n s s :=
  ⟨sbd_refl _ _ _ _, Nat.le_refl _, fun _ _ => Nat.le_refl _, fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem SvmPnlOpen.trans {d m : Ptr} {p : List Ptr} {p0 p1 p2 : Nat} {s s1 s2 : SvmState} (a : SvmPnlOpen d m p p0 p1 s s1) (b : SvmPnlOpen d m p p1 p2 s1 s2) : SvmPnlOpen d m p p0 p2 s s2 :=
  ⟨sbd_trans a.1 b.1, by have := a.2; have := b.2; omega, fun f hf => by have := a.3 f hf; have := b.3 f hf; omega,
   fun f hf j hj => let x := a.4 f hf j hj; let y := b.4 f hf j hj; ⟨y.1.trans x.1, y.2.1.trans x.2.1, y.2.2.1.trans x.2.2.1, y.2.2.2.1.trans x.2.2.2.1, y.2.2.2.2.1.trans x.2.2.2.2.1, y.2.2.2.2.2.trans x.2.2.2.2.2⟩⟩

end Percolator.Verify.WindDownReachability
namespace Percolator.Verify.WindDownReachabilityInternal
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachability

theorem skp_toPnlOpen {d m : Ptr} {p : List Ptr} {s s' : SvmState} (h : SvmKernelPres d m p s s') (n : Nat) : SvmPnlOpen d m p n n s s' :=
  ⟨h.1, by rw [h.2]; exact Nat.le_refl _, fun f hf => by have hSL : svmPflLockedSum f s' = svmPflLockedSum f s := sumN_congr _ _ 8 fun j hj => congrArg UInt64.toNat (h.4 f hf j hj).2.2.2.2.2.2; rw [hSL, h.3 f hf]; exact Nat.le_refl _,
   fun f hf j hj => let a := h.4 f hf j hj; ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1⟩⟩

end Percolator.Verify.WindDownReachabilityInternal
namespace Percolator.Verify.WindDownReachability
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachabilityInternal

private theorem payWinner_open {dData mData fData posPnl : Ptr} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size) (hDF : spansDisjoint dData DexOff.size fData PflOff.size) (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hok : (Program.addU64At fData PflOff.capital posPnl >>= fun _ => Program.addU64At dData DexOff.totalCapital posPnl >>= fun _ => Program.subU64At mData MktOff.totalPosPnl posPnl) s = .ok () s') :
    SvmPnlOpen dData mData [fData] posPnl.toNat 0 s s' ∧ ∀ j < 8, s'.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.lockedMm) = s.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.lockedMm) := by
  rcases (bind_ok_iff ..).mp hok with ⟨_, s1, h1, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, s2, h2, h3⟩
  have ⟨hM1, _, hR1⟩ := addU64At_step hf (by decide) h1; have ⟨hM2, _, hR2⟩ := addU64At_step hd (by decide) h2; have ⟨hM3, _, hR3⟩ := subU64At_step hm (by decide) h3
  have hM : memEqOutside s'.mem s.mem (MemStackOr fun x => inSpan (fData + PflOff.capital) 8 x ∨ inSpan (dData + DexOff.totalCapital) 8 x ∨ inSpan (mData + MktOff.totalPosPnl) 8 x) :=
    fun x hx => by rw [hM3 x (fun h => hx (Or.inr (Or.inr (Or.inr h)))), hM2 x (fun h => hx (Or.inr (Or.inr (Or.inl h)))), hM1 x (fun h => hx (Or.inr (Or.inl h)))]
  have dEq := fun o ho hdC => hd.memEqOutside_readU64 (off := o) ho hM fun x hx hr => hr.elim (fun h => @spanValid_disj_other_acct _ _ o 8 _ _ PflOff.capital 8 _ hd hf ho (by decide) hDF hx h)
    (fun h => h.elim (spanValid_field_disj hd ho (by decide) hdC hx) (@spanValid_disj_other_acct _ _ o 8 _ _ MktOff.totalPosPnl 8 _ hd hm ho (by decide) hDM hx))
  have mEq := fun o ho hmP => hm.memEqOutside_readU64 (off := o) ho hM fun x hx hr => hr.elim (fun h => @spanValid_disj_other_acct _ _ o 8 _ _ PflOff.capital 8 _ hm hf ho (by decide) hMF hx h)
    (fun h => h.elim (@spanValid_disj_other_acct _ _ o 8 _ _ DexOff.totalCapital 8 _ hm hd ho (by decide) hDM.symm hx) (spanValid_field_disj hm ho (by decide) hmP hx))
  have hLkEq := hf.memEqOutside_readU64 (off := PflOff.totalLockedMm) (by decide) hM fun x hx hr =>
    hr.elim (spanValid_field_disj hf (by decide) (by decide) (by decide) hx) fun h => h.elim (@spanValid_disj_other_acct _ _ PflOff.totalLockedMm 8 _ _ DexOff.totalCapital 8 _ hf hd (by decide) (by decide) hDF.symm hx) (@spanValid_disj_other_acct _ _ PflOff.totalLockedMm 8 _ _ MktOff.totalPosPnl 8 _ hf hm (by decide) (by decide) hMF.symm hx)
  have hS : ∀ j < 8, LegCoreEq (Program.legPtrAt fData (UInt64.ofNat j)) s s' := fun j hj => legSlot_eq_of_mem hf hj hM fun x hx hr => by
    have hjU : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
    have hl := legPtrAt_inSpan_pfl hf hjU hx
    rcases hr with h | h | h; exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hjU) hx ((hdrValid_of_pfl hf).inSpan_sub (by decide) h)
    exact not_inSpan_of_spansDisjoint hDF hl (hd.inSpan_sub (by decide) h); exact not_inSpan_of_spansDisjoint hMF hl (hm.inSpan_sub (by decide) h)
  have hCap2 : s'.readU64 (fData + PflOff.capital) = s1.readU64 (fData + PflOff.capital) :=
    hf.memEqOutside_readU64 (off := PflOff.capital) (by decide) (fun x hx => by rw [hM3 x (fun h => hx (Or.inr (Or.inr h))), hM2 x (fun h => hx (Or.inr (Or.inl h)))])
      fun x hx (hr : inSpan (dData + DexOff.totalCapital) 8 x ∨ inSpan (mData + MktOff.totalPosPnl) 8 x) =>
        hr.elim (@spanValid_disj_other_acct _ _ PflOff.capital 8 _ _ DexOff.totalCapital 8 _ hf hd (by decide) (by decide) hDF.symm hx) (@spanValid_disj_other_acct _ _ PflOff.capital 8 _ _ MktOff.totalPosPnl 8 _ hf hm (by decide) (by decide) hMF.symm hx)
  have hD1 := hd.memEqOutside_readU64 (off := DexOff.totalCapital) (by decide) (memEqOutside_weaken hM1 (fun _ => Or.inr)) (fun _ hx => @spanValid_disj_other_acct _ _ DexOff.totalCapital 8 _ _ PflOff.capital 8 _ hd hf (by decide) (by decide) hDF hx)
  have hDC3 := hd.memEqOutside_readU64 (off := DexOff.totalCapital) (by decide) (memEqOutside_weaken hM3 (fun _ => Or.inr)) (fun _ hx => @spanValid_disj_other_acct _ _ DexOff.totalCapital 8 _ _ MktOff.totalPosPnl 8 _ hd hm (by decide) (by decide) hDM hx)
  have hM2E : s2.readU64 (mData + MktOff.totalPosPnl) = s.readU64 (mData + MktOff.totalPosPnl) :=
    hm.memEqOutside_readU64 (off := MktOff.totalPosPnl) (by decide) (fun x hx => by rw [hM2 x (fun h => hx (Or.inr (Or.inr h))), hM1 x (fun h => hx (Or.inr (Or.inl h)))])
      fun x hx (hr : inSpan (fData + PflOff.capital) 8 x ∨ inSpan (dData + DexOff.totalCapital) 8 x) =>
        hr.elim (@spanValid_disj_other_acct _ _ MktOff.totalPosPnl 8 _ _ PflOff.capital 8 _ hm hf (by decide) (by decide) hMF hx) (@spanValid_disj_other_acct _ _ MktOff.totalPosPnl 8 _ _ DexOff.totalCapital 8 _ hm hd (by decide) (by decide) hDM.symm hx)
  exact ⟨⟨⟨by rw [mEq MktOff.realizedPool (by decide) (by decide), dEq DexOff.totalResidual (by decide) (by decide)], by rw [mEq MktOff.insurance (by decide) (by decide), dEq DexOff.totalInsurance (by decide) (by decide)],
      by rw [mEq MktOff.buffer (by decide) (by decide), dEq DexOff.totalBuffer (by decide) (by decide)], by rw [mEq MktOff.rewardAccrued (by decide) (by decide), dEq DexOff.totalRewards (by decide) (by decide)],
      by unfold svmPflTotalCap; simp only [sumListMap]; rw [hCap2, hLkEq, hR1, hDC3, hR2, hD1]; omega⟩, by rw [← hM2E, ← hR3]; omega,
    fun f hfi => by cases List.mem_singleton.mp hfi; have hSL : svmPflLockedSum fData s' = svmPflLockedSum fData s := sumN_congr _ _ 8 fun j hj => congrArg UInt64.toNat (hS j hj).2.2.2.2.2.2; rw [hSL, hLkEq]; exact Nat.le_refl _,
    fun f hfi j hj => by cases List.mem_singleton.mp hfi; let a := hS j hj; exact ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1⟩⟩, fun j hj => (hS j hj).2.2.2.2.2.2⟩

private theorem creditSatGain_open {dData mData posPnl rawGain : Ptr} {fData : Ptr} {r : UInt64} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hDM : spansDisjoint dData DexOff.size mData MktOff.size) (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hok : Program.creditSatGain mData posPnl rawGain s = .ok r s') :
    SvmPnlOpen dData mData [fData] posPnl.toNat r.toNat s s' ∧ ∀ j < 8, s'.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.lockedMm) = s.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.lockedMm) := by
  unfold Program.creditSatGain at hok; have hok := bind_loadU64_ok hok; rcases (bind_ok_iff ..).mp hok with ⟨_, s1, hS1, hR⟩; rw [storeU64_ok_iff] at hS1; rw [pure_ok_iff] at hR; rcases hR with ⟨rfl, rfl⟩
  have hM : memEqOutside s'.mem s.mem (MemStackOr (inSpan (mData + MktOff.totalPosPnl) 8)) := by rw [hS1]; exact fun x hx => mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by decide) (by decide)).2.1 (fun h => hx (Or.inr h))
  have dEq := fun {o} ho => memEqOutside_readU64_disj_span (off := o) hd ho hM (fun _ h => hm.inSpan_sub (off := MktOff.totalPosPnl) (w := 8) (by decide) h) hDM.symm
  have mEq := fun {o} ho hD => hm.memEqOutside_readU64 (off := o) ho hM fun _ hx hi => spanValid_field_disj hm ho (by decide) hD hx hi
  have hFDisj : ∀ x, inSpan fData PflOff.size x → ¬ inSpan (mData + MktOff.totalPosPnl) 8 x := fun x hx hi => not_inSpan_of_spansDisjoint hMF hx (hm.inSpan_sub (off := MktOff.totalPosPnl) (w := 8) (by decide) hi)
  have hOP := otherPfl_pres_of_mem default hf hM hFDisj; have hLkEq := hf.memEqOutside_readU64 (off := PflOff.totalLockedMm) (by decide) hM fun x hx => hFDisj x (hf.inSpan_sub (by decide) hx)
  have hMax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  let cur := s.readU64 (mData + MktOff.totalPosPnl); let g := Program.satAddGain rawGain posPnl cur
  have hLtP : posPnl.toNat < 2 ^ 64 := posPnl.toNat_lt; have hLtC : cur.toNat < 2 ^ 64 := cur.toNat_lt
  have hMin : ∀ a b : UInt64, (if a < b then a else b).toNat ≤ a.toNat ∧ (if a < b then a else b).toNat ≤ b.toNat := fun a b => by by_cases h : a < b <;> simp [h] <;> rw [UInt64.lt_iff_toNat_lt] at h <;> omega
  have m1 := hMin rawGain (if (0xFFFFFFFFFFFFFFFF - posPnl) < (0xFFFFFFFFFFFFFFFF - cur) then 0xFFFFFFFFFFFFFFFF - posPnl else 0xFFFFFFFFFFFFFFFF - cur)
  have m2 := hMin (0xFFFFFFFFFFFFFFFF - posPnl) (0xFFFFFFFFFFFFFFFF - cur)
  have hgPos : g.toNat ≤ 2 ^ 64 - 1 - posPnl.toNat := by have := Nat.le_trans m1.2 m2.1; rw [u64_sub_toNat_noWrap (by omega), hMax] at this; exact this
  have hgCur : g.toNat ≤ 2 ^ 64 - 1 - cur.toNat := by have := Nat.le_trans m1.2 m2.2; rw [u64_sub_toNat_noWrap (by omega), hMax] at this; exact this
  have hRdTot : s'.readU64 (mData + MktOff.totalPosPnl) = cur + g := by rw [hS1]; exact SvmState.readU64_writeU64_same s (mData + MktOff.totalPosPnl) (cur + g)
  have hPnlOk : (posPnl + g).toNat + cur.toNat ≤ posPnl.toNat + (s'.readU64 (mData + MktOff.totalPosPnl)).toNat := by rw [hRdTot, u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)]; omega
  exact ⟨⟨⟨by rw [mEq (by decide) (by decide), dEq (by decide)], by rw [mEq (by decide) (by decide), dEq (by decide)], by rw [mEq (by decide) (by decide), dEq (by decide)],
      by rw [mEq (by decide) (by decide), dEq (by decide)], by simp only [sumListMap]; rw [hOP.1, dEq (by decide)]; exact Nat.le_refl _⟩, hPnlOk,
    fun f hfi => by cases List.mem_singleton.mp hfi; rw [hOP.2.2, hLkEq]; exact Nat.le_refl _,
    fun f hfi j hj => by cases List.mem_singleton.mp hfi; have hjU : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
                         have a := legSlot_eq_of_mem hf hj hM fun x hx => hFDisj x (legPtrAt_inSpan_pfl hf hjU hx); exact ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1⟩⟩,
    fun j hj => (legSlot_eq_of_mem hf hj hM fun x hx => hFDisj x (legPtrAt_inSpan_pfl hf (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj) hx)).2.2.2.2.2.2⟩

private theorem realizeFrontedPnl_open {dData mData fData posPnl rPool totPnl availIns r : Ptr} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size) (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hok : Program.realizeFrontedPnl dData mData fData posPnl rPool totPnl availIns s = .ok r s') :
    SvmPnlOpen dData mData [fData] posPnl.toNat r.toNat s s' ∧ ∀ j < 8, s'.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.lockedMm) = s.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.lockedMm) := by
  have hP1 : ∀ f ∈ [fData], PflPtrValid f ∧ spansDisjoint dData DexOff.size f PflOff.size ∧ spansDisjoint mData MktOff.size f PflOff.size := fun f hfi => by cases List.mem_singleton.mp hfi; exact ⟨hf, hDF, hMF⟩
  have hP1' : ∀ f ∈ [fData], PflPtrValid f ∧ spansDisjoint mData MktOff.size f PflOff.size := fun f hf => ⟨(hP1 f hf).1, (hP1 f hf).2.2⟩
  unfold Program.realizeFrontedPnl at hok; rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨totAvail, _, hok⟩
  rcases ite_sol_cases hok with hYes | hNo
  · have hT3 : ∀ st : SvmState, (Program.addU64At fData PflOff.capital posPnl >>= fun _ => Program.addU64At dData DexOff.totalCapital posPnl >>= fun _ => Program.subU64At mData MktOff.totalPosPnl posPnl >>= fun _ => pure (0 : UInt64)) st = .ok r s' →
        SvmPnlOpen dData mData [fData] posPnl.toNat r.toNat st s' ∧ ∀ j < 8, s'.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.lockedMm) = st.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.lockedMm) := fun st h => by
      rcases (bind_ok_iff ..).mp h with ⟨_, sa, ha, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, sb, hb, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, sc, hc, hR⟩; rw [pure_ok_iff] at hR; rcases hR with ⟨rfl, rfl⟩
      exact payWinner_open hd hm hf hDM hDF hMF (by rw [bind_ok_iff]; exact ⟨(), sa, ha, (bind_ok_iff ..).mpr ⟨(), sb, hb, hc⟩⟩)
    let fromR := if posPnl < rPool then posPnl else rPool; let fromIns := posPnl - fromR
    have hT2 : ∀ st : SvmState, (if fromIns > 0 then (Program.subU64At mData MktOff.insurance fromIns >>= fun _ => Program.subU64At dData DexOff.totalInsurance fromIns >>= fun _ => Program.addU64At mData MktOff.insFronted fromIns >>= fun _ => loadU64 mData MktOff.cumFronted >>= fun cf => storeU64 mData MktOff.cumFronted (cf + fromIns) >>= fun _ => Program.addU64At fData PflOff.capital posPnl >>= fun _ => Program.addU64At dData DexOff.totalCapital posPnl >>= fun _ => Program.subU64At mData MktOff.totalPosPnl posPnl >>= fun _ => pure (0 : UInt64))
        else (Program.addU64At fData PflOff.capital posPnl >>= fun _ => Program.addU64At dData DexOff.totalCapital posPnl >>= fun _ => Program.subU64At mData MktOff.totalPosPnl posPnl >>= fun _ => pure (0 : UInt64))) st = .ok r s' →
        SvmPnlOpen dData mData [fData] posPnl.toNat r.toNat st s' ∧ ∀ j < 8, s'.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.lockedMm) = st.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.lockedMm) := fun st h => by
      rcases ite_sol_cases h with hPos | hZ
      · rcases (bind_ok_iff ..).mp hPos with ⟨_, sa, ha, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, sb, hb, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, sc, hc, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, sd, hd', k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, se, he, kRest⟩
        have hKa := pairMove_pres hd hm hDM hP1 (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, rfl⟩)) true (by simpa [bind_ok_iff] using ⟨(), sa, ha, hb⟩)
        have hKb := nonBucket_mkt_pres (o := MktOff.insFronted) hd hm hDM hP1' (memEqOutside_weaken (addU64At_step hm (by decide) hc).1 (fun _ => Or.inr)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        rw [loadU64_ok_iff] at hd'; rcases hd' with ⟨rfl, hSd⟩; rw [hSd, storeU64_ok_iff] at he
        have hMc : memEqOutside se.mem sc.mem (MemStackOr (inSpan (mData + MktOff.cumFronted) 8)) := by rw [he]; exact fun x hx => mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by decide) (by decide)).2.1 (fun h => hx (Or.inr h))
        have hKabc := skp_trans hKa (skp_trans hKb (nonBucket_mkt_pres (o := MktOff.cumFronted) hd hm hDM hP1' hMc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
        have h3 := hT3 se kRest; exact ⟨(skp_toPnlOpen hKabc posPnl.toNat).trans h3.1, fun j hj => (h3.2 j hj).trans (hKabc.4 fData (by simp) j hj).2.2.2.2.2.2⟩
      · exact hT3 st hZ
    rcases ite_sol_cases hYes with hPos | hZ
    · rcases (bind_ok_iff ..).mp hPos with ⟨_, sa, ha, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, sb, hb, kRest⟩
      have hK := pairMove_pres hd hm hDM hP1 (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) true (by simpa [bind_ok_iff] using ⟨(), sa, ha, hb⟩)
      have h2 := hT2 sb kRest; exact ⟨(skp_toPnlOpen hK posPnl.toNat).trans h2.1, fun j hj => (h2.2 j hj).trans (hK.4 fData (by simp) j hj).2.2.2.2.2.2⟩
    · exact hT2 s hZ
  · rw [pure_ok_iff] at hNo; rcases hNo with ⟨rfl, rfl⟩; exact ⟨SvmPnlOpen.refl _ _ _ _ _, fun _ _ => rfl⟩

private theorem realizeWinnerPnl_open {dData mData fData posPnl r : Ptr} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size) (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 8) (hok : Program.realizeWinnerPnl dData mData fData posPnl s = .ok r s') :
    SvmPnlOpen dData mData [fData] posPnl.toNat r.toNat s s' ∧ ∀ j < 8, s'.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.lockedMm) = s.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.lockedMm) := by
  have hP : ∀ f ∈ [fData], PflPtrValid f ∧ spansDisjoint dData DexOff.size f PflOff.size ∧ spansDisjoint mData MktOff.size f PflOff.size := fun f hfi => by cases List.mem_singleton.mp hfi; exact ⟨hf, hDF, hMF⟩
  unfold Program.realizeWinnerPnl at hok
  by_cases hZ : (posPnl == 0) = true
  · simp only [hZ, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨rfl, rfl⟩; rw [beq_iff_eq.mp hZ]; exact ⟨SvmPnlOpen.refl _ _ _ _ _, fun _ _ => rfl⟩
  · simp only [hZ, Bool.false_eq_true, ↓reduceIte] at hok; have h1 := bind_loadU64_ok hok; have h2 := bind_loadU64_ok h1; have hNz := bind_loadU8_ok h2
    rcases ite_sol_cases hNz with hSt | hAct
    · rw [pure_ok_iff] at hSt; rcases hSt with ⟨rfl, rfl⟩; exact ⟨SvmPnlOpen.refl _ _ _ _ _, fun _ _ => rfl⟩
    · rcases ite_sol_cases hAct with hPool | hElse
      · rcases (bind_ok_iff ..).mp hPool with ⟨_, s1, h1', k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, s2, h2', k⟩
        rcases (bind_ok_iff ..).mp k with ⟨_, s3, h3, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, s4, h4, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, s5, h5, hR⟩; rw [pure_ok_iff] at hR; rcases hR with ⟨rfl, rfl⟩
        have hK := pairMove_pres hd hm hDM hP (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) true (by simpa [bind_ok_iff] using ⟨(), s1, h1', h2'⟩)
        have hW := payWinner_open hd hm hf hDM hDF hMF (by rw [bind_ok_iff]; exact ⟨(), s3, h3, (bind_ok_iff ..).mpr ⟨(), s4, h4, h5⟩⟩)
        exact ⟨(skp_toPnlOpen hK posPnl.toNat).trans hW.1, fun j hj => (hW.2 j hj).trans (hK.4 fData (by simp) j hj).2.2.2.2.2.2⟩
      · have hElse := bind_loadU16_ok hElse
        rcases ite_sol_cases hElse with hFr | hNo
        · have hFr1 := bind_loadU64_ok hFr; have hFr2 := bind_loadU64_ok hFr1; rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hFr2 with ⟨_, _, hFr3⟩
          rcases ite_sol_cases hFr3 with hEqB | hDiv
          · rcases (bind_ok_iff ..).mp hEqB with ⟨_, _, hC, hFr4⟩; rw [pure_ok_iff] at hC; rcases hC with ⟨_, rfl⟩; exact realizeFrontedPnl_open hd hm hf hDM hDF hMF hFr4
          · rcases (bind_ok_iff ..).mp hDiv with ⟨capIns, s1, hC, hFr4⟩
            have hK0 := skp_of_memOut hd hm (fun x hx => WritesWithin.mulDiv64_stack_frame _ _ _ capIns s s1 hSp.1 hSp.2 hC x (fun h => hx (Or.inl h)))
              ⟨fun _ _ => False.elim, fun _ _ => False.elim, fun _ _ => False.elim, fun _ _ => False.elim, fun _ _ => False.elim⟩
              ⟨fun _ _ => False.elim, fun _ _ => False.elim, fun _ _ => False.elim, fun _ _ => False.elim, fun _ _ => False.elim⟩ (fun f hf' => ⟨(hP f hf').1, fun _ _ => False.elim⟩)
            have hF := realizeFrontedPnl_open hd hm hf hDM hDF hMF hFr4
            exact ⟨(skp_toPnlOpen hK0 posPnl.toNat).trans hF.1, fun j hj => (hF.2 j hj).trans (hK0.4 fData (by simp) j hj).2.2.2.2.2.2⟩
        · rw [pure_ok_iff] at hNo; rcases hNo with ⟨rfl, rfl⟩; exact ⟨SvmPnlOpen.refl _ _ _ _ _, fun _ _ => rfl⟩

private theorem ite_sol_cases_cond {α : Type} {c : Prop} [Decidable c] {t e : SolanaM α} {x : α} {s s' : SvmState}
    (h : (if c then t else e) s = .ok x s') : (c ∧ t s = .ok x s') ∨ (¬ c ∧ e s = .ok x s') := by
  by_cases hc : c; exact Or.inl ⟨hc, by simpa [hc] using h⟩; exact Or.inr ⟨hc, by simpa [hc] using h⟩

private theorem settleFirewallLoss_open {dData mData fData slotIdx posPnl loss posPnl' sf : Ptr} {allowBankrupt : Bool} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size) (hDF : spansDisjoint dData DexOff.size fData PflOff.size) (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hok : Program.settleFirewallLoss dData mData fData (Program.legPtrAt fData slotIdx) posPnl loss allowBankrupt s = .ok (posPnl', sf) s') :
    SvmPnlOpen dData mData [fData] posPnl.toNat posPnl'.toNat s s' ∧ (allowBankrupt = false → sf = 0) ∧
    ∀ j < 8, j ≠ slotIdx.toNat → s'.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.lockedMm) = s.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.lockedMm) := by
  let lp := Program.legPtrAt fData slotIdx; have hLpV := legPtrAt_spanValid hf hIdx; have hDisjHL := legPtrAt_disj_hdr hf hIdx; have hHdrV := hdrValid_of_pfl hf
  have hP : ∀ f ∈ [fData], PflPtrValid f ∧ spansDisjoint dData DexOff.size f PflOff.size ∧ spansDisjoint mData MktOff.size f PflOff.size := fun f hfi => by cases List.mem_singleton.mp hfi; exact ⟨hf, hDF, hMF⟩
  have hSpec := kernel_settleFirewallLoss_spec dData mData fData lp posPnl loss posPnl' sf allowBankrupt s s' hd hm hf slotIdx hIdx rfl hDM hDF hMF hok
  unfold Program.settleFirewallLoss at hok
  rcases do_if_jp_ok hok with ⟨s1, h1, hok⟩
  have ⟨hM1, hMP1⟩ : memEqOutside s1.mem s.mem (inSpan (mData + MktOff.totalPosPnl) 8) ∧
      (s1.readU64 (mData + MktOff.totalPosPnl)).toNat + posPnl.toNat = (s.readU64 (mData + MktOff.totalPosPnl)).toNat + (posPnl - (if loss < posPnl then loss else posPnl)).toNat := by
    rcases ite_sol_cases_cond h1 with ⟨_, hPos⟩ | ⟨hNGt, hZ⟩
    · have ⟨hM, _, hR⟩ := subU64At_step hm (by decide) hPos
      have hB : (if loss < posPnl then loss else posPnl).toNat ≤ posPnl.toNat := by split; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›); exact Nat.le_refl _
      exact ⟨hM, by rw [u64_sub_toNat_noWrap hB]; omega⟩
    · rw [pure_ok_iff] at hZ; have h0 : (if loss < posPnl then loss else posPnl) = 0 := Classical.byContradiction fun hne => hNGt (UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun e => hne (UInt64.toNat_inj.mp e)))
      exact ⟨fun _ _ => by rw [hZ.2], by rw [hZ.2, h0, u64_sub_toNat_noWrap (by simp), UInt64.toNat_zero]; omega⟩
  have hok := bind_loadU64_ok hok; rcases do_if_jp_ok hok with ⟨s2, h2, hok⟩
  have hM2 : memEqOutside s2.mem s1.mem (inSpan (fData + PflOff.capital) 8) := by
    rcases ite_sol_cases h2 with hPos | hZ
    · rw [storeU64_ok_iff] at hPos; rw [hPos]; exact fun x hx => mem_writeU64_outside_span _ _ x _ (hf.off_noWrap (by decide) (by decide)).2.1 hx
    · rw [pure_ok_iff] at hZ; rw [hZ.2]; exact fun _ _ => rfl
  have hok := bind_loadU64_ok hok; rcases do_if2_jp_ok hok with ⟨s3, h3, hok⟩
  have hM3 : memEqOutside s3.mem s2.mem (fun x => inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x) := by
    rcases ite_sol_cases h3 with hPos | hZ
    · rcases (bind_ok_iff ..).mp hPos with ⟨_, sa, ha, hb⟩; rw [storeU64_ok_iff] at ha; subst sa
      have hMb := (subU64At_step hf (by decide) hb).1
      exact fun x hx => by rw [hMb x (fun h => hx (Or.inr h)), mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (fun h => hx (Or.inl h))]
    · rw [pure_ok_iff] at hZ; rw [hZ.2]; exact fun _ _ => rfl
  rcases (bind_ok_iff ..).mp hok with ⟨sf1, s4, h4, hok⟩
  have ⟨hK4, rfl, hAllow⟩ := writeOffShortfall_pres hd hm hDM hP h4
  rcases do_if2_jp_ok hok with ⟨s5, h5, hR⟩; rw [pure_ok_iff] at hR; rcases hR with ⟨hPair, rfl⟩
  have hPnlOut : posPnl' = posPnl - (if loss < posPnl then loss else posPnl) := (Prod.mk.inj hPair).1
  have hSfEq : sf1 = sf := (Prod.mk.inj hPair).2.symm; subst hSfEq
  have ⟨hmP4', hmR4', hmF4', hTLk4', hS4'⟩ : s'.readU64 (mData + MktOff.totalPosPnl) = s4.readU64 (mData + MktOff.totalPosPnl) ∧
      (s'.readU64 (mData + MktOff.realizedPool)).toNat + (s4.readU64 (dData + DexOff.totalResidual)).toNat = (s4.readU64 (mData + MktOff.realizedPool)).toNat + (s'.readU64 (dData + DexOff.totalResidual)).toNat ∧
      (s'.readU64 (mData + MktOff.rewardAccrued)).toNat + (s4.readU64 (dData + DexOff.totalRewards)).toNat = (s4.readU64 (mData + MktOff.rewardAccrued)).toNat + (s'.readU64 (dData + DexOff.totalRewards)).toNat ∧
      s'.readU64 (fData + PflOff.totalLockedMm) = s4.readU64 (fData + PflOff.totalLockedMm) ∧ ∀ j < 8, LegCoreEq (Program.legPtrAt fData (UInt64.ofNat j)) s4 s' := by
    rcases ite_sol_cases h5 with hPos | hZ
    · rcases (bind_ok_iff ..).mp hPos with ⟨_, sa, ha, hb⟩; have hMa := (subU64At_step hd (by decide) ha).1; have hKb := creditMarketFromLoser_pres hd hm hDM hP hb
      have hmP := hm.memEqOutside_readU64 (off := MktOff.totalPosPnl) (by decide) (memEqOutside_weaken hMa (fun _ => Or.inr)) fun _ hx hi => @spanValid_disj_other_acct _ _ MktOff.totalPosPnl 8 _ _ DexOff.totalCapital 8 _ hm hd (by decide) (by decide) hDM.symm hx hi
      have hmR := hm.memEqOutside_readU64 (off := MktOff.realizedPool) (by decide) (memEqOutside_weaken hMa (fun _ => Or.inr)) fun _ hx hi => @spanValid_disj_other_acct _ _ MktOff.realizedPool 8 _ _ DexOff.totalCapital 8 _ hm hd (by decide) (by decide) hDM.symm hx hi
      have hdR := hd.memEqOutside_readU64 (off := DexOff.totalResidual) (by decide) (memEqOutside_weaken hMa (fun _ => Or.inr)) (fun _ hx hi => spanValid_field_disj hd (by decide) (by decide) (by decide) hx hi)
      have hmF := hm.memEqOutside_readU64 (off := MktOff.rewardAccrued) (by decide) (memEqOutside_weaken hMa (fun _ => Or.inr)) fun _ hx hi => @spanValid_disj_other_acct _ _ MktOff.rewardAccrued 8 _ _ DexOff.totalCapital 8 _ hm hd (by decide) (by decide) hDM.symm hx hi
      have hdF := hd.memEqOutside_readU64 (off := DexOff.totalRewards) (by decide) (memEqOutside_weaken hMa (fun _ => Or.inr)) (fun _ hx hi => spanValid_field_disj hd (by decide) (by decide) (by decide) hx hi)
      have hTL := hf.memEqOutside_readU64 (off := PflOff.totalLockedMm) (by decide) (memEqOutside_weaken hMa (fun _ => Or.inr)) fun _ hx hi => @spanValid_disj_other_acct _ _ PflOff.totalLockedMm 8 _ _ DexOff.totalCapital 8 _ hf hd (by decide) (by decide) hDF.symm hx hi
      have hSa := fun j (hj : j < 8) => legSlot_eq_of_mem hf hj (memEqOutside_weaken hMa (fun _ => Or.inr)) fun _ hx hi =>
        not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj) hx) (hd.inSpan_sub (by decide) hi)
      have hSb := hKb.4 fData (by simp); have hTLb := UInt64.toNat_inj.mp (hKb.3 fData (by simp))
      exact ⟨hKb.2.trans hmP, by have := hKb.1.1; rw [hmR, hdR] at this; exact this, by have := hKb.1.4; rw [hmF, hdF] at this; exact this, hTLb.trans hTL, fun j hj =>
        let x := hSa j hj; let y := hSb j hj; ⟨y.1.trans x.1, y.2.1.trans x.2.1, y.2.2.1.trans x.2.2.1, y.2.2.2.1.trans x.2.2.2.1, y.2.2.2.2.1.trans x.2.2.2.2.1, y.2.2.2.2.2.1.trans x.2.2.2.2.2.1, y.2.2.2.2.2.2.trans x.2.2.2.2.2.2⟩⟩
    · rw [pure_ok_iff] at hZ; rw [hZ.2]; exact ⟨rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  have hM03 : memEqOutside s3.mem s.mem (MemStackOr fun x => inSpan (mData + MktOff.totalPosPnl) 8 x ∨ inSpan (fData + PflOff.capital) 8 x ∨ inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x) :=
    fun x hx => by rw [hM3 x (fun h => h.elim (fun ha => hx (Or.inr (Or.inr (Or.inr (Or.inl ha))))) (fun ha => hx (Or.inr (Or.inr (Or.inr (Or.inr ha)))))),
      hM2 x (fun ha => hx (Or.inr (Or.inr (Or.inl ha)))), hM1 x (fun ha => hx (Or.inr (Or.inl ha)))]
  have hNotM03 : ∀ {o : Ptr}, o.toNat + 8 ≤ MktOff.size.toNat → ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.totalPosPnl, size := 8 } = true →
      ∀ x, inSpan (mData + o) 8 x → ¬ (inSpan (mData + MktOff.totalPosPnl) 8 x ∨ inSpan (fData + PflOff.capital) 8 x ∨ inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x) := fun ho hdM x hx hr =>
    hr.elim (spanValid_field_disj hm ho (by decide) hdM hx) fun hr => hr.elim (fun h => not_inSpan_of_spansDisjoint hMF (hf.inSpan_sub (by decide) h) (hm.inSpan_sub ho hx))
      fun hr => hr.elim (fun h => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) h)) (hm.inSpan_sub ho hx)) (fun h => not_inSpan_of_spansDisjoint hMF (hf.inSpan_sub (by decide) h) (hm.inSpan_sub ho hx))
  have hNotD03 : ∀ {o : Ptr}, o.toNat + 8 ≤ DexOff.size.toNat → ∀ x, inSpan (dData + o) 8 x → ¬ (inSpan (mData + MktOff.totalPosPnl) 8 x ∨ inSpan (fData + PflOff.capital) 8 x ∨ inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x) := fun ho x hx hr =>
    hr.elim (fun h => not_inSpan_of_spansDisjoint hDM (hm.inSpan_sub (by decide) h) (hd.inSpan_sub ho hx)) fun hr => hr.elim (fun h => not_inSpan_of_spansDisjoint hDF (hf.inSpan_sub (by decide) h) (hd.inSpan_sub ho hx))
      fun hr => hr.elim (fun h => not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) h)) (hd.inSpan_sub ho hx)) (fun h => not_inSpan_of_spansDisjoint hDF (hf.inSpan_sub (by decide) h) (hd.inSpan_sub ho hx))
  have hmR03 := hm.memEqOutside_readU64 (off := MktOff.realizedPool) (by decide) hM03 (hNotM03 (by decide) (by decide))
  have hdR03 := hd.memEqOutside_readU64 (off := DexOff.totalResidual) (by decide) hM03 (hNotD03 (by decide))
  have hmF03 := hm.memEqOutside_readU64 (off := MktOff.rewardAccrued) (by decide) hM03 (hNotM03 (by decide) (by decide))
  have hdF03 := hd.memEqOutside_readU64 (off := DexOff.totalRewards) (by decide) hM03 (hNotD03 (by decide))
  have hmP4 := hK4.2; have hS34 := hK4.4 fData (by simp); have hLk34 := hK4.3 fData (by simp)
  have hS03 : ∀ j < 8, j ≠ slotIdx.toNat → LegCoreEq (Program.legPtrAt fData (UInt64.ofNat j)) s s3 := fun j hj hne => by
    have hjU : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
    exact legSlot_eq_of_mem hf hj hM03 fun x hx hr =>
      hr.elim (fun h => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hjU hx) (hm.inSpan_sub (by decide) h))
        fun hr => hr.elim (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hjU) hx (hHdrV.inSpan_sub (by decide) h))
        fun hr => hr.elim (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hf hjU hIdx fun e => hne (by rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])) (hLpV.inSpan_sub (by decide) h) hx)
        (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hjU) hx (hHdrV.inSpan_sub (by decide) h))
  have hL03 : LegBaseEq lp s s3 := by
    have hD : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ PflOff.legStride.toNat → ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.lockedMm, size := 8 } = true →
        ∀ x, inSpan (lp + o) w x → ¬ (inSpan (mData + MktOff.totalPosPnl) 8 x ∨ inSpan (fData + PflOff.capital) 8 x ∨ inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x) := fun ho hdL x hx hr =>
      hr.elim (fun h => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub ho hx)) (hm.inSpan_sub (by decide) h))
        fun hr => hr.elim (fun h => not_inSpan_of_spansDisjoint hDisjHL (hLpV.inSpan_sub ho hx) (hHdrV.inSpan_sub (by decide) h))
        fun hr => hr.elim (spanValid_field_disj hLpV ho (by decide) hdL hx) (fun h => not_inSpan_of_spansDisjoint hDisjHL (hLpV.inSpan_sub ho hx) (hHdrV.inSpan_sub (by decide) h))
    exact ⟨hLpV.memEqOutside_readU8 (by decide) hM03 (hD (by decide) (by decide) _ legSlot_in1), hLpV.memEqOutside_readU8 (by decide) hM03 (hD (by decide) (by decide) _ legSlot_in1),
      hLpV.memEqOutside_readPubkey (by decide) hM03 (hD (by decide) (by decide)), hLpV.memEqOutside_readU64 (by decide) hM03 (hD (by decide) (by decide)),
      hLpV.memEqOutside_readU64 (by decide) hM03 (hD (by decide) (by decide)), hLpV.memEqOutside_readU64 (by decide) hM03 (hD (by decide) (by decide))⟩
  have hLk03 : svmPflLockedSum fData s3 + (s.readU64 (fData + PflOff.totalLockedMm)).toNat = svmPflLockedSum fData s + (s3.readU64 (fData + PflOff.totalLockedMm)).toNat := by
    have hSum := svmPflLockedSum_update_one fData s s3 slotIdx hIdx fun j hj hne => (hS03 j hj hne).2.2.2.2.2.2
    have hL12 : s2.readU64 (lp + LegOff.lockedMm) = s.readU64 (lp + LegOff.lockedMm) ∧ s2.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) :=
      ⟨hLpV.memEqOutside_readU64 (by decide) (memEqOutside_weaken (fun x hx => by rw [hM2 x (fun h => hx (Or.inr h)), hM1 x (fun h => hx (Or.inl h))]) (fun _ => Or.inr))
         fun _ hx (hr : inSpan (mData + MktOff.totalPosPnl) 8 _ ∨ inSpan (fData + PflOff.capital) 8 _) =>
         hr.elim (fun h => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hm.inSpan_sub (by decide) h)) (fun h => not_inSpan_of_spansDisjoint hDisjHL (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h)),
       hf.memEqOutside_readU64 (by decide) (memEqOutside_weaken (fun x hx => by rw [hM2 x (fun h => hx (Or.inr h)), hM1 x (fun h => hx (Or.inl h))]) (fun _ => Or.inr))
         fun _ hx (hr : inSpan (mData + MktOff.totalPosPnl) 8 _ ∨ inSpan (fData + PflOff.capital) 8 _) =>
         hr.elim (fun h => not_inSpan_of_spansDisjoint hMF (hf.inSpan_sub (by decide) hx) (hm.inSpan_sub (by decide) h)) (spanValid_field_disj hf (by decide) (by decide) (by decide) hx)⟩
    rcases ite_sol_cases h3 with hPos | hZ
    · rcases (bind_ok_iff ..).mp hPos with ⟨_, sa, ha, hb⟩; rw [storeU64_ok_iff] at ha; subst sa; have ⟨hMb, _, hRb⟩ := subU64At_step hf (by decide) hb
      let lockDeb := if (loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < s1.readU64 (fData + PflOff.capital) then loss - (if loss < posPnl then loss else posPnl) else s1.readU64 (fData + PflOff.capital)) < s2.readU64 (lp + LegOff.lockedMm) then (loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < s1.readU64 (fData + PflOff.capital) then loss - (if loss < posPnl then loss else posPnl) else s1.readU64 (fData + PflOff.capital)) else s2.readU64 (lp + LegOff.lockedMm)
      have hL3 : s3.readU64 (lp + LegOff.lockedMm) = s2.readU64 (lp + LegOff.lockedMm) - lockDeb := by
        rw [readU64_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.lockedMm) (w := 8) (by decide) (by decide)).2.1
          fun _ hx => hMb _ fun h => not_inSpan_of_spansDisjoint hDisjHL (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h),
          SvmState.readU64_writeU64_same]
      have hTL2 : (s2.writeU64 (lp + LegOff.lockedMm) (s2.readU64 (lp + LegOff.lockedMm) - lockDeb)).readU64 (fData + PflOff.totalLockedMm) = s2.readU64 (fData + PflOff.totalLockedMm) :=
        readU64_eq_of_memEqRange (hf.off_noWrap (off := PflOff.totalLockedMm) (w := 8) (by decide) (by decide)).2.1
          fun _ hx => mem_writeU64_outside_span _ _ _ _ (hLpV.off_noWrap (off := LegOff.lockedMm) (w := 8) (by decide) (by decide)).2.1
            fun h => not_inSpan_of_spansDisjoint hDisjHL (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by decide) hx)
      have hLe : lockDeb.toNat ≤ (s2.readU64 (lp + LegOff.lockedMm)).toNat := by
        dsimp only [lockDeb]
        by_cases hC : ((loss - if loss < posPnl then loss else posPnl) - if (loss - if loss < posPnl then loss else posPnl) < s1.readU64 (fData + PflOff.capital) then loss - if loss < posPnl then loss else posPnl else s1.readU64 (fData + PflOff.capital)) < s2.readU64 (lp + LegOff.lockedMm)
        · simp [hC, Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hC)]
        · simp [hC]
      dsimp only [lockDeb, lp] at hL3 hLe hTL2; dsimp only [lp] at hL12 hSum; rw [hTL2] at hRb; rw [hL12.1] at hLe hRb; rw [hL3, hL12.1, u64_sub_toNat_noWrap hLe] at hSum; rw [hL12.2] at hRb; omega
    · rw [pure_ok_iff] at hZ; dsimp only [lp] at hL12 hSum; rw [hZ.2, hL12.1] at hSum; rw [hZ.2, hL12.2]; omega
  have hMP23 : s3.readU64 (mData + MktOff.totalPosPnl) = s1.readU64 (mData + MktOff.totalPosPnl) :=
    hm.memEqOutside_readU64 (by decide) (memEqOutside_weaken (fun x hx => by rw [hM3 x (fun h => hx (Or.inr h)), hM2 x (fun h => hx (Or.inl h))]) (fun _ => Or.inr)) fun _ hx (hr : inSpan (fData + PflOff.capital) 8 _ ∨ inSpan (lp + LegOff.lockedMm) 8 _ ∨ inSpan (fData + PflOff.totalLockedMm) 8 _) =>
      hr.elim (fun h => not_inSpan_of_spansDisjoint hMF (hf.inSpan_sub (by decide) h) (hm.inSpan_sub (by decide) hx)) fun hr => hr.elim (fun h => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) h)) (hm.inSpan_sub (by decide) hx)) (fun h => not_inSpan_of_spansDisjoint hMF (hf.inSpan_sub (by decide) h) (hm.inSpan_sub (by decide) hx))
  have hLk34S : svmPflLockedSum fData s4 = svmPflLockedSum fData s3 := sumN_congr _ _ 8 fun j hj => congrArg UInt64.toNat (hS34 j hj).2.2.2.2.2.2
  have hLk4'S : svmPflLockedSum fData s' = svmPflLockedSum fData s4 := sumN_congr _ _ 8 fun j hj => congrArg UInt64.toNat (hS4' j hj).2.2.2.2.2.2
  refine ⟨⟨⟨by have := hK4.1.1; rw [hmR03, hdR03] at this; omega, by have := hSpec.2.2.2.2.2.2.1; have := hSpec.2.2.2.2.2.2.2.1; omega,
      by have := hSpec.2.2.2.1; have := hSpec.2.2.2.2.1; omega, by have := hK4.1.4; rw [hmF03, hdF03] at this; omega,
      by simp only [sumListMap]; have := hSpec.2.2.1; have := hSpec.2.2.2.2.2.2.2.2.2.2.2.1; unfold svmPflTotalCap; omega⟩,
    by rw [hmP4', hmP4, hMP23, hPnlOut]; omega,
    fun f hfi => by cases List.mem_singleton.mp hfi; have := congrArg UInt64.toNat hTLk4'; omega,
    fun f hfi j hj => by
      cases List.mem_singleton.mp hfi; by_cases hjs : j = slotIdx.toNat
      · subst hjs; rw [UInt64.ofNat_toNat]; let b := hS34 slotIdx.toNat hIdx; let c := hS4' slotIdx.toNat hIdx; rw [UInt64.ofNat_toNat] at b c
        exact ⟨c.1.trans (b.1.trans hL03.1), c.2.1.trans (b.2.1.trans hL03.2.1), c.2.2.1.trans (b.2.2.1.trans hL03.2.2.1),
          c.2.2.2.1.trans (b.2.2.2.1.trans hL03.2.2.2.1), c.2.2.2.2.1.trans (b.2.2.2.2.1.trans hL03.2.2.2.2.1), c.2.2.2.2.2.1.trans (b.2.2.2.2.2.1.trans hL03.2.2.2.2.2)⟩
      · have a := hS03 j hj hjs; have b := hS34 j hj; have c := hS4' j hj
        exact ⟨c.1.trans (b.1.trans a.1), c.2.1.trans (b.2.1.trans a.2.1), c.2.2.1.trans (b.2.2.1.trans a.2.2.1),
          c.2.2.2.1.trans (b.2.2.2.1.trans a.2.2.2.1), c.2.2.2.2.1.trans (b.2.2.2.2.1.trans a.2.2.2.2.1), c.2.2.2.2.2.1.trans (b.2.2.2.2.2.1.trans a.2.2.2.2.2.1)⟩⟩,
    hAllow, fun j hj hne => (hS4' j hj).2.2.2.2.2.2.trans ((hS34 j hj).2.2.2.2.2.2.trans (hS03 j hj hne).2.2.2.2.2.2)⟩

def SvmPflSlotsZeroClean (fData : Ptr) (s : SvmState) : Prop :=
  ∀ j < 8, s.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.active) = 0 →
    s.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.side) = SIDE_FLAT ∧
    s.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.rawBasis) = 0 ∧
    s.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.posPnl) = 0 ∧
    s.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.lockedMm) = 0

def LegsMidNodup (fData : Ptr) (s : SvmState) : Prop :=
  ∀ i < 8, ∀ j < 8, s.readU8 (Program.legPtrAt fData (UInt64.ofNat i) + LegOff.active) ≠ 0 →
    s.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.active) ≠ 0 →
    s.readU64 (Program.legPtrAt fData (UInt64.ofNat i) + LegOff.marketId) =
    s.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.marketId) → i = j

def SvmLegSlotStep (mktK : Pubkey) (mid fData slotIdx : Ptr) (s s' : SvmState) : Prop :=
  let lp := Program.legPtrAt fData slotIdx
  (s'.readU8 (lp + LegOff.active) = 0 → s'.readU8 (lp + LegOff.side) = SIDE_FLAT ∧ s'.readU64 (lp + LegOff.rawBasis) = 0 ∧
    s'.readU64 (lp + LegOff.posPnl) = 0 ∧ s'.readU64 (lp + LegOff.lockedMm) = 0) ∧
  (s'.readU8 (lp + LegOff.active) ≠ 0 →
    (s.readU8 (lp + LegOff.active) ≠ 0 ∧ s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧ readPubkey s' (lp + LegOff.market) = readPubkey s (lp + LegOff.market)) ∨
    (s'.readU64 (lp + LegOff.marketId) = mid ∧ readPubkey s' (lp + LegOff.market) = mktK)) ∧
  (s.readU8 (lp + LegOff.active) ≠ 0 → readPubkey s (lp + LegOff.market) ≠ mktK → LegCoreEq lp s s')

structure SvmMktStep (dData mData : Ptr) (mktK : Pubkey) (mid : Ptr) (pPtrs : List Ptr) (s s' : SvmState) : Prop where
  bkt    : SvmBktDelta dData mData pPtrs s s'
  pnlLe  : sumListMap (fun f => svmMktPosPnlSum mktK f s') pPtrs + (s.readU64 (mData + MktOff.totalPosPnl)).toNat ≤
           sumListMap (fun f => svmMktPosPnlSum mktK f s) pPtrs + (s'.readU64 (mData + MktOff.totalPosPnl)).toNat
  lkLe   : ∀ f ∈ pPtrs, svmPflLockedSum f s' + (s.readU64 (f + PflOff.totalLockedMm)).toNat ≤ svmPflLockedSum f s + (s'.readU64 (f + PflOff.totalLockedMm)).toNat
  nodup  : ∀ f ∈ pPtrs, LegsMidNodup f s → LegsMidNodup f s'
  slots  : ∀ f ∈ pPtrs, ∀ j < 8, SvmLegSlotStep mktK mid f (UInt64.ofNat j) s s'

theorem SvmMktStep.zClean {d m : Ptr} {mk : Pubkey} {mid : Ptr} {p : List Ptr} {s s' : SvmState}
    (h : SvmMktStep d m mk mid p s s') : ∀ f ∈ p, SvmPflSlotsZeroClean f s' := fun f hf j hj => (h.5 f hf j hj).1

theorem SvmMktStep.slot_id_of_act {d m : Ptr} {mk : Pubkey} {mid : Ptr} {p : List Ptr} {s s' : SvmState}
    (h : SvmMktStep d m mk mid p s s') {f slotIdx : Ptr} (hf : f ∈ p) (hIdx : slotIdx.toNat < 8)
    (hAct : s'.readU8 (Program.legPtrAt f slotIdx + LegOff.active) ≠ 0)
    (hSlot : readPubkey s (Program.legPtrAt f slotIdx + LegOff.market) = mk ∧ s.readU64 (Program.legPtrAt f slotIdx + LegOff.marketId) = mid) :
    readPubkey s' (Program.legPtrAt f slotIdx + LegOff.market) = mk ∧ s'.readU64 (Program.legPtrAt f slotIdx + LegOff.marketId) = mid := by
  have hc := (h.5 f hf slotIdx.toNat hIdx).2.1; rw [UInt64.ofNat_toNat] at hc
  rcases hc hAct with ⟨_, hMid', hMk'⟩ | ⟨hMid', hMk'⟩
  · exact ⟨hMk'.trans hSlot.1, hMid'.trans hSlot.2⟩
  · exact ⟨hMk', hMid'⟩

theorem SvmMktStep.refl (d m : Ptr) (mk : Pubkey) (mid : Ptr) (p : List Ptr) (s : SvmState) (hZ : ∀ f ∈ p, SvmPflSlotsZeroClean f s) : SvmMktStep d m mk mid p s s :=
  ⟨sbd_refl _ _ _ _, Nat.le_refl _, fun _ _ => Nat.le_refl _, fun _ _ h => h, fun f hf j hj => ⟨hZ f hf j hj, fun h => Or.inl ⟨h, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩

theorem SvmMktStep.trans {d m : Ptr} {mk : Pubkey} {mid : Ptr} {p : List Ptr} {s s1 s2 : SvmState} (a : SvmMktStep d m mk mid p s s1) (b : SvmMktStep d m mk mid p s1 s2) : SvmMktStep d m mk mid p s s2 :=
  ⟨sbd_trans a.1 b.1, by have := a.2; have := b.2; omega, fun f hf => by have := a.3 f hf; have := b.3 f hf; omega, fun f hf hND => b.4 f hf (a.4 f hf hND),
   fun f hf j hj => let x := a.5 f hf j hj; let y := b.5 f hf j hj
    ⟨y.1, fun h2 => (y.2.1 h2).elim (fun ⟨h1, hId, hM⟩ => (x.2.1 h1).elim (fun ⟨h0, hId0, hM0⟩ => Or.inl ⟨h0, hId.trans hId0, hM.trans hM0⟩) (fun ⟨hId0, hM0⟩ => Or.inr ⟨hId.trans hId0, hM.trans hM0⟩)) Or.inr,
     fun h0 hNe => let e1 := x.2.2 h0 hNe; let e2 := y.2.2 (by rw [e1.1]; exact h0) (by rw [e1.2.2.1]; exact hNe)
       ⟨e2.1.trans e1.1, e2.2.1.trans e1.2.1, e2.2.2.1.trans e1.2.2.1, e2.2.2.2.1.trans e1.2.2.2.1, e2.2.2.2.2.1.trans e1.2.2.2.2.1, e2.2.2.2.2.2.1.trans e1.2.2.2.2.2.1, e2.2.2.2.2.2.2.trans e1.2.2.2.2.2.2⟩⟩⟩

theorem SvmMktStep.swap2 {d m : Ptr} {mk : Pubkey} {mid f1 f2 : Ptr} {s s' : SvmState} (h : SvmMktStep d m mk mid [f2, f1] s s') : SvmMktStep d m mk mid [f1, f2] s s' :=
  let sw : ∀ {f : Ptr}, f ∈ [f1, f2] → f ∈ [f2, f1] := fun hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; exact hf.symm
  ⟨sbd_swap2 h.1, by have := h.2; simp only [sumListMap] at this ⊢; omega, fun _ hf => h.3 _ (sw hf), fun _ hf => h.4 _ (sw hf), fun _ hf => h.5 _ (sw hf)⟩

end Percolator.Verify.WindDownReachability
namespace Percolator.Verify.WindDownReachabilityInternal
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachability

theorem sms_of_one_left {d m : Ptr} {mk : Pubkey} {mid fL fS : Ptr} {s s' : SvmState} (h : SvmMktStep d m mk mid [fL] s s')
    (hCapS : svmPflTotalCap fS s' = svmPflTotalCap fS s) (hPnlS : svmMktPosPnlSum mk fS s' = svmMktPosPnlSum mk fS s)
    (hLkS : svmPflLockedSum fS s' = svmPflLockedSum fS s) (hTLkS : s'.readU64 (fS + PflOff.totalLockedMm) = s.readU64 (fS + PflOff.totalLockedMm))
    (hSlotsS : ∀ j < 8, LegCoreEq (Program.legPtrAt fS (UInt64.ofNat j)) s s') (hZS : SvmPflSlotsZeroClean fS s) : SvmMktStep d m mk mid [fL, fS] s s' :=
  ⟨sbd_of_one_left h.1 hCapS, by have := h.2; simp only [sumListMap] at this ⊢; rw [hPnlS]; omega,
   fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl; exact h.3 f (by simp); rw [hLkS, hTLkS]; exact Nat.le_refl _,
   fun f hf hND => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl; exact h.4 f (by simp) hND
                      exact fun i hi j hj hAi hAj hEq => by have si := hSlotsS i hi; have sj := hSlotsS j hj; exact hND i hi j hj (by rw [← si.1]; exact hAi) (by rw [← sj.1]; exact hAj) (by rw [← si.2.2.2.1, ← sj.2.2.2.1]; exact hEq),
   fun f hf j hj => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl; exact h.5 f (by simp) j hj
                       have sj := hSlotsS j hj; have zs := hZS j hj
                       exact ⟨fun h0 => by rw [sj.2.1, sj.2.2.2.2.1, sj.2.2.2.2.2.1, sj.2.2.2.2.2.2]; exact zs (by rw [← sj.1]; exact h0),
                         fun hA => Or.inl ⟨by rw [← sj.1]; exact hA, sj.2.2.2.1, sj.2.2.1⟩, fun _ _ => sj⟩⟩

theorem sms_of_one_disj {d m : Ptr} {mk : Pubkey} {mid fL fS : Ptr} {s s' : SvmState} {R : UInt64 → Prop}
    (h : SvmMktStep d m mk mid [fL] s s') (hfS : PflPtrValid fS) (hMem : memEqOutside s'.mem s.mem (MemStackOr R))
    (hDisj : ∀ x, inSpan fS PflOff.size x → ¬ R x) (hZS : SvmPflSlotsZeroClean fS s) : SvmMktStep d m mk mid [fL, fS] s s' :=
  let o := otherPfl_pres_of_mem mk hfS hMem hDisj
  sms_of_one_left h o.1 o.2.1 o.2.2 (hfS.memEqOutside_readU64 (off := PflOff.totalLockedMm) (by decide) hMem fun x hx => hDisj x (hfS.inSpan_sub (by decide) hx))
    (fun j hj => legSlot_eq_of_mem hfS hj hMem fun x hx => hDisj x (legPtrAt_inSpan_pfl hfS (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj) hx)) hZS

theorem sms_of_one_accDisj {d m : Ptr} {mk : Pubkey} {mid fL fS : Ptr} {s s' : SvmState} {R : UInt64 → Prop}
    (h : SvmMktStep d m mk mid [fL] s s') (hfS : PflPtrValid fS) (hLo : ACC_MEM_LO.toNat ≤ fS.toNat)
    (hMem : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → s'.mem x = s.mem x)
    (hDisj : ∀ x, inSpan fS PflOff.size x → ¬ R x) (hZS : SvmPflSlotsZeroClean fS s) : SvmMktStep d m mk mid [fL, fS] s s' :=
  have hFMem : memEqOutside s'.mem s.mem (MemStackOr fun x => ¬ inSpan fS PflOff.size x) := fun x hx =>
    have hxf : inSpan fS PflOff.size x := Classical.byContradiction fun hNot => hx (Or.inr hNot)
    hMem x (Nat.le_trans hLo hxf.1) (hDisj x hxf)
  sms_of_one_disj h hfS hFMem (fun _ hxf h => h hxf) hZS

theorem skp_toMktStep {d m : Ptr} {p : List Ptr} {s s' : SvmState} (h : SvmKernelPres d m p s s')
    (mk : Pubkey) (mid : Ptr) (hZ : ∀ f ∈ p, SvmPflSlotsZeroClean f s) : SvmMktStep d m mk mid p s s' :=
  ⟨h.1, by unfold svmMktPosPnlSum
           have hS := sumListMap_congr (fun f => sumN (fun j => let lp := Program.legPtrAt f (UInt64.ofNat j)
               if s'.readU8 (lp + LegOff.active) != 0 && readPubkey s' (lp + LegOff.market) == mk then (s'.readU64 (lp + LegOff.posPnl)).toNat else 0) 8)
             (fun f => sumN (fun j => let lp := Program.legPtrAt f (UInt64.ofNat j)
               if s.readU8 (lp + LegOff.active) != 0 && readPubkey s (lp + LegOff.market) == mk then (s.readU64 (lp + LegOff.posPnl)).toNat else 0) 8)
             p fun f hf => sumN_congr _ _ 8 fun j hj => by have c := h.4 f hf j hj; dsimp only; simp only [c.1, c.2.2.1, c.2.2.2.2.2.1]
           rw [hS, h.2]; exact Nat.le_refl _,
   fun f hf => by unfold svmPflLockedSum; rw [sumN_congr _ _ 8 fun j hj => congrArg UInt64.toNat (h.4 f hf j hj).2.2.2.2.2.2, h.3 f hf]; exact Nat.le_refl _,
   fun f hf hND i hi j hj hAi hAj hEq => let si := h.4 f hf i hi; let sj := h.4 f hf j hj
     hND i hi j hj (by rw [← si.1]; exact hAi) (by rw [← sj.1]; exact hAj) (by rw [← si.2.2.2.1, ← sj.2.2.2.1]; exact hEq),
   fun f hf j hj => let sj := h.4 f hf j hj; let zs := hZ f hf j hj
     ⟨fun h0 => by rw [sj.2.1, sj.2.2.2.2.1, sj.2.2.2.2.2.1, sj.2.2.2.2.2.2]; exact zs (by rw [← sj.1]; exact h0),
      fun hA => Or.inl ⟨by rw [← sj.1]; exact hA, sj.2.2.2.1, sj.2.2.1⟩, fun _ _ => sj⟩⟩

theorem sms_of_oneSlot {dData mData fData slotIdx : Ptr} (mktK : Pubkey) (mid : Ptr) {s s' : SvmState}
    (hIdx : slotIdx.toNat < 8) (hZ : SvmPflSlotsZeroClean fData s)
    (hBkt : SvmBktDelta dData mData [fData] s s')
    (hOth : ∀ j < 8, j ≠ slotIdx.toNat → LegCoreEq (Program.legPtrAt fData (UInt64.ofNat j)) s s')
    (hPnl : (if s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0 && readPubkey s' (Program.legPtrAt fData slotIdx + LegOff.market) == mktK then (s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl)).toNat else 0) + (s.readU64 (mData + MktOff.totalPosPnl)).toNat ≤
            (if s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0 && readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) == mktK then (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl)).toNat else 0) + (s'.readU64 (mData + MktOff.totalPosPnl)).toNat)
    (hLk : (s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ≤
           (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat)
    (hNd : LegsMidNodup fData s → LegsMidNodup fData s')
    (hS : SvmLegSlotStep mktK mid fData slotIdx s s') : SvmMktStep dData mData mktK mid [fData] s s' :=
  let hPS := svmMktPosPnlSum_update_slot mktK fData s s' slotIdx hIdx fun j hj hne => let c := hOth j hj hne; ⟨c.1, c.2.2.1, c.2.2.2.2.2.1⟩
  let hLS := svmPflLockedSum_update_one fData s s' slotIdx hIdx fun j hj hne => (hOth j hj hne).2.2.2.2.2.2
  ⟨hBkt, by simp only [sumListMap]; dsimp only at hPS; omega, fun f hfi => by cases List.mem_singleton.mp hfi; omega,
   fun f hfi => by cases List.mem_singleton.mp hfi; exact hNd, fun f hfi j hj => by
     cases List.mem_singleton.mp hfi; by_cases hjs : j = slotIdx.toNat
     · subst hjs; rw [UInt64.ofNat_toNat]; exact hS
     · have sj := hOth j hj hjs; have zs := hZ j hj
       exact ⟨fun h0 => by rw [sj.2.1, sj.2.2.2.2.1, sj.2.2.2.2.2.1, sj.2.2.2.2.2.2]; exact zs (by rw [← sj.1]; exact h0),
         fun hA => Or.inl ⟨by rw [← sj.1]; exact hA, sj.2.2.2.1, sj.2.2.1⟩, fun _ _ => sj⟩⟩

theorem sms_of_oneSlot_keepId {dData mData fData slotIdx : Ptr} (mktK : Pubkey) (mid : Ptr) {s s' : SvmState}
    (hIdx : slotIdx.toNat < 8) (hZ : SvmPflSlotsZeroClean fData s) (hBkt : SvmBktDelta dData mData [fData] s s')
    (hOth : ∀ j < 8, j ≠ slotIdx.toNat → LegCoreEq (Program.legPtrAt fData (UInt64.ofNat j)) s s')
    (hPnl : (if s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0 && readPubkey s' (Program.legPtrAt fData slotIdx + LegOff.market) == mktK then (s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl)).toNat else 0) + (s.readU64 (mData + MktOff.totalPosPnl)).toNat ≤
            (if s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0 && readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) == mktK then (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl)).toNat else 0) + (s'.readU64 (mData + MktOff.totalPosPnl)).toNat)
    (hLk : (s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ≤
           (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat)
    (hId : s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) = s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ∧
          s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.marketId) = s.readU64 (Program.legPtrAt fData slotIdx + LegOff.marketId) ∧
          readPubkey s' (Program.legPtrAt fData slotIdx + LegOff.market) = readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market))
    (hClean : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) = 0 →
      s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = SIDE_FLAT ∧ s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) = 0 ∧
      s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl) = 0 ∧ s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) = 0)
    (hOthM : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0 → readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) ≠ mktK → LegCoreEq (Program.legPtrAt fData slotIdx) s s') :
    SvmMktStep dData mData mktK mid [fData] s s' :=
  sms_of_oneSlot mktK mid hIdx hZ hBkt hOth hPnl hLk (fun hND i hi j hj hAi hAj hEq => by
    have hAE : ∀ k < 8, s'.readU8 (Program.legPtrAt fData (UInt64.ofNat k) + LegOff.active) = s.readU8 (Program.legPtrAt fData (UInt64.ofNat k) + LegOff.active) ∧
        s'.readU64 (Program.legPtrAt fData (UInt64.ofNat k) + LegOff.marketId) = s.readU64 (Program.legPtrAt fData (UInt64.ofNat k) + LegOff.marketId) := fun k hk => by
      by_cases hks : k = slotIdx.toNat; subst hks; rw [UInt64.ofNat_toNat]; exact ⟨hId.1, hId.2.1⟩; have c := hOth k hk hks; exact ⟨c.1, c.2.2.2.1⟩
    exact hND i hi j hj (by rw [← (hAE i hi).1]; exact hAi) (by rw [← (hAE j hj).1]; exact hAj) (by rw [← (hAE i hi).2, ← (hAE j hj).2]; exact hEq))
    ⟨fun h0 => hClean (by rw [← hId.1]; exact h0), fun hA => Or.inl ⟨by rw [← hId.1]; exact hA, hId.2.1, hId.2.2⟩, hOthM⟩

theorem syncLegMargins_step {dData mData fData slotIdx curSlot : Ptr} (mktK : Pubkey) (mid : Ptr) {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (_hDM : spansDisjoint dData DexOff.size mData MktOff.size) (hDF : spansDisjoint dData DexOff.size fData PflOff.size) (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 40) (hZ : SvmPflSlotsZeroClean fData s)
    (hSlot : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0 → readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) = mktK ∧ s.readU64 (Program.legPtrAt fData slotIdx + LegOff.marketId) = mid)
    (hok : Program.syncLegMargins mData fData slotIdx curSlot s = .ok () s') : SvmMktStep dData mData mktK mid [fData] s s' := by
  let lp := Program.legPtrAt fData slotIdx; have hLpV := legPtrAt_spanValid hf hIdx; have hDisjHL := legPtrAt_disj_hdr hf hIdx; have hHdrV := hdrValid_of_pfl hf
  have hSpec := kernel_syncLegMargins_spec mData fData slotIdx curSlot s s' hf hIdx hSp hok
  have hId := kernel_syncLegMargins_preserves_leg_id mData fData slotIdx curSlot s s' hf hIdx hSp hok
  have hMem : memEqOutside s'.mem s.mem (MemStackOr (SyncLegFootprint fData slotIdx)) := hSpec.1
  have hNotSync : ∀ {a sz : UInt64}, spansDisjoint fData PflOff.size a sz → ∀ x, inSpan a sz x → ¬ SyncLegFootprint fData slotIdx x := fun hDisj x hx hr => by
    rcases hr with h | h | h | h | h
    · exact not_inSpan_of_spansDisjoint hDisj hx (hf.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hDisj hx (hf.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hDisj hx (hf.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hDisj hx (hf.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hDisj hx (legPtrAt_inSpan_pfl hf hIdx h)
  have hD := fun {o} ho => hd.memEqOutside_readU64 (off := o) ho hMem fun x hx => hNotSync hDF.symm x (hd.inSpan_sub ho hx)
  have hM := fun {o} ho => hm.memEqOutside_readU64 (off := o) ho hMem fun x hx => hNotSync hMF.symm x (hm.inSpan_sub ho hx)
  have hOth : ∀ j < 8, j ≠ slotIdx.toNat → LegCoreEq (Program.legPtrAt fData (UInt64.ofNat j)) s s' := fun j hj hne => by
    have hjU : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
    exact legSlot_eq_of_mem hf hj hMem fun x hx hr => by
      rcases hr with h | h | h | h | h
      · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hjU) hx (hHdrV.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hjU) hx (hHdrV.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hjU) hx (hHdrV.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hjU) hx (hHdrV.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hf hjU hIdx fun e => hne (by rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])) h hx
  have hW : ∃ (hMktPnl : readPubkey s' (lp + LegOff.market) = readPubkey s (lp + LegOff.market) ∧ s'.readU64 (lp + LegOff.posPnl) = s.readU64 (lp + LegOff.posPnl))
      (hFlatLk : s.readU8 (lp + LegOff.side) = SIDE_FLAT → s.readU64 (lp + LegOff.lockedMm) = 0 → s'.readU64 (lp + LegOff.lockedMm) = 0),
      (s'.readU64 (lp + LegOff.lockedMm)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat = (s.readU64 (lp + LegOff.lockedMm)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat := by
    have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
    have hNW_L := fun o hf' => (hLpV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
    unfold Program.syncLegMargins at hok
    have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨eff, s1, hEff, hok⟩; have ⟨hAcc1, hSt1⟩ := legEffectiveQty_spec mData lp eff s s1 (hSp.mono (by omega)) hEff
    have hEff0 : s.readU8 (lp + LegOff.side) = SIDE_FLAT → eff = 0 := fun hFl => by
      dsimp only [lp] at hFl; unfold Program.legEffectiveQty at hEff; have hE := bind_loadU64_ok (bind_loadU8_ok hEff)
      rw [hFl] at hE; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, pure_ok_iff] at hE; exact hE.1
    have hSp1 := hSt1.room_after (need := 32) hSp; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨newMm0, s2, hMm, hok⟩; have ⟨hMmNat, hAcc2, hSt2⟩ := computeMarginWithFloor_spec eff _ _ _ newMm0 s1 s2 (hSp1.mono (by omega)) hMm
    have hSp2 := hSt2.room_after (need := 16) hSp1; have hok := bind_loadU64_ok hok; rw [bind_ok_iff] at hok; rcases hok with ⟨newIm0, s3, hIm, hok⟩; have ⟨_, hAcc3, _⟩ := computeMarginWithFloor_spec eff _ _ _ newIm0 s2 s3 hSp2 hIm
    have hAcc03 : AccMemUnchanged s s3 := (hAcc1.trans hAcc2).trans hAcc3
    let newMm := if (s.readU8 (lp + LegOff.side) != SIDE_FLAT && decide (s.readU64 (lp + LegOff.rawBasis) > 0) && decide (newMm0 < s1.readU64 (mData + MktOff.minMm))) = true then s1.readU64 (mData + MktOff.minMm) else newMm0
    have hNewMm0 : s.readU8 (lp + LegOff.side) = SIDE_FLAT → newMm = 0 := fun hFl => by
      dsimp only [newMm]
      have hB : (s.readU8 (lp + LegOff.side) != SIDE_FLAT) = false := by simp [hFl]
      simp only [hB, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hE0 := hEff0 hFl; rw [hE0] at hMmNat; simp only [UInt64.toNat_zero, marginWithFloorNat, ↓reduceIte] at hMmNat; exact UInt64.toNat_inj.mp hMmNat
    have hok := bind_loadU64_ok (bind_loadU64_ok hok)
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨_, _, hok⟩; rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨_, _, hok⟩
    rcases (bind_ok_iff ..).mp hok with ⟨_, sa, ha, hok⟩; rw [storeU64_ok_iff] at ha; subst sa; rcases (bind_ok_iff ..).mp hok with ⟨_, sb, hb, hok⟩; rw [storeU64_ok_iff] at hb; subst sb
    rcases (bind_ok_iff ..).mp hok with ⟨_, sc, hc, hok⟩; rw [storeU64_ok_iff] at hc; subst sc; rcases (bind_ok_iff ..).mp hok with ⟨_, sd, hd', hok⟩; rw [storeU64_ok_iff] at hd'; subst sd
    rcases (bind_ok_iff ..).mp hok with ⟨_, se, he, hok⟩; rw [storeU64_ok_iff] at he; subst se; rcases (bind_ok_iff ..).mp hok with ⟨_, sf1, hf1, hok⟩; rw [storeU8_ok_iff] at hf1; subst sf1
    have hok := bind_loadU64_ok hok; rcases (bind_ok_iff ..).mp hok with ⟨_, s4, hg, hok⟩; rw [storeU8_ok_iff] at hg
    have h4Eq : memEqOutside s4.mem s.mem (MemStackOr fun x => inSpan (fData + PflOff.totalMm) 8 x ∨ inSpan (fData + PflOff.totalIm) 8 x ∨
        inSpan (lp + LegOff.cachedMm) 8 x ∨ inSpan (lp + LegOff.cachedIm) 8 x ∨ inSpan (lp + LegOff.lastRefreshSlot) 8 x ∨ inSpan (lp + LegOff.bankruptMark) 1 x ∨ inSpan (lp + LegOff.postOracle) 1 x) := fun x hx => by
      rw [hg]; rw [mem_writeU8_outside _ _ x _ (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))),
          mem_writeU8_outside _ _ x _ (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))),
          mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lastRefreshSlot (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
          mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.cachedIm (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
          mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.cachedMm (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
          mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.totalIm (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
          mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.totalMm (by decide)) (fun h => hx (Or.inr (Or.inl h))),
          hAcc03 x (fun h => hx (Or.inl h))]
    have hDisj4 : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ PflOff.legStride.toNat → ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.cachedMm, size := 8 } = true →
        ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.cachedIm, size := 8 } = true → ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.lastRefreshSlot, size := 8 } = true →
        ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.bankruptMark, size := 1 } = true → ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.postOracle, size := 1 } = true →
        ∀ x, inSpan (lp + o) w x → ¬ (inSpan (fData + PflOff.totalMm) 8 x ∨ inSpan (fData + PflOff.totalIm) 8 x ∨ inSpan (lp + LegOff.cachedMm) 8 x ∨
          inSpan (lp + LegOff.cachedIm) 8 x ∨ inSpan (lp + LegOff.lastRefreshSlot) 8 x ∨ inSpan (lp + LegOff.bankruptMark) 1 x ∨ inSpan (lp + LegOff.postOracle) 1 x) := fun {o w} ho d1 d2 d3 d4 d5 x hx hr => by
      rcases hr with h | h | h | h | h | h | h
      · exact not_inSpan_of_spansDisjoint hDisjHL (hLpV.inSpan_sub ho hx) (hHdrV.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjHL (hLpV.inSpan_sub ho hx) (hHdrV.inSpan_sub (by decide) h)
      · exact spanValid_field_disj hLpV ho (by decide) d1 hx h
      · exact spanValid_field_disj hLpV ho (by decide) d2 hx h
      · exact spanValid_field_disj hLpV ho (by decide) d3 hx h
      · exact spanValid_field_disj hLpV ho (by decide) d4 hx h
      · exact spanValid_field_disj hLpV ho (by decide) d5 hx h
    have h4L := hLpV.memEqOutside_readU64 (off := LegOff.lockedMm) (by decide) h4Eq (hDisj4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have h4Mkt := hLpV.memEqOutside_readPubkey (off := LegOff.market) (by decide) h4Eq (hDisj4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have h4Pnl := hLpV.memEqOutside_readU64 (off := LegOff.posPnl) (by decide) h4Eq (hDisj4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have h4TL := hf.memEqOutside_readU64 (off := PflOff.totalLockedMm) (by decide) h4Eq fun x hx hr => by
      rcases hr with h | h | h | h | h | h | h
      · exact spanValid_field_disj hf (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hf (by decide) (by decide) (by decide) hx h
      all_goals exact not_inSpan_of_spansDisjoint hDisjHL (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by decide) hx)
    have hok := bind_loadU64_ok hok
    rcases ite_sol_cases_cond hok with ⟨hGt, hPos⟩ | ⟨_, hElse⟩
    · rcases (bind_ok_iff ..).mp hPos with ⟨_, sa, ha, k⟩; rw [storeU64_ok_iff] at ha
      rcases (bind_ok_iff ..).mp k with ⟨_, sb, hb, hc⟩; have ⟨hMb, _, hRb⟩ := subU64At_step hf (by decide) hb; have ⟨hMc, _, _⟩ := addU64At_step hf (by decide) hc
      have hM4' : memEqOutside s'.mem s4.mem (fun x => inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x ∨ inSpan (fData + PflOff.capital) 8 x) := fun x hx => by
        rw [hMc x (fun h => hx (Or.inr (Or.inr h))), hMb x (fun h => hx (Or.inr (Or.inl h))), ha, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lockedMm (by decide)) (fun h => hx (Or.inl h))]
      have hDisjTail : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ PflOff.legStride.toNat → ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.lockedMm, size := 8 } = true →
          ∀ x, inSpan (lp + o) w x → ¬ (inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x ∨ inSpan (fData + PflOff.capital) 8 x) := fun ho hdL x hx hr => by
        rcases hr with h | h | h; exact spanValid_field_disj hLpV ho (by decide) hdL hx h; all_goals exact not_inSpan_of_spansDisjoint hDisjHL (hLpV.inSpan_sub ho hx) (hHdrV.inSpan_sub (by decide) h)
      have hL' : s'.readU64 (lp + LegOff.lockedMm) = newMm := by
        have hEqA : ∀ x, inSpan (lp + LegOff.lockedMm) 8 x → s'.mem x = sa.mem x := fun x hx => by
          rw [hMc x (fun h => not_inSpan_of_spansDisjoint hDisjHL (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h)),
              hMb x (fun h => not_inSpan_of_spansDisjoint hDisjHL (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h))]
        rw [readU64_eq_of_memEqRange (hNW_L LegOff.lockedMm (by decide)) hEqA, ha]; exact SvmState.readU64_writeU64_same _ _ _
      have hTLa : sa.readU64 (fData + PflOff.totalLockedMm) = s4.readU64 (fData + PflOff.totalLockedMm) := by
        rw [ha]; exact readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx => mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lockedMm (by decide)) fun h => not_inSpan_of_spansDisjoint hDisjHL (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by decide) hx)
      have hTL' : s'.readU64 (fData + PflOff.totalLockedMm) = sb.readU64 (fData + PflOff.totalLockedMm) :=
        readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx => hMc x (spanValid_field_disj hf (by decide) (by decide) (by decide) hx)
      have hSubS := u64_sub_toNat_noWrap (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hGt)); rw [hTLa] at hRb
      exact ⟨⟨(hLpV.memEqOutside_readPubkey (by decide) (memEqOutside_weaken hM4' (fun _ => Or.inr)) (hDisjTail (by decide) (by decide))).trans h4Mkt,
          (hLpV.memEqOutside_readU64 (by decide) (memEqOutside_weaken hM4' (fun _ => Or.inr)) (hDisjTail (by decide) (by decide))).trans h4Pnl⟩,
        fun _ hL0 => absurd (hL0 ▸ h4L ▸ hGt : (0 : UInt64) > newMm) (by simp [UInt64.lt_iff_toNat_lt]),
        by have hGtN := UInt64.lt_iff_toNat_lt.mp hGt; dsimp only [newMm, lp] at hL' hTL' h4L h4TL hRb hSubS hGtN ⊢; rw [hL', hTL']; rw [h4L] at hRb hSubS hGtN; rw [hSubS, h4TL] at hRb; omega⟩
    · rcases ite_sol_cases_cond hElse with ⟨hLt, hPos2⟩ | ⟨_, hEq⟩
      · have hPos2 := bind_loadU64_ok hPos2
        rcases ite_sol_cases_cond hPos2 with ⟨_, hTop⟩ | ⟨_, hZ2⟩
        · rcases (bind_ok_iff ..).mp hTop with ⟨_, sa, ha, k⟩; rw [storeU64_ok_iff] at ha; subst sa
          rcases (bind_ok_iff ..).mp k with ⟨_, sb, hb, hc⟩; have ⟨hMb, _, hRb⟩ := addU64At_step hf (by decide) hb; rw [storeU64_ok_iff] at hc
          have hM4' : memEqOutside s'.mem s4.mem (fun x => inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x ∨ inSpan (fData + PflOff.capital) 8 x) := by
            subst s'; intro x hx; rw [mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lockedMm (by decide)) (fun h => hx (Or.inl h)), hMb x (fun h => hx (Or.inr (Or.inl h))), mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.capital (by decide)) (fun h => hx (Or.inr (Or.inr h)))]
          have hDisjTail : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ PflOff.legStride.toNat → ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.lockedMm, size := 8 } = true →
              ∀ x, inSpan (lp + o) w x → ¬ (inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x ∨ inSpan (fData + PflOff.capital) 8 x) := fun ho hdL x hx hr => by
            rcases hr with h | h | h; exact spanValid_field_disj hLpV ho (by decide) hdL hx h; all_goals exact not_inSpan_of_spansDisjoint hDisjHL (hLpV.inSpan_sub ho hx) (hHdrV.inSpan_sub (by decide) h)
          let topUp := if (newMm - s4.readU64 (lp + LegOff.lockedMm)) < s4.readU64 (fData + PflOff.capital) then (newMm - s4.readU64 (lp + LegOff.lockedMm)) else s4.readU64 (fData + PflOff.capital)
          have hTLa : (s4.writeU64 (fData + PflOff.capital) (s4.readU64 (fData + PflOff.capital) - topUp)).readU64 (fData + PflOff.totalLockedMm) = s4.readU64 (fData + PflOff.totalLockedMm) :=
            readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx => mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.capital (by decide)) (spanValid_field_disj hf (by decide) (by decide) (by decide) hx)
          have hTL' : s'.readU64 (fData + PflOff.totalLockedMm) = sb.readU64 (fData + PflOff.totalLockedMm) := by
            subst s'; exact readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx => mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lockedMm (by decide)) fun h => not_inSpan_of_spansDisjoint hDisjHL (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by decide) hx)
          have hL' : s'.readU64 (lp + LegOff.lockedMm) = s4.readU64 (lp + LegOff.lockedMm) + topUp := by subst s'; exact SvmState.readU64_writeU64_same _ _ _
          have hTopLe : topUp.toNat ≤ (newMm - s4.readU64 (lp + LegOff.lockedMm)).toNat := by
            dsimp only [topUp]; split
            · exact Nat.le_refl _
            · next hC => exact Nat.le_of_not_lt fun h => hC (UInt64.lt_iff_toNat_lt.mpr h)
          have hLtN := UInt64.lt_iff_toNat_lt.mp hLt
          have hNewLt := newMm.toNat_lt
          have hAddL := u64_add_toNat_noWrap (by dsimp only [topUp, newMm, lp] at hLtN hTopLe hNewLt ⊢; rw [u64_sub_toNat_noWrap (Nat.le_of_lt hLtN)] at hTopLe; omega : (s4.readU64 (lp + LegOff.lockedMm)).toNat + topUp.toNat < 2 ^ 64)
          rw [hTLa] at hRb
          exact ⟨⟨(hLpV.memEqOutside_readPubkey (by decide) (memEqOutside_weaken hM4' (fun _ => Or.inr)) (hDisjTail (by decide) (by decide))).trans h4Mkt,
              (hLpV.memEqOutside_readU64 (by decide) (memEqOutside_weaken hM4' (fun _ => Or.inr)) (hDisjTail (by decide) (by decide))).trans h4Pnl⟩,
            fun hFl _ => False.elim (Nat.not_lt_zero _ (by have hZ := hNewMm0 hFl; dsimp only [newMm] at hZ; have h1 := UInt64.lt_iff_toNat_lt.mp hLt; rw [hZ] at h1; exact h1)),
            by dsimp only [topUp, newMm, lp] at hL' hAddL hTL' hRb h4L h4TL ⊢; rw [hL', hAddL, hTL', hRb, h4L, h4TL]; omega⟩
        · rw [pure_ok_iff] at hZ2; rcases hZ2 with ⟨_, rfl⟩; exact ⟨⟨h4Mkt, h4Pnl⟩, fun _ hL0 => by rw [h4L, hL0], by rw [h4L, h4TL]⟩
      · rw [pure_ok_iff] at hEq; rcases hEq with ⟨_, rfl⟩; exact ⟨⟨h4Mkt, h4Pnl⟩, fun _ hL0 => by rw [h4L, hL0], by rw [h4L, h4TL]⟩
  refine sms_of_oneSlot_keepId mktK mid hIdx hZ
    ⟨by rw [hM (by decide), hD (by decide)], by rw [hM (by decide), hD (by decide)], by rw [hM (by decide), hD (by decide)], by rw [hM (by decide), hD (by decide)],
     by unfold svmPflTotalCap; simp only [sumListMap]; rw [hD (by decide), hSpec.2.2]; exact Nat.le_refl _⟩
    hOth (by dsimp only [lp] at hW; rw [hId.1, hW.1.1, hW.1.2, hM (by decide)]; exact Nat.le_refl _) (by dsimp only [lp] at hW; omega)
    ⟨hId.1, hId.2.2.1, hW.1.1⟩ (fun h0 => let zs := hZ slotIdx.toNat hIdx (by rwa [UInt64.ofNat_toNat]); by rw [UInt64.ofNat_toNat] at zs; exact ⟨hId.2.1 ▸ zs.1, hId.2.2.2.1 ▸ zs.2.1, hW.1.2 ▸ zs.2.2.1, hW.2.1 zs.1 zs.2.2.2⟩)
    fun hA hNe => absurd (hSlot hA).1 hNe

end Percolator.Verify.WindDownReachabilityInternal
namespace Percolator.Verify.WindDownReachability
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachabilityInternal

private theorem zeroMove_pres {dData mData mFrom dFrom mTo dTo : Ptr} {pPtrs : List Ptr} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hP : ∀ f ∈ pPtrs, PflPtrValid f ∧ spansDisjoint dData DexOff.size f PflOff.size ∧ spansDisjoint mData MktOff.size f PflOff.size)
    (hmF : mFrom.toNat + 8 ≤ MktOff.size.toNat) (hdF : dFrom.toNat + 8 ≤ DexOff.size.toNat)
    (hmT : mTo.toNat + 8 ≤ MktOff.size.toNat) (hdT : dTo.toNat + 8 ≤ DexOff.size.toNat)
    (hDisjM : ({ off := mFrom, size := 8 } : FieldSpan).disjoint { off := mTo, size := 8 } = true)
    (hDisjM2 : ({ off := mTo, size := 8 } : FieldSpan).disjoint { off := mFrom, size := 8 } = true)
    (hDisjD : ({ off := dFrom, size := 8 } : FieldSpan).disjoint { off := dTo, size := 8 } = true)
    (hDisjD2 : ({ off := dTo, size := 8 } : FieldSpan).disjoint { off := dFrom, size := 8 } = true)
    (hKind : (mFrom = MktOff.realizedPool ∧ dFrom = DexOff.totalResidual ∧ mTo = MktOff.insurance ∧ dTo = DexOff.totalInsurance) ∨
             (mFrom = MktOff.realizedPool ∧ dFrom = DexOff.totalResidual ∧ mTo = MktOff.rewardAccrued ∧ dTo = DexOff.totalRewards) ∨
             (mFrom = MktOff.insurance ∧ dFrom = DexOff.totalInsurance ∧ mTo = MktOff.rewardAccrued ∧ dTo = DexOff.totalRewards) ∨
             (mFrom = MktOff.buffer ∧ dFrom = DexOff.totalBuffer ∧ mTo = MktOff.rewardAccrued ∧ dTo = DexOff.totalRewards) ∨
             (mFrom = MktOff.buffer ∧ dFrom = DexOff.totalBuffer ∧ mTo = MktOff.insurance ∧ dTo = DexOff.totalInsurance))
    (hok : (storeU64 mData mFrom 0 >>= fun _ => Program.subU64At dData dFrom (s.readU64 (mData + mFrom)) >>= fun _ =>
            Program.addU64At mData mTo (s.readU64 (mData + mFrom)) >>= fun _ => Program.addU64At dData dTo (s.readU64 (mData + mFrom))) s = .ok () s') :
    SvmKernelPres dData mData pPtrs s s' := by
  let v := s.readU64 (mData + mFrom)
  rcases (bind_ok_iff ..).mp hok with ⟨_, s1, h1, k⟩; rw [storeU64_ok_iff] at h1
  rcases (bind_ok_iff ..).mp k with ⟨_, s2, h2, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, s3, h3, h4⟩
  have ⟨hM2, _, hR2⟩ := subU64At_step hd hdF h2; have ⟨hM3, _, hR3⟩ := addU64At_step hm hmT h3; have ⟨hM4, _, hR4⟩ := addU64At_step hd hdT h4
  have hM : memEqOutside s'.mem s.mem (MemStackOr fun x => inSpan (mData + mFrom) 8 x ∨ inSpan (dData + dFrom) 8 x ∨ inSpan (mData + mTo) 8 x ∨ inSpan (dData + dTo) 8 x) := fun x hx => by
    rw [hM4 x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr h))))), hM3 x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
        hM2 x (fun h => hx (Or.inr (Or.inr (Or.inl h)))), h1, mem_writeU64_outside_span _ _ x _ (hm.off_noWrap hmF (by decide)).2.1 (fun h => hx (Or.inr (Or.inl h)))]
  have dEq := fun {o} (ho : o.toNat + 8 ≤ DexOff.size.toNat) (df1 : ({ off := o, size := 8 } : FieldSpan).disjoint { off := dFrom, size := 8 } = true) (df2 : ({ off := o, size := 8 } : FieldSpan).disjoint { off := dTo, size := 8 } = true) =>
    hd.memEqOutside_readU64 (off := o) ho hM fun x hx hr => by rcases hr with h | h | h | h; exact spanValid_disj_other_acct hd hm ho hmF hDM hx h; exact spanValid_field_disj hd ho hdF df1 hx h; exact spanValid_disj_other_acct hd hm ho hmT hDM hx h; exact spanValid_field_disj hd ho hdT df2 hx h
  have mEq := fun {o} (ho : o.toNat + 8 ≤ MktOff.size.toNat) (mf1 : ({ off := o, size := 8 } : FieldSpan).disjoint { off := mFrom, size := 8 } = true) (mf2 : ({ off := o, size := 8 } : FieldSpan).disjoint { off := mTo, size := 8 } = true) =>
    hm.memEqOutside_readU64 (off := o) ho hM fun x hx hr => by rcases hr with h | h | h | h; exact spanValid_field_disj hm ho hmF mf1 hx h; exact spanValid_disj_other_acct hm hd ho hdF hDM.symm hx h; exact spanValid_field_disj hm ho hmT mf2 hx h; exact spanValid_disj_other_acct hm hd ho hdT hDM.symm hx h
  have hM1F : s1.readU64 (mData + mFrom) = 0 := by rw [h1]; exact SvmState.readU64_writeU64_same _ _ _
  have hMF' : s'.readU64 (mData + mFrom) = 0 := (hm.memEqOutside_readU64 (off := mFrom) hmF
    (memEqOutside_weaken (fun x hx => by rw [hM4 x (fun h => hx (Or.inr (Or.inr h))), hM3 x (fun h => hx (Or.inr (Or.inl h))), hM2 x (fun h => hx (Or.inl h))]) (fun _ => Or.inr))
    (fun x hx (hr : inSpan (dData + dFrom) 8 x ∨ inSpan (mData + mTo) 8 x ∨ inSpan (dData + dTo) 8 x) =>
      hr.elim (spanValid_disj_other_acct hm hd hmF hdF hDM.symm hx) fun h => h.elim (spanValid_field_disj hm hmF hmT hDisjM hx) (spanValid_disj_other_acct hm hd hmF hdT hDM.symm hx))).trans hM1F
  have hDF1 : s1.readU64 (dData + dFrom) = s.readU64 (dData + dFrom) := by
    rw [h1]; exact readU64_eq_of_memEqRange (hd.off_noWrap hdF (by decide)).2.1 fun x hx => mem_writeU64_outside_span _ _ x _ (hm.off_noWrap hmF (by decide)).2.1 (spanValid_disj_other_acct hm hd hmF hdF hDM.symm · hx)
  have hDF' : s'.readU64 (dData + dFrom) = s2.readU64 (dData + dFrom) := hd.memEqOutside_readU64 (off := dFrom) hdF
    (memEqOutside_weaken (fun x hx => by rw [hM4 x (fun h => hx (Or.inr h)), hM3 x (fun h => hx (Or.inl h))]) (fun _ => Or.inr))
    fun x hx (hr : inSpan (mData + mTo) 8 x ∨ inSpan (dData + dTo) 8 x) => hr.elim (spanValid_disj_other_acct hd hm hdF hmT hDM hx) (spanValid_field_disj hd hdF hdT hDisjD hx)
  have hMT2 : s2.readU64 (mData + mTo) = s.readU64 (mData + mTo) := hm.memEqOutside_readU64 (off := mTo) hmT
    (memEqOutside_weaken (fun x hx => by rw [hM2 x (fun h => hx (Or.inr h)), h1, mem_writeU64_outside_span _ _ x _ (hm.off_noWrap hmF (by decide)).2.1 (fun h => hx (Or.inl h))]) (fun _ => Or.inr))
    fun x hx (hr : inSpan (mData + mFrom) 8 x ∨ inSpan (dData + dFrom) 8 x) => hr.elim (spanValid_field_disj hm hmT hmF hDisjM2 hx) (spanValid_disj_other_acct hm hd hmT hdF hDM.symm hx)
  have hMT' : s'.readU64 (mData + mTo) = s3.readU64 (mData + mTo) := hm.memEqOutside_readU64 (off := mTo) hmT (memEqOutside_weaken hM4 (fun _ => Or.inr)) fun _ => spanValid_disj_other_acct hm hd hmT hdT hDM.symm
  have hDT3 : s3.readU64 (dData + dTo) = s.readU64 (dData + dTo) := hd.memEqOutside_readU64 (off := dTo) hdT
    (memEqOutside_weaken (fun x hx => by rw [hM3 x (fun h => hx (Or.inr (Or.inr h))), hM2 x (fun h => hx (Or.inr (Or.inl h))), h1, mem_writeU64_outside_span _ _ x _ (hm.off_noWrap hmF (by decide)).2.1 (fun h => hx (Or.inl h))]) (fun _ => Or.inr))
    fun x hx (hr : inSpan (mData + mFrom) 8 x ∨ inSpan (dData + dFrom) 8 x ∨ inSpan (mData + mTo) 8 x) => hr.elim (spanValid_disj_other_acct hd hm hdT hmF hDM hx) (fun h => h.elim (spanValid_field_disj hd hdT hdF hDisjD2 hx) (spanValid_disj_other_acct hd hm hdT hmT hDM hx))
  have hEqFrom : (s'.readU64 (mData + mFrom)).toNat + (s.readU64 (dData + dFrom)).toNat = (s.readU64 (mData + mFrom)).toNat + (s'.readU64 (dData + dFrom)).toNat := by
    rw [hMF', hDF', UInt64.toNat_zero]; rw [hDF1] at hR2; omega
  have hEqTo : (s'.readU64 (mData + mTo)).toNat + (s.readU64 (dData + dTo)).toNat = (s.readU64 (mData + mTo)).toNat + (s'.readU64 (dData + dTo)).toNat := by
    rw [hMT', hR3, hMT2, hR4, hDT3]; omega
  have hP' : ∀ f ∈ pPtrs, PflPtrValid f ∧ ∀ x, inSpan f PflOff.size x → ¬ (inSpan (mData + mFrom) 8 x ∨ inSpan (dData + dFrom) 8 x ∨ inSpan (mData + mTo) 8 x ∨ inSpan (dData + dTo) 8 x) := fun f hf =>
    ⟨(hP f hf).1, fun x hx hr => by rcases hr with h | h | h | h; exact not_inSpan_of_spansDisjoint (hP f hf).2.2 hx (hm.inSpan_sub hmF h); exact not_inSpan_of_spansDisjoint (hP f hf).2.1 hx (hd.inSpan_sub hdF h); exact not_inSpan_of_spansDisjoint (hP f hf).2.2 hx (hm.inSpan_sub hmT h); exact not_inSpan_of_spansDisjoint (hP f hf).2.1 hx (hd.inSpan_sub hdT h)⟩
  have hCap := sumListMap_congr _ _ pPtrs fun f hf => (otherPfl_pres_of_mem default (hP' f hf).1 hM (hP' f hf).2).1
  refine ⟨⟨?_, ?_, ?_, ?_, by rw [hCap, dEq (by decide) (by rcases hKind with ⟨_,_,_,_⟩|⟨_,_,_,_⟩|⟨_,_,_,_⟩|⟨_,_,_,_⟩|⟨_,_,_,_⟩ <;> simp_all <;> decide) (by rcases hKind with ⟨_,_,_,_⟩|⟨_,_,_,_⟩|⟨_,_,_,_⟩|⟨_,_,_,_⟩|⟨_,_,_,_⟩ <;> simp_all <;> decide)]; exact Nat.le_refl _⟩,
    mEq (by decide) (by rcases hKind with ⟨_,_,_,_⟩|⟨_,_,_,_⟩|⟨_,_,_,_⟩|⟨_,_,_,_⟩|⟨_,_,_,_⟩ <;> simp_all <;> decide) (by rcases hKind with ⟨_,_,_,_⟩|⟨_,_,_,_⟩|⟨_,_,_,_⟩|⟨_,_,_,_⟩|⟨_,_,_,_⟩ <;> simp_all <;> decide),
    fun f hf => congrArg UInt64.toNat ((hP' f hf).1.memEqOutside_readU64 (by decide) hM fun x hx => (hP' f hf).2 x ((hP' f hf).1.inSpan_sub (by decide) hx)),
    fun f hf j hj => legSlot_eq_of_mem (hP' f hf).1 hj hM fun x hx => (hP' f hf).2 x (legPtrAt_inSpan_pfl (hP' f hf).1 (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj) hx)⟩ <;>
    rcases hKind with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    first | exact hEqFrom | exact hEqTo | rw [mEq (by decide) (by decide) (by decide), dEq (by decide) (by decide) (by decide)]

end Percolator.Verify.WindDownReachability
namespace Percolator.Verify.WindDownReachabilityInternal
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachability

theorem sweepResolvedDust_pres {dData mData : Ptr} {pPtrs : List Ptr} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hP : ∀ f ∈ pPtrs, PflPtrValid f ∧ spansDisjoint dData DexOff.size f PflOff.size ∧ spansDisjoint mData MktOff.size f PflOff.size)
    (hok : Program.sweepResolvedDust dData mData s = .ok () s') : SvmKernelPres dData mData pPtrs s s' := by
  have hP1 : ∀ f ∈ pPtrs, PflPtrValid f ∧ spansDisjoint mData MktOff.size f PflOff.size := fun f hf => ⟨(hP f hf).1, (hP f hf).2.2⟩
  unfold Program.sweepResolvedDust at hok; have hok := bind_loadU64_ok hok
  by_cases hP0 : s.readU64 (mData + MktOff.totalPosPnl) = 0
  · simp only [hP0, beq_self_eq_true, ↓reduceIte] at hok
    rcases bind_pureM_ok (pureM_prog_pubkeyIsZero _) hok with ⟨zI, _, hok⟩
    rcases bind_pureM_ok (pureM_prog_pubkeyIsZero _) hok with ⟨zR, _, hok⟩
    have hok := bind_loadU64_ok hok
    let hasInsAuth := !zI; let hasRewRec := !zR
    have hBufT : ∀ (bI bR : Bool) (s3 : SvmState),
        (do
          let hasBufAuth := !(← Program.pubkeyIsZero (mData + MktOff.bufferAuth))
          if !hasBufAuth then
            let orphanBuf ← loadU64 mData MktOff.buffer
            if orphanBuf > 0 then
              if bR then
                storeU64 mData MktOff.buffer 0
                Program.subU64At dData DexOff.totalBuffer orphanBuf
                Program.addU64At mData MktOff.rewardAccrued orphanBuf
                Program.addU64At dData DexOff.totalRewards orphanBuf
              else if bI then
                storeU64 mData MktOff.buffer 0
                Program.subU64At dData DexOff.totalBuffer orphanBuf
                Program.addU64At mData MktOff.insurance orphanBuf
                Program.addU64At dData DexOff.totalInsurance orphanBuf) s3 = .ok () s' → SvmKernelPres dData mData pPtrs s3 s' := fun bI bR s3 hB => by
      rcases bind_pureM_ok (pureM_prog_pubkeyIsZero _) hB with ⟨zB, _, hB⟩
      by_cases hNB : (!(!zB)) = true <;> simp only [hNB, Bool.false_eq_true, ↓reduceIte] at hB
      · have hB := bind_loadU64_ok hB
        by_cases hOP : (s3.readU64 (mData + MktOff.buffer) > 0) <;> simp only [hOP, ↓reduceIte] at hB
        · by_cases hR : bR = true <;> simp only [hR, Bool.false_eq_true, ↓reduceIte] at hB
          · exact zeroMove_pres hd hm hDM hP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))) hB
          · by_cases hI : bI = true <;> simp only [hI, Bool.false_eq_true, ↓reduceIte] at hB
            · exact zeroMove_pres hd hm hDM hP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))) hB
            · rw [pure_ok_iff] at hB; rw [hB.2]; exact skp_refl _ _ _ _
        · rw [pure_ok_iff] at hB; rw [hB.2]; exact skp_refl _ _ _ _
      · rw [pure_ok_iff] at hB; rw [hB.2]; exact skp_refl _ _ _ _
    have hResArm : ∀ (s1 : SvmState),
        (do
          if (← loadU8 mData MktOff.status) == STATUS_RESOLVED then
            storeU64 mData MktOff.insFronted 0
            if !hasInsAuth && hasRewRec then
              let orphanIns ← loadU64 mData MktOff.insurance
              if orphanIns > 0 then
                storeU64 mData MktOff.insurance 0
                Program.subU64At dData DexOff.totalInsurance orphanIns
                Program.addU64At mData MktOff.rewardAccrued orphanIns
                Program.addU64At dData DexOff.totalRewards orphanIns
            let hasBufAuth := !(← Program.pubkeyIsZero (mData + MktOff.bufferAuth))
            if !hasBufAuth then
              let orphanBuf ← loadU64 mData MktOff.buffer
              if orphanBuf > 0 then
                if hasRewRec then
                  storeU64 mData MktOff.buffer 0
                  Program.subU64At dData DexOff.totalBuffer orphanBuf
                  Program.addU64At mData MktOff.rewardAccrued orphanBuf
                  Program.addU64At dData DexOff.totalRewards orphanBuf
                else if hasInsAuth then
                  storeU64 mData MktOff.buffer 0
                  Program.subU64At dData DexOff.totalBuffer orphanBuf
                  Program.addU64At mData MktOff.insurance orphanBuf
                  Program.addU64At dData DexOff.totalInsurance orphanBuf) s1 = .ok () s' → SvmKernelPres dData mData pPtrs s1 s' := fun s1 hT => by
      have hT := bind_loadU8_ok hT
      by_cases hRes : (s1.readU8 (mData + MktOff.status) == STATUS_RESOLVED) = true <;> simp only [hRes, Bool.false_eq_true, ↓reduceIte] at hT
      · rcases (bind_ok_iff ..).mp hT with ⟨_, s2, h2, hT⟩; rw [storeU64_ok_iff] at h2
        have hK2 := nonBucket_mkt_pres (s := s1) (s' := s2) (o := MktOff.insFronted) hd hm hDM hP1 (by rw [h2]; exact fun x hx => mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by decide) (by decide)).2.1 fun h => hx (Or.inr h)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        by_cases hIR : ((!hasInsAuth) && hasRewRec) = true <;> simp only [hIR, Bool.false_eq_true, ↓reduceIte] at hT
        · have hT := bind_loadU64_ok hT
          by_cases hOP : (s2.readU64 (mData + MktOff.insurance) > 0) <;> simp only [hOP, ↓reduceIte] at hT
          · rcases (bind_ok_iff ..).mp hT with ⟨_, s2a, h2a, hT⟩; rcases (bind_ok_iff ..).mp hT with ⟨_, s2b, h2b, hT⟩
            rcases (bind_ok_iff ..).mp hT with ⟨_, s2c, h2c, hT⟩; rcases (bind_ok_iff ..).mp hT with ⟨_, s3, h2d, hT⟩
            exact skp_trans (skp_trans hK2 (zeroMove_pres hd hm hDM hP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
              (by simp only [bind_ok_iff]; exact ⟨(), s2a, h2a, (), s2b, h2b, (), s2c, h2c, h2d⟩))) (hBufT hasInsAuth hasRewRec s3 hT)
          · exact skp_trans hK2 (hBufT hasInsAuth hasRewRec s2 hT)
        · exact skp_trans hK2 (hBufT hasInsAuth hasRewRec s2 hT)
      · rw [pure_ok_iff] at hT; rw [hT.2]; exact skp_refl _ _ _ _
    by_cases hDust : (s.readU64 (mData + MktOff.realizedPool) > 0)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hDust)] at hok
      rcases (bind_ok_iff ..).mp hok with ⟨_, sa, ha, hok⟩; rcases (bind_ok_iff ..).mp hok with ⟨_, sb, hb, hok⟩
      have hDoArm : ∀ (mTo dTo : Ptr), (mTo = MktOff.insurance ∧ dTo = DexOff.totalInsurance) ∨ (mTo = MktOff.rewardAccrued ∧ dTo = DexOff.totalRewards) →
          (hmT : mTo.toNat + 8 ≤ MktOff.size.toNat) → (hdT : dTo.toNat + 8 ≤ DexOff.size.toNat) →
          ({ off := MktOff.realizedPool, size := 8 } : FieldSpan).disjoint { off := mTo, size := 8 } = true →
          ({ off := mTo, size := 8 } : FieldSpan).disjoint { off := MktOff.realizedPool, size := 8 } = true →
          ({ off := DexOff.totalResidual, size := 8 } : FieldSpan).disjoint { off := dTo, size := 8 } = true →
          ({ off := dTo, size := 8 } : FieldSpan).disjoint { off := DexOff.totalResidual, size := 8 } = true →
          ∀ (sc s1 : SvmState), Program.addU64At mData mTo (s.readU64 (mData + MktOff.realizedPool)) sb = .ok () sc →
            Program.addU64At dData dTo (s.readU64 (mData + MktOff.realizedPool)) sc = .ok () s1 →
            (do if (← loadU8 mData MktOff.status) == STATUS_RESOLVED then
                  storeU64 mData MktOff.insFronted 0
                  if !hasInsAuth && hasRewRec then
                    let orphanIns ← loadU64 mData MktOff.insurance
                    if orphanIns > 0 then
                      storeU64 mData MktOff.insurance 0; Program.subU64At dData DexOff.totalInsurance orphanIns
                      Program.addU64At mData MktOff.rewardAccrued orphanIns; Program.addU64At dData DexOff.totalRewards orphanIns
                  let hasBufAuth := !(← Program.pubkeyIsZero (mData + MktOff.bufferAuth))
                  if !hasBufAuth then
                    let orphanBuf ← loadU64 mData MktOff.buffer
                    if orphanBuf > 0 then
                      if hasRewRec then
                        storeU64 mData MktOff.buffer 0; Program.subU64At dData DexOff.totalBuffer orphanBuf
                        Program.addU64At mData MktOff.rewardAccrued orphanBuf; Program.addU64At dData DexOff.totalRewards orphanBuf
                      else if hasInsAuth then
                        storeU64 mData MktOff.buffer 0; Program.subU64At dData DexOff.totalBuffer orphanBuf
                        Program.addU64At mData MktOff.insurance orphanBuf; Program.addU64At dData DexOff.totalInsurance orphanBuf) s1 = .ok () s' →
            SvmKernelPres dData mData pPtrs s s' := fun mTo dTo hK hmT hdT dM1 dM2 dD1 dD2 sc s1 hc hd1 hT =>
        skp_trans (zeroMove_pres hd hm hDM hP (by decide) (by decide) hmT hdT dM1 dM2 dD1 dD2 (hK.elim (fun h => Or.inl ⟨rfl, rfl, h⟩) (fun h => Or.inr (Or.inl ⟨rfl, rfl, h⟩)))
          (by simp only [bind_ok_iff]; exact ⟨(), sa, ha, (), sb, hb, (), sc, hc, hd1⟩)) (hResArm s1 hT)
      rcases ite_sol_cases hok with hI | hNoI
      · rcases (bind_ok_iff ..).mp hI with ⟨_, sc, hc, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, s1, hd1, hT⟩
        exact hDoArm _ _ (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) sc s1 hc hd1 hT
      · rcases ite_sol_cases hNoI with hR | hNoR
        · rcases (bind_ok_iff ..).mp hR with ⟨_, sc, hc, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, s1, hd1, hT⟩
          exact hDoArm _ _ (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) sc s1 hc hd1 hT
        · rcases (bind_ok_iff ..).mp hNoR with ⟨_, sc, hc, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, s1, hd1, hT⟩
          exact hDoArm _ _ (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) sc s1 hc hd1 hT
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hDust)] at hok; exact hResArm s hok
  · have hP0F : (s.readU64 (mData + MktOff.totalPosPnl) == 0) = false := beq_eq_false_iff_ne.mpr hP0
    simp only [hP0F, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hok; rw [hok.2]; exact skp_refl _ _ _ _

end Percolator.Verify.WindDownReachabilityInternal
namespace Percolator.Verify.WindDownReachability
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachabilityInternal

private theorem findLegLoop_ge8_no_mid (fData mid idx r : Ptr) (s s' : SvmState)
    (hok : Program.findLegLoop fData mid idx s = .ok r s') (hGe : ¬ r.toNat < 8) :
    ∀ j < 8, idx.toNat ≤ j → s.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.active) ≠ 0 →
      s.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.marketId) ≠ mid := by
  have hAux : ∀ (n : Nat) (i : UInt64), (MAX_LEGS - i).toNat = n →
      Program.findLegLoop fData mid i s = .ok r s' → ∀ j < 8, i.toNat ≤ j →
      s.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.active) ≠ 0 →
      s.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.marketId) ≠ mid := by
    intro n; induction n with
    | zero =>
      intro i hn h j hj hij
      unfold Program.findLegLoop at h; split at h
      · next hge => have := UInt64.le_iff_toNat_le.mp hge; have : MAX_LEGS.toNat = 8 := rfl; omega
      · next hge => have hlt : i.toNat < 8 := Nat.lt_of_not_ge fun hc => hge (UInt64.le_iff_toNat_le.mpr hc); have hmax : MAX_LEGS.toNat = 8 := rfl; rw [u64_sub_toNat_noWrap (by omega), hmax] at hn; omega
    | succ k ih =>
      intro i hn h j hj hij hAct hMid
      unfold Program.findLegLoop at h; split at h
      · next hge => have := UInt64.le_iff_toNat_le.mp hge; have : MAX_LEGS.toNat = 8 := rfl; omega
      · next hge =>
        have hlt : i.toNat < 8 := Nat.lt_of_not_ge fun hc => hge (UInt64.le_iff_toNat_le.mpr hc)
        have h1 : (1 : UInt64).toNat = 1 := rfl; have hmax : MAX_LEGS.toNat = 8 := rfl
        have hNext : (MAX_LEGS - (i + 1)).toNat = k := by
          have ha : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (by omega)
          rw [u64_sub_toNat_noWrap (by rw [ha]; omega), ha]; rw [u64_sub_toNat_noWrap (by omega)] at hn; omega
        have h := bind_loadU8_ok h
        by_cases hAi : (s.readU8 (Program.legPtrAt fData i + LegOff.active) != 0) = true
        · simp only [hAi, ↓reduceIte] at h; have h := bind_loadU64_ok h
          by_cases hMi : (s.readU64 (Program.legPtrAt fData i + LegOff.marketId) == mid) = true
          · simp only [hMi, ↓reduceIte, pure_ok_iff] at h; rcases h with ⟨rfl, _⟩; exact absurd hlt hGe
          · simp only [hMi, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hji : j = i.toNat; subst hji; rw [UInt64.ofNat_toNat] at hMid; exact (beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hMi)) hMid
            exact ih (i + 1) hNext h j hj (by rw [u64_add_toNat_noWrap (by omega), h1]; omega) hAct hMid
        · simp only [hAi, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hji : j = i.toNat; subst hji; rw [UInt64.ofNat_toNat] at hAct; exact hAct (by simpa using hAi)
          exact ih (i + 1) hNext h j hj (by rw [u64_add_toNat_noWrap (by omega), h1]; omega) hAct hMid
  exact hAux (MAX_LEGS - idx).toNat idx rfl hok

end Percolator.Verify.WindDownReachability
namespace Percolator.Verify.WindDownReachabilityInternal
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachability

theorem findOrAllocLegSlot_step {dData mData fData mktKeyPtr slotIdx : Ptr} (mktK : Pubkey) (mid : Ptr) {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size) (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hMkPtr : readPubkey s mktKeyPtr = mktK) (hMkNW : mktKeyPtr.toNat + 32 ≤ 2 ^ 64)
    (hMkDisj : spansDisjoint fData PflOff.size mktKeyPtr 32) (hZ : SvmPflSlotsZeroClean fData s)
    (hok : Program.findOrAllocLegSlot fData mktKeyPtr mid s = .ok slotIdx s') :
    slotIdx.toNat < 8 ∧ SvmMktStep dData mData mktK mid [fData] s s' ∧
    s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0 ∧
    s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.marketId) = mid ∧
    readPubkey s' (Program.legPtrAt fData slotIdx + LegOff.market) = mktK := by
  unfold Program.findOrAllocLegSlot at hok
  rcases (bind_ok_iff ..).mp hok with ⟨ex, s0, hFnd, hok⟩
  have rfl' := findLegLoop_pure fData mid 0 s ex s0 hFnd; subst s0
  by_cases hEx : ex.toNat < 8
  · have hExB : ex < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr hEx
    simp only [hExB, ↓reduceIte] at hok
    rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hok with ⟨_, hReq, hRet⟩
    rw [pure_ok_iff] at hRet; rcases hRet with ⟨rfl, hSEq⟩; subst hSEq
    have ⟨_, hAct, hMid⟩ := findLegLoop_found fData mid 0 slotIdx s' s' hFnd hEx
    have hK := (prog_requireKeyEq_ok_iff ..).mp hReq
    exact ⟨hEx, SvmMktStep.refl _ _ _ _ _ _ fun _ h => by cases List.mem_singleton.mp h; exact hZ, hAct, hMid, hK.1.symm.trans hMkPtr⟩
  · have hExF : ¬ (ex < MAX_LEGS) := fun h => hEx (UInt64.lt_iff_toNat_lt.mp h)
    simp only [hExF, ↓reduceIte] at hok
    rcases (bind_ok_iff ..).mp hok with ⟨emp, s0', hEmp, hok⟩
    have rfl'' := findEmptySlotLoop_pure fData 0 s emp s0' hEmp; subst s0'
    have ⟨hReq, hok⟩ := bind_require_ok hok; have hEmpLt : emp.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hReq)
    have ⟨_, hEmptyAct⟩ := findEmptySlotLoop_found fData 0 emp s s hEmp hEmpLt
    have hNoMid := findLegLoop_ge8_no_mid fData mid 0 ex s s hFnd hEx
    let lp := Program.legPtrAt fData emp; have hLpV := legPtrAt_spanValid hf hEmpLt; have hDisjHL := legPtrAt_disj_hdr hf hEmpLt; have hHdrV := hdrValid_of_pfl hf
    have hNW := fun {o : UInt64} {w : Nat} (ho : o.toNat + w ≤ PflOff.legStride.toNat) (hw : 0 < w) => (hLpV.off_noWrap (off := o) (w := w) ho hw).2.1
    rcases (bind_ok_iff ..).mp hok with ⟨_, s1, h1, hok⟩; rw [storeU8_ok_iff] at h1
    rcases (bind_ok_iff ..).mp hok with ⟨_, s2, h2, hok⟩; rw [storeU8_ok_iff] at h2
    rcases (bind_ok_iff ..).mp hok with ⟨_, s3, h3, hok⟩; rw [storeU64_ok_iff] at h3
    rcases (bind_ok_iff ..).mp hok with ⟨_, s4, h4, hok⟩
    have hDisjLM : spansDisjoint (lp + LegOff.market) 32 mktKeyPtr 32 := by
      have hMSub := (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).1
      have hLSub := legPtrAt_toNat hf hEmpLt
      have : PflOff.size.toNat = 976 := rfl; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.headerSize.toNat = 144 := rfl
      have : LegOff.market.toNat = 16 := rfl; have : (32 : UInt64).toNat = 32 := rfl
      unfold spansDisjoint at hMkDisj ⊢; dsimp only [lp] at hMSub ⊢; rcases hMkDisj with h | h; left; omega; right; omega
    have h4Eq : s4 = writePubkey s3 (lp + LegOff.market) (readPubkey s3 mktKeyPtr) := (pubkeyCopy_ok_iff _ _ s3 s4 hDisjLM (hNW (by decide) (by decide)) hMkNW).mp h4
    rcases (bind_ok_iff ..).mp hok with ⟨_, s5, h5, hok⟩; rw [storeU64_ok_iff] at h5
    rcases (bind_ok_iff ..).mp hok with ⟨_, s6, h6, hok⟩; rw [storeU64_ok_iff] at h6
    rcases (bind_ok_iff ..).mp hok with ⟨_, s7, h7, hok⟩; rw [storeU64_ok_iff] at h7
    rcases (bind_ok_iff ..).mp hok with ⟨_, s8, h8, hok⟩; rw [storeU64_ok_iff] at h8
    rcases (bind_ok_iff ..).mp hok with ⟨_, s9, h9, hok⟩; rw [storeU64_ok_iff] at h9
    rcases (bind_ok_iff ..).mp hok with ⟨_, s10, h10, hok⟩; rw [storeU64_ok_iff] at h10
    rcases (bind_ok_iff ..).mp hok with ⟨_, s11, h11, hRet⟩; rw [storeU64_ok_iff] at h11
    rw [pure_ok_iff] at hRet; rcases hRet with ⟨rfl, rfl⟩
    have h4Mem := WritesWithin.pubkeyCopy (lp + LegOff.market) mktKeyPtr (hNW (by decide) (by decide)) _ () s4 h4
    have hM03 : memEqOutside s3.mem s.mem (inSpan lp PflOff.legStride) := fun x hx => by
      rw [h3, mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)) (fun h => hx (hLpV.inSpan_sub (by decide) h)),
          h2, mem_writeU8_outside _ _ x _ (fun h => hx (hLpV.inSpan_sub (w := 1) (by decide) h)),
          h1, mem_writeU8_outside _ _ x _ (fun h => hx (hLpV.inSpan_sub (w := 1) (by decide) h))]
    have hMem : memEqOutside s'.mem s.mem (MemStackOr (inSpan lp PflOff.legStride)) := fun x hx => by
      rw [h11, mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)) (fun h => hx (Or.inr (hLpV.inSpan_sub (by decide) h))),
          h10, mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)) (fun h => hx (Or.inr (hLpV.inSpan_sub (by decide) h))),
          h9, mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)) (fun h => hx (Or.inr (hLpV.inSpan_sub (by decide) h))),
          h8, mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)) (fun h => hx (Or.inr (hLpV.inSpan_sub (by decide) h))),
          h7, mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)) (fun h => hx (Or.inr (hLpV.inSpan_sub (by decide) h))),
          h6, mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)) (fun h => hx (Or.inr (hLpV.inSpan_sub (by decide) h))),
          h5, mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)) (fun h => hx (Or.inr (hLpV.inSpan_sub (by decide) h))),
          h4Mem x (fun h => hx (Or.inr (hLpV.inSpan_sub (by decide) h))), hM03 x (fun h => hx (Or.inr h))]
    have dEq := fun {o} ho => memEqOutside_readU64_disj_span (off := o) hd ho hMem (fun _ h => legPtrAt_inSpan_pfl hf hEmpLt h) hDF.symm
    have mEq := fun {o} ho => memEqOutside_readU64_disj_span (off := o) hm ho hMem (fun _ h => legPtrAt_inSpan_pfl hf hEmpLt h) hMF.symm
    have hOth : ∀ j < 8, j ≠ slotIdx.toNat → LegCoreEq (Program.legPtrAt fData (UInt64.ofNat j)) s s' := fun j hj hne =>
      legSlot_eq_of_mem hf hj hMem fun x hx hr =>
        not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hf (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj) hEmpLt (fun e => hne (by rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]))).symm hx hr
    have hFc : s'.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) ∧ s'.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) :=
      ⟨hf.memEqOutside_readU64 (by decide) hMem fun _ hx hr => not_inSpan_of_spansDisjoint hDisjHL hr (hHdrV.inSpan_sub (by decide) hx),
       hf.memEqOutside_readU64 (by decide) hMem fun _ hx hr => not_inSpan_of_spansDisjoint hDisjHL hr (hHdrV.inSpan_sub (by decide) hx)⟩
    have hR8 : ∀ {o} (ho : o.toNat + 1 ≤ PflOff.legStride.toNat) {st : SvmState},
        (∀ x, inSpan (lp + o) 1 x → s'.mem x = st.mem x) → s'.readU8 (lp + o) = st.readU8 (lp + o) := fun {o} ho st hE => by
      have h1' := hE (lp + o) legSlot_in1; unfold SvmState.readU8; exact h1'
    have hW11_64 : ∀ {o} (ho : o.toNat + 8 ≤ PflOff.legStride.toNat) (d7 : ({ off := o, size := 8 } : FieldSpan).disjoint { off := LegOff.posPnl, size := 8 } = true)
        (d8 : ({ off := o, size := 8 } : FieldSpan).disjoint { off := LegOff.cachedMm, size := 8 } = true)
        (d9 : ({ off := o, size := 8 } : FieldSpan).disjoint { off := LegOff.cachedIm, size := 8 } = true)
        (d10 : ({ off := o, size := 8 } : FieldSpan).disjoint { off := LegOff.lastRefreshSlot, size := 8 } = true)
        (d11 : ({ off := o, size := 8 } : FieldSpan).disjoint { off := LegOff.lockedMm, size := 8 } = true),
        ∀ x, inSpan (lp + o) 8 x → s'.mem x = s6.mem x := fun ho d7 d8 d9 d10 d11 x hx => by
      rw [h11, mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)) (spanValid_field_disj hLpV ho (by decide) d11 hx),
          h10, mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)) (spanValid_field_disj hLpV ho (by decide) d10 hx),
          h9, mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)) (spanValid_field_disj hLpV ho (by decide) d9 hx),
          h8, mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)) (spanValid_field_disj hLpV ho (by decide) d8 hx),
          h7, mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)) (spanValid_field_disj hLpV ho (by decide) d7 hx)]
    have hW64_to4 : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ PflOff.legStride.toNat →
        ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.rawBasis, size := 8 } = true →
        ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.entryK, size := 8 } = true →
        ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.posPnl, size := 8 } = true →
        ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.cachedMm, size := 8 } = true →
        ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.cachedIm, size := 8 } = true →
        ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.lastRefreshSlot, size := 8 } = true →
        ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.lockedMm, size := 8 } = true →
        ∀ x, inSpan (lp + o) w x → s'.mem x = s4.mem x := fun ho d5 d6 d7 d8 d9 d10 d11 x hx => by
      rw [h11, mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)) (spanValid_field_disj hLpV ho (by decide) d11 hx),
          h10, mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)) (spanValid_field_disj hLpV ho (by decide) d10 hx),
          h9, mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)) (spanValid_field_disj hLpV ho (by decide) d9 hx),
          h8, mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)) (spanValid_field_disj hLpV ho (by decide) d8 hx),
          h7, mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)) (spanValid_field_disj hLpV ho (by decide) d7 hx),
          h6, mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)) (spanValid_field_disj hLpV ho (by decide) d6 hx),
          h5, mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)) (spanValid_field_disj hLpV ho (by decide) d5 hx)]
    have hAct' : s'.readU8 (lp + LegOff.active) = 1 :=
      (hR8 (by decide) (st := s1) fun x hx => by rw [hW64_to4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) x hx, h4Mem x (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx), h3, mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx), h2, mem_writeU8_outside _ _ x _ (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)]).trans (by rw [h1]; exact readU8_writeU8_same _ _ _)
    have hSide' : s'.readU8 (lp + LegOff.side) = SIDE_FLAT :=
      (hR8 (by decide) (st := s2) fun x hx => by rw [hW64_to4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) x hx, h4Mem x (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx), h3, mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)]).trans (by rw [h2]; exact readU8_writeU8_same _ _ _)
    have hMid' : s'.readU64 (lp + LegOff.marketId) = mid :=
      (readU64_eq_of_memEqRange (s2 := s3) (hNW (by decide) (by decide)) fun x hx => by rw [hW64_to4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) x hx, h4Mem x (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)]).trans (by rw [h3]; exact SvmState.readU64_writeU64_same _ _ _)
    have hMkt' : readPubkey s' (lp + LegOff.market) = mktK := by
      have hEq4 : readPubkey s' (lp + LegOff.market) = readPubkey s4 (lp + LegOff.market) :=
        readPubkey_eq_of_memEqRange (hNW (by decide) (by decide)) (hW64_to4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      rw [hEq4, h4Eq, readPubkey_writePubkey_same _ _ _ (hNW (by decide) (by decide)), ← hMkPtr]
      exact readPubkey_eq_of_memEqRange hMkNW fun x hx => hM03 x (fun h => not_inSpan_of_spansDisjoint hMkDisj hx (legPtrAt_inSpan_pfl hf hEmpLt h))
    have hPnl' : s'.readU64 (lp + LegOff.posPnl) = 0 :=
      (readU64_eq_of_memEqRange (s2 := s7) (hNW (by decide) (by decide)) fun x hx => by
        rw [h11, mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx),
            h10, mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx),
            h9, mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx),
            h8, mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)]).trans (by rw [h7]; exact SvmState.readU64_writeU64_same _ _ _)
    have hLk' : s'.readU64 (lp + LegOff.lockedMm) = 0 := by rw [h11]; exact SvmState.readU64_writeU64_same _ _ _
    have hZ0 := hZ slotIdx.toNat hEmpLt (by rwa [UInt64.ofNat_toNat])
    refine ⟨hEmpLt, sms_of_oneSlot mktK mid hEmpLt hZ ⟨by rw [mEq (by decide), dEq (by decide)], by rw [mEq (by decide), dEq (by decide)], by rw [mEq (by decide), dEq (by decide)], by rw [mEq (by decide), dEq (by decide)], by unfold svmPflTotalCap; simp only [sumListMap]; rw [dEq (by decide), hFc.1, hFc.2]; exact Nat.le_refl _⟩
      hOth (by dsimp only [lp] at hPnl'; rw [hPnl', mEq (by decide)]; simp) (by dsimp only [lp] at hLk'; rw [hLk', hFc.2, UInt64.toNat_zero, Nat.zero_add]; exact Nat.le_add_left _ _)
      (fun hND i hi j hj hAi hAj hEq => by
        by_cases his : i = slotIdx.toNat <;> by_cases hjs : j = slotIdx.toNat
        · exact his.trans hjs.symm
        · subst his; rw [UInt64.ofNat_toNat] at hEq; exact absurd ((hOth j hj hjs).2.2.2.1.symm.trans (hEq.symm.trans hMid')) (hNoMid j hj (Nat.zero_le _) (by rw [← (hOth j hj hjs).1]; exact hAj))
        · subst hjs; rw [UInt64.ofNat_toNat] at hEq; exact absurd ((hOth i hi his).2.2.2.1.symm.trans (hEq.trans hMid')) (hNoMid i hi (Nat.zero_le _) (by rw [← (hOth i hi his).1]; exact hAi))
        · have si := hOth i hi his; have sj := hOth j hj hjs; exact hND i hi j hj (by rw [← si.1]; exact hAi) (by rw [← sj.1]; exact hAj) (by rw [← si.2.2.2.1, ← sj.2.2.2.1]; exact hEq))
      ⟨fun h0 => absurd hAct' (by rw [h0]; decide), fun _ => Or.inr ⟨hMid', hMkt'⟩, fun hA _ => absurd hEmptyAct hA⟩, by rw [hAct']; decide, hMid', hMkt'⟩

theorem closeSingleLegSide_step {dData mData oiOff rawOff adlOff rawB : Ptr} (mktK : Pubkey) (mid : Ptr) {isWD : Bool} {pPtrs : List Ptr} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hP : ∀ f ∈ pPtrs, PflPtrValid f ∧ spansDisjoint mData MktOff.size f PflOff.size) (hZ : ∀ f ∈ pPtrs, SvmPflSlotsZeroClean f s)
    (hSp : StackRoom s 16)
    (hKind : (oiOff = MktOff.oiLong ∧ rawOff = MktOff.rawBasisLong ∧ adlOff = MktOff.adlLong) ∨ (oiOff = MktOff.oiShort ∧ rawOff = MktOff.rawBasisShort ∧ adlOff = MktOff.adlShort))
    (hok : Program.closeSingleLegSide mData oiOff rawOff adlOff rawB isWD s = .ok () s') :
    SvmMktStep dData mData mktK mid pPtrs s s' := by
  have hNonBkt : ∀ (m1 m2 : SvmState) {o : Ptr}, (o = oiOff ∨ o = rawOff ∨ o = adlOff) → memEqOutside m2.mem m1.mem (MemStackOr (inSpan (mData + o) 8)) → SvmKernelPres dData mData pPtrs m1 m2 := by
    intro m1 m2 o ho hM
    rcases hKind with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rcases ho with rfl | rfl | rfl <;>
      exact nonBucket_mkt_pres hd hm hDM hP hM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  unfold Program.closeSingleLegSide at hok; have hok := bind_loadU64_ok (bind_loadU64_ok hok)
  cases isWD
  · simp only [Bool.not_false, ↓reduceIte] at hok; have ⟨_, hok⟩ := bind_require_ok hok
    rcases bind_pureM_ok (PureM.checkedSub64 _ _) hok with ⟨r', _, hok⟩
    rcases (bind_ok_iff ..).mp hok with ⟨_, s1, h1, hok⟩; rw [storeU64_ok_iff] at h1
    have hSp1 : StackRoom s1 8 := by rw [h1]; exact hSp.mono (by omega)
    rcases (bind_ok_iff ..).mp hok with ⟨adl, s2, hDer, h2⟩; have ⟨_, hA, _⟩ := deriveAdlU64_spec _ r' adl s1 s2 hSp1 hDer; rw [storeU64_ok_iff] at h2
    have hK1 := hNonBkt s s1 (Or.inr (Or.inl rfl)) (by rw [h1]; exact fun x hx => mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by rcases hKind with ⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> decide) (by decide)).2.1 fun h => hx (Or.inr h))
    have hK2 := skp_of_accMem hd hm (fun f hf => (hP f hf).1) hA
    have hK3 := hNonBkt s2 s' (Or.inr (Or.inr rfl)) (by rw [h2]; exact fun x hx => mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by rcases hKind with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> decide) (by decide)).2.1 fun h => hx (Or.inr h))
    exact skp_toMktStep (skp_trans (skp_trans hK1 hK2) hK3) mktK mid hZ
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    rcases bind_pureM_ok (PureM.checkedSub64 _ _) hok with ⟨r', _, hok⟩
    have hTail : ∀ (oiRed : UInt64) (s1 : SvmState), AccMemUnchanged s s1 → StackStep s s1 8 →
        (do let oi' ← checkedSub64 (s.readU64 (mData + oiOff)) oiRed; storeU64 mData oiOff oi'; storeU64 mData rawOff r'; storeU64 mData adlOff (← Program.deriveAdlU64 oi' r')) s1 = .ok () s' →
        SvmMktStep dData mData mktK mid pPtrs s s' := fun oiRed s1 hA1 hSt1 hT => by
      rcases bind_pureM_ok (PureM.checkedSub64 _ _) hT with ⟨oi', _, hT⟩
      rcases (bind_ok_iff ..).mp hT with ⟨_, s2, h2, k⟩; rw [storeU64_ok_iff] at h2
      rcases (bind_ok_iff ..).mp k with ⟨_, s3, h3, k⟩; rw [storeU64_ok_iff] at h3
      rcases (bind_ok_iff ..).mp k with ⟨adl, s4, hDer, h4⟩
      have hSp3 : StackRoom s3 8 := by rw [h3, h2]; exact hSt1.room_after (need := 8) hSp
      have ⟨_, hA4, _⟩ := deriveAdlU64_spec _ r' adl s3 s4 hSp3 hDer; rw [storeU64_ok_iff] at h4
      have hK1 := skp_of_accMem hd hm (fun f hf => (hP f hf).1) hA1
      have hK2 := hNonBkt s1 s2 (Or.inl rfl) (by rw [h2]; exact fun x hx => mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by rcases hKind with ⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> decide) (by decide)).2.1 fun h => hx (Or.inr h))
      have hK3 := hNonBkt s2 s3 (Or.inr (Or.inl rfl)) (by rw [h3]; exact fun x hx => mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by rcases hKind with ⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> decide) (by decide)).2.1 fun h => hx (Or.inr h))
      have hK4 := skp_of_accMem hd hm (fun f hf => (hP f hf).1) hA4
      have hK5 := hNonBkt s4 s' (Or.inr (Or.inr rfl)) (by rw [h4]; exact fun x hx => mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by rcases hKind with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> decide) (by decide)).2.1 fun h => hx (Or.inr h))
      exact skp_toMktStep (skp_trans (skp_trans (skp_trans (skp_trans hK1 hK2) hK3) hK4) hK5) mktK mid hZ
    rcases ite_sol_cases hok with hZ' | hok
    · rcases (bind_ok_iff ..).mp hZ' with ⟨oiRed, s1, hP', hT⟩; rw [pure_ok_iff] at hP'; rw [hP'.2] at hT; exact hTail oiRed s (AccMemUnchanged.refl s) (StackStep.refl s 8) hT
    · rcases ite_sol_cases hok with hEq | hMul
      · rcases (bind_ok_iff ..).mp hEq with ⟨oiRed, s1, hP', hT⟩; rw [pure_ok_iff] at hP'; rw [hP'.2] at hT; exact hTail oiRed s (AccMemUnchanged.refl s) (StackStep.refl s 8) hT
      · rcases (bind_ok_iff ..).mp hMul with ⟨oiRed, s1, hM', hT⟩; have ⟨_, _, _, _, hSt1, hA1, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ _ oiRed s s1 (hSp.mono (by omega)) hM'; exact hTail oiRed s1 hA1 hSt1 hT

theorem leg_raw_write_step {dData mData fData slotIdx : Ptr} (mktK : Pubkey) (mid : Ptr) {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size) (hDF : spansDisjoint dData DexOff.size fData PflOff.size) (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hZ : SvmPflSlotsZeroClean fData s) (hAct : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0)
    (hSlot : readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) = mktK ∧ s.readU64 (Program.legPtrAt fData slotIdx + LegOff.marketId) = mid)
    (hM : memEqOutside s'.mem s.mem (MemStackOr fun x => inSpan (mData + MktOff.activeLegs) 8 x ∨
      inSpan (Program.legPtrAt fData slotIdx + LegOff.side) 1 x ∨
      inSpan (Program.legPtrAt fData slotIdx + LegOff.entryK) 8 x ∨
      inSpan (Program.legPtrAt fData slotIdx + LegOff.rawBasis) 8 x)) :
    SvmMktStep dData mData mktK mid [fData] s s' := by
  let lp := Program.legPtrAt fData slotIdx; have hLpV := legPtrAt_spanValid hf hIdx; have hDisjHL := legPtrAt_disj_hdr hf hIdx; have hHdrV := hdrValid_of_pfl hf
  have hSubP : ∀ x, (inSpan (lp + LegOff.side) 1 x ∨ inSpan (lp + LegOff.entryK) 8 x ∨ inSpan (lp + LegOff.rawBasis) 8 x) → inSpan lp PflOff.legStride x := fun x hr => by
    rcases hr with h | h | h
    · exact hLpV.inSpan_sub (w := 1) (by decide) h
    · exact hLpV.inSpan_sub (w := 8) (by decide) h
    · exact hLpV.inSpan_sub (w := 8) (by decide) h
  have hNotD : ∀ (o : UInt64), o.toNat + 8 ≤ DexOff.size.toNat → ∀ x, inSpan (dData + o) 8 x → ¬ (inSpan (mData + MktOff.activeLegs) 8 x ∨ inSpan (lp + LegOff.side) 1 x ∨ inSpan (lp + LegOff.entryK) 8 x ∨ inSpan (lp + LegOff.rawBasis) 8 x) := fun o ho x hx hr =>
    hr.elim (spanValid_disj_other_acct hd hm ho (by decide) hDM hx) fun hr' =>
      not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hSubP x hr')) (hd.inSpan_sub ho hx)
  have hNotM : ∀ (o : UInt64), o.toNat + 8 ≤ MktOff.size.toNat → ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true →
      ∀ x, inSpan (mData + o) 8 x → ¬ (inSpan (mData + MktOff.activeLegs) 8 x ∨ inSpan (lp + LegOff.side) 1 x ∨ inSpan (lp + LegOff.entryK) 8 x ∨ inSpan (lp + LegOff.rawBasis) 8 x) := fun o ho hd' x hx hr =>
    hr.elim (spanValid_field_disj hm ho (by decide) hd' hx) fun hr' =>
      not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hSubP x hr')) (hm.inSpan_sub ho hx)
  have hDisjA : ∀ (o w : UInt64), o.toNat + w.toNat ≤ PflOff.legStride.toNat →
      ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.side, size := 1 } = true →
      ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.entryK, size := 8 } = true →
      ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.rawBasis, size := 8 } = true →
      ∀ x, inSpan (lp + o) w x → ¬ (inSpan (mData + MktOff.activeLegs) 8 x ∨ inSpan (lp + LegOff.side) 1 x ∨ inSpan (lp + LegOff.entryK) 8 x ∨ inSpan (lp + LegOff.rawBasis) 8 x) := fun o w ho d1 d2 d3 x hx hr => by
    rcases hr with h | h | h | h
    · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub ho hx)) (hm.inSpan_sub (by decide) h)
    · exact spanValid_field_disj hLpV ho (by decide) d1 hx h
    · exact spanValid_field_disj hLpV ho (by decide) d2 hx h
    · exact spanValid_field_disj hLpV ho (by decide) d3 hx h
  have hHdrDisj : ∀ (o : UInt64), o.toNat + 8 ≤ PflOff.headerSize.toNat → ∀ x, inSpan (fData + o) 8 x →
      ¬ (inSpan (mData + MktOff.activeLegs) 8 x ∨ inSpan (lp + LegOff.side) 1 x ∨ inSpan (lp + LegOff.entryK) 8 x ∨ inSpan (lp + LegOff.rawBasis) 8 x) := fun o ho x hx hr =>
    hr.elim (fun h => not_inSpan_of_spansDisjoint hMF (hf.inSpan_sub (off := o) (w := 8) (by have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega) hx) (hm.inSpan_sub (by decide) h))
      fun hr' => not_inSpan_of_spansDisjoint hDisjHL (hSubP x hr') (hHdrV.inSpan_sub (off := o) (w := 8) ho hx)
  have hBase0 := skp_of_memOut hd hm hM
    ⟨hNotD _ (by decide), hNotD _ (by decide), hNotD _ (by decide), hNotD _ (by decide), hNotD _ (by decide)⟩
    ⟨hNotM _ (by decide) (by decide), hNotM _ (by decide) (by decide), hNotM _ (by decide) (by decide), hNotM _ (by decide) (by decide), hNotM _ (by decide) (by decide)⟩
    (fun _ h => False.elim (List.not_mem_nil h))
  have hFCap := hf.memEqOutside_readU64 (off := PflOff.capital) (by decide) hM (hHdrDisj _ (by decide))
  have hFTL := hf.memEqOutside_readU64 (off := PflOff.totalLockedMm) (by decide) hM (hHdrDisj _ (by decide))
  have hBkt : SvmBktDelta dData mData [fData] s s' :=
    { hBase0.1 with cap_dC := by have h1 := hBase0.1.cap_dC; simp only [sumListMap, svmPflTotalCap] at h1 ⊢; rw [hFCap, hFTL]; omega }
  have hOth : ∀ j < 8, j ≠ slotIdx.toNat → LegCoreEq (Program.legPtrAt fData (UInt64.ofNat j)) s s' := fun j hj hne =>
    legSlot_eq_of_mem hf hj hM fun x hx hr => by
      have hjU : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
      exact hr.elim (fun h => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hjU hx) (hm.inSpan_sub (by decide) h))
        (fun hr' => not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hf hjU hIdx fun e => hne (by rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])) (hSubP x hr') hx)
  have hPnl := hLpV.memEqOutside_readU64 (off := LegOff.posPnl) (by decide) hM (hDisjA _ _ (by decide) (by decide) (by decide) (by decide))
  have hLk := hLpV.memEqOutside_readU64 (off := LegOff.lockedMm) (by decide) hM (hDisjA _ _ (by decide) (by decide) (by decide) (by decide))
  have hAct' := hLpV.memEqOutside_readU8 (off := LegOff.active) (by decide) hM (hDisjA LegOff.active 1 (by decide) (by decide) (by decide) (by decide) _ legSlot_in1)
  have hMid' := hLpV.memEqOutside_readU64 (off := LegOff.marketId) (by decide) hM (hDisjA _ _ (by decide) (by decide) (by decide) (by decide))
  have hMkt' := hLpV.memEqOutside_readPubkey (off := LegOff.market) (by decide) hM (hDisjA _ _ (by decide) (by decide) (by decide) (by decide))
  have hMTP := hm.memEqOutside_readU64 (off := MktOff.totalPosPnl) (by decide) hM (hNotM _ (by decide) (by decide))
  exact sms_of_oneSlot_keepId mktK mid hIdx hZ hBkt hOth
    (by change (if s'.readU8 (lp + LegOff.active) != 0 && readPubkey s' (lp + LegOff.market) == mktK then (s'.readU64 (lp + LegOff.posPnl)).toNat else 0) + (s.readU64 (mData + MktOff.totalPosPnl)).toNat ≤ _; rw [hPnl, hAct', hMkt', hMTP]; exact Nat.le_refl _)
    (by change (s'.readU64 (lp + LegOff.lockedMm)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ≤ _; rw [hLk, hFTL]; exact Nat.le_refl _)
    ⟨hAct', hMid', hMkt'⟩ (fun h0 => absurd h0 hAct) (fun _ hNe => absurd hSlot.1 hNe)

theorem creditLegRaw_step {dData mData fData slotIdx : Ptr} {targetSide : UInt8} {rawAdd curSlot : Ptr} (mktK : Pubkey) (mid : Ptr) {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size) (hDF : spansDisjoint dData DexOff.size fData PflOff.size) (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 40) (hZ : SvmPflSlotsZeroClean fData s) (hAct : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0)
    (hSlot : readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) = mktK ∧ s.readU64 (Program.legPtrAt fData slotIdx + LegOff.marketId) = mid)
    (hok : Program.creditLegRaw mData fData slotIdx targetSide rawAdd curSlot s = .ok () s') :
    SvmMktStep dData mData mktK mid [fData] s s' := by
  let lp := Program.legPtrAt fData slotIdx; have hLpV := legPtrAt_spanValid hf hIdx
  unfold Program.creditLegRaw at hok; have hok := bind_loadU8_ok hok
  rcases do_if2_jp_ok hok with ⟨s2, hFlBr, hTailOk⟩
  have hK02 : SvmMktStep dData mData mktK mid [fData] s s2 ∧ StackRoom s2 40 ∧ s2.readU8 (lp + LegOff.active) ≠ 0 := by
    by_cases hFl : (s.readU8 (lp + LegOff.side) == SIDE_FLAT) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hFl)] at hFlBr
      rw [bind_ok_iff] at hFlBr; rcases hFlBr with ⟨_, sa, ha, hc⟩; rw [storeU8_ok_iff] at ha; subst sa
      have ⟨hMA, hSpA, _⟩ := addU64At_step hm (by decide) hc
      have hM02 : memEqOutside s2.mem s.mem (MemStackOr fun x => inSpan (mData + MktOff.activeLegs) 8 x ∨
          inSpan (lp + LegOff.side) 1 x ∨ inSpan (lp + LegOff.entryK) 8 x ∨ inSpan (lp + LegOff.rawBasis) 8 x) := fun x hx => by
        rw [hMA x (fun h => hx (Or.inr (Or.inl h))),
            mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
            mem_writeU8_outside _ _ x _ (fun h => hx (Or.inr (Or.inr (Or.inl h))))]
      have hAct2 : s2.readU8 (lp + LegOff.active) ≠ 0 := by
        rw [hLpV.memEqOutside_readU8 (off := LegOff.active) (by decide) hM02 fun hr => by
          rcases hr with h | h | h | h
          · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) legSlot_in1)) (hm.inSpan_sub (by decide) h)
          · exact spanValid_field_disj hLpV (by decide) (by decide) (by decide) legSlot_in1 h
          · exact spanValid_field_disj hLpV (by decide) (by decide) (by decide) legSlot_in1 h
          · exact spanValid_field_disj hLpV (by decide) (by decide) (by decide) legSlot_in1 h]; exact hAct
      exact ⟨leg_raw_write_step mktK mid hd hm hf hIdx hDM hDF hMF hZ hAct hSlot hM02, by unfold StackRoom at hSp ⊢; rw [hSpA]; exact hSp, hAct2⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hFl)] at hFlBr; rw [pure_ok_iff] at hFlBr; rw [hFlBr.2]
      exact ⟨SvmMktStep.refl _ _ _ _ _ _ fun _ hf' => by cases List.mem_singleton.mp hf'; exact hZ, hSp, hAct⟩
  rcases (bind_ok_iff ..).mp hTailOk with ⟨_, sm, hRaw, hSync⟩; have ⟨hMR, hSpR, _⟩ := addU64At_step hLpV (by decide) hRaw
  have hAct2 := hK02.2.2; have hS2 := hK02.1.slot_id_of_act (by simp) hIdx hAct2 hSlot
  have hK1 := leg_raw_write_step mktK mid hd hm hf hIdx hDM hDF hMF (hK02.1.zClean _ (by simp)) hAct2 hS2 fun x hx =>
    hMR x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  have hK12 := hK02.1.trans hK1
  have hActM : sm.readU8 (lp + LegOff.active) ≠ 0 := by
    change sm.mem (lp + LegOff.active) ≠ 0
    rw [hMR _ (spanValid_field_disj hLpV (by decide) (by decide) (by decide) legSlot_in1)]; exact hAct2
  exact hK12.trans (syncLegMargins_step mktK mid hd hm hf hIdx hDM hDF hMF (by have h := hK02.2.1; unfold StackRoom at h ⊢; rw [hSpR]; exact h) (hK12.zClean _ (by simp))
    (fun _ => hK12.slot_id_of_act (by simp) hIdx hActM hSlot) hSync)

theorem debitLegRaw_step {dData mData fData slotIdx rawSub curSlot : Ptr} (mktK : Pubkey) (mid : Ptr) {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size) (hDF : spansDisjoint dData DexOff.size fData PflOff.size) (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 40) (hZ : SvmPflSlotsZeroClean fData s) (hAct : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0)
    (hSlot : readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) = mktK ∧ s.readU64 (Program.legPtrAt fData slotIdx + LegOff.marketId) = mid)
    (hok : Program.debitLegRaw mData fData slotIdx rawSub curSlot s = .ok () s') :
    SvmMktStep dData mData mktK mid [fData] s s' := by
  let lp := Program.legPtrAt fData slotIdx; have hLpV := legPtrAt_spanValid hf hIdx
  unfold Program.debitLegRaw at hok; have hok := bind_loadU64_ok hok
  rcases (bind_ok_iff ..).mp hok with ⟨_, sa, ha, hok⟩; rw [storeU64_ok_iff] at ha; subst sa
  rcases do_if2_jp_ok hok with ⟨s2, hFlat, hSync⟩
  have hK01 : SvmMktStep dData mData mktK mid [fData] s s2 ∧ StackRoom s2 40 ∧ s2.readU8 (lp + LegOff.active) ≠ 0 := by
    by_cases hz : ((s.readU64 (lp + LegOff.rawBasis) - rawSub) == 0) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hFlat
      rcases (bind_ok_iff ..).mp hFlat with ⟨_, sb, hb, hc⟩; rw [storeU8_ok_iff] at hb; subst sb
      have ⟨hMA, hSpA, _⟩ := subU64At_step hm (by decide) hc
      have hM02 : ∀ x, ¬ (inSpan (mData + MktOff.activeLegs) 8 x ∨ inSpan (lp + LegOff.side) 1 x ∨ inSpan (lp + LegOff.entryK) 8 x ∨ inSpan (lp + LegOff.rawBasis) 8 x) → s2.mem x = s.mem x := fun x hx => by
        rw [hMA x (fun h => hx (Or.inl h)), mem_writeU8_outside _ _ x _ (fun h => hx (Or.inr (Or.inl h))),
            mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (fun h => hx (Or.inr (Or.inr (Or.inr h))))]
      exact ⟨leg_raw_write_step mktK mid hd hm hf hIdx hDM hDF hMF hZ hAct hSlot fun x hx => hM02 x fun h => hx (Or.inr h),
        by unfold StackRoom at hSp ⊢; rw [hSpA]; exact hSp,
        by change s2.mem (lp + LegOff.active) ≠ 0; rw [hM02 _ fun hr => by rcases hr with h|h|h|h; exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) legSlot_in1)) (hm.inSpan_sub (by decide) h); all_goals exact spanValid_field_disj hLpV (by decide) (by decide) (by decide) legSlot_in1 h]; exact hAct⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hFlat; rw [pure_ok_iff] at hFlat; rcases hFlat with ⟨_, rfl⟩
      exact ⟨leg_raw_write_step mktK mid hd hm hf hIdx hDM hDF hMF hZ hAct hSlot fun x hx =>
        mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr h))))), hSp,
        by change (s.writeU64 (lp + LegOff.rawBasis) (s.readU64 (lp + LegOff.rawBasis) - rawSub)).mem (lp + LegOff.active) ≠ 0
           rw [mem_writeU64_outside_span _ _ _ _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (spanValid_field_disj hLpV (by decide) (by decide) (by decide) legSlot_in1)]; exact hAct⟩
  exact hK01.1.trans (syncLegMargins_step mktK mid hd hm hf hIdx hDM hDF hMF hK01.2.1 (hK01.1.zClean _ (by simp)) (fun _ => hK01.1.slot_id_of_act (by simp) hIdx hK01.2.2 hSlot) hSync)

theorem settleAndRefreshLeg_step {dData mData fData slotIdx curSlot sf : Ptr} (mktK : Pubkey) (mid : Ptr) {allowBankrupt : Bool} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size) (hDF : spansDisjoint dData DexOff.size fData PflOff.size) (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 56) (hZ : SvmPflSlotsZeroClean fData s)
    (hSlot : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0 → readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) = mktK ∧ s.readU64 (Program.legPtrAt fData slotIdx + LegOff.marketId) = mid)
    (hok : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot allowBankrupt s = .ok sf s') :
    SvmMktStep dData mData mktK mid [fData] s s' := by
  let lp := Program.legPtrAt fData slotIdx; have hLpV := legPtrAt_spanValid hf hIdx; have hDisjHL := legPtrAt_disj_hdr hf hIdx; have hHdrV := hdrValid_of_pfl hf
  have hNonPnl : ∀ {p0 p1 : Nat} {s1 s2 : SvmState}, SvmPnlOpen dData mData [fData] p0 p1 s s1 →
      memEqOutside s2.mem s1.mem (MemStackOr fun x => inSpan (mData + MktOff.status) 1 x ∨ inSpan (lp + LegOff.entryK) 8 x) →
      SvmPnlOpen dData mData [fData] p0 p1 s s2 ∧ ∀ j < 8, j ≠ slotIdx.toNat →
        s2.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.lockedMm) = s1.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.lockedMm) := fun {p0 p1 s1 s2} a hM => by
    have hSubE := fun {x} (h : inSpan (lp + LegOff.entryK) 8 x) => legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (off := LegOff.entryK) (w := 8) (by decide) h)
    have hD_E : ∀ (o : UInt64), o.toNat + 8 ≤ DexOff.size.toNat → ∀ x, inSpan (dData + o) 8 x → ¬ (inSpan (mData + MktOff.status) 1 x ∨ inSpan (lp + LegOff.entryK) 8 x) := fun o ho _ hx hr =>
      hr.elim (spanValid_disj_other_acct hd hm ho (by decide) hDM hx) (fun h => not_inSpan_of_spansDisjoint hDF (hSubE h) (hd.inSpan_sub ho hx))
    have hM_E : ∀ (o : UInt64), o.toNat + 8 ≤ MktOff.size.toNat → ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.status, size := 1 } = true →
        ∀ x, inSpan (mData + o) 8 x → ¬ (inSpan (mData + MktOff.status) 1 x ∨ inSpan (lp + LegOff.entryK) 8 x) := fun o ho hd' _ hx hr =>
      hr.elim (spanValid_field_disj hm ho (by decide) hd' hx) (fun h => not_inSpan_of_spansDisjoint hMF (hSubE h) (hm.inSpan_sub ho hx))
    have hK0 := skp_of_memOut hd hm hM
      ⟨hD_E _ (by decide), hD_E _ (by decide), hD_E _ (by decide), hD_E _ (by decide), hD_E _ (by decide)⟩
      ⟨hM_E _ (by decide) (by decide), hM_E _ (by decide) (by decide), hM_E _ (by decide) (by decide), hM_E _ (by decide) (by decide), hM_E _ (by decide) (by decide)⟩
      (fun _ h => False.elim (List.not_mem_nil h))
    have hDisjH : ∀ (o : UInt64), o.toNat + 8 ≤ PflOff.headerSize.toNat → ∀ x, inSpan (fData + o) 8 x → ¬ (inSpan (mData + MktOff.status) 1 x ∨ inSpan (lp + LegOff.entryK) 8 x) := fun o ho x hx hr =>
      hr.elim (fun h => not_inSpan_of_spansDisjoint hMF (hf.inSpan_sub (off := o) (w := 8) (by have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega) hx) (hm.inSpan_sub (by decide) h))
        (fun h => not_inSpan_of_spansDisjoint hDisjHL (hLpV.inSpan_sub (off := LegOff.entryK) (w := 8) (by decide) h) (hHdrV.inSpan_sub (off := o) (w := 8) ho hx))
    have hFC := hf.memEqOutside_readU64 (off := PflOff.capital) (by decide) hM (hDisjH _ (by decide))
    have hFTL := hf.memEqOutside_readU64 (off := PflOff.totalLockedMm) (by decide) hM (hDisjH _ (by decide))
    have hDisjS : ∀ (o w : UInt64), o.toNat + w.toNat ≤ PflOff.legStride.toNat → ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.entryK, size := 8 } = true →
        ∀ x, inSpan (lp + o) w x → ¬ (inSpan (mData + MktOff.status) 1 x ∨ inSpan (lp + LegOff.entryK) 8 x) := fun o w ho hd' x hx hr =>
      hr.elim (fun h => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub ho hx)) (hm.inSpan_sub (by decide) h))
        (fun h => spanValid_field_disj hLpV ho (by decide) hd' hx h)
    have hSlotEq : LegCoreEq lp s1 s2 :=
      ⟨hLpV.memEqOutside_readU8 (off := LegOff.active) (by decide) hM (hDisjS _ _ (by decide) (by decide) _ legSlot_in1),
       hLpV.memEqOutside_readU8 (off := LegOff.side) (by decide) hM (hDisjS _ _ (by decide) (by decide) _ legSlot_in1),
       hLpV.memEqOutside_readPubkey (off := LegOff.market) (by decide) hM (hDisjS _ _ (by decide) (by decide)),
       hLpV.memEqOutside_readU64 (off := LegOff.marketId) (by decide) hM (hDisjS _ _ (by decide) (by decide)),
       hLpV.memEqOutside_readU64 (off := LegOff.rawBasis) (by decide) hM (hDisjS _ _ (by decide) (by decide)),
       hLpV.memEqOutside_readU64 (off := LegOff.posPnl) (by decide) hM (hDisjS _ _ (by decide) (by decide)),
       hLpV.memEqOutside_readU64 (off := LegOff.lockedMm) (by decide) hM (hDisjS _ _ (by decide) (by decide))⟩
    have hSlots : ∀ f ∈ ([fData] : List Ptr), ∀ j < 8, LegCoreEq (Program.legPtrAt f (UInt64.ofNat j)) s1 s2 := fun f hf' j hj => by
      cases List.mem_singleton.mp hf'
      by_cases hjs : j = slotIdx.toNat
      · subst hjs; simpa [lp, UInt64.ofNat_toNat] using hSlotEq
      · exact legSlot_eq_of_mem hf hj hM fun x hx hr => by
          have hjU : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
          exact hr.elim (fun h => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hjU hx) (hm.inSpan_sub (by decide) h))
            (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hf hjU hIdx fun e => hjs (by rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])) (hLpV.inSpan_sub (off := LegOff.entryK) (w := 8) (by decide) h) hx)
    have hK : SvmKernelPres dData mData [fData] s1 s2 :=
      ⟨{ hK0.1 with cap_dC := by have h1 := hK0.1.cap_dC; simp only [sumListMap, svmPflTotalCap] at h1 ⊢; rw [hFC, hFTL]; omega },
       hK0.2, fun f hf' => by cases List.mem_singleton.mp hf'; exact congrArg UInt64.toNat hFTL, hSlots⟩
    exact ⟨a.trans (skp_toPnlOpen hK _), fun j hj _ => (hK.4 fData (by simp) j hj).2.2.2.2.2.2⟩
  have hTail : ∀ (pp sfRet : Ptr) (s1 : SvmState), SvmPnlOpen dData mData [fData] (s.readU64 (lp + LegOff.posPnl)).toNat pp.toNat s s1 →
      StackRoom s1 48 → (s.readU8 (lp + LegOff.active) = 0 → pp = 0) →
      (s.readU8 (lp + LegOff.active) = 0 → s1.readU64 (lp + LegOff.lockedMm) = s.readU64 (lp + LegOff.lockedMm)) →
      (∀ j < 8, j ≠ slotIdx.toNat → s1.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.lockedMm) = s.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.lockedMm)) →
      (do let posPnl ← Program.realizeWinnerPnl dData mData fData pp; storeU64 lp LegOff.posPnl posPnl; Program.syncLegMargins mData fData slotIdx curSlot; pure sfRet) s1 = .ok sf s' →
      SvmMktStep dData mData mktK mid [fData] s s' := fun pp sfRet s1 hO1 hSp1 hPp0 hLkS0 hLk1 hT => by
    rcases (bind_ok_iff ..).mp hT with ⟨pp2, s2, hReal, hT⟩
    have ⟨hO2, hLk2⟩ := realizeWinnerPnl_open hd hm hf hDM hDF hMF (hSp1.mono (by omega)) hReal
    have hStR := (kernel_realizeWinnerPnl_spec dData mData fData pp pp2 s1 s2 hd hm hf hDM hDF hMF (hSp1.mono (by omega)) hReal).2.1
    have hPp2_0 : s.readU8 (lp + LegOff.active) = 0 → pp2 = 0 ∧ s2 = s1 := fun hA => by
      have hp := hPp0 hA; unfold Program.realizeWinnerPnl at hReal; rw [hp] at hReal; simp only [beq_self_eq_true, ↓reduceIte, pure_ok_iff] at hReal
      rcases hReal with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    rcases (bind_ok_iff ..).mp hT with ⟨_, s3, hSt3, hT⟩; rw [storeU64_ok_iff] at hSt3
    rcases (bind_ok_iff ..).mp hT with ⟨_, s4, hSync, hRet⟩; rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, rfl⟩
    have hSubP := fun {x} (h : inSpan (lp + LegOff.posPnl) 8 x) => legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (off := LegOff.posPnl) (w := 8) (by decide) h)
    have hD_P : ∀ (o : UInt64), o.toNat + 8 ≤ DexOff.size.toNat → ∀ x, inSpan (dData + o) 8 x → ¬ inSpan (lp + LegOff.posPnl) 8 x := fun o ho _ hx h =>
      not_inSpan_of_spansDisjoint hDF (hSubP h) (hd.inSpan_sub ho hx)
    have hM_P : ∀ (o : UInt64), o.toNat + 8 ≤ MktOff.size.toNat → ∀ x, inSpan (mData + o) 8 x → ¬ inSpan (lp + LegOff.posPnl) 8 x := fun o ho _ hx h =>
      not_inSpan_of_spansDisjoint hMF (hSubP h) (hm.inSpan_sub ho hx)
    have hM3_w : memEqOutside s3.mem s2.mem (MemStackOr (inSpan (lp + LegOff.posPnl) 8)) := by
      rw [hSt3]; exact fun x hx => mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 fun h => hx (Or.inr h)
    have hK3_0 := skp_of_memOut hd hm hM3_w
      ⟨hD_P _ (by decide), hD_P _ (by decide), hD_P _ (by decide), hD_P _ (by decide), hD_P _ (by decide)⟩
      ⟨hM_P _ (by decide), hM_P _ (by decide), hM_P _ (by decide), hM_P _ (by decide), hM_P _ (by decide)⟩
      (fun _ h => False.elim (List.not_mem_nil h))
    have hH_P : ∀ (o : UInt64), o.toNat + 8 ≤ PflOff.headerSize.toNat → ∀ x, inSpan (fData + o) 8 x → ¬ inSpan (lp + LegOff.posPnl) 8 x := fun o ho _ hx h =>
      not_inSpan_of_spansDisjoint hDisjHL (hLpV.inSpan_sub (off := LegOff.posPnl) (w := 8) (by decide) h) (hHdrV.inSpan_sub (off := o) (w := 8) ho hx)
    have hFC3 := hf.memEqOutside_readU64 (off := PflOff.capital) (by decide) hM3_w (hH_P _ (by decide))
    have hFTL3 := hf.memEqOutside_readU64 (off := PflOff.totalLockedMm) (by decide) hM3_w (hH_P _ (by decide))
    have hK3_bkt : SvmBktDelta dData mData [fData] s2 s3 :=
      { hK3_0.1 with cap_dC := by have h1 := hK3_0.1.cap_dC; simp only [sumListMap, svmPflTotalCap] at h1 ⊢; rw [hFC3, hFTL3]; omega }
    have hO2' := hO1.trans hO2
    have hPnl3 : s3.readU64 (lp + LegOff.posPnl) = pp2 := by rw [hSt3]; exact SvmState.readU64_writeU64_same _ _ _
    have hDisjO : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ PflOff.legStride.toNat →
        ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.posPnl, size := 8 } = true →
        ∀ x, inSpan (lp + o) w x → ¬ inSpan (lp + LegOff.posPnl) 8 x := fun ho hd' x hx =>
      spanValid_field_disj hLpV ho (by decide) hd' hx
    have bS := hO2'.4 fData (by simp) slotIdx.toNat hIdx; rw [UInt64.ofNat_toNat] at bS
    have hAct3 : s3.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) := (hLpV.memEqOutside_readU8 (off := LegOff.active) (by decide) hM3_w (hDisjO (by decide) (by decide) _ legSlot_in1)).trans bS.1
    have hSide3 : s3.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) := (hLpV.memEqOutside_readU8 (off := LegOff.side) (by decide) hM3_w (hDisjO (by decide) (by decide) _ legSlot_in1)).trans bS.2.1
    have hMkt3 : readPubkey s3 (lp + LegOff.market) = readPubkey s (lp + LegOff.market) := (hLpV.memEqOutside_readPubkey (off := LegOff.market) (by decide) hM3_w (hDisjO (by decide) (by decide))).trans bS.2.2.1
    have hMid3 : s3.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) := (hLpV.memEqOutside_readU64 (off := LegOff.marketId) (by decide) hM3_w (hDisjO (by decide) (by decide))).trans bS.2.2.2.1
    have hRaw3 : s3.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) := (hLpV.memEqOutside_readU64 (off := LegOff.rawBasis) (by decide) hM3_w (hDisjO (by decide) (by decide))).trans bS.2.2.2.2.1
    have hLk3_slot : s3.readU64 (lp + LegOff.lockedMm) = s2.readU64 (lp + LegOff.lockedMm) :=
      hLpV.memEqOutside_readU64 (off := LegOff.lockedMm) (by decide) hM3_w (hDisjO (by decide) (by decide))
    have hOth3 : ∀ j < 8, j ≠ slotIdx.toNat → LegCoreEq (Program.legPtrAt fData (UInt64.ofNat j)) s s3 := fun j hj hne => by
      have hjU : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
      have hDisjJ := legPtrAt_disj_slots hf hjU hIdx fun e => hne (by rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
      have b1 := hO2'.4 fData (by simp) j hj
      have hCore := legSlot_eq_of_mem hf hj hM3_w fun x hx hr =>
        not_inSpan_of_spansDisjoint hDisjJ (hLpV.inSpan_sub (off := LegOff.posPnl) (w := 8) (by decide) hr) hx
      exact ⟨hCore.1.trans b1.1, hCore.2.1.trans b1.2.1, hCore.2.2.1.trans b1.2.2.1, hCore.2.2.2.1.trans b1.2.2.2.1,
             hCore.2.2.2.2.1.trans b1.2.2.2.2.1, hCore.2.2.2.2.2.1.trans b1.2.2.2.2.2,
             hCore.2.2.2.2.2.2.trans ((hLk2 j hj).trans (hLk1 j hj hne))⟩
    have hLk_slot_le : (s3.readU64 (lp + LegOff.lockedMm)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ≤
        (s.readU64 (lp + LegOff.lockedMm)).toNat + (s3.readU64 (fData + PflOff.totalLockedMm)).toNat := by
      have hS2Lk := hO2'.3 fData (by simp)
      have hU := svmPflLockedSum_update_one fData s s2 slotIdx hIdx fun j hj hne => (hLk2 j hj).trans (hLk1 j hj hne)
      dsimp only [lp] at hLk3_slot ⊢; rw [hLk3_slot, hFTL3]; omega
    have hK03 := sms_of_oneSlot_keepId mktK mid hIdx hZ (sbd_trans hO2'.1 hK3_bkt) hOth3
      (by dsimp only [lp] at hAct3 hMkt3 hPnl3 ⊢; rw [hAct3, hMkt3, hPnl3, hK3_0.2]
          split
          · exact hO2'.2
          · next hC =>
            by_cases hA : s.readU8 (lp + LegOff.active) = 0
            · have hp0 := hZ slotIdx.toNat hIdx (by rw [UInt64.ofNat_toNat]; exact hA); rw [UInt64.ofNat_toNat] at hp0
              have hP0' := (hPp2_0 hA).1; have hM2 := hO2'.2; rw [hp0.2.2.1, hP0', UInt64.toNat_zero] at hM2; exact hM2
            · exact absurd (Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr hA, beq_iff_eq.mpr (hSlot hA).1⟩) hC)
      hLk_slot_le ⟨hAct3, hMid3, hMkt3⟩
      (fun hA0 => by have z0 := hZ slotIdx.toNat hIdx (by rw [UInt64.ofNat_toNat]; exact hA0); rw [UInt64.ofNat_toNat] at z0; exact ⟨hSide3.trans z0.1, hRaw3.trans z0.2.1, hPnl3.trans (hPp2_0 hA0).1, by rw [hLk3_slot, (hPp2_0 hA0).2, hLkS0 hA0, z0.2.2.2]⟩)
      (fun hA0 hNe => absurd (hSlot hA0).1 hNe)
    have hSp3 : StackRoom s3 40 := by unfold StackRoom at hSp1 ⊢; rw [hSt3]; exact hStR.room_after (need := 40) (StackRoom.mono hSp1 (by omega))
    exact hK03.trans (syncLegMargins_step mktK mid hd hm hf hIdx hDM hDF hMF hSp3 (hK03.zClean _ (by simp))
      (fun hA' => hK03.slot_id_of_act (by simp) hIdx hA' (hSlot (by rwa [← hAct3]))) hSync)
  unfold Program.settleAndRefreshLeg at hok; have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  by_cases hBr : (s.readU8 (lp + LegOff.side) != SIDE_FLAT && decide (s.readU64 (lp + LegOff.rawBasis) > 0)) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hBr)] at hok; have hok := bind_loadU64_ok (bind_loadU64_ok hok)
    have hActNZ : s.readU8 (lp + LegOff.active) ≠ 0 := fun hA0 => by
      have z0 := hZ slotIdx.toNat hIdx (by rw [UInt64.ofNat_toNat]; exact hA0); rw [UInt64.ofNat_toNat] at z0
      have hFl : (SIDE_FLAT != SIDE_FLAT) = false := by decide
      rw [z0.1, hFl, Bool.false_and] at hBr; cases hBr
    let kOff := if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort
    have hEndK : ∀ (pp1 sfRet : Ptr) (s2 : SvmState), SvmPnlOpen dData mData [fData] (s.readU64 (lp + LegOff.posPnl)).toNat pp1.toNat s s2 →
        StackRoom s2 48 → (∀ j < 8, j ≠ slotIdx.toNat → s2.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.lockedMm) = s.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.lockedMm)) →
        (storeU64 lp LegOff.entryK (s.readU64 (mData + kOff)) >>= fun _ => do
          let posPnl ← Program.realizeWinnerPnl dData mData fData pp1; storeU64 lp LegOff.posPnl posPnl; Program.syncLegMargins mData fData slotIdx curSlot; pure sfRet) s2 = .ok sf s' →
        SvmMktStep dData mData mktK mid [fData] s s' := fun pp1 sfRet s2 hO2 hSp2 hLk2 hE => by
      rcases (bind_ok_iff ..).mp hE with ⟨_, s3, hStE, hT⟩; rw [storeU64_ok_iff] at hStE
      have ⟨hO3, hLk3⟩ := hNonPnl (s2 := s3) hO2 (by rw [hStE]; exact fun x hx => mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 fun h => hx (Or.inr (Or.inr h)))
      exact hTail pp1 sfRet s3 hO3 (by unfold StackRoom at hSp2 ⊢; rw [hStE]; exact hSp2) (fun hA => absurd hA hActNZ) (fun hA => absurd hA hActNZ) (fun j hj hne => (hLk3 j hj hne).trans (hLk2 j hj hne)) hT
    rcases ite_sol_cases hok with hGain | hNotGain
    · rcases (bind_ok_iff ..).mp hGain with ⟨rawG, sa, hSat, hGain⟩
      rcases (bind_ok_iff ..).mp hGain with ⟨pp1, sb, hCred, hEnd⟩
      have ⟨_, hAccA, hStA⟩ := mulDiv64Sat_spec _ _ _ rawG s sa (hSp.mono (by omega)) (by decide) hSat
      have hK0a := skp_of_accMem hd hm (fun f hf' => by cases List.mem_singleton.mp hf'; exact hf) hAccA
      have ⟨hOb, hLkb⟩ := creditSatGain_open hd hm hf hDM hMF hCred
      have hLkb' : ∀ j < 8, j ≠ slotIdx.toNat → sb.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.lockedMm) = s.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.lockedMm) :=
        fun j hj _ => (hLkb j hj).trans (hK0a.4 fData (by simp) j hj).2.2.2.2.2.2
      have hSpB : StackRoom sb 48 := by
        have hSpA := hStA.room_after (need := 48) hSp
        have hStCred : sb.stackSp = sa.stackSp := by
          unfold Program.creditSatGain at hCred; rcases (bind_ok_iff ..).mp hCred with ⟨_, s1', h1', h2'⟩; rw [loadU64_ok_iff] at h1'
          rcases (bind_ok_iff ..).mp h2' with ⟨_, s2', h2', hR'⟩; rw [storeU64_ok_iff] at h2'; rw [pure_ok_iff] at hR'; rw [hR'.2, h2', ← h1'.2]; rfl
        unfold StackRoom at hSpA ⊢; rw [hStCred]; exact hSpA
      dsimp only at hEnd
      exact hEndK pp1 0 sb ((skp_toPnlOpen hK0a _).trans hOb) hSpB hLkb' hEnd
    · rcases ite_sol_cases hNotGain with hLoss | hEqK
      · rcases (bind_ok_iff ..).mp hLoss with ⟨loss, sa, hCeil, hLoss⟩
        rcases (bind_ok_iff ..).mp hLoss with ⟨⟨pp1, sf'⟩, sb, hSett, hLoss⟩
        have ⟨_, hAccA, hStA⟩ := mulDiv64CeilSat_spec _ _ _ loss s sa (hSp.mono (by omega)) (by decide) hCeil
        have hK0a := skp_of_accMem hd hm (fun f hf' => by cases List.mem_singleton.mp hf'; exact hf) hAccA
        have ⟨hOb, _, hLkb⟩ := settleFirewallLoss_open hd hm hf hIdx hDM hDF hMF hSett
        have hOab := (skp_toPnlOpen hK0a _).trans hOb
        have hLkb' : ∀ j < 8, j ≠ slotIdx.toNat → sb.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.lockedMm) = s.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.lockedMm) :=
          fun j hj hne => (hLkb j hj hne).trans (hK0a.4 fData (by simp) j hj).2.2.2.2.2.2
        have ⟨_, hSpF, _⟩ := kernel_settleFirewallLoss_spec dData mData fData lp (s.readU64 (lp + LegOff.posPnl)) loss pp1 sf' allowBankrupt sa sb hd hm hf slotIdx hIdx rfl hDM hDF hMF hSett
        have hSpB : StackRoom sb 48 := by have hSpA := hStA.room_after (need := 48) hSp; unfold StackRoom at hSpA ⊢; rw [hSpF]; exact hSpA
        dsimp only at hLoss
        rcases ite_sol_cases hLoss with hPos | hZsf
        · rcases ite_sol_cases (bind_loadU64_ok (bind_loadU8_ok hPos)) with hSt | hNoSt
          · rcases (bind_ok_iff ..).mp hSt with ⟨_, sc, hSt, hEnd⟩; rw [storeU8_ok_iff] at hSt; subst sc
            have hWdM : memEqOutside (sb.writeU8 (mData + MktOff.status) STATUS_WINDDOWN).mem sb.mem (MemStackOr fun x => inSpan (mData + MktOff.status) 1 x ∨ inSpan (lp + LegOff.entryK) 8 x) :=
              fun x hx => mem_writeU8_outside _ _ x _ (fun h => hx (Or.inr (Or.inl h)))
            have ⟨hOac, hLkc⟩ := hNonPnl hOab hWdM
            exact hEndK pp1 sf' _ hOac (by unfold StackRoom at hSpB ⊢; exact hSpB) (fun j hj hne => (hLkc j hj hne).trans (hLkb' j hj hne)) hEnd
          · exact hEndK pp1 sf' sb hOab hSpB hLkb' hNoSt
        · exact hEndK pp1 sf' sb hOab hSpB hLkb' hZsf
      · dsimp only at hEqK; exact hEndK _ 0 s (SvmPnlOpen.refl _ _ _ _ _) (hSp.mono (by omega)) (fun _ _ _ => rfl) hEqK
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hBr)] at hok; dsimp only at hok
    exact hTail _ 0 s (SvmPnlOpen.refl _ _ _ _ _) (hSp.mono (by omega))
      (fun hA => by have z0 := hZ slotIdx.toNat hIdx (by rw [UInt64.ofNat_toNat]; exact hA); rw [UInt64.ofNat_toNat] at z0; exact z0.2.2.1)
      (fun _ => rfl) (fun _ _ _ => rfl) hok

theorem freeLegIfEmpty_step {dData mData fData slotIdx : Ptr} (mktK : Pubkey) (mid : Ptr) {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size) (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size) (hZ : SvmPflSlotsZeroClean fData s)
    (hSlot : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0 → readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) = mktK)
    (hok : Program.freeLegIfEmpty fData slotIdx s = .ok () s') :
    SvmMktStep dData mData mktK mid [fData] s s' := by
  have hD := freeLegIfEmpty_delta (mktK := mktK) hd hm hf hIdx hDM hDF hMF hok
  rcases hD.2.2.1 with rfl | ⟨_, _, hA0, hS0, hR0, hP0, hL0⟩
  · exact SvmMktStep.refl _ _ _ _ _ _ fun _ hf' => by cases List.mem_singleton.mp hf'; exact hZ
  · have hOth := hD.2.2.2.2.2
    refine ⟨hD.1, hD.2.1, fun f hf' => by cases List.mem_singleton.mp hf'; have := hD.2.2.2.1; have := hD.2.2.2.2.1; omega,
      fun f hf' hND i hi j hj hAi hAj hEq => by
        cases List.mem_singleton.mp hf'
        have hNi : i ≠ slotIdx.toNat := fun e => hAi (by subst e; rw [UInt64.ofNat_toNat]; exact hA0)
        have hNj : j ≠ slotIdx.toNat := fun e => hAj (by subst e; rw [UInt64.ofNat_toNat]; exact hA0)
        have si := hOth i hi hNi; have sj := hOth j hj hNj
        exact hND i hi j hj (by rw [← si.1]; exact hAi) (by rw [← sj.1]; exact hAj) (by rw [← si.2.2.2.1, ← sj.2.2.2.1]; exact hEq),
      fun f hf' j hj => by
        cases List.mem_singleton.mp hf'
        by_cases hjs : j = slotIdx.toNat
        · subst hjs; rw [UInt64.ofNat_toNat]
          exact ⟨fun _ => ⟨hS0, hR0, hP0, hL0⟩, fun hA => absurd hA (by rw [hA0]; exact fun hn => hn rfl),
            fun hA hNe => absurd (hSlot hA) hNe⟩
        · have sj := hOth j hj hjs; have zs := hZ j hj
          exact ⟨fun h0 => by rw [sj.2.1, sj.2.2.2.2.1, sj.2.2.2.2.2.1, sj.2.2.2.2.2.2]; exact zs (by rw [← sj.1]; exact h0),
            fun hA => Or.inl ⟨by rw [← sj.1]; exact hA, sj.2.2.2.1, sj.2.2.1⟩, fun _ _ => sj⟩⟩

theorem settleRefreshFootprint_sub_accts {dData mData fData slotIdx x : Ptr} {ab : Bool}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (h : SettleRefreshFootprint dData mData fData slotIdx ab x) :
    inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan fData PflOff.size x := by
  rcases h with h | h | h | h | h | h | h | h | h | ⟨_, h⟩ | h
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · rcases h with h | h | h | h
    · exact Or.inl (hd.inSpan_sub (by decide) h)
    · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
    · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
    · exact Or.inr (Or.inl (hm.inSpan_sub (w := 1) (by decide) h))
  · exact Or.inr (Or.inr ((syncLegFootprint_sub_pflMut hf hIdx h).subset_pfl hf))

theorem debitL_two {dData mData fLData fSData slotIdx rawSub curSlot : Ptr} (mktK : Pubkey) (mid : Ptr) {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData) (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size) (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size) (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size) (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp : StackRoom s 40) (hZL : SvmPflSlotsZeroClean fLData s) (hZS : SvmPflSlotsZeroClean fSData s) (hAct : s.readU8 (Program.legPtrAt fLData slotIdx + LegOff.active) ≠ 0)
    (hSlot : readPubkey s (Program.legPtrAt fLData slotIdx + LegOff.market) = mktK ∧ s.readU64 (Program.legPtrAt fLData slotIdx + LegOff.marketId) = mid)
    (hok : Program.debitLegRaw mData fLData slotIdx rawSub curSlot s = .ok () s') :
    SvmMktStep dData mData mktK mid [fLData, fSData] s s' ∧ StackStep s s' 40 := by
  have hKs := kernel_debitLegRaw_spec mData fLData slotIdx rawSub curSlot s s' hm hfL hIdx hMFL hSp hok
  have hStep := debitLegRaw_step mktK mid hd hm hfL hIdx hDM hDFL hMFL hSp hZL hAct hSlot hok
  refine ⟨sms_of_one_disj hStep hfS hKs.1 (fun x hx hr => ?_) hZS, hKs.2.1⟩
  rcases hr with h | h
  · exact not_inSpan_of_spansDisjoint hMFS hx (hm.inSpan_sub (by decide) h)
  · exact not_inSpan_of_spansDisjoint hLS hx ((syncLegFootprint_sub_pflMut hfL hIdx h).subset_pfl hfL)

theorem freeL_two {dData mData fLData fSData slotIdx : Ptr} (mktK : Pubkey) (mid : Ptr) {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData) (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size) (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size) (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hZL : SvmPflSlotsZeroClean fLData s) (hZS : SvmPflSlotsZeroClean fSData s)
    (hSlot : s.readU8 (Program.legPtrAt fLData slotIdx + LegOff.active) ≠ 0 → readPubkey s (Program.legPtrAt fLData slotIdx + LegOff.market) = mktK)
    (hok : Program.freeLegIfEmpty fLData slotIdx s = .ok () s') :
    SvmMktStep dData mData mktK mid [fLData, fSData] s s' ∧ s'.stackSp = s.stackSp := by
  have hKs := kernel_freeLegIfEmpty_spec fLData slotIdx s s' hfL hIdx hok
  have hStep := freeLegIfEmpty_step mktK mid hd hm hfL hIdx hDM hDFL hMFL hZL hSlot hok
  exact ⟨sms_of_one_disj hStep hfS (memEqOutside_weaken hKs.1 (fun _ => Or.inr)) (fun x hx hin => not_inSpan_of_spansDisjoint hLS hx (legPtrAt_inSpan_pfl hfL hIdx hin)) hZS, hKs.2.1⟩

theorem skp_swap2 {d m f1 f2 : Ptr} {s s' : SvmState} (h : SvmKernelPres d m [f2, f1] s s') : SvmKernelPres d m [f1, f2] s s' :=
  let sw : ∀ {f : Ptr}, f ∈ [f1, f2] → f ∈ [f2, f1] := fun hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; exact hf.symm
  ⟨sbd_swap2 h.1, h.2, fun _ hf => h.3 _ (sw hf), fun _ hf => h.4 _ (sw hf)⟩

theorem skp_of_one_disj {d m fL fS : Ptr} {s s' : SvmState} {R : UInt64 → Prop}
    (h : SvmKernelPres d m [fL] s s') (hfS : PflPtrValid fS) (hMem : memEqOutside s'.mem s.mem (MemStackOr R))
    (hDisj : ∀ x, inSpan fS PflOff.size x → ¬ R x) : SvmKernelPres d m [fL, fS] s s' :=
  let o := otherPfl_pres_of_mem default hfS hMem hDisj
  ⟨sbd_of_one_left h.1 o.1, h.2,
   fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl; exact h.3 _ (by simp); exact congrArg UInt64.toNat (hfS.memEqOutside_readU64 (off := PflOff.totalLockedMm) (by decide) hMem fun x hx => hDisj x (hfS.inSpan_sub (by decide) hx)),
   fun f hf j hj => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl; exact h.4 _ (by simp) j hj; exact legSlot_eq_of_mem hfS hj hMem fun x hx => hDisj x (legPtrAt_inSpan_pfl hfS (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj) hx)⟩

end Percolator.Verify.WindDownReachabilityInternal
namespace Percolator.Verify.WindDownReachability
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachabilityInternal

theorem SvmMktStep.of_accMem {dData mData : Ptr} (mktK : Pubkey) (mid : Ptr) {pPtrs : List Ptr} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hP : ∀ f ∈ pPtrs, PflPtrValid f) (hZ : ∀ f ∈ pPtrs, SvmPflSlotsZeroClean f s) (hA : AccMemUnchanged s s') :
    SvmMktStep dData mData mktK mid pPtrs s s' :=
  skp_toMktStep (skp_of_accMem hd hm hP hA) mktK mid hZ

structure SvmMultiBktDelta (dData : Ptr) (mPtrs pPtrs : List Ptr) (s s' : SvmState) : Prop where
  mR_dR  : sumListMap (fun m => (s'.readU64 (m + MktOff.realizedPool)).toNat) mPtrs + (s.readU64 (dData + DexOff.totalResidual)).toNat =
           sumListMap (fun m => (s.readU64 (m + MktOff.realizedPool)).toNat) mPtrs + (s'.readU64 (dData + DexOff.totalResidual)).toNat
  mI_dI  : sumListMap (fun m => (s'.readU64 (m + MktOff.insurance)).toNat) mPtrs + (s.readU64 (dData + DexOff.totalInsurance)).toNat =
           sumListMap (fun m => (s.readU64 (m + MktOff.insurance)).toNat) mPtrs + (s'.readU64 (dData + DexOff.totalInsurance)).toNat
  mB_dB  : sumListMap (fun m => (s'.readU64 (m + MktOff.buffer)).toNat) mPtrs + (s.readU64 (dData + DexOff.totalBuffer)).toNat =
           sumListMap (fun m => (s.readU64 (m + MktOff.buffer)).toNat) mPtrs + (s'.readU64 (dData + DexOff.totalBuffer)).toNat
  mF_dF  : sumListMap (fun m => (s'.readU64 (m + MktOff.rewardAccrued)).toNat) mPtrs + (s.readU64 (dData + DexOff.totalRewards)).toNat =
           sumListMap (fun m => (s.readU64 (m + MktOff.rewardAccrued)).toNat) mPtrs + (s'.readU64 (dData + DexOff.totalRewards)).toNat
  cap_dC : sumListMap (fun f => svmPflTotalCap f s') pPtrs + (s.readU64 (dData + DexOff.totalCapital)).toNat ≤
           sumListMap (fun f => svmPflTotalCap f s) pPtrs + (s'.readU64 (dData + DexOff.totalCapital)).toNat

def SvmMultiSlotStep (mkts : List (Pubkey × Ptr)) (fData slotIdx : Ptr) (s s' : SvmState) : Prop :=
  let lp := Program.legPtrAt fData slotIdx
  (s'.readU8 (lp + LegOff.active) = 0 → s'.readU8 (lp + LegOff.side) = SIDE_FLAT ∧ s'.readU64 (lp + LegOff.rawBasis) = 0 ∧
    s'.readU64 (lp + LegOff.posPnl) = 0 ∧ s'.readU64 (lp + LegOff.lockedMm) = 0) ∧
  (s'.readU8 (lp + LegOff.active) ≠ 0 →
    (s.readU8 (lp + LegOff.active) ≠ 0 ∧ s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧ readPubkey s' (lp + LegOff.market) = readPubkey s (lp + LegOff.market)) ∨
    (∃ mk mD, (mk, mD) ∈ mkts ∧ readPubkey s' (lp + LegOff.market) = mk ∧ s'.readU64 (lp + LegOff.marketId) = s.readU64 (mD + MktOff.marketId))) ∧
  (s.readU8 (lp + LegOff.active) ≠ 0 → (∀ mk mD, (mk, mD) ∈ mkts → readPubkey s (lp + LegOff.market) ≠ mk) → LegCoreEq lp s s')

structure SvmMultiMktStep (dData : Ptr) (mkts : List (Pubkey × Ptr)) (pPtrs : List Ptr) (s s' : SvmState) : Prop where
  bkt      : SvmMultiBktDelta dData (mkts.map Prod.snd) pPtrs s s'
  pnlLe    : ∀ mk mD, (mk, mD) ∈ mkts →
               sumListMap (fun f => svmMktPosPnlSum mk f s') pPtrs + (s.readU64 (mD + MktOff.totalPosPnl)).toNat ≤
               sumListMap (fun f => svmMktPosPnlSum mk f s) pPtrs + (s'.readU64 (mD + MktOff.totalPosPnl)).toNat
  pnlOther : ∀ mk, mk ∉ mkts.map Prod.fst → ∀ f ∈ pPtrs, svmMktPosPnlSum mk f s' = svmMktPosPnlSum mk f s
  lkLe     : ∀ f ∈ pPtrs, svmPflLockedSum f s' + (s.readU64 (f + PflOff.totalLockedMm)).toNat ≤
               svmPflLockedSum f s + (s'.readU64 (f + PflOff.totalLockedMm)).toNat
  nodup    : ∀ f ∈ pPtrs, LegsMidNodup f s → LegsMidNodup f s'
  slots    : ∀ f ∈ pPtrs, ∀ j < 8, SvmMultiSlotStep mkts f (UInt64.ofNat j) s s'
  midEq    : ∀ mk mD, (mk, mD) ∈ mkts → s'.readU64 (mD + MktOff.marketId) = s.readU64 (mD + MktOff.marketId)

theorem SvmMultiMktStep.refl (d : Ptr) (mkts : List (Pubkey × Ptr)) (p : List Ptr) (s : SvmState) (hZ : ∀ f ∈ p, SvmPflSlotsZeroClean f s) :
    SvmMultiMktStep d mkts p s s :=
  ⟨⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩, fun _ _ _ => Nat.le_refl _, fun _ _ _ _ => rfl, fun _ _ => Nat.le_refl _,
   fun _ _ h => h, fun f hf j hj => ⟨hZ f hf j hj, fun h => Or.inl ⟨h, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, fun _ _ _ => rfl⟩

theorem SvmMultiMktStep.zClean {d : Ptr} {mkts : List (Pubkey × Ptr)} {p : List Ptr} {s s' : SvmState}
    (h : SvmMultiMktStep d mkts p s s') : ∀ f ∈ p, SvmPflSlotsZeroClean f s' := fun f hf j hj => (h.slots f hf j hj).1

theorem SvmMultiMktStep.trans {d : Ptr} {mkts : List (Pubkey × Ptr)} {p : List Ptr} {s s1 s2 : SvmState}
    (_hNd : (mkts.map Prod.fst).Nodup) (_hInj : ∀ {mk m1 m2}, (mk, m1) ∈ mkts → (mk, m2) ∈ mkts → m1 = m2)
    (a : SvmMultiMktStep d mkts p s s1) (b : SvmMultiMktStep d mkts p s1 s2) : SvmMultiMktStep d mkts p s s2 := by
  refine ⟨⟨by have := a.bkt.1; have := b.bkt.1; omega, by have := a.bkt.2; have := b.bkt.2; omega,
      by have := a.bkt.3; have := b.bkt.3; omega, by have := a.bkt.4; have := b.bkt.4; omega,
      by have := a.bkt.5; have := b.bkt.5; omega⟩,
    fun mk mD hIn => by have := a.pnlLe mk mD hIn; have := b.pnlLe mk mD hIn; omega,
    fun mk hNot f hf => (b.pnlOther mk hNot f hf).trans (a.pnlOther mk hNot f hf),
    fun f hf => by have := a.lkLe f hf; have := b.lkLe f hf; omega,
    fun f hf hN => b.nodup f hf (a.nodup f hf hN),
    fun f hf j hj => ⟨(b.slots f hf j hj).1, fun hA2 => ?_, fun hA0 hNot => ?_⟩,
    fun mk mD hIn => (b.midEq mk mD hIn).trans (a.midEq mk mD hIn)⟩
  · rcases (b.slots f hf j hj).2.1 hA2 with ⟨hA1, hId2, hMk2⟩ | ⟨mk, mD, hIn, hMk2, hId2⟩
    · rcases (a.slots f hf j hj).2.1 hA1 with ⟨hA0, hId1, hMk1⟩ | ⟨mk, mD, hIn, hMk1, hId1⟩
      · exact Or.inl ⟨hA0, hId2.trans hId1, hMk2.trans hMk1⟩
      · exact Or.inr ⟨mk, mD, hIn, hMk2.trans hMk1, hId2.trans hId1⟩
    · exact Or.inr ⟨mk, mD, hIn, hMk2, hId2.trans (a.midEq mk mD hIn)⟩
  · have e1 := (a.slots f hf j hj).2.2 hA0 hNot
    have e2 := (b.slots f hf j hj).2.2 (by rw [e1.1]; exact hA0) (fun mk mD hm => by rw [e1.2.2.1]; exact hNot mk mD hm)
    exact ⟨e2.1.trans e1.1, e2.2.1.trans e1.2.1, e2.2.2.1.trans e1.2.2.1, e2.2.2.2.1.trans e1.2.2.2.1,
      e2.2.2.2.2.1.trans e1.2.2.2.2.1, e2.2.2.2.2.2.1.trans e1.2.2.2.2.2.1, e2.2.2.2.2.2.2.trans e1.2.2.2.2.2.2⟩

theorem nodup_map_inj {α β : Type} (l : List (α × β)) (hF : (l.map Prod.fst).Nodup) (hS : (l.map Prod.snd).Nodup) :
    (∀ {a b1 b2}, (a, b1) ∈ l → (a, b2) ∈ l → b1 = b2) ∧ (∀ {a1 a2 b}, (a1, b) ∈ l → (a2, b) ∈ l → a1 = a2) := by
  induction l with
  | nil => constructor <;> (intro _ _ _ h; cases h)
  | cons x xs ih =>
    rcases x with ⟨x1, x2⟩
    rw [List.map_cons, List.nodup_cons] at hF hS
    have hIh := ih hF.2 hS.2
    refine ⟨?_, ?_⟩
    · intro a b1 b2 h1 h2
      rcases List.mem_cons.mp h1 with h1' | h1'
      · rcases h1' with ⟨rfl, rfl⟩
        rcases List.mem_cons.mp h2 with h2' | h2'
        · cases h2'; rfl
        · exact absurd (List.mem_map.mpr ⟨(x1, b2), h2', rfl⟩) hF.1
      · rcases List.mem_cons.mp h2 with h2' | h2'
        · rcases h2' with ⟨rfl, rfl⟩
          exact absurd (List.mem_map.mpr ⟨(x1, b1), h1', rfl⟩) hF.1
        · exact hIh.1 h1' h2'
    · intro a1 a2 b h1 h2
      rcases List.mem_cons.mp h1 with h1' | h1'
      · rcases h1' with ⟨rfl, rfl⟩
        rcases List.mem_cons.mp h2 with h2' | h2'
        · cases h2'; rfl
        · exact absurd (List.mem_map.mpr ⟨(a2, x2), h2', rfl⟩) hS.1
      · rcases List.mem_cons.mp h2 with h2' | h2'
        · rcases h2' with ⟨rfl, rfl⟩
          exact absurd (List.mem_map.mpr ⟨(a1, x2), h1', rfl⟩) hS.1
        · exact hIh.2 h1' h2'

theorem SvmMktStep.embed {dData mData : Ptr} {mk : Pubkey} {mkts : List (Pubkey × Ptr)} {p : List Ptr} {s s' : SvmState}
    (hNdP : (mkts.map Prod.snd).Nodup) (hNdF : (mkts.map Prod.fst).Nodup) (hIn : (mk, mData) ∈ mkts)
    (hMidM : s'.readU64 (mData + MktOff.marketId) = s.readU64 (mData + MktOff.marketId))
    (hOthMkt : ∀ {mk' mD'} (o : Ptr), (mk', mD') ∈ mkts → mD' ≠ mData → o.toNat + 8 ≤ MktOff.size.toNat → s'.readU64 (mD' + o) = s.readU64 (mD' + o))
    (hK : SvmMktStep dData mData mk (s.readU64 (mData + MktOff.marketId)) p s s') : SvmMultiMktStep dData mkts p s s' := by
  have ⟨hInj1', hInj2'⟩ := nodup_map_inj mkts hNdF hNdP
  have hInj2 : ∀ {mk' mD'}, (mk', mD') ∈ mkts → mD' = mData → mk' = mk := fun hM' hEq => by subst hEq; exact hInj2' hM' hIn
  have hInj1 : ∀ {mk' mD'}, (mk', mD') ∈ mkts → mD' ≠ mData → mk' ≠ mk := fun hM' hNe hEq => hNe (by subst hEq; exact hInj1' hM' hIn)
  have hInM : mData ∈ mkts.map Prod.snd := List.mem_map.mpr ⟨(mk, mData), hIn, rfl⟩
  have hBktEq : ∀ (o : Ptr) (ho : o.toNat + 8 ≤ MktOff.size.toNat) (dOff : Ptr),
      (s'.readU64 (mData + o)).toNat + (s.readU64 (dData + dOff)).toNat = (s.readU64 (mData + o)).toNat + (s'.readU64 (dData + dOff)).toNat →
      sumListMap (fun m => (s'.readU64 (m + o)).toNat) (mkts.map Prod.snd) + (s.readU64 (dData + dOff)).toNat =
      sumListMap (fun m => (s.readU64 (m + o)).toNat) (mkts.map Prod.snd) + (s'.readU64 (dData + dOff)).toNat := fun o ho dOff hEq => by
    have hOth : ∀ m ∈ mkts.map Prod.snd, m ≠ mData → (s'.readU64 (m + o)).toNat = (s.readU64 (m + o)).toNat := fun m hm hne => by
      obtain ⟨⟨mk', mD'⟩, hMem, rfl⟩ := List.mem_map.mp hm; exact congrArg UInt64.toNat (hOthMkt o hMem hne ho)
    have hU := sumListMap_update_nodup (fun m => (s.readU64 (m + o)).toNat) (mkts.map Prod.snd) mData (s'.readU64 (mData + o)).toNat hNdP hInM
    have hC := sumListMap_congr (fun m => (s'.readU64 (m + o)).toNat)
      (fun m => if m = mData then (s'.readU64 (mData + o)).toNat else (s.readU64 (m + o)).toNat) (mkts.map Prod.snd)
      fun m hm => by by_cases he : m = mData <;> simp [he, hOth m hm]
    rw [hC]; omega
  have hOthMkPnl : ∀ mk' : Pubkey, mk' ≠ mk → ∀ f ∈ p, svmMktPosPnlSum mk' f s' = svmMktPosPnlSum mk' f s := fun mk' hNe f hf => by
    refine sumN_congr _ _ 8 fun j hj => ?_
    dsimp only; have hjU : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
    have hs := hK.slots f hf j hj
    change (if s'.readU8 (Program.legPtrAt f (UInt64.ofNat j) + LegOff.active) != 0 &&
          readPubkey s' (Program.legPtrAt f (UInt64.ofNat j) + LegOff.market) == mk'
        then (s'.readU64 (Program.legPtrAt f (UInt64.ofNat j) + LegOff.posPnl)).toNat else 0) =
      if s.readU8 (Program.legPtrAt f (UInt64.ofNat j) + LegOff.active) != 0 &&
          readPubkey s (Program.legPtrAt f (UInt64.ofNat j) + LegOff.market) == mk'
        then (s.readU64 (Program.legPtrAt f (UInt64.ofNat j) + LegOff.posPnl)).toNat else 0
    by_cases hA' : s'.readU8 (Program.legPtrAt f (UInt64.ofNat j) + LegOff.active) = 0
    · have hB' : (s'.readU8 (Program.legPtrAt f (UInt64.ofNat j) + LegOff.active) != 0) = false := by simp [hA']
      simp only [hB', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      by_cases hA : s.readU8 (Program.legPtrAt f (UInt64.ofNat j) + LegOff.active) = 0
      · have hB : (s.readU8 (Program.legPtrAt f (UInt64.ofNat j) + LegOff.active) != 0) = false := by simp [hA]
        simp only [hB, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      · by_cases hMk : readPubkey s (Program.legPtrAt f (UInt64.ofNat j) + LegOff.market) = mk
        · have hB : (readPubkey s (Program.legPtrAt f (UInt64.ofNat j) + LegOff.market) == mk') = false := beq_eq_false_iff_ne.mpr (by rw [hMk]; exact hNe.symm)
          simp only [hB, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        · exact absurd ((hs.2.2 hA hMk).1.symm.trans hA') hA
    · rcases hs.2.1 hA' with ⟨hA, _, hMk⟩ | ⟨_, hMk⟩
      · by_cases hMkPre : readPubkey s (Program.legPtrAt f (UInt64.ofNat j) + LegOff.market) = mk
        · have hB1 : (readPubkey s' (Program.legPtrAt f (UInt64.ofNat j) + LegOff.market) == mk') = false := beq_eq_false_iff_ne.mpr (by rw [hMk, hMkPre]; exact hNe.symm)
          have hB2 : (readPubkey s (Program.legPtrAt f (UInt64.ofNat j) + LegOff.market) == mk') = false := beq_eq_false_iff_ne.mpr (by rw [hMkPre]; exact hNe.symm)
          simp only [hB1, hB2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        · have c := hs.2.2 hA hMkPre; simp only [c.1, c.2.2.1, c.2.2.2.2.2.1]
      · have hB' : (readPubkey s' (Program.legPtrAt f (UInt64.ofNat j) + LegOff.market) == mk') = false := beq_eq_false_iff_ne.mpr (by rw [hMk]; exact hNe.symm)
        simp only [hB', Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hA : s.readU8 (Program.legPtrAt f (UInt64.ofNat j) + LegOff.active) = 0
        · have hB : (s.readU8 (Program.legPtrAt f (UInt64.ofNat j) + LegOff.active) != 0) = false := by simp [hA]
          simp only [hB, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        · by_cases hMkPre : readPubkey s (Program.legPtrAt f (UInt64.ofNat j) + LegOff.market) = mk
          · have hB : (readPubkey s (Program.legPtrAt f (UInt64.ofNat j) + LegOff.market) == mk') = false := beq_eq_false_iff_ne.mpr (by rw [hMkPre]; exact hNe.symm)
            simp only [hB, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          · exact absurd ((hs.2.2 hA hMkPre).2.2.1.symm.trans hMk) hMkPre
  refine ⟨⟨hBktEq MktOff.realizedPool (by decide) DexOff.totalResidual hK.bkt.1,
      hBktEq MktOff.insurance (by decide) DexOff.totalInsurance hK.bkt.2,
      hBktEq MktOff.buffer (by decide) DexOff.totalBuffer hK.bkt.3,
      hBktEq MktOff.rewardAccrued (by decide) DexOff.totalRewards hK.bkt.4, hK.bkt.5⟩,
    fun mk' mD' hMem => by
      by_cases hMd : mD' = mData
      · subst hMd; have he := hInj2 hMem rfl; subst he; exact hK.pnlLe
      · have hNe := hInj1 hMem hMd
        have hS := sumListMap_congr (fun f => svmMktPosPnlSum mk' f s') (fun f => svmMktPosPnlSum mk' f s) p (fun f hf => hOthMkPnl mk' hNe f hf)
        rw [hS, hOthMkt MktOff.totalPosPnl hMem hMd (by decide)]; exact Nat.le_refl _,
    fun mk' hNot f hf => hOthMkPnl mk' (fun h => hNot (h ▸ List.mem_map.mpr ⟨(mk, mData), hIn, rfl⟩)) f hf,
    hK.lkLe, hK.nodup,
    fun f hf j hj => ⟨(hK.slots f hf j hj).1, fun hA =>
      ((hK.slots f hf j hj).2.1 hA).elim Or.inl fun ⟨hId, hMk⟩ => Or.inr ⟨mk, mData, hIn, hMk, hId⟩,
      fun hA hNot => (hK.slots f hf j hj).2.2 hA (hNot mk mData hIn)⟩,
    fun mk' mD' hMem => by by_cases hMd : mD' = mData; subst hMd; exact hMidM; exact hOthMkt MktOff.marketId hMem hMd (by decide)⟩

private theorem legPtrAt_add_off {fData : Ptr} (hf : PflPtrValid fData) {j : Nat} (hj : j < 8) {o : UInt64} (ho : o.toNat ≤ 104) :
    Program.legPtrAt fData (UInt64.ofNat j) + o = fData + UInt64.ofNat (legOffNat j + o.toNat) := by
  have hj' : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
  have hL := legPtrAt_toNat hf hj'; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hL
  have hSz : PflOff.size.toNat = 976 := rfl; have hHdr : PflOff.headerSize.toNat = 144 := rfl; have hStr : PflOff.legStride.toNat = 104 := rfl
  have hNW := hf.2; unfold legOffNat; rw [hHdr, hStr]
  exact UInt64.toNat_inj.mp (by rw [u64_add_toNat_noWrap (by rw [hL]; omega), hL, u64_add_ofNat_toNat_noWrap (by omega)]; omega)

private theorem sumListMap_pair_map {α β γ : Type} (f : α → Nat) (g : γ → Nat) (phi : β → γ) (l : List (α × β))
    (h : ∀ a b, (a, b) ∈ l → f a = g (phi b)) :
    sumListMap f (l.map Prod.fst) = sumListMap g (l.map fun p => phi p.snd) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumListMap]
    rw [h x.1 x.2 (by simp), ih fun a b hab => h a b (by simp [hab])]

theorem svm_pfl_pre_bridge {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hND : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {p : ChainAcct} (hP : c.accts (metas[j]'hj).key = some p) (hSz : p.data.size = 976)
    {s : SvmState} (hAgree : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) PflOff.size x →
      s.mem x = (serializeTx c metas signers ix progId).mem x) :
    let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
    svmPflTotalCap fData s = (acctPflCapital p).toNat + (acctPflTotalLockedMm p).toNat ∧
    svmPflLockedSum fData s = pflLockedMmSumNat p ∧
    s.readU64 (fData + PflOff.totalLockedMm) = acctPflTotalLockedMm p ∧
    (∀ mk, svmMktPosPnlSum mk fData s = sumN (fun slotIdx =>
      if acctLegActive p slotIdx ≠ 0 ∧ acctLegMarket p slotIdx = mk then (acctLegPosPnl p slotIdx).toNat else 0) 8) ∧
    ((∀ idx < 8, acctLegActive p idx = 0 → acctLegSide p idx = SIDE_FLAT ∧ acctLegRawBasis p idx = 0 ∧ acctLegPosPnl p idx = 0 ∧ acctLegLockedMm p idx = 0) →
      SvmPflSlotsZeroClean fData s) ∧
    ((∀ i < 8, ∀ k < 8, acctLegActive p i ≠ 0 → acctLegActive p k ≠ 0 → acctLegMarketId p i = acctLegMarketId p k → i = k) →
      LegsMidNodup fData s) ∧
    (∀ idx < 8, s.readU8 (Program.legPtrAt fData (UInt64.ofNat idx) + LegOff.active) = acctLegActive p idx ∧
      s.readU8 (Program.legPtrAt fData (UInt64.ofNat idx) + LegOff.side) = acctLegSide p idx ∧
      s.readU64 (Program.legPtrAt fData (UInt64.ofNat idx) + LegOff.marketId) = acctLegMarketId p idx ∧
      readPubkey s (Program.legPtrAt fData (UInt64.ofNat idx) + LegOff.market) = acctLegMarket p idx) := by
  intro fData
  have hf : SpanValid fData PflOff.size := txSlot_spanValid progId hB hj hND hP (sz := PflOff.size) hSz
  have hSep : STACK_MEM_HI.toNat ≤ fData.toNat := Nat.le_trans (by decide) (txSlot_dataPtr_ge_accLo progId hB hj hND)
  have hfP : PflPtrValid fData := ⟨hSep, hf.2⟩
  have hHdrP : PflOff.headerSize.toNat = 144 := rfl; have hStrP : PflOff.legStride.toNat = 104 := rfl; have hSzP : PflOff.size.toNat = 976 := rfl
  have hRd64H : ∀ o : UInt64, o.toNat + 8 ≤ 976 → s.readU64 (fData + o) = byteArrayReadU64 p.data o.toNat := fun o ho => by
    rw [readU64_eq_of_memEqRange (hf.off_noWrap ho (by decide)).2.1 fun x hx => hAgree x (hf.inSpan_sub ho hx)]
    exact serializeTx_slot_readU64_at c metas signers ix progId hB hj hND hP o (by rw [hSz]; exact ho)
  have hL8 : ∀ idx < 8, ∀ o : UInt64, o.toNat < 104 →
      s.readU8 (Program.legPtrAt fData (UInt64.ofNat idx) + o) = byteArrayRead p.data (legOffNat idx + o.toNat) := fun idx hi o ho => by
    have hFit : legOffNat idx + o.toNat < 976 := by unfold legOffNat; rw [hHdrP, hStrP]; omega
    rw [legPtrAt_add_off hfP hi (by omega)]
    have hNW : (fData + UInt64.ofNat (legOffNat idx + o.toNat)).toNat = fData.toNat + (legOffNat idx + o.toNat) :=
      u64_add_ofNat_toNat_noWrap (by have := hf.2; omega)
    have hxIn : inSpan fData PflOff.size (fData + UInt64.ofNat (legOffNat idx + o.toNat)) :=
      ⟨by rw [hNW]; omega, by rw [hNW, hSzP]; omega⟩
    change s.mem _ = _; rw [hAgree _ hxIn]
    have hS := serializeTx_slot_readU8_at c metas signers ix progId hB hj hND hP (UInt64.ofNat (legOffNat idx + o.toNat))
      (by rw [hSz, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hFit)
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hS
  have hL64 : ∀ idx < 8, ∀ o : UInt64, o.toNat + 8 ≤ 104 →
      s.readU64 (Program.legPtrAt fData (UInt64.ofNat idx) + o) = byteArrayReadU64 p.data (legOffNat idx + o.toNat) := fun idx hi o ho => by
    have hFit : legOffNat idx + o.toNat + 8 ≤ 976 := by unfold legOffNat; rw [hHdrP, hStrP]; omega
    rw [legPtrAt_add_off hfP hi (by omega)]
    rw [readU64_eq_of_memEqRange (hf.off_noWrap (off := UInt64.ofNat (legOffNat idx + o.toNat)) (w := 8)
      (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hSzP]; change _ + 8 ≤ 976; exact hFit) (by decide)).2.1
      fun x hx => hAgree x (hf.inSpan_sub (off := UInt64.ofNat (legOffNat idx + o.toNat)) (w := 8)
        (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hSzP]; change _ + 8 ≤ 976; exact hFit) hx)]
    have hS := serializeTx_slot_readU64_at c metas signers ix progId hB hj hND hP (UInt64.ofNat (legOffNat idx + o.toNat))
      (by rw [hSz, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hFit)
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hS
  have hLPk : ∀ idx < 8, readPubkey s (Program.legPtrAt fData (UInt64.ofNat idx) + LegOff.market) = acctLegMarket p idx := fun idx hi => by
    have hMO : LegOff.market.toNat = 16 := rfl; have hFit : legOffNat idx + LegOff.market.toNat + 32 ≤ 976 := by unfold legOffNat; rw [hHdrP, hStrP, hMO]; omega
    rw [legPtrAt_add_off hfP hi (by decide)]
    rw [readPubkey_eq_of_memEqRange (hf.off_noWrap (off := UInt64.ofNat (legOffNat idx + LegOff.market.toNat)) (w := 32)
      (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hSzP]; change _ + 32 ≤ 976; exact hFit) (by decide)).2.1
      fun x hx => hAgree x (hf.inSpan_sub (off := UInt64.ofNat (legOffNat idx + LegOff.market.toNat)) (w := 32)
        (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hSzP]; change _ + 32 ≤ 976; exact hFit) hx)]
    have hS := serializeTx_slot_readPubkey_at c metas signers ix progId hB hj hND hP (UInt64.ofNat (legOffNat idx + LegOff.market.toNat))
      (by rw [hSz, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hFit)
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hS
  refine ⟨by unfold svmPflTotalCap acctPflCapital acctPflTotalLockedMm; rw [hRd64H PflOff.capital (by decide), hRd64H PflOff.totalLockedMm (by decide)],
    by unfold svmPflLockedSum pflLockedMmSumNat; exact sumN_congr _ _ 8 fun idx hi => by rw [hL64 idx hi LegOff.lockedMm (by decide)]; rfl,
    hRd64H PflOff.totalLockedMm (by decide),
    fun mk => sumN_congr _ _ 8 (fun idx hi => by
      change (if (s.readU8 (Program.legPtrAt fData (UInt64.ofNat idx) + LegOff.active) != 0 &&
            readPubkey s (Program.legPtrAt fData (UInt64.ofNat idx) + LegOff.market) == mk)
          then (s.readU64 (Program.legPtrAt fData (UInt64.ofNat idx) + LegOff.posPnl)).toNat else 0) =
        if acctLegActive p idx ≠ 0 ∧ acctLegMarket p idx = mk then (acctLegPosPnl p idx).toNat else 0
      rw [hL8 idx hi LegOff.active (by decide), hLPk idx hi, hL64 idx hi LegOff.posPnl (by decide)]
      change (if (acctLegActive p idx != 0 && (acctLegMarket p idx == mk)) then (acctLegPosPnl p idx).toNat else 0) = _
      by_cases hA : acctLegActive p idx = 0 <;> by_cases hM : acctLegMarket p idx = mk <;> simp [hA, hM]),
    fun hZ idx hi hA => by
      rw [hL8 idx hi LegOff.active (by decide)] at hA
      rw [hL8 idx hi LegOff.side (by decide), hL64 idx hi LegOff.rawBasis (by decide), hL64 idx hi LegOff.posPnl (by decide), hL64 idx hi LegOff.lockedMm (by decide)]
      exact hZ idx hi hA,
    fun hNd i hi k hk hAi hAk hEq => by
      rw [hL8 i hi LegOff.active (by decide)] at hAi; rw [hL8 k hk LegOff.active (by decide)] at hAk
      rw [hL64 i hi LegOff.marketId (by decide), hL64 k hk LegOff.marketId (by decide)] at hEq
      exact hNd i hi k hk hAi hAk hEq,
    fun idx hi => ⟨hL8 idx hi LegOff.active (by decide), hL8 idx hi LegOff.side (by decide), hL64 idx hi LegOff.marketId (by decide), hLPk idx hi⟩⟩

private theorem commitTx_multi_pflStruct
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (hAllId : ChainAllMktsIdInv df c) (hStr : ChainAllPflStructInv df c)
    {jD : Nat} (hjD : jD < metas.length) (_hNDD : ((txAccSpecs c metas signers)[jD]'(by rw [txAccSpecs_length]; exact hjD)).isDup = false)
    {dPre d' : ChainAcct} (hDPre : c.accts df.dexKey = some dPre) (hLiveD : isLiveDexAcct df.percProgId dPre)
    (mkts pfls : List (Pubkey × Nat))
    (hMktsOk : ∀ mk jM, (mk, jM) ∈ mkts → ∃ hjM : jM < metas.length, jM ≠ jD ∧
      ((txAccSpecs c metas signers)[jM]'(by rw [txAccSpecs_length]; exact hjM)).isDup = false ∧
      metaIsWritable metas mk = true ∧ (metas[jM]'hjM).key = mk ∧
      ∃ mPre, c.accts mk = some mPre ∧ isLiveMktAcct df.percProgId mPre ∧ acctMktDex mPre = df.dexKey)
    (hPflsOk : ∀ pk jP, (pk, jP) ∈ pfls → ∃ hjP : jP < metas.length, jP ≠ jD ∧ jP ∉ mkts.map Prod.snd ∧
      ((txAccSpecs c metas signers)[jP]'(by rw [txAccSpecs_length]; exact hjP)).isDup = false ∧
      metaIsWritable metas pk = true ∧ (metas[jP]'hjP).key = pk ∧
      ∃ pPre, c.accts pk = some pPre ∧ isLivePflAcct df.percProgId pPre ∧ acctPflDex pPre = df.dexKey)
    {s0 sPost : SvmState}
    (hAgree0 : (∀ mk jM, (mk, jM) ∈ mkts → ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM)) MktOff.size x →
        s0.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
      (∀ pk jP, (pk, jP) ∈ pfls → ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)) PflOff.size x →
        s0.mem x = (serializeTx c metas signers ix df.percProgId).mem x))
    (hMeta : ∀ (j : Nat) (_hj : j < metas.length), (j = jD ∨ j ∈ mkts.map Prod.snd ∨ j ∈ pfls.map Prod.snd) →
      ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hStep : SvmMultiMktStep (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD))
      (mkts.map fun p => (p.1, AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)))
      (pfls.map fun p => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)) s0 sPost)
    (hD' : (commitTx c metas signers sPost).accts df.dexKey = some d') (hLiveD' : isLiveDexAcct df.percProgId d')
    (hDNxt' : acctDexNextMarketId d' = acctDexNextMarketId dPre)
    (hMPost : ∀ mk jM, (mk, jM) ∈ mkts → ∃ mPre mPost, c.accts mk = some mPre ∧ isLiveMktAcct df.percProgId mPre ∧ acctMktDex mPre = df.dexKey ∧
      (commitTx c metas signers sPost).accts mk = some mPost ∧ isLiveMktAcct df.percProgId mPost ∧ acctMktDex mPost = df.dexKey ∧ acctMktMarketId mPost = acctMktMarketId mPre)
    (_hPPost : ∀ pk jP, (pk, jP) ∈ pfls → ∃ pPre pPost, c.accts pk = some pPre ∧ isLivePflAcct df.percProgId pPre ∧ acctPflDex pPre = df.dexKey ∧
      (commitTx c metas signers sPost).accts pk = some pPost ∧ isLivePflAcct df.percProgId pPost ∧ acctPflDex pPost = df.dexKey)
    (hMBack : ∀ mk m', (commitTx c metas signers sPost).accts mk = some m' → isLiveMktAcct df.percProgId m' → acctMktDex m' = df.dexKey →
      ∃ mPre, c.accts mk = some mPre ∧ isLiveMktAcct df.percProgId mPre ∧ acctMktDex mPre = df.dexKey ∧ acctMktMarketId m' = acctMktMarketId mPre)
    (hMFwd : ∀ mk mPre, c.accts mk = some mPre → isLiveMktAcct df.percProgId mPre → acctMktDex mPre = df.dexKey →
      ∃ mPost, (commitTx c metas signers sPost).accts mk = some mPost ∧ isLiveMktAcct df.percProgId mPost ∧ acctMktDex mPost = df.dexKey ∧ acctMktMarketId mPost = acctMktMarketId mPre)
    (hClean : ∀ k a, k ≠ df.dexKey → k ∉ mkts.map Prod.fst → k ∉ pfls.map Prod.fst →
      (c.accts k = some a → a.owner = df.percProgId → (commitTx c metas signers sPost).accts k = some a) ∧
      ((commitTx c metas signers sPost).accts k = some a → a.owner = df.percProgId → (acctMagic a = MAGIC_MARKET ∨ acctMagic a = MAGIC_PORTFOLIO) → c.accts k = some a)) :
    ChainAllPflStructInv df (commitTx c metas signers sPost) := by
  let c' := commitTx c metas signers sPost
  let mPtrs := mkts.map fun p => (p.1, AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2))
  let pPtrs := pfls.map fun p => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)
  obtain ⟨d0, hD0, _, _, hIdRng, hIdInj⟩ := hAllId; rw [hDPre] at hD0; cases hD0
  intro pk p' hP' hLP' hDP'
  by_cases hIn : pk ∈ pfls.map Prod.fst
  · obtain ⟨⟨pk0, jP⟩, hMem, hEqPk⟩ := List.mem_map.mp hIn; change pk0 = pk at hEqPk; subst hEqPk
    obtain ⟨hjP, _, _, hndP, hWrtP, hKeyP, pPre, hGetP, hLP, hDP⟩ := hPflsOk pk0 jP hMem
    obtain ⟨pPost, hPostP, _, _, _, hPByte, _, _, hPU64, hPPk⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId sPost
      pk0 pPre hB hGetP jP hjP hKeyP hndP hWrtP (fun x hx => hMeta jP hjP (Or.inr (Or.inr (List.mem_map.mpr ⟨(pk0, jP), hMem, rfl⟩))) x (Or.inl hx))
      (fun x hx => hMeta jP hjP (Or.inr (Or.inr (List.mem_map.mpr ⟨(pk0, jP), hMem, rfl⟩))) x (Or.inr hx))
    rw [hPostP] at hP'; cases hP'
    let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)
    have hfIn : fData ∈ pPtrs := List.mem_map.mpr ⟨(pk0, jP), hMem, rfl⟩
    have hPreS := svm_pfl_pre_bridge hB hjP hndP (hKeyP ▸ hGetP) hLP.2.1 (hAgree0.2 pk0 jP hMem)
    have hPS := hStr pk0 pPre hGetP hLP hDP
    have hpV := txSlot_spanValid df.percProgId hB hjP hndP (hKeyP ▸ hGetP) (sz := PflOff.size) hLP.2.1
    have hfPV : PflPtrValid fData := ⟨Nat.le_trans (by decide) (txSlot_dataPtr_ge_accLo df.percProgId hB hjP hndP), hpV.2⟩
    have hSzP : PflOff.size.toNat = 976 := rfl; have hHdrP : PflOff.headerSize.toNat = 144 := rfl; have hStrP : PflOff.legStride.toNat = 104 := rfl
    have hMax8 : MAX_LEGS.toNat = 8 := rfl
    have hP'Rd8 : ∀ idx < 8, ∀ o : UInt64, o.toNat < 104 →
        byteArrayRead p'.data (legOffNat idx + o.toNat) = sPost.readU8 (Program.legPtrAt fData (UInt64.ofNat idx) + o) := fun idx hi o ho => by
      have hFit : legOffNat idx + o.toNat < 976 := by unfold legOffNat; rw [hHdrP, hStrP]; omega
      rw [hPByte _ (by rw [hLP.2.1, hSzP]; exact hFit), ← legPtrAt_add_off hfPV hi (by omega)]; rfl
    have hP'Rd64 : ∀ idx < 8, ∀ o : UInt64, o.toNat + 8 ≤ 104 →
        byteArrayReadU64 p'.data (legOffNat idx + o.toNat) = sPost.readU64 (Program.legPtrAt fData (UInt64.ofNat idx) + o) := fun idx hi o ho => by
      have hFit : legOffNat idx + o.toNat + 8 ≤ 976 := by unfold legOffNat; rw [hHdrP, hStrP]; omega
      rw [hPU64 _ (by rw [hLP.2.1, hSzP]; exact hFit), ← legPtrAt_add_off hfPV hi (by omega)]
    have hP'Pk : ∀ idx < 8, acctLegMarket p' idx = readPubkey sPost (Program.legPtrAt fData (UInt64.ofNat idx) + LegOff.market) := fun idx hi => by
      have hMO : LegOff.market.toNat = 16 := rfl; have hFit : legOffNat idx + LegOff.market.toNat + 32 ≤ 976 := by unfold legOffNat; rw [hHdrP, hStrP, hMO]; omega
      unfold acctLegMarket; rw [hPPk _ (by rw [hLP.2.1, hSzP]; exact hFit), ← legPtrAt_add_off hfPV hi (by decide)]
    have hTLk' : acctPflTotalLockedMm p' = sPost.readU64 (fData + PflOff.totalLockedMm) := by
      unfold acctPflTotalLockedMm; rw [hPU64 PflOff.totalLockedMm.toNat (by rw [hLP.2.1]; decide), UInt64.ofNat_toNat]
    have hLkSum' : pflLockedMmSumNat p' = svmPflLockedSum fData sPost := by
      unfold pflLockedMmSumNat svmPflLockedSum
      exact sumN_congr _ _ 8 fun idx hi => by unfold acctLegLockedMm; rw [hP'Rd64 idx hi LegOff.lockedMm (by decide)]
    have hLk := hStep.lkLe fData hfIn
    rw [← hLkSum', hPreS.2.1, congrArg UInt64.toNat hPreS.2.2.1, ← congrArg UInt64.toNat hTLk'] at hLk
    have hPS1 := hPS.1
    refine ⟨by omega,
      fun j hj hA0 => by
        have hA0' : sPost.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.active) = 0 := by
          unfold acctLegActive at hA0; rw [hP'Rd8 j hj LegOff.active (by decide)] at hA0; exact hA0
        have hz := (hStep.slots fData hfIn j hj).1 hA0'
        unfold acctLegSide acctLegRawBasis acctLegPosPnl acctLegLockedMm
        rw [hP'Rd8 j hj LegOff.side (by decide), hP'Rd64 j hj LegOff.rawBasis (by decide),
            hP'Rd64 j hj LegOff.posPnl (by decide), hP'Rd64 j hj LegOff.lockedMm (by decide)]; exact hz,
      fun j hj hAct => ?_⟩
    have hActS : sPost.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.active) ≠ 0 := by
      unfold acctLegActive at hAct; rw [hP'Rd8 j hj LegOff.active (by decide)] at hAct; exact hAct
    have hNdPost := hStep.nodup fData hfIn (hPreS.2.2.2.2.2.1 fun i hi k hk hAi hAk hEq => (hPS.2.2 k (by omega) hAk).2.1 i (by omega) hAi hEq)
    have hUniq : ∀ i < 8, acctLegActive p' i ≠ 0 → acctLegMarketId p' i = acctLegMarketId p' j → i = j := fun i hi hAi hEq => by
      unfold acctLegActive at hAi; rw [hP'Rd8 i hi LegOff.active (by decide)] at hAi
      unfold acctLegMarketId at hEq; rw [hP'Rd64 i hi LegOff.marketId (by decide), hP'Rd64 j hj LegOff.marketId (by decide)] at hEq
      exact hNdPost i hi j hj hAi hActS hEq
    have hPostId : acctLegMarketId p' j = sPost.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.marketId) := by
      unfold acctLegMarketId; rw [hP'Rd64 j hj LegOff.marketId (by decide)]
    have hPostMk : acctLegMarket p' j = readPubkey sPost (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.market) := hP'Pk j hj
    have hByMkt : ∀ {mk0 : Pubkey} {m0 : ChainAcct}, c.accts mk0 = some m0 → isLiveMktAcct df.percProgId m0 → acctMktDex m0 = df.dexKey →
        acctLegMarket p' j = mk0 → acctLegMarketId p' j = acctMktMarketId m0 →
        (∃ d, c'.accts df.dexKey = some d ∧ (acctLegMarketId p' j).toNat < (acctDexNextMarketId d).toNat) ∧
        (∀ mk m', c'.accts mk = some m' → isLiveMktAcct df.percProgId m' → acctMktDex m' = df.dexKey → acctLegMarketId p' j = acctMktMarketId m' → acctLegMarket p' j = mk) ∧
        (∀ mk m', c'.accts mk = some m' → isLiveMktAcct df.percProgId m' → acctMktDex m' = df.dexKey → acctLegMarket p' j = mk → acctLegMarketId p' j = acctMktMarketId m') := by
      intro mk0 m0 hM0 hLM0 hDM0 hEqMk hEqId
      have ⟨m0', hM0', hLM0', hDM0', hIdEq0⟩ := hMFwd mk0 m0 hM0 hLM0 hDM0
      refine ⟨⟨d', hD', by rw [hDNxt', hEqId]; exact (hIdRng mk0 m0 hM0 hLM0 hDM0).2⟩,
        fun mk m' hM' hLM' hDM' hIdM' => by
          obtain ⟨mPre', hPre', hLPre', hDPre', hIdPre'⟩ := hMBack mk m' hM' hLM' hDM'
          exact hEqMk.trans (hIdInj mk0 mk m0 mPre' hM0 hLM0 hDM0 hPre' hLPre' hDPre' (hEqId.symm.trans (hIdM'.trans hIdPre'))),
        fun mk m' hM' _ _ hMkEq => by rw [← hMkEq, hEqMk, hM0'] at hM'; cases hM'; exact hEqId.trans hIdEq0.symm⟩
    rcases (hStep.slots fData hfIn j hj).2.1 hActS with ⟨hAct0, hIdEq, hMkEq⟩ | ⟨mk, mD, hInM, hMkEq, hIdEq⟩
    · have hPreF := hPreS.2.2.2.2.2.2 j hj
      have hAct0P : acctLegActive pPre j ≠ 0 := by rw [← hPreF.1]; exact hAct0
      have hId0 : acctLegMarketId p' j = acctLegMarketId pPre j := hPostId.trans (hIdEq.trans hPreF.2.2.1)
      have hMk0 : acctLegMarket p' j = acctLegMarket pPre j := hPostMk.trans (hMkEq.trans hPreF.2.2.2)
      have hS0 := hPS.2.2 j hj hAct0P
      obtain ⟨a, hA, hCase⟩ := hS0.2.2.1
      rcases hCase with ⟨hLA, hDA, hIdA⟩ | ⟨hClA, hSideFl⟩
      · have ⟨mPostA, hPostA, hLA', hDA', hIdA'⟩ := hMFwd _ a hA hLA hDA
        have hAll3 := hByMkt hA hLA hDA hMk0 (hId0.trans hIdA)
        exact ⟨hAll3.1, hUniq, ⟨mPostA, hMk0 ▸ hPostA, Or.inl ⟨hLA', hDA', hId0.trans (hIdA.trans hIdA'.symm)⟩⟩, hAll3.2.1, hAll3.2.2⟩
      · have hNotIn : ∀ mk' mD', (mk', mD') ∈ mPtrs → acctLegMarket pPre j ≠ mk' := fun mk' mD' hMm hEq => by
          obtain ⟨⟨mk1, jM'⟩, hMem', hPair⟩ := List.mem_map.mp hMm
          rcases Prod.mk.inj hPair with ⟨rfl, _⟩
          obtain ⟨_, _, _, _, _, m', hM', hLM', _⟩ := hMktsOk mk1 jM' hMem'
          dsimp only at hEq hM'; rw [← hEq, hA] at hM'; cases hM'; exact absurd (hClA.2.2.symm.trans hLM'.2.2) (by decide)
        have hCore := (hStep.slots fData hfIn j hj).2.2 hAct0 (fun mk' mD' hm => by rw [hPreF.2.2.2]; exact hNotIn mk' mD' hm)
        have hSidePost : acctLegSide p' j = SIDE_FLAT := by
          unfold acctLegSide; rw [hP'Rd8 j hj LegOff.side (by decide), hCore.2.1, hPreF.2.1]; exact hSideFl
        have hClA' : c'.accts (acctLegMarket p' j) = some a := by
          rw [hMk0]; exact (hClean _ a (fun h => by rw [h, hDPre] at hA; cases hA; exact isLiveDexAcct_not_closed hLiveD hClA)
            (fun hIn' => by obtain ⟨⟨mk', jM'⟩, hMem', hEq'⟩ := List.mem_map.mp hIn'; change mk' = acctLegMarket pPre j at hEq'; obtain ⟨_, _, _, _, _, m', hM', hLM', _⟩ := hMktsOk mk' jM' hMem'; rw [hEq', hA] at hM'; cases hM'; exact absurd (hClA.2.2.symm.trans hLM'.2.2) (by decide))
            (fun hIn' => by obtain ⟨⟨pk', jP'⟩, hMem', hEq'⟩ := List.mem_map.mp hIn'; change pk' = acctLegMarket pPre j at hEq'; obtain ⟨_, _, _, _, _, _, p0', hP0', hLP0', _⟩ := hPflsOk pk' jP' hMem'; rw [hEq', hA] at hP0'; cases hP0'; exact absurd (hClA.2.2.symm.trans hLP0'.2.2) (by decide))).1 hA hClA.1
        obtain ⟨d0', hd0', hIdLt⟩ := hS0.1
        rw [hDPre] at hd0'; cases hd0'
        refine ⟨⟨d', hD', by rw [hDNxt', hId0]; exact hIdLt⟩, hUniq, ⟨a, hClA', Or.inr ⟨hClA, hSidePost⟩⟩,
          fun mk m' hM' hLM' hDM' hIdEq' => by
            obtain ⟨mPre', hPre', hLPre', hDPre', hIdPre'⟩ := hMBack mk m' hM' hLM' hDM'
            exact hMk0.trans (hS0.2.2.2.1 mk mPre' hPre' hLPre' hDPre' (hId0.symm.trans (hIdEq'.trans hIdPre'))),
          fun mk m' hM' hLM' hDM' hMkEq' => by
            obtain ⟨mPre', hPre', hLPre', hDPre', hIdPre'⟩ := hMBack mk m' hM' hLM' hDM'
            exact hId0.trans ((hS0.2.2.2.2 mk mPre' hPre' hLPre' hDPre' (hMk0.symm.trans hMkEq')).trans hIdPre'.symm)⟩
    · obtain ⟨⟨mk0, jM0⟩, hMem0, hPair⟩ := List.mem_map.mp hInM; cases hPair
      obtain ⟨hjM0, _, hndM0, _, hKeyM0, mPre0, hGetM0, hLM0, hDM0⟩ := hMktsOk mk0 jM0 hMem0
      have hmV0 := txSlot_spanValid df.percProgId hB hjM0 hndM0 (hKeyM0 ▸ hGetM0) (sz := MktOff.size) hLM0.2.1
      have hMidM0 : s0.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM0) + MktOff.marketId) = acctMktMarketId mPre0 := by
        rw [readU64_eq_of_memEqRange (hmV0.off_noWrap (off := MktOff.marketId) (w := 8) (by decide) (by decide)).2.1
          fun x hx => hAgree0.1 mk0 jM0 hMem0 x (hmV0.inSpan_sub (by decide) hx)]
        unfold acctMktMarketId
        simpa [hKeyM0] using serializeTx_slot_readU64_at c metas signers ix df.percProgId hB hjM0 hndM0 (hKeyM0 ▸ hGetM0) MktOff.marketId (by rw [hLM0.2.1]; decide)
      have ⟨mPost0, hPost0, hLM0', hDM0', hIdEq0⟩ := hMFwd mk0 mPre0 hGetM0 hLM0 hDM0
      have hMk0 : acctLegMarket p' j = mk0 := hPostMk.trans hMkEq
      have hAll3 := hByMkt hGetM0 hLM0 hDM0 hMk0 (hPostId.trans (hIdEq.trans hMidM0))
      exact ⟨hAll3.1, hUniq, ⟨mPost0, hMk0 ▸ hPost0, Or.inl ⟨hLM0', hDM0', hPostId.trans (hIdEq.trans (hMidM0.trans hIdEq0.symm))⟩⟩, hAll3.2.1, hAll3.2.2⟩
  · have hNeD : pk ≠ df.dexKey := fun h => by subst h; rw [hD'] at hP'; cases hP'; exact isLiveDexAcct_not_pfl hLiveD' hLP'
    have hNotM : pk ∉ mkts.map Prod.fst := fun hM => by
      obtain ⟨⟨mk0, jM⟩, hMem, rfl⟩ := List.mem_map.mp hM
      obtain ⟨_, mPost, _, _, _, hPostM, hLM', _⟩ := hMPost mk0 jM hMem
      rw [hPostM] at hP'; cases hP'; exact isLiveMktAcct_not_pfl hLM' hLP'
    have hPreP := (hClean pk p' hNeD hNotM hIn).2 hP' hLP'.1 (Or.inr hLP'.2.2)
    have hPS := hStr pk p' hPreP hLP' hDP'
    refine ⟨hPS.1, hPS.2.1, fun j hj hAct => ?_⟩
    have hS0 := hPS.2.2 j hj hAct
    obtain ⟨d0', hd0', hIdLt⟩ := hS0.1; rw [hDPre] at hd0'; cases hd0'
    refine ⟨⟨d', hD', by rw [hDNxt']; exact hIdLt⟩, hS0.2.1, ?_,
      fun mk m' hM' hLM' hDM' hIdEq => by
        obtain ⟨mPre', hPre', hLPre', hDPre', hIdPre'⟩ := hMBack mk m' hM' hLM' hDM'
        exact hS0.2.2.2.1 mk mPre' hPre' hLPre' hDPre' (hIdEq.trans hIdPre'),
      fun mk m' hM' hLM' hDM' hMkEq => by
        obtain ⟨mPre', hPre', hLPre', hDPre', hIdPre'⟩ := hMBack mk m' hM' hLM' hDM'
        exact (hS0.2.2.2.2 mk mPre' hPre' hLPre' hDPre' hMkEq).trans hIdPre'.symm⟩
    obtain ⟨a, hA, hCase⟩ := hS0.2.2.1
    rcases hCase with ⟨hLA, hDA, hIdA⟩ | ⟨hClA, hSideFl⟩
    · have ⟨mPostA, hPostA, hLA', hDA', hIdA'⟩ := hMFwd _ a hA hLA hDA
      exact ⟨mPostA, hPostA, Or.inl ⟨hLA', hDA', hIdA.trans hIdA'.symm⟩⟩
    · have hClA' : c'.accts (acctLegMarket p' j) = some a := (hClean _ a
        (fun h => by rw [h, hDPre] at hA; cases hA; exact isLiveDexAcct_not_closed hLiveD hClA)
        (fun hIn' => by obtain ⟨⟨mk', jM'⟩, hMem', hEq'⟩ := List.mem_map.mp hIn'; change mk' = acctLegMarket p' j at hEq'; obtain ⟨_, _, _, _, _, m', hM', hLM', _⟩ := hMktsOk mk' jM' hMem'; rw [hEq', hA] at hM'; cases hM'; exact absurd (hClA.2.2.symm.trans hLM'.2.2) (by decide))
        (fun hIn' => by obtain ⟨⟨pk', jP'⟩, hMem', hEq'⟩ := List.mem_map.mp hIn'; change pk' = acctLegMarket p' j at hEq'; obtain ⟨_, _, _, _, _, _, p0', hP0', hLP0', _⟩ := hPflsOk pk' jP' hMem'; rw [hEq', hA] at hP0'; cases hP0'; exact absurd (hClA.2.2.symm.trans hLP0'.2.2) (by decide))).1 hA hClA.1
      exact ⟨a, hClA', Or.inr ⟨hClA, hSideFl⟩⟩

private theorem nat_delta_le (x0 x1 s0 s1 p0 p1 : Nat)
    (h1 : x1 + s0 = x0 + s1) (h2 : s1 + p0 ≤ s0 + p1) (h3 : x0 ≤ p0) : x1 ≤ p1 := by omega

private theorem commitTx_multi_bktSum
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {s0 sPost : SvmState}
    {mktKeys : List Pubkey} (hNdMK : mktKeys.Nodup) (hMKOk : ∀ k ∈ mktKeys, ∃ a, c.accts k = some a ∧ a.owner = df.percProgId ∧ acctMagic a ≠ 0)
    (hB : AgaveTxBounds c metas signers ix) {jD : Nat} (hjD : jD < metas.length)
    (hNDD : ((txAccSpecs c metas signers)[jD]'(by rw [txAccSpecs_length]; exact hjD)).isDup = false)
    (hKeyD : (metas[jD]'hjD).key = df.dexKey) {dPre d' : ChainAcct}
    (hDPre : c.accts df.dexKey = some dPre) (hLiveD : isLiveDexAcct df.percProgId dPre)
    (hD' : (commitTx c metas signers sPost).accts df.dexKey = some d') (hLiveD' : isLiveDexAcct df.percProgId d')
    (hDU64' : ∀ off, off + 8 ≤ dPre.data.size → byteArrayReadU64 d'.data off = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD) + UInt64.ofNat off))
    (mkts pfls : List (Pubkey × Nat)) (hNdMF : (mkts.map Prod.fst).Nodup)
    (hMSub : ∀ mk ∈ mkts.map Prod.fst, mk ∈ mktKeys)
    (hMktsOk : ∀ mk jM, (mk, jM) ∈ mkts → ∃ hjM : jM < metas.length, jM ≠ jD ∧
      ((txAccSpecs c metas signers)[jM]'(by rw [txAccSpecs_length]; exact hjM)).isDup = false ∧
      metaIsWritable metas mk = true ∧ (metas[jM]'hjM).key = mk ∧
      ∃ mPre, c.accts mk = some mPre ∧ isLiveMktAcct df.percProgId mPre ∧ acctMktDex mPre = df.dexKey)
    (hMPost : ∀ mk jM, (mk, jM) ∈ mkts → ∃ mPre mPost, c.accts mk = some mPre ∧ isLiveMktAcct df.percProgId mPre ∧ acctMktDex mPre = df.dexKey ∧
      (commitTx c metas signers sPost).accts mk = some mPost ∧ isLiveMktAcct df.percProgId mPost ∧ acctMktDex mPost = df.dexKey ∧ acctMktMarketId mPost = acctMktMarketId mPre)
    (hPPost : ∀ pk jP, (pk, jP) ∈ pfls → ∃ pPre pPost, c.accts pk = some pPre ∧ isLivePflAcct df.percProgId pPre ∧ acctPflDex pPre = df.dexKey ∧
      (commitTx c metas signers sPost).accts pk = some pPost ∧ isLivePflAcct df.percProgId pPost ∧ acctPflDex pPost = df.dexKey)
    (hAgree0D : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD)) DexOff.size x →
      s0.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hAgree0M : ∀ mk jM, (mk, jM) ∈ mkts → ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM)) MktOff.size x →
      s0.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hMetaM : ∀ mk jM, (mk, jM) ∈ mkts → ∀ _hjM : jM < metas.length, ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM) x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hClean : ∀ k a, k ≠ df.dexKey → k ∉ mkts.map Prod.fst → k ∉ pfls.map Prod.fst →
      (c.accts k = some a → a.owner = df.percProgId → (commitTx c metas signers sPost).accts k = some a) ∧
      ((commitTx c metas signers sPost).accts k = some a → a.owner = df.percProgId → (acctMagic a = MAGIC_MARKET ∨ acctMagic a = MAGIC_PORTFOLIO) → c.accts k = some a))
    (fM : ChainAcct → UInt64) (mO dO : Ptr) (hmO : mO.toNat + 8 ≤ 464) (hdO : dO.toNat + 8 ≤ 136)
    (hBktEq : sumListMap (fun m => (sPost.readU64 (m + mO)).toNat) (mkts.map fun p => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)) +
        (s0.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD) + dO)).toNat =
      sumListMap (fun m => (s0.readU64 (m + mO)).toNat) (mkts.map fun p => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)) +
        (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD) + dO)).toNat)
    (hfM : ∀ m, (fM m).toNat = (byteArrayReadU64 m.data mO.toNat).toNat)
    (hPreLe : sumListMap (mktBucketNat df fM c) mktKeys ≤ (byteArrayReadU64 dPre.data dO.toNat).toNat) :
    sumListMap (mktBucketNat df fM (commitTx c metas signers sPost)) mktKeys ≤ (byteArrayReadU64 d'.data dO.toNat).toNat := by
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD)
  let c' := commitTx c metas signers sPost
  let mPtrs := mkts.map fun p => (p.1, AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2))
  have hdV := txSlot_spanValid df.percProgId hB hjD hNDD (hKeyD ▸ hDPre) (sz := DexOff.size) hLiveD.2.1
  have hSzD : DexOff.size.toNat = 136 := rfl
  have hPre0D : (s0.readU64 (dData + dO)).toNat = (byteArrayReadU64 dPre.data dO.toNat).toNat := by
    rw [readU64_eq_of_memEqRange (hdV.off_noWrap (off := dO) (w := 8) (by rw [hSzD]; exact hdO) (by decide)).2.1
      fun x hx => hAgree0D x (hdV.inSpan_sub (by rw [hSzD]; exact hdO) hx),
      serializeTx_slot_readU64_at c metas signers ix df.percProgId hB hjD hNDD (hKeyD ▸ hDPre) dO (by rw [hLiveD.2.1, hSzD]; exact hdO)]
  have hPostD' : (byteArrayReadU64 d'.data dO.toNat).toNat = (sPost.readU64 (dData + dO)).toNat := by
    rw [hDU64' dO.toNat (by rw [hLiveD.2.1, hSzD]; exact hdO), UInt64.ofNat_toNat]
  have hDiff := sumListMap_update_diff (mktBucketNat df fM c) (mktBucketNat df fM c') mktKeys (mkts.map Prod.fst) hNdMK hNdMF hMSub fun k hk hNot => by
    by_cases hKD : k = df.dexKey
    · subst hKD; have b0 : isLiveDexMktBool df dPre = false := Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_mkt hLiveD (isLiveDexMktBool_eq_true_iff.mp h).1
      have b1 : isLiveDexMktBool df d' = false := Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_mkt hLiveD' (isLiveDexMktBool_eq_true_iff.mp h).1
      unfold mktBucketNat; rw [hDPre, hD']; simp [b0, b1]
    · by_cases hKP : k ∈ pfls.map Prod.fst
      · obtain ⟨⟨pk0, jP⟩, hMemP, rfl⟩ := List.mem_map.mp hKP
        obtain ⟨pPre, pPost, hGetP, hLP, _, hPostP, hLP', _⟩ := hPPost pk0 jP hMemP
        have b0 : isLiveDexMktBool df pPre = false := Bool.eq_false_iff.mpr fun h => isLiveMktAcct_not_pfl (isLiveDexMktBool_eq_true_iff.mp h).1 hLP
        have b1 : isLiveDexMktBool df pPost = false := Bool.eq_false_iff.mpr fun h => isLiveMktAcct_not_pfl (isLiveDexMktBool_eq_true_iff.mp h).1 hLP'
        unfold mktBucketNat; rw [hGetP, hPostP]; simp [b0, b1]
      · obtain ⟨a, hA, hOwn, _⟩ := hMKOk k hk
        unfold mktBucketNat; rw [(hClean k a hKD hNot hKP).1 hA hOwn, hA]
  have hPreM : sumListMap (mktBucketNat df fM c) (mkts.map Prod.fst) =
      sumListMap (fun m => (s0.readU64 (m + mO)).toNat) (mkts.map fun p => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)) :=
    sumListMap_pair_map (mktBucketNat df fM c) (fun m => (s0.readU64 (m + mO)).toNat)
      (fun j => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) mkts fun mk jM hMem => by
      obtain ⟨hjM, _, hndM, _, hKeyM, mPre, hGetM, hLM, hDM⟩ := hMktsOk mk jM hMem
      have hmV := txSlot_spanValid df.percProgId hB hjM hndM (hKeyM ▸ hGetM) (sz := MktOff.size) hLM.2.1
      have hSzM : MktOff.size.toNat = 464 := rfl
      unfold mktBucketNat; rw [hGetM]; dsimp only
      simp only [isLiveDexMktBool_eq_true_iff.mpr ⟨hLM, hDM⟩, ↓reduceIte]
      rw [hfM, readU64_eq_of_memEqRange (hmV.off_noWrap (off := mO) (w := 8) (by rw [hSzM]; exact hmO) (by decide)).2.1
            fun x hx => hAgree0M mk jM hMem x (hmV.inSpan_sub (by rw [hSzM]; exact hmO) hx),
          serializeTx_slot_readU64_at c metas signers ix df.percProgId hB hjM hndM (hKeyM ▸ hGetM) mO (by rw [hLM.2.1, hSzM]; exact hmO)]
  have hPostM' : sumListMap (mktBucketNat df fM c') (mkts.map Prod.fst) =
      sumListMap (fun m => (sPost.readU64 (m + mO)).toNat) (mkts.map fun p => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)) :=
    sumListMap_pair_map (mktBucketNat df fM c') (fun m => (sPost.readU64 (m + mO)).toNat)
      (fun j => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) mkts fun mk jM hMem => by
      obtain ⟨hjM, _, hndM, hWrtM, hKeyM, mPre, hGetM, hLM, _⟩ := hMktsOk mk jM hMem
      obtain ⟨_, mPost, _, _, _, hPostM, hLM', hDM', _⟩ := hMPost mk jM hMem
      obtain ⟨mPost', hPostM', _, _, _, _, _, _, hMU64, _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId sPost
        mk mPre hB hGetM jM hjM hKeyM hndM hWrtM (fun x hx => hMetaM mk jM hMem hjM x (Or.inl hx))
        (fun x hx => hMetaM mk jM hMem hjM x (Or.inr hx))
      rw [hPostM] at hPostM'; cases hPostM'
      have hSzM : MktOff.size.toNat = 464 := rfl
      unfold mktBucketNat; rw [hPostM]; dsimp only
      simp only [isLiveDexMktBool_eq_true_iff.mpr ⟨hLM', hDM'⟩, ↓reduceIte]
      rw [hfM, hMU64 mO.toNat (by rw [hLM.2.1, hSzM]; exact hmO), UInt64.ofNat_toNat]
  have hD' : sumListMap (mktBucketNat df fM c') mktKeys +
        sumListMap (fun m => (s0.readU64 (m + mO)).toNat) (mkts.map fun p => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)) =
      sumListMap (mktBucketNat df fM c) mktKeys +
        sumListMap (fun m => (sPost.readU64 (m + mO)).toNat) (mkts.map fun p => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)) := by
    rw [hPreM, hPostM'] at hDiff; exact hDiff
  have hP' : sumListMap (fun m => (sPost.readU64 (m + mO)).toNat) (mkts.map fun p => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)) +
        (byteArrayReadU64 dPre.data dO.toNat).toNat ≤
      sumListMap (fun m => (s0.readU64 (m + mO)).toNat) (mkts.map fun p => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)) +
        (byteArrayReadU64 d'.data dO.toNat).toNat := by
    rw [hPre0D, ← hPostD'] at hBktEq; exact Nat.le_of_eq hBktEq
  exact nat_delta_le _ _ _ _ _ _ hD' hP' hPreLe

private theorem commitTx_multi_pnlLe
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {s0 sPost : SvmState} {pflKeys : List Pubkey} (hNdPK : pflKeys.Nodup)
    (hPKOk : ∀ k ∈ pflKeys, ∃ a, c.accts k = some a ∧ a.owner = df.percProgId ∧ acctMagic a ≠ 0)
    (hPnlLe : ∀ mk m', c.accts mk = some m' → isLiveMktAcct df.percProgId m' → acctMktDex m' = df.dexKey →
      sumChainLegs (legMktPosPnl df c mk) MAX_LEGS.toNat pflKeys ≤ (acctMktTotalPosPnl m').toNat)
    (hB : AgaveTxBounds c metas signers ix) {jD : Nat}
    {dPre d' : ChainAcct} (hDPre : c.accts df.dexKey = some dPre) (hLiveD : isLiveDexAcct df.percProgId dPre)
    (hD' : (commitTx c metas signers sPost).accts df.dexKey = some d') (hLiveD' : isLiveDexAcct df.percProgId d')
    (mkts pfls : List (Pubkey × Nat)) (hNdPF : (pfls.map Prod.fst).Nodup)
    (hPSub : ∀ pk ∈ pfls.map Prod.fst, pk ∈ pflKeys)
    (hMktsOk : ∀ mk jM, (mk, jM) ∈ mkts → ∃ hjM : jM < metas.length, jM ≠ jD ∧
      ((txAccSpecs c metas signers)[jM]'(by rw [txAccSpecs_length]; exact hjM)).isDup = false ∧
      metaIsWritable metas mk = true ∧ (metas[jM]'hjM).key = mk ∧
      ∃ mPre, c.accts mk = some mPre ∧ isLiveMktAcct df.percProgId mPre ∧ acctMktDex mPre = df.dexKey)
    (hPflsOk : ∀ pk jP, (pk, jP) ∈ pfls → ∃ hjP : jP < metas.length, jP ≠ jD ∧ jP ∉ mkts.map Prod.snd ∧
      ((txAccSpecs c metas signers)[jP]'(by rw [txAccSpecs_length]; exact hjP)).isDup = false ∧
      metaIsWritable metas pk = true ∧ (metas[jP]'hjP).key = pk ∧
      ∃ pPre, c.accts pk = some pPre ∧ isLivePflAcct df.percProgId pPre ∧ acctPflDex pPre = df.dexKey)
    (hMPost : ∀ mk jM, (mk, jM) ∈ mkts → ∃ mPre mPost, c.accts mk = some mPre ∧ isLiveMktAcct df.percProgId mPre ∧ acctMktDex mPre = df.dexKey ∧
      (commitTx c metas signers sPost).accts mk = some mPost ∧ isLiveMktAcct df.percProgId mPost ∧ acctMktDex mPost = df.dexKey ∧ acctMktMarketId mPost = acctMktMarketId mPre)
    (hPPost : ∀ pk jP, (pk, jP) ∈ pfls → ∃ pPre pPost, c.accts pk = some pPre ∧ isLivePflAcct df.percProgId pPre ∧ acctPflDex pPre = df.dexKey ∧
      (commitTx c metas signers sPost).accts pk = some pPost ∧ isLivePflAcct df.percProgId pPost ∧ acctPflDex pPost = df.dexKey)
    (hAgree0M : ∀ mk jM, (mk, jM) ∈ mkts → ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM)) MktOff.size x →
      s0.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hAgree0P : ∀ pk jP, (pk, jP) ∈ pfls → ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)) PflOff.size x →
      s0.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hMetaM : ∀ mk jM, (mk, jM) ∈ mkts → ∀ _hjM : jM < metas.length, ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM) x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hMetaP : ∀ pk jP, (pk, jP) ∈ pfls → ∀ _hjP : jP < metas.length, ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP) x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hStep : SvmMultiMktStep (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD))
      (mkts.map fun p => (p.1, AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)))
      (pfls.map fun p => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)) s0 sPost)
    (hClean : ∀ k a, k ≠ df.dexKey → k ∉ mkts.map Prod.fst → k ∉ pfls.map Prod.fst →
      (c.accts k = some a → a.owner = df.percProgId → (commitTx c metas signers sPost).accts k = some a) ∧
      ((commitTx c metas signers sPost).accts k = some a → a.owner = df.percProgId → (acctMagic a = MAGIC_MARKET ∨ acctMagic a = MAGIC_PORTFOLIO) → c.accts k = some a)) :
    ∀ mk m', (commitTx c metas signers sPost).accts mk = some m' → isLiveMktAcct df.percProgId m' → acctMktDex m' = df.dexKey →
      sumChainLegs (legMktPosPnl df (commitTx c metas signers sPost) mk) MAX_LEGS.toNat pflKeys ≤ (acctMktTotalPosPnl m').toNat := by
  let c' := commitTx c metas signers sPost
  let mPtrs := mkts.map fun p => (p.1, AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2))
  let pPtrs := pfls.map fun p => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)
  intro mk m' hM' hLM' hDM'
  have hSumPre : ∀ pk jP, (pk, jP) ∈ pfls →
      sumN (legMktPosPnl df c mk pk) 8 = svmMktPosPnlSum mk (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)) s0 := fun pk jP hMem => by
    obtain ⟨hjP, _, _, hndP, _, hKeyP, pPre, hGetP, hLP, hDP⟩ := hPflsOk pk jP hMem
    have hBr := (svm_pfl_pre_bridge hB hjP hndP (hKeyP ▸ hGetP) hLP.2.1 (hAgree0P pk jP hMem)).2.2.2.1 mk
    rw [hBr]; refine sumN_congr _ _ 8 fun i _ => ?_
    unfold legMktPosPnl; rw [hGetP]; dsimp only; rw [isLiveDexPflBool_eq_true_iff.mpr ⟨hLP, hDP⟩]; simp
  have hSumPost : ∀ pk jP, (pk, jP) ∈ pfls →
      sumN (legMktPosPnl df c' mk pk) 8 = svmMktPosPnlSum mk (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)) sPost := fun pk jP hMem => by
    obtain ⟨hjP, _, _, hndP, hWrtP, hKeyP, pPre, hGetP, hLP, _⟩ := hPflsOk pk jP hMem
    obtain ⟨_, pPost, _, _, _, hPostP, hLP', hDP'⟩ := hPPost pk jP hMem
    obtain ⟨pPost', hPostP', _, _, _, hPByte, _, _, hPU64, hPPk⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId sPost
      pk pPre hB hGetP jP hjP hKeyP hndP hWrtP (fun x hx => hMetaP pk jP hMem hjP x (Or.inl hx))
      (fun x hx => hMetaP pk jP hMem hjP x (Or.inr hx))
    rw [hPostP] at hPostP'; cases hPostP'
    have hpV := txSlot_spanValid df.percProgId hB hjP hndP (hKeyP ▸ hGetP) (sz := PflOff.size) hLP.2.1
    have hfPV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)) :=
      ⟨Nat.le_trans (by decide) (txSlot_dataPtr_ge_accLo df.percProgId hB hjP hndP), hpV.2⟩
    have hSzP : PflOff.size.toNat = 976 := rfl; have hHdrP : PflOff.headerSize.toNat = 144 := rfl; have hStrP : PflOff.legStride.toNat = 104 := rfl
    have hActO : LegOff.active.toNat = 0 := rfl; have hPnlO : LegOff.posPnl.toNat = 64 := rfl; have hMktO : LegOff.market.toNat = 16 := rfl
    unfold svmMktPosPnlSum; refine sumN_congr _ _ 8 fun i hi => ?_
    dsimp only; unfold legMktPosPnl acctLegActive acctLegMarket acctLegPosPnl
    rw [hPostP]; dsimp only; rw [isLiveDexPflBool_eq_true_iff.mpr ⟨hLP', hDP'⟩]
    have hActFit : legOffNat i + LegOff.active.toNat < pPre.data.size := by rw [hLP.2.1, hSzP]; unfold legOffNat; rw [hHdrP, hStrP, hActO]; omega
    have hPnlFit : legOffNat i + LegOff.posPnl.toNat + 8 ≤ pPre.data.size := by rw [hLP.2.1, hSzP]; unfold legOffNat; rw [hHdrP, hStrP, hPnlO]; omega
    have hMktFit : legOffNat i + LegOff.market.toNat + 32 ≤ pPre.data.size := by rw [hLP.2.1, hSzP]; unfold legOffNat; rw [hHdrP, hStrP, hMktO]; omega
    rw [hPByte _ hActFit, hPU64 _ hPnlFit, hPPk _ hMktFit]
    have h1 := legPtrAt_add_off hfPV hi (o := LegOff.active) (by decide)
    have h2 := legPtrAt_add_off hfPV hi (o := LegOff.posPnl) (by decide)
    have h3 := legPtrAt_add_off hfPV hi (o := LegOff.market) (by decide)
    rw [← h1]; change (if (sPost.readU8 (Program.legPtrAt _ _ + LegOff.active) != 0 && _ == mk) then _ else 0) = _
    rw [← h2, ← h3]
  have hOutP : ∀ k ∈ pflKeys, k ∉ pfls.map Prod.fst → sumN (legMktPosPnl df c' mk k) MAX_LEGS.toNat = sumN (legMktPosPnl df c mk k) MAX_LEGS.toNat := fun k hk hNot => by
    by_cases hKD : k = df.dexKey
    · subst hKD; have b0 : isLiveDexPflBool df dPre = false := Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_pfl hLiveD (isLiveDexPflBool_eq_true_iff.mp h).1
      have b1 : isLiveDexPflBool df d' = false := Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_pfl hLiveD' (isLiveDexPflBool_eq_true_iff.mp h).1
      refine sumN_congr _ _ 8 fun i _ => by unfold legMktPosPnl; rw [hDPre, hD']; simp [b0, b1]
    · by_cases hKM : k ∈ mkts.map Prod.fst
      · obtain ⟨⟨mk0, jM⟩, hMemM, rfl⟩ := List.mem_map.mp hKM
        obtain ⟨mPre, mPost, hGetM, hLM, _, hPostM, hLM', _⟩ := hMPost mk0 jM hMemM
        have b0 : isLiveDexPflBool df mPre = false := Bool.eq_false_iff.mpr fun h => isLiveMktAcct_not_pfl hLM (isLiveDexPflBool_eq_true_iff.mp h).1
        have b1 : isLiveDexPflBool df mPost = false := Bool.eq_false_iff.mpr fun h => isLiveMktAcct_not_pfl hLM' (isLiveDexPflBool_eq_true_iff.mp h).1
        refine sumN_congr _ _ 8 fun i _ => by unfold legMktPosPnl; rw [hGetM, hPostM]; simp [b0, b1]
      · obtain ⟨a, hA, hOwn, _⟩ := hPKOk k hk
        refine sumN_congr _ _ 8 fun i _ => by unfold legMktPosPnl; rw [(hClean k a hKD hKM hNot).1 hA hOwn, hA]
  have hDiff := sumListMap_update_diff (fun k => sumN (legMktPosPnl df c mk k) MAX_LEGS.toNat)
    (fun k => sumN (legMktPosPnl df c' mk k) MAX_LEGS.toNat) pflKeys (pfls.map Prod.fst) hNdPK hNdPF hPSub hOutP
  change sumChainLegs (legMktPosPnl df c' mk) MAX_LEGS.toNat pflKeys ≤ (acctMktTotalPosPnl m').toNat
  unfold sumChainLegs at hPnlLe ⊢
  by_cases hInM : mk ∈ mkts.map Prod.fst
  · obtain ⟨⟨mk0, jM⟩, hMemM, hEqMk⟩ := List.mem_map.mp hInM; change mk0 = mk at hEqMk; subst hEqMk
    obtain ⟨hjM, _, hndM, hWrtM, hKeyM, mPre, hGetM, hLM, hDM⟩ := hMktsOk mk0 jM hMemM
    obtain ⟨_, mPost, _, _, _, hPostM, _, _, _⟩ := hMPost mk0 jM hMemM
    obtain ⟨mPost', hPostM', _, _, _, _, _, _, hMU64, _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId sPost
      mk0 mPre hB hGetM jM hjM hKeyM hndM hWrtM (fun x hx => hMetaM mk0 jM hMemM hjM x (Or.inl hx))
      (fun x hx => hMetaM mk0 jM hMemM hjM x (Or.inr hx))
    rw [hPostM] at hM' hPostM'; cases hM'; cases hPostM'
    have hmV := txSlot_spanValid df.percProgId hB hjM hndM (hKeyM ▸ hGetM) (sz := MktOff.size) hLM.2.1
    have hPreM : (s0.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM) + MktOff.totalPosPnl)).toNat = (acctMktTotalPosPnl mPre).toNat := by
      unfold acctMktTotalPosPnl
      rw [readU64_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.totalPosPnl) (w := 8) (by decide) (by decide)).2.1
        fun x hx => hAgree0M mk0 jM hMemM x (hmV.inSpan_sub (by decide) hx),
        serializeTx_slot_readU64_at c metas signers ix df.percProgId hB hjM hndM (hKeyM ▸ hGetM) MktOff.totalPosPnl (by rw [hLM.2.1]; decide)]
    have hPostM' : (acctMktTotalPosPnl m').toNat = (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM) + MktOff.totalPosPnl)).toNat := by
      unfold acctMktTotalPosPnl; rw [hMU64 MktOff.totalPosPnl.toNat (by rw [hLM.2.1]; decide), UInt64.ofNat_toNat]
    have hMax8 : MAX_LEGS.toNat = 8 := rfl
    have hS0Eq : sumListMap (fun k => sumN (legMktPosPnl df c mk0 k) MAX_LEGS.toNat) (pfls.map Prod.fst) =
        sumListMap (fun f => svmMktPosPnlSum mk0 f s0) (pfls.map fun p => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)) := by
      rw [hMax8]; exact sumListMap_pair_map _ _ (fun j => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) pfls hSumPre
    have hS1Eq : sumListMap (fun k => sumN (legMktPosPnl df c' mk0 k) MAX_LEGS.toNat) (pfls.map Prod.fst) =
        sumListMap (fun f => svmMktPosPnlSum mk0 f sPost) (pfls.map fun p => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)) := by
      rw [hMax8]; exact sumListMap_pair_map _ _ (fun j => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) pfls hSumPost
    have hPnlB := hStep.pnlLe mk0 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM)) (List.mem_map.mpr ⟨(mk0, jM), hMemM, rfl⟩)
    have hPreLe := hPnlLe mk0 mPre hGetM hLM hDM
    clear hOutP
    have hD'' : sumListMap (fun k => sumN (legMktPosPnl df c' mk0 k) MAX_LEGS.toNat) pflKeys +
          sumListMap (fun f => svmMktPosPnlSum mk0 f s0) (pfls.map fun p => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)) =
        sumListMap (fun k => sumN (legMktPosPnl df c mk0 k) MAX_LEGS.toNat) pflKeys +
          sumListMap (fun f => svmMktPosPnlSum mk0 f sPost) (pfls.map fun p => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)) := by
      rw [hS0Eq, hS1Eq] at hDiff; exact hDiff
    have hP'' : sumListMap (fun f => svmMktPosPnlSum mk0 f sPost) (pfls.map fun p => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)) +
          (acctMktTotalPosPnl mPre).toNat ≤
        sumListMap (fun f => svmMktPosPnlSum mk0 f s0) (pfls.map fun p => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)) +
          (acctMktTotalPosPnl m').toNat := by
      rw [hPreM, ← hPostM'] at hPnlB; exact hPnlB
    exact nat_delta_le _ _ _ _ _ _ hD'' hP'' hPreLe
  · have hNotP : mk ∉ mPtrs.map Prod.fst := by simpa [mPtrs, List.map_map] using hInM
    have hEqOth := sumListMap_congr (fun k => sumN (legMktPosPnl df c' mk k) MAX_LEGS.toNat)
      (fun k => sumN (legMktPosPnl df c mk k) MAX_LEGS.toNat) pflKeys fun k hk => by
        by_cases hKP : k ∈ pfls.map Prod.fst
        · obtain ⟨⟨pk0, jP⟩, hMemP, rfl⟩ := List.mem_map.mp hKP
          rw [show MAX_LEGS.toNat = 8 from rfl, hSumPost pk0 jP hMemP, hSumPre pk0 jP hMemP]
          exact hStep.pnlOther mk hNotP _ (List.mem_map.mpr ⟨(pk0, jP), hMemP, rfl⟩)
        · exact hOutP k hk hKP
    have hNeD : mk ≠ df.dexKey := fun h => by subst h; rw [hD'] at hM'; cases hM'; exact isLiveDexAcct_not_mkt hLiveD' hLM'
    have hNotPf : mk ∉ pfls.map Prod.fst := fun hP => by
      obtain ⟨⟨pk0, jP⟩, hMemP, rfl⟩ := List.mem_map.mp hP
      obtain ⟨_, pPost, _, _, _, hPostP, hLP', _⟩ := hPPost pk0 jP hMemP
      rw [hPostP] at hM'; cases hM'; exact isLiveMktAcct_not_pfl hLM' hLP'
    rw [hEqOth]; exact hPnlLe mk m' ((hClean mk m' hNeD hInM hNotPf).2 hM' hLM'.1 (Or.inl hLM'.2.2)) hLM' hDM'

private theorem commitTx_of_svmMultiMktStep
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {mktKeys pflKeys : List Pubkey} (hB : AgaveTxBounds c metas signers ix)
    (hAll : ChainAllMktsSideRawSumInv df c pflKeys)
    (hAllId : ChainAllMktsIdInv df c) (hStr : ChainAllPflStructInv df c) (hBkt : ChainDexBucketsInv df mktKeys pflKeys c)
    {jD : Nat} (hjD : jD < metas.length) (hNDD : ((txAccSpecs c metas signers)[jD]'(by rw [txAccSpecs_length]; exact hjD)).isDup = false)
    (hWrtD : metaIsWritable metas (metas[jD]'hjD).key = true) (hKeyD : (metas[jD]'hjD).key = df.dexKey)
    {dPre : ChainAcct} (hDPre : c.accts df.dexKey = some dPre) (hLiveD : isLiveDexAcct df.percProgId dPre)
    (mkts : List (Pubkey × Nat)) (hNdMF : (mkts.map Prod.fst).Nodup)
    (hMktsOk : ∀ mk jM, (mk, jM) ∈ mkts → ∃ hjM : jM < metas.length, jM ≠ jD ∧
      ((txAccSpecs c metas signers)[jM]'(by rw [txAccSpecs_length]; exact hjM)).isDup = false ∧
      metaIsWritable metas mk = true ∧ (metas[jM]'hjM).key = mk ∧
      ∃ mPre, c.accts mk = some mPre ∧ isLiveMktAcct df.percProgId mPre ∧ acctMktDex mPre = df.dexKey)
    (pfls : List (Pubkey × Nat)) (hNdPF : (pfls.map Prod.fst).Nodup)
    (hPflsOk : ∀ pk jP, (pk, jP) ∈ pfls → ∃ hjP : jP < metas.length, jP ≠ jD ∧ jP ∉ mkts.map Prod.snd ∧
      ((txAccSpecs c metas signers)[jP]'(by rw [txAccSpecs_length]; exact hjP)).isDup = false ∧
      metaIsWritable metas pk = true ∧ (metas[jP]'hjP).key = pk ∧
      ∃ pPre, c.accts pk = some pPre ∧ isLivePflAcct df.percProgId pPre ∧ acctPflDex pPre = df.dexKey)
    {s0 sPost : SvmState}
    (hAgree0 : (∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD)) DexOff.size x →
        s0.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
      (∀ mk jM, (mk, jM) ∈ mkts → ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM)) MktOff.size x →
        s0.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
      (∀ pk jP, (pk, jP) ∈ pfls → ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)) PflOff.size x →
        s0.mem x = (serializeTx c metas signers ix df.percProgId).mem x))
    (hMeta : ∀ (j : Nat) (_hj : j < metas.length),
      (j = jD ∨ j ∈ mkts.map Prod.snd ∨ j ∈ pfls.map Prod.snd) →
      ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) x →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hStep : SvmMultiMktStep (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD))
      (mkts.map fun p => (p.1, AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)))
      (pfls.map fun p => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)) s0 sPost)
    (hDFroz : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD) + 0) = MAGIC_DEX ∧
      sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD) + DexOff.nextMarketId) = acctDexNextMarketId dPre)
    (hMFroz : ∀ mk jM, (mk, jM) ∈ mkts →
      let mD := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM)
      sPost.readU32 (mD + 0) = MAGIC_MARKET ∧ readPubkey sPost (mD + MktOff.dex) = df.dexKey)
    (hPFroz : ∀ pk jP, (pk, jP) ∈ pfls →
      let fD := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)
      sPost.readU32 (fD + 0) = MAGIC_PORTFOLIO ∧ readPubkey sPost (fD + PflOff.dex) = df.dexKey)
    (hClean : ∀ k a, k ≠ df.dexKey → k ∉ mkts.map Prod.fst → k ∉ pfls.map Prod.fst →
      (c.accts k = some a → a.owner = df.percProgId → (commitTx c metas signers sPost).accts k = some a) ∧
      ((commitTx c metas signers sPost).accts k = some a → a.owner = df.percProgId → (acctMagic a = MAGIC_MARKET ∨ acctMagic a = MAGIC_PORTFOLIO) → c.accts k = some a)) :
    let c' := commitTx c metas signers sPost
    ChainAllMktsIdInv df c' ∧ ChainAllPflStructInv df c' ∧ ChainDexBucketsInv df mktKeys pflKeys c' := by
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD)
  let c' := commitTx c metas signers sPost
  have hdV := txSlot_spanValid df.percProgId hB hjD hNDD (hKeyD ▸ hDPre) (sz := DexOff.size) hLiveD.2.1
  obtain ⟨d', hD', hDOwn', hDSz', _, _, _, hDU32', hDU64', _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId sPost
    df.dexKey dPre hB hDPre jD hjD hKeyD hNDD (hKeyD ▸ hWrtD) (fun x hx => hMeta jD hjD (Or.inl rfl) x (Or.inl hx)) (fun x hx => hMeta jD hjD (Or.inl rfl) x (Or.inr hx))
  have hLiveD' : isLiveDexAcct df.percProgId d' :=
    ⟨hDOwn'.trans hLiveD.1, hDSz'.trans hLiveD.2.1, by unfold acctMagic; rw [hDU32' 0 (by rw [hLiveD.2.1]; decide)]; exact hDFroz.1⟩
  have hDNxt' : acctDexNextMarketId d' = acctDexNextMarketId dPre := by
    unfold acctDexNextMarketId; rw [hDU64' DexOff.nextMarketId.toNat (by rw [hLiveD.2.1]; decide), UInt64.ofNat_toNat]; exact hDFroz.2
  have hMPost : ∀ mk jM, (mk, jM) ∈ mkts → ∃ mPre mPost, c.accts mk = some mPre ∧ isLiveMktAcct df.percProgId mPre ∧ acctMktDex mPre = df.dexKey ∧
      c'.accts mk = some mPost ∧ isLiveMktAcct df.percProgId mPost ∧ acctMktDex mPost = df.dexKey ∧ acctMktMarketId mPost = acctMktMarketId mPre := fun mk jM hMem => by
    obtain ⟨hjM, _, hndM, hWrtM, hKeyM, mPre, hGetM, hLM, hDM⟩ := hMktsOk mk jM hMem
    obtain ⟨mPost, hPostM, hMOwn, hMSz, _, _, _, hMU32, hMU64, hMPk⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId sPost
      mk mPre hB hGetM jM hjM hKeyM hndM hWrtM (fun x hx => hMeta jM hjM (Or.inr (Or.inl (List.mem_map_of_mem (f := Prod.snd) hMem))) x (Or.inl hx))
      (fun x hx => hMeta jM hjM (Or.inr (Or.inl (List.mem_map_of_mem (f := Prod.snd) hMem))) x (Or.inr hx))
    have hmV := txSlot_spanValid df.percProgId hB hjM hndM (hKeyM ▸ hGetM) (sz := MktOff.size) hLM.2.1
    have hF := hMFroz mk jM hMem
    have hMidEq : acctMktMarketId mPost = acctMktMarketId mPre := by
      let mD := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM)
      have hMidS := hStep.midEq mk mD (List.mem_map.mpr ⟨(mk, jM), hMem, rfl⟩)
      have hMid0 : s0.readU64 (mD + MktOff.marketId) = acctMktMarketId mPre := by
        rw [readU64_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.marketId) (w := 8) (by decide) (by decide)).2.1
          fun x hx => hAgree0.2.1 mk jM hMem x (hmV.inSpan_sub (by decide) hx)]
        unfold acctMktMarketId; simpa [hKeyM] using serializeTx_slot_readU64_at c metas signers ix df.percProgId hB hjM hndM (hKeyM ▸ hGetM) MktOff.marketId (by rw [hLM.2.1]; decide)
      unfold acctMktMarketId; rw [hMU64 MktOff.marketId.toNat (by rw [hLM.2.1]; decide), UInt64.ofNat_toNat]; exact hMidS.trans hMid0
    exact ⟨mPre, mPost, hGetM, hLM, hDM, hPostM, ⟨hMOwn.trans hLM.1, hMSz.trans hLM.2.1, by unfold acctMagic; rw [hMU32 0 (by rw [hLM.2.1]; decide)]; exact hF.1⟩,
      by unfold acctMktDex; rw [hMPk MktOff.dex.toNat (by rw [hLM.2.1]; decide), UInt64.ofNat_toNat]; exact hF.2, hMidEq⟩
  have hPPost : ∀ pk jP, (pk, jP) ∈ pfls → ∃ pPre pPost, c.accts pk = some pPre ∧ isLivePflAcct df.percProgId pPre ∧ acctPflDex pPre = df.dexKey ∧
      c'.accts pk = some pPost ∧ isLivePflAcct df.percProgId pPost ∧ acctPflDex pPost = df.dexKey := fun pk jP hMem => by
    obtain ⟨hjP, _, _, hndP, hWrtP, hKeyP, pPre, hGetP, hLP, hDP⟩ := hPflsOk pk jP hMem
    obtain ⟨pPost, hPostP, hPOwn, hPSz, _, _, _, hPU32, _, hPPk⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId sPost
      pk pPre hB hGetP jP hjP hKeyP hndP hWrtP (fun x hx => hMeta jP hjP (Or.inr (Or.inr (List.mem_map_of_mem (f := Prod.snd) hMem))) x (Or.inl hx))
      (fun x hx => hMeta jP hjP (Or.inr (Or.inr (List.mem_map_of_mem (f := Prod.snd) hMem))) x (Or.inr hx))
    have hF := hPFroz pk jP hMem
    exact ⟨pPre, pPost, hGetP, hLP, hDP, hPostP, ⟨hPOwn.trans hLP.1, hPSz.trans hLP.2.1, by unfold acctMagic; rw [hPU32 0 (by rw [hLP.2.1]; decide)]; exact hF.1⟩,
      by unfold acctPflDex; rw [hPPk PflOff.dex.toNat (by rw [hLP.2.1]; decide), UInt64.ofNat_toNat]; exact hF.2⟩
  have hMBack : ∀ mk m', c'.accts mk = some m' → isLiveMktAcct df.percProgId m' → acctMktDex m' = df.dexKey →
      ∃ mPre, c.accts mk = some mPre ∧ isLiveMktAcct df.percProgId mPre ∧ acctMktDex mPre = df.dexKey ∧ acctMktMarketId m' = acctMktMarketId mPre := fun mk m' hM' hLM' hDM' => by
    by_cases hIn : mk ∈ mkts.map Prod.fst
    · obtain ⟨⟨mk0, jM⟩, hMem, rfl⟩ := List.mem_map.mp hIn
      obtain ⟨mPre, mPost, hGet, hL, hD, hPost, _, _, hId⟩ := hMPost mk0 jM hMem
      rw [hPost] at hM'; cases hM'; exact ⟨mPre, hGet, hL, hD, hId⟩
    · have hNeD : mk ≠ df.dexKey := fun h => by subst h; rw [hD'] at hM'; cases hM'; exact isLiveDexAcct_not_mkt hLiveD' hLM'
      have hNotP : mk ∉ pfls.map Prod.fst := fun hP => by
        obtain ⟨⟨pk0, jP⟩, hMem, rfl⟩ := List.mem_map.mp hP
        obtain ⟨_, pPost, _, _, _, hPostP, hLP', _⟩ := hPPost pk0 jP hMem
        rw [hPostP] at hM'; cases hM'; exact isLiveMktAcct_not_pfl hLM' hLP'
      exact ⟨m', (hClean mk m' hNeD hIn hNotP).2 hM' hLM'.1 (Or.inl hLM'.2.2), hLM', hDM', rfl⟩
  have hMFwd : ∀ mk mPre, c.accts mk = some mPre → isLiveMktAcct df.percProgId mPre → acctMktDex mPre = df.dexKey →
      ∃ mPost, c'.accts mk = some mPost ∧ isLiveMktAcct df.percProgId mPost ∧ acctMktDex mPost = df.dexKey ∧ acctMktMarketId mPost = acctMktMarketId mPre := fun mk mPre hM hLM hDM => by
    by_cases hIn : mk ∈ mkts.map Prod.fst
    · obtain ⟨⟨mk0, jM⟩, hMem, hEq⟩ := List.mem_map.mp hIn; change mk0 = mk at hEq; subst hEq
      obtain ⟨mPre0, mPost, hGet0, _, _, hPost, hL', hD', hId⟩ := hMPost mk0 jM hMem
      rw [hGet0] at hM; cases hM; exact ⟨mPost, hPost, hL', hD', hId⟩
    · exact ⟨mPre, (hClean mk mPre (fun h => by rw [h, hDPre] at hM; cases hM; exact isLiveDexAcct_not_mkt hLiveD hLM) hIn
        (fun hP => by obtain ⟨⟨pk0, jP⟩, hMem, rfl⟩ := List.mem_map.mp hP; obtain ⟨_, _, _, _, _, _, pPre, hGetP, hLP, _⟩ := hPflsOk pk0 jP hMem; rw [hGetP] at hM; cases hM; exact isLiveMktAcct_not_pfl hLM hLP)).1 hM hLM.1, hLM, hDM, rfl⟩
  have hAllStr' := commitTx_multi_pflStruct hB hAllId hStr hjD hNDD hDPre hLiveD mkts pfls hMktsOk hPflsOk
    ⟨hAgree0.2.1, hAgree0.2.2⟩ hMeta hStep hD' hLiveD' hDNxt' hMPost hPPost hMBack hMFwd hClean
  obtain ⟨d0, hD0, _, hNxtGe, hIdRng, hIdInj⟩ := hAllId; rw [hDPre] at hD0; cases hD0
  have hAllId' : ChainAllMktsIdInv df c' := ⟨d', hD', hLiveD', by rw [hDNxt']; exact hNxtGe,
    fun mk m' hM' hLM' hDM' => by obtain ⟨mPre, hPre, hLPre, hDPre', hId⟩ := hMBack mk m' hM' hLM' hDM'; rw [hId, hDNxt']; exact hIdRng mk mPre hPre hLPre hDPre',
    fun mk1 mk2 m1 m2 h1 hL1 hD1 h2 hL2 hD2 hEq => by
      obtain ⟨m1P, h1P, hL1P, hD1P, hId1⟩ := hMBack mk1 m1 h1 hL1 hD1
      obtain ⟨m2P, h2P, hL2P, hD2P, hId2⟩ := hMBack mk2 m2 h2 hL2 hD2
      exact hIdInj mk1 mk2 m1P m2P h1P hL1P hD1P h2P hL2P hD2P (hId1.symm.trans (hEq.trans hId2))⟩
  obtain ⟨dB, hDB, _, hNdMK, hMKOk, hMKCov, hPKOk, hRLe, hILe, hBLe, hRewLe, hCapLe, hPnlLe⟩ := hBkt; rw [hDPre] at hDB; cases hDB
  have hMSub : ∀ mk ∈ mkts.map Prod.fst, mk ∈ mktKeys := fun mk hIn => by
    obtain ⟨⟨mk0, jM⟩, hMem, rfl⟩ := List.mem_map.mp hIn; obtain ⟨_, _, _, _, _, mPre, hGetM, hLM, hDM⟩ := hMktsOk mk0 jM hMem; exact hMKCov mk0 mPre hGetM hLM hDM
  have hPSub : ∀ pk ∈ pfls.map Prod.fst, pk ∈ pflKeys := fun pk hIn => by
    obtain ⟨⟨pk0, jP⟩, hMem, rfl⟩ := List.mem_map.mp hIn; obtain ⟨_, _, _, _, _, _, pPre, hGetP, hLP, hDP⟩ := hPflsOk pk0 jP hMem; exact hAll.2.1 pk0 pPre hGetP hLP hDP
  have hBkt1 : ∀ {fM : ChainAcct → UInt64} {mO dO : Ptr}, mO.toNat + 8 ≤ 464 → dO.toNat + 8 ≤ 136 →
      (sumListMap (fun m => (sPost.readU64 (m + mO)).toNat) (mkts.map fun p => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)) + (s0.readU64 (dData + dO)).toNat =
       sumListMap (fun m => (s0.readU64 (m + mO)).toNat) (mkts.map fun p => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)) + (sPost.readU64 (dData + dO)).toNat) →
      (∀ m, (fM m).toNat = (byteArrayReadU64 m.data mO.toNat).toNat) →
      sumListMap (mktBucketNat df fM c) mktKeys ≤ (byteArrayReadU64 dPre.data dO.toNat).toNat →
      sumListMap (mktBucketNat df fM c') mktKeys ≤ (byteArrayReadU64 d'.data dO.toNat).toNat := fun {_ _ _} hmO hdO hEq hfM hPre =>
    commitTx_multi_bktSum hNdMK hMKOk hB hjD hNDD hKeyD hDPre hLiveD hD' hLiveD' hDU64' mkts pfls hNdMF hMSub hMktsOk hMPost hPPost
      hAgree0.1 hAgree0.2.1 (fun _ jM hMem hjM x hx => hMeta jM hjM (Or.inr (Or.inl (List.mem_map_of_mem (f := Prod.snd) hMem))) x hx) hClean _ _ _ hmO hdO hEq hfM hPre
  have hCapPres' : sumListMap (pflTotalCapNat df c') pflKeys ≤ (acctDexTotalCapital d').toNat := by
    have hPre0D : (s0.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD) + DexOff.totalCapital)).toNat = (acctDexTotalCapital dPre).toNat := by
      rw [readU64_eq_of_memEqRange (hdV.off_noWrap (off := DexOff.totalCapital) (w := 8) (by decide) (by decide)).2.1
        fun x hx => hAgree0.1 x (hdV.inSpan_sub (by decide) hx),
        serializeTx_slot_readU64_at c metas signers ix df.percProgId hB hjD hNDD (hKeyD ▸ hDPre) DexOff.totalCapital (by rw [hLiveD.2.1]; decide)]; rfl
    have hPostD' : (acctDexTotalCapital d').toNat = (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD) + DexOff.totalCapital)).toNat := by
      unfold acctDexTotalCapital; rw [hDU64' DexOff.totalCapital.toNat (by rw [hLiveD.2.1]; decide), UInt64.ofNat_toNat]
    have hDiff := sumListMap_update_diff (pflTotalCapNat df c) (pflTotalCapNat df c') pflKeys (pfls.map Prod.fst) hAll.1 hNdPF hPSub fun k hk hNot => by
      by_cases hKD : k = df.dexKey
      · subst hKD; have b0 : isLiveDexPflBool df dPre = false := Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_pfl hLiveD (isLiveDexPflBool_eq_true_iff.mp h).1
        have b1 : isLiveDexPflBool df d' = false := Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_pfl hLiveD' (isLiveDexPflBool_eq_true_iff.mp h).1
        unfold pflTotalCapNat; rw [hDPre, hD']; simp [b0, b1]
      · by_cases hKM : k ∈ mkts.map Prod.fst
        · obtain ⟨⟨mk0, jM⟩, hMemM, rfl⟩ := List.mem_map.mp hKM
          obtain ⟨mPre, mPost, hGetM, hLM, _, hPostM, hLM', _⟩ := hMPost mk0 jM hMemM
          have b0 : isLiveDexPflBool df mPre = false := Bool.eq_false_iff.mpr fun h => isLiveMktAcct_not_pfl hLM (isLiveDexPflBool_eq_true_iff.mp h).1
          have b1 : isLiveDexPflBool df mPost = false := Bool.eq_false_iff.mpr fun h => isLiveMktAcct_not_pfl hLM' (isLiveDexPflBool_eq_true_iff.mp h).1
          unfold pflTotalCapNat; rw [hGetM, hPostM]; simp [b0, b1]
        · obtain ⟨a, hA, hOwn, _⟩ := hPKOk k hk
          unfold pflTotalCapNat; rw [(hClean k a hKD hKM hNot).1 hA hOwn, hA]
    have hPreP : sumListMap (pflTotalCapNat df c) (pfls.map Prod.fst) =
        sumListMap (fun f => svmPflTotalCap f s0) (pfls.map fun p => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)) :=
      sumListMap_pair_map _ _ (fun j => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) pfls fun pk jP hMem => by
        obtain ⟨hjP, _, _, hndP, _, hKeyP, pPre, hGetP, hLP, hDP⟩ := hPflsOk pk jP hMem
        rw [pflTotalCapNat_of_live hGetP hLP hDP, (svm_pfl_pre_bridge hB hjP hndP (hKeyP ▸ hGetP) hLP.2.1 (hAgree0.2.2 pk jP hMem)).1]
    have hPostP' : sumListMap (pflTotalCapNat df c') (pfls.map Prod.fst) =
        sumListMap (fun f => svmPflTotalCap f sPost) (pfls.map fun p => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)) :=
      sumListMap_pair_map _ _ (fun j => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) pfls fun pk jP hMem => by
        obtain ⟨hjP, _, _, hndP, hWrtP, hKeyP, pPre, hGetP, hLP, _⟩ := hPflsOk pk jP hMem
        obtain ⟨_, pPost, _, _, _, hPostP, hLP', hDP'⟩ := hPPost pk jP hMem
        obtain ⟨pPost', hPostP', _, _, _, _, _, _, hPU64, _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId sPost
          pk pPre hB hGetP jP hjP hKeyP hndP hWrtP (fun x hx => hMeta jP hjP (Or.inr (Or.inr (List.mem_map_of_mem (f := Prod.snd) hMem))) x (Or.inl hx))
          (fun x hx => hMeta jP hjP (Or.inr (Or.inr (List.mem_map_of_mem (f := Prod.snd) hMem))) x (Or.inr hx))
        rw [hPostP] at hPostP'; cases hPostP'
        rw [pflTotalCapNat_of_live hPostP hLP' hDP']
        unfold svmPflTotalCap acctPflCapital acctPflTotalLockedMm
        rw [hPU64 PflOff.capital.toNat (by rw [hLP.2.1]; decide), hPU64 PflOff.totalLockedMm.toNat (by rw [hLP.2.1]; decide), UInt64.ofNat_toNat, UInt64.ofNat_toNat]
    have hCapB := hStep.bkt.cap_dC
    have hD'' : sumListMap (pflTotalCapNat df c') pflKeys +
          sumListMap (fun f => svmPflTotalCap f s0) (pfls.map fun p => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)) =
        sumListMap (pflTotalCapNat df c) pflKeys +
          sumListMap (fun f => svmPflTotalCap f sPost) (pfls.map fun p => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)) := by
      rw [hPreP, hPostP'] at hDiff; exact hDiff
    have hP'' : sumListMap (fun f => svmPflTotalCap f sPost) (pfls.map fun p => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)) +
          (acctDexTotalCapital dPre).toNat ≤
        sumListMap (fun f => svmPflTotalCap f s0) (pfls.map fun p => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)) +
          (acctDexTotalCapital d').toNat := by
      rw [hPre0D, ← hPostD'] at hCapB; exact hCapB
    exact nat_delta_le _ _ _ _ _ _ hD'' hP'' hCapLe
  have hPnlPres' := commitTx_multi_pnlLe hAll.1 hPKOk hPnlLe hB hDPre hLiveD hD' hLiveD' mkts pfls hNdPF hPSub hMktsOk hPflsOk hMPost hPPost
    hAgree0.2.1 hAgree0.2.2 (fun _ jM hMem hjM x hx => hMeta jM hjM (Or.inr (Or.inl (List.mem_map_of_mem (f := Prod.snd) hMem))) x hx)
    (fun _ jP hMem hjP x hx => hMeta jP hjP (Or.inr (Or.inr (List.mem_map_of_mem (f := Prod.snd) hMem))) x hx) hStep hClean
  refine ⟨hAllId', hAllStr', d', hD', hLiveD', hNdMK, fun k hk => ?_,
    fun mk m' hM' hLM' hDM' => by obtain ⟨mPre, hPre, hLPre, hDPre, _⟩ := hMBack mk m' hM' hLM' hDM'; exact hMKCov mk mPre hPre hLPre hDPre,
    fun k hk => ?_,
    hBkt1 (by decide) (by decide) (by simpa only [List.map_map, Function.comp_def] using hStep.bkt.mR_dR) (fun _ => rfl) hRLe,
    hBkt1 (by decide) (by decide) (by simpa only [List.map_map, Function.comp_def] using hStep.bkt.mI_dI) (fun _ => rfl) hILe,
    hBkt1 (by decide) (by decide) (by simpa only [List.map_map, Function.comp_def] using hStep.bkt.mB_dB) (fun _ => rfl) hBLe,
    hBkt1 (by decide) (by decide) (by simpa only [List.map_map, Function.comp_def] using hStep.bkt.mF_dF) (fun _ => rfl) hRewLe,
    hCapPres', hPnlPres'⟩
  · by_cases hKM : k ∈ mkts.map Prod.fst
    · obtain ⟨⟨mk0, jM⟩, hMemM, rfl⟩ := List.mem_map.mp hKM
      obtain ⟨_, mPost, _, _, _, hPostM, hLM', _⟩ := hMPost mk0 jM hMemM; exact ⟨mPost, hPostM, hLM'.1, by rw [hLM'.2.2]; decide⟩
    · by_cases hKD : k = df.dexKey
      · subst hKD; exact ⟨d', hD', hLiveD'.1, by rw [hLiveD'.2.2]; decide⟩
      · by_cases hKP : k ∈ pfls.map Prod.fst
        · obtain ⟨⟨pk0, jP⟩, hMemP, rfl⟩ := List.mem_map.mp hKP
          obtain ⟨_, pPost, _, _, _, hPostP, hLP', _⟩ := hPPost pk0 jP hMemP; exact ⟨pPost, hPostP, hLP'.1, by rw [hLP'.2.2]; decide⟩
        · obtain ⟨a, hA, hOwn, hMag⟩ := hMKOk k hk; exact ⟨a, (hClean k a hKD hKM hKP).1 hA hOwn, hOwn, hMag⟩
  · by_cases hKP : k ∈ pfls.map Prod.fst
    · obtain ⟨⟨pk0, jP⟩, hMemP, rfl⟩ := List.mem_map.mp hKP
      obtain ⟨_, pPost, _, _, _, hPostP, hLP', _⟩ := hPPost pk0 jP hMemP; exact ⟨pPost, hPostP, hLP'.1, by rw [hLP'.2.2]; decide⟩
    · by_cases hKD : k = df.dexKey
      · subst hKD; exact ⟨d', hD', hLiveD'.1, by rw [hLiveD'.2.2]; decide⟩
      · by_cases hKM : k ∈ mkts.map Prod.fst
        · obtain ⟨⟨mk0, jM⟩, hMemM, rfl⟩ := List.mem_map.mp hKM
          obtain ⟨_, mPost, _, _, _, hPostM, hLM', _⟩ := hMPost mk0 jM hMemM; exact ⟨mPost, hPostM, hLM'.1, by rw [hLM'.2.2]; decide⟩
        · obtain ⟨a, hA, hOwn, hMag⟩ := hPKOk k hk; exact ⟨a, (hClean k a hKD hKM hKP).1 hA hOwn, hOwn, hMag⟩

end Percolator.Verify.WindDownReachability
namespace Percolator.Verify.WindDownReachabilityInternal
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachability

def legBytesEqC (p' p : ChainAcct) : Prop :=
  ∀ j < 8, ∀ o < 104, byteArrayRead p'.data (legOffNat j + o) = byteArrayRead p.data (legOffNat j + o)

end Percolator.Verify.WindDownReachabilityInternal
namespace Percolator.Verify.WindDownReachability
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachabilityInternal

private theorem legBytesEqC_fields {p' p : ChainAcct} (h : legBytesEqC p' p) {j : Nat} (hj : j < 8) :
    acctLegActive p' j = acctLegActive p j ∧ acctLegSide p' j = acctLegSide p j ∧
    acctLegMarket p' j = acctLegMarket p j ∧ acctLegMarketId p' j = acctLegMarketId p j ∧
    acctLegRawBasis p' j = acctLegRawBasis p j ∧ acctLegPosPnl p' j = acctLegPosPnl p j ∧
    acctLegLockedMm p' j = acctLegLockedMm p j := by
  refine ⟨h j hj LegOff.active.toNat (by decide), h j hj LegOff.side.toNat (by decide),
    Spec.byteArrayReadPubkey_eq_of_bytes (fun b hb => by have : LegOff.market.toNat = 16 := rfl; rw [Nat.add_assoc]; exact h j hj _ (by omega)),
    Spec.byteArrayReadU64_eq_of_bytes (fun b hb => by have : LegOff.marketId.toNat = 8 := rfl; rw [Nat.add_assoc]; exact h j hj _ (by omega)),
    Spec.byteArrayReadU64_eq_of_bytes (fun b hb => by have : LegOff.rawBasis.toNat = 48 := rfl; rw [Nat.add_assoc]; exact h j hj _ (by omega)),
    Spec.byteArrayReadU64_eq_of_bytes (fun b hb => by have : LegOff.posPnl.toNat = 64 := rfl; rw [Nat.add_assoc]; exact h j hj _ (by omega)),
    Spec.byteArrayReadU64_eq_of_bytes (fun b hb => by have : LegOff.lockedMm.toNat = 96 := rfl; rw [Nat.add_assoc]; exact h j hj _ (by omega))⟩

structure AcctDataEqProps (progId : Pubkey) (a' a : ChainAcct) : Prop where
  liveDex  : isLiveDexAcct progId a' ↔ isLiveDexAcct progId a
  liveMkt  : isLiveMktAcct progId a' ↔ isLiveMktAcct progId a
  livePfl  : isLivePflAcct progId a' ↔ isLivePflAcct progId a
  closed   : isClosedAcct progId a' ↔ isClosedAcct progId a
  magic    : acctMagic a' = acctMagic a
  mktDex   : acctMktDex a' = acctMktDex a
  pflDex   : acctPflDex a' = acctPflDex a
  mktId    : acctMktMarketId a' = acctMktMarketId a
  status   : acctMktStatus a' = acctMktStatus a
  rl       : acctMktRawBasisLong a' = acctMktRawBasisLong a
  rs       : acctMktRawBasisShort a' = acctMktRawBasisShort a
  oil      : acctMktOiLong a' = acctMktOiLong a
  ois      : acctMktOiShort a' = acctMktOiShort a
  act      : acctMktActiveLegs a' = acctMktActiveLegs a
  tp       : acctMktTotalPosPnl a' = acctMktTotalPosPnl a
  cap      : acctPflCapital a' = acctPflCapital a
  lk       : acctPflTotalLockedMm a' = acctPflTotalLockedMm a
  nxtId    : acctDexNextMarketId a' = acctDexNextMarketId a
  dCap     : acctDexTotalCapital a' = acctDexTotalCapital a
  dRes     : acctDexTotalResidual a' = acctDexTotalResidual a
  dIns     : acctDexTotalInsurance a' = acctDexTotalInsurance a
  dBuf     : acctDexTotalBuffer a' = acctDexTotalBuffer a
  dRew     : acctDexTotalRewards a' = acctDexTotalRewards a
  legAct   : ∀ j, acctLegActive a' j = acctLegActive a j
  legSide  : ∀ j, acctLegSide a' j = acctLegSide a j
  legMkt   : ∀ j, acctLegMarket a' j = acctLegMarket a j
  legMid   : ∀ j, acctLegMarketId a' j = acctLegMarketId a j
  legRaw   : ∀ j, acctLegRawBasis a' j = acctLegRawBasis a j
  legPnl   : ∀ j, acctLegPosPnl a' j = acctLegPosPnl a j
  legLk    : ∀ j, acctLegLockedMm a' j = acctLegLockedMm a j

theorem acct_eq_data_fields {progId : Pubkey} {a' a : ChainAcct} (hO : a'.owner = a.owner) (hD : a'.data = a.data) :
    AcctDataEqProps progId a' a where
  liveDex := by unfold isLiveDexAcct acctMagic; rw [hO, hD]
  liveMkt := by unfold isLiveMktAcct acctMagic; rw [hO, hD]
  livePfl := by unfold isLivePflAcct acctMagic; rw [hO, hD]
  closed  := by unfold isClosedAcct acctMagic; rw [hO, hD]
  magic   := by unfold acctMagic; rw [hD]
  mktDex  := by unfold acctMktDex; rw [hD]
  pflDex  := by unfold acctPflDex; rw [hD]
  mktId   := by unfold acctMktMarketId; rw [hD]
  status  := by unfold acctMktStatus; rw [hD]
  rl      := by unfold acctMktRawBasisLong; rw [hD]
  rs      := by unfold acctMktRawBasisShort; rw [hD]
  oil     := by unfold acctMktOiLong; rw [hD]
  ois     := by unfold acctMktOiShort; rw [hD]
  act     := by unfold acctMktActiveLegs; rw [hD]
  tp      := by unfold acctMktTotalPosPnl; rw [hD]
  cap     := by unfold acctPflCapital; rw [hD]
  lk      := by unfold acctPflTotalLockedMm; rw [hD]
  nxtId   := by unfold acctDexNextMarketId; rw [hD]
  dCap    := by unfold acctDexTotalCapital; rw [hD]
  dRes    := by unfold acctDexTotalResidual; rw [hD]
  dIns    := by unfold acctDexTotalInsurance; rw [hD]
  dBuf    := by unfold acctDexTotalBuffer; rw [hD]
  dRew    := by unfold acctDexTotalRewards; rw [hD]
  legAct  := fun _ => by unfold acctLegActive; rw [hD]
  legSide := fun _ => by unfold acctLegSide; rw [hD]
  legMkt  := fun _ => by unfold acctLegMarket; rw [hD]
  legMid  := fun _ => by unfold acctLegMarketId; rw [hD]
  legRaw  := fun _ => by unfold acctLegRawBasis; rw [hD]
  legPnl  := fun _ => by unfold acctLegPosPnl; rw [hD]
  legLk   := fun _ => by unfold acctLegLockedMm; rw [hD]

theorem dexLifecycleInv_of_df_data_eq {df : DeploymentFacts} {pflKeys : List Pubkey} {c c' : Chain}
    (hInv : ChainDexLifecycleInv df pflKeys c) (hGlob' : ChainGlobalInv df c')
    (hKeepDf : ∀ k a, c.accts k = some a →
      ((isLiveMktAcct df.percProgId a ∧ acctMktDex a = df.dexKey) ∨
       (isLivePflAcct df.percProgId a ∧ acctPflDex a = df.dexKey) ∨
       isClosedAcct df.percProgId a ∨ k = df.dexKey) →
      ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (hKeepNonDf : ∀ k a, c.accts k = some a → a.owner = df.percProgId → acctMagic a ≠ 0 →
      ∃ a', c'.accts k = some a' ∧ a'.owner = df.percProgId ∧ acctMagic a' ≠ 0 ∧
        (isLiveDexMktBool df a = false → isLiveDexMktBool df a' = false) ∧
        (isLiveDexPflBool df a = false → isLiveDexPflBool df a' = false))
    (hBack : ∀ k a', c'.accts k = some a' →
      ((isLiveMktAcct df.percProgId a' ∧ acctMktDex a' = df.dexKey) ∨
       (isLivePflAcct df.percProgId a' ∧ acctPflDex a' = df.dexKey) ∨
       k = df.dexKey) →
      ∃ a, c.accts k = some a ∧ a.owner = a'.owner ∧ a.data = a'.data) :
    ChainDexLifecycleInv df pflKeys c' := by
  obtain ⟨_, hSide, hCoh, hId, hStr, hSt, mktKeys, d, hD, hLD, hNdM, hMK, hMCov, hPK, hR, hI, hB, hRew, hCap, hPnl⟩ := hInv
  have hBackM : ∀ mk m', c'.accts mk = some m' → isLiveMktAcct df.percProgId m' → acctMktDex m' = df.dexKey →
      ∃ m, c.accts mk = some m ∧ m.owner = m'.owner ∧ m.data = m'.data :=
    fun mk m' hM' hLM' hDM' => hBack mk m' hM' (Or.inl ⟨hLM', hDM'⟩)
  have hBackP : ∀ pk p', c'.accts pk = some p' → isLivePflAcct df.percProgId p' → acctPflDex p' = df.dexKey →
      ∃ p, c.accts pk = some p ∧ p.owner = p'.owner ∧ p.data = p'.data :=
    fun pk p' hP' hLP' hDP' => hBack pk p' hP' (Or.inr (Or.inl ⟨hLP', hDP'⟩))
  have hLegEq : ∀ mk sd k i, legSideRawBasis df c' mk sd k i = legSideRawBasis df c mk sd k i ∧
      legOpenBool df c' mk k i = legOpenBool df c mk k i ∧ legMktPosPnl df c' mk k i = legMktPosPnl df c mk k i := fun mk sd k i => by
    by_cases hC : ∃ p, c.accts k = some p ∧ isLivePflAcct df.percProgId p ∧ acctPflDex p = df.dexKey
    · obtain ⟨p, hP, hLP, hDP⟩ := hC; obtain ⟨p', hP', hO', hDt'⟩ := hKeepDf k p hP (Or.inr (Or.inl ⟨hLP, hDP⟩))
      have he := acct_eq_data_fields (progId := df.percProgId) hO' hDt'
      have hb0 := isLiveDexPflBool_eq_true_iff.mpr ⟨hLP, hDP⟩
      have hb1 := isLiveDexPflBool_eq_true_iff.mpr ⟨he.livePfl.mpr hLP, he.pflDex.symm ▸ hDP⟩
      unfold legSideRawBasis legOpenBool legMktPosPnl; rw [hP', hP]; dsimp only
      rw [hb1, hb0, he.legAct i, he.legSide i, he.legMkt i, he.legRaw i, he.legPnl i]; exact ⟨rfl, rfl, rfl⟩
    · have b0 : ∀ a, c.accts k = some a → isLiveDexPflBool df a = false := fun a ha =>
        Bool.eq_false_iff.mpr fun h => let hp := isLiveDexPflBool_eq_true_iff.mp h; hC ⟨a, ha, hp.1, hp.2⟩
      have b1 : ∀ a', c'.accts k = some a' → isLiveDexPflBool df a' = false := fun a' ha' =>
        Bool.eq_false_iff.mpr fun h => by
          have hp := isLiveDexPflBool_eq_true_iff.mp h; obtain ⟨a, hA, hO, hDt⟩ := hBackP k a' ha' hp.1 hp.2
          have he := acct_eq_data_fields (progId := df.percProgId) hO hDt
          exact hC ⟨a, hA, he.livePfl.mpr hp.1, he.pflDex.symm ▸ hp.2⟩
      unfold legSideRawBasis legOpenBool legMktPosPnl; cases hc : c.accts k <;> cases hc' : c'.accts k <;> simp [hc, hc', b0, b1]
  have hCovP' : ∀ pk p', c'.accts pk = some p' → isLivePflAcct df.percProgId p' → acctPflDex p' = df.dexKey → pk ∈ pflKeys := fun pk p' hP' hLP' hDP' => by
    obtain ⟨p, hP, hO, hDt⟩ := hBackP pk p' hP' hLP' hDP'; have he := acct_eq_data_fields (progId := df.percProgId) hO hDt
    exact hSide.2.1 pk p hP (he.livePfl.mpr hLP') (he.pflDex.symm ▸ hDP')
  have hSide' : ChainAllMktsSideRawSumInv df c' pflKeys := ⟨hSide.1, hCovP', fun mk m' hM' hLM' hDM' => by
    obtain ⟨m, hM, hO, hDt⟩ := hBackM mk m' hM' hLM' hDM'; have he := acct_eq_data_fields (progId := df.percProgId) hO hDt
    exact sideRawSumInv_preserved_by_frame (hSide.2.2 mk m hM (he.liveMkt.mpr hLM') (he.mktDex.symm ▸ hDM')) hCovP'
      ⟨m', hM', hLM', hDM', fun m0 h0 => by rw [hM] at h0; cases h0; exact ⟨he.rl.symm, he.rs.symm, he.oil.symm, he.ois.symm, he.act.symm⟩⟩
      fun k _ i _ => ⟨(hLegEq mk SIDE_LONG k i).1, (hLegEq mk SIDE_SHORT k i).1, (hLegEq mk SIDE_LONG k i).2.1⟩⟩
  have hCoh' : ChainAllPflLegCoherent df c' := fun pk p' i hP' hLP' hDP' hi hA => by
    obtain ⟨p, hP, hO, hDt⟩ := hBackP pk p' hP' hLP' hDP'; have he := acct_eq_data_fields (progId := df.percProgId) hO hDt
    rw [← he.legSide i, ← he.legRaw i]; exact hCoh pk p i hP (he.livePfl.mpr hLP') (he.pflDex.symm ▸ hDP') hi (by rw [he.legAct i]; exact hA)
  obtain ⟨d', hD', hDO, hDDt⟩ := hKeepDf df.dexKey d hD (Or.inr (Or.inr (Or.inr rfl)))
  have hed := acct_eq_data_fields (progId := df.percProgId) hDO hDDt
  have hLD' : isLiveDexAcct df.percProgId d' := hed.liveDex.mpr hLD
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
    obtain ⟨a', hA', hOa, hDta⟩ : ∃ a', c'.accts (acctLegMarket p j) = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data := by
      rcases hCase with ⟨hLA, hDA, _⟩ | ⟨hClA, _⟩
      · exact hKeepDf _ a hA (Or.inl ⟨hLA, hDA⟩)
      · exact hKeepDf _ a hA (Or.inr (Or.inr (Or.inl hClA)))
    have hea := acct_eq_data_fields (progId := df.percProgId) hOa hDta
    refine ⟨⟨d', hD', by rw [← he.legMid j, hed.nxtId]; exact hLt⟩,
      fun i hi hAi hEq => hS.2.1 i hi (by rw [he.legAct i]; exact hAi) (by rw [he.legMid i, he.legMid j]; exact hEq),
      ⟨a', by rw [← he.legMkt j]; exact hA', ?_⟩,
      fun mk m' hM' hLM' hDM' hEq => by
        obtain ⟨m, hM, hOm, hDtm⟩ := hBackM mk m' hM' hLM' hDM'; have hem := acct_eq_data_fields (progId := df.percProgId) hOm hDtm
        rw [← he.legMkt j]; exact hS.2.2.2.1 mk m hM (hem.liveMkt.mpr hLM') (hem.mktDex.symm ▸ hDM') (by rw [he.legMid j, hem.mktId]; exact hEq),
      fun mk m' hM' hLM' hDM' hEq => by
        obtain ⟨m, hM, hOm, hDtm⟩ := hBackM mk m' hM' hLM' hDM'; have hem := acct_eq_data_fields (progId := df.percProgId) hOm hDtm
        rw [← he.legMid j, ← hem.mktId]; exact hS.2.2.2.2 mk m hM (hem.liveMkt.mpr hLM') (hem.mktDex.symm ▸ hDM') (by rw [he.legMkt j]; exact hEq)⟩
    rcases hCase with ⟨hLA, hDA, hIdA⟩ | ⟨hClA, hFl⟩
    · exact Or.inl ⟨hea.liveMkt.mpr hLA, hea.mktDex.symm ▸ hDA, by rw [← he.legMid j, hea.mktId]; exact hIdA⟩
    · exact Or.inr ⟨hea.closed.mpr hClA, by rw [← he.legSide j]; exact hFl⟩
  have hAllSt' : ChainAllMktsStatusInv df c' := fun mk m' hM' hLM' hDM' => by
    obtain ⟨m, hM, hO, hDt⟩ := hBackM mk m' hM' hLM' hDM'; have he := acct_eq_data_fields (progId := df.percProgId) hO hDt
    rw [← he.status]; exact hSt mk m hM (he.liveMkt.mpr hLM') (he.mktDex.symm ▸ hDM')
  have hMKOth : ∀ (f : ChainAcct → UInt64), (∀ a' a, a'.owner = a.owner → a'.data = a.data → f a' = f a) →
      ∀ k ∈ mktKeys, mktBucketNat df f c' k = mktBucketNat df f c k := fun f hf k hk => by
    obtain ⟨a, hA, hO, hM⟩ := hMK k hk
    by_cases hB0 : isLiveDexMktBool df a = true
    · have hLm := isLiveDexMktBool_eq_true_iff.mp hB0
      obtain ⟨a', hA', hO', hDt'⟩ := hKeepDf k a hA (Or.inl hLm)
      unfold mktBucketNat isLiveDexMktBool acctMagic acctMktDex; rw [hA, hA']; dsimp only; rw [hO', hDt', hf a' a hO' hDt']
    · have hBF := Bool.eq_false_iff.mpr hB0
      obtain ⟨a', hA', _, _, hBF', _⟩ := hKeepNonDf k a hA hO hM
      unfold mktBucketNat; rw [hA, hA']; simp [hBF, hBF' hBF]
  have hPKOth : ∀ k ∈ pflKeys, pflTotalCapNat df c' k = pflTotalCapNat df c k := fun k hk => by
    obtain ⟨a, hA, hO, hM⟩ := hPK k hk
    by_cases hB0 : isLiveDexPflBool df a = true
    · have hLp := isLiveDexPflBool_eq_true_iff.mp hB0
      obtain ⟨a', hA', hO', hDt'⟩ := hKeepDf k a hA (Or.inr (Or.inl hLp))
      unfold pflTotalCapNat isLiveDexPflBool acctMagic acctPflDex acctPflCapital acctPflTotalLockedMm; rw [hA, hA']; dsimp only; rw [hO', hDt']
    · have hBF := Bool.eq_false_iff.mpr hB0
      obtain ⟨a', hA', _, _, _, hBF'⟩ := hKeepNonDf k a hA hO hM
      unfold pflTotalCapNat; rw [hA, hA']; simp [hBF, hBF' hBF]
  refine ⟨hGlob', hSide', hCoh', hAllId', hAllStr', hAllSt', mktKeys, d', hD', hLD', hNdM,
    fun k hk => let ⟨a, hA, hO, hM⟩ := hMK k hk; let ⟨a', hA', hO', hM', _⟩ := hKeepNonDf k a hA hO hM; ⟨a', hA', hO', hM'⟩,
    fun mk m' hM' hLM' hDM' => by
      obtain ⟨m, hM, hO, hDt⟩ := hBackM mk m' hM' hLM' hDM'; have he := acct_eq_data_fields (progId := df.percProgId) hO hDt
      exact hMCov mk m hM (he.liveMkt.mpr hLM') (he.mktDex.symm ▸ hDM'),
    fun k hk => let ⟨a, hA, hO, hM⟩ := hPK k hk; let ⟨a', hA', hO', hM', _⟩ := hKeepNonDf k a hA hO hM; ⟨a', hA', hO', hM'⟩,
    by rw [sumListMap_congr _ _ mktKeys (hMKOth _ fun _ _ _ hd => by unfold acctMktRealizedPool; rw [hd]), hed.dRes]; exact hR,
    by rw [sumListMap_congr _ _ mktKeys (hMKOth _ fun _ _ _ hd => by unfold acctMktInsurance; rw [hd]), hed.dIns]; exact hI,
    by rw [sumListMap_congr _ _ mktKeys (hMKOth _ fun _ _ _ hd => by unfold acctMktBuffer; rw [hd]), hed.dBuf]; exact hB,
    by rw [sumListMap_congr _ _ mktKeys (hMKOth _ fun _ _ _ hd => by unfold acctMktRewardAccrued; rw [hd]), hed.dRew]; exact hRew,
    by rw [sumListMap_congr _ _ pflKeys hPKOth, hed.dCap]; exact hCap,
    fun mk m' hM' hLM' hDM' => by
      obtain ⟨m, hM, hO, hDt⟩ := hBackM mk m' hM' hLM' hDM'; have he := acct_eq_data_fields (progId := df.percProgId) hO hDt
      have hEq := sumChainLegs_congr (legMktPosPnl df c' mk) (legMktPosPnl df c mk) MAX_LEGS.toNat pflKeys fun k _ i _ => (hLegEq mk SIDE_LONG k i).2.2
      rw [hEq, ← he.tp]; exact hPnl mk m hM (he.liveMkt.mpr hLM') (he.mktDex.symm ▸ hDM')⟩

end Percolator.Verify.WindDownReachability
namespace Percolator.Verify.WindDownReachabilityInternal
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachability

theorem dexLifecycleInv_of_dex_pair {df : DeploymentFacts} {pflKeys : List Pubkey} {c c' : Chain}
    {k1 : Pubkey} {dPre d' a1 a1' : ChainAcct}
    (hInv : ChainDexLifecycleInv df pflKeys c) (hGlob' : ChainGlobalInv df c')
    (hDPre : c.accts df.dexKey = some dPre) (hLD : isLiveDexAcct df.percProgId dPre)
    (hD' : c'.accts df.dexKey = some d') (hLD' : isLiveDexAcct df.percProgId d')
    (hNxt' : acctDexNextMarketId d' = acctDexNextMarketId dPre)
    (hNe : k1 ≠ df.dexKey) (h1 : c.accts k1 = some a1) (h1' : c'.accts k1 = some a1')
    (hClean : ∀ k a, k ≠ df.dexKey → k ≠ k1 → (c.accts k = some a → a.owner = df.percProgId → acctMagic a ≠ 0 → c'.accts k = some a) ∧
      (c'.accts k = some a → a.owner = df.percProgId → (acctMagic a = MAGIC_MARKET ∨ acctMagic a = MAGIC_PORTFOLIO ∨ k = df.dexKey) → c.accts k = some a))
    (hOwn : a1'.owner = a1.owner) (hSz : a1'.data.size = a1.data.size) (hMag : acctMagic a1' = acctMagic a1)
    (hNotCl : ¬ isClosedAcct df.percProgId a1)
    (hMkt : isLiveMktAcct df.percProgId a1 →
      acctMktDex a1' = acctMktDex a1 ∧ acctMktMarketId a1' = acctMktMarketId a1 ∧
      acctMktOiLong a1' = acctMktOiLong a1 ∧ acctMktOiShort a1' = acctMktOiShort a1 ∧
      acctMktRawBasisLong a1' = acctMktRawBasisLong a1 ∧ acctMktRawBasisShort a1' = acctMktRawBasisShort a1 ∧
      acctMktActiveLegs a1' = acctMktActiveLegs a1 ∧ acctMktTotalPosPnl a1' = acctMktTotalPosPnl a1 ∧
      (acctMktDex a1 = df.dexKey → acctMktStatus a1' = STATUS_ACTIVE ∨ acctMktStatus a1' = STATUS_WINDDOWN ∨ acctMktStatus a1' = STATUS_RESOLVED))
    (hPfl : isLivePflAcct df.percProgId a1 →
      acctPflDex a1' = acctPflDex a1 ∧ acctPflTotalLockedMm a1' = acctPflTotalLockedMm a1 ∧ legBytesEqC a1' a1)
    (hBktR : (if isLiveDexMktBool df a1' then (acctMktRealizedPool a1').toNat else 0) + (acctDexTotalResidual dPre).toNat =
      (if isLiveDexMktBool df a1 then (acctMktRealizedPool a1).toNat else 0) + (acctDexTotalResidual d').toNat)
    (hBktI : (if isLiveDexMktBool df a1' then (acctMktInsurance a1').toNat else 0) + (acctDexTotalInsurance dPre).toNat =
      (if isLiveDexMktBool df a1 then (acctMktInsurance a1).toNat else 0) + (acctDexTotalInsurance d').toNat)
    (hBktB : (if isLiveDexMktBool df a1' then (acctMktBuffer a1').toNat else 0) + (acctDexTotalBuffer dPre).toNat =
      (if isLiveDexMktBool df a1 then (acctMktBuffer a1).toNat else 0) + (acctDexTotalBuffer d').toNat)
    (hBktF : (if isLiveDexMktBool df a1' then (acctMktRewardAccrued a1').toNat else 0) + (acctDexTotalRewards dPre).toNat =
      (if isLiveDexMktBool df a1 then (acctMktRewardAccrued a1).toNat else 0) + (acctDexTotalRewards d').toNat)
    (hBktC : pflTotalCapNat df c' k1 + (acctDexTotalCapital dPre).toNat ≤ pflTotalCapNat df c k1 + (acctDexTotalCapital d').toNat) :
    ChainDexLifecycleInv df pflKeys c' := by
  obtain ⟨_, hSide, hCoh, hId, hStr, hSt, mktKeys, d0, hD0, _, hNdM, hMK, hMCov, hPK, hR, hI, hB, hRew, hCap, hPnl⟩ := hInv
  rw [hDPre] at hD0; cases hD0
  have hKeep : ∀ k a, c.accts k = some a → a.owner = df.percProgId → acctMagic a ≠ 0 →
      ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data.size = a.data.size ∧ acctMagic a' = acctMagic a := fun k a hA hO hM => by
    by_cases hkd : k = df.dexKey; · subst hkd; rw [hDPre] at hA; cases hA; exact ⟨d', hD', hLD'.1.trans hLD.1.symm, hLD'.2.1.trans hLD.2.1.symm, hLD'.2.2.trans hLD.2.2.symm⟩
    by_cases hk1 : k = k1; · subst hk1; rw [h1] at hA; cases hA; exact ⟨a1', h1', hOwn, hSz, hMag⟩
    exact ⟨a, (hClean k a hkd hk1).1 hA hO hM, rfl, rfl, rfl⟩
  have hBackM : ∀ mk m', c'.accts mk = some m' → isLiveMktAcct df.percProgId m' → acctMktDex m' = df.dexKey →
      ∃ m, c.accts mk = some m ∧ isLiveMktAcct df.percProgId m ∧ acctMktDex m = df.dexKey ∧
      acctMktMarketId m' = acctMktMarketId m ∧ acctMktOiLong m' = acctMktOiLong m ∧ acctMktOiShort m' = acctMktOiShort m ∧
      acctMktRawBasisLong m' = acctMktRawBasisLong m ∧ acctMktRawBasisShort m' = acctMktRawBasisShort m ∧
      acctMktActiveLegs m' = acctMktActiveLegs m ∧ acctMktTotalPosPnl m' = acctMktTotalPosPnl m := fun mk m' hM' hLM' hDM' => by
    by_cases hkd : mk = df.dexKey; · subst hkd; rw [hD'] at hM'; cases hM'; exact absurd hLM' (isLiveDexAcct_not_mkt hLD')
    by_cases hk1 : mk = k1
    · subst hk1; rw [h1'] at hM'; cases hM'; have hLM : isLiveMktAcct df.percProgId a1 := ⟨hOwn ▸ hLM'.1, hSz ▸ hLM'.2.1, hMag ▸ hLM'.2.2⟩
      have hm := hMkt hLM; exact ⟨a1, h1, hLM, hm.1.symm.trans hDM', hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1⟩
    · exact ⟨m', (hClean mk m' hkd hk1).2 hM' hLM'.1 (Or.inl hLM'.2.2), hLM', hDM', rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hBackP : ∀ pk p', c'.accts pk = some p' → isLivePflAcct df.percProgId p' → acctPflDex p' = df.dexKey →
      ∃ p, c.accts pk = some p ∧ isLivePflAcct df.percProgId p ∧ acctPflDex p = df.dexKey ∧
      acctPflTotalLockedMm p' = acctPflTotalLockedMm p ∧ legBytesEqC p' p := fun pk p' hP' hLP' hDP' => by
    by_cases hkd : pk = df.dexKey; · subst hkd; rw [hD'] at hP'; cases hP'; exact absurd hLP' (isLiveDexAcct_not_pfl hLD')
    by_cases hk1 : pk = k1
    · subst hk1; rw [h1'] at hP'; cases hP'; have hLP : isLivePflAcct df.percProgId a1 := ⟨hOwn ▸ hLP'.1, hSz ▸ hLP'.2.1, hMag ▸ hLP'.2.2⟩
      have hp := hPfl hLP; exact ⟨a1, h1, hLP, hp.1.symm.trans hDP', hp.2.1, hp.2.2⟩
    · exact ⟨p', (hClean pk p' hkd hk1).2 hP' hLP'.1 (Or.inr (Or.inl hLP'.2.2)), hLP', hDP', rfl, fun _ _ _ _ => rfl⟩
  have hKeepP : ∀ pk p, c.accts pk = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey →
      ∃ p', c'.accts pk = some p' ∧ isLivePflAcct df.percProgId p' ∧ acctPflDex p' = df.dexKey ∧ legBytesEqC p' p := fun pk p hP hLP hDP => by
    by_cases hkd : pk = df.dexKey; · subst hkd; rw [hDPre] at hP; cases hP; exact absurd hLP (isLiveDexAcct_not_pfl hLD)
    by_cases hk1 : pk = k1
    · subst hk1; rw [h1] at hP; cases hP; have hp := hPfl hLP
      exact ⟨a1', h1', ⟨hOwn.trans hLP.1, hSz.trans hLP.2.1, hMag.trans hLP.2.2⟩, hp.1.trans hDP, hp.2.2⟩
    · exact ⟨p, (hClean pk p hkd hk1).1 hP hLP.1 (by rw [hLP.2.2]; decide), hLP, hDP, fun _ _ _ _ => rfl⟩
  have hCovP' : ∀ pk p', c'.accts pk = some p' → isLivePflAcct df.percProgId p' → acctPflDex p' = df.dexKey → pk ∈ pflKeys := fun pk p' hP' hLP' hDP' => by
    obtain ⟨p, hP, hLP, hDP, _⟩ := hBackP pk p' hP' hLP' hDP'; exact hSide.2.1 pk p hP hLP hDP
  have hLegEq : ∀ mk sd k i, i < MAX_LEGS.toNat → (sd = SIDE_LONG ∨ sd = SIDE_SHORT) →
      legSideRawBasis df c' mk sd k i = legSideRawBasis df c mk sd k i ∧
      legOpenBool df c' mk k i = legOpenBool df c mk k i ∧
      legMktPosPnl df c' mk k i = legMktPosPnl df c mk k i := fun mk sd k i hi _ => by
    by_cases hC : ∃ p, c.accts k = some p ∧ isLivePflAcct df.percProgId p ∧ acctPflDex p = df.dexKey
    · obtain ⟨p, hP, hLP, hDP⟩ := hC; obtain ⟨p', hP', hLP', hDP', hLB⟩ := hKeepP k p hP hLP hDP
      have hF := legBytesEqC_fields hLB hi; have hB1 := isLiveDexPflBool_eq_true_iff.mpr ⟨hLP', hDP'⟩; have hB0 := isLiveDexPflBool_eq_true_iff.mpr ⟨hLP, hDP⟩
      unfold legSideRawBasis legOpenBool legMktPosPnl; rw [hP', hP]; dsimp only
      rw [hB1, hB0, hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1]; exact ⟨rfl, rfl, rfl⟩
    · have b0 : ∀ a, c.accts k = some a → isLiveDexPflBool df a = false := fun a ha =>
        Bool.eq_false_iff.mpr fun h => let hp := isLiveDexPflBool_eq_true_iff.mp h; hC ⟨a, ha, hp.1, hp.2⟩
      have b1 : ∀ a', c'.accts k = some a' → isLiveDexPflBool df a' = false := fun a' ha' =>
        Bool.eq_false_iff.mpr fun h => let hp := isLiveDexPflBool_eq_true_iff.mp h
          let ⟨p, hP, hLP, hDP, _⟩ := hBackP k a' ha' hp.1 hp.2; hC ⟨p, hP, hLP, hDP⟩
      unfold legSideRawBasis legOpenBool legMktPosPnl
      cases hc : c.accts k <;> cases hc' : c'.accts k <;> simp [hc, hc', b0, b1]
  have hSide' : ChainAllMktsSideRawSumInv df c' pflKeys := ⟨hSide.1, hCovP', fun mk m' hM' hLM' hDM' => by
    obtain ⟨m, hM, hLM, hDM, _, hOL, hOS, hRL, hRS, hAct, _⟩ := hBackM mk m' hM' hLM' hDM'
    exact sideRawSumInv_preserved_by_frame (hSide.2.2 mk m hM hLM hDM) hCovP' ⟨m', hM', hLM', hDM', fun m0 h0 => by rw [hM] at h0; cases h0; exact ⟨hRL, hRS, hOL, hOS, hAct⟩⟩
      fun k _ i hi => ⟨(hLegEq mk SIDE_LONG k i hi (Or.inl rfl)).1, (hLegEq mk SIDE_SHORT k i hi (Or.inr rfl)).1, (hLegEq mk SIDE_LONG k i hi (Or.inl rfl)).2.1⟩⟩
  have hCoh' : ChainAllPflLegCoherent df c' := fun pk p' i hP' hLP' hDP' hi hA => by
    obtain ⟨p, hP, hLP, hDP, _, hLB⟩ := hBackP pk p' hP' hLP' hDP'; have hF := legBytesEqC_fields hLB hi
    rw [hF.2.1, hF.2.2.2.2.1]; exact hCoh pk p i hP hLP hDP hi (by rw [← hF.1]; exact hA)
  obtain ⟨dId, hDId, _, hNxtGe, hIdRng, hIdInj⟩ := hId; rw [hDPre] at hDId; cases hDId
  have hAllId' : ChainAllMktsIdInv df c' := ⟨d', hD', hLD', by rw [hNxt']; exact hNxtGe,
    fun mk m' hM' hLM' hDM' => by obtain ⟨m, hM, hLM, hDM, hMid, _⟩ := hBackM mk m' hM' hLM' hDM'; rw [hMid, hNxt']; exact hIdRng mk m hM hLM hDM,
    fun mk1 mk2 m1 m2 h1' hL1 hD1 h2' hL2 hD2 hEq => by
      obtain ⟨m1P, h1P, hL1P, hD1P, hMid1, _⟩ := hBackM mk1 m1 h1' hL1 hD1; obtain ⟨m2P, h2P, hL2P, hD2P, hMid2, _⟩ := hBackM mk2 m2 h2' hL2 hD2
      exact hIdInj mk1 mk2 m1P m2P h1P hL1P hD1P h2P hL2P hD2P (hMid1.symm.trans (hEq.trans hMid2))⟩
  have hAllStr' : ChainAllPflStructInv df c' := fun pk p' hP' hLP' hDP' => by
    obtain ⟨p, hP, hLP, hDP, hLk', hLB⟩ := hBackP pk p' hP' hLP' hDP'; have hPS := hStr pk p hP hLP hDP
    have hLSum : pflLockedMmSumNat p' = pflLockedMmSumNat p := sumN_congr _ _ 8 fun j hj => by rw [(legBytesEqC_fields hLB hj).2.2.2.2.2.2]
    refine ⟨by rw [hLSum, hLk']; exact hPS.1, fun j hj hA0 => ?_, fun j hj hAct => ?_⟩
    · have hF := legBytesEqC_fields hLB hj; rw [hF.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2]; exact hPS.2.1 j hj (by rw [← hF.1]; exact hA0)
    · have hF := legBytesEqC_fields hLB hj; have hS := hPS.2.2 j hj (by rw [← hF.1]; exact hAct)
      obtain ⟨d0, hD0, hLt⟩ := hS.1; rw [hDPre] at hD0; cases hD0
      refine ⟨⟨d', hD', by rw [hF.2.2.2.1, hNxt']; exact hLt⟩,
        fun i hi hAi hEq => by have fi := legBytesEqC_fields hLB hi; exact hS.2.1 i hi (by rw [← fi.1]; exact hAi) (fi.2.2.2.1.symm.trans (hEq.trans hF.2.2.2.1)),
        ?_, fun mk m' hM' hLM' hDM' hEq => by
          obtain ⟨m, hM, hLM, hDM, hMid, _⟩ := hBackM mk m' hM' hLM' hDM'
          exact hF.2.2.1.trans (hS.2.2.2.1 mk m hM hLM hDM (hF.2.2.2.1.symm.trans (hEq.trans hMid))),
        fun mk m' hM' hLM' hDM' hEq => by
          obtain ⟨m, hM, hLM, hDM, hMid, _⟩ := hBackM mk m' hM' hLM' hDM'
          exact hF.2.2.2.1.trans ((hS.2.2.2.2 mk m hM hLM hDM (hF.2.2.1.symm.trans hEq)).trans hMid.symm)⟩
      obtain ⟨a, hA, hCase⟩ := hS.2.2.1; rw [hF.2.2.1]
      rcases hCase with ⟨hLA, hDA, hIdA⟩ | ⟨hClA, hFl⟩
      · by_cases hkd : acctLegMarket p j = df.dexKey; · rw [hkd, hDPre] at hA; cases hA; exact absurd hLA (isLiveDexAcct_not_mkt hLD)
        by_cases hk1 : acctLegMarket p j = k1
        · rw [hk1, h1] at hA; cases hA; have hm := hMkt hLA
          exact ⟨a1', hk1 ▸ h1', Or.inl ⟨⟨hOwn.trans hLA.1, hSz.trans hLA.2.1, hMag.trans hLA.2.2⟩, hm.1.trans hDA, hF.2.2.2.1.trans (hIdA.trans hm.2.1.symm)⟩⟩
        · exact ⟨a, (hClean _ a hkd hk1).1 hA hLA.1 (by rw [hLA.2.2]; decide), Or.inl ⟨hLA, hDA, hF.2.2.2.1.trans hIdA⟩⟩
      · have hNeD : acctLegMarket p j ≠ df.dexKey := fun e => by rw [e, hDPre] at hA; cases hA; exact isLiveDexAcct_not_closed hLD hClA
        have hNe1 : acctLegMarket p j ≠ k1 := fun e => by rw [e, h1] at hA; cases hA; exact hNotCl hClA
        exact ⟨a, (hClean _ a hNeD hNe1).1 hA hClA.1 (by rw [hClA.2.2]; decide), Or.inr ⟨hClA, by rw [hF.2.1]; exact hFl⟩⟩
  have hAllSt' : ChainAllMktsStatusInv df c' := fun mk m' hM' hLM' hDM' => by
    by_cases hkd : mk = df.dexKey; · subst hkd; rw [hD'] at hM'; cases hM'; exact absurd hLM' (isLiveDexAcct_not_mkt hLD')
    by_cases hk1 : mk = k1
    · subst hk1; rw [h1'] at hM'; cases hM'; have hLM : isLiveMktAcct df.percProgId a1 := ⟨hOwn ▸ hLM'.1, hSz ▸ hLM'.2.1, hMag ▸ hLM'.2.2⟩
      have hm := hMkt hLM; exact hm.2.2.2.2.2.2.2.2 (hm.1.symm.trans hDM')
    · exact hSt mk m' ((hClean mk m' hkd hk1).2 hM' hLM'.1 (Or.inl hLM'.2.2)) hLM' hDM'
  have hBkt1 : ∀ {f : ChainAcct → UInt64} {d0 d1 : Nat},
      (∀ k ∈ mktKeys, k ≠ k1 → mktBucketNat df f c' k = mktBucketNat df f c k) →
      sumListMap (mktBucketNat df f c) mktKeys ≤ d0 →
      (if isLiveDexMktBool df a1' then (f a1').toNat else 0) + d0 =
      (if isLiveDexMktBool df a1 then (f a1).toNat else 0) + d1 →
      sumListMap (mktBucketNat df f c') mktKeys ≤ d1 := fun {f d0 d1} hOth hSum hEq => by
    by_cases hk1 : k1 ∈ mktKeys
    · have hB0 : mktBucketNat df f c k1 = if isLiveDexMktBool df a1 then (f a1).toNat else 0 := by unfold mktBucketNat; rw [h1]
      have hB1 : mktBucketNat df f c' k1 = if isLiveDexMktBool df a1' then (f a1').toNat else 0 := by unfold mktBucketNat; rw [h1']
      exact sumListMap_update_one_le _ _ mktKeys k1 d0 d1 hNdM hk1 hOth hSum (by rw [hB0, hB1]; exact Nat.le_of_eq hEq)
    · have hc : sumListMap (mktBucketNat df f c') mktKeys = sumListMap (mktBucketNat df f c) mktKeys :=
        sumListMap_congr _ _ mktKeys fun k hk => hOth k hk (fun e => hk1 (e ▸ hk))
      have hNotM : isLiveDexMktBool df a1 = false := Bool.eq_false_iff.mpr fun h =>
        let hm := isLiveDexMktBool_eq_true_iff.mp h; hk1 (hMCov k1 a1 h1 hm.1 hm.2)
      have hNotM' : isLiveDexMktBool df a1' = false := Bool.eq_false_iff.mpr fun h => by
        have hm' := isLiveDexMktBool_eq_true_iff.mp h
        have hLM : isLiveMktAcct df.percProgId a1 := ⟨hOwn ▸ hm'.1.1, hSz ▸ hm'.1.2.1, hMag ▸ hm'.1.2.2⟩
        exact hk1 (hMCov k1 a1 h1 hLM ((hMkt hLM).1.symm.trans hm'.2))
      simp only [hNotM, hNotM', Bool.false_eq_true, ↓reduceIte] at hEq; rw [hc]; omega
  have hMKOth : ∀ f k, k ∈ mktKeys → k ≠ k1 → mktBucketNat df f c' k = mktBucketNat df f c k := fun f k hk hne1 => by
    obtain ⟨a, hA, hO, hM⟩ := hMK k hk
    by_cases hkd : k = df.dexKey
    · subst hkd; rw [hDPre] at hA; cases hA
      have b0 : isLiveDexMktBool df dPre = false := Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_mkt hLD (isLiveDexMktBool_eq_true_iff.mp h).1
      have b1 : isLiveDexMktBool df d' = false := Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_mkt hLD' (isLiveDexMktBool_eq_true_iff.mp h).1
      unfold mktBucketNat; rw [hDPre, hD']; simp [b0, b1]
    · unfold mktBucketNat; rw [hA, (hClean k a hkd hne1).1 hA hO hM]
  have hCap' : sumListMap (pflTotalCapNat df c') pflKeys ≤ (acctDexTotalCapital d').toNat := by
    by_cases hk1 : k1 ∈ pflKeys
    · exact sumListMap_update_one_le _ _ pflKeys k1 _ _ hSide.1 hk1 (fun k hk hne1 => by
        obtain ⟨a, hA, hO, hM⟩ := hPK k hk; by_cases hkd : k = df.dexKey
        · subst hkd; rw [hDPre] at hA; cases hA
          have b0 : isLiveDexPflBool df dPre = false := Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_pfl hLD (isLiveDexPflBool_eq_true_iff.mp h).1
          have b1 : isLiveDexPflBool df d' = false := Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_pfl hLD' (isLiveDexPflBool_eq_true_iff.mp h).1
          unfold pflTotalCapNat; rw [hDPre, hD']; simp [b0, b1]
        · unfold pflTotalCapNat; rw [hA, (hClean k a hkd hne1).1 hA hO hM]) hCap hBktC
    · have hc : sumListMap (pflTotalCapNat df c') pflKeys = sumListMap (pflTotalCapNat df c) pflKeys :=
        sumListMap_congr _ _ pflKeys fun k hk => by
          obtain ⟨a, hA, hO, hM⟩ := hPK k hk; have hne1 : k ≠ k1 := fun e => hk1 (e ▸ hk)
          by_cases hkd : k = df.dexKey
          · subst hkd; rw [hDPre] at hA; cases hA
            have b0 : isLiveDexPflBool df dPre = false := Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_pfl hLD (isLiveDexPflBool_eq_true_iff.mp h).1
            have b1 : isLiveDexPflBool df d' = false := Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_pfl hLD' (isLiveDexPflBool_eq_true_iff.mp h).1
            unfold pflTotalCapNat; rw [hDPre, hD']; simp [b0, b1]
          · unfold pflTotalCapNat; rw [hA, (hClean k a hkd hne1).1 hA hO hM]
      have hNotP : pflTotalCapNat df c k1 = 0 := by
        unfold pflTotalCapNat; rw [h1]; dsimp only
        rw [Bool.eq_false_iff.mpr fun h => let hm := isLiveDexPflBool_eq_true_iff.mp h; hk1 (hSide.2.1 k1 a1 h1 hm.1 hm.2)]
        rfl
      have hNotP' : pflTotalCapNat df c' k1 = 0 := by
        unfold pflTotalCapNat; rw [h1']; dsimp only
        rw [Bool.eq_false_iff.mpr fun h =>
          let hm' := isLiveDexPflBool_eq_true_iff.mp h
          let hLP : isLivePflAcct df.percProgId a1 := ⟨hOwn ▸ hm'.1.1, hSz ▸ hm'.1.2.1, hMag ▸ hm'.1.2.2⟩
          hk1 (hSide.2.1 k1 a1 h1 hLP ((hPfl hLP).1.symm.trans hm'.2))]
        rfl
      rw [hNotP, hNotP'] at hBktC; rw [hc]; omega
  refine ⟨hGlob', hSide', hCoh', hAllId', hAllStr', hAllSt', mktKeys, d', hD', hLD', hNdM,
    fun k hk => let ⟨a, hA, hO, hM⟩ := hMK k hk; let ⟨a', hA', hO', _, hM'⟩ := hKeep k a hA hO hM
      ⟨a', hA', hO'.trans hO, by rw [hM']; exact hM⟩,
    fun mk m' hM' hLM' hDM' => let ⟨m, hM, hLM, hDM, _⟩ := hBackM mk m' hM' hLM' hDM'; hMCov mk m hM hLM hDM,
    fun k hk => let ⟨a, hA, hO, hM⟩ := hPK k hk; let ⟨a', hA', hO', _, hM'⟩ := hKeep k a hA hO hM
      ⟨a', hA', hO'.trans hO, by rw [hM']; exact hM⟩,
    hBkt1 (fun k hk hne1 => hMKOth _ k hk hne1) hR hBktR,
    hBkt1 (fun k hk hne1 => hMKOth _ k hk hne1) hI hBktI,
    hBkt1 (fun k hk hne1 => hMKOth _ k hk hne1) hB hBktB,
    hBkt1 (fun k hk hne1 => hMKOth _ k hk hne1) hRew hBktF,
    hCap', fun mk m' hM' hLM' hDM' => by
      obtain ⟨m, hM, hLM, hDM, _, _, _, _, _, _, hTP⟩ := hBackM mk m' hM' hLM' hDM'
      have hEq := sumChainLegs_congr (legMktPosPnl df c' mk) (legMktPosPnl df c mk) MAX_LEGS.toNat pflKeys fun k _ i hi => (hLegEq mk SIDE_LONG k i hi (Or.inl rfl)).2.2
      rw [hEq, hTP]; exact hPnl mk m hM hLM hDM⟩

end Percolator.Verify.WindDownReachabilityInternal
namespace Percolator.Verify.WindDownReachability
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachabilityInternal

private theorem prog_checkFreshAccount_ok_iff (acc : AccountView) (progId exactLen : UInt64) (s s' : SvmState) :
    Program.checkFreshAccount acc progId exactLen s = .ok () s' ↔
      s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0 ∧ accOwner s acc = readPubkey s progId ∧
      s.readU64 (acc + ABI.accDataLenOffset) = exactLen ∧
      s.readU32 (AccountView.dataPtr acc + 0) = 0 ∧ s' = s := by
  unfold Program.checkFreshAccount AccountView.dataLen
  constructor
  · intro h
    rcases (bind_ok_iff ..).mp h with ⟨⟨⟩, _, h1, k1⟩; rcases (prog_requireWritable_ok_iff ..).mp h1 with ⟨hW, rfl⟩
    rcases (bind_ok_iff ..).mp k1 with ⟨⟨⟩, _, h2, k2⟩; rcases (prog_requireKeyEq_ok_iff ..).mp h2 with ⟨hOwn, rfl⟩
    simp only [bind_ok_iff, rawLoadU64_ok_iff, loadU32_ok_iff, require_ok_iff, beq_iff_eq] at k2
    rcases k2 with ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨hLen, rfl⟩, _, _, ⟨rfl, rfl⟩, hMag, rfl⟩; exact ⟨hW, hOwn, hLen, hMag, rfl⟩
  · rintro ⟨hW, hOwn, hLen, hMag, rfl⟩
    refine (bind_ok_iff ..).mpr ⟨(), _, (prog_requireWritable_ok_iff ..).mpr ⟨hW, rfl⟩,
      (bind_ok_iff ..).mpr ⟨(), _, (prog_requireKeyEq_ok_iff ..).mpr ⟨hOwn, rfl⟩, ?_⟩⟩
    simp only [bind_ok_iff, rawLoadU64_ok_iff, loadU32_ok_iff, require_ok_iff, beq_iff_eq]
    exact ⟨_, _, ⟨rfl, rfl⟩, (), _, ⟨hLen, rfl⟩, _, _, ⟨rfl, rfl⟩, hMag, rfl⟩

theorem pureM_prog_checkFreshAccount (acc : AccountView) (progId exactLen : UInt64) :
    PureM (Program.checkFreshAccount acc progId exactLen) :=
  fun _ _ _ h => ((prog_checkFreshAccount_ok_iff ..).mp h).2.2.2.2

theorem slot_checked_fresh4 {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {i : Nat} (hi : i < metas.length) (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    {exactLen : UInt64} (hLenGe4 : 4 ≤ exactLen.toNat) (hChk : Program.checkFreshAccount (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) exactLen (serializeTx c metas signers ix progId) = .ok () (serializeTx c metas signers ix progId)) :
    metaIsWritable metas (metas[i]'hi).key = true ∧ ∃ a : ChainAcct, c.accts (metas[i]'hi).key = some a ∧ a.owner = progId ∧ a.data.size = exactLen.toNat ∧ acctMagic a = 0 := by
  rcases (prog_checkFreshAccount_ok_iff ..).mp hChk with ⟨hW, hOwn, hLen, hMag, _⟩
  obtain ⟨a, ha, hAown, hAsz, hAmag, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB hi hnd hLenGe4 ((prog_checkOwnedMagic_ok_iff ..).mpr ⟨hOwn, hLen, hMag, rfl⟩)
  exact ⟨metaIsWritable_of_slot_writable c metas signers ix progId hB hi hnd hW, a, ha, hAown, hAsz, hAmag⟩

end Percolator.Verify.WindDownReachability
namespace Percolator.Verify.WindDownReachabilityInternal
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachability

theorem dirty_mem_clean_data {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix) (Dirty : Pubkey → Prop)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length), ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        Dirty (metas[i]'hi).key → ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x) :
    (∀ k a, ¬ Dirty k → c.accts k = some a → (commitTx c metas signers sPost).accts k = some a) ∧
    (∀ k a', ¬ Dirty k → c.accts k = none → (commitTx c metas signers sPost).accts k = some a' → a'.data.size = 0) :=
  ⟨fun _ _ hd hA => commitTx_unchanged_of_not_dirtyKey_some c metas signers ix progId sPost Dirty hB hMem hd hA,
   fun _ _ hd hN hP => (commitTx_noNoneToLive_of_not_dirtyKey c metas signers ix progId sPost Dirty hB hMem hd hN hP).1⟩

theorem dirty_mem_clean_pair {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix) (Dirty : Pubkey → Prop)
    (hDEx : ∃ d, c.accts df.dexKey = some d)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length), ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        Dirty (metas[i]'hi).key → ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) :
    ∀ k a, ¬ Dirty k →
      (c.accts k = some a → a.owner = df.percProgId → acctMagic a ≠ 0 → (commitTx c metas signers sPost).accts k = some a) ∧
      ((commitTx c metas signers sPost).accts k = some a → a.owner = df.percProgId →
        (acctMagic a = MAGIC_MARKET ∨ acctMagic a = MAGIC_PORTFOLIO ∨ k = df.dexKey) → c.accts k = some a) := by
  have ⟨hF, hN⟩ := dirty_mem_clean_data hB Dirty hMem
  refine fun k a hd => ⟨fun hA _ _ => hF k a hd hA, fun hP _ hMag => ?_⟩
  cases hPre : c.accts k with
  | some a0 => rw [hF k a0 hd hPre] at hP; cases hP; rfl
  | none =>
    have hSz := hN k a hd hPre hP
    rcases hMag with h | h | rfl
    · exact absurd h (by unfold acctMagic; simp [byteArrayReadU32, byteArrayRead, hSz]; decide)
    · exact absurd h (by unfold acctMagic; simp [byteArrayReadU32, byteArrayRead, hSz]; decide)
    · obtain ⟨d, hD⟩ := hDEx; rw [hD] at hPre; cases hPre

theorem dataEq_of_lamDirty_mem {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix) (Dirty LamDirty : Pubkey → Prop)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length), ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        Dirty (metas[i]'hi).key → ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      (∀ (i : Nat) (hi : i < metas.length), ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        LamDirty (metas[i]'hi).key → ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + ABI.accLamportsOffset) 8 x) →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) :
    (∀ k a, ¬ Dirty k → c.accts k = some a →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) ∧
    (∀ k a', ¬ Dirty k → c.accts k = none → (commitTx c metas signers sPost).accts k = some a' → a'.data.size = 0) := by
  have hSlotHdrData : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
      (hND : ¬ Dirty (metas[j]'hj).key), let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      (∀ x, inSpanNat (p + 40) 32 x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
      (∀ x, inSpanNat (p + 80) 8 x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
      (∀ x, inSpanNat (AccountView.dataPtr p) (c.acctOrEmpty (metas[j]'hj).key).data.size x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) := by
    intro j hj hnd hND
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
    have hNW : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI.2.1
    have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
    have h40n : (40 : UInt64).toNat = 40 := rfl; have h80n : (80 : UInt64).toNat = 80 := rfl
    have h72n : ABI.accLamportsOffset.toNat = 72 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
    have h40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 := by
      rw [u64_add_toNat_noWrap (by omega), h40n]
    have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 := by
      rw [u64_add_toNat_noWrap (by omega), h80n]
    have hAg : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨
        inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x ∨
        inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x) →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hx => by
      have hInJ : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
        unfold inSlotFull inSpanNat
        rcases hx with h | h | h <;> unfold inSpanNat at h
        · rw [h40] at h; omega
        · rw [h80] at h; omega
        · rw [hPD] at h; omega
      apply hMem x (by unfold inSlotFull inSpanNat at hInJ; have := hI.1; omega)
      · intro i hi hndi hDi; exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hi hj (fun e => by subst e; exact hND hDi) hndi hnd hInJ
      · intro i hi hndi _ hinL
        by_cases eij : i = j
        · subst eij
          have h72 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + ABI.accLamportsOffset).toNat =
              (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 72 := by rw [u64_add_toNat_noWrap (by omega), h72n]
          unfold inSpan at hinL; rw [h72] at hinL
          rcases hx with h | h | h <;> unfold inSpanNat at h
          · rw [h40] at h; omega
          · rw [h80] at h; omega
          · rw [hPD] at h; omega
        · have hIi := serializeTx_slot_info c metas signers ix df.percProgId hB hi hndi
          have hLFull : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x := by
            unfold inSpan at hinL; unfold inSlotFull inSpanNat
            rw [u64_add_toNat_noWrap (by have := hIi.2.1; omega), h72n] at hinL; omega
          exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hi hj eij hndi hnd hInJ hLFull
    exact ⟨fun x hx => hAg x (Or.inl hx), fun x hx => hAg x (Or.inr (Or.inl hx)), fun x hx => hAg x (Or.inr (Or.inr hx))⟩
  refine ⟨fun k a hND hA => ?_, fun k a' hND hNone hP => ?_⟩
  · obtain ⟨a', hP, hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k a hB hA fun j hj hkj hnd => by
      have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hkj, hA]
      have hS := hSlotHdrData j hj hnd (by rw [hkj]; exact hND)
      exact ⟨hS.1, hS.2.1, by rw [← hOr]; exact hS.2.2⟩
    exact ⟨a', hP, hO, hD⟩
  · exact commitTx_noNoneToLive_of_header_preserved c metas signers ix df.percProgId sPost hB hNone hP fun j hj hkj hnd x hx => by
      have h80 : ABI.accDataLenOffset = 80 := rfl
      rw [h80] at hx; exact (hSlotHdrData j hj hnd (by rw [hkj]; exact hND)).2.1 x hx

end Percolator.Verify.WindDownReachabilityInternal
namespace Percolator.Verify.WindDownReachability
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachabilityInternal

theorem ptr_add {b : UInt64} (c : UInt64) (n : Nat) (h : b.toNat + n < 2 ^ 64)
    (hc : c.toNat = n := by rfl) : (b + c).toNat = b.toNat + n := by
  rw [u64_add_toNat_noWrap (by omega), hc]

end Percolator.Verify.WindDownReachability
namespace Percolator.Verify.WindDownReachabilityInternal
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachability

def StatePres (R : UInt64 → Prop) (m : SolanaM Unit) : Prop :=
  ∀ s s', m s = .ok () s' → s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧ memEqOutside s'.mem s.mem R

theorem statePres_bind {R : UInt64 → Prop} {m1 m2 : SolanaM Unit}
    (h1 : StatePres R m1) (h2 : StatePres R m2) : StatePres R (m1 >>= fun _ => m2) :=
  fun s s' hm => by
    rcases (bind_ok_iff ..).mp hm with ⟨⟨⟩, s1, hA, hB⟩
    exact ⟨(h2 s1 s' hB).1.trans (h1 s s1 hA).1, (h2 s1 s' hB).2.1.trans (h1 s s1 hA).2.1,
      memEqOutside_trans (h2 s1 s' hB).2.2 (h1 s s1 hA).2.2⟩

theorem statePres_weaken' {R1 R2 : UInt64 → Prop} {m : SolanaM Unit}
    (hSub : ∀ x, R1 x → R2 x) (h : StatePres R1 m) : StatePres R2 m :=
  fun s s' hm => let r := h s s' hm; ⟨r.1, r.2.1, memEqOutside_weaken r.2.2 hSub⟩

theorem statePres_storeU8 (p o : UInt64) (v : UInt8) : StatePres (inSpan (p + o) 1) (storeU8 p o v) :=
  fun _ _ h => by rw [storeU8_ok_iff] at h; subst h; exact ⟨rfl, rfl, fun x hx => mem_writeU8_outside _ _ x _ hx⟩

theorem statePres_storeU32 (p o : UInt64) (v : UInt32) (hNW : (p + o).toNat + 4 ≤ 2 ^ 64) :
    StatePres (inSpan (p + o) 4) (storeU32 p o v) :=
  fun _ _ h => by rw [storeU32_ok_iff] at h; subst h; exact ⟨rfl, rfl, fun x hx => mem_writeU32_outside _ _ x _ hNW hx⟩

theorem statePres_storeU64 (p o : UInt64) (v : UInt64) (hNW : (p + o).toNat + 8 ≤ 2 ^ 64) :
    StatePres (inSpan (p + o) 8) (storeU64 p o v) :=
  fun _ _ h => by rw [storeU64_ok_iff] at h; subst h; exact ⟨rfl, rfl, fun x hx => mem_writeU64_outside_span _ _ x _ hNW hx⟩

theorem spl_ttc_frame
    {tokProg source mint dest authority : AccountView} {amount : UInt64} {decimals : UInt8} {s0 sPost : SvmState}
    (hHand : s0.cpiHandler = defaultCpiHandler) (hSpLo : 376 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64) (hTokId : accKey s0 tokProg = splTokenProgId)
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat) (hSrcNW : source.toNat + 253 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 253 < 2 ^ 64)
    (_hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (_hMintNW : mint.toNat + 88 < 2 ^ 64)
    (_hAuthLo : ACC_MEM_LO.toNat ≤ authority.toNat) (_hAuthNW : authority.toNat + 88 < 2 ^ 64)
    (hOk : CPI.tokenTransferChecked tokProg source mint dest authority amount decimals s0 = .ok () sPost) :
    sPost.stackSp = s0.stackSp - 376 ∧ sPost.cpiHandler = s0.cpiHandler ∧
    accOwner s0 source = splTokenProgId ∧ accOwner s0 dest = splTokenProgId ∧
    s0.readU64 (source + ABI.accDataLenOffset) = 165 ∧ s0.readU64 (dest + ABI.accDataLenOffset) = 165 ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpan (AccountView.dataPtr source + 64) 65 x →
      ¬ inSpan (AccountView.dataPtr dest + 64) 8 x → ¬ inSpan (source + ABI.accLamportsOffset) 8 x →
      ¬ inSpan (dest + ABI.accLamportsOffset) 8 x → sPost.mem x = s0.mem x) := by
  rw [SvmProofKit.tokenTransferChecked_eq_bodyC] at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨a, s1, hAl, hOk1⟩; rw [stackAlloc_ok_iff] at hAl; rcases hAl with ⟨haEq, hs1⟩
  have h32 : (32 : UInt64).toNat = 32 := rfl; have hSL : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have haN : a.toNat + 32 = s0.stackSp.toNat := by rw [show a = s0.stackSp - 32 by rw [haEq]; rfl, u64_sub_toNat_noWrap (by omega), h32]; omega
  obtain ⟨sA, hsASp, hsAH, _, hA0, hA1, hA2, hA3, hMem1, hExec⟩ := SvmProofKit.stack_4u64_step (by omega) hOk1
  have hP := SvmProofKit.splTransfer_any_frame (defaultCpiHandler_satisfies_cpiPolicyAgave Pubkey.zero)
    hHand (by rw [hsAH, hs1]) (by rw [hsASp, hs1]) (by omega) (by omega) (by omega) (Nat.le_refl _)
    (fun x hx => (hMem1 x (Or.inr (by omega))).trans (by rw [hs1])) hA0 hA1 hA2 hA3 hTokId ⟨hTokLo, by omega⟩
    ⟨hSrcLo, by omega⟩ ⟨hDstLo, by omega⟩ (fun _ => by omega) (fun _ => by omega) hExec
  exact ⟨hP.1.trans (UInt64.toNat_inj.mp (by have : (344 : UInt64).toNat = 344 := rfl; have : (376 : UInt64).toNat = 376 := rfl; rw [u64_sub_toNat_noWrap (by omega), u64_sub_toNat_noWrap (by omega)]; omega)), hP.2⟩

theorem spl_ttcs_frame
    {tokProg source mint dest pdaAuth : AccountView} {amount : UInt64} {decimals : UInt8}
    {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s0 sPost : SvmState}
    (hHand : s0.cpiHandler = defaultCpiHandler) (hSpLo : 448 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64) (hTokId : accKey s0 tokProg = splTokenProgId)
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat) (hSrcNW : source.toNat + 253 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 253 < 2 ^ 64)
    (_hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (_hMintNW : mint.toNat + 88 < 2 ^ 64)
    (_hAuthLo : ACC_MEM_LO.toNat ≤ pdaAuth.toNat) (_hAuthNW : pdaAuth.toNat + 88 < 2 ^ 64)
    (hOk : CPI.tokenTransferCheckedSigned tokProg source mint dest pdaAuth amount decimals tagU32 keySeedPtr bump s0 = .ok () sPost) :
    sPost.stackSp = s0.stackSp - 448 ∧ sPost.cpiHandler = s0.cpiHandler ∧
    accOwner s0 source = splTokenProgId ∧ accOwner s0 dest = splTokenProgId ∧
    s0.readU64 (source + ABI.accDataLenOffset) = 165 ∧ s0.readU64 (dest + ABI.accDataLenOffset) = 165 ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpan (AccountView.dataPtr source + 64) 65 x →
      ¬ inSpan (AccountView.dataPtr dest + 64) 8 x → ¬ inSpan (source + ABI.accLamportsOffset) 8 x →
      ¬ inSpan (dest + ABI.accLamportsOffset) 8 x → sPost.mem x = s0.mem x) := by
  have hSL : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  exact SvmProofKit.splTransfer_signed_frame_lo (defaultCpiHandler_satisfies_cpiPolicyAgave Pubkey.zero)
    hHand hSpLo hSpHi (by omega) (Nat.le_refl _) hTokLo (by omega) hTokId hSrcLo (by omega) hDstLo (by omega)
    (fun _ => by omega) (fun _ => by omega) hOk

end Percolator.Verify.WindDownReachabilityInternal
namespace Percolator.Verify.WindDownReachability
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachabilityInternal

theorem prog_checkSysProg_ok_iff (sysProg : AccountView) (s s' : SvmState) :
    Program.checkSysProg sysProg s = .ok () s' ↔ accKey s sysProg = Pubkey.zero ∧ s' = s := by
  unfold Program.checkSysProg accKey; rw [bind_ok_iff]; simp only [prog_pubkeyIsZero_ok_iff, require_ok_iff]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, h0, rfl⟩; exact ⟨of_decide_eq_true h0, rfl⟩
  · rintro ⟨h0, rfl⟩; exact ⟨_, _, ⟨rfl, rfl⟩, decide_eq_true h0, rfl⟩

theorem pureM_prog_checkSysProg (sysProg : AccountView) : PureM (Program.checkSysProg sysProg) :=
  fun _ _ _ h => ((prog_checkSysProg_ok_iff ..).mp h).2

end Percolator.Verify.WindDownReachability
namespace Percolator.Verify.WindDownReachabilityInternal
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachability

theorem statePres_storeU16 (p o : UInt64) (v : UInt16) (hNW : (p + o).toNat + 2 ≤ 2 ^ 64) :
    StatePres (inSpan (p + o) 2) (storeU16 p o v) :=
  fun _ _ h => by rw [storeU16_ok_iff] at h; subst h; exact ⟨rfl, rfl, fun x hx => mem_writeU16_outside _ _ x _ hNW hx⟩

theorem statePres_pubkeyCopy (dst src : Ptr) (hNW : dst.toNat + 32 ≤ 2 ^ 64) :
    StatePres (inSpanNat dst 32) (LeanSVM.pubkeyCopy dst src) := fun s s' h => by
  let P := fun {α : Type} (m : SolanaM α) => ∀ s a s', m s = .ok a s' → s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler
  have hB : ∀ {α β} {m : SolanaM α} {f : α → SolanaM β}, P m → (∀ a, P (f a)) → P (m >>= f) := fun hm hf s b s' hm' => by
    rcases (bind_ok_iff ..).mp hm' with ⟨a, s1, h1, h2⟩; exact ⟨(hf a s1 b s' h2).1.trans (hm s a s1 h1).1, (hf a s1 b s' h2).2.trans (hm s a s1 h1).2⟩
  have hL : ∀ p, P (rawLoadU64 p) := fun p s v s' hv => by rw [rawLoadU64_ok_iff] at hv; rw [hv.2]; exact ⟨rfl, rfl⟩
  have hR : ∀ p v, P (rawStoreU64 p v) := fun p v s _ s' hs => by rw [rawStoreU64_ok_iff] at hs; subst hs; exact ⟨rfl, rfl⟩
  have hSp : P (LeanSVM.pubkeyCopy dst src) := by
    unfold LeanSVM.pubkeyCopy; exact hB (hL _) fun _ => hB (hR _ _) fun _ => hB (hL _) fun _ => hB (hR _ _) fun _ => hB (hL _) fun _ => hB (hR _ _) fun _ => hB (hL _) fun _ => hR _ _
  exact ⟨(hSp s () s' h).1, (hSp s () s' h).2, WritesWithin.pubkeyCopy dst src hNW s () s' h⟩

theorem addSubU64At_out {base off amt : UInt64} {isAdd : Bool} {s s' : SvmState}
    (hNW : (base + off).toNat + 8 ≤ 2 ^ 64)
    (hok : (if isAdd then Program.addU64At base off amt else Program.subU64At base off amt) s = .ok () s') :
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    (s'.readU64 (base + off)).toNat = (if isAdd then (s.readU64 (base + off)).toNat + amt.toNat else (s.readU64 (base + off)).toNat - amt.toNat) ∧
    (isAdd = false → amt.toNat ≤ (s.readU64 (base + off)).toNat) ∧
    (∀ x : UInt64, ¬ inSpan (base + off) 8 x → s'.mem x = s.mem x) := by
  cases isAdd <;> simp only [Bool.false_eq_true, ↓reduceIte] at hok
  · have r := memLoadSubStoreU64_ok hNW hok; unfold Program.subU64At at hok
    exact ⟨by simp [r.2.1, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8],
      by simp [r.2.1, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8],
      r.2.2.2.1, fun _ => r.1, r.2.2.2.2⟩
  · have r := memLoadAddStoreU64_ok hNW hok
    exact ⟨by simp [r.2.1, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8],
      by simp [r.2.1, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8],
      r.2.2.2.1, fun h => Bool.noConfusion h, r.2.2.2.2⟩

end Percolator.Verify.WindDownReachabilityInternal
namespace Percolator.Verify.WindDownReachability
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachabilityInternal

theorem slot_inSlotFull_of_span {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {off w : UInt64} (hFit : off.toNat + w.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size) {x : UInt64}
    (hx : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) w x) :
    inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hI.2.1; omega)
  have hOff := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (b := off) (by rw [hPD]; have := hI.2.1; omega)
  unfold inSpan at hx; rw [hOff, hPD] at hx; unfold inSlotFull inSpanNat; omega

end Percolator.Verify.WindDownReachability
namespace Percolator.Verify.WindDownReachabilityInternal
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachability

theorem not_none_of_acctOrEmpty_owner_spl {c : Chain} {k : Pubkey}
    (h : (c.acctOrEmpty k).owner = splTokenProgId) : ∃ a, c.accts k = some a ∧ a.owner = splTokenProgId := by
  cases hG : c.accts k with
  | none =>
    exfalso; unfold Chain.acctOrEmpty at h; rw [hG] at h
    have hNe : Pubkey.zero ≠ splTokenProgId := by decide
    exact absurd h hNe
  | some a =>
    unfold Chain.acctOrEmpty at h; rw [hG] at h; exact ⟨a, rfl, h⟩

theorem spl_slot_owner_preserved {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hSpl : (c.acctOrEmpty (metas[j]'hj).key).owner = splTokenProgId)
    (hHdr : ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) :
    ∀ a', (commitTx c metas signers sPost).accts (metas[j]'hj).key = some a' → a'.owner ≠ df.percProgId := by
  obtain ⟨a, hA, hOwn⟩ := not_none_of_acctOrEmpty_owner_spl hSpl
  intro a' hPost hOwnP
  by_cases hW : metaIsWritable metas (metas[j]'hj).key = true
  · obtain ⟨a2, h2, hO2, _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId sPost (metas[j]'hj).key a hB hA j hj rfl hnd hW
      (fun x hx => hHdr x (Or.inl hx)) (fun x hx => hHdr x (Or.inr hx))
    rw [h2] at hPost; cases hPost; exact df.percProgNeSpl (hOwnP.symm.trans (hO2.trans hOwn))
  · have hU := commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hW)
    rw [hU, hA] at hPost; cases hPost; exact df.percProgNeSpl (hOwnP.symm.trans hOwn)

theorem pureM_prog_checkDexVaultAndMint (dexData : Ptr) (mint vaultPda tokProg : AccountView) :
    PureM (Program.checkDexVaultAndMint dexData mint vaultPda tokProg) := by
  intro s _ s' h; unfold Program.checkDexVaultAndMint at h
  rcases (bind_ok_iff ..).mp h with ⟨_, _, h1, h⟩; rw [rawLoadU8_ok_iff] at h1; rw [h1.2] at h
  have ⟨_, h⟩ := bind_require_ok h
  rcases (bind_ok_iff ..).mp h with ⟨_, _, h2, h⟩; rw [rawLoadU8_ok_iff] at h2; rw [h2.2] at h
  have ⟨_, h⟩ := bind_require_ok h
  rcases (bind_ok_iff ..).mp h with ⟨_, _, h3, h⟩; rw [rawLoadU8_ok_iff] at h3; rw [h3.2] at h
  have ⟨_, h⟩ := bind_require_ok h
  rcases bind_pureM_ok (pureM_prog_checkTokenProg _) h with ⟨_, _, h⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) h with ⟨_, _, h⟩
  exact (pureM_prog_requireKeyEq _ _ _ _ _ _ h)

theorem checkDexVaultAndMint_tokKey {dexData : Ptr} {mint vaultPda tokProg : AccountView} {s : SvmState}
    (h : Program.checkDexVaultAndMint dexData mint vaultPda tokProg s = .ok () s) :
    accKey s tokProg = splTokenProgId := by
  unfold Program.checkDexVaultAndMint at h
  rcases (bind_ok_iff ..).mp h with ⟨_, _, h1, h⟩; rw [rawLoadU8_ok_iff] at h1; rw [h1.2] at h; have ⟨_, h⟩ := bind_require_ok h
  rcases (bind_ok_iff ..).mp h with ⟨_, _, h2, h⟩; rw [rawLoadU8_ok_iff] at h2; rw [h2.2] at h; have ⟨_, h⟩ := bind_require_ok h
  rcases (bind_ok_iff ..).mp h with ⟨_, _, h3, h⟩; rw [rawLoadU8_ok_iff] at h3; rw [h3.2] at h; have ⟨_, h⟩ := bind_require_ok h
  rcases bind_pureM_ok (pureM_prog_checkTokenProg _) h with ⟨_, hT, _⟩
  exact ((prog_checkTokenProg_ok_iff ..).mp hT).1

theorem slot_readU64_eq_pre_s {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {s : SvmState} (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {aPre : ChainAcct} (hA : c.accts (metas[j]'hj).key = some aPre) {off : UInt64} (hFit : off.toNat + 8 ≤ aPre.data.size)
    (hAg : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) 8 x →
      s.mem x = (serializeTx c metas signers ix progId).mem x) :
    s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) = byteArrayReadU64 aPre.data off.toNat := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hOr : c.acctOrEmpty (metas[j]'hj).key = aPre := by unfold Chain.acctOrEmpty; rw [hA]
  have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hI.2.1; omega)
  have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hSz' : (c.acctOrEmpty (metas[j]'hj).key).data.size = aPre.data.size := by rw [hOr]
  have hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off).toNat + 8 ≤ 2 ^ 64 := by
    have := hI.2.1; rw [hMaxP, hSz'] at this; rw [u64_add_toNat_noWrap (by rw [hPD]; omega), hPD]; omega
  rw [readU64_eq_of_memEqRange hNW hAg]
  have hR := serializeTx_slot_readU64 c metas signers ix progId hB hj hnd off.toNat (by rw [hOr]; exact hFit)
  rw [hOr, UInt64.ofNat_toNat] at hR; exact hR

end Percolator.Verify.WindDownReachabilityInternal
namespace Percolator.Verify.WindDownReachability
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachabilityInternal

private theorem spl_meta_of_slot {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {s : SvmState} (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hAg : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
      s.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hOwn : accOwner s (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = splTokenProgId)
    (hDL : s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = 165) :
    (c.acctOrEmpty (metas[j]'hj).key).owner = splTokenProgId ∧ (c.acctOrEmpty (metas[j]'hj).key).data.size = 165 := by
  have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
  have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hHi : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + 10240 < 2 ^ 64 := by
    rw [← hMaxP]; exact hI.2.1
  have hAgOwn : accOwner (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) =
      accOwner s (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) := by
    unfold accOwner; refine readPubkey_eq_of_memEqRange (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) fun x hx => ?_
    have h40 := ownerPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
    unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl
    exact (hAg x (by have := hI.1; omega) (by unfold inSlotFull inSpanNat; rw [h40] at hx; omega)).symm
  have hAgDL : (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) =
      s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) := by
    have h80 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) ABI.accDataLenOffset 80 (by omega)
    refine readU64_eq_of_memEqRange (by rw [h80]; omega) fun x hx => ?_
    unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl
    exact (hAg x (by have := hI.1; omega) (by unfold inSlotFull inSpanNat; rw [h80] at hx; omega)).symm
  have hO := (show readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) =
    (c.acctOrEmpty (metas[j]'hj).key).owner from hI.2.2.2.2.1).symm.trans (hAgOwn.trans hOwn)
  have hSz := congrArg UInt64.toNat ((show (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) =
    UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size from hI.2.2.2.2.2.2.1).symm.trans (hAgDL.trans hDL))
  have hLt := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
  have : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hSz
  exact ⟨hO, hSz.trans (by decide)⟩

end Percolator.Verify.WindDownReachability
namespace Percolator.Verify.WindDownReachabilityInternal
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachability

theorem spl_ttc_slot {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {jSrc jDst jMint jAuth jTok : Nat} (hjS : jSrc < metas.length) (hjD : jDst < metas.length)
    (hjM : jMint < metas.length) (hjA : jAuth < metas.length) (hjT : jTok < metas.length)
    (hB : AgaveTxBounds c metas signers ix)
    (hndS : ((txAccSpecs c metas signers)[jSrc]'(by rw [txAccSpecs_length]; exact hjS)).isDup = false)
    (hndD : ((txAccSpecs c metas signers)[jDst]'(by rw [txAccSpecs_length]; exact hjD)).isDup = false)
    (hndM : ((txAccSpecs c metas signers)[jMint]'(by rw [txAccSpecs_length]; exact hjM)).isDup = false)
    (hndA : ((txAccSpecs c metas signers)[jAuth]'(by rw [txAccSpecs_length]; exact hjA)).isDup = false)
    (hndT : ((txAccSpecs c metas signers)[jTok]'(by rw [txAccSpecs_length]; exact hjT)).isDup = false)
    {s0 sPost : SvmState} (hHand : s0.cpiHandler = defaultCpiHandler) (hSpLo : 376 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokId : accKey s0 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jTok) = splTokenProgId)
    {amount : UInt64} {decimals : UInt8}
    (hOk : CPI.tokenTransferChecked (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jTok) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jSrc)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jMint) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jDst)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jAuth) amount decimals s0 = .ok () sPost)
    (hs0Abv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s0.mem x = (serializeTx c metas signers ix df.percProgId).mem x) :
    sPost.stackSp = s0.stackSp - 376 ∧ sPost.cpiHandler = s0.cpiHandler ∧
    (c.acctOrEmpty (metas[jSrc]'hjS).key).owner = splTokenProgId ∧ (c.acctOrEmpty (metas[jDst]'hjD).key).owner = splTokenProgId ∧
    (c.acctOrEmpty (metas[jSrc]'hjS).key).data.size = 165 ∧ (c.acctOrEmpty (metas[jDst]'hjD).key).data.size = 165 ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jSrc) + 64) 65 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jDst) + 64) 8 x →
      ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jSrc + ABI.accLamportsOffset) 8 x →
      ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jDst + ABI.accLamportsOffset) 8 x →
      sPost.mem x = s0.mem x) := by
  have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hS := serializeTx_slot_info c metas signers ix df.percProgId hB hjS hndS
  have hD := serializeTx_slot_info c metas signers ix df.percProgId hB hjD hndD
  have hM := serializeTx_slot_info c metas signers ix df.percProgId hB hjM hndM
  have hA := serializeTx_slot_info c metas signers ix df.percProgId hB hjA hndA
  have hT := serializeTx_slot_info c metas signers ix df.percProgId hB hjT hndT
  have hF := spl_ttc_frame hHand hSpLo hSpHi hT.1 (by have := hT.2.1; rw [hMaxP] at this; omega) hTokId
    hS.1 (by have := hS.2.1; rw [hMaxP] at this; omega) hD.1 (by have := hD.2.1; rw [hMaxP] at this; omega)
    hM.1 (by have := hM.2.1; rw [hMaxP] at this; omega) hA.1 (by have := hA.2.1; rw [hMaxP] at this; omega) hOk
  have hmS := spl_meta_of_slot (df := df) hB hjS hndS (fun x hx _ => hs0Abv x hx) hF.2.2.1 hF.2.2.2.2.1
  have hmD := spl_meta_of_slot (df := df) hB hjD hndD (fun x hx _ => hs0Abv x hx) hF.2.2.2.1 hF.2.2.2.2.2.1
  exact ⟨hF.1, hF.2.1, hmS.1, hmD.1, hmS.2, hmD.2, hF.2.2.2.2.2.2⟩

theorem spl_ttcs_slot {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {jSrc jDst jMint jPda jTok : Nat} (hjS : jSrc < metas.length) (hjD : jDst < metas.length)
    (hjM : jMint < metas.length) (hjP : jPda < metas.length) (hjT : jTok < metas.length)
    (hB : AgaveTxBounds c metas signers ix)
    (hndS : ((txAccSpecs c metas signers)[jSrc]'(by rw [txAccSpecs_length]; exact hjS)).isDup = false)
    (hndD : ((txAccSpecs c metas signers)[jDst]'(by rw [txAccSpecs_length]; exact hjD)).isDup = false)
    (hndM : ((txAccSpecs c metas signers)[jMint]'(by rw [txAccSpecs_length]; exact hjM)).isDup = false)
    (hndP : ((txAccSpecs c metas signers)[jPda]'(by rw [txAccSpecs_length]; exact hjP)).isDup = false)
    (hndT : ((txAccSpecs c metas signers)[jTok]'(by rw [txAccSpecs_length]; exact hjT)).isDup = false)
    {s0 sPost : SvmState} (hHand : s0.cpiHandler = defaultCpiHandler) (hSpLo : 448 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokId : accKey s0 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jTok) = splTokenProgId)
    {amount : UInt64} {decimals : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    (hOk : CPI.tokenTransferCheckedSigned (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jTok) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jSrc)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jMint) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jDst)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jPda) amount decimals tagU32 keySeedPtr bump s0 = .ok () sPost)
    (hs0Hdr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jSrc) (c.acctOrEmpty (metas[jSrc]'hjS).key).data.size x →
        s0.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hs0Dst : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jDst) (c.acctOrEmpty (metas[jDst]'hjD).key).data.size x →
        s0.mem x = (serializeTx c metas signers ix df.percProgId).mem x) :
    sPost.stackSp = s0.stackSp - 448 ∧ sPost.cpiHandler = s0.cpiHandler ∧
    (c.acctOrEmpty (metas[jSrc]'hjS).key).owner = splTokenProgId ∧ (c.acctOrEmpty (metas[jDst]'hjD).key).owner = splTokenProgId ∧
    (c.acctOrEmpty (metas[jSrc]'hjS).key).data.size = 165 ∧ (c.acctOrEmpty (metas[jDst]'hjD).key).data.size = 165 ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jSrc) + 64) 65 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jDst) + 64) 8 x →
      ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jSrc + ABI.accLamportsOffset) 8 x →
      ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jDst + ABI.accLamportsOffset) 8 x →
      sPost.mem x = s0.mem x) := by
  have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hS := serializeTx_slot_info c metas signers ix df.percProgId hB hjS hndS
  have hD := serializeTx_slot_info c metas signers ix df.percProgId hB hjD hndD
  have hM := serializeTx_slot_info c metas signers ix df.percProgId hB hjM hndM
  have hP := serializeTx_slot_info c metas signers ix df.percProgId hB hjP hndP
  have hT := serializeTx_slot_info c metas signers ix df.percProgId hB hjT hndT
  have hF := spl_ttcs_frame hHand hSpLo hSpHi hT.1 (by have := hT.2.1; rw [hMaxP] at this; omega) hTokId
    hS.1 (by have := hS.2.1; rw [hMaxP] at this; omega) hD.1 (by have := hD.2.1; rw [hMaxP] at this; omega)
    hM.1 (by have := hM.2.1; rw [hMaxP] at this; omega) hP.1 (by have := hP.2.1; rw [hMaxP] at this; omega) hOk
  have hmS := spl_meta_of_slot (df := df) hB hjS hndS hs0Hdr hF.2.2.1 hF.2.2.2.2.1
  have hmD := spl_meta_of_slot (df := df) hB hjD hndD hs0Dst hF.2.2.2.1 hF.2.2.2.2.2.1
  exact ⟨hF.1, hF.2.1, hmS.1, hmD.1, hmS.2, hmD.2, hF.2.2.2.2.2.2⟩

theorem span_u64_noWrap {p : Ptr} {sz o : UInt64}
    (h : p.toNat + sz.toNat < 2 ^ 64) (ho : o.toNat + 8 ≤ sz.toNat) :
    (p + o).toNat + 8 ≤ 2 ^ 64 := by
  rw [u64_add_toNat_noWrap (by omega)]; omega

theorem slot_span_lo_in_full {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {off w : UInt64} (hFit : off.toNat + w.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size) {x : UInt64}
    (hx : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) w x) :
    ACC_MEM_LO.toNat ≤ x.toNat := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hIn := slot_inSlotFull_of_span (progId := progId) hB hj hnd (off := off) (w := w) hFit hx
  unfold inSlotFull inSpanNat at hIn; exact Nat.le_trans hI.1 hIn.1

theorem slot_lamports_in_full {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (x : UInt64) (hx : inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset) 8 x) :
    inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hHi : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + 10240 < 2 ^ 64 := hMaxP ▸ hI.2.1
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hA := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (b := ABI.accLamportsOffset) (by omega)
  unfold inSpan at hx; rw [hA, h72, h8] at hx; unfold inSlotFull inSpanNat; omega

theorem slot_span64_in_full {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (h165 : (c.acctOrEmpty (metas[j]'hj).key).data.size = 165) {w : UInt64} (hw : w.toNat ≤ 65) {x : UInt64}
    (hx : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) w x) :
    inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x :=
  slot_inSlotFull_of_span (progId := progId) hB hj hnd (off := 64) (w := w) (by rw [h165]; have : (64 : UInt64).toNat = 64 := rfl; omega) hx

theorem checkAllLegsFreshLoop_cpi (pflData freshCtx curSlot idx : UInt64) (reqL : Bool) (s s' : SvmState)
    (h : Program.checkAllLegsFreshLoop pflData freshCtx curSlot idx reqL s = .ok () s') :
    s'.cpiHandler = s.cpiHandler := by
  suffices ∀ (k : Nat) (i : UInt64), MAX_LEGS.toNat - i.toNat = k →
      ∀ st st', Program.checkAllLegsFreshLoop pflData freshCtx curSlot i reqL st = .ok () st' →
      st'.cpiHandler = st.cpiHandler from this (MAX_LEGS.toNat - idx.toNat) idx rfl s s' h
  intro k; induction k with
  | zero =>
    intro i hi st st' hst; unfold Program.checkAllLegsFreshLoop at hst
    have hge : i ≥ MAX_LEGS := UInt64.le_iff_toNat_le.mpr (by omega)
    simp only [hge, ↓reduceDIte, pure_ok_iff] at hst; rw [hst.2]
  | succ k' ih =>
    intro i hi st st' hst; unfold Program.checkAllLegsFreshLoop at hst
    have hnot : ¬ (i ≥ MAX_LEGS) := fun hge => by have := UInt64.le_iff_toNat_le.mp hge; omega
    simp only [hnot, ↓reduceDIte] at hst; have hst := bind_loadU8_ok hst
    have hOne : ∃ s1, s1.cpiHandler = st.cpiHandler ∧
        Program.checkAllLegsFreshLoop pflData freshCtx curSlot (i + 1) reqL s1 = .ok () st' := by
      by_cases hAct : (st.readU8 (Program.legPtrAt pflData i + LegOff.active) != 0) = true
      · simp only [hAct, ↓reduceIte] at hst; have hst := bind_loadU8_ok hst
        by_cases hSide : (st.readU8 (Program.legPtrAt pflData i + LegOff.side) != SIDE_FLAT) = true
        · simp only [hSide, ↓reduceIte] at hst
          have hst := bind_loadU64_ok hst; have ⟨_, hst⟩ := bind_require_ok hst
          have hAfter : (do
              if (freshCtx != 0) = true then Program.verifyLegMktFresh pflData (Program.legPtrAt pflData i) freshCtx curSlot reqL else pure ()
              Program.checkAllLegsFreshLoop pflData freshCtx curSlot (i + 1) reqL) st = .ok () st' := by
            cases reqL
            · simp only [Bool.false_eq_true, ↓reduceIte] at hst; exact hst
            · simp only [↓reduceIte] at hst; have hst := bind_loadU8_ok hst; have hst := bind_loadU64_ok hst; have hst := bind_loadU64_ok hst
              exact (bind_require_ok hst).2
          by_cases hFC : (freshCtx != 0) = true
          · simp only [hFC, ↓reduceIte] at hAfter
            rcases (bind_ok_iff ..).mp hAfter with ⟨_, s1, hVer, hRec⟩
            unfold Program.verifyLegMktFresh at hVer
            have hVer := bind_loadU64_ok hVer; have hVer := bind_loadU64_ok hVer; have hVer := bind_loadU64_ok hVer
            have hVer := bind_loadU64_ok hVer; have hVer := bind_loadU64_ok hVer
            rcases do_if_val_jp_ok hVer with ⟨m1, sA, hA, hVer⟩
            have hsA : sA = st := by by_cases hc : st.readU64 (freshCtx + 16) > 0 <;> simp only [hc, ↓reduceIte] at hA; exact findMktInArrLoop_pure _ _ _ _ _ _ _ hA; exact ((pure_ok_iff ..).mp hA).2
            subst sA; dsimp only at hVer
            have hF : ∃ mF, (SolanaM.require (mF != 0) PErr.stalePortfolioLeg >>= fun _ =>
                Program.verifyLegFreshAgainstMkt pflData (Program.legPtrAt pflData i) mF (st.readU64 (freshCtx + 0)) curSlot reqL) st = .ok () s1 := by
              by_cases hc1 : (m1 != 0) = true
              · simp only [hc1, ↓reduceIte] at hVer; rcases (bind_ok_iff ..).mp hVer with ⟨mF, _, hB, hT⟩; rw [pure_ok_iff] at hB; rcases hB with ⟨_, rfl⟩; exact ⟨mF, hT⟩
              · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hVer
                by_cases hc2 : st.readU64 (freshCtx + 32) > 0
                · simp only [hc2, ↓reduceIte] at hVer; rcases (bind_ok_iff ..).mp hVer with ⟨mF, sB, hB, hT⟩; rw [findMktInTrailLoop_pure _ _ _ _ _ _ hB] at hT; exact ⟨mF, hT⟩
                · simp only [hc2, ↓reduceIte] at hVer; rcases (bind_ok_iff ..).mp hVer with ⟨mF, _, hB, hT⟩; rw [pure_ok_iff] at hB; rcases hB with ⟨_, rfl⟩; exact ⟨mF, hT⟩
            rcases hF with ⟨_, hVer⟩; have ⟨_, hVer⟩ := bind_require_ok hVer
            unfold Program.verifyLegFreshAgainstMkt at hVer
            rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hVer with ⟨_, _, hVer⟩
            rcases bind_pureM_ok (PureM.dataLen _) hVer with ⟨_, _, hVer⟩
            have ⟨_, hVer⟩ := bind_require_ok hVer; have hVer := bind_loadU32_ok hVer; have ⟨_, hVer⟩ := bind_require_ok hVer
            have hVer := bind_loadU8_ok hVer; have hVer := bind_loadU64_ok hVer; have hVer := bind_loadU64_ok hVer; have hVer := bind_loadU8_ok hVer
            by_cases hBk : (st.readU8 (Program.legPtrAt pflData i + LegOff.bankruptMark) == 0 || reqL) = true
            · simp only [hBk, ↓reduceIte] at hVer
              have ⟨_, hVer⟩ := bind_require_ok hVer; have ⟨_, hVer⟩ := bind_require_ok hVer; have hVer := bind_loadU64_ok hVer
              have ⟨_, hVer⟩ := bind_require_ok hVer; have hVer := bind_loadU64_ok hVer; have hVer := bind_loadU64_ok hVer
              have hVer := bind_loadU64_ok hVer; have hVer := bind_loadU64_ok hVer; have hVer := bind_loadU64_ok hVer
              rcases (bind_ok_iff ..).mp hVer with ⟨_, sM1, hM1, hVer⟩; rcases (bind_ok_iff ..).mp hVer with ⟨_, sM2, hM2, hVer⟩
              have hVer := bind_loadU64_ok hVer; rw [require_ok_iff] at hVer; rcases hVer with ⟨_, hEq⟩
              have hc1 := (MathSpecs.mulDiv64_preservesMeta _ _ _ st _ sM1 hM1).2.2.2.2.2.2.2
              have hc2 : sM2.cpiHandler = sM1.cpiHandler := by
                unfold Program.computeMarginWithFloor at hM2
                rcases ite_sol_cases hM2 with h0 | h0
                · rw [pure_ok_iff] at h0; rw [h0.2]
                · rcases (bind_ok_iff ..).mp h0 with ⟨_, _, hMC, hMp⟩; rw [pure_ok_iff] at hMp; rw [hMp.2]
                  unfold Program.computeMarginReq at hMC
                  rcases ite_sol_cases hMC with hA | hA
                  · rw [pure_ok_iff] at hA; rw [hA.2]
                  · rcases (bind_ok_iff ..).mp hA with ⟨_, sa, hMa, hMb⟩
                    exact (MathSpecs.mulDiv64Ceil_preservesMeta _ _ _ _ _ _ hMb).2.2.2.2.2.2.2.trans (MathSpecs.mulDiv64Ceil_preservesMeta _ _ _ _ _ _ hMa).2.2.2.2.2.2.2
              exact ⟨s1, hEq ▸ hc2.trans hc1, hRec⟩
            · simp only [hBk, Bool.false_eq_true, ↓reduceIte] at hVer
              have ⟨_, hVer⟩ := bind_require_ok hVer; have hVer := bind_loadU64_ok hVer
              rcases (bind_ok_iff ..).mp hVer with ⟨_, sL, hL, hVer⟩
              have hVer := bind_loadU64_ok hVer; have hVer := bind_loadU64_ok hVer
              rcases (bind_ok_iff ..).mp hVer with ⟨_, sb, hA1, hVer⟩
              rcases (checkedAdd64_ok_iff ..).mp hA1 with ⟨_, _, _, hEqA1⟩
              have hVer := bind_loadU64_ok hVer; rcases (bind_ok_iff ..).mp hVer with ⟨_, sc, hA2, hVer⟩
              rcases (checkedAdd64_ok_iff ..).mp hA2 with ⟨_, _, _, hEqA2⟩
              rw [require_ok_iff] at hVer; rcases hVer with ⟨_, hEq⟩
              have hcL : sL.cpiHandler = st.cpiHandler := by
                unfold Program.mulDiv64CeilSat at hL
                rcases ite_sol_cases hL with hHi | hHi
                · rw [pure_ok_iff] at hHi; rw [hHi.2]
                · rcases (bind_ok_iff ..).mp hHi with ⟨q, sQ, hQ, hL⟩
                  have hq := (MathSpecs.mulDiv64_preservesMeta _ _ _ _ _ _ hQ).2.2.2.2.2.2.2
                  rcases ite_sol_cases hL with hFF | hFF
                  · rw [pure_ok_iff] at hFF; rw [hFF.2, hq]
                  · rcases ite_sol_cases hFF with h1 | h1 <;> rcases ite_sol_cases h1 with h2 | h2 <;>
                      (rw [pure_ok_iff] at h2; rw [h2.2, hq])
              exact ⟨s1, hEq ▸ hEqA2 ▸ hEqA1 ▸ hcL, hRec⟩
          · simp only [hFC, Bool.false_eq_true, ↓reduceIte] at hAfter; exact ⟨st, rfl, hAfter⟩
        · simp only [hSide, Bool.false_eq_true, ↓reduceIte] at hst; exact ⟨st, rfl, hst⟩
      · simp only [hAct, Bool.false_eq_true, ↓reduceIte] at hst; exact ⟨st, rfl, hst⟩
    rcases hOne with ⟨s1, hc1, hRec⟩
    have hi1 : (i + 1).toNat = i.toNat + 1 := ptr_add 1 1 (by have : MAX_LEGS.toNat = 8 := rfl; omega)
    exact (ih (i + 1) (by omega) s1 st' hRec).trans hc1

end Percolator.Verify.WindDownReachabilityInternal
namespace Percolator.Verify.WindDownReachability
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachabilityInternal

theorem dexLifecycleInv_to_sideCohState {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain}
    (hInv : ChainDexLifecycleInv df pflKeys c) : Op23LegCoherent.SideCohState df c pflKeys := by
  refine ⟨hInv.2.1, hInv.2.2.1, fun pk p slotIdx hP hLP hDP hi hAct hRaw => ?_⟩
  have hStr := hInv.2.2.2.2.1 pk p hP hLP hDP
  obtain ⟨a, hA, hCase⟩ := (hStr.2.2 slotIdx hi hAct).2.2.1
  rcases hCase with ⟨hLA, hDA, _⟩ | ⟨_, hFl⟩
  · exact ⟨a, hA, hLA, hDA⟩
  · exfalso
    rcases hInv.2.2.1 pk p slotIdx hP hLP hDP hi hAct with ⟨_, hZero⟩ | ⟨hNeFl, _⟩
    · rw [hZero] at hRaw; exact Nat.lt_irrefl 0 hRaw
    · exact hNeFl.elim (fun e => by rw [e] at hFl; cases hFl) (fun e => by rw [e] at hFl; cases hFl)

private theorem sumListMap_erase_nodup {α : Type} [DecidableEq α] (f : α → Nat) (ks : List α) {k : α}
    (hNd : ks.Nodup) (hIn : k ∈ ks) :
    sumListMap f ks = f k + sumListMap f (ks.erase k) := by
  induction ks with
  | nil => cases hIn
  | cons a as ih =>
    rw [List.nodup_cons] at hNd
    by_cases hka : a = k
    · subst hka; rw [List.erase_cons_head]; rfl
    · have hBeq : (a == k) = false := beq_eq_false_iff_ne.mpr hka
      simp only [List.erase_cons, hBeq, Bool.false_eq_true, ↓reduceIte]
      have hIn' : k ∈ as := (List.mem_cons.mp hIn).resolve_left (fun e => hka e.symm)
      simp only [sumListMap, ih hNd.2 hIn']; omega

private theorem not_mem_erase_of_nodup {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α}, l.Nodup → a ∉ l.erase a := by
  intro l hnd
  induction l with
  | nil => simp
  | cons b bs ih =>
    rw [List.nodup_cons] at hnd
    by_cases hba : b = a
    · subst hba; rw [List.erase_cons_head]; exact hnd.1
    · have hBeq : (b == a) = false := beq_eq_false_iff_ne.mpr hba
      simp only [List.erase_cons, hBeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rintro (rfl | ha); exact hba rfl; exact ih hnd.2 ha

private theorem sumListMap_rekey {α : Type} [DecidableEq α] (f : α → Nat) (l1 l2 : List α)
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hCov : ∀ k, f k ≠ 0 → k ∈ l1 ∧ k ∈ l2) :
    sumListMap f l1 = sumListMap f l2 := by
  induction l1 generalizing f l2 with
  | nil =>
    simp only [sumListMap]; symm; rw [sumListMap_eq_zero_iff]
    exact fun k _ => Classical.byContradiction fun hNz => absurd (hCov k hNz).1 (by simp)
  | cons a as ih =>
    rw [List.nodup_cons] at h1
    let f' : α → Nat := fun k => if k = a then 0 else f k
    have hAs : sumListMap f as = sumListMap f' as := sumListMap_congr _ _ as fun k hk => by
      have hne : k ≠ a := fun e => h1.1 (e ▸ hk); simp [f', hne]
    by_cases ha2 : a ∈ l2
    · have hEr2 := sumListMap_erase_nodup f l2 h2 ha2
      have hNdEr : (l2.erase a).Nodup := h2.erase a
      have hEr' : sumListMap f (l2.erase a) = sumListMap f' (l2.erase a) :=
        sumListMap_congr _ _ (l2.erase a) fun k hk => by
          have hne : k ≠ a := fun e => not_mem_erase_of_nodup h2 (e ▸ hk)
          simp [f', hne]
      have hRec := ih f' (l2.erase a) h1.2 hNdEr fun k hfk => by
        have hne : k ≠ a := fun e => by subst e; simp [f'] at hfk
        have hfNz : f k ≠ 0 := by simpa [f', hne] using hfk
        obtain ⟨hk1, hk2⟩ := hCov k hfNz
        exact ⟨(List.mem_cons.mp hk1).resolve_left hne, (List.mem_erase_of_ne hne).mpr hk2⟩
      simp only [sumListMap]; rw [hEr2, hAs, hEr', hRec]
    · have hfa : f a = 0 := Classical.byContradiction fun hNz => ha2 (hCov a hNz).2
      have h2' : sumListMap f l2 = sumListMap f' l2 := sumListMap_congr _ _ l2 fun k hk => by
        have hne : k ≠ a := fun e => ha2 (e ▸ hk); simp [f', hne]
      have hRec := ih f' l2 h1.2 h2 fun k hfk => by
        have hne : k ≠ a := fun e => by subst e; simp [f'] at hfk
        have hfNz : f k ≠ 0 := by simpa [f', hne] using hfk
        exact ⟨((List.mem_cons.mp (hCov k hfNz).1).resolve_left hne), (hCov k hfNz).2⟩
      simp only [sumListMap]; rw [hfa, Nat.zero_add, hAs, h2', hRec]

end Percolator.Verify.WindDownReachability
namespace Percolator.Verify.WindDownReachabilityInternal
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachability

theorem span_memEqOutside_readU32 {s s' : SvmState} {R : UInt64 → Prop}
    {base len off : UInt64} (hv : SpanValid base len) (hfit : off.toNat + 4 ≤ len.toNat)
    (hOut : memEqOutside s'.mem s.mem (MemStackOr R))
    (hDisj : ∀ x, inSpan (base + off) 4 x → ¬ R x) :
    s'.readU32 (base + off) = s.readU32 (base + off) :=
  let ⟨_, hNW, _⟩ := hv.off_noWrap hfit (by decide)
  readU32_eq_of_memEqRange hNW fun x hx => hOut x fun h =>
    h.elim (fun hlt => by unfold inSpan at hx; omega) (hDisj x hx)

end Percolator.Verify.WindDownReachabilityInternal
namespace Percolator.Verify.WindDownReachability
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachabilityInternal

theorem dirty_mem_clean_pair_noMag {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix) (Dirty : Pubkey → Prop)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length), ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        Dirty (metas[i]'hi).key → ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) :
    ∀ k a, ¬ Dirty k →
      (c.accts k = some a → a.owner = df.percProgId → (commitTx c metas signers sPost).accts k = some a) ∧
      ((commitTx c metas signers sPost).accts k = some a → a.owner = df.percProgId → (acctMagic a = MAGIC_MARKET ∨ acctMagic a = MAGIC_PORTFOLIO) → c.accts k = some a) := by
  have ⟨hF, hN⟩ := dirty_mem_clean_data hB Dirty hMem
  refine fun k a hd => ⟨fun hA _ => hF k a hd hA, fun hP _ hMag => ?_⟩
  cases hPre : c.accts k with
  | some a0 => rw [hF k a0 hd hPre] at hP; cases hP; rfl
  | none =>
    have hSz := hN k a hd hPre hP
    rcases hMag with h | h <;> exact absurd h (by unfold acctMagic; simp [byteArrayReadU32, byteArrayRead, hSz]; decide)

theorem spansDisjoint_elim' {a la b lb x : UInt64}
    (hd : spansDisjoint a la b lb) (ha : inSpan a la x) (hb : inSpan b lb x) : False :=
  not_inSpan_of_spansDisjoint hd hb ha

private theorem chainAllMktsSideRawSumInv_rekey {df : DeploymentFacts} {c : Chain} {ks ks' : List Pubkey}
    (hS : ChainAllMktsSideRawSumInv df c ks') (hNd : ks.Nodup)
    (hCov : ∀ pk p, c.accts pk = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pk ∈ ks) :
    ChainAllMktsSideRawSumInv df c ks := by
  refine ⟨hNd, hCov, fun mk m hM hLM hDM => ?_⟩
  obtain ⟨_, _, m0, hM0, hLM0, hDM0, hSL, hSSh, hCt, hOiL, hOiS⟩ := hS.2.2 mk m hM hLM hDM
  have hL : sumChainLegs (legSideRawBasis df c mk SIDE_LONG) MAX_LEGS.toNat ks =
      sumChainLegs (legSideRawBasis df c mk SIDE_LONG) MAX_LEGS.toNat ks' := by
    unfold sumChainLegs
    refine sumListMap_rekey _ ks ks' hNd hS.1 fun pk hNz => ?_
    have hP : ∃ i < MAX_LEGS.toNat, legSideRawBasis df c mk SIDE_LONG pk i ≠ 0 :=
      Classical.byContradiction fun hAll => hNz ((sumN_eq_zero_iff _ _).mpr fun i hi => Classical.byContradiction fun h0 => hAll ⟨i, hi, h0⟩)
    obtain ⟨i, _, hi⟩ := hP
    unfold legSideRawBasis at hi
    cases hp : c.accts pk with
    | none => simp [hp] at hi
    | some p =>
      simp only [hp] at hi
      by_cases hB : isLiveDexPflBool df p = true
      · have hp' := isLiveDexPflBool_eq_true_iff.mp hB
        exact ⟨hCov pk p hp hp'.1 hp'.2, hS.2.1 pk p hp hp'.1 hp'.2⟩
      · have hBf := Bool.eq_false_iff.mpr hB; simp [hBf] at hi
  have hSh : sumChainLegs (legSideRawBasis df c mk SIDE_SHORT) MAX_LEGS.toNat ks =
      sumChainLegs (legSideRawBasis df c mk SIDE_SHORT) MAX_LEGS.toNat ks' := by
    unfold sumChainLegs
    refine sumListMap_rekey _ ks ks' hNd hS.1 fun pk hNz => ?_
    have hP : ∃ i < MAX_LEGS.toNat, legSideRawBasis df c mk SIDE_SHORT pk i ≠ 0 :=
      Classical.byContradiction fun hAll => hNz ((sumN_eq_zero_iff _ _).mpr fun i hi => Classical.byContradiction fun h0 => hAll ⟨i, hi, h0⟩)
    obtain ⟨i, _, hi⟩ := hP
    unfold legSideRawBasis at hi
    cases hp : c.accts pk with
    | none => simp [hp] at hi
    | some p =>
      simp only [hp] at hi
      by_cases hB : isLiveDexPflBool df p = true
      · have hp' := isLiveDexPflBool_eq_true_iff.mp hB
        exact ⟨hCov pk p hp hp'.1 hp'.2, hS.2.1 pk p hp hp'.1 hp'.2⟩
      · have hBf := Bool.eq_false_iff.mpr hB; simp [hBf] at hi
  have hCnt : countChainLegs (legOpenBool df c mk) MAX_LEGS.toNat ks =
      countChainLegs (legOpenBool df c mk) MAX_LEGS.toNat ks' := by
    unfold countChainLegs
    refine sumListMap_rekey _ ks ks' hNd hS.1 fun pk hNz => ?_
    have hP : ∃ i < MAX_LEGS.toNat, legOpenBool df c mk pk i = true :=
      countN_pos_exists _ _ (Nat.pos_of_ne_zero hNz)
    obtain ⟨i, _, hi⟩ := hP
    unfold legOpenBool at hi
    cases hp : c.accts pk with
    | none => simp [hp] at hi
    | some p =>
      simp only [hp, Bool.and_eq_true] at hi
      have hp' := isLiveDexPflBool_eq_true_iff.mp hi.1.1.1.1
      exact ⟨hCov pk p hp hp'.1 hp'.2, hS.2.1 pk p hp hp'.1 hp'.2⟩
  exact ⟨hNd, hCov, m0, hM0, hLM0, hDM0, hSL.trans hL.symm, hSSh.trans hSh.symm, hCt.trans hCnt.symm, hOiL, hOiS⟩

theorem commitTx_svmMultiMkt_dexLifecycleInv
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {pflKeys : List Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c)
    {sPost : SvmState} (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    (hSideAny : ∃ ks, ChainAllMktsSideRawSumInv df (commitTx c metas signers sPost) ks)
    (hCoh' : ChainAllPflLegCoherent df (commitTx c metas signers sPost))
    {jD : Nat} (hjD : jD < metas.length) (hNDD : ((txAccSpecs c metas signers)[jD]'(by rw [txAccSpecs_length]; exact hjD)).isDup = false)
    (hWrtD : metaIsWritable metas (metas[jD]'hjD).key = true) (hKeyD : (metas[jD]'hjD).key = df.dexKey)
    {dPre : ChainAcct} (hDPre : c.accts df.dexKey = some dPre) (hLiveD : isLiveDexAcct df.percProgId dPre)
    (mkts : List (Pubkey × Nat)) (hNdMF : (mkts.map Prod.fst).Nodup)
    (hMktsOk : ∀ mk jM, (mk, jM) ∈ mkts → ∃ hjM : jM < metas.length, jM ≠ jD ∧
      ((txAccSpecs c metas signers)[jM]'(by rw [txAccSpecs_length]; exact hjM)).isDup = false ∧
      metaIsWritable metas mk = true ∧ (metas[jM]'hjM).key = mk ∧
      ∃ mPre, c.accts mk = some mPre ∧ isLiveMktAcct df.percProgId mPre ∧ acctMktDex mPre = df.dexKey)
    (pfls : List (Pubkey × Nat)) (hNdPF : (pfls.map Prod.fst).Nodup)
    (hPflsOk : ∀ pk jP, (pk, jP) ∈ pfls → ∃ hjP : jP < metas.length, jP ≠ jD ∧ jP ∉ mkts.map Prod.snd ∧
      ((txAccSpecs c metas signers)[jP]'(by rw [txAccSpecs_length]; exact hjP)).isDup = false ∧
      metaIsWritable metas pk = true ∧ (metas[jP]'hjP).key = pk ∧
      ∃ pPre, c.accts pk = some pPre ∧ isLivePflAcct df.percProgId pPre ∧ acctPflDex pPre = df.dexKey)
    {s0 : SvmState}
    (hAgree0 : (∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD)) DexOff.size x →
        s0.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
      (∀ mk jM, (mk, jM) ∈ mkts → ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM)) MktOff.size x →
        s0.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
      (∀ pk jP, (pk, jP) ∈ pfls → ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)) PflOff.size x →
        s0.mem x = (serializeTx c metas signers ix df.percProgId).mem x))
    (hMeta : ∀ (j : Nat) (_hj : j < metas.length),
      (j = jD ∨ j ∈ mkts.map Prod.snd ∨ j ∈ pfls.map Prod.snd) →
      ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) x →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hStep : SvmMultiMktStep (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD))
      (mkts.map fun p => (p.1, AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)))
      (pfls.map fun p => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)) s0 sPost)
    (hDFroz : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD) + 0) = MAGIC_DEX ∧
      sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD) + DexOff.nextMarketId) = acctDexNextMarketId dPre)
    (hMFroz : ∀ mk jM, (mk, jM) ∈ mkts →
      let mD := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM)
      sPost.readU32 (mD + 0) = MAGIC_MARKET ∧ readPubkey sPost (mD + MktOff.dex) = df.dexKey)
    (hPFroz : ∀ pk jP, (pk, jP) ∈ pfls →
      let fD := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)
      sPost.readU32 (fD + 0) = MAGIC_PORTFOLIO ∧ readPubkey sPost (fD + PflOff.dex) = df.dexKey)
    (hMSt' : ∀ mk jM mPost, (mk, jM) ∈ mkts → (commitTx c metas signers sPost).accts mk = some mPost →
      acctMktStatus mPost = STATUS_ACTIVE ∨ acctMktStatus mPost = STATUS_WINDDOWN ∨ acctMktStatus mPost = STATUS_RESOLVED)
    (hClean : ∀ k a, k ≠ df.dexKey → k ∉ mkts.map Prod.fst → k ∉ pfls.map Prod.fst →
      (c.accts k = some a → a.owner = df.percProgId → (commitTx c metas signers sPost).accts k = some a) ∧
      ((commitTx c metas signers sPost).accts k = some a → a.owner = df.percProgId → (acctMagic a = MAGIC_MARKET ∨ acctMagic a = MAGIC_PORTFOLIO) → c.accts k = some a)) :
    ChainDexLifecycleInv df pflKeys (commitTx c metas signers sPost) := by
  let c' := commitTx c metas signers sPost
  obtain ⟨mktKeys, hBkt⟩ := hInv.2.2.2.2.2.2
  have ⟨hAllId', hAllStr', hBkt'⟩ := commitTx_of_svmMultiMktStep hB hInv.2.1 hInv.2.2.2.1 hInv.2.2.2.2.1 hBkt
    hjD hNDD hWrtD hKeyD hDPre hLiveD mkts hNdMF hMktsOk pfls hNdPF hPflsOk hAgree0 hMeta hStep hDFroz hMFroz hPFroz hClean
  have ⟨d', hD', hLiveD', _⟩ := hBkt'
  have hCovP' : ∀ pk p', c'.accts pk = some p' → isLivePflAcct df.percProgId p' → acctPflDex p' = df.dexKey → pk ∈ pflKeys := fun pk p' hP' hLP' hDP' => by
    by_cases hPkD : pk = df.dexKey
    · subst hPkD; rw [hD'] at hP'; cases hP'; exact absurd hLP' (isLiveDexAcct_not_pfl hLiveD')
    · by_cases hInP : pk ∈ pfls.map Prod.fst
      · obtain ⟨⟨pk0, jP⟩, hMemP, rfl⟩ := List.mem_map.mp hInP
        obtain ⟨_, _, _, _, _, _, pPre, hGetP, hLP, hDP⟩ := hPflsOk pk0 jP hMemP
        exact hInv.2.1.2.1 pk0 pPre hGetP hLP hDP
      · by_cases hInM : pk ∈ mkts.map Prod.fst
        · obtain ⟨⟨mk0, jM⟩, hMemM, rfl⟩ := List.mem_map.mp hInM
          obtain ⟨hjM, _, hndM, hWrtM, hKeyM, mPre, hGetM, hLM, _⟩ := hMktsOk mk0 jM hMemM
          obtain ⟨mPost, hPostM, hMOwn, hMSz, _, _, _, hMU32, _, _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId sPost
            mk0 mPre hB hGetM jM hjM hKeyM hndM hWrtM (fun x hx => hMeta jM hjM (Or.inr (Or.inl (List.mem_map_of_mem (f := Prod.snd) hMemM))) x (Or.inl hx))
            (fun x hx => hMeta jM hjM (Or.inr (Or.inl (List.mem_map_of_mem (f := Prod.snd) hMemM))) x (Or.inr hx))
          rw [hPostM] at hP'; cases hP'; exact absurd hLP' (isLiveMktAcct_not_pfl ⟨hMOwn.trans hLM.1, hMSz.trans hLM.2.1,
            by unfold acctMagic; rw [hMU32 0 (by rw [hLM.2.1]; decide)]; exact (hMFroz mk0 jM hMemM).1⟩)
        · exact hInv.2.1.2.1 pk p' ((hClean pk p' hPkD hInM hInP).2 hP' hLP'.1 (Or.inr hLP'.2.2)) hLP' hDP'
  obtain ⟨ks, hSideKs⟩ := hSideAny
  have hSide' := chainAllMktsSideRawSumInv_rekey hSideKs hInv.2.1.1 hCovP'
  have hAllSt' : ChainAllMktsStatusInv df c' := fun mk m' hM' hLM' hDM' => by
    by_cases hMkD : mk = df.dexKey
    · subst hMkD; rw [hD'] at hM'; cases hM'; exact absurd hLM' (isLiveDexAcct_not_mkt hLiveD')
    · by_cases hInM : mk ∈ mkts.map Prod.fst
      · obtain ⟨⟨mk0, jM⟩, hMemM, rfl⟩ := List.mem_map.mp hInM; exact hMSt' mk0 jM m' hMemM hM'
      · by_cases hInP : mk ∈ pfls.map Prod.fst
        · obtain ⟨⟨pk0, jP⟩, hMemP, rfl⟩ := List.mem_map.mp hInP
          obtain ⟨hjP, _, _, hndP, hWrtP, hKeyP, pPre, hGetP, hLP, _⟩ := hPflsOk pk0 jP hMemP
          obtain ⟨pPost, hPostP, hPOwn, hPSz, _, _, _, hPU32, _, _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId sPost
            pk0 pPre hB hGetP jP hjP hKeyP hndP hWrtP (fun x hx => hMeta jP hjP (Or.inr (Or.inr (List.mem_map_of_mem (f := Prod.snd) hMemP))) x (Or.inl hx))
            (fun x hx => hMeta jP hjP (Or.inr (Or.inr (List.mem_map_of_mem (f := Prod.snd) hMemP))) x (Or.inr hx))
          rw [hPostP] at hM'; cases hM'; exact absurd hLM' (isLivePflAcct_not_mkt ⟨hPOwn.trans hLP.1, hPSz.trans hLP.2.1,
            by unfold acctMagic; rw [hPU32 0 (by rw [hLP.2.1]; decide)]; exact (hPFroz pk0 jP hMemP).1⟩)
        · exact hInv.2.2.2.2.2.1 mk m' ((hClean mk m' hMkD hInM hInP).2 hM' hLM'.1 (Or.inl hLM'.2.2)) hLM' hDM'
  exact ⟨hGlob', hSide', hCoh', hAllId', hAllStr', hAllSt', mktKeys, hBkt'⟩

theorem dexLifecycleInv_of_nonDf_dirty
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c)
    {sPost : SvmState} (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    (isMod isLam : Pubkey → Prop)
    (hDirty : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length), ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        isMod (metas[i]'hi).key → ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      (∀ (i : Nat) (hi : i < metas.length), ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        isLam (metas[i]'hi).key → ¬ inSpan ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) + ABI.accLamportsOffset) 8 x) →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hNotDf : ∀ k a, isMod k → c.accts k = some a →
      ¬ (isLiveMktAcct df.percProgId a ∧ acctMktDex a = df.dexKey) ∧
      ¬ (isLivePflAcct df.percProgId a ∧ acctPflDex a = df.dexKey) ∧
      ¬ isClosedAcct df.percProgId a ∧ k ≠ df.dexKey)
    (hModKeep : ∀ k a, isMod k → c.accts k = some a → a.owner = df.percProgId → acctMagic a ≠ 0 →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = df.percProgId ∧ acctMagic a' ≠ 0 ∧
        (isLiveDexMktBool df a = false → isLiveDexMktBool df a' = false) ∧
        (isLiveDexPflBool df a = false → isLiveDexPflBool df a' = false))
    (hModBack : ∀ k a', isMod k → (commitTx c metas signers sPost).accts k = some a' →
      ¬ (isLiveMktAcct df.percProgId a' ∧ acctMktDex a' = df.dexKey) ∧
      ¬ (isLivePflAcct df.percProgId a' ∧ acctPflDex a' = df.dexKey) ∧ k ≠ df.dexKey) :
    ChainDexLifecycleInv df pflKeys (commitTx c metas signers sPost) := by
  have hEqData := dataEq_of_lamDirty_mem (df := df) hB isMod isLam hDirty
  obtain ⟨d0, hD0, _, _⟩ := hInv.2.2.2.1
  refine dexLifecycleInv_of_df_data_eq hInv hGlob' ?_ ?_ ?_
  · intro k a hA hC
    by_cases hM : isMod k
    · exfalso; have hn := hNotDf k a hM hA
      rcases hC with h | h | h | h
      · exact hn.1 h
      · exact hn.2.1 h
      · exact hn.2.2.1 h
      · exact hn.2.2.2 h
    · exact hEqData.1 k a hM hA
  · intro k a hA hO hMag
    by_cases hM : isMod k
    · exact hModKeep k a hM hA hO hMag
    · obtain ⟨a', hA', hO', hDt'⟩ := hEqData.1 k a hM hA
      have he := acct_eq_data_fields (progId := df.percProgId) hO' hDt'
      exact ⟨a', hA', hO'.trans hO, he.magic.symm ▸ hMag,
        fun hf => Bool.eq_false_iff.mpr fun ht => Bool.eq_false_iff.mp hf (let hp := isLiveDexMktBool_eq_true_iff.mp ht; isLiveDexMktBool_eq_true_iff.mpr ⟨he.liveMkt.mp hp.1, he.mktDex ▸ hp.2⟩),
        fun hf => Bool.eq_false_iff.mpr fun ht => Bool.eq_false_iff.mp hf (let hp := isLiveDexPflBool_eq_true_iff.mp ht; isLiveDexPflBool_eq_true_iff.mpr ⟨he.livePfl.mp hp.1, he.pflDex ▸ hp.2⟩)⟩
  · intro k a' hA' hC'
    by_cases hM : isMod k
    · exfalso; have hb := hModBack k a' hM hA'
      rcases hC' with h | h | h
      · exact hb.1 h
      · exact hb.2.1 h
      · exact hb.2.2 h
    · cases hPre : c.accts k with
      | some a => obtain ⟨a2, hA2, hO2, hD2⟩ := hEqData.1 k a hM hPre; rw [hA2] at hA'; cases hA'; exact ⟨a, rfl, hO2.symm, hD2.symm⟩
      | none =>
        have hSz0 := hEqData.2 k a' hM hPre hA'
        rcases hC' with ⟨hL, _⟩ | ⟨hL, _⟩ | rfl
        · exact absurd hL.2.1 (by rw [hSz0]; decide)
        · exact absurd hL.2.1 (by rw [hSz0]; decide)
        · rw [hD0] at hPre; cases hPre

end Percolator.Verify.WindDownReachability
namespace Percolator.Verify.WindDownReachabilityInternal
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachability

theorem syncLeg_hdr_disj {fData slotIdx : Ptr} (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8) :
    ∀ x, inSpan (fData + 0) 4 x ∨ inSpan (fData + PflOff.dex) 32 x → ¬ SyncLegFootprint fData slotIdx x := fun x hx hS => by
  have hDisj := legPtrAt_disj_hdr hf hIdx
  have hHdrV := hdrValid_of_pfl hf
  have hxHdr : inSpan fData PflOff.headerSize x := hx.elim
    (fun h => hHdrV.inSpan_sub (off := 0) (w := 4) (by decide) h)
    (fun h => hHdrV.inSpan_sub (off := PflOff.dex) (w := 32) (by decide) h)
  have dj : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ PflOff.headerSize.toNat → (4 ≤ o.toNat ∧ (o.toNat + w.toNat ≤ 24 ∨ 56 ≤ o.toNat)) → ¬ inSpan (fData + o) w x := fun {o w} ho hb h =>
    hx.elim (fun h1 => spanValid_field_disj hHdrV (by decide) ho (by simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq]; change _ ∨ _; have : (0 : UInt64).toNat = 0 := rfl; have : (4 : UInt64).toNat = 4 := rfl; omega) h1 h)
      (fun h2 => spanValid_field_disj hHdrV (by decide) ho (by simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq]; change _ ∨ _; have : PflOff.dex.toNat = 24 := rfl; have : (32 : UInt64).toNat = 32 := rfl; omega) h2 h)
  rcases hS with h | h | h | h | h
  · exact dj (by decide) (by decide) h
  · exact dj (by decide) (by decide) h
  · exact dj (by decide) (by decide) h
  · exact dj (by decide) (by decide) h
  · exact not_inSpan_of_spansDisjoint hDisj h hxHdr

theorem settleRefresh_hdr_disj {dData mData fData slotIdx : Ptr} {ab : Bool}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size) :
    (∀ x, inSpan (dData + 0) 4 x ∨ inSpan (dData + DexOff.nextMarketId) 8 x → ¬ SettleRefreshFootprint dData mData fData slotIdx ab x) ∧
    (∀ x, inSpan (mData + 0) 4 x ∨ inSpan (mData + MktOff.dex) 32 x ∨ inSpan (mData + MktOff.marketId) 8 x ∨ (ab = false ∧ inSpan (mData + MktOff.status) 1 x) →
      ¬ SettleRefreshFootprint dData mData fData slotIdx ab x) ∧
    (∀ x, inSpan (fData + 0) 4 x ∨ inSpan (fData + PflOff.dex) 32 x → ¬ SettleRefreshFootprint dData mData fData slotIdx ab x) := by
  have djD : ∀ x, (inSpan (dData + 0) 4 x ∨ inSpan (dData + DexOff.nextMarketId) 8 x) →
      ∀ {o : UInt64}, o.toNat + 8 ≤ DexOff.size.toNat → 80 ≤ o.toNat → ¬ inSpan (dData + o) 8 x := fun x hx o ho hb h =>
    hx.elim (fun h1 => spanValid_field_disj hd (by decide) ho (by simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq]; change _ ∨ _; have : (0 : UInt64).toNat = 0 := rfl; have : (4 : UInt64).toNat = 4 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega) h1 h)
      (fun h2 => spanValid_field_disj hd (by decide) ho (by simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq]; change _ ∨ _; have : DexOff.nextMarketId.toNat = 72 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega) h2 h)
  have djM : ∀ x, (inSpan (mData + 0) 4 x ∨ inSpan (mData + MktOff.dex) 32 x ∨ inSpan (mData + MktOff.marketId) 8 x ∨ (ab = false ∧ inSpan (mData + MktOff.status) 1 x)) →
      ∀ {o w : UInt64}, o.toNat + w.toNat ≤ MktOff.size.toNat → 48 ≤ o.toNat → ¬ inSpan (mData + o) w x := fun x hx o w ho hb h =>
    hx.elim (fun h1 => spanValid_field_disj hm (by decide) ho (by simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq]; change _ ∨ _; have : (0 : UInt64).toNat = 0 := rfl; have : (4 : UInt64).toNat = 4 := rfl; omega) h1 h) <| fun hx =>
    hx.elim (fun h2 => spanValid_field_disj hm (by decide) ho (by simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq]; change _ ∨ _; have : MktOff.dex.toNat = 16 := rfl; have : (32 : UInt64).toNat = 32 := rfl; omega) h2 h) <| fun hx =>
    hx.elim (fun h3 => spanValid_field_disj hm (by decide) ho (by simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq]; change _ ∨ _; have : MktOff.marketId.toNat = 8 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega) h3 h)
      (fun ⟨_, h4⟩ => spanValid_field_disj hm (by decide) ho (by simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq]; change _ ∨ _; have : MktOff.status.toNat = 4 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega) h4 h)
  refine ⟨fun x hx hS => ?_, fun x hx hS => ?_, fun x hx hS => ?_⟩
  · have hxD : inSpan dData DexOff.size x := hx.elim (hd.inSpan_sub (by decide)) (hd.inSpan_sub (by decide))
    rcases hS with h | h | h | h | h | h | h | h | h | ⟨_, h⟩ | h
    · exact djD x hx (by decide) (by decide) h
    · exact spansDisjoint_elim' hDM hxD (hm.inSpan_sub (by decide) h)
    · exact spansDisjoint_elim' hDM hxD (hm.inSpan_sub (by decide) h)
    · exact spansDisjoint_elim' hDM hxD (hm.inSpan_sub (by decide) h)
    · exact spansDisjoint_elim' hDM hxD (hm.inSpan_sub (by decide) h)
    · exact djD x hx (by decide) (by decide) h
    · exact djD x hx (by decide) (by decide) h
    · exact spansDisjoint_elim' hDM hxD (hm.inSpan_sub (by decide) h)
    · exact spansDisjoint_elim' hDM hxD (hm.inSpan_sub (by decide) h)
    · rcases h with h | h | h | h
      · exact djD x hx (by decide) (by decide) h
      · exact spansDisjoint_elim' hDM hxD (hm.inSpan_sub (by decide) h)
      · exact spansDisjoint_elim' hDM hxD (hm.inSpan_sub (by decide) h)
      · exact spansDisjoint_elim' hDM hxD (hm.inSpan_sub (w := 1) (by decide) h)
    · exact spansDisjoint_elim' hDF hxD ((syncLegFootprint_sub_pflMut hf hIdx h).subset_pfl hf)
  · have hxM : inSpan mData MktOff.size x := hx.elim (hm.inSpan_sub (by decide)) fun hx =>
      hx.elim (hm.inSpan_sub (by decide)) fun hx => hx.elim (hm.inSpan_sub (by decide)) fun ⟨_, h⟩ => hm.inSpan_sub (w := 1) (by decide) h
    rcases hS with h | h | h | h | h | h | h | h | h | ⟨hab, h⟩ | h
    · exact spansDisjoint_elim' hDM (hd.inSpan_sub (by decide) h) hxM
    · exact djM x hx (by decide) (by decide) h
    · exact djM x hx (by decide) (by decide) h
    · exact djM x hx (by decide) (by decide) h
    · exact djM x hx (by decide) (by decide) h
    · exact spansDisjoint_elim' hDM (hd.inSpan_sub (by decide) h) hxM
    · exact spansDisjoint_elim' hDM (hd.inSpan_sub (by decide) h) hxM
    · exact djM x hx (by decide) (by decide) h
    · exact djM x hx (by decide) (by decide) h
    · rcases h with h | h | h | h
      · exact spansDisjoint_elim' hDM (hd.inSpan_sub (by decide) h) hxM
      · exact djM x hx (by decide) (by decide) h
      · exact djM x hx (by decide) (by decide) h
      · rcases hx with h1 | h2 | h3 | ⟨hF, _⟩
        · exact spanValid_field_disj hm (by decide) (w2 := 1) (by decide) (by decide) h1 h
        · exact spanValid_field_disj hm (by decide) (w2 := 1) (by decide) (by decide) h2 h
        · exact spanValid_field_disj hm (by decide) (w2 := 1) (by decide) (by decide) h3 h
        · rw [hF] at hab; cases hab
    · exact spansDisjoint_elim' hMF hxM ((syncLegFootprint_sub_pflMut hf hIdx h).subset_pfl hf)
  · have hxF : inSpan fData PflOff.size x := hx.elim (hf.inSpan_sub (by decide)) (hf.inSpan_sub (by decide))
    rcases hS with h | h | h | h | h | h | h | h | h | ⟨_, h⟩ | h
    · exact spansDisjoint_elim' hDF (hd.inSpan_sub (by decide) h) hxF
    · exact spansDisjoint_elim' hMF (hm.inSpan_sub (by decide) h) hxF
    · exact spansDisjoint_elim' hMF (hm.inSpan_sub (by decide) h) hxF
    · exact spansDisjoint_elim' hMF (hm.inSpan_sub (by decide) h) hxF
    · exact spansDisjoint_elim' hMF (hm.inSpan_sub (by decide) h) hxF
    · exact spansDisjoint_elim' hDF (hd.inSpan_sub (by decide) h) hxF
    · exact spansDisjoint_elim' hDF (hd.inSpan_sub (by decide) h) hxF
    · exact spansDisjoint_elim' hMF (hm.inSpan_sub (by decide) h) hxF
    · exact spansDisjoint_elim' hMF (hm.inSpan_sub (by decide) h) hxF
    · rcases h with h | h | h | h
      · exact spansDisjoint_elim' hDF (hd.inSpan_sub (by decide) h) hxF
      · exact spansDisjoint_elim' hMF (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisjoint_elim' hMF (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisjoint_elim' hMF (hm.inSpan_sub (w := 1) (by decide) h) hxF
    · exact syncLeg_hdr_disj hf hIdx x hx h

theorem pflMut_hdr_disj {fData : Ptr} (hf : PflPtrValid fData) :
    ∀ x, inSpan (fData + 0) 4 x ∨ inSpan (fData + PflOff.dex) 32 x → ¬ PflMutableFootprint fData x := fun x hx hP => by
  have hHdrV := hdrValid_of_pfl hf
  have hDisj : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ PflOff.headerSize.toNat → (4 ≤ o.toNat ∧ (o.toNat + w.toNat ≤ 24 ∨ 56 ≤ o.toNat)) → ¬ inSpan (fData + o) w x := fun {o w} ho hb h =>
    hx.elim (fun h1 => spanValid_field_disj hHdrV (by decide) ho (by simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq]; change _ ∨ _; have : (0 : UInt64).toNat = 0 := rfl; have : (4 : UInt64).toNat = 4 := rfl; omega) h1 h)
      (fun h2 => spanValid_field_disj hHdrV (by decide) ho (by simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq]; change _ ∨ _; have : PflOff.dex.toNat = 24 := rfl; have : (32 : UInt64).toNat = 32 := rfl; omega) h2 h)
  have hxH : inSpan fData PflOff.headerSize x := hx.elim (hHdrV.inSpan_sub (by decide)) (hHdrV.inSpan_sub (by decide))
  rcases hP with h | h | h | h | h
  · exact hDisj (by decide) (by decide) h
  · exact hDisj (by decide) (by decide) h
  · exact hDisj (by decide) (by decide) h
  · exact hDisj (by decide) (by decide) h
  · have hSz976 : PflOff.size.toNat = 976 := rfl
    have hHdr144 : PflOff.headerSize.toNat = 144 := rfl
    have hAdd : (fData + PflOff.headerSize).toNat = fData.toNat + 144 := u64_add_toNat_noWrap (by have := hf.2; omega)
    have hRem : (PflOff.size - PflOff.headerSize).toNat = 832 := by decide
    unfold inSpan at h hxH; rw [hAdd, hRem] at h; rw [hHdr144] at hxH; omega

theorem closeSingleLegSide_memOut {mData oiOff rawOff adlOff rawB : Ptr} {isWD : Bool} {s s' : SvmState}
    (hm : MktPtrValid mData) (hSp : StackRoom s 16)
    (hKind : (oiOff = MktOff.oiLong ∧ rawOff = MktOff.rawBasisLong ∧ adlOff = MktOff.adlLong) ∨
             (oiOff = MktOff.oiShort ∧ rawOff = MktOff.rawBasisShort ∧ adlOff = MktOff.adlShort))
    (hok : Program.closeSingleLegSide mData oiOff rawOff adlOff rawB isWD s = .ok () s') :
    memEqOutside s'.mem s.mem (MemStackOr fun x => inSpan (mData + oiOff) 8 x ∨ inSpan (mData + rawOff) 8 x ∨ inSpan (mData + adlOff) 8 x) ∧
    StackStep s s' 16 := by
  have hNW : ∀ {o : Ptr}, (o = oiOff ∨ o = rawOff ∨ o = adlOff) → (mData + o).toNat + 8 ≤ 2 ^ 64 := fun ho => by
    rcases hKind with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rcases ho with rfl | rfl | rfl <;> exact (hm.off_noWrap (by decide) (by decide)).2.1
  unfold Program.closeSingleLegSide at hok; have hok := bind_loadU64_ok (bind_loadU64_ok hok)
  cases isWD
  · simp only [Bool.not_false, ↓reduceIte] at hok; have ⟨_, hok⟩ := bind_require_ok hok
    rcases bind_pureM_ok (PureM.checkedSub64 _ _) hok with ⟨r', _, hok⟩
    rcases (bind_ok_iff ..).mp hok with ⟨_, s1, h1, hok⟩; rw [storeU64_ok_iff] at h1
    have hSp1 : StackRoom s1 8 := by rw [h1]; exact hSp.mono (by omega)
    rcases (bind_ok_iff ..).mp hok with ⟨adl, s2, hDer, h2⟩; have ⟨_, hA, hSt⟩ := deriveAdlU64_spec _ r' adl s1 s2 hSp1 hDer; rw [storeU64_ok_iff] at h2
    refine ⟨fun x hx => by
      rw [h2, mem_writeU64_outside_span _ _ x _ (hNW (Or.inr (Or.inr rfl))) (fun h => hx (Or.inr (Or.inr (Or.inr h)))),
          hA x (fun h => hx (Or.inl h)),
          h1, mem_writeU64_outside_span _ _ x _ (hNW (Or.inr (Or.inl rfl))) (fun h => hx (Or.inr (Or.inr (Or.inl h))))],
      ⟨by have h1Sp : s1.stackSp = s.stackSp := by { rw [h1]; rfl }
          rw [h2]; change s.stackSp.toNat - 16 ≤ s2.stackSp.toNat; have := hSt.1; rw [h1Sp] at this; omega,
       by have h1Sp : s1.stackSp = s.stackSp := by { rw [h1]; rfl }
          rw [h2]; change s2.stackSp.toNat ≤ s.stackSp.toNat; have := hSt.2; rw [h1Sp] at this; exact this⟩⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    rcases bind_pureM_ok (PureM.checkedSub64 _ _) hok with ⟨r', _, hok⟩
    have hTail : ∀ (oiRed : UInt64) (s1 : SvmState), AccMemUnchanged s s1 → StackStep s s1 8 →
        (do let oi' ← checkedSub64 (s.readU64 (mData + oiOff)) oiRed; storeU64 mData oiOff oi'; storeU64 mData rawOff r'; storeU64 mData adlOff (← Program.deriveAdlU64 oi' r')) s1 = .ok () s' →
        memEqOutside s'.mem s.mem (MemStackOr fun x => inSpan (mData + oiOff) 8 x ∨ inSpan (mData + rawOff) 8 x ∨ inSpan (mData + adlOff) 8 x) ∧
        StackStep s s' 16 := fun oiRed s1 hA1 hSt1 hT => by
      rcases bind_pureM_ok (PureM.checkedSub64 _ _) hT with ⟨oi', _, hT⟩
      rcases (bind_ok_iff ..).mp hT with ⟨_, s2, h2, k⟩; rw [storeU64_ok_iff] at h2
      rcases (bind_ok_iff ..).mp k with ⟨_, s3, h3, k⟩; rw [storeU64_ok_iff] at h3
      rcases (bind_ok_iff ..).mp k with ⟨adl, s4, hDer, h4⟩
      have hSp3 : StackRoom s3 8 := by rw [h3, h2]; exact hSt1.room_after (need := 8) hSp
      have ⟨_, hA4, hSt4⟩ := deriveAdlU64_spec _ r' adl s3 s4 hSp3 hDer; rw [storeU64_ok_iff] at h4
      refine ⟨fun x hx => by
        rw [h4, mem_writeU64_outside_span _ _ x _ (hNW (Or.inr (Or.inr rfl))) (fun h => hx (Or.inr (Or.inr (Or.inr h)))),
            hA4 x (fun h => hx (Or.inl h)),
            h3, mem_writeU64_outside_span _ _ x _ (hNW (Or.inr (Or.inl rfl))) (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
            h2, mem_writeU64_outside_span _ _ x _ (hNW (Or.inl rfl)) (fun h => hx (Or.inr (Or.inl h))),
            hA1 x (fun h => hx (Or.inl h))],
        ⟨by have h23 : s3.stackSp = s1.stackSp := by { rw [h3, h2]; rfl }
            have h4Sp : s'.stackSp = s4.stackSp := by { rw [h4]; rfl }
            have hSt41 := hSt4.1; have hSt11 := hSt1.1; rw [h23] at hSt41; rw [h4Sp]; omega,
         by have h23 : s3.stackSp = s1.stackSp := by { rw [h3, h2]; rfl }
            have h4Sp : s'.stackSp = s4.stackSp := by { rw [h4]; rfl }
            have hSt42 := hSt4.2; have hSt12 := hSt1.2; rw [h23] at hSt42; rw [h4Sp]; exact Nat.le_trans hSt42 hSt12⟩⟩
    rcases ite_sol_cases hok with hZ' | hok
    · rcases (bind_ok_iff ..).mp hZ' with ⟨oiRed, s1, hP', hT⟩; rw [pure_ok_iff] at hP'; rw [hP'.2] at hT; exact hTail oiRed s (AccMemUnchanged.refl s) (StackStep.refl s 8) hT
    · rcases ite_sol_cases hok with hEq | hMul
      · rcases (bind_ok_iff ..).mp hEq with ⟨oiRed, s1, hP', hT⟩; rw [pure_ok_iff] at hP'; rw [hP'.2] at hT; exact hTail oiRed s (AccMemUnchanged.refl s) (StackStep.refl s 8) hT
      · rcases (bind_ok_iff ..).mp hMul with ⟨oiRed, s1, hM', hT⟩; have ⟨_, _, _, _, hSt1, hA1, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ _ oiRed s s1 (hSp.mono (by omega)) hM'; exact hTail oiRed s1 hA1 hSt1 hT

theorem threeSlot_post_dexLifecycleInv
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c)
    {sPost : SvmState} (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    (hSideAny : ∃ ks, ChainAllMktsSideRawSumInv df (commitTx c metas signers sPost) ks)
    (hCoh' : ChainAllPflLegCoherent df (commitTx c metas signers sPost))
    {jD jM jP : Nat} (hjD : jD < metas.length) (hjM : jM < metas.length) (hjP : jP < metas.length)
    (hNeDM : jD ≠ jM) (hNeDP : jD ≠ jP) (hNeMP : jM ≠ jP)
    (hndD : ((txAccSpecs c metas signers)[jD]'(by rw [txAccSpecs_length]; exact hjD)).isDup = false)
    (hndM : ((txAccSpecs c metas signers)[jM]'(by rw [txAccSpecs_length]; exact hjM)).isDup = false)
    (hndP : ((txAccSpecs c metas signers)[jP]'(by rw [txAccSpecs_length]; exact hjP)).isDup = false)
    (hWrtD : metaIsWritable metas (metas[jD]'hjD).key = true)
    (hWrtM : metaIsWritable metas (metas[jM]'hjM).key = true)
    (hWrtP : metaIsWritable metas (metas[jP]'hjP).key = true)
    {dPre mPre pPre : ChainAcct}
    (hDGet : c.accts (metas[jD]'hjD).key = some dPre) (hLD : isLiveDexAcct df.percProgId dPre)
    (hMGet : c.accts (metas[jM]'hjM).key = some mPre) (hLM : isLiveMktAcct df.percProgId mPre) (hDexM : acctMktDex mPre = (metas[jD]'hjD).key)
    (hPGet : c.accts (metas[jP]'hjP).key = some pPre) (hLP : isLivePflAcct df.percProgId pPre) (hDexP : acctPflDex pPre = (metas[jD]'hjD).key)
    {s0 : SvmState}
    (hAgree0 : (∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD)) DexOff.size x →
        s0.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
      (∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM)) MktOff.size x →
        s0.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
      (∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)) PflOff.size x →
        s0.mem x = (serializeTx c metas signers ix df.percProgId).mem x))
    (hStep : (metas[jD]'hjD).key = df.dexKey →
      SvmMktStep (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM)) (metas[jM]'hjM).key
        (s0.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM) + MktOff.marketId))
        [AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)] s0 sPost)
    (hMemC : memEqOutside sPost.mem (serializeTx c metas signers ix df.percProgId).mem
      (MemStackOr fun x =>
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD)) DexOff.size x ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM)) MktOff.size x ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)) PflOff.size x))
    (hDFz : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD) + 0) = MAGIC_DEX ∧
      sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD) + DexOff.nextMarketId) = acctDexNextMarketId dPre)
    (hMFz : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM) + 0) = MAGIC_MARKET ∧
      readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM) + MktOff.dex) = (metas[jD]'hjD).key)
    (hPFz : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP) + 0) = MAGIC_PORTFOLIO ∧
      readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP) + PflOff.dex) = (metas[jD]'hjD).key)
    (hMidEq : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM) + MktOff.marketId) =
      s0.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM) + MktOff.marketId))
    (hMStP : sPost.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM) + MktOff.status) = STATUS_ACTIVE ∨
      sPost.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM) + MktOff.status) = STATUS_WINDDOWN ∨
      sPost.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM) + MktOff.status) = STATUS_RESOLVED) :
    ChainDexLifecycleInv df pflKeys (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  let kD := (metas[jD]'hjD).key; let kM := (metas[jM]'hjM).key; let kP := (metas[jP]'hjP).key
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs jD)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs jM)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs jP)
  have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hOrD : (c.acctOrEmpty kD).data.size = 136 := by unfold Chain.acctOrEmpty; rw [hDGet, hLD.2.1]; rfl
  have hOrM : (c.acctOrEmpty kM).data.size = 464 := by unfold Chain.acctOrEmpty; rw [hMGet, hLM.2.1]; rfl
  have hOrP : (c.acctOrEmpty kP).data.size = 976 := by unfold Chain.acctOrEmpty; rw [hPGet, hLP.2.1]; rfl
  have hDirtyMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length), ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        (fun k => k = kD ∨ k = kM ∨ k = kP) (metas[i]'hi).key → ¬ inSlotFull (accPtr ACC_MEM_LO specs i) (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = sPre.mem x := fun x hx hNo =>
    hMemC x fun hr => hr.elim (fun hlt => by omega) fun hr' => hr'.elim
      (fun h => hNo jD hjD hndD (Or.inl rfl) (slot_inSlotFull_of_span (progId := df.percProgId) hB hjD hndD (off := 0) (w := DexOff.size) (by rw [hOrD]; decide) (by rwa [u64_add_0])))
      (fun h => h.elim
        (fun h => hNo jM hjM hndM (Or.inr (Or.inl rfl)) (slot_inSlotFull_of_span (progId := df.percProgId) hB hjM hndM (off := 0) (w := MktOff.size) (by rw [hOrM]; decide) (by rwa [u64_add_0])))
        (fun h => hNo jP hjP hndP (Or.inr (Or.inr rfl)) (slot_inSlotFull_of_span (progId := df.percProgId) hB hjP hndP (off := 0) (w := PflOff.size) (by rw [hOrP]; decide) (by rwa [u64_add_0]))))
  have hHdr : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j = jD ∨ j = jM ∨ j = jP → ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO specs j) x → sPost.mem x = sPre.mem x := fun j hj hnd _ x hx => by
    let pj := accPtr ACC_MEM_LO specs j
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
    have h40 := ptr_add (b := pj) 40 40 (by have := hIj.2.1; dsimp only [pj, specs] at *; omega)
    have h80 := ptr_add (b := pj) 80 80 (by have := hIj.2.1; dsimp only [pj, specs] at *; omega)
    have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by
      unfold inSlotOwnerDataLen inSpanNat at hx; have := hIj.1; dsimp only [pj, specs] at *; rcases hx with h | h <;> (first | rw [h40] at h | rw [h80] at h) <;> omega
    have hInF : inSlotFull pj (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
      unfold inSlotOwnerDataLen inSpanNat at hx; unfold inSlotFull inSpanNat; have := hIj.2.1; dsimp only [pj, specs] at *; rcases hx with h | h <;> (first | rw [h40] at h | rw [h80] at h) <;> omega
    have hDisjAny : ∀ {i} (hi : i < metas.length) (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false) {sz : UInt64},
        (c.acctOrEmpty (metas[i]'hi).key).data.size = sz.toNat → (i = j → False) → ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs i)) sz x := fun {i} hi hndi {sz} hOrI hne hSp' =>
      inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj hi (fun e => hne e.symm) hnd hndi
        (slot_inSlotFull_of_span (progId := df.percProgId) hB hi hndi (off := 0) (w := sz) (by rw [hOrI, show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add]; exact Nat.le_refl _) (by rwa [u64_add_0])) hInF
    have hNotSelf : ∀ {sz : UInt64}, (c.acctOrEmpty (metas[j]'hj).key).data.size = sz.toNat → ¬ inSpan (AccountView.dataPtr pj) sz x := fun {sz} _ hSp' => by
      have hPD := dataPtr_toNat_of_lt (a := pj) (by have := hIj.2.1; dsimp only [pj, specs] at *; omega)
      unfold inSlotOwnerDataLen inSpanNat at hx; unfold inSpan at hSp'; have := hIj.2.1; dsimp only [pj, specs] at hSp' hx ⊢
      rcases hx with h | h <;> (first | rw [h40] at h | rw [h80] at h) <;> (rw [hPD] at hSp'; omega)
    exact hMemC x fun hr => hr.elim (fun hlt => by omega) fun hr' => hr'.elim
      (fun h => by by_cases e : j = jD; subst e; exact hNotSelf (by exact hOrD) h; exact hDisjAny hjD hndD (by exact hOrD) (fun e' => e e'.symm) h)
      (fun h => h.elim
        (fun h => by by_cases e : j = jM; subst e; exact hNotSelf (by exact hOrM) h; exact hDisjAny hjM hndM (by exact hOrM) (fun e' => e e'.symm) h)
        (fun h => by by_cases e : j = jP; subst e; exact hNotSelf (by exact hOrP) h; exact hDisjAny hjP hndP (by exact hOrP) (fun e' => e e'.symm) h))
  obtain ⟨dPost, hdPost, hdPOwn, hdPSz, _, _, _, hdPU32, _, _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId
    sPost kD dPre hB hDGet jD hjD rfl hndD hWrtD (fun x hx => hHdr jD hjD hndD (Or.inl rfl) x (Or.inl hx)) (fun x hx => hHdr jD hjD hndD (Or.inl rfl) x (Or.inr hx))
  obtain ⟨mPost, hmPost, hmPOwn, hmPSz, _, hmPByte, _, hmPU32, _, hmPPk⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId
    sPost kM mPre hB hMGet jM hjM rfl hndM hWrtM (fun x hx => hHdr jM hjM hndM (Or.inr (Or.inl rfl)) x (Or.inl hx)) (fun x hx => hHdr jM hjM hndM (Or.inr (Or.inl rfl)) x (Or.inr hx))
  obtain ⟨pPost, hpPost, hpPOwn, hpPSz, _, _, _, hpPU32, _, hpPPk⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId
    sPost kP pPre hB hPGet jP hjP rfl hndP hWrtP (fun x hx => hHdr jP hjP hndP (Or.inr (Or.inr rfl)) x (Or.inl hx)) (fun x hx => hHdr jP hjP hndP (Or.inr (Or.inr rfl)) x (Or.inr hx))
  by_cases hkDdf : kD = df.dexKey
  · have hClean := dirty_mem_clean_pair_noMag hB (fun k => k = kD ∨ k = kM ∨ k = kP) hDirtyMem
    refine commitTx_svmMultiMkt_dexLifecycleInv hB hInv hGlob' hSideAny hCoh' hjD hndD hWrtD hkDdf (hkDdf ▸ hDGet) hLD
      [(kM, jM)] (by simp)
      (fun mk jM' hMem => by simp only [List.mem_singleton, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩; exact ⟨hjM, hNeDM.symm, hndM, hWrtM, rfl, mPre, hMGet, hLM, hDexM.trans hkDdf⟩)
      [(kP, jP)] (by simp)
      (fun pk jP' hMem => by simp only [List.mem_singleton, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩; exact ⟨hjP, hNeDP.symm, by simp [hNeMP.symm], hndP, hWrtP, rfl, pPre, hPGet, hLP, hDexP.trans hkDdf⟩)
      ⟨hAgree0.1,
       fun mk jM' hMem => by simp only [List.mem_singleton, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩; exact hAgree0.2.1,
       fun pk jP' hMem => by simp only [List.mem_singleton, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩; exact hAgree0.2.2⟩
      (fun j hj hj012 => hHdr j hj (by rcases hj012 with rfl | hM | hP; exact hndD; obtain ⟨⟨_, _⟩, hm, rfl⟩ := List.mem_map.mp hM; simp at hm; rcases hm with ⟨_, rfl⟩; exact hndM; obtain ⟨⟨_, _⟩, hp, rfl⟩ := List.mem_map.mp hP; simp at hp; rcases hp with ⟨_, rfl⟩; exact hndP)
        (by rcases hj012 with rfl | hM | hP; exact Or.inl rfl; obtain ⟨⟨_, _⟩, hm, rfl⟩ := List.mem_map.mp hM; simp at hm; rcases hm with ⟨_, rfl⟩; exact Or.inr (Or.inl rfl); obtain ⟨⟨_, _⟩, hp, rfl⟩ := List.mem_map.mp hP; simp at hp; rcases hp with ⟨_, rfl⟩; exact Or.inr (Or.inr rfl)))
      (SvmMktStep.embed (mk := kM) (mData := mData) (by simp) (by simp) (by dsimp only [mData, specs]; simp) hMidEq
        (fun _ hM' hne _ => by simp only [List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq] at hM'; exact absurd hM'.2 hne)
        (by exact hStep hkDdf))
      hDFz
      (fun mk jM' hMem => by simp only [List.mem_singleton, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩; exact ⟨hMFz.1, hMFz.2.trans hkDdf⟩)
      (fun pk jP' hMem => by simp only [List.mem_singleton, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩; exact ⟨hPFz.1, hPFz.2.trans hkDdf⟩)
      (fun mk jM' mPost' hMem hM' => by
        simp only [List.mem_singleton, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩
        rw [hmPost] at hM'; cases hM'
        have hS4 : (byteArrayRead mPost.data MktOff.status.toNat : UInt8) = sPost.readU8 (mData + MktOff.status) :=
          hmPByte MktOff.status.toNat (by rw [hLM.2.1]; decide)
        unfold acctMktStatus; rw [hS4]; exact hMStP)
      (fun k a hkd hkm hkp => hClean k a (by rintro (rfl | rfl | rfl); exact hkd hkDdf; exact hkm (by simp); exact hkp (by simp)))
  · have hLDPost : isLiveDexAcct df.percProgId dPost := ⟨hdPOwn.trans hLD.1, hdPSz.trans hLD.2.1, by unfold acctMagic; rw [hdPU32 0 (by rw [hLD.2.1]; decide)]; exact hDFz.1⟩
    have hLMPost : isLiveMktAcct df.percProgId mPost := ⟨hmPOwn.trans hLM.1, hmPSz.trans hLM.2.1, by unfold acctMagic; rw [hmPU32 0 (by rw [hLM.2.1]; decide)]; exact hMFz.1⟩
    have hLPPost : isLivePflAcct df.percProgId pPost := ⟨hpPOwn.trans hLP.1, hpPSz.trans hLP.2.1, by unfold acctMagic; rw [hpPU32 0 (by rw [hLP.2.1]; decide)]; exact hPFz.1⟩
    have hMDxP : acctMktDex mPost = kD := by unfold acctMktDex; rw [hmPPk MktOff.dex.toNat (by rw [hLM.2.1]; decide)]; exact hMFz.2
    have hPDxP : acctPflDex pPost = kD := by unfold acctPflDex; rw [hpPPk PflOff.dex.toNat (by rw [hLP.2.1]; decide)]; exact hPFz.2
    have hNeMD : kM ≠ df.dexKey := fun e => by obtain ⟨d0, hD0, hLD0, _⟩ := hInv.2.2.2.1; rw [← e, hMGet] at hD0; cases hD0; exact isLiveMktAcct_not_dex hLM hLD0
    have hNePD : kP ≠ df.dexKey := fun e => by obtain ⟨d0, hD0, hLD0, _⟩ := hInv.2.2.2.1; rw [← e, hPGet] at hD0; cases hD0; exact isLivePflAcct_not_dex hLP hLD0
    refine dexLifecycleInv_of_nonDf_dirty hB hInv hGlob' (fun k => k = kD ∨ k = kM ∨ k = kP) (fun _ => False) (fun x hx hD _ => hDirtyMem x hx hD) ?_ ?_ ?_
    · intro k a hMod hA
      rcases hMod with rfl | rfl | rfl
      · rw [hDGet] at hA; cases hA; exact ⟨fun h => isLiveDexAcct_not_mkt hLD h.1, fun h => isLiveDexAcct_not_pfl hLD h.1, isLiveDexAcct_not_closed hLD, hkDdf⟩
      · rw [hMGet] at hA; cases hA; exact ⟨fun h => hkDdf (hDexM.symm.trans h.2), fun h => isLiveMktAcct_not_pfl hLM h.1, isLiveMktAcct_not_closed hLM, hNeMD⟩
      · rw [hPGet] at hA; cases hA; exact ⟨fun h => isLivePflAcct_not_mkt hLP h.1, fun h => hkDdf (hDexP.symm.trans h.2), isLivePflAcct_not_closed hLP, hNePD⟩
    · intro k a hMod hA _ _
      rcases hMod with rfl | rfl | rfl
      · rw [hDGet] at hA; cases hA; exact ⟨dPost, hdPost, hLDPost.1, by rw [hLDPost.2.2]; decide,
          fun _ => Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_mkt hLDPost (isLiveDexMktBool_eq_true_iff.mp h).1,
          fun _ => Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_pfl hLDPost (isLiveDexPflBool_eq_true_iff.mp h).1⟩
      · rw [hMGet] at hA; cases hA; exact ⟨mPost, hmPost, hLMPost.1, by rw [hLMPost.2.2]; decide,
          fun _ => Bool.eq_false_iff.mpr fun h => hkDdf (hMDxP.symm.trans (isLiveDexMktBool_eq_true_iff.mp h).2),
          fun _ => Bool.eq_false_iff.mpr fun h => isLiveMktAcct_not_pfl hLMPost (isLiveDexPflBool_eq_true_iff.mp h).1⟩
      · rw [hPGet] at hA; cases hA; exact ⟨pPost, hpPost, hLPPost.1, by rw [hLPPost.2.2]; decide,
          fun _ => Bool.eq_false_iff.mpr fun h => isLivePflAcct_not_mkt hLPPost (isLiveDexMktBool_eq_true_iff.mp h).1,
          fun _ => Bool.eq_false_iff.mpr fun h => hkDdf (hPDxP.symm.trans (isLiveDexPflBool_eq_true_iff.mp h).2)⟩
    · intro k a' hMod hA'
      rcases hMod with rfl | rfl | rfl
      · rw [hdPost] at hA'; cases hA'; exact ⟨fun h => isLiveDexAcct_not_mkt hLDPost h.1, fun h => isLiveDexAcct_not_pfl hLDPost h.1, hkDdf⟩
      · rw [hmPost] at hA'; cases hA'; exact ⟨fun h => hkDdf (hMDxP.symm.trans h.2), fun h => isLiveMktAcct_not_pfl hLMPost h.1, hNeMD⟩
      · rw [hpPost] at hA'; cases hA'; exact ⟨fun h => isLivePflAcct_not_mkt hLPPost h.1, fun h => hkDdf (hPDxP.symm.trans h.2), hNePD⟩

theorem txSlot_hdr_disj_own {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {x : UInt64} (hx : inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) x) :
    ACC_MEM_LO.toNat ≤ x.toNat ∧
    inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x ∧
    (∀ {off w : UInt64}, off.toNat + w.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) w x) ∧
    ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset) 8 x := by
  let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
  have hS := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hJHi : p.toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + 10240 < 2 ^ 64 := hS.2.1
  have hJLo : ACC_MEM_LO.toNat ≤ p.toNat := hS.1
  have h40n : (40 : UInt64).toNat = 40 := rfl
  have h80n : (80 : UInt64).toNat = 80 := rfl
  have h72n : ABI.accLamportsOffset.toNat = 72 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h40 := u64_add_toNat_noWrap (a := p) (b := 40) (by omega)
  have h80 := u64_add_toNat_noWrap (a := p) (b := 80) (by omega)
  have h72w := u64_add_toNat_noWrap (a := p) (b := ABI.accLamportsOffset) (by omega)
  have hOxNat : p.toNat + 40 ≤ x.toNat ∧ x.toNat < p.toNat + 72 ∨ p.toNat + 80 ≤ x.toNat ∧ x.toNat < p.toNat + 88 := by
    unfold inSlotOwnerDataLen inSpanNat at hx; rcases hx with h | h
    · rw [h40] at h; exact Or.inl h
    · rw [h80] at h; exact Or.inr h
  have hPD := dataPtr_toNat_of_lt (a := p) (by omega)
  dsimp only [p] at hJHi hJLo h40 h80 h72w hOxNat hPD
  refine ⟨by rcases hOxNat with h | h <;> omega, by unfold inSlotFull inSpanNat; rcases hOxNat with h | h <;> omega,
    fun {off w} hfit hin => by
      have hAdd := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (b := off) (by rw [hPD]; omega)
      unfold inSpan at hin; rw [hAdd, hPD] at hin; rcases hOxNat with h | h <;> omega,
    fun hin => by unfold inSpan at hin; rw [h72w, h72n] at hin; rcases hOxNat with h | h <;> omega⟩

end Percolator.Verify.WindDownReachabilityInternal
namespace Percolator.Verify.WindDownReachability
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachabilityInternal


end Percolator.Verify.WindDownReachability
