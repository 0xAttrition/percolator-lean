/-
  Percolator.Verify.TypedKernelInvPfl

  Portfolio-side shared-kernel invariants, proved directly on the compiled typed kernels of
  `Percolator.Core.Kernels` (`syncLegMargins`, `freeLegIfEmpty`, `findOrAllocLegSlot`,
  `creditLegRaw`, `debitLegRaw`, `bilateralReduceCore`) with exact `MemStackOr` footprints:

  * `PflMmExact`   : `totalLockedMm = Σ_{j<8} lockedMm_j`   (`TypedKernelSpecs.sumLockedMm`)
  * `MktGlobalInv`, `mktFrozenFields`, `DexBucketsConserved` (market / dex records)
  * `legSumRead_eq_chainLegSum`: bridge from the `SvmState` leg sum to the committed
    `TypedChainComposition.PflMmExact (readChainAcctFromSlot ..)`.

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
-/
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedChainComposition

namespace Percolator.Verify.TypedKernelInvPfl

open LeanSVM LeanSVM.Verify LeanSVM.Math Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs LeanSVM.Verify.MathSpecs
open Percolator.Verify.TypedChainComposition (MktGlobalInv mktFrozenFields DexBucketsConserved)

/-- `Σ lockedMm` over the 8 leg slots read from `SvmState` memory (`= Specs.sumLockedMm`). -/
abbrev legSumRead (s : SvmState) (p : Ptr) : Nat := sumLockedMm s p

/-- Portfolio locked-MM exactness at the `SvmState` level. -/
def PflMmExactRead (s : SvmState) (p : Ptr) : Prop :=
  (PortfolioHeader.read s p).totalLockedMm.toNat = legSumRead s p

/-- Every leg slot whose `active` flag is clear carries `lockedMm = 0` (the allocator relies on it:
    `findOrAllocLegSlot` overwrites an inactive slot's `lockedMm` with `0`). -/
def InactiveLegsClean (s : SvmState) (p : Ptr) : Prop :=
  ∀ j : UInt64, j.toNat < 8 → (Leg.read s (legPtrAt p j)).active = 0 →
    (Leg.read s (legPtrAt p j)).lockedMm = 0

/-- Everything a portfolio-side kernel may write: the `Dex` / `Market` field spans and the whole
    portfolio account (`PflOff.size`). -/
def PflFoot (d m p : Ptr) (x : Ptr) : Prop :=
  inFieldSpans d Dex.fieldSpans x ∨ inFieldSpans m Market.fieldSpans x ∨ inSpan p PflOff.size x

theorem wall_pflFoot {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {x : Ptr}
    (h : Wall d m p (legPtrAt p i) x) : PflFoot d m p x := by
  have fi := pf.leg hi
  have hL := legPtrAt_toNat pf hi
  have hP : PflOff.size.toNat = 976 := rfl
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ?_)
    have := inFieldSpans_inSpan fi.vp (by decide) h
    unfold inSpan at this ⊢; have : PortfolioHeader.size.toNat = 144 := rfl; omega
  · refine Or.inr (Or.inr ?_)
    have := inFieldSpans_inSpan fi.vl (by decide) h
    unfold inSpan at this ⊢; have : Leg.size.toNat = 104 := rfl; omega

/-! ## 1. `syncLegMargins` -/

/-- **Item 1.** `syncLegMargins` preserves `totalLockedMm = Σ lockedMm` (bridging
    `syncLegMargins_spec`), leaves `Dex` and `Market` bit-for-bit unchanged, and only writes
    inside the four struct spans. -/
theorem syncLegMargins_preserves_lockedMm {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (curSlot : UInt64) (s s' : SvmState) (hSp : StackRoom s 40)
    (h : syncLegMargins m p slotIdx curSlot s = .ok () s') :
    (PflMmExactRead s p → PflMmExactRead s' p) ∧
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    MemStackOr s s' (PflFoot d m p) := by
  obtain ⟨_, _, -, -, c, -⟩ := syncLegMargins_spec pf hi curSlot s s' rfl rfl rfl rfl hSp h
  obtain ⟨-, -, hLk, -, hoth⟩ := syncLegMargins_sums pf hi curSlot s s' hSp h
  exact ⟨hLk, c.rd, c.rm, hoth, MemStackOr.weaken (fun x hx => wall_pflFoot pf hi hx) c.w⟩

/-! ## 2. `freeLegIfEmpty` -/

theorem legSum_congr (f : Leg → UInt64) {s s' : SvmState} {p : Ptr}
    (h : ∀ j : UInt64, j.toNat < 8 → f (Leg.read s' (legPtrAt p j)) = f (Leg.read s (legPtrAt p j))) :
    legSum f s' p = legSum f s p := by
  unfold legSum
  congr 1
  apply List.map_congr_left
  intro j hj
  have := List.mem_range.mp hj
  have hh := h (UInt64.ofNat j) (Specs.ofNat_lt8 this)
  simp only [hh]

/-- **Item 2.** `freeLegIfEmpty` preserves `totalLockedMm = Σ lockedMm` (it zeroes a slot only when
    `lockedMm = 0`), `InactiveLegsClean`, and leaves `Dex` / `Market` (including `activeLegs`) and all
    other legs unchanged. -/
theorem freeLegIfEmpty_preserves_lockedMm {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (s s' : SvmState) (h : freeLegIfEmpty p i s = .ok () s') :
    (PflMmExactRead s p → PflMmExactRead s' p) ∧
    (InactiveLegsClean s p → InactiveLegsClean s' p) ∧
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧
    PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    MemStackOr s s' (inSpan (legPtrAt p i) Leg.size) := by
  obtain ⟨hw, hz, hn, hoth, hH, hD, hM⟩ := freeLegIfEmpty_spec pf i hi s s' h
  have fi := pf.leg hi
  have hLk : (Leg.read s' (legPtrAt p i)).lockedMm = (Leg.read s (legPtrAt p i)).lockedMm := by
    by_cases hc : (Leg.read s (legPtrAt p i)).active ≠ 0 ∧ (Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∧
      (Leg.read s (legPtrAt p i)).rawBasis = 0 ∧ (Leg.read s (legPtrAt p i)).posPnl = 0 ∧
      (Leg.read s (legPtrAt p i)).lockedMm = 0
    · rw [hz hc, hc.2.2.2.2]; rfl
    · rw [hn hc]
  have hsum : legSum Leg.lockedMm s' p = legSum Leg.lockedMm s p := by
    apply legSum_congr
    intro j hj
    by_cases hji : j = i
    · subst hji; exact hLk
    · rw [hoth j hj hji]
  refine ⟨fun hx => ?_, fun hx j hj ha => ?_, hD, hM, hH, hoth, ?_⟩
  · unfold PflMmExactRead legSumRead sumLockedMm at *; rw [hH, hsum]; exact hx
  · by_cases hji : j = i
    · subst hji
      by_cases hc : (Leg.read s (legPtrAt p j)).active ≠ 0 ∧ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT ∧
        (Leg.read s (legPtrAt p j)).rawBasis = 0 ∧ (Leg.read s (legPtrAt p j)).posPnl = 0 ∧
        (Leg.read s (legPtrAt p j)).lockedMm = 0
      · rw [hz hc]; rfl
      · rw [hn hc] at ha ⊢; exact hx j hj ha
    · rw [hoth j hj hji] at ha ⊢; exact hx j hj ha
  · exact MemStackOr.weaken (fun x ⟨g, hg, hx⟩ => by
      obtain rfl := List.mem_singleton.mp hg
      have hh := inFieldSpans_inSpan fi.vl (by decide) (⟨_, List.mem_singleton.mpr rfl, hx⟩ : inFieldSpans (legPtrAt p i) [⟨0, Leg.size⟩] x)
      exact hh) hw


/-! ## 3. `findOrAllocLegSlot` -/

theorem findLegLoop_pure (p mid : UInt64) : ∀ (n : Nat) (idx r : UInt64) (s s' : SvmState),
    (MAX_LEGS - idx).toNat = n → findLegLoop p mid idx s = .ok r s' → s' = s ∧ r.toNat ≤ 8 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro idx r s s' hn h
  rw [findLegLoop] at h
  split at h
  · obtain ⟨hr, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨rfl, by rw [hr]; decide⟩
  · rename_i hlt
    have hlt' : idx.toNat < 8 := by
      have : ¬ (idx ≥ MAX_LEGS) := hlt
      have h8 : MAX_LEGS.toNat = 8 := rfl
      exact by have := mt UInt64.le_iff_toNat_le.mpr (by simpa using this); omega
    have hrec : ∀ s2 : SvmState, s2 = s → findLegLoop p mid (idx + 1) s2 = .ok r s' →
        s' = s ∧ r.toNat ≤ 8 := by
      intro s2 hs2 h2
      subst hs2
      refine ih (MAX_LEGS - (idx + 1)).toNat ?_ (idx + 1) r s2 s' rfl h2
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have h8 : MAX_LEGS.toNat = 8 := rfl
      have hadd : (idx + 1).toNat = idx.toNat + 1 := by
        rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))] at hn ⊢
      omega
    obtain ⟨act, s1, hk, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
    clear h
    obtain ⟨-, rfl⟩ := (Leg.get_active_ok_iff _ _ _ _).mp hk
    dsimp only at h2
    split at h2
    · obtain ⟨lm, s2, hk2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h2
      obtain ⟨-, rfl⟩ := (Leg.get_marketId_ok_iff _ _ _ _).mp hk2
      split at h
      · obtain ⟨hr, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
        exact ⟨rfl, by rw [hr]; omega⟩
      · exact hrec _ rfl h
    · exact hrec _ rfl h2

theorem findEmptySlotLoop_pure (p : UInt64) : ∀ (n : Nat) (idx r : UInt64) (s s' : SvmState),
    (MAX_LEGS - idx).toNat = n → findEmptySlotLoop p idx s = .ok r s' →
    s' = s ∧ r.toNat ≤ 8 ∧ (r.toNat < 8 → (Leg.read s (legPtrAt p r)).active = 0) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro idx r s s' hn h
  rw [findEmptySlotLoop] at h
  split at h
  · obtain ⟨hr, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨rfl, by rw [hr]; decide, fun hh => by rw [hr] at hh; exact absurd hh (by decide)⟩
  · rename_i hlt
    have hlt' : idx.toNat < 8 := by
      have : ¬ (idx ≥ MAX_LEGS) := hlt
      have h8 : MAX_LEGS.toNat = 8 := rfl
      exact by have := mt UInt64.le_iff_toNat_le.mpr (by simpa using this); omega
    obtain ⟨act, s1, hk, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
    clear h
    obtain ⟨hv, rfl⟩ := (Leg.get_active_ok_iff _ _ _ _).mp hk
    split at h2
    · rename_i hz
      obtain ⟨hr, rfl⟩ := (pure_ok_iff _ _ _ _).mp h2
      refine ⟨rfl, by rw [hr]; omega, fun _ => ?_⟩
      rw [hr, ← hv]; simpa using hz
    · have hrec : ∀ s2 : SvmState, s2 = s1 → findEmptySlotLoop p (idx + 1) s2 = .ok r s' → s' = s1 ∧ r.toNat ≤ 8 ∧
          (r.toNat < 8 → (Leg.read s1 (legPtrAt p r)).active = 0) := by
        intro s2 hs2 h2
        subst hs2
        refine ih (MAX_LEGS - (idx + 1)).toNat ?_ (idx + 1) r s2 s' rfl h2
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have h8 : MAX_LEGS.toNat = 8 := rfl
        have hadd : (idx + 1).toNat = idx.toNat + 1 := by
          rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))] at hn ⊢
        omega
      exact hrec _ rfl h2


theorem legMarket_disj {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {k : Ptr}
    (hK : spansDisjoint k 32 p PflOff.size) :
    spansDisjoint (legPtrAt p i + Leg.marketOff) 32 k 32 := by
  have fi := pf.leg hi
  have hL := legPtrAt_toNat pf hi
  have hP : PflOff.size.toNat = 976 := rfl
  have hM : Leg.marketOff.toNat + 32 ≤ Leg.size.toNat := by decide
  have hS : Leg.size.toNat = 104 := rfl
  have hn : (legPtrAt p i + Leg.marketOff).toNat = (legPtrAt p i).toNat + Leg.marketOff.toNat :=
    u64_add_toNat_noWrap (by have := fi.vl.2; have : Leg.size.toNat = 104 := rfl; omega)
  have h32 : (32 : UInt64).toNat = 32 := rfl
  unfold spansDisjoint at hK ⊢
  rw [hn]; rw [h32] at hK ⊢
  omega

/-- **Item 3.** `findOrAllocLegSlot` preserves `totalLockedMm = Σ lockedMm` (the allocated slot is
    inactive, hence clean by `InactiveLegsClean`, and is re-initialised with `lockedMm = 0`), preserves
    `InactiveLegsClean`, leaves `Dex` / `Market` unchanged, and returns a slot `< 8`. The market key
    pointer must be disjoint from the portfolio account. -/
theorem findOrAllocLegSlot_preserves_lockedMm {d m p : Ptr} (pf : PFrame d m p) {mktKey : Ptr}
    (hK : spansDisjoint mktKey 32 p PflOff.size) (hKnw : mktKey.toNat + 32 ≤ 2 ^ 64)
    {mid slot : UInt64} (s s' : SvmState) (h : findOrAllocLegSlot p mktKey mid s = .ok slot s') :
    slot.toNat < 8 ∧
    (PflMmExactRead s p → InactiveLegsClean s p → PflMmExactRead s' p ∧ InactiveLegsClean s' p) ∧
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧
    MemStackOr s s' (PflFoot d m p) := by
  unfold findOrAllocLegSlot at h
  obtain ⟨ex, s1, hk, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨hs1, hex8⟩ := findLegLoop_pure p mid _ 0 ex s s1 rfl hk
  subst s1
  split at h2
  · rename_i hlt
    obtain ⟨_, s2, hk2, h3⟩ := (bind_ok_iff _ _ _ _ _).mp h2
    obtain ⟨-, rfl⟩ := (Leg.require_market_ok_iff _ _ _ _ _).mp hk2
    obtain ⟨hr, rfl⟩ := (pure_ok_iff _ _ _ _).mp h3
    refine ⟨by rw [hr]; have : MAX_LEGS.toNat = 8 := rfl; have := UInt64.lt_iff_toNat_lt.mp hlt; omega,
      fun a b => ⟨a, b⟩, rfl, rfl, MemStackOr.refl _ _⟩
  · obtain ⟨emp, s2, hk2, h3⟩ := (bind_ok_iff _ _ _ _ _).mp h2
    obtain ⟨hs2, hemp8, hact⟩ := findEmptySlotLoop_pure p _ 0 emp s s2 rfl hk2
    subst s2
    obtain ⟨_, s3, hk3, h4⟩ := (bind_ok_iff _ _ _ _ _).mp h3
    obtain ⟨hreq, hs3⟩ := (require_ok_iff _ _ _ _ _).mp hk3
    subst s3
    have hempLt : emp.toNat < 8 := by
      have h8 : MAX_LEGS.toNat = 8 := rfl
      have := UInt64.lt_iff_toNat_lt.mp (by simpa using hreq)
      omega
    have f := pf.leg hempLt
    have c : Ctx s s d m p (legPtrAt p emp) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p)
        (Leg.read s (legPtrAt p emp)) := Ctx.init
    have h := h4
    setL Leg.read_after_set_active
    setL Leg.read_after_set_side
    setL Leg.read_after_set_marketId
    bd
    obtain ⟨r, w⟩ := Leg.read_after_copy_market _ _ _ _ f.vl (legMarket_disj pf hempLt hK) hKnw hk
    rw [c.rl] at r
    have c := c.wL f (by decide) (by decide) r w
    setL Leg.read_after_set_rawBasis
    setL Leg.read_after_set_entryK
    setL Leg.read_after_set_posPnl
    setL Leg.read_after_set_cachedMm
    setL Leg.read_after_set_cachedIm
    setL Leg.read_after_set_lastRefreshSlot
    setL Leg.read_after_set_lockedMm
    obtain ⟨hr, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    subst hr
    have hs := legSum_upd Leg.lockedMm pf hempLt c
    have hcl : ∀ (hx : InactiveLegsClean s p), (Leg.read s (legPtrAt p slot)).lockedMm = 0 :=
      fun hx => hx slot hempLt (hact hempLt)
    refine ⟨hempLt, fun hE hC => ⟨?_, ?_⟩, c.rd, c.rm, MemStackOr.weaken (fun x hx => wall_pflFoot pf hempLt hx) c.w⟩
    · unfold PflMmExactRead legSumRead sumLockedMm at *
      rw [c.rh]
      rw [c.rl] at hs
      have := hcl hC
      have z : (0 : UInt64).toNat = 0 := rfl
      rw [this] at hs
      simp only [z] at hs
      omega
    · intro j hj ha
      by_cases hje : j = slot
      · subst hje
        rw [c.rl] at ha
        simp at ha
      · rw [Ctx.other_leg pf hempLt hj (Ne.symm hje) c] at ha ⊢
        exact hC j hj ha


/-! ## 4. `creditLegRaw` / `debitLegRaw` -/

theorem addU64AtErr_sp {ptr off d err r : UInt64} {s s' : SvmState}
    (h : addU64AtErr ptr off d err s = .ok r s') : s'.stackSp = s.stackSp := by
  obtain ⟨-, -, -, rfl⟩ := (addU64AtErr_ok_iff _ _ _ _ _ _ _).mp h
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]

theorem subU64At_sp {ptr off d err r : UInt64} {s s' : SvmState}
    (h : subU64At ptr off d err s = .ok r s') : s'.stackSp = s.stackSp := by
  obtain ⟨-, -, -, rfl⟩ := (subU64At_ok_iff _ _ _ _ _ _ _).mp h
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]

/-- If only the leg's non-`lockedMm` fields and the header's non-`totalLockedMm` fields changed,
    `totalLockedMm = Σ lockedMm` transfers. -/
theorem pflMm_of_ctx {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L' : Leg}
    (c : Ctx s s' d m p (legPtrAt p i) D M H L')
    (hHt : H.totalLockedMm = (PortfolioHeader.read s p).totalLockedMm)
    (hL : L'.lockedMm = (Leg.read s (legPtrAt p i)).lockedMm) :
    PflMmExactRead s p → PflMmExactRead s' p := by
  intro hx
  have hs := legSum_upd Leg.lockedMm pf hi c
  rw [c.rl] at hs
  unfold PflMmExactRead legSumRead sumLockedMm at *
  rw [c.rh, hHt]
  have := hL
  simp only [this] at hs
  omega

/-- The tail of `creditLegRaw`: `add_rawBasis` followed by `syncLegMargins`. -/
theorem addRawSync_inv {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64} (hi : slot.toNat < 8)
    (rawAdd cur : UInt64) (s s' : SvmState) (hSp : StackRoom s 40)
    (h : (do let _ ← Leg.add_rawBasis (legPtrAt p slot) rawAdd
             syncLegMargins m p slot cur) s = .ok () s') :
    (PflMmExactRead s p → PflMmExactRead s' p) ∧ Dex.read s' d = Dex.read s d ∧
    Market.read s' m = Market.read s m ∧ MemStackOr s s' (PflFoot d m p) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p slot) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p)
      (Leg.read s (legPtrAt p slot)) := Ctx.init
  obtain ⟨v, s1, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨r, rv, rn, ro, w⟩ := Leg.read_after_add_rawBasis _ _ _ _ _ f.vl hk
  rw [c.rl] at r rv rn ro
  have c := c.wL f (by decide) (by decide) r w
  have hsp : s1.stackSp = s.stackSp := addU64AtErr_sp hk
  have hR : StackRoom s1 40 := ⟨by have := hSp.1; rw [hsp]; exact this, by have := hSp.2; rw [hsp]; exact this⟩
  obtain ⟨hMm, hD, hM, -, hW⟩ := syncLegMargins_preserves_lockedMm pf hi cur s1 s' hR h
  refine ⟨fun hx => hMm (pflMm_of_ctx pf hi c rfl ?_ hx), ?_, ?_, ?_⟩
  · rfl
  · rw [hD, c.rd]
  · rw [hM, c.rm]
  · exact MemStackOr.trans_same (MemStackOr.weaken (fun x hx => wall_pflFoot pf hi hx) c.w) hW


set_option hygiene false in
/-- Leg `u8` setter step that names the new state and its stack-pointer equation. -/
macro "stL8 " t:term " as " sn:ident " from " sp0:ident " sp " spn:ident : tactic =>
  `(tactic| (obtain ⟨_, $sn, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
             obtain ⟨r, w⟩ := $t
             rw [c.rl] at r
             have c := c.wL f (by decide) (by decide) r w
             have $spn : SvmState.stackSp $sn = SvmState.stackSp $sp0 := storeU8_sp hk))

set_option hygiene false in
/-- Leg `u64` setter step that names the new state and its stack-pointer equation. -/
macro "stL " t:term " as " sn:ident " from " sp0:ident " sp " spn:ident : tactic =>
  `(tactic| (obtain ⟨_, $sn, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
             obtain ⟨r, w⟩ := $t
             rw [c.rl] at r
             have c := c.wL f (by decide) (by decide) r w
             have $spn : SvmState.stackSp $sn = SvmState.stackSp $sp0 := storeU64_sp hk))

set_option hygiene false in
/-- Market checked-`add_` step that names the new state and its stack-pointer equation. -/
macro "aM " t:term " as " sn:ident " from " sp0:ident " sp " spn:ident : tactic =>
  `(tactic| (obtain ⟨_, $sn, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
             obtain ⟨r, rv, rn, ro, w⟩ := $t
             rw [c.rm] at r rv rn ro
             have c := c.wM f (by decide) (by decide) r w
             have $spn : SvmState.stackSp $sn = SvmState.stackSp $sp0 := addU64AtErr_sp hk))

set_option hygiene false in
/-- Market checked-`sub_` step that names the new state and its stack-pointer equation. -/
macro "sM " t:term " as " sn:ident " from " sp0:ident " sp " spn:ident : tactic =>
  `(tactic| (obtain ⟨_, $sn, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
             obtain ⟨r, rv, rn, ro, w⟩ := $t
             rw [c.rm] at r rv rn ro
             have c := c.wM f (by decide) (by decide) r w
             have $spn : SvmState.stackSp $sn = SvmState.stackSp $sp0 := subU64At_sp hk))

/-- Shared conclusion shape of portfolio-side kernels. Only `Market.activeLegs` may change. -/
def PflKernelInv (d m p : Ptr) (s s' : SvmState) : Prop :=
  (PflMmExactRead s p → PflMmExactRead s' p) ∧ Dex.read s' d = Dex.read s d ∧
  (∃ a, Market.read s' m = { Market.read s m with activeLegs := a }) ∧ MemStackOr s s' (PflFoot d m p)

theorem PflKernelInv.refl (d m p : Ptr) (s : SvmState) : PflKernelInv d m p s s :=
  ⟨id, rfl, ⟨_, rfl⟩, MemStackOr.refl _ _⟩

theorem PflKernelInv.trans {d m p : Ptr} {s1 s2 s3 : SvmState}
    (h1 : PflKernelInv d m p s1 s2) (h2 : PflKernelInv d m p s2 s3) : PflKernelInv d m p s1 s3 := by
  obtain ⟨a1, d1, ⟨x1, m1⟩, w1⟩ := h1
  obtain ⟨a2, d2, ⟨x2, m2⟩, w2⟩ := h2
  exact ⟨fun h => a2 (a1 h), by rw [d2, d1], ⟨x2, by rw [m2, m1]⟩, MemStackOr.trans_same w1 w2⟩

/-- Market invariants that do not mention `activeLegs` survive an `activeLegs` rewrite. -/
theorem mkt_activeLegs_inv (M : Market) (a : UInt64) :
    (MktGlobalInv M → MktGlobalInv { M with activeLegs := a }) ∧
    mktFrozenFields { M with activeLegs := a } = mktFrozenFields M :=
  ⟨fun h => h, rfl⟩

theorem PflKernelInv.mkt {d m p : Ptr} {s s' : SvmState} (h : PflKernelInv d m p s s') :
    (MktGlobalInv (Market.read s m) → MktGlobalInv (Market.read s' m)) ∧
    mktFrozenFields (Market.read s' m) = mktFrozenFields (Market.read s m) := by
  obtain ⟨-, -, ⟨a, ha⟩, -⟩ := h
  rw [ha]; exact mkt_activeLegs_inv _ _

theorem PflKernelInv.dex {d m p : Ptr} {s s' : SvmState} (h : PflKernelInv d m p s s') :
    DexBucketsConserved (Dex.read s d) → DexBucketsConserved (Dex.read s' d) := by
  rw [h.2.1]; exact id

/-- **Item 4a.** `creditLegRaw` preserves `PflMmExact`, `MktGlobalInv`, `DexBucketsConserved` and
    `mktFrozenFields`; only `Market.activeLegs` and the portfolio account change. -/
theorem creditLegRaw_preserves_inv {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64}
    (hi : slot.toNat < 8) {targetSide : UInt8} {rawAdd cur : UInt64} (s s' : SvmState)
    (hSp : StackRoom s 40) (h : creditLegRaw m p slot targetSide rawAdd cur s = .ok () s') :
    PflKernelInv d m p s s' := by
  have f := pf.leg hi
  unfold creditLegRaw at h
  obtain ⟨cs, s1, hk, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨hv, hs1⟩ := (Leg.get_side_ok_iff _ _ _ _).mp hk
  subst s1
  split at h2
  · have c : Ctx s s d m p (legPtrAt p slot) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p)
        (Leg.read s (legPtrAt p slot)) := Ctx.init
    have h := h2
    stL8 (Leg.read_after_set_side _ _ _ _ f.vl hk) as s2 from s sp sp2
    obtain ⟨kv, s3, hk3, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨-, hs3⟩ := (loadU64_ok_iff _ _ _ _ _).mp hk3
    subst s3
    stL (Leg.read_after_set_entryK _ _ _ _ f.vl hk) as s4 from s2 sp sp4
    aM (Market.read_after_add_activeLegs _ _ _ _ _ f.vm hk) as s5 from s4 sp sp5
    have hR : StackRoom s5 40 := by
      obtain ⟨hr1, hr2⟩ := hSp
      exact ⟨by rw [sp5, sp4, sp2]; exact hr1, by rw [sp5, sp4, sp2]; exact hr2⟩
    obtain ⟨hMm, hD, hM, hW⟩ := addRawSync_inv pf hi rawAdd cur s5 s' hR h
    refine ⟨fun hx => hMm (pflMm_of_ctx pf hi c rfl rfl hx), ?_, ⟨(Market.read s m).activeLegs + 1, ?_⟩, ?_⟩
    · rw [hD, c.rd]
    · rw [hM, c.rm]
    · exact MemStackOr.trans_same (MemStackOr.weaken (fun x hx => wall_pflFoot pf hi hx) c.w) hW
  · obtain ⟨hMm, hD, hM, hW⟩ := addRawSync_inv pf hi rawAdd cur s s' hSp h2
    exact ⟨hMm, hD, ⟨_, by rw [hM]⟩, hW⟩


/-- **Item 4b.** `debitLegRaw` preserves `PflMmExact`, `MktGlobalInv`, `DexBucketsConserved` and
    `mktFrozenFields`; only `Market.activeLegs` and the portfolio account change. -/
theorem debitLegRaw_preserves_inv {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64}
    (hi : slot.toNat < 8) {rawSub cur : UInt64} (s s' : SvmState)
    (hSp : StackRoom s 40) (h : debitLegRaw m p slot rawSub cur s = .ok () s') :
    PflKernelInv d m p s s' := by
  have f := pf.leg hi
  unfold debitLegRaw at h
  obtain ⟨rb, s1, hk, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨hv, hs1⟩ := (Leg.get_rawBasis_ok_iff _ _ _ _).mp hk
  subst s1
  have c : Ctx s s d m p (legPtrAt p slot) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p)
      (Leg.read s (legPtrAt p slot)) := Ctx.init
  have h := h2
  stL (Leg.read_after_set_rawBasis _ _ _ _ f.vl hk) as s2 from s sp sp2
  have hPfl : PflMmExactRead s p → PflMmExactRead s2 p := pflMm_of_ctx pf hi c rfl rfl
  have hR2 : StackRoom s2 40 := by
    obtain ⟨hr1, hr2⟩ := hSp
    exact ⟨by rw [sp2]; exact hr1, by rw [sp2]; exact hr2⟩
  split at h
  · obtain ⟨_, s3, hk3, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨r, w⟩ := Leg.read_after_set_side _ _ _ _ f.vl hk3
    rw [c.rl] at r
    have c := c.wL f (by decide) (by decide) r w
    have sp3 : SvmState.stackSp s3 = SvmState.stackSp s2 := storeU8_sp hk3
    obtain ⟨_, s4, hk4, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨r, rv, rn, ro, w⟩ := Market.read_after_sub_activeLegs _ _ _ _ _ _ f.vm hk4
    rw [c.rm] at r rv rn ro
    have c := c.wM f (by decide) (by decide) r w
    have sp4 : SvmState.stackSp s4 = SvmState.stackSp s3 := subU64At_sp hk4
    have hR : StackRoom s4 40 := by
      obtain ⟨hr1, hr2⟩ := hR2
      exact ⟨by rw [sp4, sp3]; exact hr1, by rw [sp4, sp3]; exact hr2⟩
    obtain ⟨hMm, hD, hM, -, hW⟩ := syncLegMargins_preserves_lockedMm pf hi cur s4 s' hR h
    refine ⟨fun hx => hMm (pflMm_of_ctx pf hi c rfl rfl hx), ?_, ⟨(Market.read s m).activeLegs - 1, ?_⟩, ?_⟩
    · rw [hD, c.rd]
    · rw [hM, c.rm]
    · exact MemStackOr.trans_same (MemStackOr.weaken (fun x hx => wall_pflFoot pf hi hx) c.w) hW
  · obtain ⟨hMm, hD, hM, -, hW⟩ := syncLegMargins_preserves_lockedMm pf hi cur s2 s' hR2 h
    refine ⟨fun hx => hMm (hPfl hx), ?_, ⟨(Market.read s m).activeLegs, ?_⟩, ?_⟩
    · rw [hD, c.rd]
    · rw [hM, c.rm]
    · exact MemStackOr.trans_same (MemStackOr.weaken (fun x hx => wall_pflFoot pf hi hx) c.w) hW


/-! ## 5. Stack budget of `syncLegMargins` -/

set_option hygiene false in
/-- Peel a bind whose head is a typed getter (state unchanged). -/
macro "pgetW" : tactic =>
  `(tactic| (obtain ⟨_, _, hk, hn⟩ := (bind_ok_iff _ _ _ _ _).mp h
             clear h
             have h := hn
             clear hn
             obtain ⟨_, hst⟩ := (loadU64_ok_iff _ _ _ _ _).mp hk
             subst hst))
set_option hygiene false in
macro "pgetB" : tactic =>
  `(tactic| (obtain ⟨_, _, hk, hn⟩ := (bind_ok_iff _ _ _ _ _).mp h
             clear h
             have h := hn
             clear hn
             obtain ⟨_, hst⟩ := (loadU8_ok_iff _ _ _ _ _).mp hk
             subst hst))
set_option hygiene false in
macro "pchkAdd" : tactic =>
  `(tactic| (obtain ⟨_, _, hk, hn⟩ := (bind_ok_iff _ _ _ _ _).mp h
             clear h
             have h := hn
             clear hn
             obtain ⟨-, -, -, rfl⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hk))
set_option hygiene false in
macro "pputW" : tactic =>
  `(tactic| (obtain ⟨_, _, hk, hn⟩ := (bind_ok_iff _ _ _ _ _).mp h
             clear h
             have h := hn
             clear hn
             have hsp_ := storeU64_sp hk))
set_option hygiene false in
macro "pputB" : tactic =>
  `(tactic| (obtain ⟨_, _, hk, hn⟩ := (bind_ok_iff _ _ _ _ _).mp h
             clear h
             have h := hn
             clear hn
             have hsp_ := storeU8_sp hk))
set_option hygiene false in
macro "paddW" : tactic =>
  `(tactic| (obtain ⟨_, _, hk, hn⟩ := (bind_ok_iff _ _ _ _ _).mp h
             clear h
             have h := hn
             clear hn
             have hsp_ := addU64AtErr_sp hk))
set_option hygiene false in
macro "psubW" : tactic =>
  `(tactic| (obtain ⟨_, _, hk, hn⟩ := (bind_ok_iff _ _ _ _ _).mp h
             clear h
             have h := hn
             clear hn
             have hsp_ := subU64At_sp hk))

/-- `syncLegMargins` lowers the stack pointer by at most `40` bytes (callee calls: `8 + 16 + 16`;
    every other step is a load/store). Needed to chain two `syncLegMargins` calls. -/
theorem syncLegMargins_stack {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (curSlot : UInt64) (s s' : SvmState) (hSp : StackRoom s 40)
    (h : syncLegMargins m p slotIdx curSlot s = .ok () s') : StackStep s s' 40 := by
  have f := pf.leg hi
  unfold syncLegMargins at h
  try dsimp only at h
  pgetW
  pgetW
  pgetB
  pgetW
  pgetW
  pgetW
  obtain ⟨eff, s5, hk5, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs : StepOK _ s5 8 := (activeEffQty_spec (hSp.mono (by omega)) hk5).2
  pgetW
  pgetW
  pgetW
  obtain ⟨_, _, hk6, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hR : StackRoom _ 32 := StackStep.room_after (need := 32) (k := 8) (hSp.mono (by omega)) hs.1
  obtain ⟨-, hs1⟩ := computeMarginWithAdlFloor_spec (hR.mono (by omega)) hk6
  pgetW
  obtain ⟨_, _, hk7, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hR2 : StackRoom _ 16 := StackStep.room_after (need := 16) (k := 16) hR hs1.1
  obtain ⟨-, hs2⟩ := computeMarginWithAdlFloor_spec hR2 hk7
  have hSt := (hs.1.trans hs1.1).trans hs2.1
  pgetW
  pgetW
  pchkAdd
  pchkAdd
  pputW
  pputW
  pputW
  pputW
  pputW
  pputB
  pgetW
  pputB
  pgetW
  generalize (if (_ != SIDE_FLAT && decide ((_ : UInt64) > 0) && decide ((_ : UInt64) < _)) = true then (_ : UInt64) else _) = newMm at h
  split at h
  · pputW
    psubW
    paddW
    obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact StackStep.of_sp hSt (by simp only [*])
  · split at h
    · pgetW
      generalize (if newMm - (_ : UInt64) < (_ : UInt64) then newMm - _ else _) = topUp at h
      split at h
      · pputW
        paddW
        have hsp_ := storeU64_sp h
        exact StackStep.of_sp hSt (by simp only [*])
      · obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
        exact StackStep.of_sp hSt (by simp only [*])
    · obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      exact StackStep.of_sp hSt (by simp only [*])


theorem StackStep.of_eq {a s b : SvmState} {k : Nat} (e : a.stackSp = s.stackSp) (h : StackStep a b k) :
    StackStep s b k := by
  unfold StackStep at *; rw [← e]; exact h

/-- `debitLegRaw` lowers the stack pointer by at most `40` bytes. -/
theorem debitLegRaw_stack {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64}
    (hi : slot.toNat < 8) {rawSub cur : UInt64} (s s' : SvmState)
    (hSp : StackRoom s 40) (h : debitLegRaw m p slot rawSub cur s = .ok () s') : StackStep s s' 40 := by
  unfold debitLegRaw at h
  obtain ⟨rb, s1, hk, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨-, hs1⟩ := (Leg.get_rawBasis_ok_iff _ _ _ _).mp hk
  subst s1
  obtain ⟨_, s2, hk2, h3⟩ := (bind_ok_iff _ _ _ _ _).mp h2
  have sp2 : SvmState.stackSp s2 = SvmState.stackSp s := storeU64_sp hk2
  have hR2 : StackRoom s2 40 := by
    obtain ⟨hr1, hr2⟩ := hSp
    exact ⟨by rw [sp2]; exact hr1, by rw [sp2]; exact hr2⟩
  split at h3
  · obtain ⟨_, s3, hk3, h4⟩ := (bind_ok_iff _ _ _ _ _).mp h3
    have sp3 : SvmState.stackSp s3 = SvmState.stackSp s2 := storeU8_sp hk3
    obtain ⟨_, s4, hk4, h5⟩ := (bind_ok_iff _ _ _ _ _).mp h4
    have sp4 : SvmState.stackSp s4 = SvmState.stackSp s3 := subU64At_sp hk4
    have hR : StackRoom s4 40 := by
      obtain ⟨hr1, hr2⟩ := hR2
      exact ⟨by rw [sp4, sp3]; exact hr1, by rw [sp4, sp3]; exact hr2⟩
    exact StackStep.of_eq (by rw [sp4, sp3, sp2]) (syncLegMargins_stack pf hi cur s4 s' hR h5)
  · exact StackStep.of_eq sp2 (syncLegMargins_stack pf hi cur s2 s' hR2 h3)



/-- `creditLegRaw` lowers the stack pointer by at most `40` bytes. -/
theorem creditLegRaw_stack {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64}
    (hi : slot.toNat < 8) {targetSide : UInt8} {rawAdd cur : UInt64} (s s' : SvmState)
    (hSp : StackRoom s 40) (h : creditLegRaw m p slot targetSide rawAdd cur s = .ok () s') :
    StackStep s s' 40 := by
  unfold creditLegRaw at h
  obtain ⟨cs, s1, hk, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨-, hs1⟩ := (Leg.get_side_ok_iff _ _ _ _).mp hk
  subst s1
  have tail : ∀ sa : SvmState, sa.stackSp = s.stackSp →
      (do let _ ← Leg.add_rawBasis (legPtrAt p slot) rawAdd
          syncLegMargins m p slot cur) sa = .ok () s' → StackStep s s' 40 := by
    intro sa hsp ht
    obtain ⟨_, s6, hk6, h6⟩ := (bind_ok_iff _ _ _ _ _).mp ht
    have sp6 : SvmState.stackSp s6 = SvmState.stackSp sa := addU64AtErr_sp hk6
    have hR : StackRoom s6 40 := by
      obtain ⟨hr1, hr2⟩ := hSp
      exact ⟨by rw [sp6, hsp]; exact hr1, by rw [sp6, hsp]; exact hr2⟩
    exact StackStep.of_eq (by rw [sp6, hsp]) (syncLegMargins_stack pf hi cur s6 s' hR h6)
  split at h2
  · obtain ⟨_, s2, hk2, h3⟩ := (bind_ok_iff _ _ _ _ _).mp h2
    have sp2 : SvmState.stackSp s2 = SvmState.stackSp s := storeU8_sp hk2
    obtain ⟨kv, s3, hk3, h4⟩ := (bind_ok_iff _ _ _ _ _).mp h3
    obtain ⟨-, hs3⟩ := (loadU64_ok_iff _ _ _ _ _).mp hk3
    subst s3
    obtain ⟨_, s4, hk4, h5⟩ := (bind_ok_iff _ _ _ _ _).mp h4
    have sp4 : SvmState.stackSp s4 = SvmState.stackSp s2 := storeU64_sp hk4
    obtain ⟨_, s5, hk5, h6⟩ := (bind_ok_iff _ _ _ _ _).mp h5
    have sp5 : SvmState.stackSp s5 = SvmState.stackSp s4 := addU64AtErr_sp hk5
    exact tail s5 (by rw [sp5, sp4, sp2]) h6
  · exact tail s rfl h2

/-! ## 6. `bilateralReduceCore` -/

theorem legCloseCap_step {rawB oi raw r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : legCloseCap rawB oi raw s = .ok r s') : StepOK s s' 8 := by
  unfold legCloseCap at h
  split at h
  · obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h; exact StepOK.refl _ _
  · split at h
    · obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h; exact StepOK.refl _ _
    · exact (mulDiv64_step hSp h).2.2

/-- A write confined to `W` (disjoint from the portfolio account) leaves the header and every
    leg's `lockedMm` -- hence `PflMmExactRead` -- unchanged. -/
theorem pflMm_frame {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState} {W : Ptr → Prop}
    (hW : MemStackOr s s' W) (hD : ∀ x, inSpan p PflOff.size x → ¬ W x) :
    PflMmExactRead s p → PflMmExactRead s' p := by
  have hP : PflOff.size.toNat = 976 := rfl
  have hHdr : PortfolioHeader.read s' p = PortfolioHeader.read s p := by
    refine PortfolioHeader.read_eq_of_memStackOr ⟨pf.vp.1, ?_⟩ hW (fun x hx => hD x ?_)
    · have := pf.vp.2; have : PortfolioHeader.size.toNat = 144 := rfl; omega
    · have := pf.vp.2; unfold inSpan at hx ⊢; have : PortfolioHeader.size.toNat = 144 := rfl; omega
  have hSum : legSum Leg.lockedMm s' p = legSum Leg.lockedMm s p := by
    apply legSum_congr
    intro j hj
    have fj := pf.leg hj
    have hL := legPtrAt_toNat pf hj
    rw [Leg.read_eq_of_memStackOr fj.vl hW (fun x hx => hD x ?_)]
    unfold inSpan at hx ⊢
    have : Leg.size.toNat = 104 := rfl
    omega
  intro hx
  unfold PflMmExactRead legSumRead sumLockedMm at *
  rw [hHdr, hSum]; exact hx

theorem pflFoot_disj {d m p q : Ptr} (pfp : PFrame d m p)
    (hpq : spansDisjoint p PflOff.size q PflOff.size) :
    ∀ x, inSpan p PflOff.size x → ¬ PflFoot d m q x := by
  intro x hx hF
  rcases hF with h | h | h
  · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm pfp.dp) (inFieldSpans_inSpan pfp.vd (by decide) h) hx
  · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm pfp.mp) (inFieldSpans_inSpan pfp.vm (by decide) h) hx
  · exact not_inSpan_of_spansDisjoint hpq h hx


set_option hygiene false in
/-- Market `u64` setter step that names the new state and its stack-pointer equation. -/
macro "stMk " t:term " as " sn:ident " from " sp0:ident " sp " spn:ident : tactic =>
  `(tactic| (obtain ⟨_, $sn, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
             obtain ⟨r, w⟩ := $t
             rw [c.rm] at r
             have c := c.wM f (by decide) (by decide) r w
             have $spn : SvmState.stackSp $sn = SvmState.stackSp $sp0 := storeU64_sp hk))

/-- The market-write + double-debit tail of `bilateralReduceCore`. -/
theorem reduceTail_inv {d m pL pS : Ptr} (pfL : PFrame d m pL) (pfS : PFrame d m pS)
    (hLS : spansDisjoint pL PflOff.size pS PflOff.size) {slotL slotS : UInt64}
    (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8) {oiL' oiS' rL' rS' adlL' adlS' redL redS cur : UInt64}
    (sT s' : SvmState) (hSp : StackRoom sT 80) (hA : adlL' ≤ ADL_ONE ∧ adlS' ≤ ADL_ONE)
    (h : (do Market.set_oiLong m oiL'
             Market.set_oiShort m oiS'
             Market.set_rawBasisLong m rL'
             Market.set_rawBasisShort m rS'
             Market.set_adlLong m adlL'
             Market.set_adlShort m adlS'
             debitLegRaw m pL slotL redL cur
             debitLegRaw m pS slotS redS cur) sT = .ok () s') :
    (PflMmExactRead sT pL → PflMmExactRead s' pL) ∧ (PflMmExactRead sT pS → PflMmExactRead s' pS) ∧
    Dex.read s' d = Dex.read sT d ∧
    (MktGlobalInv (Market.read sT m) → MktGlobalInv (Market.read s' m)) ∧
    mktFrozenFields (Market.read s' m) = mktFrozenFields (Market.read sT m) := by
  have f := pfL.leg hiL
  have c : Ctx sT sT d m pL (legPtrAt pL slotL) (Dex.read sT d) (Market.read sT m) (PortfolioHeader.read sT pL)
      (Leg.read sT (legPtrAt pL slotL)) := Ctx.init
  have h' := h
  clear h
  have h := h'
  clear h'
  stMk (Market.read_after_set_oiLong _ _ _ _ f.vm hk) as s1 from sT sp sp1
  stMk (Market.read_after_set_oiShort _ _ _ _ f.vm hk) as s2 from s1 sp sp2
  stMk (Market.read_after_set_rawBasisLong _ _ _ _ f.vm hk) as s3 from s2 sp sp3
  stMk (Market.read_after_set_rawBasisShort _ _ _ _ f.vm hk) as s4 from s3 sp sp4
  stMk (Market.read_after_set_adlLong _ _ _ _ f.vm hk) as s5 from s4 sp sp5
  stMk (Market.read_after_set_adlShort _ _ _ _ f.vm hk) as s6 from s5 sp sp6
  have hR6 : StackRoom s6 80 := by
    obtain ⟨hr1, hr2⟩ := hSp
    exact ⟨by rw [sp6, sp5, sp4, sp3, sp2, sp1]; exact hr1, by rw [sp6, sp5, sp4, sp3, sp2, sp1]; exact hr2⟩
  obtain ⟨_, s7, hk7, h8⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have d1 := debitLegRaw_preserves_inv pfL hiL s6 s7 (hR6.mono (by omega)) hk7
  have st1 := debitLegRaw_stack pfL hiL s6 s7 (hR6.mono (by omega)) hk7
  have hR7 : StackRoom s7 40 := StackStep.room_after (need := 40) (k := 40) hR6 st1
  have d2 := debitLegRaw_preserves_inv pfS hiS s7 s' hR7 h8
  have hL6 : PflMmExactRead sT pL → PflMmExactRead s6 pL := pflMm_of_ctx pfL hiL c rfl rfl
  have hDS := pflFoot_disj pfS (spansDisjoint_symm hLS)
  have hS6 : PflMmExactRead sT pS → PflMmExactRead s6 pS :=
    pflMm_frame pfS (MemStackOr.weaken (fun x hx => wall_pflFoot pfL hiL hx) c.w) hDS
  refine ⟨fun hx => pflMm_frame pfL d2.2.2.2 (pflFoot_disj pfL hLS) (d1.1 (hL6 hx)),
    fun hx => d2.1 (pflMm_frame pfS d1.2.2.2 hDS (hS6 hx)), ?_, ?_, ?_⟩
  · rw [d2.2.1, d1.2.1, c.rd]
  · intro hI
    have h6 : MktGlobalInv (Market.read s6 m) := by
      rw [c.rm]
      obtain ⟨-, -, h3, h4, h5, h6⟩ := hI
      exact ⟨hA.1, hA.2, h3, h4, h5, h6⟩
    exact (d2.mkt).1 ((d1.mkt).1 h6)
  · rw [(d2.mkt).2, (d1.mkt).2, c.rm]; rfl


/-- Conclusion shape of `bilateralReduceCore`: both portfolios' `PflMmExact`, the `Dex`, and the
    market's global invariant / authority keys. -/
def BilatInv (d m pL pS : Ptr) (s s' : SvmState) : Prop :=
  (PflMmExactRead s pL → PflMmExactRead s' pL) ∧ (PflMmExactRead s pS → PflMmExactRead s' pS) ∧
  Dex.read s' d = Dex.read s d ∧
  (MktGlobalInv (Market.read s m) → MktGlobalInv (Market.read s' m)) ∧
  mktFrozenFields (Market.read s' m) = mktFrozenFields (Market.read s m)

/-- Transport `reduceTail_inv` from the pre-tail state `sT` back to the entry state `s`
    (they differ only by an anchored `Ctx` of pure stack / no-op changes). -/
theorem reduceTail_of_ctx {d m pL pS : Ptr} (pfL : PFrame d m pL) (pfS : PFrame d m pS)
    (hLS : spansDisjoint pL PflOff.size pS PflOff.size) {slotL slotS : UInt64}
    (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8) {oiL' oiS' rL' rS' adlL' adlS' redL redS cur : UInt64}
    (s sT s' : SvmState)
    (c : Ctx s sT d m pL (legPtrAt pL slotL) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s pL)
      (Leg.read s (legPtrAt pL slotL)))
    (hSp : StackRoom sT 80) (hA : adlL' ≤ ADL_ONE ∧ adlS' ≤ ADL_ONE)
    (h : (do Market.set_oiLong m oiL'
             Market.set_oiShort m oiS'
             Market.set_rawBasisLong m rL'
             Market.set_rawBasisShort m rS'
             Market.set_adlLong m adlL'
             Market.set_adlShort m adlS'
             debitLegRaw m pL slotL redL cur
             debitLegRaw m pS slotS redS cur) sT = .ok () s') :
    BilatInv d m pL pS s s' := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := reduceTail_inv pfL pfS hLS hiL hiS sT s' hSp hA h
  have hL : PflMmExactRead s pL → PflMmExactRead sT pL := pflMm_of_ctx pfL hiL c rfl rfl
  have hS : PflMmExactRead s pS → PflMmExactRead sT pS :=
    pflMm_frame pfS (MemStackOr.weaken (fun x hx => wall_pflFoot pfL hiL hx) c.w)
      (pflFoot_disj pfS (spansDisjoint_symm hLS))
  refine ⟨fun hx => a1 (hL hx), fun hx => a2 (hS hx), by rw [a3, c.rd], fun hx => a4 (by rw [c.rm]; exact hx),
    by rw [a5, c.rm]⟩

/-- A `legCloseCap` guard (`require (legCloseCap .. > 0)`) is a pure stack step. -/
theorem lcc_guard {d m p lp : Ptr} (f : Frame d m p lp) {s0 sa s' : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 sa d m p lp D M H L) {n : Nat}
    (hR : StackRoom sa (n + 8)) {a b e err : UInt64} {rest : SolanaM Unit}
    (h : (legCloseCap a b e >>= fun x => SolanaM.require (decide (x > 0)) err >>= fun _ => rest) sa
      = .ok () s') :
    ∃ sb, Ctx s0 sb d m p lp D M H L ∧ StackRoom sb n ∧ rest sb = .ok () s' := by
  obtain ⟨x, s1, hk, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hso := legCloseCap_step (hR.mono (by omega)) hk
  obtain ⟨u, s2, hk2, h3⟩ := (bind_ok_iff _ _ _ _ _).mp h2
  obtain ⟨-, hst⟩ := (require_ok_iff _ _ _ _ _).mp hk2
  have hs' := hst.symm
  subst hs'
  exact ⟨s1, c.stackOnly f hso.2.1, StackStep.room_after hR hso.1, h3⟩

theorem bilateralReduceCore_preserves_inv {d m pL pS : Ptr} (pfL : PFrame d m pL) (pfS : PFrame d m pS)
    (hLS : spansDisjoint pL PflOff.size pS PflOff.size) {slotL slotS : UInt64}
    (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8) {qty redL redS cur : UInt64} {req : Bool}
    (s s' : SvmState) (hSp : StackRoom s 112)
    (h : bilateralReduceCore m pL pS slotL slotS qty redL redS cur req s = .ok () s') :
    BilatInv d m pL pS s s' := by
  have f := pfL.leg hiL
  have c : Ctx s s d m pL (legPtrAt pL slotL) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s pL)
      (Leg.read s (legPtrAt pL slotL)) := Ctx.init
  unfold bilateralReduceCore at h
  gtM Market.get_oiLong_ok_iff
  gtM Market.get_oiShort_ok_iff
  gtM Market.get_rawBasisLong_ok_iff
  gtM Market.get_rawBasisShort_ok_iff
  bd
  obtain ⟨-, hst⟩ := (require_ok_iff _ _ _ _ _).mp hk
  have hs' := hst.symm
  subst hs'
  try dsimp only at h
  bd
  obtain ⟨-, hst⟩ := (Leg.get_rawBasis_ok_iff _ _ _ _).mp hk
  have hs' := hst.symm
  subst hs'
  bd
  obtain ⟨-, hst⟩ := (Leg.get_rawBasis_ok_iff _ _ _ _).mp hk
  have hs' := hst.symm
  subst hs'
  bd
  obtain ⟨-, hst⟩ := (require_ok_iff _ _ _ _ _).mp hk
  have hs' := hst.symm
  subst hs'
  try dsimp only at h
  bd
  obtain ⟨-, hst⟩ := (require_ok_iff _ _ _ _ _).mp hk
  have hs' := hst.symm
  subst hs'
  try dsimp only at h
  bd
  obtain ⟨hv1, hle1, hso1⟩ := deriveAdlU64_spec (hSp.mono (by omega)) hk
  have c := c.stackOnly f hso1.2.1
  have hR1 : StackRoom _ 104 := StackStep.room_after (need := 104) (k := 8) hSp hso1.1
  have hA1 : v ≤ ADL_ONE := UInt64.le_iff_toNat_le.mpr (by rw [c_adl_one]; exact hle1)
  bd
  obtain ⟨hv2, hle2, hso2⟩ := deriveAdlU64_spec (hR1.mono (by omega)) hk
  have c := c.stackOnly f hso2.2.1
  have hR2 : StackRoom _ 96 := StackStep.room_after (need := 96) (k := 8) hR1 hso2.1
  have hA2 : v ≤ ADL_ONE := UInt64.le_iff_toNat_le.mpr (by rw [c_adl_one]; exact hle2)
  have hA := And.intro hA1 hA2
  split at h
  · split at h
    · obtain ⟨sb, c, hR, h⟩ := lcc_guard f c (n := 88) hR2 h
      split at h
      · obtain ⟨sb2, c, hR3, h⟩ := lcc_guard f c (n := 80) hR h
        exact reduceTail_of_ctx pfL pfS hLS hiL hiS s _ s' c hR3 hA h
      · exact reduceTail_of_ctx pfL pfS hLS hiL hiS s _ s' c (hR.mono (by omega)) hA h
    · split at h
      · obtain ⟨sb, c, hR, h⟩ := lcc_guard f c (n := 88) hR2 h
        exact reduceTail_of_ctx pfL pfS hLS hiL hiS s _ s' c (hR.mono (by omega)) hA h
      · exact reduceTail_of_ctx pfL pfS hLS hiL hiS s _ s' c (hR2.mono (by omega)) hA h
  · exact reduceTail_of_ctx pfL pfS hLS hiL hiS s _ s' c (hR2.mono (by omega)) hA h


/-! ## 7. Two-portfolio compositions (open / hand-off shapes) -/

theorem BilatInv.of_pair {d m pL pS : Ptr} (pfL : PFrame d m pL) (pfS : PFrame d m pS)
    (hLS : spansDisjoint pL PflOff.size pS PflOff.size) {s s1 s' : SvmState}
    (h1 : PflKernelInv d m pL s s1) (h2 : PflKernelInv d m pS s1 s') : BilatInv d m pL pS s s' := by
  refine ⟨fun hx => pflMm_frame pfL h2.2.2.2 (pflFoot_disj pfL hLS) (h1.1 hx),
    fun hx => h2.1 (pflMm_frame pfS h1.2.2.2 (pflFoot_disj pfS (spansDisjoint_symm hLS)) hx), ?_, ?_, ?_⟩
  · rw [h2.2.1, h1.2.1]
  · exact fun hx => h2.mkt.1 (h1.mkt.1 hx)
  · rw [h2.mkt.2, h1.mkt.2]

/-- **Open shape** (`tradeCore` mode 0): `creditLegRaw` on both counterparties' portfolios. -/
theorem creditCreditPair_preserves_inv {d m pL pS : Ptr} (pfL : PFrame d m pL) (pfS : PFrame d m pS)
    (hLS : spansDisjoint pL PflOff.size pS PflOff.size) {slotL slotS : UInt64}
    (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8) {tL tS : UInt8} {aL aS cur : UInt64}
    (s s' : SvmState) (hSp : StackRoom s 80)
    (h : (do creditLegRaw m pL slotL tL aL cur
             creditLegRaw m pS slotS tS aS cur) s = .ok () s') :
    BilatInv d m pL pS s s' := by
  obtain ⟨_, s1, hk1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have c1 := creditLegRaw_preserves_inv pfL hiL s s1 (hSp.mono (by omega)) hk1
  have st1 := creditLegRaw_stack pfL hiL s s1 (hSp.mono (by omega)) hk1
  exact BilatInv.of_pair pfL pfS hLS c1
    (creditLegRaw_preserves_inv pfS hiS s1 s' (StackStep.room_after (need := 40) (k := 40) hSp st1) h2)

/-- **Hand-off shape** (`tradeCore` modes 2/3): `debitLegRaw` on the seller then `creditLegRaw` on the
    buyer's portfolio. -/
theorem debitCreditPair_preserves_inv {d m pL pS : Ptr} (pfL : PFrame d m pL) (pfS : PFrame d m pS)
    (hLS : spansDisjoint pL PflOff.size pS PflOff.size) {slotL slotS : UInt64}
    (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8) {tS : UInt8} {aL aS cur : UInt64}
    (s s' : SvmState) (hSp : StackRoom s 80)
    (h : (do debitLegRaw m pL slotL aL cur
             creditLegRaw m pS slotS tS aS cur) s = .ok () s') :
    BilatInv d m pL pS s s' := by
  obtain ⟨_, s1, hk1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have c1 := debitLegRaw_preserves_inv pfL hiL s s1 (hSp.mono (by omega)) hk1
  have st1 := debitLegRaw_stack pfL hiL s s1 (hSp.mono (by omega)) hk1
  exact BilatInv.of_pair pfL pfS hLS c1
    (creditLegRaw_preserves_inv pfS hiS s1 s' (StackStep.room_after (need := 40) (k := 40) hSp st1) h2)


/-! ## 8. Bridge to the chain-level `TypedChainComposition.PflMmExact` -/

/-- Memory/`ByteArray` agreement of a portfolio account's `PflOff.size` bytes at `p`. -/
def DataAgrees (s : SvmState) (p : Ptr) (a : ChainAcct) : Prop :=
  ∀ off : Nat, off < PflOff.size.toNat → byteArrayRead a.data off = s.mem (p + UInt64.ofNat off)

theorem portfolio_frame {p : Ptr} (hv : SpanValid p PflOff.size) : portfolioLayout.frame p :=
  portfolioLayout.frame_of_spanValid (by rw [portfolioLayout_totalSize]; exact hv)

theorem chain_leg_eq_read {s : SvmState} {p : Ptr} (hv : SpanValid p PflOff.size) {a : ChainAcct}
    (hMem : DataAgrees s p a) {j : Nat} (hj : j < 8) :
    TypedChainComposition.legOf a j = Leg.read s (legPtrAt p (UInt64.ofNat j)) := by
  have hf := portfolio_frame hv
  have hcount : portfolioLayout.count.toNat = 8 := rfl
  have hjU : (UInt64.ofNat j).toNat = j := ofNat_toNat' hj
  have hvJ := portfolioLayout.slot_spanValid hf (idx := UInt64.ofNat j) (by rw [hjU, hcount]; exact hj)
  have hStep : (j + 1) * portfolioLayout.stride.toNat ≤ portfolioLayout.count.toNat * portfolioLayout.stride.toNat :=
    Nat.mul_le_mul_right _ (by omega)
  have hP := hf.slotPtr_toNat (idx := UInt64.ofNat j) (by rw [hjU, hcount]; exact hj)
  have hSt : portfolioLayout.stride.toNat = 104 := rfl
  have hHd : portfolioLayout.hdr.size.toNat = 144 := rfl
  have hEs : portfolioLayout.elem.size.toNat = 104 := rfl
  have hTot : PflOff.size.toNat = 976 := rfl
  have hOff : portfolioLayout.slotOffNat j = 144 + j * 104 := by
    unfold TypedStructArray.slotOffNat; rw [hHd, hSt]
  have hSlotNat : (portfolioLayout.slotPtr p (UInt64.ofNat j)).toNat = p.toNat + (144 + j * 104) := by
    have := hf.slotPtr_toNat (idx := UInt64.ofNat j) (by rw [hjU, hcount]; exact hj)
    unfold TypedStructArray.slotPtr; rw [this, hjU, hHd, hSt]; omega
  have hLegEq : legPtrAt p (UInt64.ofNat j) = portfolioLayout.slotPtr p (UInt64.ofNat j) := rfl
  rw [hLegEq]
  unfold TypedChainComposition.legOf TypedStructArray.readSlotBytes
  apply portfolioLayout.elem.readBytes_eq hvJ
  intro k hk
  rw [byteArrayRead_sliceBytes a.data (portfolioLayout.slotOffNat j) portfolioLayout.elem.size.toNat k hk,
    hMem _ (by rw [hTot]; rw [hOff]; omega)]
  congr 1
  apply UInt64.toNat_inj.mp
  have h1 := u64_add_ofNat_toNat_noWrap (a := p) (k := portfolioLayout.slotOffNat j + k)
    (by have := hv.2; rw [hOff]; omega)
  have h2 := u64_add_ofNat_toNat_noWrap (a := portfolioLayout.slotPtr p (UInt64.ofNat j)) (k := k)
    (by have := hvJ.2; omega)
  rw [h1, h2, hSlotNat, hOff]; omega


theorem chain_hdr_eq_read {s : SvmState} {p : Ptr} (hv : SpanValid p PflOff.size) {a : ChainAcct}
    (hMem : DataAgrees s p a) : TypedChainComposition.pflOf a = PortfolioHeader.read s p := by
  have hf := portfolio_frame hv
  have hHd : portfolioLayout.hdr.size.toNat = 144 := rfl
  have hTot : PflOff.size.toNat = 976 := rfl
  exact portfolioLayout.hdr.readBytes_eq hf.hdr_spanValid (fun k hk => hMem k (by rw [hTot]; omega))

/-- **Item 6.** When inactive legs have zero `lockedMm` (`InactiveLegsClean s p`), the `SvmState`
    leg sum `Σ lockedMm` read at `p` equals the chain-level active-gated
    `TypedChainComposition.legSum Leg.lockedMm` of any account whose data agrees with memory at `p`. -/
theorem legSumRead_eq_chainLegSum {s : SvmState} {p : Ptr} (hv : SpanValid p PflOff.size) {a : ChainAcct}
    (hMem : DataAgrees s p a) (hClean : InactiveLegsClean s p) :
    TypedChainComposition.legSum Leg.lockedMm a = legSumRead s p := by
  unfold TypedChainComposition.legSum legSumRead Specs.sumLockedMm Specs.legSum
  have key : ∀ j ∈ List.range 8,
      (if (TypedChainComposition.legOf a j).active = 0 then 0
       else (Leg.lockedMm (TypedChainComposition.legOf a j)).toNat) =
      (Leg.lockedMm (Leg.read s (legPtrAt p (UInt64.ofNat j)))).toNat := fun j hj => by
    have hjLt : j < 8 := List.mem_range.mp hj
    rw [chain_leg_eq_read hv hMem hjLt]
    by_cases ha : (Leg.read s (legPtrAt p (UInt64.ofNat j))).active = 0
    · rw [ite_eq_left ha]
      have hz := hClean (UInt64.ofNat j) (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hjLt) ha
      rw [hz]; rfl
    · rw [ite_eq_right ha]
  exact congrArg List.sum (List.map_congr_left key)

/-- Chain-level `PflMmExact` of an account agreeing with memory at `p` is exactly `PflMmExactRead`
    whenever `InactiveLegsClean s p`. -/
theorem pflMmExact_iff_read {s : SvmState} {p : Ptr} (hv : SpanValid p PflOff.size) {a : ChainAcct}
    (hMem : DataAgrees s p a) (hClean : InactiveLegsClean s p) :
    TypedChainComposition.PflMmExact a ↔ PflMmExactRead s p := by
  unfold TypedChainComposition.PflMmExact PflMmExactRead
  rw [legSumRead_eq_chainLegSum hv hMem hClean, chain_hdr_eq_read hv hMem]

/-- `readChainAcctFromSlot` agrees with memory at the account's data pointer. -/
theorem dataAgrees_readChainAcctFromSlot (sPost : SvmState) (key : Pubkey) (q : Ptr) (exec : Bool)
    (hlen : PflOff.size.toNat ≤ (sPost.readU64 (q + ABI.accDataLenOffset)).toNat) :
    DataAgrees sPost (AccountView.dataPtr q) (readChainAcctFromSlot sPost key q exec) := by
  intro off hoff
  unfold readChainAcctFromSlot
  exact byteArrayRead_readByteArray sPost _ _ off (by omega)

/-- **Item 6 (slot form).** For a committed account read from `sPost`, the `SvmState` leg sum equals the
    chain-level `legSum`, so `legSumRead sPost p = Σ lockedMm` transports to
    `TypedChainComposition.PflMmExact (readChainAcctFromSlot sPost key q exec)`. -/
theorem legSumRead_eq_chainLegSum_slot (sPost : SvmState) (key : Pubkey) (q : Ptr) (exec : Bool)
    (hv : SpanValid (AccountView.dataPtr q) PflOff.size)
    (hlen : PflOff.size.toNat ≤ (sPost.readU64 (q + ABI.accDataLenOffset)).toNat)
    (hClean : InactiveLegsClean sPost (AccountView.dataPtr q)) :
    TypedChainComposition.legSum Leg.lockedMm (readChainAcctFromSlot sPost key q exec) =
      legSumRead sPost (AccountView.dataPtr q) ∧
    (TypedChainComposition.PflMmExact (readChainAcctFromSlot sPost key q exec) ↔
      PflMmExactRead sPost (AccountView.dataPtr q)) :=
  ⟨legSumRead_eq_chainLegSum hv (dataAgrees_readChainAcctFromSlot sPost key q exec hlen) hClean,
   pflMmExact_iff_read hv (dataAgrees_readChainAcctFromSlot sPost key q exec hlen) hClean⟩

/-- With the default (no-CPI) handler, `serializeTxWithCpi` is `serializeTx`. -/
theorem noCpi_serializeTxWithCpi_eq_serializeTx (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) :
    serializeTxWithCpi c metas signers ix progId defaultCpiHandler = serializeTx c metas signers ix progId :=
  serializeTxWithCpi_default c metas signers ix progId

end Percolator.Verify.TypedKernelInvPfl
