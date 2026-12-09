/-
  Percolator.Verify.TypedLiqId

  Unconditional identity / frame / guarded-sum (`GSum`) lemmas for the pieces of `Op 12 handleLiquidate`, built on
  `TypedTradeWire1` (`DMId`, `IdK`, `GSum`, `gsum_of_delta`, `settleAndRefreshLeg_wire_act`) and
  `TypedLiqPhases` / `TypedLiqMode1` (`liqFeeBlock`, `liqTail`, `mode0Phase`, `TakerGuards`).  No `LiqInv`, no
  `InactiveLegsClean`, no `PflMmExactRead`, zero legacy imports.

  1. `creditLegRaw_id/_frame/_gsum`, `debitLegRaw_id/_frame/_gsum` (kernel `IdK` instance `Q1` + `Ctx` peel).
  2. `findOrAllocLegSlot_id/_frame/_gsum` (+ `findLegLoop_active`; the allocated slot is inactive hence contributes `0`
     to the guarded sum, which is what removes `InactiveLegsClean`).
  3. Fee block: `liqFeeBlock_id_frame_gsum` (one statement) and the projections `liqFeeBlock_id/_frame/_gsum`
     (via `FeeStep`: either `liqFee = 0`, or the pre-CPI stores reach `sD` with the property and the rest is exactly the
     vault-signed SPL transfer).  `Dex` after = `feeDex` (`quoteMint`, `vaultPda`, `magic` untouched, `totalCapital`
     and `vaultBalance` drop by `liqFee`), `Market` unchanged, writes in `PflFoot d m p` only.
  4. Mode 0: `mode0_id_frame_gsum` (`Q2`/`Q3 false` instances for `closeSingleLegSide` / `adlActive`): `Dex` byte-for-byte
     unchanged, writes in `{dex, mkt, victim}`.
  5. Mode 1: `mode1Rest_id`, `mode1_id_frame_gsum` (`Mode1Out`: `U2` = `DMId` of victim and taker, `vaultBalance`,
     two-portfolio footprint; `K2` = `MktGlobalInv`/`DexBucketsConserved`/keys/`quoteMint`/`vaultPda`),
     `liqTail_id_frame_gsum` (both modes), and item 6 `liqMode1_keeps_noClean`.

  Premises that remain, named (all are hypotheses of the statements, none are assumed):
  * `TakerFrameU` (= `TypedLiqMode1.TakerFrame` minus `mm` / `clean`): taker `PFrame`, disjointness from the victim
    and the market key; supplied via `hTk` from `TakerGuards` exactly as in `liq_mode1_phase_preserves`.
  * victim leg active at entry is *not* a premise of the `_id` / `_frame` parts: it only guards the victim `GSum`
    conjunct (`active ≠ 0 → GSum s p → GSum s' p`), because `syncLegMargins` rebalances the leg's `lockedMm`, which the
    guarded sum only tracks for an active leg.  In `handleLiquidate` the slot comes from `findLegLoop` + `< MAX_LEGS`
    (`findLegLoop_active` here) followed by `settleAndRefreshLeg` (active kept: `settleAndRefreshLeg_id`), so it is
    dischargeable up to the fee CPI (`liqFeeBlock_*` export the `active` flag kept).
  * stack budgets (`StackRoom sFee (56 + 40 + 192 + 40)`, resp. `64 + 40` for mode 0).
  * `MktGlobalInv` / `DexBucketsConserved` at entry only for the *conditional* conjuncts (`K2`, taker `GSum` across
    `settleAndRefreshLeg_wire_act`); `DMId`, the `vaultBalance` equality and every footprint are unconditional.
-/
import Percolator.Verify.TypedTradeWire1
import Percolator.Verify.TypedLiqPhases
import Percolator.Verify.TypedLiqMode1

namespace Percolator.Verify.TypedLiqId

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedKernelInvPfl Percolator.Verify.TypedLiqPhases
open Percolator.Verify.TypedChainComposition (MktGlobalInv mktFrozenFields DexBucketsConserved)
open Percolator.Verify.TypedLiqMode1
open Percolator.Core.Kernels.Specs.InvMkt

theorem credit_idk {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (side : UInt8)
    (rawAdd cur : UInt64) :
    IdK (Q1 d m p (legPtrAt p i)) 40 (creditLegRaw m p i side rawAdd cur) := by
  have f := pf.leg hi
  have c := cl1 f
  apply IdK.mono
  · unfold creditLegRaw; ikunf
    apply IdK.bind' c
    · exact IdK.of_pure c (PureM.loadU8 _ _)
    · refine fun curSide => ?_
      apply IdK.ite'
      · ik1
      · ik1
  · omega

theorem debit_idk {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (rawSub cur : UInt64) :
    IdK (Q1 d m p (legPtrAt p i)) 40 (debitLegRaw m p i rawSub cur) := by
  have f := pf.leg hi
  have c := cl1 f
  apply IdK.mono
  · unfold debitLegRaw; ikunf; ik1
  · omega


/-! ### Guarded-sum transfer helpers -/

theorem gsum_of_ctx_same {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s s' : SvmState} {D' : Dex} {M' : Market} {H' : PortfolioHeader} {L' : Leg}
    (c : Ctx s s' d m p (legPtrAt p i) D' M' H' L')
    (hA : (Leg.read s (legPtrAt p i)).active ≠ 0)
    (hH : H'.totalLockedMm = (PortfolioHeader.read s p).totalLockedMm)
    (hA' : L'.active = (Leg.read s (legPtrAt p i)).active)
    (hL : L'.lockedMm = (Leg.read s (legPtrAt p i)).lockedMm) : GSum s p → GSum s' p :=
  gsum_of_delta pf hi c rfl rfl hA hA' (fun _ => by rw [hH, hL])

theorem addRawSync_gsum {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64} (hi : slot.toNat < 8)
    (rawAdd cur : UInt64) (s s' : SvmState) (hSp : StackRoom s 40)
    (hA : (Leg.read s (legPtrAt p slot)).active ≠ 0)
    (h : (do let _ ← Leg.add_rawBasis (legPtrAt p slot) rawAdd
             syncLegMargins m p slot cur) s = .ok () s') :
    GSum s p → GSum s' p := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p slot) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p)
      (Leg.read s (legPtrAt p slot)) := Ctx.init
  obtain ⟨v, s1, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨r, rv, rn, ro, w⟩ := Leg.read_after_add_rawBasis _ _ _ _ _ f.vl hk
  rw [c.rl] at r rv rn ro
  have c := c.wL f (by decide) (by decide) r w
  have hsp : s1.stackSp = s.stackSp := addU64AtErr_sp hk
  have hR : StackRoom s1 40 := ⟨by have := hSp.1; rw [hsp]; exact this, by have := hSp.2; rw [hsp]; exact this⟩
  obtain ⟨_, _, -, -, c', hLF, -, -, -⟩ := syncLegMargins_spec pf hi cur s1 s' c.rd c.rm c.rh c.rl hR h
  exact gsum_of_delta pf hi (c.trans c') rfl rfl hA rfl (fun _ => hLF.2)


theorem creditLegRaw_gsum {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64}
    (hi : slot.toNat < 8) {targetSide : UInt8} {rawAdd cur : UInt64} (s s' : SvmState)
    (hSp : StackRoom s 40) (hA : (Leg.read s (legPtrAt p slot)).active ≠ 0)
    (h : creditLegRaw m p slot targetSide rawAdd cur s = .ok () s') :
    GSum s p → GSum s' p := by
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
    have g5 : GSum s p → GSum s5 p := gsum_of_ctx_same pf hi c hA rfl rfl rfl
    exact fun hg => addRawSync_gsum pf hi rawAdd cur s5 s' hR (by rw [c.rl]; exact hA) h (g5 hg)
  · exact addRawSync_gsum pf hi rawAdd cur s s' hSp hA h2

theorem debitLegRaw_gsum {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64}
    (hi : slot.toNat < 8) {rawSub cur : UInt64} (s s' : SvmState)
    (hSp : StackRoom s 40) (hA : (Leg.read s (legPtrAt p slot)).active ≠ 0)
    (h : debitLegRaw m p slot rawSub cur s = .ok () s') :
    GSum s p → GSum s' p := by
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
  have hR2 : StackRoom s2 40 := by
    obtain ⟨hr1, hr2⟩ := hSp
    exact ⟨by rw [sp2]; exact hr1, by rw [sp2]; exact hr2⟩
  have g2 : GSum s p → GSum s2 p := gsum_of_ctx_same pf hi c hA rfl rfl rfl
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
    have g4 : GSum s p → GSum s4 p := gsum_of_ctx_same pf hi c hA rfl rfl rfl
    have hA4 : (Leg.read s4 (legPtrAt p slot)).active ≠ 0 := by rw [c.rl]; exact hA
    exact fun hg => (syncLegMargins_gsum pf hi cur hR hA4 h).2.1 (g4 hg)
  · have hA2 : (Leg.read s2 (legPtrAt p slot)).active ≠ 0 := by rw [c.rl]; exact hA
    exact fun hg => (syncLegMargins_gsum pf hi cur hR2 hA2 h).2.1 (g2 hg)


/-! ### `findOrAllocLegSlot` -/

/-- A slot returned by `findLegLoop` (below `MAX_LEGS`) is active. -/
theorem findLegLoop_active (p mid : UInt64) : ∀ (n : Nat) (idx r : UInt64) (s s' : SvmState),
    (MAX_LEGS - idx).toNat = n → findLegLoop p mid idx s = .ok r s' →
    r.toNat < 8 → (Leg.read s (legPtrAt p r)).active ≠ 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro idx r s s' hn h
  rw [findLegLoop] at h
  split at h
  · obtain ⟨hr, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    intro hlt; rw [hr] at hlt; exact absurd hlt (by decide)
  · rename_i hlt
    have hrec : ∀ s2 : SvmState, s2 = s → findLegLoop p mid (idx + 1) s2 = .ok r s' →
        r.toNat < 8 → (Leg.read s (legPtrAt p r)).active ≠ 0 := by
      intro s2 hs2 h2
      subst hs2
      refine ih (MAX_LEGS - (idx + 1)).toNat ?_ (idx + 1) r s2 s' rfl h2
      have hlt' : idx.toNat < 8 := by
        have : ¬ (idx ≥ MAX_LEGS) := hlt
        have h8 : MAX_LEGS.toNat = 8 := rfl
        exact by have := mt UInt64.le_iff_toNat_le.mpr (by simpa using this); omega
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have h8 : MAX_LEGS.toNat = 8 := rfl
      have hadd : (idx + 1).toNat = idx.toNat + 1 := by
        rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))] at hn ⊢
      omega
    obtain ⟨act, s1, hk, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
    clear h
    obtain ⟨hact, rfl⟩ := (Leg.get_active_ok_iff _ _ _ _).mp hk
    dsimp only at h2
    split at h2
    · rename_i hne
      obtain ⟨lm, s2, hk2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h2
      obtain ⟨-, rfl⟩ := (Leg.get_marketId_ok_iff _ _ _ _).mp hk2
      split at h
      · obtain ⟨hr, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
        intro _; subst hr; rw [← hact]; simpa using hne
      · exact hrec _ rfl h
    · exact hrec _ rfl h2


/-- Combined spec of `findOrAllocLegSlot`, with no `InactiveLegsClean`: the slot is `< 8` and active, the three
    typed records are *unchanged* (`Dex`, `Market`, portfolio header), writes stay in the portfolio footprint, and the
    guarded locked-MM sum is preserved. -/
theorem findOrAllocLegSlot_spec' {d m p : Ptr} (pf : PFrame d m p) {mktKey : Ptr}
    (hK : spansDisjoint mktKey 32 p PflOff.size) (hKnw : mktKey.toNat + 32 ≤ 2 ^ 64)
    {mid slot : UInt64} (s s' : SvmState) (h : findOrAllocLegSlot p mktKey mid s = .ok slot s') :
    slot.toNat < 8 ∧ (Leg.read s' (legPtrAt p slot)).active ≠ 0 ∧
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧
    PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
    MemStackOr s s' (PflFoot d m p) ∧ (GSum s p → GSum s' p) := by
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
    have h8 : slot.toNat < 8 := by
      rw [hr]; have : MAX_LEGS.toNat = 8 := rfl; have := UInt64.lt_iff_toNat_lt.mp hlt; omega
    refine ⟨h8, ?_, rfl, rfl, rfl, MemStackOr.refl _ _, id⟩
    rw [hr]; exact findLegLoop_active p mid _ 0 ex _ _ rfl hk (by rw [← hr]; exact h8)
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
    refine ⟨hempLt, ?_, c.rd, c.rm, c.rh, MemStackOr.weaken (fun x hx => wall_pflFoot pf hempLt hx) c.w, ?_⟩
    · rw [c.rl]; change (1 : UInt8) ≠ 0; decide
    · intro hg
      have hoth : ∀ j : UInt64, j.toNat < 8 → j ≠ slot →
          Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
        fun j hj hne => Ctx.other_leg pf hempLt hj (Ne.symm hne) c
      have e := gs_upd hempLt hoth
      have t1 : gs_T (Leg.read s (legPtrAt p slot)) = 0 := by
        unfold gs_T; rw [hact hempLt]; rfl
      have t2 : gs_T (Leg.read s' (legPtrAt p slot)) = 0 := by
        unfold gs_T; rw [c.rl]; split <;> rfl
      rw [t1, t2] at e
      unfold GSum at *
      rw [c.rh]
      omega


/-! ### Fee block -/

theorem liqFeeBlock_spec' {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (freeCap legLock liqFee : UInt64) (t1 t2 t3 t4 t5 : Ptr) {s sF : SvmState}
    (hH : (PortfolioHeader.read s p).capital = freeCap) (hL : (Leg.read s (legPtrAt p slotIdx)).lockedMm = legLock)
    (hLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (h : liqFeeBlock d p (legPtrAt p slotIdx) freeCap legLock liqFee t1 t2 t3 t4 t5 s = .ok () sF) :
    (liqFee = 0 ∧ sF = s) ∨
    (0 < liqFee.toNat ∧ ∃ (sD : SvmState) (H' : PortfolioHeader) (L' : Leg),
      Ctx s sD d m p (legPtrAt p slotIdx) (feeDex (Dex.read s d) liqFee) (Market.read s m) H' L' ∧
      H'.magic = (PortfolioHeader.read s p).magic ∧ H'.dex = (PortfolioHeader.read s p).dex ∧
      L'.active = (Leg.read s (legPtrAt p slotIdx)).active ∧
      H'.capital.toNat + (feeFreeOf liqFee freeCap).toNat = freeCap.toNat ∧
      H'.totalLockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat =
        (PortfolioHeader.read s p).totalLockedMm.toNat ∧
      L'.lockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat = legLock.toNat ∧
      liqFee.toNat ≤ (Dex.read s d).totalCapital.toNat ∧ liqFee.toNat ≤ (Dex.read s d).vaultBalance.toNat ∧
      sD.stackSp = s.stackSp ∧
      LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 liqFee (Dex.read s d).decimals TAG_DEX_VAULT t5
        (Dex.read s d).vaultBump sD = .ok () sF) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p slotIdx) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p)
      (Leg.read s (legPtrAt p slotIdx)) := Ctx.init
  unfold liqFeeBlock at h
  by_cases hf : liqFee > 0
  · right
    simp only [hf, ↓reduceIte] at h
    refine ⟨UInt64.lt_iff_toNat_lt.mp hf, ?_⟩
    have hff : (if liqFee < freeCap then liqFee else freeCap) = feeFreeOf liqFee freeCap := rfl
    rw [hff] at h
    -- arithmetic on the split `liqFee = feeFree + feeLock`
    have hffN : (feeFreeOf liqFee freeCap).toNat = min liqFee.toNat freeCap.toNat := by
      unfold feeFreeOf
      by_cases hl : liqFee < freeCap
      · simp only [hl, ↓reduceIte]; have := UInt64.lt_iff_toNat_lt.mp hl; omega
      · have : ¬ liqFee.toNat < freeCap.toNat := fun x => hl (UInt64.lt_iff_toNat_lt.mpr x)
        simp only [hl, ↓reduceIte]; omega
    have hflN : (liqFee - feeFreeOf liqFee freeCap).toNat = liqFee.toNat - (feeFreeOf liqFee freeCap).toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    have hLockLe : (liqFee - feeFreeOf liqFee freeCap).toNat ≤ legLock.toNat := by omega
    generalize hFF : feeFreeOf liqFee freeCap = ff at h
    rw [hFF] at hffN hflN hLockLe
    by_cases hA : ff > 0
    · simp only [hA, ↓reduceIte] at h
      bd
      have e1 : _ := storeU64_sp hk
      obtain ⟨r, w⟩ := PortfolioHeader.read_after_set_capital _ _ _ _ f.vp hk
      rw [c.rh] at r
      have c := c.wH f (by decide) (by decide) r w
      by_cases hB : (liqFee - ff) > 0
      · simp only [hB, ↓reduceIte] at h
        bd
        have e2 : _ := storeU64_sp hk
        obtain ⟨r2, w2⟩ := Leg.read_after_set_lockedMm _ _ _ _ f.vl hk
        rw [c.rl] at r2
        have c := c.wL f (by decide) (by decide) r2 w2
        bd
        have e3 : _ := subU64At_sp hk
        obtain ⟨r3, rv3, rn3, ro3, w3⟩ := PortfolioHeader.read_after_sub_totalLockedMm _ _ _ _ _ _ f.vp hk
        rw [c.rh] at r3 rv3 rn3 ro3
        have c := c.wH f (by decide) (by decide) r3 w3
        have ro3' : (liqFee - ff).toNat ≤ (PortfolioHeader.read s p).totalLockedMm.toNat := ro3
        obtain ⟨sD, c', ro1, ro2, esp, hT⟩ := dexSubs_spec f c _ _ h
        refine ⟨sD, _, _, c', rfl, rfl, rfl, ?_, ?_, ?_, ro1, ro2, by rw [esp, e3, e2, e1], hT⟩
        · show (freeCap - ff).toNat + ff.toNat = freeCap.toNat
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega
        · show ((PortfolioHeader.read s p).totalLockedMm - (liqFee - ff)).toNat + (liqFee - ff).toNat =
            (PortfolioHeader.read s p).totalLockedMm.toNat
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr ro3')]; omega
        · show (legLock - (liqFee - ff)).toNat + (liqFee - ff).toNat = legLock.toNat
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLockLe)]; omega
      · simp only [hB, ↓reduceIte] at h
        have hfl0 : liqFee - ff = 0 :=
          UInt64.toNat_inj.mp (Nat.eq_zero_of_not_pos (fun hn => hB (UInt64.lt_iff_toNat_lt.mpr hn)))
        obtain ⟨sD, c', ro1, ro2, esp, hT⟩ := dexSubs_spec f c _ _ h
        refine ⟨sD, _, _, c', rfl, rfl, rfl, ?_, ?_, ?_, ro1, ro2, by rw [esp, e1], hT⟩
        · show (freeCap - ff).toNat + ff.toNat = freeCap.toNat
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega
        · rw [hfl0]; simp
        · rw [hfl0, ← hL]; simp
    · have hff0 : ff = 0 :=
        UInt64.toNat_inj.mp (Nat.eq_zero_of_not_pos (fun hn => hA (UInt64.lt_iff_toNat_lt.mpr hn)))
      simp only [hA, ↓reduceIte] at h
      by_cases hB : (liqFee - ff) > 0
      · simp only [hB, ↓reduceIte] at h
        bd
        have e2 : _ := storeU64_sp hk
        obtain ⟨r2, w2⟩ := Leg.read_after_set_lockedMm _ _ _ _ f.vl hk
        rw [c.rl] at r2
        have c := c.wL f (by decide) (by decide) r2 w2
        bd
        have e3 : _ := subU64At_sp hk
        obtain ⟨r3, rv3, rn3, ro3, w3⟩ := PortfolioHeader.read_after_sub_totalLockedMm _ _ _ _ _ _ f.vp hk
        rw [c.rh] at r3 rv3 rn3 ro3
        have c := c.wH f (by decide) (by decide) r3 w3
        have ro3' : (liqFee - ff).toNat ≤ (PortfolioHeader.read s p).totalLockedMm.toNat := ro3
        obtain ⟨sD, c', ro1, ro2, esp, hT⟩ := dexSubs_spec f c _ _ h
        refine ⟨sD, _, _, c', rfl, rfl, rfl, ?_, ?_, ?_, ro1, ro2, by rw [esp, e3, e2], hT⟩
        · rw [hff0, ← hH]; simp
        · show ((PortfolioHeader.read s p).totalLockedMm - (liqFee - ff)).toNat + (liqFee - ff).toNat =
            (PortfolioHeader.read s p).totalLockedMm.toNat
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr ro3')]; omega
        · show (legLock - (liqFee - ff)).toNat + (liqFee - ff).toNat = legLock.toNat
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLockLe)]; omega
      · simp only [hB, ↓reduceIte] at h
        have hfl0 : liqFee - ff = 0 :=
          UInt64.toNat_inj.mp (Nat.eq_zero_of_not_pos (fun hn => hB (UInt64.lt_iff_toNat_lt.mpr hn)))
        obtain ⟨sD, c', ro1, ro2, esp, hT⟩ := dexSubs_spec f c _ _ h
        refine ⟨sD, _, _, c', rfl, rfl, rfl, ?_, ?_, ?_, ro1, ro2, esp, hT⟩
        · rw [hff0, ← hH]; simp
        · rw [hfl0]; simp
        · rw [hfl0, ← hL]; simp
  · left
    simp only [hf, ↓reduceIte] at h
    obtain ⟨-, hs⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨UInt64.toNat_inj.mp (Nat.eq_zero_of_not_pos (fun hn => hf (UInt64.lt_iff_toNat_lt.mpr hn))), hs⟩


/-- **Fee block (pre-CPI stores), unconditional.** Either `liqFee = 0` (state unchanged) or the stores move `s` to `sD`
    such that the `Dex` record is exactly `feeDex` (`quoteMint`, `vaultPda`, `magic`, … untouched; `totalCapital` and
    `vaultBalance` both drop by `liqFee`), the `Market` record is untouched, `DMId` holds (market / victim `magic` and
    `dex`), the victim leg's `active` flag is kept, the guarded locked-MM sum is kept (`totalLockedMm` and the leg's
    `lockedMm` both drop by `feeLock`), all writes stay in the `{dex, mkt, victim}` footprint, and the remaining action
    is the vault-signed SPL transfer. No `LiqInv`, no `InactiveLegsClean`. -/
theorem liqFeeBlock_id_frame_gsum {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (freeCap legLock liqFee : UInt64) (t1 t2 t3 t4 t5 : Ptr) {s sF : SvmState}
    (hH : (PortfolioHeader.read s p).capital = freeCap) (hL : (Leg.read s (legPtrAt p slotIdx)).lockedMm = legLock)
    (hLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (h : liqFeeBlock d p (legPtrAt p slotIdx) freeCap legLock liqFee t1 t2 t3 t4 t5 s = .ok () sF) :
    (liqFee = 0 ∧ sF = s) ∨
    (0 < liqFee.toNat ∧ ∃ sD : SvmState,
      DMId s sD d m p ∧ Dex.read sD d = feeDex (Dex.read s d) liqFee ∧ Market.read sD m = Market.read s m ∧
      (Leg.read sD (legPtrAt p slotIdx)).active = (Leg.read s (legPtrAt p slotIdx)).active ∧
      MemStackOr s sD (PflFoot d m p) ∧ sD.stackSp = s.stackSp ∧
      (Dex.read sD d).totalCapital.toNat + liqFee.toNat = (Dex.read s d).totalCapital.toNat ∧
      (Dex.read sD d).vaultBalance.toNat + liqFee.toNat = (Dex.read s d).vaultBalance.toNat ∧
      ((Leg.read s (legPtrAt p slotIdx)).active ≠ 0 → GSum s p → GSum sD p) ∧
      (PortfolioHeader.read sD p).totalLockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat =
        (PortfolioHeader.read s p).totalLockedMm.toNat ∧
      (Leg.read sD (legPtrAt p slotIdx)).lockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat =
        legLock.toNat ∧
      LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 liqFee (Dex.read s d).decimals TAG_DEX_VAULT t5
        (Dex.read s d).vaultBump sD = .ok () sF) := by
  rcases liqFeeBlock_spec' pf hi freeCap legLock liqFee t1 t2 t3 t4 t5 hH hL hLe h with
    h0 | ⟨hpos, sD, H', L', c, hmg, hdx, hact, hcap, htl, hlk, hC, hV, hsp, hT⟩
  · exact Or.inl h0
  · right
    have hVal : (feeDex (Dex.read s d) liqFee).totalCapital.toNat = (Dex.read s d).totalCapital.toNat - liqFee.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hC)
    have hVal2 : (feeDex (Dex.read s d) liqFee).vaultBalance.toNat = (Dex.read s d).vaultBalance.toNat - liqFee.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hV)
    refine ⟨hpos, sD, ?_, c.rd, c.rm, by rw [c.rl]; exact hact,
      MemStackOr.weaken (fun x hx => wall_pflFoot pf hi hx) c.w, hsp, ?_, ?_, ?_, ?_, ?_, hT⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [c.rd]; rfl
      · rw [c.rm]
      · rw [c.rm]
      · rw [c.rh]; exact hmg
      · rw [c.rh]; exact hdx
    · rw [c.rd]; unfold feeDex at hVal ⊢; simp only at hVal ⊢; omega
    · rw [c.rd]; unfold feeDex at hVal2 ⊢; simp only at hVal2 ⊢; omega
    · exact fun hA hg => gsum_of_delta pf hi c rfl rfl hA (by rw [hact]) (fun hle => by
        have e1 := htl; have e2 := hlk
        have := congrArg UInt64.toNat hL
        omega) hg
    · rw [c.rh]; exact htl
    · rw [c.rl]; exact hlk

/-! ### Mode 0 -/

theorem adl_idk2 {d m p : Ptr} (pf : PFrame d m p) (side : UInt8) (rawClose : UInt64) :
    IdK (Q2 d m p) 64 (adlActive m side rawClose) := by
  have c := cl2 pf
  apply IdK.mono
  · unfold adlActive proportionalOiForRawU64 deriveAdlU64; ikunf; ik2
    all_goals first | exact close_idk_long pf _ _ | exact close_idk_short pf _ _ | ik2
  · omega

theorem adl_idk3 {d m p : Ptr} (pf : PFrame d m p) (side : UInt8) (rawClose : UInt64) :
    IdK (Q3 false d m) 64 (adlActive m side rawClose) := by
  have c := cl3 false d m
  have hCL : IdK (Q3 false d m) 16 (closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true) := by
    apply IdK.mono (by unfold closeSingleLegSide deriveAdlU64; ik3) (by omega)
  have hCS : IdK (Q3 false d m) 16 (closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true) := by
    apply IdK.mono (by unfold closeSingleLegSide deriveAdlU64; ik3) (by omega)
  apply IdK.mono
  · unfold adlActive proportionalOiForRawU64 deriveAdlU64; ikunf; ik3
    all_goals first | exact hCL | exact hCS | ik3
  · omega

theorem dex_frame_mkt {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState}
    (hW : MemStackOr s s' (fun x => inFieldSpans m Market.fieldSpans x)) : Dex.read s' d = Dex.read s d :=
  Dex.read_eq_of_memStackOr pf.vd hW (fun x hx hF =>
    not_inSpan_of_spansDisjoint pf.dm (inFieldSpans_inSpan pf.vm (by decide) hF) hx)

/-- Relation of the first mode-0 stage (market size / ADL block): identity, `Dex` untouched, leg records untouched,
    market-field footprint, bounded stack. -/
def S1 (d m p : Ptr) (s s' : SvmState) : Prop :=
  DMId s s' d m p ∧ (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
  Dex.read s' d = Dex.read s d ∧ MemStackOr s s' (fun x => inFieldSpans m Market.fieldSpans x) ∧
  StackStep s s' 64

theorem S1.of_q {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState} {k : Nat} (hk : k ≤ 64)
    (q2 : Q2 d m p s s') (q3 : Q3 false d m s s') (st : StackStep s s' k) : S1 d m p s s' := by
  have hW : MemStackOr s s' (fun x => inFieldSpans m Market.fieldSpans x) :=
    MemStackOr.weaken (fun _ hx => hx.elim (fun h => absurd h.1 (by decide)) id) q3
  exact ⟨DMId.of_pflBytes pf q2, legs_eq_of_pflBytes pf fun x hx => q2 x (Or.inl hx), dex_frame_mkt pf hW, hW,
    StackStep.mono' st hk⟩

theorem stage1_close {d m p : Ptr} (pf : PFrame d m p) (long : Bool) (rawB : UInt64) {s s' : SvmState}
    (hSp : StackRoom s 64)
    (h : (if long then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB true
          else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB true) s
        = .ok () s') : S1 d m p s s' := by
  have hs : StackRoom s 16 := hSp.mono (by omega)
  cases long
  · obtain ⟨st, q2⟩ := (close_idk_short pf rawB true).run (fun _ => hs) h
    obtain ⟨-, q3⟩ := (close_idk3_short pf rawB true).run (fun _ => hs) h
    exact S1.of_q pf (by omega) q2 q3 st
  · obtain ⟨st, q2⟩ := (close_idk_long pf rawB true).run (fun _ => hs) h
    obtain ⟨-, q3⟩ := (close_idk3_long pf rawB true).run (fun _ => hs) h
    exact S1.of_q pf (by omega) q2 q3 st

theorem stage1_adl {d m p : Ptr} (pf : PFrame d m p) (side : UInt8) (rawClose : UInt64) {s s' : SvmState}
    (hSp : StackRoom s 64) (h : adlActive m side rawClose s = .ok () s') : S1 d m p s s' := by
  obtain ⟨st, q2⟩ := (adl_idk2 pf side rawClose).run (fun _ => hSp) h
  obtain ⟨-, q3⟩ := (adl_idk3 pf side rawClose).run (fun _ => hSp) h
  exact S1.of_q pf (Nat.le_refl _) q2 q3 st

/-- The victim `debitLegRaw` + `freeLegIfEmpty` join point: identity, `Dex` untouched, portfolio footprint,
    bounded stack, guarded-sum transport. -/
theorem debitFree_id_frame_gsum {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (rawClose curSlot : UInt64) {s s' : SvmState} (hSp : StackRoom s 40)
    (h : debitFreeK m p slotIdx rawClose curSlot s = .ok () s') :
    DMId s s' d m p ∧ Dex.read s' d = Dex.read s d ∧ MemStackOr s s' (PflFoot d m p) ∧ StackStep s s' 40 ∧
      (MktGlobalInv (Market.read s m) → MktGlobalInv (Market.read s' m)) ∧
      mktFrozenFields (Market.read s' m) = mktFrozenFields (Market.read s m) ∧
      ((Leg.read s (legPtrAt p slotIdx)).active ≠ 0 → GSum s p → GSum s' p) := by
  unfold debitFreeK at h
  obtain ⟨u, s1, hk1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have k1 := debitLegRaw_preserves_inv pf hi s s1 hSp hk1
  have st1 : StackStep s s1 40 := debitLegRaw_stack pf hi s s1 hSp hk1
  have d1 : DMId s s1 d m p := (((debit_idk pf hi rawClose curSlot).run (fun _ => hSp) hk1).2).1
  have g1 := fun hA => debitLegRaw_gsum pf hi s s1 hSp hA hk1
  obtain ⟨-, -, hD, hM, hH, -, hW⟩ := freeLegIfEmpty_preserves_lockedMm pf hi s1 s' h2
  have hsp : s'.stackSp = s1.stackSp := freeLegIfEmpty_sp _ _ _ _ _ h2
  have d2 : DMId s1 s' d m p := freeLegIfEmpty_id pf hi h2
  have g2 := freeLegIfEmpty_gsum pf hi h2
  have hW2 : MemStackOr s1 s' (PflFoot d m p) := by
    refine MemStackOr.weaken (fun x hx => ?_) hW
    have fi := pf.leg hi
    have hL := legPtrAt_toNat pf hi
    refine Or.inr (Or.inr ?_)
    unfold inSpan at hx ⊢
    have : Leg.size.toNat = 104 := rfl
    have : PflOff.size.toNat = 976 := rfl
    omega
  have km := k1.mkt
  refine ⟨d1.trans d2, by rw [hD, k1.2.1], MemStackOr.trans_same k1.2.2.2 hW2, StackStep.of_sp st1 hsp,
    fun hI => by rw [hM]; exact km.1 hI, by rw [hM]; exact km.2, fun hA hg => g2 (g1 hA hg)⟩

/-- Writes outside the portfolio span leave the header record and every leg record untouched. -/
theorem pfl_read_frame {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState} {W : Ptr → Prop}
    (hW : MemStackOr s s' W) (hD : ∀ x, inSpan p PflOff.size x → ¬ W x) :
    PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
      ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
  have hP : PflOff.size.toNat = 976 := rfl
  refine ⟨?_, fun j hj => ?_⟩
  · refine PortfolioHeader.read_eq_of_memStackOr ⟨pf.vp.1, ?_⟩ hW (fun x hx => hD x ?_)
    · have := pf.vp.2; have : PortfolioHeader.size.toNat = 144 := rfl; omega
    · have := pf.vp.2; unfold inSpan at hx ⊢; have : PortfolioHeader.size.toNat = 144 := rfl; omega
  · have fj := pf.leg hj
    have hL := legPtrAt_toNat pf hj
    refine Leg.read_eq_of_memStackOr fj.vl hW (fun x hx => hD x ?_)
    unfold inSpan at hx ⊢
    have : Leg.size.toNat = 104 := rfl
    omega

theorem gsum_frame {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState} {W : Ptr → Prop}
    (hW : MemStackOr s s' W) (hD : ∀ x, inSpan p PflOff.size x → ¬ W x) : GSum s p → GSum s' p := by
  obtain ⟨hH, hL⟩ := pfl_read_frame pf hW hD
  exact gsum_congr (by rw [hH]) (fun j hj => by rw [hL j hj]; exact ⟨rfl, rfl⟩)

theorem mkt_fields_disj {d m p : Ptr} (pf : PFrame d m p) :
    ∀ x, inSpan p PflOff.size x → ¬ inFieldSpans m Market.fieldSpans x :=
  fun x hx hF => not_inSpan_of_spansDisjoint pf.mp hx (inFieldSpans_inSpan pf.vm (by decide) hF)

/-- Glue: a stage-1 step (`S1`) followed by the victim debit/free join point. -/
theorem mode0_glue {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (rawClose curSlot : UInt64) {s s1 sP : SvmState} (hSp : StackRoom s (64 + 40))
    (h1 : S1 d m p s s1)
    (h2 : debitFreeK m p slotIdx rawClose curSlot s1 = .ok () sP) :
    DMId s sP d m p ∧ Dex.read sP d = Dex.read s d ∧ MemStackOr s sP (PflFoot d m p) ∧
      StackStep s sP (64 + 40) ∧ ((Leg.read s (legPtrAt p slotIdx)).active ≠ 0 → GSum s p → GSum sP p) := by
  obtain ⟨d1, hlegs, hD1, hW1, st1⟩ := h1
  have hR : StackRoom s1 40 := StackStep.room_after (need := 40) (k := 64) hSp st1
  obtain ⟨d2, hD2, hW2, st2, -, -, g2⟩ := debitFree_id_frame_gsum pf hi rawClose curSlot hR h2
  refine ⟨d1.trans d2, by rw [hD2, hD1], MemStackOr.trans_same (MemStackOr.weaken (fun x hx => Or.inr (Or.inl hx)) hW1) hW2,
    StackStep.mono' (st1.trans st2) (by omega), fun hA hg =>
      g2 (by rw [hlegs slotIdx hi]; exact hA) (gsum_frame pf hW1 (mkt_fields_disj pf) hg)⟩

/-- **Mode-0 ADL/OI block (unconditional).** `mode0Phase` (`WINDDOWN` close or active ADL, then victim
    `debitLegRaw` / `freeLegIfEmpty`) keeps the identity fields, leaves `Dex` byte-for-byte unchanged (so
    `vaultBalance` too), writes only inside `{dex, mkt, victim}` data (never any other account, in particular no SPL
    slot), uses at most `64 + 40` bytes of stack, and transports the guarded locked-MM sum of the victim. -/
theorem mode0_id_frame_gsum {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (side : UInt8) (rawClose curSlot : UInt64) {s sP : SvmState} (hSp : StackRoom s (64 + 40))
    (h : mode0Phase m p slotIdx side rawClose curSlot s = .ok () sP) :
    DMId s sP d m p ∧ Dex.read sP d = Dex.read s d ∧ MemStackOr s sP (PflFoot d m p) ∧
      StackStep s sP (64 + 40) ∧ ((Leg.read s (legPtrAt p slotIdx)).active ≠ 0 → GSum s p → GSum sP p) := by
  unfold mode0Phase at h
  obtain ⟨st, s1, hk, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨-, rfl⟩ := (Market.get_status_ok_iff _ _ _ _).mp hk
  have hS64 : StackRoom _ 64 := hSp.mono (by omega)
  by_cases hw : (st == STATUS_WINDDOWN) = true
  · simp only [hw, ↓reduceIte] at h2
    by_cases hl : (side == SIDE_LONG) = true
    · simp only [hl, ↓reduceIte] at h2
      obtain ⟨u, s2, hk2, h3⟩ := (bind_ok_iff _ _ _ _ _).mp h2
      exact mode0_glue pf hi rawClose curSlot hSp (stage1_close pf true rawClose hS64 (by simpa using hk2)) h3
    · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h2
      obtain ⟨u, s2, hk2, h3⟩ := (bind_ok_iff _ _ _ _ _).mp h2
      exact mode0_glue pf hi rawClose curSlot hSp (stage1_close pf false rawClose hS64 (by simpa using hk2)) h3
  · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h2
    obtain ⟨u, s2, hk2, h3⟩ := (bind_ok_iff _ _ _ _ _).mp h2
    exact mode0_glue pf hi rawClose curSlot hSp (stage1_adl pf side rawClose hS64 hk2) h3

/-! ### Mode 1: stage lemmas -/

/-- Frame facts about the takeover portfolio `q` (data pointer of the cursor-derived `liqPfl`), *without* the
    `PflMmExactRead` / `InactiveLegsClean` payload of `TypedLiqMode1.TakerFrame`. -/
structure TakerFrameU (d m p q mktKeyPtr : Ptr) : Prop where
  pf : PFrame d m q
  disj : spansDisjoint p PflOff.size q PflOff.size
  keyDisj : spansDisjoint mktKeyPtr 32 q PflOff.size
  keyNW : mktKeyPtr.toNat + 32 ≤ 2 ^ 64

theorem dmid_other {d m p q : Ptr} (pf : PFrame d m p) (hpq : spansDisjoint p PflOff.size q PflOff.size)
    {s s' : SvmState} (hd : DMId s s' d m q) (hW : MemStackOr s s' (PflFoot d m q)) : DMId s s' d m p := by
  obtain ⟨a, b, c, -, -⟩ := hd
  have hH := (pfl_read_frame pf hW (pflFoot_disj pf hpq)).1
  exact ⟨a, b, c, by rw [hH], by rw [hH]⟩

theorem dmid_of_reads {d m p : Ptr} {s s' : SvmState} (hD : Dex.read s' d = Dex.read s d)
    (hM : Market.read s' m = Market.read s m) (hH : PortfolioHeader.read s' p = PortfolioHeader.read s p) :
    DMId s s' d m p := ⟨by rw [hD], by rw [hM], by rw [hM], by rw [hH], by rw [hH]⟩

/-- Unconditional part of a mode-1 run: identity of `p` and `q`, `vaultBalance`, two-portfolio footprint. -/
def U2 (d m p q : Ptr) (s s' : SvmState) : Prop :=
  DMId s s' d m p ∧ DMId s s' d m q ∧ (Dex.read s' d).vaultBalance = (Dex.read s d).vaultBalance ∧
  MemStackOr s s' (fun x => PflFoot d m p x ∨ PflFoot d m q x)

theorem U2.refl (d m p q : Ptr) (s : SvmState) : U2 d m p q s s :=
  ⟨dmid_of_reads rfl rfl rfl, dmid_of_reads rfl rfl rfl, rfl, MemStackOr.refl _ _⟩

theorem U2.trans {d m p q : Ptr} {s1 s2 s3 : SvmState} (h1 : U2 d m p q s1 s2) (h2 : U2 d m p q s2 s3) :
    U2 d m p q s1 s3 :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h2.2.2.1.trans h1.2.2.1, MemStackOr.trans_same h1.2.2.2 h2.2.2.2⟩

/-- Conditional part: market/dex invariants and keys. -/
def K2 (d m : Ptr) (s s' : SvmState) : Prop :=
  MktGlobalInv (Market.read s m) → DexBucketsConserved (Dex.read s d) →
    MktGlobalInv (Market.read s' m) ∧ DexBucketsConserved (Dex.read s' d) ∧
    mktFrozenFields (Market.read s' m) = mktFrozenFields (Market.read s m) ∧
    (Dex.read s' d).quoteMint = (Dex.read s d).quoteMint ∧ (Dex.read s' d).vaultPda = (Dex.read s d).vaultPda

theorem K2.refl (d m : Ptr) (s : SvmState) : K2 d m s s := fun a b => ⟨a, b, rfl, rfl, rfl⟩

theorem K2.trans {d m : Ptr} {s1 s2 s3 : SvmState} (h1 : K2 d m s1 s2) (h2 : K2 d m s2 s3) : K2 d m s1 s3 :=
  fun a b => by
    obtain ⟨a2, b2, k2, q2, v2⟩ := h1 a b
    obtain ⟨a3, b3, k3, q3, v3⟩ := h2 a2 b2
    exact ⟨a3, b3, k3.trans k2, q3.trans q2, v3.trans v2⟩

theorem K2.of_eq {d m : Ptr} {s s' : SvmState} (hD : Dex.read s' d = Dex.read s d)
    (hM : Market.read s' m = Market.read s m) : K2 d m s s' := fun a b => by
  rw [hD, hM]; exact ⟨a, b, rfl, rfl, rfl⟩

theorem K2.of_pfl {d m p : Ptr} {s s' : SvmState} (k : PflKernelInv d m p s s') : K2 d m s s' := fun a b => by
  have km := k.mkt
  have hD := k.2.1
  rw [hD]
  exact ⟨km.1 a, b, km.2, rfl, rfl⟩

/-- **Taker settle, unconditional part.** -/
theorem settle_id_frame {d m q : Ptr} (tf : PFrame d m q) {slot : UInt64} (hi : slot.toNat < 8) (curSlot : UInt64)
    {s s' : SvmState} {sh : UInt64} (hSp : StackRoom s 56)
    (h : settleAndRefreshLeg d m q slot curSlot false s = .ok sh s') :
    DMId s s' d m q ∧ (Leg.read s' (legPtrAt q slot)).active = (Leg.read s (legPtrAt q slot)).active ∧
      (Dex.read s' d).vaultBalance = (Dex.read s d).vaultBalance ∧ MemStackOr s s' (PflFoot d m q) ∧
      StackStep s s' 56 := by
  obtain ⟨hSF, hRW⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m q slot false
  obtain ⟨⟨D', M', H', L', _, _, _, _, _, c, -, -, hV, -⟩, -, -⟩ :=
    settleAndRefreshLeg_spec tf hi curSlot false s s' sh rfl rfl rfl rfl hSp hSF hRW h
  obtain ⟨d1, a1⟩ := settleAndRefreshLeg_id tf hi hSp h
  have st := settleAndRefreshLeg_stack tf hi curSlot false hSp hSF hRW h
  exact ⟨d1, a1, by rw [c.rd]; exact hV, MemStackOr.weaken (fun x hx => wall_pflFoot tf hi hx) c.w,
    StackStep.mono' st (by omega)⟩

/-- **Taker settle, conditional part** (market / dex invariants at entry): `KeepsInv` and the guarded-sum transport
    for an active leg. -/
theorem settle_inv_gsum {d m q : Ptr} (tf : PFrame d m q) {slot : UInt64} (hi : slot.toNat < 8) (curSlot : UInt64)
    {s s' : SvmState} {sh : UInt64} (hSp : StackRoom s 56)
    (hA : (Leg.read s (legPtrAt q slot)).active ≠ 0)
    (h : settleAndRefreshLeg d m q slot curSlot false s = .ok sh s') :
    K2 d m s s' ∧ (MktGlobalInv (Market.read s m) → DexBucketsConserved (Dex.read s d) → GSum s q → GSum s' q) := by
  have hI0 : MktGlobalInv (Market.read s m) → DexBucketsConserved (Dex.read s d) →
      ∃ (D' : Dex) (M' : Market) (H' : PortfolioHeader) (L' : Leg),
        Ctx s s' d m q (legPtrAt q slot) D' M' H' L' ∧ KeepsInv (Dex.read s d) (Market.read s m) D' M' ∧
        L'.active = (Leg.read s (legPtrAt q slot)).active ∧
        ((Leg.read s (legPtrAt q slot)).lockedMm.toNat ≤ (PortfolioHeader.read s q).totalLockedMm.toNat →
          H'.totalLockedMm.toNat + (Leg.read s (legPtrAt q slot)).lockedMm.toNat =
            (PortfolioHeader.read s q).totalLockedMm.toNat + L'.lockedMm.toNat) ∧ StackStep s s' (40 + 8 + 8) :=
    fun hI hC => settleAndRefreshLeg_wire_act tf hi curSlot false s s' sh rfl rfl rfl rfl hSp hI hC h
  refine ⟨fun hI hC => ?_, fun hI hC => ?_⟩
  · obtain ⟨D', M', H', L', c, ⟨k1, k2, k3, k4, k5, k6⟩, -⟩ := hI0 hI hC
    rw [c.rd, c.rm]
    exact ⟨k1, k6, k2, k3, k4⟩
  · obtain ⟨D', M', H', L', c, -, ha, hd, -⟩ := hI0 hI hC
    exact gsum_of_delta tf hi c rfl rfl hA ha hd

set_option hygiene false in
local macro "gets " L:ident " as " v:ident : tactic =>
  `(tactic| (obtain ⟨$v, _, hk1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
             obtain ⟨-, hs1⟩ := ($L _ _ _ _).mp hk1
             have hs1' := hs1.symm
             subst hs1'))

local macro "peel " h:ident " with " v:ident st:ident run:ident : tactic =>
  `(tactic| obtain ⟨$v, $st, $run, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h)

local macro "passCheck " h:ident " with " hc:ident : tactic =>
  `(tactic| obtain ⟨$hc, $h⟩ := LeanSVM.Verify.bind_require_ok $h)

/-- Conclusion of the mode-1 arm (after the `oiSide` read), from the fee-state `sA` to `sPost`. -/
def Mode1Out (d m p q : Ptr) (slotIdx : UInt64) (sA sPost : SvmState) : Prop :=
  U2 d m p q sA sPost ∧ K2 d m sA sPost ∧ StackStep sA sPost (56 + 40 + 192 + 40) ∧
  ((Leg.read sA (legPtrAt p slotIdx)).active ≠ 0 → GSum sA p → GSum sPost p) ∧
  (MktGlobalInv (Market.read sA m) → DexBucketsConserved (Dex.read sA d) → GSum sA q → GSum sPost q)

theorem mode1Rest_id {d m p q : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (dex mkt pfl lq : AccountView) (side : UInt8) (rawClose curSlot mid freshCtx oiSide : UInt64)
    {sA sPost : SvmState} (hd : AccountView.dataPtr dex = d) (hm : AccountView.dataPtr mkt = m)
    (hp : AccountView.dataPtr pfl = p) (hq : AccountView.dataPtr lq = q)
    (hSp : StackRoom sA (56 + 40 + 192 + 40))
    (tf : TakerFrameU d m p q (AccountView.keyPtr mkt))
    (h : mode1Rest dex mkt pfl lq side rawClose curSlot mid freshCtx slotIdx oiSide sA = .ok () sPost) :
    Mode1Out d m p q slotIdx sA sPost := by
  unfold mode1Rest at h
  simp only [hd, hm, hp, hq] at h
  passCheck h with hOi
  peel h with liqSlot s4 hfind
  obtain ⟨hs8, hAq4, hDx, hMk, hHq, hW4, hG4⟩ :=
    findOrAllocLegSlot_spec' tf.pf tf.keyDisj tf.keyNW sA s4 hfind
  have hsp4 : s4.stackSp = sA.stackSp := findOrAllocLegSlot_sp _ _ _ _ _ _ hfind
  have hR4 : StackRoom s4 (56 + 40 + 192 + 40) := by
    unfold StackRoom at *; rw [hsp4]; exact hSp
  have d4q : DMId sA s4 d m q := dmid_of_reads hDx hMk hHq
  have u4 : U2 d m p q sA s4 :=
    ⟨dmid_other pf tf.disj d4q hW4, d4q, by rw [hDx], MemStackOr.weaken (fun x hx => Or.inr hx) hW4⟩
  have k4 : K2 d m sA s4 := K2.of_eq hDx hMk
  gets Leg.get_side_ok_iff as liqSide
  passCheck h with hSide
  peel h with sh s6 hset
  obtain ⟨d6, a6, v6, w6, st6⟩ := settle_id_frame tf.pf hs8 curSlot (hR4.mono (by omega)) hset
  obtain ⟨k6, g6⟩ := settle_inv_gsum tf.pf hs8 curSlot (hR4.mono (by omega)) hAq4 hset
  have u6 : U2 d m p q s4 s6 :=
    ⟨dmid_other pf tf.disj d6 w6, d6, v6, MemStackOr.weaken (fun x hx => Or.inr hx) w6⟩
  have hR6 : StackRoom s6 (40 + 192 + 40) := StackStep.room_after (need := 40 + 192 + 40) (k := 56)
    (by simpa using hR4) st6
  have hA6 : (Leg.read s6 (legPtrAt q liqSlot)).active ≠ 0 := by rw [a6]; exact hAq4
  peel h with u7 s7 hcr
  have hc7 := creditLegRaw_preserves_inv tf.pf hs8 s6 s7 (hR6.mono (by omega)) hcr
  have st7 : StackStep s6 s7 40 := creditLegRaw_stack tf.pf hs8 s6 s7 (hR6.mono (by omega)) hcr
  have d7 : DMId s6 s7 d m q :=
    (((credit_idk tf.pf hs8 side rawClose curSlot).run (fun _ => hR6.mono (by omega)) hcr).2).1
  have g7 := creditLegRaw_gsum tf.pf hs8 s6 s7 (hR6.mono (by omega)) hA6 hcr
  have u7 : U2 d m p q s6 s7 :=
    ⟨dmid_other pf tf.disj d7 hc7.2.2.2, d7, by rw [hc7.2.1], MemStackOr.weaken (fun x hx => Or.inr hx) hc7.2.2.2⟩
  have k7 : K2 d m s6 s7 := K2.of_pfl hc7
  have hR7 : StackRoom s7 (192 + 40) := StackStep.room_after (need := 192 + 40) (k := 40) hR6 st7
  peel h with u8 s8 hIm
  obtain ⟨hm8, st8⟩ := requirePortfolioIm_stack _ _ _ (hR7.mono (by omega)) hIm
  have hD8 : Dex.read s8 d = Dex.read s7 d := Dex.read_eq_of_memStackOr pf.vd hm8 (fun _ _ h => h)
  have hM8 : Market.read s8 m = Market.read s7 m := Market.read_eq_of_memStackOr pf.vm hm8 (fun _ _ h => h)
  have hHq8 := (pfl_read_frame tf.pf hm8 (fun _ _ h => h)).1
  have hHp8 := (pfl_read_frame pf hm8 (fun _ _ h => h)).1
  have u8 : U2 d m p q s7 s8 :=
    ⟨dmid_of_reads hD8 hM8 hHp8, dmid_of_reads hD8 hM8 hHq8, by rw [hD8], MemStackOr.weaken (fun _ hx => hx.elim) hm8⟩
  have k8 : K2 d m s7 s8 := K2.of_eq hD8 hM8
  have hR8 : StackRoom s8 40 := StackStep.room_after (need := 40) (k := 192) hR7 st8
  have hq48 : MemStackOr sA s8 (PflFoot d m q) :=
    MemStackOr.trans_same (MemStackOr.trans_same (MemStackOr.trans_same hW4 w6) hc7.2.2.2)
      (MemStackOr.weaken (fun _ hx => hx.elim) hm8)
  have hlegs8 := (pfl_read_frame pf hq48 (pflFoot_disj pf tf.disj)).2
  have h9 : debitFreeK m p slotIdx rawClose curSlot s8 = .ok () sPost := h
  obtain ⟨d9, hD9, hW9, st9, hI9, hK9, g9⟩ := debitFree_id_frame_gsum pf hi rawClose curSlot hR8 h9
  have d9q : DMId s8 sPost d m q := dmid_other tf.pf (spansDisjoint_symm tf.disj) d9 hW9
  have u9 : U2 d m p q s8 sPost :=
    ⟨d9, d9q, by rw [hD9], MemStackOr.weaken (fun x hx => Or.inl hx) hW9⟩
  have k9 : K2 d m s8 sPost := fun a b => by
    rw [hD9]; exact ⟨hI9 a, b, hK9, rfl, rfl⟩
  have hsp10 : StackStep s8 sPost 40 := st9
  have st4 : StackStep sA s4 0 := by unfold StackStep; rw [hsp4]; exact ⟨Nat.sub_le _ _, Nat.le_refl _⟩
  refine ⟨(((u4.trans u6).trans u7).trans u8).trans u9, (((k4.trans k6).trans k7).trans k8).trans k9,
    StackStep.mono' ((((st4.trans st6).trans st7).trans st8).trans hsp10) (by omega), ?_, ?_⟩
  · intro hAv hg
    have := gsum_frame pf hq48 (pflFoot_disj pf tf.disj) hg
    exact g9 (by rw [hlegs8 slotIdx hi]; exact hAv) this
  · intro hI hC hgq
    have gq4 := hG4 hgq
    obtain ⟨hI4, hC4, -⟩ := k4 hI hC
    have gq6 := g6 hI4 hC4 gq4
    have gq7 := g7 gq6
    have gq8 := gsum_frame tf.pf (MemStackOr.weaken (fun _ hx => hx.elim) hm8) (fun _ _ h => h) gq7
    exact gsum_frame tf.pf hW9 (pflFoot_disj tf.pf (spansDisjoint_symm tf.disj)) gq8

set_option hygiene false in
local macro "purity" : tactic =>
  `(tactic| first
    | with_reducible apply PureM.requireNonDup
    | with_reducible apply PureM.requireSigner
    | with_reducible apply PureM.requireWritable
    | with_reducible apply PureM.requireKeyNe
    | with_reducible apply PureM.requireKeyEq
    | (unfold checkOwnedMagic checkOwned checkMagic
       simp only [bind_assoc]
       repeat first
         | apply PureM.bind (PureM.requireKeyEq _ _ _) <;> intro _
         | apply PureM.bind (PureM.dataLen _) <;> intro _
         | apply PureM.bind (PureM.readDataU32 _ _) <;> intro _
         | apply PureM.bind (PureM.require _ _) <;> intro _
         | apply PureM.require)
    | apply PureM.requireKeyEq)

set_option hygiene false in
local macro "pstepN " h:ident " as " g:ident : tactic =>
  `(tactic| (obtain ⟨_, _sx, $g, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h
             have e := (PureM.eq_state (by purity) $g).symm
             subst e))

/-- **Mode-1 taker tail of `liqTail`, unconditional on `LiqInv` / `InactiveLegsClean`.** The cursor-derived taker
    portfolio `lq` is framed by `TakerFrameU` (the caller derives it from `TakerGuards`, exactly as for
    `liq_mode1_phase_preserves`); the victim leg slot is active at entry. -/
theorem mode1_id_frame_gsum {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (dex mkt pfl tokProg : AccountView) (progId : Ptr) (n shortfall : UInt64) (side : UInt8)
    (rawClose curSlot mid freshCtx : UInt64) {sFee sPost : SvmState}
    (hd : AccountView.dataPtr dex = d) (hm : AccountView.dataPtr mkt = m) (hp : AccountView.dataPtr pfl = p)
    (hSp : StackRoom sFee (56 + 40 + 192 + 40))
    (hTk : ∀ lq lo : AccountView, AccountView.nextCursor tokProg sFee = .ok lq sFee →
      AccountView.nextCursor lq sFee = .ok lo sFee → TakerGuards dex pfl lq lo progId sFee →
      TakerFrameU d m p (AccountView.dataPtr lq) (AccountView.keyPtr mkt))
    (h : liqTail dex mkt pfl tokProg progId n shortfall 1 side rawClose curSlot mid freshCtx slotIdx sFee = .ok () sPost) :
    ∃ lq : AccountView, AccountView.nextCursor tokProg sFee = .ok lq sFee ∧
      Mode1Out d m p (AccountView.dataPtr lq) slotIdx sFee sPost := by
  unfold liqTail at h
  simp only [beq_self_eq_true, ↓reduceIte] at h
  passCheck h with hSf
  passCheck h with hN
  obtain ⟨lq, s1, hlq, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have e1 := (PureM.eq_state (PureM.nextCursor _) hlq).symm
  subst e1
  obtain ⟨lo, s2, hlo, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have e2 := (PureM.eq_state (PureM.nextCursor _) hlo).symm
  subst e2
  refine ⟨lq, hlq, ?_⟩
  pstepN h as g1
  pstepN h as g2
  pstepN h as g3
  pstepN h as g4
  pstepN h as g5
  pstepN h as g6
  pstepN h as g7
  pstepN h as g8
  have tf := hTk lq lo hlq hlo ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩
  have fin : ∀ oi : UInt64, mode1Rest dex mkt pfl lq side rawClose curSlot mid freshCtx slotIdx oi sFee = .ok () sPost →
      Mode1Out d m p (AccountView.dataPtr lq) slotIdx sFee sPost := fun oi hr =>
    mode1Rest_id pf hi dex mkt pfl lq side rawClose curSlot mid freshCtx oi hd hm hp rfl hSp tf hr
  by_cases hl : (side == SIDE_LONG) = true
  · simp only [hl, ↓reduceIte] at h
    obtain ⟨oi, s3, hoi, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    have e3 := (PureM.eq_state (PureM.loadU64 _ _) hoi).symm
    subst e3
    exact fin oi h
  · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨oi, s3, hoi, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    have e3 := (PureM.eq_state (PureM.loadU64 _ _) hoi).symm
    subst e3
    exact fin oi h

/-- **Item 6.** The mode-1 phase of `handleLiquidate` without `InactiveLegsClean` (and without the
    `PflMmExactRead` payload): under the market/dex invariants at `sFee`, `MktGlobalInv`, `DexBucketsConserved`, the
    market authority keys and the *guarded* locked-MM sums of both the victim and the taker survive, writes stay in the
    two portfolios' footprints and the stack drops by at most `56 + 40 + 192 + 40`. -/
theorem liqMode1_keeps_noClean {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (dex mkt pfl tokProg : AccountView) (progId : Ptr) (n shortfall : UInt64) (side : UInt8)
    (rawClose curSlot mid freshCtx : UInt64) {sFee sPost : SvmState}
    (hd : AccountView.dataPtr dex = d) (hm : AccountView.dataPtr mkt = m) (hp : AccountView.dataPtr pfl = p)
    (hSp : StackRoom sFee (56 + 40 + 192 + 40))
    (hAv : (Leg.read sFee (legPtrAt p slotIdx)).active ≠ 0)
    (hTk : ∀ lq lo : AccountView, AccountView.nextCursor tokProg sFee = .ok lq sFee →
      AccountView.nextCursor lq sFee = .ok lo sFee → TakerGuards dex pfl lq lo progId sFee →
      TakerFrameU d m p (AccountView.dataPtr lq) (AccountView.keyPtr mkt))
    (h : liqTail dex mkt pfl tokProg progId n shortfall 1 side rawClose curSlot mid freshCtx slotIdx sFee = .ok () sPost) :
    ∃ lq : AccountView, AccountView.nextCursor tokProg sFee = .ok lq sFee ∧
      (MktGlobalInv (Market.read sFee m) → DexBucketsConserved (Dex.read sFee d) →
        GSum sFee p → GSum sFee (AccountView.dataPtr lq) →
        MktGlobalInv (Market.read sPost m) ∧ DexBucketsConserved (Dex.read sPost d) ∧
        mktFrozenFields (Market.read sPost m) = mktFrozenFields (Market.read sFee m) ∧
        (Dex.read sPost d).quoteMint = (Dex.read sFee d).quoteMint ∧
        (Dex.read sPost d).vaultPda = (Dex.read sFee d).vaultPda ∧
        (Dex.read sPost d).vaultBalance = (Dex.read sFee d).vaultBalance ∧
        GSum sPost p ∧ GSum sPost (AccountView.dataPtr lq)) ∧
      MemStackOr sFee sPost (fun x => PflFoot d m p x ∨ PflFoot d m (AccountView.dataPtr lq) x) ∧
      StackStep sFee sPost (56 + 40 + 192 + 40) := by
  obtain ⟨lq, hlq, hu, hk, hst, hgp, hgq⟩ :=
    mode1_id_frame_gsum pf hi dex mkt pfl tokProg progId n shortfall side rawClose curSlot mid freshCtx hd hm hp hSp hTk h
  refine ⟨lq, hlq, fun hI hC gp gq => ?_, hu.2.2.2, hst⟩
  obtain ⟨a, b, c, e, f⟩ := hk hI hC
  exact ⟨a, b, c, e, f, hu.2.2.1, hgp hAv gp, hgq hI hC gq⟩

/-- **`liqTail` (either mode), unconditional.** `DMId` and `vaultBalance` of the victim triple are kept, the victim's
    guarded sum is transported, and: for `mode = 1` the full two-portfolio `Mode1Out` (taker `DMId`, footprint in the
    victim ∪ taker data), for `mode ≠ 1` the `Dex` record is untouched and writes stay in `{dex, mkt, victim}`. -/
theorem liqTail_id_frame_gsum {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (dex mkt pfl tokProg : AccountView) (progId : Ptr) (n shortfall : UInt64) (mode side : UInt8)
    (rawClose curSlot mid freshCtx : UInt64) {sFee sPost : SvmState}
    (hd : AccountView.dataPtr dex = d) (hm : AccountView.dataPtr mkt = m) (hp : AccountView.dataPtr pfl = p)
    (hSp : StackRoom sFee (56 + 40 + 192 + 40))
    (hTk : ∀ lq lo : AccountView, AccountView.nextCursor tokProg sFee = .ok lq sFee →
      AccountView.nextCursor lq sFee = .ok lo sFee → TakerGuards dex pfl lq lo progId sFee →
      TakerFrameU d m p (AccountView.dataPtr lq) (AccountView.keyPtr mkt))
    (h : liqTail dex mkt pfl tokProg progId n shortfall mode side rawClose curSlot mid freshCtx slotIdx sFee = .ok () sPost) :
    DMId sFee sPost d m p ∧ (Dex.read sPost d).vaultBalance = (Dex.read sFee d).vaultBalance ∧
      ((Leg.read sFee (legPtrAt p slotIdx)).active ≠ 0 → GSum sFee p → GSum sPost p) ∧ StackStep sFee sPost (56 + 40 + 192 + 40) ∧
      (mode = 1 → ∃ lq : AccountView, AccountView.nextCursor tokProg sFee = .ok lq sFee ∧
        Mode1Out d m p (AccountView.dataPtr lq) slotIdx sFee sPost) ∧
      (mode ≠ 1 → Dex.read sPost d = Dex.read sFee d ∧ MemStackOr sFee sPost (PflFoot d m p)) := by
  by_cases hmode : mode = 1
  · subst hmode
    obtain ⟨lq, hlq, hO⟩ := mode1_id_frame_gsum pf hi dex mkt pfl tokProg progId n shortfall side rawClose curSlot mid
      freshCtx hd hm hp hSp hTk h
    exact ⟨hO.1.1, hO.1.2.2.1, hO.2.2.2.1, hO.2.2.1, fun _ => ⟨lq, hlq, hO⟩, fun hne => absurd rfl hne⟩
  · rw [liqTail_mode0 dex mkt pfl tokProg progId n shortfall mode side rawClose curSlot mid freshCtx slotIdx hmode] at h
    simp only [hm, hp] at h
    obtain ⟨d0, hD0, hW0, st0, g0⟩ :=
      mode0_id_frame_gsum pf hi side rawClose curSlot (hSp.mono (by omega)) h
    exact ⟨d0, by rw [hD0], g0, StackStep.mono' st0 (by omega), fun h1 => absurd h1 hmode, fun _ => ⟨hD0, hW0⟩⟩

/-! ### Named `_id` / `_frame` / `_gsum` projections -/

theorem creditLegRaw_id {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64} (hi : slot.toNat < 8) {side : UInt8}
    {rawAdd cur : UInt64} {s s' : SvmState} (hSp : StackRoom s 40)
    (h : creditLegRaw m p slot side rawAdd cur s = .ok () s') :
    DMId s s' d m p ∧ (Leg.read s' (legPtrAt p slot)).active = (Leg.read s (legPtrAt p slot)).active ∧
      StackStep s s' 40 :=
  let r := (credit_idk pf hi side rawAdd cur).run (fun _ => hSp) h
  ⟨r.2.1, r.2.2, r.1⟩

theorem creditLegRaw_frame {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64} (hi : slot.toNat < 8) {side : UInt8}
    {rawAdd cur : UInt64} {s s' : SvmState} (hSp : StackRoom s 40)
    (h : creditLegRaw m p slot side rawAdd cur s = .ok () s') :
    Dex.read s' d = Dex.read s d ∧ K2 d m s s' ∧ MemStackOr s s' (PflFoot d m p) ∧ StackStep s s' 40 := by
  have k := creditLegRaw_preserves_inv pf hi s s' hSp h
  exact ⟨k.2.1, K2.of_pfl k, k.2.2.2, creditLegRaw_stack pf hi s s' hSp h⟩

theorem debitLegRaw_id {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64} (hi : slot.toNat < 8)
    {rawSub cur : UInt64} {s s' : SvmState} (hSp : StackRoom s 40)
    (h : debitLegRaw m p slot rawSub cur s = .ok () s') :
    DMId s s' d m p ∧ (Leg.read s' (legPtrAt p slot)).active = (Leg.read s (legPtrAt p slot)).active ∧
      StackStep s s' 40 :=
  let r := (debit_idk pf hi rawSub cur).run (fun _ => hSp) h
  ⟨r.2.1, r.2.2, r.1⟩

theorem debitLegRaw_frame {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64} (hi : slot.toNat < 8)
    {rawSub cur : UInt64} {s s' : SvmState} (hSp : StackRoom s 40)
    (h : debitLegRaw m p slot rawSub cur s = .ok () s') :
    Dex.read s' d = Dex.read s d ∧ K2 d m s s' ∧ MemStackOr s s' (PflFoot d m p) ∧ StackStep s s' 40 := by
  have k := debitLegRaw_preserves_inv pf hi s s' hSp h
  exact ⟨k.2.1, K2.of_pfl k, k.2.2.2, debitLegRaw_stack pf hi s s' hSp h⟩

theorem findOrAllocLegSlot_id {d m p : Ptr} (pf : PFrame d m p) {mktKey : Ptr}
    (hK : spansDisjoint mktKey 32 p PflOff.size) (hKnw : mktKey.toNat + 32 ≤ 2 ^ 64)
    {mid slot : UInt64} {s s' : SvmState} (h : findOrAllocLegSlot p mktKey mid s = .ok slot s') :
    slot.toNat < 8 ∧ DMId s s' d m p ∧ (Leg.read s' (legPtrAt p slot)).active ≠ 0 := by
  obtain ⟨h8, hA, hD, hM, hH, -⟩ := findOrAllocLegSlot_spec' pf hK hKnw s s' h
  exact ⟨h8, dmid_of_reads hD hM hH, hA⟩

theorem findOrAllocLegSlot_frame {d m p : Ptr} (pf : PFrame d m p) {mktKey : Ptr}
    (hK : spansDisjoint mktKey 32 p PflOff.size) (hKnw : mktKey.toNat + 32 ≤ 2 ^ 64)
    {mid slot : UInt64} {s s' : SvmState} (h : findOrAllocLegSlot p mktKey mid s = .ok slot s') :
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧ MemStackOr s s' (PflFoot d m p) ∧
      s'.stackSp = s.stackSp := by
  obtain ⟨-, -, hD, hM, -, hW, -⟩ := findOrAllocLegSlot_spec' pf hK hKnw s s' h
  exact ⟨hD, hM, hW, findOrAllocLegSlot_sp _ _ _ _ _ _ h⟩

theorem findOrAllocLegSlot_gsum {d m p : Ptr} (pf : PFrame d m p) {mktKey : Ptr}
    (hK : spansDisjoint mktKey 32 p PflOff.size) (hKnw : mktKey.toNat + 32 ≤ 2 ^ 64)
    {mid slot : UInt64} {s s' : SvmState} (h : findOrAllocLegSlot p mktKey mid s = .ok slot s') :
    GSum s p → GSum s' p :=
  (findOrAllocLegSlot_spec' pf hK hKnw s s' h).2.2.2.2.2.2

/-- Shape of the fee block: either `liqFee = 0` and nothing happens, or the pre-CPI stores reach some `sD` with the
    property `Q sD`, and the remaining action is exactly the vault-signed SPL transfer. -/
def FeeStep (liqFee : UInt64) (t1 t2 t3 t4 t5 : Ptr) (d : Ptr) (s sF : SvmState) (Q : SvmState → Prop) : Prop :=
  (liqFee = 0 ∧ sF = s) ∨
  (0 < liqFee.toNat ∧ ∃ sD : SvmState, Q sD ∧
    LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 liqFee (Dex.read s d).decimals TAG_DEX_VAULT t5
      (Dex.read s d).vaultBump sD = .ok () sF)

theorem FeeStep.map {liqFee : UInt64} {t1 t2 t3 t4 t5 d : Ptr} {s sF : SvmState} {Q R : SvmState → Prop}
    (h : FeeStep liqFee t1 t2 t3 t4 t5 d s sF Q) (hQR : ∀ x, Q x → R x) :
    FeeStep liqFee t1 t2 t3 t4 t5 d s sF R := by
  rcases h with h | ⟨hp, x, hx, hc⟩
  · exact Or.inl h
  · exact Or.inr ⟨hp, x, hQR x hx, hc⟩

theorem liqFeeBlock_feeStep {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (freeCap legLock liqFee : UInt64) (t1 t2 t3 t4 t5 : Ptr) {s sF : SvmState}
    (hH : (PortfolioHeader.read s p).capital = freeCap) (hL : (Leg.read s (legPtrAt p slotIdx)).lockedMm = legLock)
    (hLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (h : liqFeeBlock d p (legPtrAt p slotIdx) freeCap legLock liqFee t1 t2 t3 t4 t5 s = .ok () sF) :
    FeeStep liqFee t1 t2 t3 t4 t5 d s sF (fun sD =>
      DMId s sD d m p ∧ Dex.read sD d = feeDex (Dex.read s d) liqFee ∧ Market.read sD m = Market.read s m ∧
      (Leg.read sD (legPtrAt p slotIdx)).active = (Leg.read s (legPtrAt p slotIdx)).active ∧
      MemStackOr s sD (PflFoot d m p) ∧ sD.stackSp = s.stackSp ∧
      (Dex.read sD d).totalCapital.toNat + liqFee.toNat = (Dex.read s d).totalCapital.toNat ∧
      (Dex.read sD d).vaultBalance.toNat + liqFee.toNat = (Dex.read s d).vaultBalance.toNat ∧
      ((Leg.read s (legPtrAt p slotIdx)).active ≠ 0 → GSum s p → GSum sD p) ∧
      (PortfolioHeader.read sD p).totalLockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat =
        (PortfolioHeader.read s p).totalLockedMm.toNat ∧
      (Leg.read sD (legPtrAt p slotIdx)).lockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat =
        legLock.toNat) := by
  rcases liqFeeBlock_id_frame_gsum pf hi freeCap legLock liqFee t1 t2 t3 t4 t5 hH hL hLe h with
    h0 | ⟨hp, sD, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, hc⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hp, sD, ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩, hc⟩

/-- `liqFeeBlock_id`: market / victim `magic` and `dex` kept, `quoteMint` / `vaultPda` kept, the victim leg's
    `active` flag kept. -/
theorem liqFeeBlock_id {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (freeCap legLock liqFee : UInt64) (t1 t2 t3 t4 t5 : Ptr) {s sF : SvmState}
    (hH : (PortfolioHeader.read s p).capital = freeCap) (hL : (Leg.read s (legPtrAt p slotIdx)).lockedMm = legLock)
    (hLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (h : liqFeeBlock d p (legPtrAt p slotIdx) freeCap legLock liqFee t1 t2 t3 t4 t5 s = .ok () sF) :
    FeeStep liqFee t1 t2 t3 t4 t5 d s sF (fun sD =>
      DMId s sD d m p ∧ (Dex.read sD d).quoteMint = (Dex.read s d).quoteMint ∧
      (Dex.read sD d).vaultPda = (Dex.read s d).vaultPda ∧
      (Leg.read sD (legPtrAt p slotIdx)).active = (Leg.read s (legPtrAt p slotIdx)).active) :=
  (liqFeeBlock_feeStep pf hi freeCap legLock liqFee t1 t2 t3 t4 t5 hH hL hLe h).map fun _ hq =>
    ⟨hq.1, by rw [hq.2.1]; rfl, by rw [hq.2.1]; rfl, hq.2.2.2.1⟩

/-- `liqFeeBlock_frame`: only `{dex, mkt, victim}` data changes, `vaultBalance` and `totalCapital` both drop by
    `liqFee`, the market record is unchanged, the stack pointer is unchanged. -/
theorem liqFeeBlock_frame {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (freeCap legLock liqFee : UInt64) (t1 t2 t3 t4 t5 : Ptr) {s sF : SvmState}
    (hH : (PortfolioHeader.read s p).capital = freeCap) (hL : (Leg.read s (legPtrAt p slotIdx)).lockedMm = legLock)
    (hLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (h : liqFeeBlock d p (legPtrAt p slotIdx) freeCap legLock liqFee t1 t2 t3 t4 t5 s = .ok () sF) :
    FeeStep liqFee t1 t2 t3 t4 t5 d s sF (fun sD =>
      MemStackOr s sD (PflFoot d m p) ∧ sD.stackSp = s.stackSp ∧ Market.read sD m = Market.read s m ∧
      (Dex.read sD d).totalCapital.toNat + liqFee.toNat = (Dex.read s d).totalCapital.toNat ∧
      (Dex.read sD d).vaultBalance.toNat + liqFee.toNat = (Dex.read s d).vaultBalance.toNat) :=
  (liqFeeBlock_feeStep pf hi freeCap legLock liqFee t1 t2 t3 t4 t5 hH hL hLe h).map fun _ hq =>
    ⟨hq.2.2.2.2.1, hq.2.2.2.2.2.1, hq.2.2.1, hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.1⟩

/-- `liqFeeBlock_gsum`: the guarded locked-MM sum is kept (`totalLockedMm` and the leg's `lockedMm` both drop by
    `feeLock`). -/
theorem liqFeeBlock_gsum {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (freeCap legLock liqFee : UInt64) (t1 t2 t3 t4 t5 : Ptr) {s sF : SvmState}
    (hH : (PortfolioHeader.read s p).capital = freeCap) (hL : (Leg.read s (legPtrAt p slotIdx)).lockedMm = legLock)
    (hLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (h : liqFeeBlock d p (legPtrAt p slotIdx) freeCap legLock liqFee t1 t2 t3 t4 t5 s = .ok () sF) :
    FeeStep liqFee t1 t2 t3 t4 t5 d s sF (fun sD =>
      ((Leg.read s (legPtrAt p slotIdx)).active ≠ 0 → GSum s p → GSum sD p) ∧
      (PortfolioHeader.read sD p).totalLockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat =
        (PortfolioHeader.read s p).totalLockedMm.toNat ∧
      (Leg.read sD (legPtrAt p slotIdx)).lockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat =
        legLock.toNat) :=
  (liqFeeBlock_feeStep pf hi freeCap legLock liqFee t1 t2 t3 t4 t5 hH hL hLe h).map fun _ hq =>
    ⟨hq.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2⟩

end Percolator.Verify.TypedLiqId
