/-
  Percolator.Verify.TypedSimpleWire

  Typed `AccountDb` / `ChainTrace` handler preservation proofs for all 8 `Percolator.Core.SimpleOps`
  handlers over compiled `Percolator.Core.dispatch` (`CpiPolicyAgave` + `AgaveTxBounds`):
    - `initDex_pres`             (Op 0)
    - `createMarket_pres`        (Op 2)
    - `updateOracle_pres`        (Op 4)
    - `initPortfolio_pres`       (Op 5)
    - `startWindDown_pres`       (Op 14)
    - `resolveMarket_pres`       (Op 16, both `totalPosPnl ≠ 0` and `totalPosPnl = 0` dust sweep)
    - `closeAccount_pres`        (Op 19, portfolio + resolved market tombstoning)
    - `setPortfolioMatcher_pres` (Op 22, bind + clear)
    - `simpleOpsPres`            (discharges `Percolator.Verify.TypedChainComposition.SimpleOpsPres`)

  Pure Lean 4 kernel ONLY (`[propext, Classical.choice, Quot.sound]`), 0 `sorry`, 0 warnings.
-/
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedSimpleSpecs
import LeanSVM.Verify.CommitLift

namespace Percolator.Verify.TypedSimpleWire

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math
open Percolator Percolator.TypedAccounts Percolator.Core.SimpleOps
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedSimpleSpecs

/-! ## 1. `CpiHandlerFree` Bridge & Shared `AccountDb` Preservation Helpers -/

section CpiFree

private theorem cpiFree_pure {α : Type} (a : α) : CpiHandlerFree (Pure.pure a : SolanaM α) :=
  fun _ _ _ _ h => by cases h; rfl

private theorem cpiFree_solanaPure {α : Type} (a : α) : CpiHandlerFree (SolanaM.pure a) :=
  cpiFree_pure a

private theorem cpiFree_fail {α : Type} (e : UInt64) : CpiHandlerFree (SolanaM.fail (α := α) e) :=
  fun _ _ _ _ h => by cases h

private theorem cpiFree_require (c : Bool) (e : UInt64) : CpiHandlerFree (SolanaM.require c e) :=
  fun _ _ _ _ h => by unfold SolanaM.require at h; cases c <;> cases h; rfl

private theorem cpiFree_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : CpiHandlerFree m) (hf : ∀ a, CpiHandlerFree (f a)) : CpiHandlerFree (m >>= f) := by
  intro h2 s s' b h
  rcases (bind_ok_iff m f b s s').mp h with ⟨a, s1, h1, h2'⟩
  exact (bind_ok_iff m f b _ _).mpr ⟨a, { s1 with cpiHandler := h2 }, hm h2 s s1 a h1, hf a h2 s1 s' b h2'⟩

private theorem cpiFree_ite {α : Type} (p : Prop) [Decidable p] {a b : SolanaM α}
    (ha : CpiHandlerFree a) (hb : CpiHandlerFree b) : CpiHandlerFree (if p then a else b) := by
  split <;> assumption

private theorem cpiFree_dite {α : Type} (p : Prop) [Decidable p] {a : p → SolanaM α} {b : ¬ p → SolanaM α}
    (ha : ∀ h, CpiHandlerFree (a h)) (hb : ∀ h, CpiHandlerFree (b h)) :
    CpiHandlerFree (if h : p then a h else b h) := by
  split; exact ha ‹_›; exact hb ‹_›

private theorem cpiFree_cond {α : Type} (c : Bool) {t e : SolanaM α}
    (ht : CpiHandlerFree t) (he : CpiHandlerFree e) : CpiHandlerFree (if c then t else e) := by
  cases c <;> assumption

private theorem cpiFree_rawLoadU8 (p : Ptr) : CpiHandlerFree (rawLoadU8 p) :=
  fun _ _ _ _ h => by cases h; rfl
private theorem cpiFree_rawLoadU16 (p : Ptr) : CpiHandlerFree (rawLoadU16 p) :=
  fun _ _ _ _ h => by cases h; rfl
private theorem cpiFree_rawLoadU32 (p : Ptr) : CpiHandlerFree (rawLoadU32 p) :=
  fun _ _ _ _ h => by cases h; rfl
private theorem cpiFree_rawLoadU64 (p : Ptr) : CpiHandlerFree (rawLoadU64 p) :=
  fun _ _ _ _ h => by cases h; rfl
private theorem cpiFree_loadU8 (p o : UInt64) : CpiHandlerFree (loadU8 p o) := cpiFree_rawLoadU8 _
private theorem cpiFree_loadU16 (p o : UInt64) : CpiHandlerFree (loadU16 p o) := cpiFree_rawLoadU16 _
private theorem cpiFree_loadU32 (p o : UInt64) : CpiHandlerFree (loadU32 p o) := cpiFree_rawLoadU32 _
private theorem cpiFree_loadU64 (p o : UInt64) : CpiHandlerFree (loadU64 p o) := cpiFree_rawLoadU64 _

private theorem cpiFree_rawStoreU8 (p : Ptr) (v : UInt8) : CpiHandlerFree (rawStoreU8 p v) :=
  fun _ _ _ _ h => by cases h; rfl
private theorem cpiFree_rawStoreU16 (p : Ptr) (v : UInt16) : CpiHandlerFree (rawStoreU16 p v) :=
  fun _ _ _ _ h => by cases h; rfl
private theorem cpiFree_rawStoreU32 (p : Ptr) (v : UInt32) : CpiHandlerFree (rawStoreU32 p v) :=
  fun _ _ _ _ h => by cases h; rfl
private theorem cpiFree_rawStoreU64 (p : Ptr) (v : UInt64) : CpiHandlerFree (rawStoreU64 p v) :=
  fun _ _ _ _ h => by cases h; rfl
private theorem cpiFree_storeU8 (p o : UInt64) (v : UInt8) : CpiHandlerFree (storeU8 p o v) := cpiFree_rawStoreU8 _ _
private theorem cpiFree_storeU16 (p o : UInt64) (v : UInt16) : CpiHandlerFree (storeU16 p o v) := cpiFree_rawStoreU16 _ _
private theorem cpiFree_storeU32 (p o : UInt64) (v : UInt32) : CpiHandlerFree (storeU32 p o v) := cpiFree_rawStoreU32 _ _
private theorem cpiFree_storeU64 (p o v : UInt64) : CpiHandlerFree (storeU64 p o v) := cpiFree_rawStoreU64 _ _

private theorem cpiFree_stackAlloc (n : UInt64) : CpiHandlerFree (stackAlloc n) :=
  fun _ _ _ _ h => by cases h; rfl

private theorem writeU8_with_cpi (s : SvmState) (p : UInt64) (v : UInt8) (h2 : VerifyCpiHandler) :
    ({ s with cpiHandler := h2 }).writeU8 p v = { s.writeU8 p v with cpiHandler := h2 } := rfl

private theorem writeU16_with_cpi (s : SvmState) (p : UInt64) (v : UInt16) (h2 : VerifyCpiHandler) :
    ({ s with cpiHandler := h2 }).writeU16 p v = { s.writeU16 p v with cpiHandler := h2 } := by
  cases s; unfold SvmState.writeU16; rw [writeU8_with_cpi, writeU8_with_cpi]; rfl

private theorem writeU32_with_cpi (s : SvmState) (p : UInt64) (v : UInt32) (h2 : VerifyCpiHandler) :
    ({ s with cpiHandler := h2 }).writeU32 p v = { s.writeU32 p v with cpiHandler := h2 } := by
  cases s; unfold SvmState.writeU32; rw [writeU16_with_cpi, writeU16_with_cpi]; rfl

private theorem writeU64_with_cpi (s : SvmState) (p v : UInt64) (h2 : VerifyCpiHandler) :
    ({ s with cpiHandler := h2 }).writeU64 p v = { s.writeU64 p v with cpiHandler := h2 } := by
  cases s; unfold SvmState.writeU64; rw [writeU32_with_cpi, writeU32_with_cpi]; rfl

private theorem cpiFree_sysGetClock (outPtr : UInt64) : CpiHandlerFree (sysGetClock outPtr) := by
  intro h2 s s' rc h
  unfold sysGetClock at h ⊢
  by_cases h0 : outPtr == 0
  · simp only [h0, ↓reduceIte] at h ⊢; cases h; rfl
  · have h0f : (outPtr == 0) = false := Bool.eq_false_iff.mpr h0
    by_cases h1 : decide (outPtr.toNat ≥ ACC_MEM_LO.toNat) || outPtr.toNat % 8 != 0
    · simp only [h0f, h1, Bool.false_eq_true, ↓reduceIte] at h; cases h
    · have h1f : (decide (outPtr.toNat ≥ ACC_MEM_LO.toNat) || outPtr.toNat % 8 != 0) = false :=
        Bool.eq_false_iff.mpr h1
      simp only [h0f, h1f, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases h
      simp only [writeU64_with_cpi]

private theorem cpiFree_getClock (outPtr : UInt64) : CpiHandlerFree (getClock outPtr) :=
  cpiFree_sysGetClock outPtr

private theorem cpiFree_getClockSlot : CpiHandlerFree Percolator.Core.Kernels.getClockSlot :=
  cpiFree_bind (cpiFree_stackAlloc 40) fun _ =>
    cpiFree_bind (cpiFree_getClock _) fun _ =>
      cpiFree_bind (cpiFree_require _ _) fun _ => cpiFree_loadU64 _ _

private theorem cpiFree_checkedAdd64 (a b : UInt64) : CpiHandlerFree (checkedAdd64 a b) :=
  cpiFree_bind (cpiFree_require _ _) fun _ => cpiFree_pure _

private theorem cpiFree_checkedSub64 (a b err : UInt64) : CpiHandlerFree (checkedSub64 a b err) :=
  cpiFree_bind (cpiFree_require _ _) fun _ => cpiFree_pure _

private theorem cpiFree_checkedMul64 (a b : UInt64) : CpiHandlerFree (checkedMul64 a b) :=
  cpiFree_ite _ (cpiFree_pure _) (cpiFree_bind (cpiFree_require _ _) fun _ => cpiFree_pure _)

private theorem cpiFree_addU64At (p o d : UInt64) : CpiHandlerFree (addU64At p o d) :=
  cpiFree_bind (cpiFree_loadU64 p o) fun _ =>
    cpiFree_bind (cpiFree_checkedAdd64 _ _) fun _ =>
      cpiFree_bind (cpiFree_storeU64 p o _) fun _ => cpiFree_pure _

private theorem cpiFree_subU64At (p o d err : UInt64) : CpiHandlerFree (subU64At p o d err) :=
  cpiFree_bind (cpiFree_loadU64 p o) fun _ =>
    cpiFree_bind (cpiFree_checkedSub64 _ _ _) fun _ =>
      cpiFree_bind (cpiFree_storeU64 p o _) fun _ => cpiFree_pure _

private theorem cpiFree_pubkeyEq (p1 p2 : Ptr) : CpiHandlerFree (pubkeyEq p1 p2) := by
  unfold pubkeyEq
  exact cpiFree_bind (cpiFree_rawLoadU64 _) fun _ =>
  cpiFree_bind (cpiFree_rawLoadU64 _) fun _ =>
  cpiFree_ite _ (cpiFree_pure _) (
    cpiFree_bind (cpiFree_rawLoadU64 _) fun _ =>
    cpiFree_bind (cpiFree_rawLoadU64 _) fun _ =>
    cpiFree_ite _ (cpiFree_pure _) (
      cpiFree_bind (cpiFree_rawLoadU64 _) fun _ =>
      cpiFree_bind (cpiFree_rawLoadU64 _) fun _ =>
      cpiFree_ite _ (cpiFree_pure _) (
        cpiFree_bind (cpiFree_rawLoadU64 _) fun _ =>
        cpiFree_bind (cpiFree_rawLoadU64 _) fun _ => cpiFree_pure _)))

private theorem cpiFree_pubkeyCopy (dst src : Ptr) : CpiHandlerFree (pubkeyCopy dst src) :=
  cpiFree_bind (cpiFree_rawLoadU64 _) fun _ =>
  cpiFree_bind (cpiFree_rawStoreU64 _ _) fun _ =>
  cpiFree_bind (cpiFree_rawLoadU64 _) fun _ =>
  cpiFree_bind (cpiFree_rawStoreU64 _ _) fun _ =>
  cpiFree_bind (cpiFree_rawLoadU64 _) fun _ =>
  cpiFree_bind (cpiFree_rawStoreU64 _ _) fun _ =>
  cpiFree_bind (cpiFree_rawLoadU64 _) fun _ => cpiFree_rawStoreU64 _ _

private theorem cpiFree_requireKeyEq (p1 p2 err : Ptr) : CpiHandlerFree (requireKeyEq p1 p2 err) :=
  cpiFree_bind (cpiFree_pubkeyEq p1 p2) fun _ => cpiFree_require _ err

private theorem cpiFree_requireKeyNe (p1 p2 err : Ptr) : CpiHandlerFree (requireKeyNe p1 p2 err) :=
  cpiFree_bind (cpiFree_pubkeyEq p1 p2) fun _ => cpiFree_require _ err

private theorem cpiFree_pubkeyIsZero (p : Ptr) : CpiHandlerFree (Percolator.Core.Kernels.pubkeyIsZero p) :=
  cpiFree_bind (cpiFree_loadU64 p 0) fun _ =>
  cpiFree_bind (cpiFree_loadU64 p 8) fun _ =>
  cpiFree_bind (cpiFree_loadU64 p 16) fun _ =>
  cpiFree_bind (cpiFree_loadU64 p 24) fun _ => cpiFree_pure _

private theorem bool_rec_split {P : Prop} {α : Type}
    (f : Bool.Reflects false P → α) (t : Bool.Reflects true P → α)
    (b : Bool) (hb : b.Reflects P) (Q : α → Prop)
    (hf : ∀ h, Q (f h)) (ht : ∀ h, Q (t h)) :
    Q (Bool.rec (motive := fun x => x.Reflects P → α) f t b hb) := by
  cases b
  · exact hf hb
  · exact ht hb

private theorem cpiFree_mulDiv64 (a b denom : UInt64) : CpiHandlerFree (Math.mulDiv64 a b denom) := by
  unfold Math.mulDiv64
  refine cpiFree_bind (cpiFree_require _ _) fun _ =>
    cpiFree_cond _ (cpiFree_pure _) (cpiFree_ite _ (cpiFree_pure _)
      (cpiFree_bind (cpiFree_stackAlloc 8) fun outBuf => cpiFree_bind ?_ fun _ => cpiFree_rawLoadU64 outBuf))
  conv => arg 1; whnf
  refine bool_rec_split (α := SolanaM Unit) (Q := CpiHandlerFree) _ _ _ _ ?_ ?_
  · intro _
    exact cpiFree_bind (cpiFree_require _ _) fun _ => cpiFree_rawStoreU64 _ _
  · intro _
    exact cpiFree_rawStoreU64 _ _

private theorem cpiFree_mulDiv64Ceil (a b denom : UInt64) : CpiHandlerFree (Math.mulDiv64Ceil a b denom) := by
  unfold Math.mulDiv64Ceil
  exact cpiFree_bind (cpiFree_require _ _) fun _ =>
    cpiFree_cond _ (cpiFree_pure _)
      (cpiFree_bind (cpiFree_mulDiv64 a b denom) fun _ =>
        cpiFree_ite _ (cpiFree_ite _ (cpiFree_pure _) (cpiFree_checkedAdd64 _ _))
          (cpiFree_ite _ (cpiFree_pure _) (cpiFree_checkedAdd64 _ _)))

private theorem cpiFree_nextCursor (acc : AccountView) : CpiHandlerFree (AccountView.nextCursor acc) := by
  unfold AccountView.nextCursor
  exact cpiFree_bind (cpiFree_rawLoadU8 _) fun _ =>
    cpiFree_ite _ (cpiFree_bind (cpiFree_rawLoadU64 _) fun _ => cpiFree_pure _) (cpiFree_pure _)

private theorem cpiFree_skipAccounts (rem : UInt64) (cursor : Ptr) :
    CpiHandlerFree (Input.skipAccounts cursor rem) := by
  suffices aux : ∀ (n : Nat) (r : UInt64) (c : Ptr), r.toNat = n → CpiHandlerFree (Input.skipAccounts c r) from
    aux rem.toNat rem cursor rfl
  intro n
  induction n with
  | zero =>
    intro r c hr
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    rw [Input.skipAccounts]; simp only [hr0, ↓reduceDIte]; exact cpiFree_pure _
  | succ k ih =>
    intro r c hr
    have hrne : r ≠ 0 := fun h => by rw [h] at hr; cases hr
    rw [Input.skipAccounts]; simp only [hrne, ↓reduceDIte]
    refine cpiFree_bind (cpiFree_nextCursor c) fun nxt => ih (r - 1) nxt ?_
    have h1 : (1 : UInt64).toNat = 1 := rfl
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega

private theorem cpiFree_zeroWordsLoop (nWords : UInt64) (base off : Ptr) :
    CpiHandlerFree (Percolator.Core.Kernels.zeroWordsLoop base off nWords) := by
  suffices aux : ∀ (n : Nat) (nw o : UInt64), nw.toNat = n →
      CpiHandlerFree (Percolator.Core.Kernels.zeroWordsLoop base o nw) from
    aux nWords.toNat nWords off rfl
  intro n
  induction n with
  | zero =>
    intro nw o hnw
    have h0 : nw = 0 := UInt64.toNat_inj.mp hnw
    rw [Percolator.Core.Kernels.zeroWordsLoop]; simp only [h0, beq_self_eq_true, ↓reduceDIte]; exact cpiFree_pure _
  | succ k ih =>
    intro nw o hnw
    have hne : (nw == 0) = false := beq_false_of_ne (fun h => by rw [h] at hnw; cases hnw)
    rw [Percolator.Core.Kernels.zeroWordsLoop]; simp only [hne, Bool.false_eq_true, ↓reduceDIte]
    refine cpiFree_bind (cpiFree_storeU64 _ _ _) fun _ => ih (nw - 1) (o + 8) ?_
    have h1 : (1 : UInt64).toNat = 1 := rfl
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega

private theorem cpiFree_zeroWordsRun (base nWords : UInt64) :
    CpiHandlerFree (zeroWordsRun base nWords) := by
  suffices aux : ∀ (n : Nat) (nw o : UInt64), nw.toNat = n →
      CpiHandlerFree (CPI.zeroWords base o nw) from
    aux nWords.toNat nWords 0 rfl
  intro n
  induction n with
  | zero =>
    intro nw o hnw
    have h0 : nw = 0 := UInt64.toNat_inj.mp hnw
    rw [CPI.zeroWords]; simp only [h0, beq_self_eq_true, ↓reduceDIte]; exact cpiFree_pure _
  | succ k ih =>
    intro nw o hnw
    have hne : (nw == 0) = false := beq_false_of_ne (fun h => by rw [h] at hnw; cases hnw)
    rw [CPI.zeroWords]; simp only [hne, Bool.false_eq_true, ↓reduceDIte]
    refine cpiFree_bind (cpiFree_storeU64 _ _ _) fun _ => ih (nw - 1) (o + 8) ?_
    have h1 : (1 : UInt64).toNat = 1 := rfl
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega

private theorem cpiFree_checkAllLegsFlatLoop (pflData idx : UInt64) :
    CpiHandlerFree (Percolator.Core.Kernels.checkAllLegsFlatLoop pflData idx) := by
  suffices aux : ∀ (n : Nat) (i : UInt64), (MAX_LEGS - i).toNat = n →
      CpiHandlerFree (Percolator.Core.Kernels.checkAllLegsFlatLoop pflData i) from
    aux (MAX_LEGS - idx).toNat idx rfl
  intro n
  induction n with
  | zero =>
    intro i hn
    rw [Percolator.Core.Kernels.checkAllLegsFlatLoop]
    split
    · exact cpiFree_pure _
    · rename_i hlt
      have hltN : i.toNat < MAX_LEGS.toNat :=
        Nat.lt_of_not_ge (fun hc => hlt (UInt64.le_iff_toNat_le.mpr hc))
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hltN))] at hn
      omega
  | succ k ih =>
    intro i hn
    rw [Percolator.Core.Kernels.checkAllLegsFlatLoop]
    split
    · exact cpiFree_pure _
    · rename_i hlt
      refine cpiFree_bind (cpiFree_loadU8 _ _) fun _ =>
        cpiFree_bind (cpiFree_loadU8 _ _) fun _ =>
        cpiFree_bind (cpiFree_require _ _) fun _ => ih (i + 1) ?_
      have hltN : i.toNat < MAX_LEGS.toNat :=
        Nat.lt_of_not_ge (fun hc => hlt (UInt64.le_iff_toNat_le.mpr hc))
      have hmax : MAX_LEGS.toNat = 8 := rfl
      have hadd : (i + 1).toNat = i.toNat + 1 := by
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hle : i + 1 ≤ MAX_LEGS := UInt64.le_iff_toNat_le.mpr (by rw [hadd, hmax]; omega)
      have hlei : i ≤ MAX_LEGS := UInt64.le_iff_toNat_le.mpr (by rw [hmax]; omega)
      rw [UInt64.toNat_sub_of_le MAX_LEGS i hlei] at hn
      rw [UInt64.toNat_sub_of_le MAX_LEGS (i + 1) hle, hadd]; omega

private theorem cpiFree_checkOwned (a : AccountView) (p n : UInt64) : CpiHandlerFree (checkOwned a p n) :=
  cpiFree_bind (cpiFree_requireKeyEq _ _ _) fun _ =>
    cpiFree_bind (cpiFree_rawLoadU64 _) fun _ => cpiFree_require _ _

private theorem cpiFree_checkOwnedMagic (a : AccountView) (p n : UInt64) (m : UInt32) (e : UInt64) :
    CpiHandlerFree (checkOwnedMagic a p n m e) :=
  cpiFree_bind (cpiFree_checkOwned a p n) fun _ =>
    cpiFree_bind (cpiFree_rawLoadU32 _) fun _ => cpiFree_require _ _

private theorem cpiFree_checkUninitErr (a : AccountView) (e : UInt64) :
    CpiHandlerFree (checkUninitErr a e) :=
  cpiFree_bind (cpiFree_rawLoadU32 _) fun _ => cpiFree_require _ _

private theorem cpiFree_isWritable (a : AccountView) : CpiHandlerFree (AccountView.isWritable a) :=
  cpiFree_bind (cpiFree_rawLoadU8 _) fun _ => cpiFree_pure _

private theorem cpiFree_isSigner (a : AccountView) : CpiHandlerFree (AccountView.isSigner a) :=
  cpiFree_bind (cpiFree_rawLoadU8 _) fun _ => cpiFree_pure _

private theorem cpiFree_checkFresh (a : AccountView) (p n : UInt64) :
    CpiHandlerFree (AccountView.requireWritable a >>= fun _ => checkOwned a p n >>= fun _ => checkUninitErr a) :=
  cpiFree_bind (cpiFree_bind (cpiFree_isWritable a) fun _ => cpiFree_require _ _) fun _ =>
    cpiFree_bind (cpiFree_checkOwned a p n) fun _ => cpiFree_checkUninitErr a _

private theorem commitAcctsGo_with_cpi (allMetas : List TxAccMeta) (allSpecs : List SerializedAccSpec)
    (sPost : SvmState) (h2 : VerifyCpiHandler) (idx : Nat) (ms : List TxAccMeta)
    (ss : List SerializedAccSpec) (acc : Pubkey → Option ChainAcct) :
    commitAcctsGo allMetas allSpecs { sPost with cpiHandler := h2 } idx ms ss acc =
      commitAcctsGo allMetas allSpecs sPost idx ms ss acc := by
  induction ms generalizing idx ss acc with
  | nil => rfl
  | cons m ms ih =>
    cases ss with
    | nil => rfl
    | cons sp ss =>
      unfold commitAcctsGo
      split
      · exact ih (idx + 1) ss _
      · exact ih (idx + 1) ss _

private theorem handler_of_cpiFree {m : Ptr → SolanaM Unit} (hm : ∀ input, CpiHandlerFree (m input))
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hRun : m ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    m ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () { sPost with cpiHandler := defaultCpiHandler } ∧
    commitTx c metas signers { sPost with cpiHandler := defaultCpiHandler } = commitTx c metas signers sPost := by
  have h1 := hm ACC_MEM_LO defaultCpiHandler _ sPost () hRun
  have hsEq : { serializeTxWithCpi c metas signers ix progId hCpi with cpiHandler := defaultCpiHandler } =
      serializeTx c metas signers ix progId := by
    have hr := (serializeTx_resets_runtime c metas signers ix progId).2.2.1
    unfold serializeTxWithCpi
    cases hs : serializeTx c metas signers ix progId
    rw [hs] at hr; dsimp only at hr; subst hr; rfl
  rw [hsEq] at h1
  refine ⟨h1, ?_⟩
  unfold commitTx
  dsimp only
  congr 1
  exact commitAcctsGo_with_cpi _ _ sPost defaultCpiHandler _ _ _ _

end CpiFree

/-! ## 1b. Generic `AccountDb` / `StepFacts` Preservation Helpers -/

section Helpers

private theorem memStackOr_accMem {s0 s1 : SvmState} {W : UInt64 → Prop}
    (hMem : MemStackOr s0 s1 W) :
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x → s1.mem x = s0.mem x := fun x hx hNW =>
  hMem x fun h => h.elim (fun hSt => by
    have hLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    omega) hNW

private theorem disj_of_memStackOr_slots {c metas signers ix p k}
    (b : TxSlotBundle c metas signers ix p k) {R : UInt64 → Prop} {dirty : List Nat}
    (hSub : ∀ x, R x → ∃ (i : Fin k), i.val ∈ dirty ∧ b.nonDup i = true ∧
      inSlotFull (b.slotPtr i.val) (b.acct i).data.size x) :
    ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      (∀ i : Fin k, b.key i = (metas[j]'hj).key → i.val ∉ dirty) →
      ∀ x, inSlotHeaderOrData (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
        (c.acctOrEmpty (metas[j]'hj).key).data.size x → ¬ R x := by
  intro j hj hnd hNotDirty x hx hR
  obtain ⟨i, hi, hndi, hFullI⟩ := hSub x hR
  have hndi' := b.hNonDup i hndi
  have hNeKey : b.key i ≠ (metas[j]'hj).key := fun he => hNotDirty i he hi
  have hNeIdx : i.val ≠ j := fun heq => hNeKey (by
    change (metas[i.val]'(Nat.lt_of_lt_of_le i.isLt b.hLen)).key = (metas[j]'hj).key
    simp only [heq])
  have hDisj := serializeTx_nonDup_disj_slots c metas signers ix p b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) hj hNeIdx hndi' hnd
  have hIj := serializeTx_slot_info c metas signers ix p b.hB hj hnd
  have hFullJ := inSlotHeaderOrData_sub_inSlotFull hIj.2.1 hx
  unfold TxSlotBundle.slotPtr TxSlotBundle.specs TxSlotBundle.acct TxSlotBundle.key TxSlotBundle.accMeta at hFullI
  unfold inSlotFull inSpanNat at hFullI hFullJ
  rcases hDisj with h1 | h2 <;> omega

private theorem untouched_some_eq {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    {W : UInt64 → Prop} {DirtyKeys : Pubkey → Prop}
    (hB : AgaveTxBounds c metas signers ix)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x →
      sPost.mem x = (serializeTxWithCpi c metas signers ix progId hCpi).mem x)
    (hDisj : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ¬ DirtyKeys (metas[j]'hj).key →
      ∀ x : UInt64, inSlotHeaderOrData (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
        (c.acctOrEmpty (metas[j]'hj).key).data.size x → ¬ W x)
    {k : Pubkey} {a : ChainAcct} (hk : c.accts k = some a) (hClean : ¬ DirtyKeys k) :
    ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧
      a'.owner = a.owner ∧ a'.data = a.data ∧ a'.executable = a.executable :=
  commitTx_preserves_acct_outside_written_slots c metas signers ix progId hCpi sPost W k a hB hk
    hMem (fun j hj hnd hkj x hx =>
      hDisj j hj hnd (hkj ▸ hClean) x (by
        have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by
          unfold Chain.acctOrEmpty; rw [hkj, hk]
        rw [hOr]; exact hx))

private theorem untouched_none_size_zero {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    {W : UInt64 → Prop} {DirtyKeys : Pubkey → Prop}
    (hB : AgaveTxBounds c metas signers ix)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x →
      sPost.mem x = (serializeTxWithCpi c metas signers ix progId hCpi).mem x)
    (hDisj : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ¬ DirtyKeys (metas[j]'hj).key →
      ∀ x : UInt64, inSlotHeaderOrData (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
        (c.acctOrEmpty (metas[j]'hj).key).data.size x → ¬ W x)
    {k : Pubkey} (hk : c.accts k = none) (hClean : ¬ DirtyKeys k)
    {a' : ChainAcct} (hk' : (commitTx c metas signers sPost).accts k = some a') :
    a'.owner = Pubkey.zero ∧ a'.data.size = 0 :=
  commitTx_preserves_universal_acct_pred
    (fun k0 a => c.accts k0 = none → ¬ DirtyKeys k0 → a.owner = Pubkey.zero ∧ a.data.size = 0)
    (fun _ _ _ h hNone hCl => h hNone hCl)
    (fun _ _ _ _ => ⟨rfl, rfl⟩)
    c metas signers ix progId hCpi sPost W hB
    (fun k0 _ hSome hNone => by rw [hSome] at hNone; cases hNone)
    hMem
    (fun k0 j hj hkj hnd _ ⟨x, hx, hW⟩ _ hCl0 =>
      absurd hW (hDisj j hj hnd (hkj ▸ hCl0) x (hkj ▸ hx)))
    k a' hk' hk hClean

private theorem isDexAcct_of_eq {progId : Pubkey} {a a' : ChainAcct}
    (hO : a'.owner = a.owner) (hD : a'.data = a.data) (h : IsDexAcct progId a) : IsDexAcct progId a' :=
  ⟨hO.trans h.1, by rw [hD]; exact h.2.1, by unfold dexOf; rw [hD]; exact h.2.2⟩

private theorem isMktAcct_of_eq {progId : Pubkey} {a a' : ChainAcct}
    (hO : a'.owner = a.owner) (hD : a'.data = a.data) (h : IsMktAcct progId a) : IsMktAcct progId a' :=
  ⟨hO.trans h.1, by rw [hD]; exact h.2.1, by unfold mktOf; rw [hD]; exact h.2.2⟩

private theorem isPflAcct_of_eq {progId : Pubkey} {a a' : ChainAcct}
    (hO : a'.owner = a.owner) (hD : a'.data = a.data) (h : IsPflAcct progId a) : IsPflAcct progId a' :=
  ⟨hO.trans h.1, by rw [hD]; exact h.2.1, by unfold pflOf; rw [hD]; exact h.2.2⟩

private theorem isRetiredAcct_of_eq {progId : Pubkey} {a a' : ChainAcct}
    (hO : a'.owner = a.owner) (hD : a'.data = a.data) (h : IsRetiredAcct progId a) : IsRetiredAcct progId a' :=
  ⟨hO.trans h.1, by rw [hD]; exact h.2.1, by rw [hD]; exact h.2.2⟩

private theorem not_isMktAcct_of_sz0 {progId : Pubkey} {a : ChainAcct} (h : a.data.size = 0) :
    ¬ IsMktAcct progId a := fun hm => by
  have := hm.2.1; rw [h] at this; exact absurd this (by decide)

private theorem not_isPflAcct_of_sz0 {progId : Pubkey} {a : ChainAcct} (h : a.data.size = 0) :
    ¬ IsPflAcct progId a := fun hp => by
  have := hp.2.1; rw [h] at this; exact absurd this (by decide)

private theorem not_isDexAcct_of_sz0 {progId : Pubkey} {a : ChainAcct} (h : a.data.size = 0) :
    ¬ IsDexAcct progId a := fun hd => by
  have := hd.2.1; rw [h] at this; exact absurd this (by decide)

private theorem not_isRetiredAcct_of_sz0 {progId : Pubkey} {a : ChainAcct} (h : a.data.size = 0) :
    ¬ IsRetiredAcct progId a := fun hr => by
  have := hr.2.1; omega

private theorem spl_eq_of_data_eq {a a' : ChainAcct} (hO : a'.owner = a.owner) (hD : a'.data = a.data) :
    (a'.isInitSplTokenV1 ↔ a.isInitSplTokenV1) ∧ a'.splMint = a.splMint ∧
    a'.splOwner = a.splOwner ∧ a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splAmount = a.splAmount := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold ChainAcct.isInitSplTokenV1 ChainAcct.splState; rw [hO, hD]
  · unfold ChainAcct.splMint; rw [hD]
  · unfold ChainAcct.splOwner; rw [hD]
  · unfold ChainAcct.splDelegateOpt; rw [hD]
  · unfold ChainAcct.splAmount; rw [hD]

private theorem acctOrEmpty_some_eq {c : AccountDb} {k : Pubkey} {a : ChainAcct}
    (h : c.accts k = some a) : c.acctOrEmpty k = a := by
  unfold Chain.acctOrEmpty; rw [h]

private theorem dirtyKey_disj_of_bundle_slot {c metas signers ix p k}
    (b : TxSlotBundle c metas signers ix p k) (DirtyKeys : Pubkey → Prop)
    (W : UInt64 → Prop)
    (hSub : ∀ x, W x → ∃ i : Fin k, DirtyKeys (b.key i) ∧ b.nonDup i = true ∧
      inSpan (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size) x) :
    ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ¬ DirtyKeys (metas[j]'hj).key →
      ∀ x : UInt64, inSlotHeaderOrData (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
        (c.acctOrEmpty (metas[j]'hj).key).data.size x → ¬ W x := by
  intro j hj hnd hClean x hx hW
  obtain ⟨i, hDi, hndi, hIn⟩ := hSub x hW
  have hndi' := b.hNonDup i hndi
  have hneKey : b.key i ≠ (metas[j]'hj).key := fun h => hClean (h ▸ hDi)
  have hneIdx : i.val ≠ j := fun h => hneKey (by
    change (metas[i.val]'(Nat.lt_of_lt_of_le i.isLt b.hLen)).key = (metas[j]'hj).key
    simp only [h])
  have hDisj := serializeTx_nonDup_disj_slots c metas signers ix p b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) hj hneIdx hndi' hnd
  have hIi := serializeTx_slot_info c metas signers ix p b.hB (Nat.lt_of_lt_of_le i.isLt b.hLen) hndi'
  have hIj := serializeTx_slot_info c metas signers ix p b.hB hj hnd
  unfold TxSlotBundle.dataPtr TxSlotBundle.slotPtr TxSlotBundle.specs at hIn
  have hPDi := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i.val) (by
    have := hIi.2.1; omega)
  have hSzI : (UInt64.ofNat (b.acct i).data.size).toNat = (b.acct i).data.size := by
    have hs := b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
    have hSzEq : (b.acct i).data.size =
        (c.acctOrEmpty (metas[i.val]'(Nat.lt_of_lt_of_le i.isLt b.hLen)).key).data.size := rfl
    rw [hSzEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)]
  have hFullJ := inSlotHeaderOrData_sub_inSlotFull hIj.2.1 hx
  unfold inSpan at hIn
  unfold inSlotFull inSpanNat at hFullJ
  rw [hPDi, hSzI] at hIn
  change _ ≤ x.toNat ∧ x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i.val).toNat + 88 +
    (c.acctOrEmpty (metas[i.val]'(Nat.lt_of_lt_of_le i.isLt b.hLen)).key).data.size at hIn
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  rcases hDisj with h1 | h2 <;> omega

private theorem stepFacts_of_single_clean_slot {w : TypedWorld} {o : LiveOp}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hInv : w.Inv c)
    (DirtyKeys : Pubkey → Prop) (W : UInt64 → Prop)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x →
      sPost.mem x = (serializeTxWithCpi c metas signers ix w.progId hCpi).mem x)
    (hDisj : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ¬ DirtyKeys (metas[j]'hj).key →
      ∀ x : UInt64, inSlotHeaderOrData (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
        (c.acctOrEmpty (metas[j]'hj).key).data.size x → ¬ W x)
    (hNotDex : ¬ DirtyKeys w.dexKey)
    (hNotVault : ¬ DirtyKeys w.vaultKey)
    (hDirtyMkt : ∀ k a', DirtyKeys k → (commitTx c metas signers sPost).accts k = some a' →
      IsMktAcct w.progId a' → (mktOf a').dex = w.dexKey → MktGlobalInv (mktOf a'))
    (hDirtyPfl : ∀ k a', DirtyKeys k → (commitTx c metas signers sPost).accts k = some a' →
      IsPflAcct w.progId a' → (pflOf a').dex = w.dexKey → PflMmExact a')
    (hDirtyFrozenMkt : ∀ k a, DirtyKeys k → c.accts k = some a → IsMktAcct w.progId a →
      (mktOf a).dex = w.dexKey →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧
        ((IsMktAcct w.progId a' ∧ (mktOf a').dex = w.dexKey ∧ mktAuthKeys (mktOf a') = mktAuthKeys (mktOf a))
          ∨ IsRetiredAcct w.progId a'))
    (hDirtyFrozenRet : ∀ k a, DirtyKeys k → c.accts k = some a → IsRetiredAcct w.progId a →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ IsRetiredAcct w.progId a') :
    StepFacts w (.live o) c (commitTx c metas signers sPost) := by
  let c' := commitTx c metas signers sPost
  obtain ⟨dA, vA, hD, hDl, hVk, hBk, hV, hVi, hMint, hOwn, hDel, hBack, hMk, hPf⟩ := hInv
  obtain ⟨dA', hD', hDO, hDD, _⟩ := untouched_some_eq hB hMem hDisj hD hNotDex
  obtain ⟨vA', hV', hVO, hVD, _⟩ := untouched_some_eq hB hMem hDisj hV hNotVault
  have hDxl := isDexAcct_of_eq hDO hDD hDl
  have hDexEq : dexOf dA' = dexOf dA := by unfold dexOf; rw [hDD]
  have hSplEq := spl_eq_of_data_eq hVO hVD
  have hSb : w.splBal c' = w.splBal c := by
    unfold TypedWorld.splBal
    rw [acctOrEmpty_some_eq hV', acctOrEmpty_some_eq hV, hSplEq.2.2.2.2]
  have hVb : w.vaultBal c' = w.vaultBal c := by
    unfold TypedWorld.vaultBal
    rw [acctOrEmpty_some_eq hD', acctOrEmpty_some_eq hD, hDexEq]
  refine ⟨⟨dA', vA', hD', hDxl, by rw [hDexEq, hVk], by rw [hDexEq]; exact hBk,
      hV', hSplEq.1.mpr hVi, hSplEq.2.1.trans (hMint.trans (congrArg Dex.quoteMint hDexEq.symm)),
      hSplEq.2.2.1.trans hOwn, hSplEq.2.2.2.1.trans hDel,
      by rw [hDexEq, hSplEq.2.2.2.2]; exact hBack, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, by rw [hSb, hVb]; exact Nat.le_refl _, fun _ => Nat.le_of_eq hSb.symm⟩
  · intro k a' hk' hMl hMd
    by_cases hDk : DirtyKeys k
    · exact hDirtyMkt k a' hDk hk' hMl hMd
    · cases hk : c.accts k with
      | none => exact absurd hMl (not_isMktAcct_of_sz0 (untouched_none_size_zero hB hMem hDisj hk hDk hk').2)
      | some a =>
        obtain ⟨a1, hk1, hO1, hD1, _⟩ := untouched_some_eq hB hMem hDisj hk hDk
        rw [hk'] at hk1; cases hk1
        have hm1 : IsMktAcct w.progId a := isMktAcct_of_eq hO1.symm hD1.symm hMl
        have hmd1 : (mktOf a).dex = w.dexKey := by unfold mktOf; rw [← hD1]; exact hMd
        have hmEq : mktOf a' = mktOf a := by unfold mktOf; rw [hD1]
        rw [hmEq]; exact hMk k a hk hm1 hmd1
  · intro k a' hk' hPl hPd
    by_cases hDk : DirtyKeys k
    · exact hDirtyPfl k a' hDk hk' hPl hPd
    · cases hk : c.accts k with
      | none => exact absurd hPl (not_isPflAcct_of_sz0 (untouched_none_size_zero hB hMem hDisj hk hDk hk').2)
      | some a =>
        obtain ⟨a1, hk1, hO1, hD1, _⟩ := untouched_some_eq hB hMem hDisj hk hDk
        rw [hk'] at hk1; cases hk1
        have hp1 : IsPflAcct w.progId a := isPflAcct_of_eq hO1.symm hD1.symm hPl
        have hpd1 : (pflOf a).dex = w.dexKey := by unfold pflOf; rw [← hD1]; exact hPd
        have hPflEq : pflOf a' = pflOf a := by unfold pflOf; rw [hD1]
        have hLegEq : ∀ j, legOf a' j = legOf a j := fun j => by unfold legOf; rw [hD1]
        unfold PflMmExact TypedChainComposition.legSum at hPf ⊢
        rw [hPflEq]
        simpa only [hLegEq] using hPf k a hk hp1 hpd1
  · intro dA0 h0 _
    rw [hD] at h0; cases h0
    exact ⟨dA', hD', hDxl, congrArg Dex.quoteMint hDexEq, congrArg Dex.vaultPda hDexEq⟩
  · intro k a hk hMl hMd
    by_cases hDk : DirtyKeys k
    · exact hDirtyFrozenMkt k a hDk hk hMl hMd
    · obtain ⟨a', hk', hO, hD0, _⟩ := untouched_some_eq hB hMem hDisj hk hDk
      have hmEq : mktOf a' = mktOf a := by unfold mktOf; rw [hD0]
      exact ⟨a', hk', Or.inl ⟨isMktAcct_of_eq hO hD0 hMl, by rw [hmEq]; exact hMd, by rw [hmEq]⟩⟩
  · intro k a hk hRl
    by_cases hDk : DirtyKeys k
    · exact hDirtyFrozenRet k a hDk hk hRl
    · obtain ⟨a', hk', hO, hD0, _⟩ := untouched_some_eq hB hMem hDisj hk hDk
      exact ⟨a', hk', isRetiredAcct_of_eq hO hD0 hRl⟩

private theorem mkt_magic_eq_u32 (a : ChainAcct) : (mktOf a).magic = byteArrayReadU32 a.data 0 := by
  unfold mktOf Market.readBytes; rfl

private theorem pfl_magic_eq_u32 (a : ChainAcct) : (pflOf a).magic = byteArrayReadU32 a.data 0 := by
  unfold pflOf PortfolioHeader.readBytes; rfl

private theorem dex_magic_eq_u32 (a : ChainAcct) : (dexOf a).magic = byteArrayReadU32 a.data 0 := by
  unfold dexOf Dex.readBytes; rfl

private theorem not_isDexAcct_of_size_ne {p : Pubkey} {a : ChainAcct}
    (h : a.data.size ≠ Dex.size.toNat) : ¬ IsDexAcct p a := fun hd => h hd.2.1

private theorem not_isMktAcct_of_size_ne {p : Pubkey} {a : ChainAcct}
    (h : a.data.size ≠ Market.size.toNat) : ¬ IsMktAcct p a := fun hm => h hm.2.1

private theorem not_isPflAcct_of_size_ne {p : Pubkey} {a : ChainAcct}
    (h : a.data.size ≠ portfolioLayout.totalSize.toNat) : ¬ IsPflAcct p a := fun hp => h hp.2.1

private theorem not_isRetiredAcct_of_magic0 {p : Pubkey} {a : ChainAcct}
    (h : byteArrayReadU32 a.data 0 = 0) : ¬ IsRetiredAcct p a := fun hr => by
  have := hr.2.2; rw [h] at this; exact absurd this (by decide)

private theorem not_isRetiredAcct_of_mkt {p : Pubkey} {a : ChainAcct}
    (h : (mktOf a).magic = MAGIC_MARKET) : ¬ IsRetiredAcct p a := fun hr => by
  have h1 := hr.2.2; rw [← mkt_magic_eq_u32, h] at h1; exact absurd h1 (by decide)

private theorem not_isRetiredAcct_of_pfl {p : Pubkey} {a : ChainAcct}
    (h : (pflOf a).magic = MAGIC_PORTFOLIO) : ¬ IsRetiredAcct p a := fun hr => by
  have h1 := hr.2.2; rw [← pfl_magic_eq_u32, h] at h1; exact absurd h1 (by decide)

private theorem not_isRetiredAcct_of_dex {p : Pubkey} {a : ChainAcct}
    (h : (dexOf a).magic = MAGIC_DEX) : ¬ IsRetiredAcct p a := fun hr => by
  have h1 := hr.2.2; rw [← dex_magic_eq_u32, h] at h1; exact absurd h1 (by decide)

private theorem not_isMktAcct_of_retired {p : Pubkey} {a : ChainAcct}
    (h : IsRetiredAcct p a) : ¬ IsMktAcct p a := fun hm => not_isRetiredAcct_of_mkt hm.2.2 h

private theorem not_isPflAcct_of_retired {p : Pubkey} {a : ChainAcct}
    (h : IsRetiredAcct p a) : ¬ IsPflAcct p a := fun hp => not_isRetiredAcct_of_pfl hp.2.2 h

private theorem not_isDexAcct_of_retired {p : Pubkey} {a : ChainAcct}
    (h : IsRetiredAcct p a) : ¬ IsDexAcct p a := fun hd => not_isRetiredAcct_of_dex hd.2.2 h

private theorem inDirtyDataSlots_sub {c metas signers ix p k}
    (b : TxSlotBundle c metas signers ix p k) {i : Fin k}
    (nd : b.nonDup i = true) {sz : UInt64} {dirty : List Nat} (hi : i.val ∈ dirty)
    (hs : sz.toNat ≤ (b.acct i).data.size) {x : UInt64} (hx : inSpan (b.dataPtr i.val) sz x) :
    b.inDirtyDataSlots dirty x := by
  refine ⟨i, hi, nd, ?_⟩
  unfold inSpan at hx; unfold inSpanNat; omega

private theorem disj_of_inDirtyDataSlots {c metas signers ix p k}
    (b : TxSlotBundle c metas signers ix p k) (DirtyKeys : Pubkey → Prop)
    {dirty : List Nat} (hKey : ∀ i : Fin k, i.val ∈ dirty → DirtyKeys (b.key i)) :
    ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ¬ DirtyKeys (metas[j]'hj).key →
      ∀ x : UInt64, inSlotHeaderOrData (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
        (c.acctOrEmpty (metas[j]'hj).key).data.size x → ¬ b.inDirtyDataSlots dirty x :=
  fun j hj hnd hCl =>
    disj_of_memStackOr_slots b (dirty := dirty)
      (fun _ ⟨i, hi, hndI, hIn⟩ => ⟨i, hi, hndI, by
        have hIi := serializeTx_slot_info c metas signers ix p b.hB
          (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i hndI)
        unfold inSpanNat at hIn
        unfold TxSlotBundle.dataPtr TxSlotBundle.slotPtr TxSlotBundle.specs TxSlotBundle.acct TxSlotBundle.key TxSlotBundle.accMeta at hIn
        have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i.val)
          (by have := hIi.2.1; omega)
        unfold inSlotFull inSpanNat TxSlotBundle.slotPtr TxSlotBundle.specs TxSlotBundle.acct TxSlotBundle.key TxSlotBundle.accMeta
        omega⟩)
      j hj hnd (fun i heq hi => hCl (heq ▸ hKey i hi))

private theorem list_sum_zero_of_all_zero (l : List Nat) (h : ∀ x ∈ l, x = 0) : l.sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.sum_cons, h a (by simp), Nat.zero_add]
    exact ih fun x hx => h x (by simp [hx])

private theorem legSum_eq_of_slotListBytes_eq (f : Leg → UInt64) {a1 a2 : ChainAcct}
    (h : portfolioLayout.slotListBytes a1.data = portfolioLayout.slotListBytes a2.data) :
    TypedChainComposition.legSum f a1 = TypedChainComposition.legSum f a2 := by
  unfold TypedChainComposition.legSum
  exact congrArg List.sum <| List.map_congr_left fun j hj => by
    have hj8 : j < 8 := List.mem_range.mp hj
    have hjC : j < portfolioLayout.count.toNat := hj8
    have hLeg : legOf a1 j = legOf a2 j := by
      unfold legOf
      rw [← portfolioLayout.slotListBytes_getElem a1.data hjC,
          ← portfolioLayout.slotListBytes_getElem a2.data hjC]
      simp only [h]
    rw [hLeg]

private theorem structMemWrites_within {s t : SvmState} {base size off width : UInt64}
    (hv : SpanValid base size) (fit : off.toNat + width.toNat ≤ size.toNat)
    (h : StructMemWrites base [⟨off, width⟩] s t) :
    MemStackOr s t (inSpan base size) :=
  MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
    cases List.mem_singleton.mp hg
    exact hv.inSpan_sub fit hx) h

private theorem clock_frame {c m sg ix p k} (b : TxSlotBundle c m sg ix p k)
    {t : SvmState} {slot : UInt64} (h : Percolator.Core.Kernels.getClockSlot b.sPre = .ok slot t) :
    slot = b.sPre.slot ∧ MemStackOr b.sPre t (fun _ => False) := by
  have hClk : getClockSlotWithErr Err.invalidAccountData b.sPre = .ok slot t := by
    simpa only [Percolator.Core.Kernels.getClockSlot, getClockSlotWithErr, getClock, loadU64, u64_add_0] using h
  have hf := getClockSlotWithErr_preserves_bundle b (dirty := [])
    (MemStackOr.refl b.sPre _) (by change 41 ≤ STACK_MEM_HI.toNat; decide)
    (Nat.le_refl _) (by change STACK_MEM_HI.toNat % 8 = 0; decide) hClk
  exact ⟨hf.1, hf.2.2.2.2.2.1⟩

private theorem mktGlobalInv_of_status_winddown {m : Market} (hm : MktGlobalInv m) :
    MktGlobalInv { m with status := STATUS_WINDDOWN } :=
  ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, fun hs => by
    dsimp only at hs; exact absurd hs (by decide)⟩

end Helpers

local macro "step " h:ident " into " val:rcasesPat ", " st:rcasesPat ", " pf:rcasesPat : tactic =>
  `(tactic| rw [bind_ok_iff] at $h:ident <;>
    obtain ⟨$val:rcasesPat, $st:rcasesPat, $pf:rcasesPat, $h:ident⟩ := $h:ident)

/-! ## 1c. Remaining `CpiHandlerFree` Combinators -/

section MoreCpiFree

private theorem cpiFree_addU64AtErr (b o d err : UInt64) : CpiHandlerFree (addU64AtErr b o d err) := by
  unfold addU64AtErr
  refine cpiFree_ite _ (cpiFree_addU64At b o d)
    (cpiFree_bind (cpiFree_loadU64 b o) fun _ =>
      cpiFree_bind (cpiFree_require _ err) fun _ =>
      cpiFree_bind (cpiFree_storeU64 b o _) fun _ => cpiFree_pure _)

private theorem cpiFree_requireSigner (a : AccountView) : CpiHandlerFree (AccountView.requireSigner a) :=
  cpiFree_bind (cpiFree_isSigner a) fun _ => cpiFree_require _ _

private theorem cpiFree_requireWritable (a : AccountView) : CpiHandlerFree (AccountView.requireWritable a) :=
  cpiFree_bind (cpiFree_isWritable a) fun _ => cpiFree_require _ _

private theorem cpiFree_requireNonDup (a : AccountView) (e : UInt64) :
    CpiHandlerFree (AccountView.requireNonDup a e) :=
  cpiFree_bind (cpiFree_rawLoadU8 _) fun _ => cpiFree_require _ _

private theorem cpiFree_dataLen (a : AccountView) : CpiHandlerFree (AccountView.dataLen a) :=
  cpiFree_rawLoadU64 _

private theorem cpiFree_lamports (a : AccountView) : CpiHandlerFree (AccountView.lamports a) :=
  cpiFree_rawLoadU64 _

private theorem cpiFree_setLamports (a v : UInt64) : CpiHandlerFree (AccountView.setLamports a v) :=
  cpiFree_rawStoreU64 _ _

private theorem cpiFree_isNonDupAcc (a : AccountView) : CpiHandlerFree (isNonDupAcc a) :=
  cpiFree_bind (cpiFree_rawLoadU8 _) fun _ => cpiFree_pure _

private theorem cpiFree_resolveDup (a : AccountView) (p : UInt8) (pa : AccountView) (e : UInt64) :
    CpiHandlerFree (AccountView.resolveDup a p pa e) :=
  cpiFree_bind (cpiFree_rawLoadU8 _) fun _ =>
  cpiFree_ite _ (cpiFree_pure _) (cpiFree_bind (cpiFree_require _ _) fun _ => cpiFree_pure _)

private theorem cpiFree_checkTokenProg (a : AccountView) :
    CpiHandlerFree (Percolator.Core.Kernels.checkTokenProg a) :=
  cpiFree_bind (cpiFree_loadU64 _ _) fun _ => cpiFree_bind (cpiFree_require _ _) fun _ =>
  cpiFree_bind (cpiFree_loadU64 _ _) fun _ => cpiFree_bind (cpiFree_require _ _) fun _ =>
  cpiFree_bind (cpiFree_loadU64 _ _) fun _ => cpiFree_bind (cpiFree_require _ _) fun _ =>
  cpiFree_bind (cpiFree_loadU64 _ _) fun _ => cpiFree_require _ _

private theorem cpiFree_checkSysProg (a : AccountView) :
    CpiHandlerFree (Percolator.Core.Kernels.checkSysProg a) :=
  cpiFree_bind (cpiFree_pubkeyIsZero _) fun _ => cpiFree_require _ _

private theorem cpiFree_checkFundingCfg (cfg : UInt64) :
    CpiHandlerFree (Percolator.Core.Kernels.checkFundingCfg cfg) :=
  cpiFree_ite _ (cpiFree_require _ _) (cpiFree_pure _)

private theorem cpiFree_checkFreshAccount (a : AccountView) (p s : UInt64) :
    CpiHandlerFree (AccountView.requireWritable a >>= fun _ => checkOwned a p s >>= fun _ => checkUninitErr a) :=
  cpiFree_checkFresh a p s

private theorem cpiFree_numAccounts (i : Ptr) : CpiHandlerFree (Input.numAccounts i) :=
  cpiFree_rawLoadU64 _

private theorem cpiFree_parse1 (i : Ptr) : CpiHandlerFree (Input.parse1 i) := by
  unfold Input.parse1
  exact cpiFree_bind (cpiFree_numAccounts _) fun _ => cpiFree_bind (cpiFree_require _ _) fun _ =>
    cpiFree_bind (cpiFree_nextCursor _) fun _ => cpiFree_bind (cpiFree_skipAccounts _ _) fun _ =>
    cpiFree_bind (cpiFree_rawLoadU64 _) fun _ => cpiFree_pure _

private theorem cpiFree_parse2 (i : Ptr) : CpiHandlerFree (Input.parse2 i) := by
  unfold Input.parse2
  exact cpiFree_bind (cpiFree_numAccounts _) fun _ => cpiFree_bind (cpiFree_require _ _) fun _ =>
    cpiFree_bind (cpiFree_nextCursor _) fun _ => cpiFree_bind (cpiFree_nextCursor _) fun _ =>
    cpiFree_bind (cpiFree_skipAccounts _ _) fun _ =>
    cpiFree_bind (cpiFree_rawLoadU64 _) fun _ => cpiFree_pure _

private theorem cpiFree_parse3 (i : Ptr) : CpiHandlerFree (Input.parse3 i) := by
  unfold Input.parse3
  exact cpiFree_bind (cpiFree_numAccounts _) fun _ => cpiFree_bind (cpiFree_require _ _) fun _ =>
    cpiFree_bind (cpiFree_nextCursor _) fun _ => cpiFree_bind (cpiFree_nextCursor _) fun _ =>
    cpiFree_bind (cpiFree_nextCursor _) fun _ => cpiFree_bind (cpiFree_skipAccounts _ _) fun _ =>
    cpiFree_bind (cpiFree_rawLoadU64 _) fun _ => cpiFree_pure _

private theorem cpiFree_parse4 (i : Ptr) : CpiHandlerFree (Input.parse4 i) := by
  unfold Input.parse4
  exact cpiFree_bind (cpiFree_numAccounts _) fun _ => cpiFree_bind (cpiFree_require _ _) fun _ =>
    cpiFree_bind (cpiFree_nextCursor _) fun _ => cpiFree_bind (cpiFree_nextCursor _) fun _ =>
    cpiFree_bind (cpiFree_nextCursor _) fun _ => cpiFree_bind (cpiFree_nextCursor _) fun _ =>
    cpiFree_bind (cpiFree_skipAccounts _ _) fun _ =>
    cpiFree_bind (cpiFree_rawLoadU64 _) fun _ => cpiFree_pure _

private theorem cpiFree_parse6 (i : Ptr) : CpiHandlerFree (Input.parse6 i) := by
  unfold Input.parse6
  exact cpiFree_bind (cpiFree_numAccounts _) fun _ => cpiFree_bind (cpiFree_require _ _) fun _ =>
    cpiFree_bind (cpiFree_nextCursor _) fun _ => cpiFree_bind (cpiFree_nextCursor _) fun _ =>
    cpiFree_bind (cpiFree_nextCursor _) fun _ => cpiFree_bind (cpiFree_nextCursor _) fun _ =>
    cpiFree_bind (cpiFree_nextCursor _) fun _ => cpiFree_bind (cpiFree_nextCursor _) fun _ =>
    cpiFree_bind (cpiFree_skipAccounts _ _) fun _ =>
    cpiFree_bind (cpiFree_rawLoadU64 _) fun _ => cpiFree_pure _

private theorem cpiFree_parseStrict1 (i e : Ptr) : CpiHandlerFree (Input.parseStrict1 i e) := by
  unfold Input.parseStrict1
  refine cpiFree_bind (cpiFree_parse1 _) fun _ => ?_
  exact cpiFree_bind (cpiFree_requireNonDup _ _) fun _ => cpiFree_pure _

private theorem cpiFree_parseStrict2 (i e : Ptr) : CpiHandlerFree (Input.parseStrict2 i e) := by
  unfold Input.parseStrict2
  refine cpiFree_bind (cpiFree_parse2 _) fun _ => ?_
  exact cpiFree_bind (cpiFree_requireNonDup _ _) fun _ =>
    cpiFree_bind (cpiFree_requireNonDup _ _) fun _ => cpiFree_pure _

private theorem cpiFree_parseStrict3 (i e : Ptr) : CpiHandlerFree (Input.parseStrict3 i e) := by
  unfold Input.parseStrict3
  refine cpiFree_bind (cpiFree_parse3 _) fun _ => ?_
  exact cpiFree_bind (cpiFree_requireNonDup _ _) fun _ =>
    cpiFree_bind (cpiFree_requireNonDup _ _) fun _ =>
    cpiFree_bind (cpiFree_requireNonDup _ _) fun _ => cpiFree_pure _

private theorem cpiFree_parseStrict4 (i e : Ptr) : CpiHandlerFree (Input.parseStrict4 i e) := by
  unfold Input.parseStrict4
  refine cpiFree_bind (cpiFree_parse4 _) fun _ => ?_
  exact cpiFree_bind (cpiFree_requireNonDup _ _) fun _ =>
    cpiFree_bind (cpiFree_requireNonDup _ _) fun _ =>
    cpiFree_bind (cpiFree_requireNonDup _ _) fun _ =>
    cpiFree_bind (cpiFree_requireNonDup _ _) fun _ => cpiFree_pure _

private theorem cpiFree_parseStrict6 (i e : Ptr) : CpiHandlerFree (Input.parseStrict6 i e) := by
  unfold Input.parseStrict6
  refine cpiFree_bind (cpiFree_parse6 _) fun _ => ?_
  exact cpiFree_bind (cpiFree_requireNonDup _ _) fun _ =>
    cpiFree_bind (cpiFree_requireNonDup _ _) fun _ =>
    cpiFree_bind (cpiFree_requireNonDup _ _) fun _ =>
    cpiFree_bind (cpiFree_requireNonDup _ _) fun _ =>
    cpiFree_bind (cpiFree_requireNonDup _ _) fun _ =>
    cpiFree_bind (cpiFree_requireNonDup _ _) fun _ => cpiFree_pure _

private theorem cpiFree_unpack_initDex (i : Ptr) : CpiHandlerFree (Lifecycle.InitDexAccs.unpack i) := by
  unfold Lifecycle.InitDexAccs.unpack LeanSVM.Verify.unpack6
  exact cpiFree_bind (cpiFree_parseStrict6 i _) fun _ => cpiFree_pure _

private theorem cpiFree_unpack_createMkt (i : Ptr) : CpiHandlerFree (Lifecycle.CreateMarketAccs.unpack i) := by
  unfold Lifecycle.CreateMarketAccs.unpack LeanSVM.Verify.unpack4
  exact cpiFree_bind (cpiFree_parseStrict4 i _) fun _ => cpiFree_pure _

private theorem cpiFree_unpack_updateOracle (i : Ptr) : CpiHandlerFree (Lifecycle.UpdateOracleAccs.unpack i) := by
  unfold Lifecycle.UpdateOracleAccs.unpack LeanSVM.Verify.unpack2
  exact cpiFree_bind (cpiFree_parseStrict2 i _) fun _ => cpiFree_pure _

private theorem cpiFree_unpack_initPfl (i : Ptr) : CpiHandlerFree (Lifecycle.InitPortfolioAccs.unpack i) := by
  unfold Lifecycle.InitPortfolioAccs.unpack LeanSVM.Verify.unpack3
  refine cpiFree_bind (cpiFree_parseStrict3 i _) fun _ => ?_
  exact cpiFree_bind (cpiFree_requireSigner _) fun _ => cpiFree_pure _

private theorem cpiFree_unpack_windDown (i : Ptr) : CpiHandlerFree (StartWindDownAccs.unpack i) := by
  unfold StartWindDownAccs.unpack LeanSVM.Verify.unpack1
  refine cpiFree_bind (cpiFree_parseStrict1 i _) fun _ => ?_
  exact cpiFree_bind (cpiFree_requireWritable _) fun _ =>
    cpiFree_bind (cpiFree_checkOwnedMagic _ _ _ _ _) fun _ => cpiFree_pure _

private theorem cpiFree_unpack_resolveMkt (i : Ptr) : CpiHandlerFree (Lifecycle.ResolveMarketAccs.unpack i) := by
  unfold Lifecycle.ResolveMarketAccs.unpack LeanSVM.Verify.unpack2
  refine cpiFree_bind (cpiFree_parseStrict2 i _) fun _ => ?_
  exact cpiFree_bind (cpiFree_requireWritable _) fun _ =>
    cpiFree_bind (cpiFree_requireWritable _) fun _ => cpiFree_pure _

private theorem cpiFree_unpack_close (i : Ptr) :
    CpiHandlerFree (Percolator.Core.SimpleOps.CloseAccountAccs.unpack i) := by
  unfold Percolator.Core.SimpleOps.CloseAccountAccs.unpack
  refine cpiFree_bind (cpiFree_parse3 i) fun _ => ?_
  exact cpiFree_bind (cpiFree_requireNonDup _ _) fun _ =>
    cpiFree_bind (cpiFree_requireNonDup _ _) fun _ =>
    cpiFree_bind (cpiFree_resolveDup _ _ _ _) fun _ => cpiFree_pure _

private theorem cpiFree_unpack_setMatcher (i : Ptr) :
    CpiHandlerFree (Lifecycle.SetPortfolioMatcherBaseAccs.unpack i) := by
  unfold Lifecycle.SetPortfolioMatcherBaseAccs.unpack LeanSVM.Verify.unpack2
  refine cpiFree_bind (cpiFree_parseStrict2 i _) fun _ => ?_
  exact cpiFree_bind (cpiFree_requireSigner _) fun _ => cpiFree_pure _

end MoreCpiFree

/-! ## 2. Ops 14, 5, 22 (`startWindDown`, `initPortfolio`, `setPortfolioMatcher`) -/

section SimpleSpecWrapped

private theorem startWindDown_frame {c metas signers ix p t}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    MemStackOr (serializeTx c metas signers ix p) t
      (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) MktOff.size) := by
  unfold handleStartWindDown at run
  step run into ⟨_, _, _⟩, _, unpack
  obtain ⟨rfl, b, rfl, rfl, rfl⟩ := StartWindDownAccs.unpack_sound bounds unpack
  step run into _, _, status
  obtain ⟨rfl, rfl⟩ := (Market.get_status_ok_iff ..).mp status
  obtain ⟨_, run⟩ := bind_require_ok run
  step run into _, _, getSlot
  obtain ⟨rfl, hClock⟩ := clock_frame b.tx getSlot
  step run into _, _, lastSlot
  obtain ⟨rfl, rfl⟩ := (Market.get_lastOracleSlot_ok_iff ..).mp lastSlot
  step run into _, _, maxStale
  obtain ⟨rfl, rfl⟩ := (Market.get_maxStaleness_ok_iff ..).mp maxStale
  obtain ⟨_, run⟩ := bind_require_ok run
  obtain ⟨_, writes⟩ := Market.read_after_set_status _ _ _ _ b.mkt_spanValid run
  exact (hClock.weaken fun _ h => h.elim).trans_same
    (structMemWrites_within b.mkt_spanValid (by decide) writes)

private theorem cpiFree_startWindDown (i : Ptr) : CpiHandlerFree (handleStartWindDown i) := by
  unfold handleStartWindDown
  exact cpiFree_bind (cpiFree_unpack_windDown i) fun _ =>
    cpiFree_bind (cpiFree_loadU8 _ _) fun _ => cpiFree_bind (cpiFree_require _ _) fun _ =>
    cpiFree_bind cpiFree_getClockSlot fun _ =>
    cpiFree_bind (cpiFree_loadU64 _ _) fun _ =>
    cpiFree_bind (cpiFree_loadU64 _ _) fun _ => cpiFree_bind (cpiFree_require _ _) fun _ =>
    cpiFree_storeU8 _ _ _

theorem startWindDown_pres (w : TypedWorld) : HandlerPres w .startWindDown := by
  intro c metas signers ix hCpi sPost hB hInv _ _ hRun
  obtain ⟨hRun0, hCmt⟩ := handler_of_cpiFree cpiFree_startWindDown hRun
  obtain ⟨b, _, _, ⟨aPost, haPost, hOwn, hSz, hReadPost⟩, _⟩ :=
    handleStartWindDown_spec hB hRun0
  have hmSome : c.accts b.mktKey = some b.mktAcct := b.mkt_some
  have hFrame : MemStackOr b.tx.sPre _ (b.tx.inDirtyDataSlots [0]) :=
    (startWindDown_frame hB hRun0).weaken fun _ hx =>
      inDirtyDataSlots_sub b.tx (b.allNonDup ⟨0, by decide⟩) (by decide) (by
        unfold TxSlotBundle.acct; rw [show b.tx.key ⟨0, by decide⟩ = b.mktKey from rfl,
          acctOrEmpty_some_eq hmSome, b.mkt_size]; exact Nat.le_refl _) hx
  rw [← hCmt]
  obtain ⟨dA, vA, hD, hDl, _, _, hV, hVi, _, _, _, _, hMk, _⟩ := id hInv
  have hNeDex : b.mktKey ≠ w.dexKey := fun h => by
    rw [h, hD] at hmSome; cases hmSome; exact absurd hDl.2.1 (by rw [b.mkt_size]; decide)
  have hNeVault : b.mktKey ≠ w.vaultKey := fun h => by
    rw [h, hV] at hmSome; cases hmSome; exact absurd hVi.2.1 (by rw [b.mkt_size]; decide)
  refine stepFacts_of_single_clean_slot hB hInv (fun k => k = b.mktKey)
    (b.tx.inDirtyDataSlots [0])
    (fun x hx hNW => memStackOr_accMem hFrame x hx hNW)
    (disj_of_inDirtyDataSlots b.tx (fun k => k = b.mktKey) fun i hi => by
      have hi0 : i = ⟨0, by decide⟩ := Fin.ext (List.mem_singleton.mp hi)
      subst hi0; rfl)
    (Ne.symm hNeDex) (Ne.symm hNeVault) ?_ ?_ ?_ ?_
  · intro k a' hk hka' _ hMd
    subst hk
    rw [haPost] at hka'; cases hka'
    have hmPre : IsMktAcct w.progId b.mktAcct := ⟨b.mkt_owner, b.mkt_size, b.mkt_magic⟩
    have hdPre : (mktOf b.mktAcct).dex = w.dexKey := by
      unfold mktOf at hMd ⊢; rw [hReadPost] at hMd; exact hMd
    have hGI := hMk b.mktKey b.mktAcct hmSome hmPre hdPre
    unfold mktOf; rw [hReadPost]; exact mktGlobalInv_of_status_winddown hGI
  · intro k a' hk hka' hPl _
    subst hk
    rw [haPost] at hka'; cases hka'
    exact absurd hPl (not_isPflAcct_of_size_ne (by rw [hSz]; decide))
  · intro k a hk hka _ hMd
    subst hk
    rw [hmSome] at hka; cases hka
    refine ⟨aPost, haPost, Or.inl ⟨⟨hOwn, hSz, by unfold mktOf; rw [hReadPost]; exact b.mkt_magic⟩, ?_, ?_⟩⟩
    · unfold mktOf at hMd ⊢; rw [hReadPost]; exact hMd
    · unfold mktAuthKeys mktOf; rw [hReadPost]
  · intro k a hk hka hRl
    subst hk
    rw [hmSome] at hka; cases hka
    exact absurd hRl (not_isRetiredAcct_of_mkt b.mkt_magic)

private theorem initPortfolio_frame {c metas signers ix p t}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleInitPortfolio ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t)
    (b0 : Lifecycle.InitPortfolioAccs.Bundle c metas signers ix p) :
    ∃ old, c.accts b0.pflKey = some old ∧ old.owner = p ∧ old.data.size = PflOff.size.toNat ∧
      byteArrayReadU32 old.data 0 = 0 ∧
      MemStackOr b0.tx.sPre t (inSpan b0.pflData PflOff.size) := by
  unfold handleInitPortfolio at run
  step run into ⟨_, _, _, _, _⟩, _, unpack
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.InitPortfolioAccs.unpack_sound bounds unpack
  step run into ⟨⟩, _, chkDex
  let d : Fin 3 := 0; let f : Fin 3 := 1; let o : Fin 3 := 2
  have nd := b.allNonDup
  obtain ⟨rfl, _⟩ := b.tx.lift_checkOwnedMagic (nd d) (by decide) chkDex
  step run into ⟨⟩, _, chkFresh
  change (do
    AccountView.requireWritable (b.tx.slotPtr 1)
    checkOwned (b.tx.slotPtr 1) b.tx.progIdPtr PflOff.size
    checkUninitErr (b.tx.slotPtr 1)) b.tx.sPre = .ok () _ at chkFresh
  obtain ⟨_, s1, w, hchk⟩ := (bind_ok_iff ..).mp chkFresh
  have hs1 := PureM.requireWritable _ _ _ _ _ w; subst s1
  obtain ⟨_, s2, ow, hchk2⟩ := (bind_ok_iff ..).mp hchk
  have hPureOw : PureM (checkOwned (b.tx.slotPtr 1) b.tx.progIdPtr PflOff.size) := by
    unfold checkOwned
    exact PureM.bind (PureM.requireKeyEq _ _ _) fun _ =>
      PureM.bind (PureM.dataLen _) fun _ => PureM.require _ _
  have hs2 := hPureOw _ _ _ ow
  subst s2
  obtain ⟨_, old, hold, hOwn, hSz, hv⟩ := b.tx.lift_checkOwned (nd f) (by decide) ow
  unfold checkUninitErr checkMagic at hchk2
  obtain ⟨v, s3, hr, hrq⟩ := (bind_ok_iff ..).mp hchk2
  obtain ⟨hv0, hs3⟩ := (rawLoadU32_ok_iff ..).mp hr
  obtain ⟨hq, hs3'⟩ := (require_ok_iff ..).mp hrq
  subst hs3 hs3'
  have hrb := congrArg PortfolioHeader.magic (PortfolioHeader.readBytes_eq_read_pre b.tx (nd f) (by
    unfold TxSlotBundle.acct; rw [acctOrEmpty_some_eq hold, hSz]; decide))
  unfold TxSlotBundle.acct at hrb
  rw [acctOrEmpty_some_eq hold] at hrb
  have hMag0 : byteArrayReadU32 old.data 0 = 0 := by
    change (PortfolioHeader.readBytes old.data).magic =
      b.tx.sPre.readU32 (b.tx.dataPtr f.val + 0) at hrb
    rw [u64_add_0] at hrb
    change byteArrayReadU32 old.data 0 = b.tx.sPre.readU32 (b.tx.dataPtr f.val) at hrb
    rw [u64_add_0] at hv0
    change v = b.tx.sPre.readU32 (b.tx.dataPtr f.val) at hv0
    rw [hrb, ← hv0]
    exact beq_iff_eq.mp hq
  step run into ⟨⟩, _, hZero
  step run into ⟨⟩, _, hMag
  step run into ⟨⟩, _, hDex
  have hszLe : PflOff.size.toNat ≤ (b.tx.acct f).data.size := by
    unfold TxSlotBundle.acct; rw [acctOrEmpty_some_eq hold, hSz]; exact Nat.le_refl _
  have w0 : MemStackOr _ _ (inSpan (b.tx.dataPtr f.val) PflOff.size) := fun x hx => by
    have hv2 : (b.tx.dataPtr f.val).toNat + 976 < 2 ^ 64 := hv.2
    have hPfl : (PflOff.size >>> 3).toNat * 8 = 976 := rfl
    have hw := WritesWithin.zeroWords (b.tx.dataPtr f.val) 0 (PflOff.size >>> 3)
      (by rw [u64_add_0, hPfl]; omega)
      (by decide) _ () _ hZero x (fun hIn => hx (Or.inr (by
        unfold inSpanNat at hIn; rw [u64_add_0, hPfl] at hIn
        unfold inSpan; change _ ≤ x.toNat ∧ x.toNat < _ + 976; omega)))
    exact hw
  have hh : SpanValid (b.tx.dataPtr f.val) PortfolioHeader.size :=
    ⟨hv.1, by have := hv.2; change _ + 976 < _ at this; change _ + 144 < _; omega⟩
  obtain ⟨_, w1⟩ := PortfolioHeader.read_after_set_magic _ _ _ _ hh hMag
  obtain ⟨dd, dn⟩ := b.tx.data_disj_keyPtr (nd f) (nd d)
    (off := PortfolioHeader.dexOff) (Nat.le_trans (by decide) hszLe)
  obtain ⟨_, w2⟩ := PortfolioHeader.read_after_copy_dex _ _ _ _ hh dd dn hDex
  obtain ⟨od, on⟩ := b.tx.data_disj_keyPtr (nd f) (nd o)
    (off := PortfolioHeader.ownerOff) (Nat.le_trans (by decide) hszLe)
  obtain ⟨_, w3⟩ := PortfolioHeader.read_after_copy_owner _ _ _ _ hh od on run
  exact ⟨old, hold, hOwn, hSz, hMag0,
    w0.trans_same ((structMemWrites_within hv (by decide) w1).trans_same
      ((structMemWrites_within hv (by decide) w2).trans_same
        (structMemWrites_within hv (by decide) w3)))⟩

private theorem cpiFree_initPortfolio (i : Ptr) : CpiHandlerFree (handleInitPortfolio i) := by
  unfold handleInitPortfolio
  exact cpiFree_bind (cpiFree_unpack_initPfl i) fun _ =>
    cpiFree_bind (cpiFree_checkOwnedMagic _ _ _ _ _) fun _ =>
    cpiFree_bind (cpiFree_checkFresh _ _ _) fun _ =>
    cpiFree_bind (cpiFree_zeroWordsRun _ _) fun _ =>
    cpiFree_bind (cpiFree_storeU32 _ _ _) fun _ =>
    cpiFree_bind (cpiFree_pubkeyCopy _ _) fun _ => cpiFree_pubkeyCopy _ _

theorem initPortfolio_pres (w : TypedWorld) : HandlerPres w .initPortfolio := by
  intro c metas signers ix hCpi sPost hB hInv _ _ hRun
  obtain ⟨hRun0, hCmt⟩ := handler_of_cpiFree cpiFree_initPortfolio hRun
  obtain ⟨b, _, ⟨aPost, haPost, _, hSz, hHdr, hLegs⟩, _⟩ := handleInitPortfolio_spec hB hRun0
  obtain ⟨old, hold, _, hOldSz, hMag0, hMem0⟩ := initPortfolio_frame hB hRun0 b
  have hFrame : MemStackOr b.tx.sPre _ (b.tx.inDirtyDataSlots [1]) :=
    hMem0.weaken fun _ hx => inDirtyDataSlots_sub b.tx (b.allNonDup ⟨1, by decide⟩) (by decide) (by
      unfold TxSlotBundle.acct; rw [show b.tx.key ⟨1, by decide⟩ = b.pflKey from rfl,
        acctOrEmpty_some_eq hold, hOldSz]; exact Nat.le_refl _) hx
  rw [← hCmt]
  obtain ⟨dA, vA, hD, hDl, _, _, hV, hVi, _, _, _, _, _, _⟩ := id hInv
  have hNeDex : b.pflKey ≠ w.dexKey := fun h => by
    rw [h, hD] at hold; cases hold
    exact absurd hDl.2.1 (by rw [hOldSz]; decide)
  have hNeVault : b.pflKey ≠ w.vaultKey := fun h => by
    rw [h, hV] at hold; cases hold
    exact absurd hVi.2.1 (by rw [hOldSz]; decide)
  refine stepFacts_of_single_clean_slot hB hInv (fun k => k = b.pflKey)
    (b.tx.inDirtyDataSlots [1])
    (fun x hx hNW => memStackOr_accMem hFrame x hx hNW)
    (disj_of_inDirtyDataSlots b.tx (fun k => k = b.pflKey) fun i hi => by
      have hi1 : i = ⟨1, by decide⟩ := Fin.ext (List.mem_singleton.mp hi)
      subst hi1; rfl)
    (Ne.symm hNeDex) (Ne.symm hNeVault) ?_ ?_ ?_ ?_
  · intro k a' hk hka' hMl _
    subst hk
    rw [haPost] at hka'; cases hka'
    exact absurd hMl (not_isMktAcct_of_size_ne (by rw [hSz]; decide))
  · intro k a' hk hka' _ _
    subst hk
    rw [haPost] at hka'; cases hka'
    unfold PflMmExact TypedChainComposition.legSum pflOf legOf
    rw [hHdr]
    have h0 : ({ zeroHeader with magic := MAGIC_PORTFOLIO, dex := b.dexKey, owner := b.ownerKey } : PortfolioHeader).totalLockedMm.toNat = 0 := rfl
    rw [h0]
    symm
    apply list_sum_zero_of_all_zero
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have hj8 : j < 8 := List.mem_range.mp hj
    rw [hLegs j hj8]
    rfl
  · intro k a hk hka hMl _
    subst hk
    rw [hold] at hka; cases hka
    exact absurd hMl (not_isMktAcct_of_size_ne (by rw [hOldSz]; decide))
  · intro k a hk hka hRl
    subst hk
    rw [hold] at hka; cases hka
    exact absurd hRl (not_isRetiredAcct_of_magic0 hMag0)

private theorem setPortfolioMatcher_frame {c metas signers ix p t}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t)
    (b0 : Lifecycle.SetPortfolioMatcherBaseAccs.Bundle c metas signers ix p) :
    ∃ old, c.accts b0.pflKey = some old ∧ old.owner = p ∧ old.data.size = PflOff.size.toNat ∧
      (pflOf old).magic = MAGIC_PORTFOLIO ∧
      MemStackOr b0.tx.sPre t (inSpan b0.pflData PflOff.size) := by
  unfold handleSetPortfolioMatcher at run
  step run into ⟨_, _, _, _⟩, _, unpack
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl⟩ := Lifecycle.SetPortfolioMatcherBaseAccs.unpack_sound bounds unpack
  let f : Fin 2 := 0
  step run into ⟨⟩, _, chkW
  obtain ⟨_, rfl⟩ := b.tx.lift_checkWritable (b.allNonDup f) chkW
  step run into ⟨⟩, _, chkM
  obtain ⟨rfl, old, hold, hOwn, sz, hMag, hv⟩ := b.tx.lift_checkOwnedMagic (b.allNonDup f) (by decide) chkM
  step run into ⟨⟩, _, chkO
  obtain ⟨_, rfl⟩ := (PortfolioHeader.require_owner_ok_iff ..).mp chkO
  step run into count, _, getCount
  have rSame := PureM.numAccounts ACC_MEM_LO _ _ _ getCount
  subst rSame
  have hPflMag : (pflOf old).magic = MAGIC_PORTFOLIO := by
    rw [pfl_magic_eq_u32]; exact hMag
  have hMcNW : (b.tx.dataPtr f.val + PortfolioHeader.matcherCtxOff).toNat + 32 ≤ 2 ^ 64 := by
    have hOff : PortfolioHeader.matcherCtxOff.toNat + 32 ≤ PflOff.size.toNat := by decide
    have hV2 : (b.tx.dataPtr f.val).toNat + PflOff.size.toNat < 2 ^ 64 := hv.2
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  refine ⟨old, hold, hOwn, sz, hPflMag, ?_⟩
  split at run
  · step run into w1, _, cursor
    have hc : ∀ s s' r, AccountView.nextCursor (b.tx.slotPtr 1) s = .ok r s' → s' = s := by
      intro s s' r hc; unfold AccountView.nextCursor at hc
      exact (PureM.bind (PureM.rawLoadU8 _) fun _ =>
        PureM.ite _ (fun _ => PureM.bind (PureM.rawLoadU64 _) fun _ => PureM.pure _) (fun _ => PureM.pure _)) _ _ _ hc
    rw [hc _ _ _ cursor] at run
    step run into nd, _, chk
    obtain ⟨rfl, rfl⟩ := (isNonDupAcc_ok_iff ..).mp chk
    obtain ⟨_, run⟩ := bind_require_ok run
    have hw := WritesWithin.pubkeyCopy (b.tx.dataPtr f.val + PortfolioHeader.matcherCtxOff) (AccountView.keyPtr w1) hMcNW
    exact fun x hx => hw _ () _ run x fun hIn => hx (Or.inr (by
      unfold inSpan at hIn ⊢
      have hOff : PortfolioHeader.matcherCtxOff.toNat + 32 ≤ PflOff.size.toNat := by decide
      have hV2 : (b.tx.dataPtr f.val).toNat + PflOff.size.toNat < 2 ^ 64 := hv.2
      have hAdd := u64_add_toNat_noWrap (a := b.tx.dataPtr f.val) (b := PortfolioHeader.matcherCtxOff) (by omega)
      change _ ≤ x.toNat ∧ x.toNat < _ + 32 at hIn
      change (b.tx.dataPtr f.val).toNat ≤ x.toNat ∧ x.toNat < (b.tx.dataPtr f.val).toNat + PflOff.size.toNat
      omega))
  · have hNW : (b.tx.dataPtr f.val + PortfolioHeader.matcherCtxOff).toNat + (4 : UInt64).toNat * 8 ≤ 2 ^ 64 := by
      change _ + 4 * 8 ≤ _; exact hMcNW
    have hw := WritesWithin.zeroWords (b.tx.dataPtr f.val + PortfolioHeader.matcherCtxOff) 0 4
      (by rw [u64_add_0]; exact hNW) (by decide)
    exact fun x hx => hw _ () _ run x fun hIn => hx (Or.inr (by
      unfold inSpanNat at hIn; rw [u64_add_0] at hIn
      unfold inSpan
      have hOff : PortfolioHeader.matcherCtxOff.toNat + 32 ≤ PflOff.size.toNat := by decide
      have hV2 : (b.tx.dataPtr f.val).toNat + PflOff.size.toNat < 2 ^ 64 := hv.2
      have hAdd := u64_add_toNat_noWrap (a := b.tx.dataPtr f.val) (b := PortfolioHeader.matcherCtxOff) (by omega)
      have h4 : (4 : UInt64).toNat = 4 := rfl
      rw [h4] at hIn
      change (b.tx.dataPtr f.val).toNat ≤ x.toNat ∧ x.toNat < (b.tx.dataPtr f.val).toNat + PflOff.size.toNat
      omega))

private theorem cpiFree_setPortfolioMatcher (i : Ptr) : CpiHandlerFree (handleSetPortfolioMatcher i) := by
  unfold handleSetPortfolioMatcher
  exact cpiFree_bind (cpiFree_unpack_setMatcher i) fun _ =>
    cpiFree_bind (cpiFree_requireWritable _) fun _ =>
    cpiFree_bind (cpiFree_checkOwnedMagic _ _ _ _ _) fun _ =>
    cpiFree_bind (cpiFree_requireKeyEq _ _ _) fun _ =>
    cpiFree_bind (cpiFree_numAccounts _) fun _ =>
    cpiFree_ite _
      (cpiFree_bind (cpiFree_nextCursor _) fun _ =>
       cpiFree_bind (cpiFree_isNonDupAcc _) fun _ =>
       cpiFree_bind (cpiFree_require _ _) fun _ => cpiFree_pubkeyCopy _ _)
      (cpiFree_zeroWordsRun _ _)

theorem setPortfolioMatcher_pres (w : TypedWorld) : HandlerPres w .setPortfolioMatcher := by
  intro c metas signers ix hCpi sPost hB hInv _ _ hRun
  obtain ⟨hRun0, hCmt⟩ := handler_of_cpiFree cpiFree_setPortfolioMatcher hRun
  obtain ⟨b, old, hold, _, _, aPost, haPost, _, hSz, hHdrPost, hSlotsPost, _⟩ :=
    handleSetPortfolioMatcher_spec hB hRun0
  obtain ⟨old', hold', hOldOwn, hOldSz, hOldMag, hMem0⟩ := setPortfolioMatcher_frame hB hRun0 b
  have hFrame : MemStackOr b.tx.sPre _ (b.tx.inDirtyDataSlots [0]) :=
    hMem0.weaken fun _ hx => inDirtyDataSlots_sub b.tx (b.allNonDup ⟨0, by decide⟩) (by decide) (by
      unfold TxSlotBundle.acct; rw [show b.tx.key ⟨0, by decide⟩ = b.pflKey from rfl,
        acctOrEmpty_some_eq hold', hOldSz]; exact Nat.le_refl _) hx
  rw [← hCmt]
  obtain ⟨dA, vA, hD, hDl, _, _, hV, hVi, _, _, _, _, _, hPf⟩ := id hInv
  have hNeDex : b.pflKey ≠ w.dexKey := fun h => by
    rw [h, hD] at hold'; cases hold'
    exact absurd hDl.2.1 (by rw [hOldSz]; decide)
  have hNeVault : b.pflKey ≠ w.vaultKey := fun h => by
    rw [h, hV] at hold'; cases hold'
    exact absurd hVi.2.1 (by rw [hOldSz]; decide)
  refine stepFacts_of_single_clean_slot hB hInv (fun k => k = b.pflKey)
    (b.tx.inDirtyDataSlots [0])
    (fun x hx hNW => memStackOr_accMem hFrame x hx hNW)
    (disj_of_inDirtyDataSlots b.tx (fun k => k = b.pflKey) fun i hi => by
      have hi0 : i = ⟨0, by decide⟩ := Fin.ext (List.mem_singleton.mp hi)
      subst hi0; rfl)
    (Ne.symm hNeDex) (Ne.symm hNeVault) ?_ ?_ ?_ ?_
  · intro k a' hk hka' hMl _
    subst hk; rw [haPost] at hka'; cases hka'
    exact absurd hMl (not_isMktAcct_of_size_ne (by rw [hSz]; decide))
  · intro k a' hk hka' _ hPd
    subst hk; rw [haPost] at hka'; cases hka'
    have hSame : old' = old := by rw [hold] at hold'; cases hold'; rfl
    subst hSame
    have hOldP : IsPflAcct w.progId old' :=
      ⟨hOldOwn, hOldSz.trans (congrArg UInt64.toNat portfolioLayout_totalSize), hOldMag⟩
    have hOldD : (pflOf old').dex = w.dexKey := by
      unfold pflOf at hPd ⊢; rw [hHdrPost] at hPd; exact hPd
    have hOldMm := hPf b.pflKey old' hold hOldP hOldD
    unfold PflMmExact pflOf at hOldMm ⊢
    rw [hHdrPost]
    dsimp only
    rw [hOldMm]
    exact legSum_eq_of_slotListBytes_eq Leg.lockedMm hSlotsPost.symm
  · intro k a hk hka hMl _
    subst hk; rw [hold'] at hka; cases hka
    exact absurd hMl (not_isMktAcct_of_size_ne (by rw [hOldSz]; decide))
  · intro k a hk hka hRl
    subst hk; rw [hold'] at hka; cases hka
    exact absurd hRl (not_isRetiredAcct_of_pfl hOldMag)

end SimpleSpecWrapped

open Lean in
local elab "simplePrivate% " id:ident : term =>
  pure (mkConst (mkPrivateNameCore `Percolator.Core.SimpleOps
    (`Percolator.Core.SimpleOps ++ id.getId)))

/-! ## 3. Op 4 (`updateOracle`) -/

section UpdateOracleSec

private def oracleWriteSpan (mData : Ptr) (x : UInt64) : Prop :=
  inSpan (mData + Market.markPriceOff) 16 x ∨ inSpan (mData + Market.kLongOff) 16 x

private theorem oracleWriteSpan_sub {mData : Ptr} (hv : SpanValid mData Market.size)
    {x : UInt64} (hx : oracleWriteSpan mData x) : inSpan mData Market.size x := by
  have hv2 : mData.toNat + 464 < 2 ^ 64 := hv.2
  have h80 : Market.markPriceOff.toNat = 80 := rfl
  have h256 : Market.kLongOff.toNat = 256 := rfl
  rcases hx with h1 | h2
  · unfold inSpan at h1 ⊢
    have hA := u64_add_toNat_noWrap (a := mData) (b := Market.markPriceOff) (by omega)
    rw [hA, h80] at h1
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h464 : Market.size.toNat = 464 := rfl
    omega
  · unfold inSpan at h2 ⊢
    have hA := u64_add_toNat_noWrap (a := mData) (b := Market.kLongOff) (by omega)
    rw [hA, h256] at h2
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h464 : Market.size.toNat = 464 := rfl
    omega

private theorem oracle_preserves_invs_fields {s1 s2 : SvmState} {base : Ptr}
    (hv : SpanValid base Market.size)
    (hMem : MemStackOr s1 s2 (oracleWriteSpan base)) :
    let m1 := Market.read s1 base; let m2 := Market.read s2 base
    m2.magic = m1.magic ∧ m2.status = m1.status ∧ m2.maxFrontBps = m1.maxFrontBps ∧
    m2.dex = m1.dex ∧ m2.oracleAuth = m1.oracleAuth ∧ m2.adlLong = m1.adlLong ∧
    m2.adlShort = m1.adlShort ∧ m2.realizedPool = m1.realizedPool ∧ m2.resolvedNum = m1.resolvedNum ∧
    m2.resolvedDen = m1.resolvedDen ∧ m2.rewardRecipient = m1.rewardRecipient ∧
    m2.insFronted = m1.insFronted ∧ m2.insuranceAuth = m1.insuranceAuth ∧ m2.bufferAuth = m1.bufferAuth := by
  have hv1 : STACK_MEM_HI.toNat ≤ base.toNat := hv.1
  have hv2 : base.toNat + 464 < 2 ^ 64 := hv.2
  have hMS : Market.size.toNat = 464 := rfl
  have hM80 : Market.markPriceOff.toNat = 80 := rfl
  have hM256 : Market.kLongOff.toNat = 256 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have hDisj (off w : UInt64) (hFit : off.toNat + w.toNat ≤ 464)
      (hNo : (80 + 16 ≤ off.toNat ∨ off.toNat + w.toNat ≤ 80) ∧
            (256 + 16 ≤ off.toNat ∨ off.toNat + w.toNat ≤ 256)) :
      memEqRange s2.mem s1.mem (base + off) w := by
    intro x hx
    apply hMem x
    intro hBad
    unfold inSpan at hx
    have hA := u64_add_toNat_noWrap (a := base) (b := off) (by omega)
    rw [hA] at hx
    rcases hBad with hSt | hW
    · omega
    · have h80 := u64_add_toNat_noWrap (a := base) (b := Market.markPriceOff) (by omega)
      have h256 := u64_add_toNat_noWrap (a := base) (b := Market.kLongOff) (by omega)
      rcases hW with hw1 | hw2
      · unfold inSpan at hw1; rw [h80, hM80, h16] at hw1; omega
      · unfold inSpan at hw2; rw [h256, hM256, h16] at hw2; omega
  have rU8 (off : UInt64) (hFit : off.toNat + 1 ≤ 464)
      (hNo : (80 + 16 ≤ off.toNat ∨ off.toNat + 1 ≤ 80) ∧
            (256 + 16 ≤ off.toNat ∨ off.toNat + 1 ≤ 256)) :
      s2.readU8 (base + off) = s1.readU8 (base + off) :=
    hDisj off 1 hFit hNo (base + off) (by unfold inSpan; have : (1 : UInt64).toNat = 1 := rfl; omega)
  have rU16 (off : UInt64) (hFit : off.toNat + 2 ≤ 464)
      (hNo : (80 + 16 ≤ off.toNat ∨ off.toNat + 2 ≤ 80) ∧
            (256 + 16 ≤ off.toNat ∨ off.toNat + 2 ≤ 256)) :
      s2.readU16 (base + off) = s1.readU16 (base + off) := by
    have hNW : (base + off).toNat + 2 ≤ 2 ^ 64 := by
      rw [u64_add_toNat_noWrap (by omega)]; omega
    exact readU16_eq_of_memEqRange hNW (hDisj off 2 hFit hNo)
  have rU32 (off : UInt64) (hFit : off.toNat + 4 ≤ 464)
      (hNo : (80 + 16 ≤ off.toNat ∨ off.toNat + 4 ≤ 80) ∧
            (256 + 16 ≤ off.toNat ∨ off.toNat + 4 ≤ 256)) :
      s2.readU32 (base + off) = s1.readU32 (base + off) := by
    have hNW : (base + off).toNat + 4 ≤ 2 ^ 64 := by
      rw [u64_add_toNat_noWrap (by omega)]; omega
    exact readU32_eq_of_memEqRange hNW (hDisj off 4 hFit hNo)
  have rU64 (off : UInt64) (hFit : off.toNat + 8 ≤ 464)
      (hNo : (80 + 16 ≤ off.toNat ∨ off.toNat + 8 ≤ 80) ∧
            (256 + 16 ≤ off.toNat ∨ off.toNat + 8 ≤ 256)) :
      s2.readU64 (base + off) = s1.readU64 (base + off) := by
    have hNW : (base + off).toNat + 8 ≤ 2 ^ 64 := by
      rw [u64_add_toNat_noWrap (by omega)]; omega
    exact readU64_eq_of_memEqRange hNW (hDisj off 8 hFit hNo)
  have rPk (off : UInt64) (hFit : off.toNat + 32 ≤ 464)
      (hNo : (80 + 16 ≤ off.toNat ∨ off.toNat + 32 ≤ 80) ∧
            (256 + 16 ≤ off.toNat ∨ off.toNat + 32 ≤ 256)) :
      readPubkey s2 (base + off) = readPubkey s1 (base + off) := by
    have hNW : (base + off).toNat + 32 ≤ 2 ^ 64 := by
      rw [u64_add_toNat_noWrap (by omega)]; omega
    exact readPubkey_eq_of_memEqRange hNW (hDisj off 32 hFit hNo)
  unfold Market.read; dsimp only
  refine ⟨rU32 _ (by decide) (by decide), rU8 _ (by decide) (by decide),
    rU16 _ (by decide) (by decide), rPk _ (by decide) (by decide),
    rPk _ (by decide) (by decide), rU64 _ (by decide) (by decide),
    rU64 _ (by decide) (by decide), rU64 _ (by decide) (by decide),
    rU64 _ (by decide) (by decide), rU64 _ (by decide) (by decide),
    rPk _ (by decide) (by decide), rU64 _ (by decide) (by decide),
    rPk _ (by decide) (by decide), rPk _ (by decide) (by decide)⟩

private theorem applySidePay_core {mData : Ptr}
    (delta : UInt64) {s s' : SvmState} {k : Nat} (hk : 64 ≤ k) (hSp : MathSpecs.StackRoom s k)
    (getOiW getRW getOiL getRL : SolanaM UInt64)
    (addK subK : UInt64 → SolanaM UInt64)
    (h1 : ∀ s a t, getOiW s = .ok a t → t = s)
    (h2 : ∀ s a t, getRW s = .ok a t → t = s)
    (h3 : ∀ s a t, getOiL s = .ok a t → t = s)
    (h4 : ∀ s a t, getRL s = .ok a t → t = s)
    (hAdd : ∀ s g a t, addK g s = .ok a t →
      MemStackOr s t (inSpan (mData + Market.kLongOff) 16) ∧ t.stackSp = s.stackSp)
    (hSub : ∀ s l a t, subK l s = .ok a t →
      MemStackOr s t (inSpan (mData + Market.kLongOff) 16) ∧ t.stackSp = s.stackSp)
    (h : (do
      let oiW ← getOiW
      let rW ← getRW
      let oiL ← getOiL
      let rL ← getRL
      let deltaK ← checkedMul64 delta K_SCALE
      let gain ← winnerGainK oiW rW deltaK
      let _ ← addK gain
      let loss ← if rL == 0 then pure deltaK else mulDiv64Ceil oiL deltaK rL
      let _ ← subK loss
      pure ()) s = .ok () s') :
    MemStackOr s s' (inSpan (mData + Market.kLongOff) 16) ∧
    MathSpecs.StackRoom s' (k - 16) := by
  step h into oiW, s1, g1; obtain rfl := h1 _ _ _ g1
  step h into rW, s2, g2; obtain rfl := h2 _ _ _ g2
  step h into oiL, s3, g3; obtain rfl := h3 _ _ _ g3
  step h into rL, s4, g4; obtain rfl := h4 _ _ _ g4
  step h into deltaK, s5, hMul
  have hs5 := PureM.checkedMul64 _ _ _ _ _ hMul; subst s5
  step h into gain, s6, hGain
  have ⟨hFr1, hSp6⟩ : MemStackOr s4 s6 (fun _ => False) ∧ MathSpecs.StackRoom s6 (k - 8) := by
    unfold winnerGainK at hGain
    by_cases hc : (rW == 0 || decide (oiW ≥ rW)) = true
    · simp only [hc, ↓reduceIte, pure_ok_iff] at hGain
      obtain ⟨_, hs6⟩ := hGain; subst s6
      exact ⟨MemStackOr.refl s4 _, hSp.mono (by omega)⟩
    · have hcf : (rW == 0 || decide (oiW ≥ rW)) = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hGain
      have hf := MathSpecs.mulDiv64_full_spec _ _ _ _ _ _ (hSp.mono (by omega : 8 ≤ k)) hGain
      have hr : MathSpecs.StackRoom s6 (k - 8) := by
        have hst1 := hf.2.2.2.2.1.1; have hst2 := hf.2.2.2.2.1.2
        unfold MathSpecs.StackRoom at hSp ⊢; omega
      exact ⟨fun x hx => hf.2.2.2.2.2.1 x (fun h => hx (Or.inl h)), hr⟩
  step h into _, s7, hAddK
  have ⟨hFr2, hSp7⟩ : MemStackOr s6 s7 (inSpan (mData + Market.kLongOff) 16) ∧
      MathSpecs.StackRoom s7 (k - 8) := by
    have ⟨hf, hsp⟩ := hAdd _ _ _ _ hAddK
    exact ⟨hf, ⟨by rw [hsp]; exact hSp6.1, by rw [hsp]; exact hSp6.2⟩⟩
  dsimp only at h
  have ⟨loss, s8, hFr3, hSp8, hSubRun⟩ : ∃ loss s8,
      MemStackOr s7 s8 (fun _ => False) ∧ MathSpecs.StackRoom s8 (k - 16) ∧
      (do let _ ← subK loss; pure ()) s8 = .ok () s' := by
    by_cases hr0 : rL == 0
    · simp only [hr0, ↓reduceIte] at h
      step h into loss, s8, hp
      obtain ⟨_, hs8⟩ := (pure_ok_iff ..).mp hp; subst s8
      exact ⟨loss, s7, MemStackOr.refl s7 _, hSp7.mono (by omega), h⟩
    · have hrf : (rL == 0) = false := Bool.eq_false_iff.mpr hr0
      simp only [hrf, Bool.false_eq_true, ↓reduceIte] at h
      step h into loss, s8, hLoss
      have hf := MathSpecs.mulDiv64Ceil_full_spec _ _ _ _ _ _ (hSp7.mono (by omega : 8 ≤ k - 8)) hLoss
      have hr : MathSpecs.StackRoom s8 (k - 16) := by
        have hst1 := hf.2.2.2.2.2.1.1; have hst2 := hf.2.2.2.2.2.1.2
        unfold MathSpecs.StackRoom at hSp7 ⊢; omega
      exact ⟨loss, s8, fun x hx => hf.2.2.2.2.2.2.1 x (fun h => hx (Or.inl h)), hr, h⟩
  step hSubRun into _, s9, hSubK
  have ⟨hFr4, hSp9⟩ : MemStackOr s8 s9 (inSpan (mData + Market.kLongOff) 16) ∧
      MathSpecs.StackRoom s9 (k - 16) := by
    have ⟨hf, hsp⟩ := hSub _ _ _ _ hSubK
    exact ⟨hf, ⟨by rw [hsp]; exact hSp8.1, by rw [hsp]; exact hSp8.2⟩⟩
  obtain ⟨_, hs⟩ := (pure_ok_iff ..).mp hSubRun; subst s'
  exact ⟨((hFr1.weaken fun _ h => h.elim).trans_same hFr2).trans_same
    ((hFr3.weaken fun _ h => h.elim).trans_same hFr4), hSp9⟩

private theorem applySidePay_frame (mData : Ptr) (hv : SpanValid mData Market.size)
    (winLong : Bool) (delta : UInt64) {s s' : SvmState} {k : Nat} (hk : 64 ≤ k)
    (hSp : MathSpecs.StackRoom s k)
    (h : (simplePrivate% applySidePay) mData winLong delta s = .ok () s') :
    MemStackOr s s' (inSpan (mData + Market.kLongOff) 16) ∧
    MathSpecs.StackRoom s' (k - 16) := by
  have hv2 : mData.toNat + 464 < 2 ^ 64 := hv.2
  have h256 : Market.kLongOff.toNat = 256 := rfl
  have h264 : Market.kShortOff.toNat = 264 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have hSubK : ∀ (off : UInt64), (off = Market.kLongOff ∨ off = Market.kShortOff) →
      ∀ x, inSpan (mData + off) 8 x → inSpan (mData + Market.kLongOff) 16 x := by
    intro off ho x hx
    unfold inSpan at hx ⊢
    have h1 := u64_add_toNat_noWrap (a := mData) (b := Market.kLongOff) (by omega)
    rcases ho with rfl | rfl
    · rw [h1, h256, h8, h16] at *; omega
    · have h2 := u64_add_toNat_noWrap (a := mData) (b := Market.kShortOff) (by omega)
      rw [h2, h264, h8] at hx; rw [h1, h256, h16]; omega
  have spAddKL : ∀ (s0 : SvmState) (g a : UInt64) (t : SvmState),
      (Market.add_kLong mData g) s0 = .ok a t →
      MemStackOr s0 t (inSpan (mData + Market.kLongOff) 16) ∧ t.stackSp = s0.stackSp := by
    intro s0 g a t hr
    refine ⟨MemStackOr.weaken (fun _ ⟨q, hq, hx⟩ => by
        cases List.mem_singleton.mp hq; exact hSubK Market.kLongOff (Or.inl rfl) _ hx)
      (Market.read_after_add_kLong _ _ _ _ _ hv hr).2.2.2.2, ?_⟩
    unfold Market.add_kLong at hr
    rw [((addU64AtErr_ok_iff ..).mp hr).2.2.2]; rfl
  have spAddKS : ∀ (s0 : SvmState) (g a : UInt64) (t : SvmState),
      (Market.add_kShort mData g) s0 = .ok a t →
      MemStackOr s0 t (inSpan (mData + Market.kLongOff) 16) ∧ t.stackSp = s0.stackSp := by
    intro s0 g a t hr
    refine ⟨MemStackOr.weaken (fun _ ⟨q, hq, hx⟩ => by
        cases List.mem_singleton.mp hq; exact hSubK Market.kShortOff (Or.inr rfl) _ hx)
      (Market.read_after_add_kShort _ _ _ _ _ hv hr).2.2.2.2, ?_⟩
    unfold Market.add_kShort at hr
    rw [((addU64AtErr_ok_iff ..).mp hr).2.2.2]; rfl
  have spSubKL : ∀ (s0 : SvmState) (l a : UInt64) (t : SvmState),
      (Market.sub_kLong mData l) s0 = .ok a t →
      MemStackOr s0 t (inSpan (mData + Market.kLongOff) 16) ∧ t.stackSp = s0.stackSp := by
    intro s0 l a t hr
    refine ⟨MemStackOr.weaken (fun _ ⟨q, hq, hx⟩ => by
        cases List.mem_singleton.mp hq; exact hSubK Market.kLongOff (Or.inl rfl) _ hx)
      (Market.read_after_sub_kLong _ _ _ _ _ _ hv hr).2.2.2.2, ?_⟩
    unfold Market.sub_kLong at hr
    rw [((subU64At_ok_iff ..).mp hr).2.2.2]; rfl
  have spSubKS : ∀ (s0 : SvmState) (l a : UInt64) (t : SvmState),
      (Market.sub_kShort mData l) s0 = .ok a t →
      MemStackOr s0 t (inSpan (mData + Market.kLongOff) 16) ∧ t.stackSp = s0.stackSp := by
    intro s0 l a t hr
    refine ⟨MemStackOr.weaken (fun _ ⟨q, hq, hx⟩ => by
        cases List.mem_singleton.mp hq; exact hSubK Market.kShortOff (Or.inr rfl) _ hx)
      (Market.read_after_sub_kShort _ _ _ _ _ _ hv hr).2.2.2.2, ?_⟩
    unfold Market.sub_kShort at hr
    rw [((subU64At_ok_iff ..).mp hr).2.2.2]; rfl
  change (if delta == 0 then return () else do
    let oiW ← if winLong then Market.get_oiLong mData else Market.get_oiShort mData
    let rW ← if winLong then Market.get_rawBasisLong mData else Market.get_rawBasisShort mData
    let oiL ← if winLong then Market.get_oiShort mData else Market.get_oiLong mData
    let rL ← if winLong then Market.get_rawBasisShort mData else Market.get_rawBasisLong mData
    let deltaK ← checkedMul64 delta K_SCALE
    let gain ← winnerGainK oiW rW deltaK
    let _ ← if winLong then Market.add_kLong mData gain else Market.add_kShort mData gain
    let loss ← if rL == 0 then pure deltaK else mulDiv64Ceil oiL deltaK rL
    if winLong then let _ ← Market.sub_kShort mData loss; pure ()
    else let _ ← Market.sub_kLong mData loss; pure ()) s = .ok () s' at h
  by_cases hd0 : delta == 0
  · simp only [hd0, ↓reduceIte, pure_ok_iff] at h
    obtain ⟨_, hs⟩ := h; subst s'
    exact ⟨MemStackOr.refl s _, hSp.mono (by omega)⟩
  · have hF : (delta == 0) = false := Bool.eq_false_iff.mpr hd0
    simp only [hF, Bool.false_eq_true, ↓reduceIte] at h
    cases winLong <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
    · exact applySidePay_core delta hk hSp
        (Market.get_oiShort mData) (Market.get_rawBasisShort mData)
        (Market.get_oiLong mData) (Market.get_rawBasisLong mData)
        (Market.add_kShort mData) (Market.sub_kLong mData)
        (fun _ _ _ hg => ((Market.get_oiShort_ok_iff ..).mp hg).2)
        (fun _ _ _ hg => ((Market.get_rawBasisShort_ok_iff ..).mp hg).2)
        (fun _ _ _ hg => ((Market.get_oiLong_ok_iff ..).mp hg).2)
        (fun _ _ _ hg => ((Market.get_rawBasisLong_ok_iff ..).mp hg).2)
        spAddKS spSubKL h
    · exact applySidePay_core delta hk hSp
        (Market.get_oiLong mData) (Market.get_rawBasisLong mData)
        (Market.get_oiShort mData) (Market.get_rawBasisShort mData)
        (Market.add_kLong mData) (Market.sub_kShort mData)
        (fun _ _ _ hg => ((Market.get_oiLong_ok_iff ..).mp hg).2)
        (fun _ _ _ hg => ((Market.get_rawBasisLong_ok_iff ..).mp hg).2)
        (fun _ _ _ hg => ((Market.get_oiShort_ok_iff ..).mp hg).2)
        (fun _ _ _ hg => ((Market.get_rawBasisShort_ok_iff ..).mp hg).2)
        spAddKL spSubKS h

private theorem cpiFree_winnerGainK (a b c : UInt64) : CpiHandlerFree (winnerGainK a b c) := by
  unfold winnerGainK
  exact cpiFree_ite _ (cpiFree_pure _) (cpiFree_mulDiv64 _ _ _)

private theorem cpiFree_applySidePay (m : Ptr) (w : Bool) (d : UInt64) :
    CpiHandlerFree ((simplePrivate% applySidePay) m w d) := by
  intro h2 s s' b h
  change (if d == 0 then return () else do
    let oiW ← if w then Market.get_oiLong m else Market.get_oiShort m
    let rW ← if w then Market.get_rawBasisLong m else Market.get_rawBasisShort m
    let oiL ← if w then Market.get_oiShort m else Market.get_oiLong m
    let rL ← if w then Market.get_rawBasisShort m else Market.get_rawBasisLong m
    let deltaK ← checkedMul64 d K_SCALE
    let gain ← winnerGainK oiW rW deltaK
    let _ ← if w then Market.add_kLong m gain else Market.add_kShort m gain
    let loss ← if rL == 0 then pure deltaK else mulDiv64Ceil oiL deltaK rL
    if w then let _ ← Market.sub_kShort m loss; pure ()
    else let _ ← Market.sub_kLong m loss; pure ()) s = .ok b s' at h
  change (if d == 0 then return () else do
    let oiW ← if w then Market.get_oiLong m else Market.get_oiShort m
    let rW ← if w then Market.get_rawBasisLong m else Market.get_rawBasisShort m
    let oiL ← if w then Market.get_oiShort m else Market.get_oiLong m
    let rL ← if w then Market.get_rawBasisShort m else Market.get_rawBasisLong m
    let deltaK ← checkedMul64 d K_SCALE
    let gain ← winnerGainK oiW rW deltaK
    let _ ← if w then Market.add_kLong m gain else Market.add_kShort m gain
    let loss ← if rL == 0 then pure deltaK else mulDiv64Ceil oiL deltaK rL
    if w then let _ ← Market.sub_kShort m loss; pure ()
    else let _ ← Market.sub_kLong m loss; pure ()) { s with cpiHandler := h2 } = .ok b { s' with cpiHandler := h2 }
  have cfaL : ∀ g, CpiHandlerFree (Market.add_kLong m g) := fun _ => by
    unfold Market.add_kLong; exact cpiFree_addU64AtErr _ _ _ _
  have cfaS : ∀ g, CpiHandlerFree (Market.add_kShort m g) := fun _ => by
    unfold Market.add_kShort; exact cpiFree_addU64AtErr _ _ _ _
  have cfsL : ∀ l, CpiHandlerFree (Market.sub_kLong m l) := fun _ => by
    unfold Market.sub_kLong; exact cpiFree_subU64At _ _ _ _
  have cfsS : ∀ l, CpiHandlerFree (Market.sub_kShort m l) := fun _ => by
    unfold Market.sub_kShort; exact cpiFree_subU64At _ _ _ _
  cases w <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
  · revert h
    refine cpiFree_ite _ (cpiFree_pure _) ?_ h2 s s' b
    refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
    refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
    refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
    refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
    refine cpiFree_bind (cpiFree_checkedMul64 _ _) fun _ => ?_
    refine cpiFree_bind (cpiFree_winnerGainK _ _ _) fun _ => ?_
    refine cpiFree_bind (cfaS _) fun _ => ?_
    apply cpiFree_ite
    · exact cpiFree_bind (cpiFree_pure _) fun _ => cpiFree_bind (cfsL _) fun _ => cpiFree_pure _
    · exact cpiFree_bind (cpiFree_mulDiv64Ceil _ _ _) fun _ => cpiFree_bind (cfsL _) fun _ => cpiFree_pure _
  · revert h
    refine cpiFree_ite _ (cpiFree_pure _) ?_ h2 s s' b
    refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
    refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
    refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
    refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
    refine cpiFree_bind (cpiFree_checkedMul64 _ _) fun _ => ?_
    refine cpiFree_bind (cpiFree_winnerGainK _ _ _) fun _ => ?_
    refine cpiFree_bind (cfaL _) fun _ => ?_
    apply cpiFree_ite
    · exact cpiFree_bind (cpiFree_pure _) fun _ => cpiFree_bind (cfsS _) fun _ => cpiFree_pure _
    · exact cpiFree_bind (cpiFree_mulDiv64Ceil _ _ _) fun _ => cpiFree_bind (cfsS _) fun _ => cpiFree_pure _

private theorem cpiFree_oracleTail (mData : Ptr) (oiL oiS newPrice oldPrice fundE6 curSlot : UInt64)
    (fundSign : UInt8) :
    CpiHandlerFree (have maxOiCur := if oiL > oiS then oiL else oiS;
      have __do_jp := fun _ : Unit =>
        have __do_jp := fun _ : Unit =>
          have __do_jp := fun _ : Unit => do
            Market.set_markPrice mData newPrice
            Market.set_lastOracleSlot mData curSlot
          if fundE6 > 0 then (simplePrivate% applySidePay) mData (fundSign != 0) fundE6 >>= __do_jp
          else __do_jp ()
        if newPrice > oldPrice then
          (simplePrivate% applySidePay) mData true (if newPrice ≥ oldPrice then newPrice - oldPrice else oldPrice - newPrice) >>= __do_jp
        else if oldPrice > newPrice then
          (simplePrivate% applySidePay) mData false (if newPrice ≥ oldPrice then newPrice - oldPrice else oldPrice - newPrice) >>= __do_jp
        else __do_jp ()
      if maxOiCur > 0 then
        mulDiv64Ceil maxOiCur newPrice POS_SCALE >>= fun curNot =>
        SolanaM.require (decide (curNot ≤ MAX_MKT_NOTIONAL)) PErr.oiLimitExceeded >>= __do_jp
      else __do_jp ()) := by
  have hTail3 : CpiHandlerFree (do Market.set_markPrice mData newPrice; Market.set_lastOracleSlot mData curSlot) :=
    cpiFree_bind (cpiFree_storeU64 _ _ _) fun _ => cpiFree_storeU64 _ _ _
  have hTail2 : CpiHandlerFree (have __do_jp := fun _ : Unit => do
        Market.set_markPrice mData newPrice; Market.set_lastOracleSlot mData curSlot;
      if fundE6 > 0 then (simplePrivate% applySidePay) mData (fundSign != 0) fundE6 >>= __do_jp
      else __do_jp ()) :=
    cpiFree_ite _ (cpiFree_bind (cpiFree_applySidePay _ _ _) fun _ => hTail3) hTail3
  have hTail1 : CpiHandlerFree (have __do_jp := fun _ : Unit =>
        (have __do_jp := fun _ : Unit => do
          Market.set_markPrice mData newPrice; Market.set_lastOracleSlot mData curSlot;
        if fundE6 > 0 then (simplePrivate% applySidePay) mData (fundSign != 0) fundE6 >>= __do_jp
        else __do_jp ());
      if newPrice > oldPrice then
        (simplePrivate% applySidePay) mData true (if newPrice ≥ oldPrice then newPrice - oldPrice else oldPrice - newPrice) >>= __do_jp
      else if oldPrice > newPrice then
        (simplePrivate% applySidePay) mData false (if newPrice ≥ oldPrice then newPrice - oldPrice else oldPrice - newPrice) >>= __do_jp
      else __do_jp ()) :=
    cpiFree_ite _ (cpiFree_bind (cpiFree_applySidePay _ _ _) fun _ => hTail2)
      (cpiFree_ite _ (cpiFree_bind (cpiFree_applySidePay _ _ _) fun _ => hTail2) hTail2)
  exact cpiFree_ite _ (cpiFree_bind (cpiFree_mulDiv64Ceil _ _ _) fun _ => cpiFree_bind (cpiFree_require _ _) fun _ => hTail1) hTail1

private theorem cpiFree_handleUpdateOracle (i : Ptr) : CpiHandlerFree (handleUpdateOracle i) := by
  unfold handleUpdateOracle
  refine cpiFree_bind (cpiFree_unpack_updateOracle i) fun _ => ?_
  refine cpiFree_bind (cpiFree_require _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_requireSigner _) fun _ => ?_
  refine cpiFree_bind (cpiFree_requireWritable _) fun _ => ?_
  refine cpiFree_bind (cpiFree_checkOwnedMagic _ _ _ _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_loadU8 _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_require _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_requireKeyEq _ _ _) fun _ => ?_
  refine cpiFree_bind cpiFree_getClockSlot fun _ => ?_
  refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_require _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_loadU8 _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_require _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
  refine cpiFree_ite _ (cpiFree_bind (cpiFree_require _ _) fun _ => cpiFree_oracleTail _ _ _ _ _ _ _ _) ?_
  refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ =>
    cpiFree_bind (cpiFree_mulDiv64 _ _ _) fun _ =>
    cpiFree_bind (cpiFree_require _ _) fun _ =>
    cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
  apply cpiFree_ite
  · exact cpiFree_bind (cpiFree_require _ _) fun _ => cpiFree_oracleTail _ _ _ _ _ _ _ _
  · apply cpiFree_ite
    · exact cpiFree_bind (cpiFree_pure _) fun _ => cpiFree_bind (cpiFree_require _ _) fun _ => cpiFree_oracleTail _ _ _ _ _ _ _ _
    · exact cpiFree_bind (cpiFree_mulDiv64 _ _ _) fun _ => cpiFree_bind (cpiFree_require _ _) fun _ => cpiFree_oracleTail _ _ _ _ _ _ _ _

private theorem oracleTail_frame {mData : Ptr} (hv : SpanValid mData Market.size)
    (oiL oiS newPrice oldPrice fundE6 curSlot : UInt64) (fundSign : UInt8)
    {s2 t : SvmState} (hRoom2 : MathSpecs.StackRoom s2 500)
    (hTail : (have maxOiCur := if oiL > oiS then oiL else oiS;
      have __do_jp := fun _ : Unit =>
        have __do_jp := fun _ : Unit =>
          have __do_jp := fun _ : Unit => do
            Market.set_markPrice mData newPrice
            Market.set_lastOracleSlot mData curSlot
          if fundE6 > 0 then (simplePrivate% applySidePay) mData (fundSign != 0) fundE6 >>= __do_jp
          else __do_jp ()
        if newPrice > oldPrice then
          (simplePrivate% applySidePay) mData true (if newPrice ≥ oldPrice then newPrice - oldPrice else oldPrice - newPrice) >>= __do_jp
        else if oldPrice > newPrice then
          (simplePrivate% applySidePay) mData false (if newPrice ≥ oldPrice then newPrice - oldPrice else oldPrice - newPrice) >>= __do_jp
        else __do_jp ()
      if maxOiCur > 0 then
        mulDiv64Ceil maxOiCur newPrice POS_SCALE >>= fun curNot =>
        SolanaM.require (decide (curNot ≤ MAX_MKT_NOTIONAL)) PErr.oiLimitExceeded >>= __do_jp
      else __do_jp ()) s2 = .ok () t) :
    MemStackOr s2 t (oracleWriteSpan mData) := by
  dsimp only at hTail
  have ⟨s3, hFr3, hRoom3, hSide1⟩ : ∃ s3, MemStackOr s2 s3 (fun _ => False) ∧
      MathSpecs.StackRoom s3 200 ∧
      (have __do_jp := fun _ : Unit =>
        have __do_jp := fun _ : Unit => do
          Market.set_markPrice mData newPrice
          Market.set_lastOracleSlot mData curSlot
        if fundE6 > 0 then (simplePrivate% applySidePay) mData (fundSign != 0) fundE6 >>= __do_jp
        else __do_jp ()
      if newPrice > oldPrice then
        (simplePrivate% applySidePay) mData true (if newPrice ≥ oldPrice then newPrice - oldPrice else oldPrice - newPrice) >>= __do_jp
      else if oldPrice > newPrice then
        (simplePrivate% applySidePay) mData false (if newPrice ≥ oldPrice then newPrice - oldPrice else oldPrice - newPrice) >>= __do_jp
      else __do_jp ()) s3 = .ok () t := by
    by_cases hgt : 0 < (if oiL > oiS then oiL else oiS)
    · simp only [hgt, ↓reduceIte] at hTail
      step hTail into _, s3a, mdc
      have hf := MathSpecs.mulDiv64Ceil_full_spec _ _ _ _ _ _ (hRoom2.mono (by decide)) mdc
      step hTail into ⟨⟩, s3, hRq
      obtain ⟨_, hs3⟩ := (require_ok_iff ..).mp hRq; subst s3
      exact ⟨s3a, fun x hx => hf.2.2.2.2.2.2.1 x (fun h => hx (Or.inl h)),
        (hf.2.2.2.2.2.1.room_after hRoom2).mono (by decide), hTail⟩
    · simp only [hgt, ↓reduceIte] at hTail
      exact ⟨s2, MemStackOr.refl s2 _, hRoom2.mono (by decide), hTail⟩
  dsimp only at hSide1
  have ⟨s4, hFr4, hRoom4, hSide2⟩ : ∃ s4, MemStackOr s3 s4 (inSpan (mData + Market.kLongOff) 16) ∧
      MathSpecs.StackRoom s4 100 ∧
      (have __do_jp := fun _ : Unit => do
        Market.set_markPrice mData newPrice
        Market.set_lastOracleSlot mData curSlot
      if fundE6 > 0 then (simplePrivate% applySidePay) mData (fundSign != 0) fundE6 >>= __do_jp
      else __do_jp ()) s4 = .ok () t := by
    by_cases h1 : newPrice > oldPrice
    · simp only [h1, ↓reduceIte] at hSide1
      step hSide1 into ⟨⟩, s4, hs1
      have ha := applySidePay_frame mData hv true _ (by decide) hRoom3 hs1
      exact ⟨s4, ha.1, ha.2.mono (by decide), hSide1⟩
    · simp only [h1, ↓reduceIte] at hSide1
      by_cases h2 : oldPrice > newPrice
      · simp only [h2, ↓reduceIte] at hSide1
        step hSide1 into ⟨⟩, s4, hs1
        have ha := applySidePay_frame mData hv false _ (by decide) hRoom3 hs1
        exact ⟨s4, ha.1, ha.2.mono (by decide), hSide1⟩
      · simp only [h2, ↓reduceIte] at hSide1
        exact ⟨s3, MemStackOr.refl s3 _, hRoom3.mono (by decide), hSide1⟩
  dsimp only at hSide2
  have ⟨s5, hFr5, hSet⟩ : ∃ s5, MemStackOr s4 s5 (inSpan (mData + Market.kLongOff) 16) ∧
      (do Market.set_markPrice mData newPrice; Market.set_lastOracleSlot mData curSlot) s5 = .ok () t := by
    by_cases hf : fundE6 > 0
    · simp only [hf, ↓reduceIte] at hSide2
      step hSide2 into ⟨⟩, s5, hs2
      exact ⟨s5, (applySidePay_frame mData hv _ _ (by decide) hRoom4 hs2).1, hSide2⟩
    · simp only [hf, ↓reduceIte] at hSide2
      exact ⟨s4, MemStackOr.refl s4 _, hSide2⟩
  step hSet into ⟨⟩, s6, hSetP
  obtain ⟨_, wP⟩ := Market.read_after_set_markPrice _ _ _ _ hv hSetP
  obtain ⟨_, wS⟩ := Market.read_after_set_lastOracleSlot _ _ _ _ hv hSet
  have hv2 : mData.toNat + 464 < 2 ^ 64 := hv.2
  have hM80 : Market.markPriceOff.toNat = 80 := rfl
  have hM88 : Market.lastOracleSlotOff.toNat = 88 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have hLift80 {sa sb off} (hoff : off = Market.markPriceOff ∨ off = Market.lastOracleSlotOff)
      (hw : StructMemWrites mData [⟨off, 8⟩] sa sb) : MemStackOr sa sb (oracleWriteSpan mData) :=
    MemStackOr.weaken (fun x ⟨g, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      unfold oracleWriteSpan; left
      change inSpan (mData + off) 8 x at hx
      unfold inSpan at hx ⊢
      have h80 := u64_add_toNat_noWrap (a := mData) (b := Market.markPriceOff) (by omega)
      rcases hoff with rfl | rfl
      · rw [h80, hM80, h8, h16] at *; omega
      · have h88 := u64_add_toNat_noWrap (a := mData) (b := Market.lastOracleSlotOff) (by omega)
        rw [h88, hM88, h8] at hx; rw [h80, hM80, h16]; omega) hw
  exact (((hFr3.weaken fun _ h => h.elim).trans_same
    (hFr4.weaken fun _ h => Or.inr h)).trans_same
    (hFr5.weaken fun _ h => Or.inr h)).trans_same
    ((hLift80 (Or.inl rfl) wP).trans_same (hLift80 (Or.inr rfl) wS))

private theorem updateOracle_frame {c metas signers ix p t}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.UpdateOracleAccs.Bundle c metas signers ix p,
      ∃ old, c.accts b.mktKey = some old ∧ old.owner = p ∧ old.data.size = Market.size.toNat ∧
      (mktOf old).magic = MAGIC_MARKET ∧ metaIsWritable metas b.mktKey = true ∧
      SpanValid b.mktData Market.size ∧
      MemStackOr b.tx.sPre t (oracleWriteSpan b.mktData) := by
  unfold handleUpdateOracle at run
  step run into ⟨_, _, _, _⟩, _, unpack
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl⟩ := Lifecycle.UpdateOracleAccs.unpack_sound bounds unpack
  obtain ⟨_, run⟩ := bind_require_ok run
  let i : Fin 2 := 0; let j : Fin 2 := 1
  step run into ⟨⟩, _, sig
  obtain ⟨_, rfl⟩ := b.tx.lift_checkSigner (b.allNonDup j) sig
  step run into ⟨⟩, _, wrt
  obtain ⟨hWrt, rfl⟩ := b.tx.lift_checkWritable (b.allNonDup i) wrt
  step run into ⟨⟩, _, owned
  obtain ⟨rfl, old, hOld, hOwn, size, hMag, hv⟩ :=
    b.tx.lift_checkOwnedMagic (b.allNonDup i) (by decide) owned
  step run into _, sA, gs
  have hsA := ((Market.get_status_ok_iff ..).mp gs).2; subst sA
  obtain ⟨_, run⟩ := bind_require_ok run
  step run into ⟨⟩, sB, ro
  have hsB := ((Market.require_oracleAuth_ok_iff ..).mp ro).2; subst sB
  step run into curSlot, sClk, getSlot
  have ⟨hClk, hRoomClk⟩ : MemStackOr b.tx.sPre sClk (fun _ => False) ∧ MathSpecs.StackRoom sClk 1000 := by
    have hClk0 : getClockSlotWithErr Err.invalidAccountData b.tx.sPre = .ok curSlot sClk := by
      simpa only [Percolator.Core.Kernels.getClockSlot, getClockSlotWithErr, getClock, loadU64, u64_add_0] using getSlot
    have hf := getClockSlotWithErr_preserves_bundle b.tx (dirty := [])
      (MemStackOr.refl b.tx.sPre _) (by change 41 ≤ STACK_MEM_HI.toNat; decide)
      (Nat.le_refl _) (by change STACK_MEM_HI.toNat % 8 = 0; decide) hClk0
    refine ⟨hf.2.2.2.2.2.1, ?_⟩
    unfold MathSpecs.StackRoom; rw [hf.2.2.1]
    change 1000 ≤ (STACK_MEM_HI - 40).toNat ∧ (STACK_MEM_HI - 40).toNat ≤ STACK_MEM_HI.toNat
    decide
  step run into lastSlot, s1, gl
  rw [((Market.get_lastOracleSlot_ok_iff ..).mp gl).2] at run
  obtain ⟨_, run⟩ := bind_require_ok run
  step run into newPrice, _, l1; rw [((loadU64_ok_iff ..).mp l1).2] at run
  step run into fundSign, _, l2; rw [((loadU8_ok_iff ..).mp l2).2] at run
  step run into fundE6, _, l3; rw [((loadU64_ok_iff ..).mp l3).2] at run
  obtain ⟨_, run⟩ := bind_require_ok run
  step run into oldPrice, _, gp; rw [((Market.get_markPrice_ok_iff ..).mp gp).2] at run
  step run into oiL, _, go1; rw [((Market.get_oiLong_ok_iff ..).mp go1).2] at run
  step run into oiS, _, go2; rw [((Market.get_oiShort_ok_iff ..).mp go2).2] at run
  step run into rL, _, gr1; rw [((Market.get_rawBasisLong_ok_iff ..).mp gr1).2] at run
  step run into rS, _, gr2; rw [((Market.get_rawBasisShort_ok_iff ..).mp gr2).2] at run
  dsimp only at run
  have hMktMag : (mktOf old).magic = MAGIC_MARKET := by rw [mkt_magic_eq_u32]; exact hMag
  refine ⟨b, old, hOld, hOwn, size, hMktMag, hWrt, hv, ?_⟩
  by_cases he : (oiL == 0 && oiS == 0 && rL == 0 && rS == 0) = true
  · simp only [he, ↓reduceIte] at run
    step run into ⟨⟩, s2, hReq
    rw [((require_ok_iff ..).mp hReq).2] at run
    exact (hClk.weaken fun _ h => h.elim).trans_same
      (oracleTail_frame hv oiL oiS newPrice oldPrice fundE6 curSlot fundSign
        (hRoomClk.mono (by decide)) run)
  · have hef : (oiL == 0 && oiS == 0 && rL == 0 && rS == 0) = false := Bool.eq_false_iff.mpr he
    simp only [hef, Bool.false_eq_true, ↓reduceIte] at run
    step run into _, _, gm; rw [((Market.get_maxMoveBps_ok_iff ..).mp gm).2] at run
    step run into maxAllowed, s2a, md1
    have hf1 := MathSpecs.mulDiv64_full_spec _ _ _ _ _ _ (hRoomClk.mono (by decide)) md1
    have hR2a : MathSpecs.StackRoom s2a 900 := (hf1.2.2.2.2.1.room_after hRoomClk).mono (by decide)
    have hF1 : MemStackOr sClk s2a (fun _ => False) := fun x hx => hf1.2.2.2.2.2.1 x (fun h => hx (Or.inl h))
    obtain ⟨_, run⟩ := bind_require_ok run
    step run into fcfg, _, gf; rw [((Market.get_fundingCfg_ok_iff ..).mp gf).2] at run
    by_cases hf0 : fcfg == 0
    · simp only [hf0, ↓reduceIte] at run
      step run into ⟨⟩, s2, hReq
      rw [((require_ok_iff ..).mp hReq).2] at run
      exact ((hClk.trans_same hF1).weaken fun _ h => h.elim).trans_same
        (oracleTail_frame hv oiL oiS newPrice oldPrice fundE6 curSlot fundSign
          (hR2a.mono (by decide)) run)
    · have hff : (fcfg == 0) = false := Bool.eq_false_iff.mpr hf0
      simp only [hff, Bool.false_eq_true, ↓reduceIte] at run
      by_cases hdt : ((if curSlot - lastSlot < SLOTS_PER_8H * 10 then curSlot - lastSlot else SLOTS_PER_8H * 10) == 0 ||
          (maxAllowed - (if newPrice ≥ oldPrice then newPrice - oldPrice else oldPrice - newPrice)) == 0) = true
      · simp only [hdt, ↓reduceIte] at run
        step run into _, s2b, hp
        obtain ⟨_, hs⟩ := (pure_ok_iff ..).mp hp; subst s2b
        step run into ⟨⟩, s2, hReq
        rw [((require_ok_iff ..).mp hReq).2] at run
        exact ((hClk.trans_same hF1).weaken fun _ h => h.elim).trans_same
          (oracleTail_frame hv oiL oiS newPrice oldPrice fundE6 curSlot fundSign
            (hR2a.mono (by decide)) run)
      · have hdtf := Bool.eq_false_iff.mpr hdt
        simp only [hdtf, Bool.false_eq_true, ↓reduceIte] at run
        step run into _, s2b, md2
        have hf2 := MathSpecs.mulDiv64_full_spec _ _ _ _ _ _ (hR2a.mono (by decide)) md2
        have hF2 : MemStackOr s2a s2b (fun _ => False) := fun x hx => hf2.2.2.2.2.2.1 x (fun h => hx (Or.inl h))
        have hR2b : MathSpecs.StackRoom s2b 500 := (hf2.2.2.2.2.1.room_after hR2a).mono (by decide)
        step run into ⟨⟩, s2, hReq
        rw [((require_ok_iff ..).mp hReq).2] at run
        exact (((hClk.trans_same hF1).trans_same hF2).weaken fun _ h => h.elim).trans_same
          (oracleTail_frame hv oiL oiS newPrice oldPrice fundE6 curSlot fundSign
            (hR2b.mono (by decide)) run)

theorem updateOracle_pres (w : TypedWorld) : HandlerPres w .updateOracle := by
  intro c metas signers ix hCpi sPost hB hInv _ _ hRun
  obtain ⟨hRun0, hCmt⟩ := handler_of_cpiFree cpiFree_handleUpdateOracle hRun
  obtain ⟨b, old, hold, hOldOwn, hOldSz, hOldMag, hWrt, hMktHv, hMem0⟩ := updateOracle_frame hB hRun0
  let sPost0 := { sPost with cpiHandler := defaultCpiHandler }
  have hMem0' : MemStackOr b.tx.sPre sPost0 (oracleWriteSpan b.mktData) := hMem0
  have hSzLe : Market.size.toNat ≤ (b.tx.acct ⟨0, by decide⟩).data.size := by
    unfold TxSlotBundle.acct; rw [show b.tx.key ⟨0, by decide⟩ = b.mktKey from rfl,
      acctOrEmpty_some_eq hold, hOldSz]; exact Nat.le_refl _
  have hFrame : MemStackOr b.tx.sPre sPost0 (b.tx.inDirtyDataSlots [0]) :=
    hMem0'.weaken fun _ hx => inDirtyDataSlots_sub b.tx (b.allNonDup ⟨0, by decide⟩) (by decide)
      hSzLe (oracleWriteSpan_sub hMktHv hx)
  obtain ⟨aPost, haPost, hPostOwn, hPostSz, _, hReadPost⟩ := Market.readBytes_commitTx b.tx rfl hFrame
    (b.allNonDup ⟨0, by decide⟩) hold (by rw [hOldSz]; exact Nat.le_refl _) hWrt
  rw [show b.tx.key ⟨0, by decide⟩ = b.mktKey from rfl] at haPost
  have hPreEq := Market.readBytes_eq_read_pre b.tx (b.allNonDup ⟨0, by decide⟩) hSzLe
  unfold TxSlotBundle.acct at hPreEq
  rw [show b.tx.key ⟨0, by decide⟩ = b.mktKey from rfl, acctOrEmpty_some_eq hold] at hPreEq
  have hFields := oracle_preserves_invs_fields hMktHv hMem0'
  change Market.readBytes aPost.data = Market.read sPost0 b.mktData at hReadPost
  change Market.readBytes old.data = Market.read b.tx.sPre b.mktData at hPreEq
  rw [← hCmt]
  obtain ⟨dA, vA, hD, hDl, _, _, hV, hVi, _, _, _, _, hMk, _⟩ := id hInv
  have hNeDex : b.mktKey ≠ w.dexKey := fun h => by
    rw [h, hD] at hold; cases hold; exact absurd hDl.2.1 (by rw [hOldSz]; decide)
  have hNeVault : b.mktKey ≠ w.vaultKey := fun h => by
    rw [h, hV] at hold; cases hold; exact absurd hVi.2.1 (by rw [hOldSz]; decide)
  have hOldM : IsMktAcct w.progId old := ⟨hOldOwn, hOldSz, hOldMag⟩
  refine stepFacts_of_single_clean_slot hB hInv (fun k => k = b.mktKey)
    (b.tx.inDirtyDataSlots [0])
    (fun x hx hNW => memStackOr_accMem hFrame x hx hNW)
    (disj_of_inDirtyDataSlots b.tx (fun k => k = b.mktKey) fun i hi => by
      have hi0 : i = ⟨0, by decide⟩ := Fin.ext (List.mem_singleton.mp hi)
      subst hi0; rfl)
    (Ne.symm hNeDex) (Ne.symm hNeVault) ?_ ?_ ?_ ?_
  · intro k a' hk hka' _ hMd
    subst hk
    rw [haPost] at hka'; cases hka'
    have hOldDex : (mktOf old).dex = w.dexKey := by
      unfold mktOf at hMd ⊢; rw [hReadPost, hFields.2.2.2.1, ← hPreEq] at hMd; exact hMd
    have hGI := hMk b.mktKey old hold hOldM hOldDex
    unfold mktOf at hGI ⊢
    rw [hReadPost]
    rw [hPreEq] at hGI
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hFields.2.2.2.2.2.1]; exact hGI.1
    · rw [hFields.2.2.2.2.2.2.1]; exact hGI.2.1
    · rw [hFields.2.2.1]; exact hGI.2.2.1
    · rw [hFields.2.2.2.2.2.2.2.1, hFields.2.2.2.2.2.2.2.2.2.2.2.1]; exact hGI.2.2.2.1
    · intro h0; rw [hFields.2.2.1] at h0; rw [hFields.2.2.2.2.2.2.2.2.2.2.2.1]; exact hGI.2.2.2.2.1 h0
    · intro hs; rw [hFields.2.1] at hs; rw [hFields.2.2.2.2.2.2.2.2.1, hFields.2.2.2.2.2.2.2.2.2.1]
      exact hGI.2.2.2.2.2 hs
  · intro k a' hk hka' hPl _
    subst hk; rw [haPost] at hka'; cases hka'
    exact absurd hPl (not_isPflAcct_of_size_ne (by rw [hPostSz, hOldSz]; decide))
  · intro k a hk hka _ hMd
    subst hk; rw [hold] at hka; cases hka
    refine ⟨aPost, haPost, Or.inl ⟨⟨hPostOwn.trans hOldOwn, hPostSz.trans hOldSz, ?_⟩, ?_, ?_⟩⟩
    · unfold mktOf; rw [hReadPost, hFields.1, ← hPreEq]; exact hOldMag
    · unfold mktOf at hMd ⊢; rw [hReadPost, hFields.2.2.2.1, ← hPreEq]; exact hMd
    · unfold mktAuthKeys mktOf
      rw [hReadPost, hPreEq]
      simp only [hFields.2.2.2.2.1, hFields.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hFields.2.2.2.2.2.2.2.2.2.2.2.2.2, hFields.2.2.2.2.2.2.2.2.2.2.1]
  · intro k a hk hka hRl
    subst hk; rw [hold] at hka; cases hka
    exact absurd hRl (not_isRetiredAcct_of_mkt hOldMag)

end UpdateOracleSec

private theorem lamports_disj_inSlotHeaderOrData {c metas signers ix p k}
    (b : TxSlotBundle c metas signers ix p k) {i : Fin k} (ndi : b.nonDup i = true)
    (j : Nat) (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    ∀ x : UInt64, inSlotHeaderOrData (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
      (c.acctOrEmpty (metas[j]'hj).key).data.size x →
      ¬ inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x := by
  intro x hx hLam
  have hIi := serializeTx_slot_info c metas signers ix p b.hB (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i ndi)
  have hIj := serializeTx_slot_info c metas signers ix p b.hB hj hndj
  unfold inSpan at hLam
  unfold TxSlotBundle.slotPtr TxSlotBundle.specs at hLam
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hP72 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i.val)
    (b := ABI.accLamportsOffset) (by omega)
  rw [hP72, h72, h8] at hLam
  by_cases hEq : i.val = j
  · unfold inSlotHeaderOrData at hx
    have h40c : (40 : UInt64).toNat = 40 := rfl
    have h80c : (80 : UInt64).toNat = 80 := rfl
    have h88c : ABI.accDataOffset.toNat = 88 := rfl
    have h40 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (b := 40) (by omega)
    have h80 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (b := 80) (by omega)
    have h88 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
      (b := ABI.accDataOffset) (by omega)
    rw [hEq] at hLam
    rcases hx with h | h | h <;> unfold inSpanNat at h
    · rw [h40] at h; omega
    · rw [h80] at h; omega
    · unfold AccountView.dataPtr at h; rw [h88, h88c] at h; omega
  · have hDisj := serializeTx_nonDup_disj_slots c metas signers ix p b.hB
      (Nat.lt_of_lt_of_le i.isLt b.hLen) hj hEq (b.hNonDup i ndi) hndj
    have hFullJ := inSlotHeaderOrData_sub_inSlotFull hIj.2.1 hx
    unfold inSlotFull inSpanNat at hFullJ
    rcases hDisj with h1 | h2 <;> omega

/-! ## 4. Op 19 `closeAccount_pres` -/

local macro "getField" h:ident " via " thm:ident : tactic =>
  `(tactic| (step $h:ident into _, _, gf; rw [(($thm:ident ..).mp gf).2] at $h:ident))

section CloseAccountSec

private theorem setLamports_memStackOr {c metas signers ix p k}
    (b : TxSlotBundle c metas signers ix p k) {i : Fin k} (ndi : b.nonDup i = true)
    {v : UInt64} {s t : SvmState} (h : AccountView.setLamports (b.slotPtr i.val) v s = .ok () t) :
    MemStackOr s t (inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8) := by
  have hIi := b.slot_info ndi
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have hNW : (b.slotPtr i.val + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by omega)]; omega
  unfold AccountView.setLamports at h
  obtain rfl := (rawStoreU64_ok_iff ..).mp h
  intro x hx
  exact mem_writeU64_outside_span s (b.slotPtr i.val + ABI.accLamportsOffset) x v hNW
    (fun hIn => hx (Or.inr hIn))

private theorem cpiFree_handleCloseAccount (i : Ptr) : CpiHandlerFree (handleCloseAccount i) := by
  unfold handleCloseAccount
  refine cpiFree_bind (cpiFree_unpack_close i) fun _ => ?_
  refine cpiFree_bind (cpiFree_requireSigner _) fun _ => ?_
  refine cpiFree_bind (cpiFree_requireWritable _) fun _ => ?_
  refine cpiFree_bind (cpiFree_requireWritable _) fun _ => ?_
  refine cpiFree_bind (cpiFree_requireKeyNe _ _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_requireKeyEq _ _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_dataLen _) fun _ => ?_
  refine cpiFree_bind (cpiFree_loadU32 _ _) fun _ => ?_
  have hTail : ∀ (data acc dest cw : UInt64), CpiHandlerFree (do
      zeroWordsRun data cw
      PortfolioHeader.set_magic data MAGIC_CLOSED
      let accLam ← AccountView.lamports acc
      let destLam ← AccountView.lamports dest
      AccountView.setLamports dest (← checkedAdd64 destLam accLam)
      AccountView.setLamports acc 0) := fun _ _ _ _ =>
    cpiFree_bind (cpiFree_zeroWordsRun _ _) fun _ =>
    cpiFree_bind (cpiFree_storeU32 _ _ _) fun _ =>
    cpiFree_bind (cpiFree_lamports _) fun _ =>
    cpiFree_bind (cpiFree_lamports _) fun _ =>
    cpiFree_bind (cpiFree_checkedAdd64 _ _) fun _ =>
    cpiFree_bind (cpiFree_setLamports _ _) fun _ => cpiFree_setLamports _ _
  refine cpiFree_ite _ (cpiFree_bind (cpiFree_require _ _) fun _ =>
    cpiFree_bind (cpiFree_requireKeyEq _ _ _) fun _ =>
    cpiFree_bind (cpiFree_loadU64 _ _) fun _ =>
    cpiFree_bind (cpiFree_loadU64 _ _) fun _ =>
    cpiFree_bind (cpiFree_loadU64 _ _) fun _ =>
    cpiFree_bind (cpiFree_loadU64 _ _) fun _ =>
    cpiFree_bind (cpiFree_require _ _) fun _ =>
    cpiFree_bind (cpiFree_checkAllLegsFlatLoop _ _) fun _ =>
    cpiFree_bind (cpiFree_pure _) fun _ => hTail _ _ _ _) ?_
  refine cpiFree_ite _ (cpiFree_bind (cpiFree_require _ _) fun _ =>
    cpiFree_bind (cpiFree_loadU8 _ _) fun _ =>
    cpiFree_bind (cpiFree_require _ _) fun _ =>
    cpiFree_bind (cpiFree_loadU64 _ _) fun _ =>
    cpiFree_bind (cpiFree_loadU64 _ _) fun _ =>
    cpiFree_bind (cpiFree_loadU64 _ _) fun _ =>
    cpiFree_bind (cpiFree_loadU64 _ _) fun _ =>
    cpiFree_bind (cpiFree_loadU64 _ _) fun _ =>
    cpiFree_bind (cpiFree_loadU64 _ _) fun _ =>
    cpiFree_bind (cpiFree_loadU64 _ _) fun _ =>
    cpiFree_bind (cpiFree_loadU64 _ _) fun _ =>
    cpiFree_bind (cpiFree_loadU64 _ _) fun _ =>
    cpiFree_bind (cpiFree_loadU64 _ _) fun _ =>
    cpiFree_bind (cpiFree_loadU64 _ _) fun _ =>
    cpiFree_bind (cpiFree_require _ _) fun _ =>
    cpiFree_bind (cpiFree_pure _) fun _ => hTail _ _ _ _) ?_
  exact cpiFree_bind (fun _ _ _ _ hf => by simp only [SolanaM.fail] at hf; cases hf)
    fun _ => hTail _ _ _ _

private theorem closeAccount_frame {c metas signers ix p t}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Percolator.Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix p,
      ∃ old, c.accts b.accKey = some old ∧ old.owner = p ∧
      ((old.data.size = PflOff.size.toNat ∧ (pflOf old).magic = MAGIC_PORTFOLIO) ∨
       (old.data.size = Market.size.toNat ∧ (mktOf old).magic = MAGIC_MARKET)) ∧
      metaIsWritable metas b.accKey = true ∧
      t.readU32 b.accData = MAGIC_CLOSED ∧
      MemStackOr b.tx.sPre t (fun x =>
        b.tx.inDirtyDataSlots [0] x ∨
        inSpan (b.tx.slotPtr 0 + ABI.accLamportsOffset) 8 x ∨
        inSpan (b.tx.slotPtr b.destCanon.val + ABI.accLamportsOffset) 8 x) := by
  unfold handleCloseAccount at run
  step run into ⟨_, _, _, _, _⟩, _, unpack
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl⟩ :=
    Percolator.Core.SimpleOps.CloseAccountAccs.unpack_sound bounds unpack
  let i : Fin 3 := 0
  let a : Fin 3 := 1
  have ni : b.tx.nonDup i = true := b.acc_nonDup
  have na : b.tx.nonDup a = true := b.authority_nonDup
  have nj := b.dest_canon_nonDup
  step run into ⟨⟩, _, sig
  obtain ⟨_, rfl⟩ := b.tx.lift_checkSigner na sig
  step run into ⟨⟩, _, wrtA
  obtain ⟨wi, rfl⟩ := b.tx.lift_checkWritable ni wrtA
  step run into ⟨⟩, _, wrtD
  obtain ⟨_, rfl⟩ := b.tx.lift_checkWritable nj wrtD
  step run into ⟨⟩, _, neq
  obtain ⟨distinct, rfl⟩ := (requireKeyNe_ok_iff ..).mp neq
  change readPubkey b.tx.sPre (AccountView.keyPtr (b.tx.slotPtr i.val)) ≠
    readPubkey b.tx.sPre (AccountView.keyPtr (b.tx.slotPtr b.destCanon.val)) at distinct
  rw [b.tx.lift_read_keyPtr ni, b.tx.lift_read_keyPtr nj, b.dest_canon_key] at distinct
  have hne : i ≠ b.destCanon := fun h => distinct ((congrArg b.tx.key h).trans b.dest_canon_key)
  step run into ⟨⟩, _, own
  obtain ⟨hOwn0, rfl⟩ := (requireKeyEq_ok_iff ..).mp own
  have hOwnPre : (b.tx.acct i).owner = p := by
    have hO1 := (b.tx.slot_info ni).2.2.2.2.1
    have hPk := b.tx.lift_progId
    change readPubkey b.tx.sPre (AccountView.ownerPtr (b.tx.slotPtr i.val)) = readPubkey b.tx.sPre b.tx.progIdPtr at hOwn0
    rw [hO1, hPk] at hOwn0; exact hOwn0
  step run into size, _, len
  change rawLoadU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) b.tx.sPre = .ok size _ at len
  obtain ⟨hSzVal, rfl⟩ := (rawLoadU64_ok_iff ..).mp len
  have info : size = UInt64.ofNat (b.tx.acct i).data.size := by
    rw [hSzVal]; exact (b.tx.slot_info ni).2.2.2.2.2.2.1
  have hSzB := bounds.2.1 (b.tx.accMeta i)
    (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.tx.hLen))
  change (b.tx.acct i).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 at hSzB
  have lenNat : (UInt64.ofNat (b.tx.acct i).data.size).toNat = (b.tx.acct i).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  step run into magic, _, gmag
  have hmState := ((PortfolioHeader.get_magic_ok_iff ..).mp gmag).2
  have hmVal := ((PortfolioHeader.get_magic_ok_iff ..).mp gmag).1
  rw [hmState] at run
  have hTail : ∀ (closeSize : UInt64) (szEq : closeSize = size)
      (hOld : ∃ old, c.accts b.accKey = some old ∧ old.owner = p ∧
        ((old.data.size = PflOff.size.toNat ∧ (pflOf old).magic = MAGIC_PORTFOLIO) ∨
         (old.data.size = Market.size.toNat ∧ (mktOf old).magic = MAGIC_MARKET)))
      (fit4 : 4 ≤ closeSize.toNat) (align8 : closeSize.toNat % 8 = 0)
      (hRun : (do
        zeroWordsRun (AccountView.dataPtr (b.tx.slotPtr 0)) (closeSize >>> 3)
        PortfolioHeader.set_magic (AccountView.dataPtr (b.tx.slotPtr 0)) MAGIC_CLOSED
        let accLam ← AccountView.lamports (b.tx.slotPtr 0)
        let destLam ← AccountView.lamports b.destPtr
        AccountView.setLamports b.destPtr (← checkedAdd64 destLam accLam)
        AccountView.setLamports (b.tx.slotPtr 0) 0) b.tx.sPre = .ok () t),
      ∃ old, c.accts b.accKey = some old ∧ old.owner = p ∧
        ((old.data.size = PflOff.size.toNat ∧ (pflOf old).magic = MAGIC_PORTFOLIO) ∨
         (old.data.size = Market.size.toNat ∧ (mktOf old).magic = MAGIC_MARKET)) ∧
        metaIsWritable metas b.accKey = true ∧
        t.readU32 b.accData = MAGIC_CLOSED ∧
        MemStackOr b.tx.sPre t (fun x =>
          b.tx.inDirtyDataSlots [0] x ∨
          inSpan (b.tx.slotPtr 0 + ABI.accLamportsOffset) 8 x ∨
          inSpan (b.tx.slotPtr b.destCanon.val + ABI.accLamportsOffset) 8 x) := by
    intro closeSize szEq hOld fit4 align8 hRun
    obtain ⟨old, hOldAcc, hOldOwn, hOldCase⟩ := hOld
    have hv := b.tx.slot_dataSpanValid_of_eq ni (hSzVal.symm.trans szEq.symm)
    have hs : closeSize.toNat ≤ (b.tx.acct i).data.size := by
      rw [szEq, info, lenNat]; exact Nat.le_refl _
    step hRun into ⟨⟩, s0, zero
    step hRun into ⟨⟩, s1, setMag
    have ⟨w0, _, _, _, _, _, _, _, _⟩ := zeroInit_all_zero_fields _ _ hv align8 zero
    have hFitM : PortfolioHeader.magicOff.toNat + 4 ≤ closeSize.toNat := by
      change 0 + 4 ≤ closeSize.toNat; omega
    obtain ⟨rm1, w1⟩ := storeU32_at_spec hv hFitM setMag
    have hFr0 : MemStackOr b.tx.sPre s1 (b.tx.inDirtyDataSlots [0]) :=
      ((MemStackOr.weaken (fun x ⟨g, hg, hx⟩ => by
          cases List.mem_singleton.mp hg
          unfold inFieldSpan at hx; rw [u64_add_0] at hx; exact hx) w0).trans_same
        (structMemWrites_within hv hFitM w1)).weaken
        (fun _ hx => inDirtyDataSlots_sub b.tx ni (by decide) hs hx)
    step hRun into accLam, sL1, hLam1
    rw [((rawLoadU64_ok_iff ..).mp hLam1).2] at hRun
    step hRun into destLam, sL2, hLam2
    rw [((rawLoadU64_ok_iff ..).mp hLam2).2] at hRun
    obtain ⟨⟨_, sum⟩, hRun⟩ := bind_checkedAdd64_ok hRun
    step hRun into ⟨⟩, s2, setDest
    have hFrD := setLamports_memStackOr b.tx nj (v := destLam + accLam) setDest
    have hFrA := setLamports_memStackOr b.tx ni (v := 0) hRun
    have hFrAll : MemStackOr b.tx.sPre t (fun x =>
        b.tx.inDirtyDataSlots [0] x ∨
        inSpan (b.tx.slotPtr 0 + ABI.accLamportsOffset) 8 x ∨
        inSpan (b.tx.slotPtr b.destCanon.val + ABI.accLamportsOffset) 8 x) :=
      ((hFr0.weaken fun _ hx => Or.inl hx).trans_same
        (hFrD.weaken fun _ hx => Or.inr (Or.inr hx))).trans_same
        (hFrA.weaken fun _ hx => Or.inr (Or.inl hx))
    have hMagClose : t.readU32 b.accData = MAGIC_CLOSED := by
      rw [show PortfolioHeader.magicOff = 0 from rfl, u64_add_0] at rm1
      change (s1.readU32 b.accData) = MAGIC_CLOSED at rm1
      have hEqAcc : b.accData = b.tx.dataPtr 0 := rfl
      have hNW4 : b.accData.toNat + 4 ≤ 2 ^ 64 := by
        have hvp : b.accData.toNat + closeSize.toNat < 2 ^ 64 := hv.2
        have : closeSize.toNat ≥ 4 := fit4
        omega
      have hAg : memEqRange t.mem s1.mem b.accData 4 := by
        intro x hx
        have hIi0 : (b.tx.slotPtr 0).toNat + 88 + (b.tx.acct i).data.size +
            ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := (b.tx.slot_info ni).2.1
        have hIj0 : (b.tx.slotPtr b.destCanon.val).toNat + 88 + (b.tx.acct b.destCanon).data.size +
            ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := (b.tx.slot_info nj).2.1
        have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
        have h88 : ABI.accDataOffset.toNat = 88 := rfl
        have h4 : (4 : UInt64).toNat = 4 := rfl
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hPD := u64_add_toNat_noWrap (a := b.tx.slotPtr 0) (b := ABI.accDataOffset) (by omega)
        have hNot1 : ¬ inSpan (b.tx.slotPtr 0 + ABI.accLamportsOffset) 8 x := by
          intro hIn
          have hP72 := u64_add_toNat_noWrap (a := b.tx.slotPtr 0) (b := ABI.accLamportsOffset) (by omega)
          unfold inSpan at hx hIn
          rw [hP72, h72] at hIn
          rw [hEqAcc] at hx
          unfold TxSlotBundle.dataPtr AccountView.dataPtr at hx
          rw [hPD, h88, h4] at hx; rw [h8] at hIn; omega
        have hNot2 : ¬ inSpan (b.tx.slotPtr b.destCanon.val + ABI.accLamportsOffset) 8 x := by
          intro hIn
          have hDisj : (b.tx.slotPtr 0).toNat + 88 + (b.tx.acct i).data.size +
              ABI.maxPermittedDataIncrease.toNat ≤ (b.tx.slotPtr b.destCanon.val).toNat ∨
              (b.tx.slotPtr b.destCanon.val).toNat + 88 + (b.tx.acct b.destCanon).data.size +
              ABI.maxPermittedDataIncrease.toNat ≤ (b.tx.slotPtr 0).toNat :=
            serializeTx_nonDup_disj_slots c metas signers ix p b.tx.hB
              (Nat.lt_of_lt_of_le i.isLt b.tx.hLen) (Nat.lt_of_lt_of_le b.destCanon.isLt b.tx.hLen)
              (Fin.val_ne_of_ne hne) (b.tx.hNonDup i ni) (b.tx.hNonDup b.destCanon nj)
          have hP72 := u64_add_toNat_noWrap (a := b.tx.slotPtr b.destCanon.val) (b := ABI.accLamportsOffset) (by omega)
          unfold inSpan at hx hIn
          rw [hP72, h72] at hIn
          rw [hEqAcc] at hx
          unfold TxSlotBundle.dataPtr AccountView.dataPtr at hx
          rw [hPD, h88] at hx
          rw [h4] at hx; rw [h8] at hIn
          rcases hDisj with h1 | h2 <;> omega
        have h12 := (hFrD.weaken fun _ h => Or.inl h).trans_same (hFrA.weaken fun _ h => Or.inr h)
        exact h12 x (fun hBad => by
          rcases hBad with hSt | (hD | hA)
          · have hLo : STACK_MEM_HI.toNat ≤ b.accData.toNat := hv.1
            unfold inSpan at hx; omega
          · exact hNot2 hD
          · exact hNot1 hA)
      rw [← rm1]; exact readU32_eq_of_memEqRange hNW4 hAg
    exact ⟨old, hOldAcc, hOldOwn, hOldCase, wi, hMagClose, hFrAll⟩
  have flatPres : ∀ (base idx : UInt64) {s u : SvmState},
      Percolator.Core.Kernels.checkAllLegsFlatLoop base idx s = .ok () u → u = s := by
    intro base idx s u hflat
    have hInd : ∀ n (k : UInt64) (s u : SvmState), MAX_LEGS.toNat - k.toNat ≤ n →
        Percolator.Core.Kernels.checkAllLegsFlatLoop base k s = .ok () u → u = s := by
      intro n
      induction n with
      | zero =>
        intro k s u hk hrun
        unfold Percolator.Core.Kernels.checkAllLegsFlatLoop at hrun
        have hge : k ≥ MAX_LEGS := UInt64.le_iff_toNat_le.mpr (by have : MAX_LEGS.toNat = 8 := rfl; omega)
        split at hrun
        · exact ((pure_ok_iff ..).mp hrun).2
        · contradiction
      | succ n ih =>
        intro k s u hk hrun
        unfold Percolator.Core.Kernels.checkAllLegsFlatLoop at hrun
        split at hrun
        · exact ((pure_ok_iff ..).mp hrun).2
        · rename_i hge
          getField hrun via Leg.get_active_ok_iff
          getField hrun via Leg.get_side_ok_iff
          obtain ⟨_, hrun⟩ := bind_require_ok hrun
          have hlt : k.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge (fun hc => hge (UInt64.le_iff_toNat_le.mpr hc))
          have hmax : MAX_LEGS.toNat = 8 := rfl
          have hadd : (k + 1).toNat = k.toNat + 1 := by
            rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
          rw [hmax] at hk
          exact ih (k + 1) _ _ (by rw [hmax, hadd]; omega) hrun
    exact hInd (MAX_LEGS.toNat - idx.toNat) idx s u (Nat.le_refl _) hflat
  by_cases hp : (magic == MAGIC_PORTFOLIO) = true
  · simp only [hp, ↓reduceIte] at run
    obtain ⟨sizeB, run⟩ := bind_require_ok run
    have szEq : PflOff.size = size := (beq_iff_eq.mp sizeB).symm
    have hSzEqNat : (b.tx.acct i).data.size = PflOff.size.toNat := by
      have := congrArg UInt64.toNat szEq; rw [info, lenNat] at this; exact this.symm
    have hSome : ∃ old, c.accts b.accKey = some old := by
      cases hc : c.accts b.accKey with
      | none =>
        have h0 : (b.tx.acct i).data.size = 0 := by
          unfold TxSlotBundle.acct; change (c.acctOrEmpty b.accKey).data.size = 0
          unfold Chain.acctOrEmpty; rw [hc]; rfl
        rw [h0] at hSzEqNat; exact absurd hSzEqNat (by decide)
      | some old => exact ⟨old, rfl⟩
    obtain ⟨old, hOldAcc⟩ := hSome
    have hAcctEq : b.tx.acct i = old := by
      unfold TxSlotBundle.acct; change c.acctOrEmpty b.accKey = old; exact acctOrEmpty_some_eq hOldAcc
    have hOldOwn : old.owner = p := by rw [← hAcctEq]; exact hOwnPre
    have hOldSz : old.data.size = PflOff.size.toNat := by rw [← hAcctEq]; exact hSzEqNat
    have hPre := PortfolioHeader.readBytes_eq_read_pre b.tx ni (by rw [hSzEqNat]; decide)
    rw [hAcctEq] at hPre
    have hMagPfl : (pflOf old).magic = MAGIC_PORTFOLIO := by
      unfold pflOf; rw [hPre]
      exact beq_iff_eq.mp hp |>.symm.trans hmVal |>.symm
    step run into ⟨⟩, sOwn, hOwnR
    rw [((PortfolioHeader.require_owner_ok_iff ..).mp hOwnR).2] at run
    obtain ⟨_, run⟩ := bind_require_ok run
    step run into ⟨⟩, sMid, hFlat
    have hFlatS := flatPres (AccountView.dataPtr (b.tx.slotPtr 0)) 0 hFlat
    subst sMid
    obtain ⟨cw, s1, hp1, ht1⟩ := (bind_ok_iff ..).mp run
    have ⟨hcw, hs1⟩ := (pure_ok_iff ..).mp hp1
    rw [hcw, hs1] at ht1
    exact ⟨b, hTail PflOff.size szEq ⟨old, hOldAcc, hOldOwn, Or.inl ⟨hOldSz, hMagPfl⟩⟩
      (by decide) (by decide) ht1⟩
  · have hpf : (magic == MAGIC_PORTFOLIO) = false := Bool.eq_false_iff.mpr hp
    simp only [hpf, Bool.false_eq_true, ↓reduceIte] at run
    by_cases hm : (magic == MAGIC_MARKET) = true
    · simp only [hm, ↓reduceIte] at run
      obtain ⟨sizeB, run⟩ := bind_require_ok run
      have szEq : Market.size = size := (beq_iff_eq.mp sizeB).symm
      have hSzEqNat : (b.tx.acct i).data.size = Market.size.toNat := by
        have := congrArg UInt64.toNat szEq; rw [info, lenNat] at this; exact this.symm
      have hSome : ∃ old, c.accts b.accKey = some old := by
        cases hc : c.accts b.accKey with
        | none =>
          have h0 : (b.tx.acct i).data.size = 0 := by
            unfold TxSlotBundle.acct; change (c.acctOrEmpty b.accKey).data.size = 0
            unfold Chain.acctOrEmpty; rw [hc]; rfl
          rw [h0] at hSzEqNat; exact absurd hSzEqNat (by decide)
        | some old => exact ⟨old, rfl⟩
      obtain ⟨old, hOldAcc⟩ := hSome
      have hAcctEq : b.tx.acct i = old := by
        unfold TxSlotBundle.acct; change c.acctOrEmpty b.accKey = old; exact acctOrEmpty_some_eq hOldAcc
      have hOldOwn : old.owner = p := by rw [← hAcctEq]; exact hOwnPre
      have hOldSz : old.data.size = Market.size.toNat := by rw [← hAcctEq]; exact hSzEqNat
      have hPre := Market.readBytes_eq_read_pre b.tx ni (by rw [hSzEqNat]; decide)
      rw [hAcctEq] at hPre
      have hMagMkt : (mktOf old).magic = MAGIC_MARKET := by
        unfold mktOf; rw [hPre]
        have hmVal' : (PortfolioHeader.read b.tx.sPre (AccountView.dataPtr (b.tx.slotPtr 0))).magic = magic :=
          hmVal.symm
        have hEq0 : (Market.read b.tx.sPre (b.tx.dataPtr i.val)).magic =
            (PortfolioHeader.read b.tx.sPre (AccountView.dataPtr (b.tx.slotPtr 0))).magic := rfl
        rw [hEq0, hmVal']; exact beq_iff_eq.mp hm
      getField run via Market.get_status_ok_iff
      obtain ⟨_, run⟩ := bind_require_ok run
      getField run via Market.get_oiLong_ok_iff
      getField run via Market.get_oiShort_ok_iff
      getField run via Market.get_rawBasisLong_ok_iff
      getField run via Market.get_rawBasisShort_ok_iff
      getField run via Market.get_insurance_ok_iff
      getField run via Market.get_insFronted_ok_iff
      getField run via Market.get_buffer_ok_iff
      getField run via Market.get_realizedPool_ok_iff
      getField run via Market.get_rewardAccrued_ok_iff
      getField run via Market.get_activeLegs_ok_iff
      getField run via Market.get_totalPosPnl_ok_iff
      obtain ⟨_, run⟩ := bind_require_ok run
      obtain ⟨_, _, hp1, ht1⟩ := (bind_ok_iff ..).mp run
      have ⟨hcw, hs1⟩ := (pure_ok_iff ..).mp hp1
      rw [hcw, hs1] at ht1
      exact ⟨b, hTail Market.size szEq ⟨old, hOldAcc, hOldOwn, Or.inr ⟨hOldSz, hMagMkt⟩⟩
        (by decide) (by decide) ht1⟩
    · have hmf : (magic == MAGIC_MARKET) = false := Bool.eq_false_iff.mpr hm
      simp only [hmf, Bool.false_eq_true, ↓reduceIte, Bind.bind, SolanaM.bind, SolanaM.fail] at run
      cases run

theorem closeAccount_pres (w : TypedWorld) : HandlerPres w .closeAccount := by
  intro c metas signers ix hCpi sPost hB hInv _ _ hRun
  obtain ⟨hRun0, hCmt⟩ := handler_of_cpiFree cpiFree_handleCloseAccount hRun
  obtain ⟨b, old, hold, hOldOwn, hOldCase, hWrt, hMagClose, hMem0⟩ := closeAccount_frame hB hRun0
  let sPost0 := { sPost with cpiHandler := defaultCpiHandler }
  have hMem0' : MemStackOr b.tx.sPre sPost0 (fun x =>
      b.tx.inDirtyDataSlots [0] x ∨
      inSpan (b.tx.slotPtr 0 + ABI.accLamportsOffset) 8 x ∨
      inSpan (b.tx.slotPtr b.destCanon.val + ABI.accLamportsOffset) 8 x) := hMem0
  have hDataNotHdr : ∀ x : UInt64, x.toNat < (b.tx.slotPtr 0).toNat + 88 → ¬ b.tx.inDirtyDataSlots [0] x := by
    intro x hx hData
    rcases hData with ⟨i, hi, _, hIn⟩
    have hi0 : i = ⟨0, by decide⟩ := Fin.ext (List.mem_singleton.mp hi)
    subst hi0
    have hI := b.tx.slot_info b.acc_nonDup
    rw [show (⟨0, by decide⟩ : Fin 3).val = 0 from rfl] at hI
    have h88c : ABI.accDataOffset.toNat = 88 := rfl
    have hPD := u64_add_toNat_noWrap (a := b.tx.slotPtr 0) (b := ABI.accDataOffset) (by omega)
    unfold inSpanNat TxSlotBundle.dataPtr AccountView.dataPtr at hIn
    rw [hPD, h88c] at hIn; omega
  have hOwnUnch : ∀ x : UInt64, inSpanNat (b.tx.slotPtr 0 + 40) 32 x → sPost0.mem x = b.tx.sPre.mem x := by
    intro x hx
    have hI := b.tx.slot_info b.acc_nonDup
    rw [show (⟨0, by decide⟩ : Fin 3).val = 0 from rfl] at hI
    have hStLe : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have h40c : (40 : UInt64).toNat = 40 := rfl
    have h40 := u64_add_toNat_noWrap (a := b.tx.slotPtr 0) (b := 40) (by omega)
    unfold inSpanNat at hx; rw [h40, h40c] at hx
    have h40_eq : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + 40).toNat =
        (b.tx.slotPtr 0).toNat + 40 := h40
    apply hMem0' x
    rintro (hSt | hDirty)
    · omega
    · rcases hDirty with hData | hL0 | hLD
      · exact absurd hData (hDataNotHdr x (by omega))
      · exact absurd hL0 (lamports_disj_inSlotHeaderOrData b.tx b.acc_nonDup 0
          (Nat.lt_of_lt_of_le (by decide : 0 < 3) b.tx.hLen) (b.tx.hNonDup ⟨0, by decide⟩ b.acc_nonDup) x
          (Or.inl (by unfold inSpanNat; rw [h40_eq]; omega)))
      · exact absurd hLD (lamports_disj_inSlotHeaderOrData b.tx b.dest_canon_nonDup 0
          (Nat.lt_of_lt_of_le (by decide : 0 < 3) b.tx.hLen) (b.tx.hNonDup ⟨0, by decide⟩ b.acc_nonDup) x
          (Or.inl (by unfold inSpanNat; rw [h40_eq]; omega)))
  have hLenUnch : ∀ x : UInt64, inSpanNat (b.tx.slotPtr 0 + 80) 8 x → sPost0.mem x = b.tx.sPre.mem x := by
    intro x hx
    have hI := b.tx.slot_info b.acc_nonDup
    rw [show (⟨0, by decide⟩ : Fin 3).val = 0 from rfl] at hI
    have hStLe : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have h80c : (80 : UInt64).toNat = 80 := rfl
    have h80 := u64_add_toNat_noWrap (a := b.tx.slotPtr 0) (b := 80) (by omega)
    unfold inSpanNat at hx; rw [h80, h80c] at hx
    have h80_eq : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + 80).toNat =
        (b.tx.slotPtr 0).toNat + 80 := h80
    apply hMem0' x
    rintro (hSt | hDirty)
    · omega
    · rcases hDirty with hData | hL0 | hLD
      · exact absurd hData (hDataNotHdr x (by omega))
      · exact absurd hL0 (lamports_disj_inSlotHeaderOrData b.tx b.acc_nonDup 0
          (Nat.lt_of_lt_of_le (by decide : 0 < 3) b.tx.hLen) (b.tx.hNonDup ⟨0, by decide⟩ b.acc_nonDup) x
          (Or.inr (Or.inl (by unfold inSpanNat; rw [h80_eq]; omega))))
      · exact absurd hLD (lamports_disj_inSlotHeaderOrData b.tx b.dest_canon_nonDup 0
          (Nat.lt_of_lt_of_le (by decide : 0 < 3) b.tx.hLen) (b.tx.hNonDup ⟨0, by decide⟩ b.acc_nonDup) x
          (Or.inr (Or.inl (by unfold inSpanNat; rw [h80_eq]; omega))))
  obtain ⟨aPost, haPost, hPostOwn, hPostSz, _, _, _, hPostU32, _, _⟩ :=
    b.tx.commitTx_dirty_readback sPost0 (i := ⟨0, by decide⟩) b.acc_nonDup hold hWrt hOwnUnch hLenUnch
  rw [show b.tx.key ⟨0, by decide⟩ = b.accKey from rfl] at haPost
  have hPostRetired : IsRetiredAcct w.progId aPost := ⟨hPostOwn.trans hOldOwn, by
    rcases hOldCase with ⟨hSz, _⟩ | ⟨hSz, _⟩ <;> rw [hPostSz, hSz] <;> decide,
    by rw [hPostU32 0 (by rcases hOldCase with ⟨hSz, _⟩ | ⟨hSz, _⟩ <;> rw [hSz] <;> decide)]
       change sPost0.readU32 (b.tx.dataPtr 0 + UInt64.ofNat 0) = MAGIC_CLOSED
       rw [show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0]
       exact hMagClose⟩
  rw [← hCmt]
  obtain ⟨dA, vA, hD, hDl, _, _, hV, hVi, _⟩ := id hInv
  have hNeDex : b.accKey ≠ w.dexKey := fun h => by
    rw [h, hD] at hold; cases hold
    rcases hOldCase with ⟨hSz, _⟩ | ⟨hSz, _⟩
    · exact absurd hDl.2.1 (by rw [hSz]; decide)
    · exact absurd hDl.2.1 (by rw [hSz]; decide)
  have hNeVault : b.accKey ≠ w.vaultKey := fun h => by
    rw [h, hV] at hold; cases hold
    rcases hOldCase with ⟨hSz, _⟩ | ⟨hSz, _⟩
    · exact absurd hVi.2.1 (by rw [hSz]; decide)
    · exact absurd hVi.2.1 (by rw [hSz]; decide)
  refine stepFacts_of_single_clean_slot hB hInv (fun k => k = b.accKey)
    (fun x => b.tx.inDirtyDataSlots [0] x ∨
      inSpan (b.tx.slotPtr 0 + ABI.accLamportsOffset) 8 x ∨
      inSpan (b.tx.slotPtr b.destCanon.val + ABI.accLamportsOffset) 8 x)
    (fun x hx hNW => memStackOr_accMem hMem0' x hx hNW)
    (fun j hj hndj hCl x hx hDirty => by
      rcases hDirty with hD | hL0 | hLD
      · exact absurd hD (disj_of_inDirtyDataSlots b.tx (fun k => k = b.accKey)
          (fun i hi => by have hi0 : i = ⟨0, by decide⟩ := Fin.ext (List.mem_singleton.mp hi); subst hi0; rfl)
          j hj hndj hCl x hx)
      · exact absurd hL0 (lamports_disj_inSlotHeaderOrData b.tx b.acc_nonDup j hj hndj x hx)
      · exact absurd hLD (lamports_disj_inSlotHeaderOrData b.tx b.dest_canon_nonDup j hj hndj x hx))
    (Ne.symm hNeDex) (Ne.symm hNeVault) ?_ ?_ ?_ ?_
  · intro k a' hk hka' hMl _
    subst hk; rw [haPost] at hka'; cases hka'
    exact absurd hMl (not_isMktAcct_of_retired hPostRetired)
  · intro k a' hk hka' hPl _
    subst hk; rw [haPost] at hka'; cases hka'
    exact absurd hPl (not_isPflAcct_of_retired hPostRetired)
  · intro k a hk hka _ _
    subst hk; rw [hold] at hka; cases hka
    exact ⟨aPost, haPost, Or.inr hPostRetired⟩
  · intro k a hk hka hRl
    subst hk; rw [hold] at hka; cases hka
    rcases hOldCase with ⟨_, hMag⟩ | ⟨_, hMag⟩
    · exact absurd hRl (not_isRetiredAcct_of_pfl hMag)
    · exact absurd hRl (not_isRetiredAcct_of_mkt hMag)

end CloseAccountSec

/-! ## 5. General Dirty-Key StepFacts & Op 16 `resolveMarket_pres` -/

private theorem stepFacts_of_dirty_keys {w : TypedWorld} {o : LiveOp}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hInv : w.Inv c)
    (DirtyKeys : Pubkey → Prop) (W : UInt64 → Prop)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x →
      sPost.mem x = (serializeTxWithCpi c metas signers ix w.progId hCpi).mem x)
    (hDisj : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ¬ DirtyKeys (metas[j]'hj).key →
      ∀ x : UInt64, inSlotHeaderOrData (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
        (c.acctOrEmpty (metas[j]'hj).key).data.size x → ¬ W x)
    (hDexInv : ∀ dA, c.accts w.dexKey = some dA → IsDexAcct w.progId dA →
      (dexOf dA).vaultPda = w.vaultKey → DexBucketsConserved (dexOf dA) →
      ∃ dA', (commitTx c metas signers sPost).accts w.dexKey = some dA' ∧
        IsDexAcct w.progId dA' ∧ (dexOf dA').vaultPda = w.vaultKey ∧
        DexBucketsConserved (dexOf dA') ∧
        (dexOf dA').quoteMint = (dexOf dA).quoteMint ∧
        (dexOf dA').vaultBalance = (dexOf dA).vaultBalance)
    (hNotVault : ¬ DirtyKeys w.vaultKey)
    (hDirtyMkt : ∀ k a', DirtyKeys k → (commitTx c metas signers sPost).accts k = some a' →
      IsMktAcct w.progId a' → (mktOf a').dex = w.dexKey → MktGlobalInv (mktOf a'))
    (hDirtyPfl : ∀ k a', DirtyKeys k → (commitTx c metas signers sPost).accts k = some a' →
      IsPflAcct w.progId a' → (pflOf a').dex = w.dexKey → PflMmExact a')
    (hDirtyFrozenMkt : ∀ k a, DirtyKeys k → c.accts k = some a → IsMktAcct w.progId a →
      (mktOf a).dex = w.dexKey →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧
        ((IsMktAcct w.progId a' ∧ (mktOf a').dex = w.dexKey ∧ mktAuthKeys (mktOf a') = mktAuthKeys (mktOf a))
          ∨ IsRetiredAcct w.progId a'))
    (hDirtyFrozenRet : ∀ k a, DirtyKeys k → c.accts k = some a → IsRetiredAcct w.progId a →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ IsRetiredAcct w.progId a') :
    StepFacts w (.live o) c (commitTx c metas signers sPost) := by
  let c' := commitTx c metas signers sPost
  obtain ⟨dA, vA, hD, hDl, hVk, hBk, hV, hVi, hMint, hOwn, hDel, hBack, hMk, hPf⟩ := hInv
  obtain ⟨dA', hD', hDxl, hVk', hBk', hQm', hVb'⟩ := hDexInv dA hD hDl hVk hBk
  obtain ⟨vA', hV', hVO, hVD, _⟩ := untouched_some_eq hB hMem hDisj hV hNotVault
  have hSplEq := spl_eq_of_data_eq hVO hVD
  have hSb : w.splBal c' = w.splBal c := by
    unfold TypedWorld.splBal
    rw [acctOrEmpty_some_eq hV', acctOrEmpty_some_eq hV, hSplEq.2.2.2.2]
  have hVb : w.vaultBal c' = w.vaultBal c := by
    unfold TypedWorld.vaultBal
    rw [acctOrEmpty_some_eq hD', acctOrEmpty_some_eq hD, hVb']
  refine ⟨⟨dA', vA', hD', hDxl, hVk', hBk',
      hV', hSplEq.1.mpr hVi, hSplEq.2.1.trans (hMint.trans hQm'.symm),
      hSplEq.2.2.1.trans hOwn, hSplEq.2.2.2.1.trans hDel,
      by rw [hVb', hSplEq.2.2.2.2]; exact hBack, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, by rw [hSb, hVb]; exact Nat.le_refl _, fun _ => Nat.le_of_eq hSb.symm⟩
  · intro k a' hk' hMl hMd
    by_cases hDk : DirtyKeys k
    · exact hDirtyMkt k a' hDk hk' hMl hMd
    · cases hk : c.accts k with
      | none => exact absurd hMl (not_isMktAcct_of_sz0 (untouched_none_size_zero hB hMem hDisj hk hDk hk').2)
      | some a =>
        obtain ⟨a1, hk1, hO1, hD1, _⟩ := untouched_some_eq hB hMem hDisj hk hDk
        rw [hk'] at hk1; cases hk1
        have hm1 : IsMktAcct w.progId a := isMktAcct_of_eq hO1.symm hD1.symm hMl
        have hmd1 : (mktOf a).dex = w.dexKey := by unfold mktOf; rw [← hD1]; exact hMd
        have hmEq : mktOf a' = mktOf a := by unfold mktOf; rw [hD1]
        rw [hmEq]; exact hMk k a hk hm1 hmd1
  · intro k a' hk' hPl hPd
    by_cases hDk : DirtyKeys k
    · exact hDirtyPfl k a' hDk hk' hPl hPd
    · cases hk : c.accts k with
      | none => exact absurd hPl (not_isPflAcct_of_sz0 (untouched_none_size_zero hB hMem hDisj hk hDk hk').2)
      | some a =>
        obtain ⟨a1, hk1, hO1, hD1, _⟩ := untouched_some_eq hB hMem hDisj hk hDk
        rw [hk'] at hk1; cases hk1
        have hp1 : IsPflAcct w.progId a := isPflAcct_of_eq hO1.symm hD1.symm hPl
        have hpd1 : (pflOf a).dex = w.dexKey := by unfold pflOf; rw [← hD1]; exact hPd
        have hPflEq : pflOf a' = pflOf a := by unfold pflOf; rw [hD1]
        have hLegEq : ∀ j, legOf a' j = legOf a j := fun j => by unfold legOf; rw [hD1]
        unfold PflMmExact TypedChainComposition.legSum at hPf ⊢
        rw [hPflEq]
        simpa only [hLegEq] using hPf k a hk hp1 hpd1
  · intro dA0 h0 _
    rw [hD] at h0; cases h0
    exact ⟨dA', hD', hDxl, hQm', hVk'.trans hVk.symm⟩
  · intro k a hk hMl hMd
    by_cases hDk : DirtyKeys k
    · exact hDirtyFrozenMkt k a hDk hk hMl hMd
    · obtain ⟨a', hk', hO, hD0, _⟩ := untouched_some_eq hB hMem hDisj hk hDk
      have hmEq : mktOf a' = mktOf a := by unfold mktOf; rw [hD0]
      exact ⟨a', hk', Or.inl ⟨isMktAcct_of_eq hO hD0 hMl, by rw [hmEq]; exact hMd, by rw [hmEq]⟩⟩
  · intro k a hk hRl
    by_cases hDk : DirtyKeys k
    · exact hDirtyFrozenRet k a hDk hk hRl
    · obtain ⟨a', hk', hO, hD0, _⟩ := untouched_some_eq hB hMem hDisj hk hDk
      exact ⟨a', hk', isRetiredAcct_of_eq hO hD0 hRl⟩

section ResolveMarketSec

private theorem cpiFree_sweepResolvedDust (dData mData : Ptr) :
    CpiHandlerFree (Percolator.Core.Kernels.sweepResolvedDust dData mData) := by
  unfold Percolator.Core.Kernels.sweepResolvedDust
  have cfaMI : ∀ v, CpiHandlerFree (Market.add_insurance mData v) := fun _ => by
    unfold Market.add_insurance; exact cpiFree_addU64AtErr _ _ _ _
  have cfaMR : ∀ v, CpiHandlerFree (Market.add_rewardAccrued mData v) := fun _ => by
    unfold Market.add_rewardAccrued; exact cpiFree_addU64AtErr _ _ _ _
  have cfaDI : ∀ v, CpiHandlerFree (Dex.add_totalInsurance dData v) := fun _ => by
    unfold Dex.add_totalInsurance; exact cpiFree_addU64AtErr _ _ _ _
  have cfaDR : ∀ v, CpiHandlerFree (Dex.add_totalRewards dData v) := fun _ => by
    unfold Dex.add_totalRewards; exact cpiFree_addU64AtErr _ _ _ _
  have cfsDR : ∀ v, CpiHandlerFree (Dex.sub_totalResidual dData v) := fun _ => by
    unfold Dex.sub_totalResidual; exact cpiFree_subU64At _ _ _ _
  have cfsDI : ∀ v, CpiHandlerFree (Dex.sub_totalInsurance dData v) := fun _ => by
    unfold Dex.sub_totalInsurance; exact cpiFree_subU64At _ _ _ _
  have cfsDB : ∀ v, CpiHandlerFree (Dex.sub_totalBuffer dData v) := fun _ => by
    unfold Dex.sub_totalBuffer; exact cpiFree_subU64At _ _ _ _
  have hTailBuf : ∀ (hasInsAuth hasRewRec : Bool), CpiHandlerFree (do
      let hasBufAuth := !(← Percolator.Core.Kernels.pubkeyIsZero (Market.ptr_bufferAuth mData))
      if !hasBufAuth then
        let orphanBuf ← Market.get_buffer mData
        if orphanBuf > 0 then
          if hasRewRec then
            Market.set_buffer mData 0
            let _ ← Dex.sub_totalBuffer dData orphanBuf
            let _ ← Market.add_rewardAccrued mData orphanBuf
            let _ ← Dex.add_totalRewards dData orphanBuf
          else if hasInsAuth then
            Market.set_buffer mData 0
            let _ ← Dex.sub_totalBuffer dData orphanBuf
            let _ ← Market.add_insurance mData orphanBuf
            let _ ← Dex.add_totalInsurance dData orphanBuf) := by
    intro hasInsAuth hasRewRec
    refine cpiFree_bind (cpiFree_pubkeyIsZero _) fun _ => ?_
    apply cpiFree_ite
    · refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
      apply cpiFree_ite
      · apply cpiFree_ite
        · exact cpiFree_bind (cpiFree_storeU64 _ _ _) fun _ =>
            cpiFree_bind (cfsDB _) fun _ =>
            cpiFree_bind (cfaMR _) fun _ => cpiFree_bind (cfaDR _) fun _ => cpiFree_pure _
        · apply cpiFree_ite
          · exact cpiFree_bind (cpiFree_storeU64 _ _ _) fun _ =>
              cpiFree_bind (cfsDB _) fun _ =>
              cpiFree_bind (cfaMI _) fun _ => cpiFree_bind (cfaDI _) fun _ => cpiFree_pure _
          · exact cpiFree_pure _
      · exact cpiFree_pure _
    · exact cpiFree_pure _
  have hAfterDust : ∀ (hasInsAuth hasRewRec : Bool), CpiHandlerFree (do
      if (← Market.get_status mData) == STATUS_RESOLVED then
        Market.set_insFronted mData 0
        if !hasInsAuth && hasRewRec then do
          let orphanIns ← Market.get_insurance mData
          if orphanIns > 0 then
            Market.set_insurance mData 0
            let _ ← Dex.sub_totalInsurance dData orphanIns
            let _ ← Market.add_rewardAccrued mData orphanIns
            let _ ← Dex.add_totalRewards dData orphanIns
        let hasBufAuth := !(← Percolator.Core.Kernels.pubkeyIsZero (Market.ptr_bufferAuth mData))
        if !hasBufAuth then
          let orphanBuf ← Market.get_buffer mData
          if orphanBuf > 0 then
            if hasRewRec then
              Market.set_buffer mData 0
              let _ ← Dex.sub_totalBuffer dData orphanBuf
              let _ ← Market.add_rewardAccrued mData orphanBuf
              let _ ← Dex.add_totalRewards dData orphanBuf
            else if hasInsAuth then
              Market.set_buffer mData 0
              let _ ← Dex.sub_totalBuffer dData orphanBuf
              let _ ← Market.add_insurance mData orphanBuf
              let _ ← Dex.add_totalInsurance dData orphanBuf) := by
    intro hasInsAuth hasRewRec
    refine cpiFree_bind (cpiFree_loadU8 _ _) fun _ => ?_
    apply cpiFree_ite
    · refine cpiFree_bind (cpiFree_storeU64 _ _ _) fun _ => ?_
      apply cpiFree_ite
      · refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
        apply cpiFree_ite
        · exact cpiFree_bind (cpiFree_storeU64 _ _ _) fun _ =>
            cpiFree_bind (cfsDI _) fun _ =>
            cpiFree_bind (cfaMR _) fun _ => cpiFree_bind (cfaDR _) fun _ => hTailBuf hasInsAuth hasRewRec
        · exact hTailBuf hasInsAuth hasRewRec
      · exact hTailBuf hasInsAuth hasRewRec
    · exact cpiFree_pure _
  refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
  apply cpiFree_ite
  · refine cpiFree_bind (cpiFree_pubkeyIsZero _) fun zIA => ?_
    refine cpiFree_bind (cpiFree_pubkeyIsZero _) fun zRR => ?_
    refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
    apply cpiFree_ite
    · refine cpiFree_bind (cpiFree_storeU64 _ _ _) fun _ =>
        cpiFree_bind (cfsDR _) fun _ => ?_
      apply cpiFree_ite
      · exact cpiFree_bind (cfaMI _) fun _ => cpiFree_bind (cfaDI _) fun _ => hAfterDust (!zIA) (!zRR)
      · apply cpiFree_ite
        · exact cpiFree_bind (cfaMR _) fun _ => cpiFree_bind (cfaDR _) fun _ => hAfterDust (!zIA) (!zRR)
        · exact cpiFree_bind (cfaMI _) fun _ => cpiFree_bind (cfaDI _) fun _ => hAfterDust (!zIA) (!zRR)
    · exact hAfterDust (!zIA) (!zRR)
  · exact cpiFree_pure _

private theorem cpiFree_handleResolveMarket (i : Ptr) : CpiHandlerFree (handleResolveMarket i) := by
  unfold handleResolveMarket
  refine cpiFree_bind (cpiFree_unpack_resolveMkt i) fun _ => ?_
  refine cpiFree_bind (cpiFree_checkOwnedMagic _ _ _ _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_checkOwnedMagic _ _ _ _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_requireKeyEq _ _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_loadU8 _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_require _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_require _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_storeU64 _ _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_storeU64 _ _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_storeU8 _ _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_storeU64 _ _ _) fun _ => cpiFree_sweepResolvedDust _ _

private def DexPresFields (d1 d2 : Dex) : Prop :=
  d1.magic = d2.magic ∧ d1.quoteMint = d2.quoteMint ∧
  d1.vaultPda = d2.vaultPda ∧ d1.vaultBalance = d2.vaultBalance ∧
  (DexBucketsConserved d1 ↔ DexBucketsConserved d2)

private def MktPresFields (m1 m2 : Market) : Prop :=
  m1.magic = m2.magic ∧ m1.status = m2.status ∧ m1.maxFrontBps = m2.maxFrontBps ∧
  m1.dex = m2.dex ∧ m1.oracleAuth = m2.oracleAuth ∧ m1.adlLong = m2.adlLong ∧
  m1.adlShort = m2.adlShort ∧ m1.resolvedNum = m2.resolvedNum ∧ m1.resolvedDen = m2.resolvedDen ∧
  m1.rewardRecipient = m2.rewardRecipient ∧ m1.insuranceAuth = m2.insuranceAuth ∧
  m1.bufferAuth = m2.bufferAuth

private theorem dexPres_refl (d : Dex) : DexPresFields d d := ⟨rfl, rfl, rfl, rfl, Iff.rfl⟩
private theorem mktPres_refl (m : Market) : MktPresFields m m :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem dexPres_trans {a b c : Dex} (h1 : DexPresFields a b) (h2 : DexPresFields b c) :
    DexPresFields a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1,
    h1.2.2.2.2.trans h2.2.2.2.2⟩

private theorem mktPres_trans {a b c : Market} (h1 : MktPresFields a b) (h2 : MktPresFields b c) :
    MktPresFields a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1,
    h1.2.2.2.2.1.trans h2.2.2.2.2.1, h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2.2.2.2.2⟩

private def MktPresRes (m1 m2 : Market) : Prop :=
  MktPresFields m1 m2 ∧ m1.insFronted = m2.insFronted

private theorem mktPresRes_refl (m : Market) : MktPresRes m m := ⟨mktPres_refl m, rfl⟩
private theorem mktPresRes_trans {a b c : Market} (h1 : MktPresRes a b) (h2 : MktPresRes b c) :
    MktPresRes a c := ⟨mktPres_trans h1.1 h2.1, h1.2.trans h2.2⟩

private theorem pubkeyIsZero_pure (p : Ptr) {s t : SvmState} {b : Bool}
    (h : Percolator.Core.Kernels.pubkeyIsZero p s = .ok b t) : t = s := by
  unfold Percolator.Core.Kernels.pubkeyIsZero at h
  step h into _, _, hl1; rw [((loadU64_ok_iff ..).mp hl1).2] at h
  step h into _, _, hl2; rw [((loadU64_ok_iff ..).mp hl2).2] at h
  step h into _, _, hl3; rw [((loadU64_ok_iff ..).mp hl3).2] at h
  step h into _, _, hl4; rw [((loadU64_ok_iff ..).mp hl4).2] at h
  exact ((pure_ok_iff ..).mp h).2

private theorem sweepResolvedDust_pres {dData mData : Ptr}
    (hd : SpanValid dData Dex.size) (hm : SpanValid mData Market.size)
    (hDisj : spansDisjoint dData Dex.size mData Market.size)
    {s t : SvmState} (hSt : (Market.read s mData).status = STATUS_RESOLVED)
    (hIns0 : (Market.read s mData).insFronted = 0)
    (hRun : Percolator.Core.Kernels.sweepResolvedDust dData mData s = .ok () t) :
    MemStackOr s t (fun x => inSpan dData Dex.size x ∨ inSpan mData Market.size x) ∧
    DexPresFields (Dex.read t dData) (Dex.read s dData) ∧
    MktPresFields (Market.read t mData) (Market.read s mData) ∧
    (Market.read t mData).insFronted = 0 := by
  have hDM : ∀ {s1 s2}, MemStackOr s1 s2 (inSpan mData Market.size) → Dex.read s2 dData = Dex.read s1 dData :=
    fun h => Dex.read_eq_of_memStackOr hd h (fun _ hx1 hx2 => not_inSpan_of_spansDisjoint hDisj hx2 hx1)
  have hMD : ∀ {s1 s2}, MemStackOr s1 s2 (inSpan dData Dex.size) → Market.read s2 mData = Market.read s1 mData :=
    fun h => Market.read_eq_of_memStackOr hm h (fun _ hx1 hx2 => not_inSpan_of_spansDisjoint hDisj hx1 hx2)
  have hSetM {sa sb : SvmState} {o w : UInt64} (fit : o.toNat + w.toNat ≤ Market.size.toNat)
      (hw : StructMemWrites mData [⟨o, w⟩] sa sb) :
      MemStackOr sa sb (fun x => inSpan dData Dex.size x ∨ inSpan mData Market.size x) :=
    (structMemWrites_within hm fit hw).weaken fun _ hx => Or.inr hx
  have hSetD {sa sb : SvmState} {o w : UInt64} (fit : o.toNat + w.toNat ≤ Dex.size.toNat)
      (hw : StructMemWrites dData [⟨o, w⟩] sa sb) :
      MemStackOr sa sb (fun x => inSpan dData Dex.size x ∨ inSpan mData Market.size x) :=
    (structMemWrites_within hd fit hw).weaken fun _ hx => Or.inl hx
  have stepMoveRes : ∀ (sa sb sRef : SvmState) (v : UInt64)
      (addM : Ptr → UInt64 → SolanaM UInt64) (addD : Ptr → UInt64 → SolanaM UInt64)
      (hAM : ∀ s0 s1 r, addM mData v s0 = .ok r s1 →
        MemStackOr s0 s1 (inSpan mData Market.size) ∧
        Dex.read s1 dData = Dex.read s0 dData ∧
        MktPresRes (Market.read s1 mData) (Market.read s0 mData))
      (hAD : ∀ s0 s1 r, addD dData v s0 = .ok r s1 →
        MemStackOr s0 s1 (inSpan dData Dex.size) ∧
        Market.read s1 mData = Market.read s0 mData ∧
        (Dex.read s1 dData).magic = (Dex.read s0 dData).magic ∧
        (Dex.read s1 dData).quoteMint = (Dex.read s0 dData).quoteMint ∧
        (Dex.read s1 dData).vaultPda = (Dex.read s0 dData).vaultPda ∧
        (Dex.read s1 dData).vaultBalance = (Dex.read s0 dData).vaultBalance ∧
        (Dex.read s1 dData).totalCapital.toNat + (Dex.read s1 dData).totalInsurance.toNat +
          (Dex.read s1 dData).totalResidual.toNat + (Dex.read s1 dData).totalRewards.toNat +
          (Dex.read s1 dData).totalBuffer.toNat =
        (Dex.read s0 dData).totalCapital.toNat + (Dex.read s0 dData).totalInsurance.toNat +
          (Dex.read s0 dData).totalResidual.toNat + (Dex.read s0 dData).totalRewards.toNat +
          (Dex.read s0 dData).totalBuffer.toNat + v.toNat)
      (hSumSa : (Dex.read sa dData).totalCapital.toNat + (Dex.read sa dData).totalInsurance.toNat +
        (Dex.read sa dData).totalResidual.toNat + (Dex.read sa dData).totalRewards.toNat +
        (Dex.read sa dData).totalBuffer.toNat + v.toNat =
        (Dex.read sRef dData).totalCapital.toNat + (Dex.read sRef dData).totalInsurance.toNat +
        (Dex.read sRef dData).totalResidual.toNat + (Dex.read sRef dData).totalRewards.toNat +
        (Dex.read sRef dData).totalBuffer.toNat)
      (hPreD : (Dex.read sa dData).magic = (Dex.read sRef dData).magic ∧
        (Dex.read sa dData).quoteMint = (Dex.read sRef dData).quoteMint ∧
        (Dex.read sa dData).vaultPda = (Dex.read sRef dData).vaultPda ∧
        (Dex.read sa dData).vaultBalance = (Dex.read sRef dData).vaultBalance)
      (hk : (do let _ ← addM mData v; let _ ← addD dData v; pure ()) sa = .ok () sb),
      MemStackOr sa sb (fun x => inSpan dData Dex.size x ∨ inSpan mData Market.size x) ∧
      DexPresFields (Dex.read sb dData) (Dex.read sRef dData) ∧
      MktPresRes (Market.read sb mData) (Market.read sa mData) := by
    intro sa sb sRef v addM addD hAM hAD hSumSa hPreD hk
    step hk into rM, sc, hm1
    have ⟨fm, dsc, msc⟩ := hAM sa sc rM hm1
    step hk into rD, sd, hd1
    have ⟨fd, msd, hD1, hD2, hD3, hD4, hSumSd⟩ := hAD sc sd rD hd1
    obtain ⟨_, hs⟩ := (pure_ok_iff ..).mp hk; subst sb
    refine ⟨(fm.weaken fun _ hx => Or.inr hx).trans_same (fd.weaken fun _ hx => Or.inl hx), ?_, ?_⟩
    · rw [dsc] at hD1 hD2 hD3 hD4 hSumSd
      refine ⟨hD1.trans hPreD.1, hD2.trans hPreD.2.1, hD3.trans hPreD.2.2.1, hD4.trans hPreD.2.2.2, ?_⟩
      unfold DexBucketsConserved
      rw [hSumSd, hSumSa, hD4.trans hPreD.2.2.2]
    · rw [msd]; exact msc
  have hAM_ins : ∀ v s0 s1 r, (Market.add_insurance mData v) s0 = .ok r s1 →
      MemStackOr s0 s1 (inSpan mData Market.size) ∧
      Dex.read s1 dData = Dex.read s0 dData ∧ MktPresRes (Market.read s1 mData) (Market.read s0 mData) := by
    intro v s0 s1 r hr
    obtain ⟨rd, _, _, wr⟩ := Market.read_after_add_insurance _ _ _ _ _ hm hr
    have fm := structMemWrites_within hm (by decide) wr.2
    exact ⟨fm, hDM fm, by rw [rd]; exact mktPresRes_refl _⟩
  have hAM_rew : ∀ v s0 s1 r, (Market.add_rewardAccrued mData v) s0 = .ok r s1 →
      MemStackOr s0 s1 (inSpan mData Market.size) ∧
      Dex.read s1 dData = Dex.read s0 dData ∧ MktPresRes (Market.read s1 mData) (Market.read s0 mData) := by
    intro v s0 s1 r hr
    obtain ⟨rd, _, _, wr⟩ := Market.read_after_add_rewardAccrued _ _ _ _ _ hm hr
    have fm := structMemWrites_within hm (by decide) wr.2
    exact ⟨fm, hDM fm, by rw [rd]; exact mktPresRes_refl _⟩
  have hAD_ins : ∀ v s0 s1 r, (Dex.add_totalInsurance dData v) s0 = .ok r s1 →
      MemStackOr s0 s1 (inSpan dData Dex.size) ∧ Market.read s1 mData = Market.read s0 mData ∧
      (Dex.read s1 dData).magic = (Dex.read s0 dData).magic ∧
      (Dex.read s1 dData).quoteMint = (Dex.read s0 dData).quoteMint ∧
      (Dex.read s1 dData).vaultPda = (Dex.read s0 dData).vaultPda ∧
      (Dex.read s1 dData).vaultBalance = (Dex.read s0 dData).vaultBalance ∧
      (Dex.read s1 dData).totalCapital.toNat + (Dex.read s1 dData).totalInsurance.toNat +
        (Dex.read s1 dData).totalResidual.toNat + (Dex.read s1 dData).totalRewards.toNat +
        (Dex.read s1 dData).totalBuffer.toNat =
      (Dex.read s0 dData).totalCapital.toNat + (Dex.read s0 dData).totalInsurance.toNat +
        (Dex.read s0 dData).totalResidual.toNat + (Dex.read s0 dData).totalRewards.toNat +
        (Dex.read s0 dData).totalBuffer.toNat + v.toNat := by
    intro v s0 s1 r hr
    obtain ⟨rd, hEqR, hTN, wr⟩ := Dex.read_after_add_totalInsurance _ _ _ _ _ hd hr
    have fd := structMemWrites_within hd (by decide) wr.2
    exact ⟨fd, hMD fd, by rw [rd], by rw [rd], by rw [rd], by rw [rd],
      by rw [rd, ← hEqR, hTN]; dsimp only at *; omega⟩
  have hAD_rew : ∀ v s0 s1 r, (Dex.add_totalRewards dData v) s0 = .ok r s1 →
      MemStackOr s0 s1 (inSpan dData Dex.size) ∧ Market.read s1 mData = Market.read s0 mData ∧
      (Dex.read s1 dData).magic = (Dex.read s0 dData).magic ∧
      (Dex.read s1 dData).quoteMint = (Dex.read s0 dData).quoteMint ∧
      (Dex.read s1 dData).vaultPda = (Dex.read s0 dData).vaultPda ∧
      (Dex.read s1 dData).vaultBalance = (Dex.read s0 dData).vaultBalance ∧
      (Dex.read s1 dData).totalCapital.toNat + (Dex.read s1 dData).totalInsurance.toNat +
        (Dex.read s1 dData).totalResidual.toNat + (Dex.read s1 dData).totalRewards.toNat +
        (Dex.read s1 dData).totalBuffer.toNat =
      (Dex.read s0 dData).totalCapital.toNat + (Dex.read s0 dData).totalInsurance.toNat +
        (Dex.read s0 dData).totalResidual.toNat + (Dex.read s0 dData).totalRewards.toNat +
        (Dex.read s0 dData).totalBuffer.toNat + v.toNat := by
    intro v s0 s1 r hr
    obtain ⟨rd, hEqR, hTN, wr⟩ := Dex.read_after_add_totalRewards _ _ _ _ _ hd hr
    have fd := structMemWrites_within hd (by decide) wr.2
    exact ⟨fd, hMD fd, by rw [rd], by rw [rd], by rw [rd], by rw [rd],
      by rw [rd, ← hEqR, hTN]; dsimp only at *; omega⟩
  unfold Percolator.Core.Kernels.sweepResolvedDust at hRun
  step hRun into totPnl, s0, gTot
  rw [((Market.get_totalPosPnl_ok_iff ..).mp gTot).2] at hRun
  by_cases hp0 : (totPnl == 0) = true
  · simp only [hp0, ↓reduceIte] at hRun
    step hRun into zIA, sA, hZero1
    rw [pubkeyIsZero_pure _ hZero1] at hRun
    step hRun into zRR, sB, hZero2
    rw [pubkeyIsZero_pure _ hZero2] at hRun
    step hRun into dust, sC, gDust
    rw [((Market.get_realizedPool_ok_iff ..).mp gDust).2] at hRun
    let afterDustCont : SolanaM Unit := do
      if (← Market.get_status mData) == STATUS_RESOLVED then
        Market.set_insFronted mData 0
        if !(!zIA) && !zRR then do
          let orphanIns ← Market.get_insurance mData
          if orphanIns > 0 then
            Market.set_insurance mData 0
            let _ ← Dex.sub_totalInsurance dData orphanIns
            let _ ← Market.add_rewardAccrued mData orphanIns
            let _ ← Dex.add_totalRewards dData orphanIns
        let hasBufAuth := !(← Percolator.Core.Kernels.pubkeyIsZero (Market.ptr_bufferAuth mData))
        if !hasBufAuth then
          let orphanBuf ← Market.get_buffer mData
          if orphanBuf > 0 then
            if !zRR then
              Market.set_buffer mData 0
              let _ ← Dex.sub_totalBuffer dData orphanBuf
              let _ ← Market.add_rewardAccrued mData orphanBuf
              let _ ← Dex.add_totalRewards dData orphanBuf
            else if !zIA then
              Market.set_buffer mData 0
              let _ ← Dex.sub_totalBuffer dData orphanBuf
              let _ ← Market.add_insurance mData orphanBuf
              let _ ← Dex.add_totalInsurance dData orphanBuf
    have stepAfter : ∀ s1, MemStackOr s s1 (fun x => inSpan dData Dex.size x ∨ inSpan mData Market.size x) →
        DexPresFields (Dex.read s1 dData) (Dex.read s dData) →
        MktPresRes (Market.read s1 mData) (Market.read s mData) →
        afterDustCont s1 = .ok () t →
        MemStackOr s t (fun x => inSpan dData Dex.size x ∨ inSpan mData Market.size x) ∧
        DexPresFields (Dex.read t dData) (Dex.read s dData) ∧
        MktPresFields (Market.read t mData) (Market.read s mData) ∧
        (Market.read t mData).insFronted = 0 := by
      intro s1 hFr1 hDex1 hMkt1 hRunA
      dsimp only [afterDustCont] at hRunA
      step hRunA into st1, sD, gSt
      rw [((Market.get_status_ok_iff ..).mp gSt).2] at hRunA
      have hSt1Eq : (st1 == STATUS_RESOLVED) = true := by
        have hg := ((Market.get_status_ok_iff ..).mp gSt).1
        rw [hg, hMkt1.1.2.1, hSt]; rfl
      simp only [hSt1Eq, ↓reduceIte] at hRunA
      step hRunA into ⟨⟩, s2, hSetInsF
      obtain ⟨rdInsF, wrInsF⟩ := Market.read_after_set_insFronted _ _ _ _ hm hSetInsF
      have hDs2 := hDM (structMemWrites_within hm (by decide) wrInsF)
      have hFr2 := hSetM (by decide) wrInsF
      have hDex2 : DexPresFields (Dex.read s2 dData) (Dex.read s dData) := by rw [hDs2]; exact hDex1
      have hMkt2 : MktPresFields (Market.read s2 mData) (Market.read s mData) := by
        have : MktPresFields (Market.read s2 mData) (Market.read s1 mData) := by rw [rdInsF]; exact mktPres_refl _
        exact mktPres_trans this hMkt1.1
      have hIns2 : (Market.read s2 mData).insFronted = 0 := by rw [rdInsF]
      have hTailStep : ∀ s3, MemStackOr s2 s3 (fun x => inSpan dData Dex.size x ∨ inSpan mData Market.size x) →
          DexPresFields (Dex.read s3 dData) (Dex.read s2 dData) →
          MktPresRes (Market.read s3 mData) (Market.read s2 mData) →
          (do
            let hasBufAuth := !(← Percolator.Core.Kernels.pubkeyIsZero (Market.ptr_bufferAuth mData))
            if !hasBufAuth then
              let orphanBuf ← Market.get_buffer mData
              if orphanBuf > 0 then
                if !zRR then
                  Market.set_buffer mData 0
                  let _ ← Dex.sub_totalBuffer dData orphanBuf
                  let _ ← Market.add_rewardAccrued mData orphanBuf
                  let _ ← Dex.add_totalRewards dData orphanBuf
                else if !zIA then
                  Market.set_buffer mData 0
                  let _ ← Dex.sub_totalBuffer dData orphanBuf
                  let _ ← Market.add_insurance mData orphanBuf
                  let _ ← Dex.add_totalInsurance dData orphanBuf) s3 = .ok () t →
          MemStackOr s t (fun x => inSpan dData Dex.size x ∨ inSpan mData Market.size x) ∧
          DexPresFields (Dex.read t dData) (Dex.read s dData) ∧
          MktPresFields (Market.read t mData) (Market.read s mData) ∧
          (Market.read t mData).insFronted = 0 := by
        intro s3 hFr3 hDex3 hMkt3 hRunB
        step hRunB into zBA, sE, hZero3
        rw [pubkeyIsZero_pure _ hZero3] at hRunB
        have ⟨hFr4, hDex4, hMkt4⟩ :
            MemStackOr s3 t (fun x => inSpan dData Dex.size x ∨ inSpan mData Market.size x) ∧
            DexPresFields (Dex.read t dData) (Dex.read s3 dData) ∧
            MktPresRes (Market.read t mData) (Market.read s3 mData) := by
          split at hRunB
          · step hRunB into orphanBuf, s3b, gOB
            rw [((Market.get_buffer_ok_iff ..).mp gOB).2] at hRunB
            by_cases hbPos : orphanBuf > 0
            · simp only [hbPos, ↓reduceIte] at hRunB
              split at hRunB
              · step hRunB into ⟨⟩, sa, hZeroOB
                obtain ⟨rdM0, wrM0⟩ := Market.read_after_set_buffer _ _ _ _ hm hZeroOB
                have hDsa := hDM (structMemWrites_within hm (by decide) wrM0)
                step hRunB into _, sb, hSubOB
                obtain ⟨rdD0, hEqSub, hTND0, hLeD0, wrD0⟩ := Dex.read_after_sub_totalBuffer _ _ _ _ _ _ hd hSubOB
                have hMsb := hMD (structMemWrites_within hd (by decide) wrD0)
                have hFr0 := (hSetM (by decide) wrM0).trans_same (hSetD (by decide) wrD0)
                have hMp0 : MktPresRes (Market.read sb mData) (Market.read s3 mData) := by
                  rw [hMsb, rdM0]; exact mktPresRes_refl _
                step hRunB into rM, sc, hm1
                have ⟨fm, dsc, msc⟩ := hAM_rew orphanBuf sb sc rM hm1
                step hRunB into rD, sd, hd1
                have ⟨fd, msd, hD1, hD2, hD3, hD4, hSumSd⟩ := hAD_rew orphanBuf sc sd rD hd1
                obtain ⟨_, hs4⟩ := (pure_ok_iff ..).mp hRunB; subst t
                refine ⟨(hFr0.trans_same (fm.weaken fun _ hx => Or.inr hx)).trans_same
                    (fd.weaken fun _ hx => Or.inl hx), ?_, ?_⟩
                · rw [dsc] at hD1 hD2 hD3 hD4 hSumSd
                  rw [rdD0] at hD1 hD2 hD3 hD4 hSumSd
                  rw [← hEqSub, hTND0, hDsa] at hSumSd
                  rw [hDsa] at hD1 hD2 hD3 hD4
                  refine ⟨hD1, hD2, hD3, hD4, ?_⟩
                  unfold DexBucketsConserved; dsimp only at *; rw [hD4, hDsa] at *; omega
                · rw [msd]; exact mktPresRes_trans msc hMp0
              · split at hRunB
                · step hRunB into ⟨⟩, sa, hZeroOB
                  obtain ⟨rdM0, wrM0⟩ := Market.read_after_set_buffer _ _ _ _ hm hZeroOB
                  have hDsa := hDM (structMemWrites_within hm (by decide) wrM0)
                  step hRunB into _, sb, hSubOB
                  obtain ⟨rdD0, hEqSub, hTND0, hLeD0, wrD0⟩ := Dex.read_after_sub_totalBuffer _ _ _ _ _ _ hd hSubOB
                  have hMsb := hMD (structMemWrites_within hd (by decide) wrD0)
                  have hFr0 := (hSetM (by decide) wrM0).trans_same (hSetD (by decide) wrD0)
                  have hMp0 : MktPresRes (Market.read sb mData) (Market.read s3 mData) := by
                    rw [hMsb, rdM0]; exact mktPresRes_refl _
                  step hRunB into rM, sc, hm1
                  have ⟨fm, dsc, msc⟩ := hAM_ins orphanBuf sb sc rM hm1
                  step hRunB into rD, sd, hd1
                  have ⟨fd, msd, hD1, hD2, hD3, hD4, hSumSd⟩ := hAD_ins orphanBuf sc sd rD hd1
                  obtain ⟨_, hs4⟩ := (pure_ok_iff ..).mp hRunB; subst t
                  refine ⟨(hFr0.trans_same (fm.weaken fun _ hx => Or.inr hx)).trans_same
                      (fd.weaken fun _ hx => Or.inl hx), ?_, ?_⟩
                  · rw [dsc] at hD1 hD2 hD3 hD4 hSumSd
                    rw [rdD0] at hD1 hD2 hD3 hD4 hSumSd
                    rw [← hEqSub, hTND0, hDsa] at hSumSd
                    rw [hDsa] at hD1 hD2 hD3 hD4
                    refine ⟨hD1, hD2, hD3, hD4, ?_⟩
                    unfold DexBucketsConserved; dsimp only at *; rw [hD4, hDsa] at *; omega
                  · rw [msd]; exact mktPresRes_trans msc hMp0
                · obtain ⟨_, hs4⟩ := (pure_ok_iff ..).mp hRunB; subst t
                  exact ⟨MemStackOr.refl s3 _, dexPres_refl _, mktPresRes_refl _⟩
            · simp only [hbPos, ↓reduceIte, pure_ok_iff] at hRunB
              obtain ⟨_, hs4⟩ := hRunB; subst t
              exact ⟨MemStackOr.refl s3 _, dexPres_refl _, mktPresRes_refl _⟩
          · obtain ⟨_, hs4⟩ := (pure_ok_iff ..).mp hRunB; subst t
            exact ⟨MemStackOr.refl s3 _, dexPres_refl _, mktPresRes_refl _⟩
        exact ⟨((hFr1.trans_same hFr2).trans_same hFr3).trans_same hFr4,
          dexPres_trans hDex4 (dexPres_trans hDex3 hDex2),
          mktPres_trans hMkt4.1 (mktPres_trans hMkt3.1 hMkt2),
          hMkt4.2.trans (hMkt3.2.trans hIns2)⟩
      split at hRunA
      · step hRunA into orphanIns, s3a, gOI
        rw [((Market.get_insurance_ok_iff ..).mp gOI).2] at hRunA
        by_cases hoPos : orphanIns > 0
        · simp only [hoPos, ↓reduceIte] at hRunA
          step hRunA into ⟨⟩, sa, hZeroOI
          obtain ⟨rdM0, wrM0⟩ := Market.read_after_set_insurance _ _ _ _ hm hZeroOI
          have hDsa := hDM (structMemWrites_within hm (by decide) wrM0)
          step hRunA into _, sb, hSubOI
          obtain ⟨rdD0, hEqSub, hTND0, hLeD0, wrD0⟩ := Dex.read_after_sub_totalInsurance _ _ _ _ _ _ hd hSubOI
          have hMsb := hMD (structMemWrites_within hd (by decide) wrD0)
          have hFr0 := (hSetM (by decide) wrM0).trans_same (hSetD (by decide) wrD0)
          have hMp0 : MktPresRes (Market.read sb mData) (Market.read s2 mData) := by
            rw [hMsb, rdM0]; exact mktPresRes_refl _
          step hRunA into rM, sc, hm1
          have ⟨fm, dsc, msc⟩ := hAM_rew orphanIns sb sc rM hm1
          step hRunA into rD, sd, hd1
          have ⟨fd, msd, hD1, hD2, hD3, hD4, hSumSd⟩ := hAD_rew orphanIns sc sd rD hd1
          have hFr3 := (hFr0.trans_same (fm.weaken fun _ hx => Or.inr hx)).trans_same
            (fd.weaken fun _ hx => Or.inl hx)
          have hDex3 : DexPresFields (Dex.read sd dData) (Dex.read s2 dData) := by
            rw [dsc] at hD1 hD2 hD3 hD4 hSumSd
            rw [rdD0] at hD1 hD2 hD3 hD4 hSumSd
            rw [← hEqSub, hTND0, hDsa] at hSumSd
            rw [hDsa] at hD1 hD2 hD3 hD4
            refine ⟨hD1, hD2, hD3, hD4, ?_⟩
            unfold DexBucketsConserved; dsimp only at *; rw [hD4, hDsa] at *; omega
          have hMkt3 : MktPresRes (Market.read sd mData) (Market.read s2 mData) := by
            rw [msd]; exact mktPresRes_trans msc hMp0
          exact hTailStep sd hFr3 hDex3 hMkt3 hRunA
        · simp only [hoPos, ↓reduceIte] at hRunA
          exact hTailStep s2 (MemStackOr.refl s2 _) (dexPres_refl _) (mktPresRes_refl _) hRunA
      · exact hTailStep s2 (MemStackOr.refl s2 _) (dexPres_refl _) (mktPresRes_refl _) hRunA
    have finishAdd : ∀ sb s1a s1 (rM rD dust : UInt64)
        (hFr0 : MemStackOr s sb (fun x => inSpan dData Dex.size x ∨ inSpan mData Market.size x))
        (hMp0 : MktPresRes (Market.read sb mData) (Market.read s mData))
        (hSumSb : (Dex.read sb dData).totalCapital.toNat + (Dex.read sb dData).totalInsurance.toNat +
            (Dex.read sb dData).totalResidual.toNat + (Dex.read sb dData).totalRewards.toNat +
            (Dex.read sb dData).totalBuffer.toNat + dust.toNat =
            (Dex.read s dData).totalCapital.toNat + (Dex.read s dData).totalInsurance.toNat +
            (Dex.read s dData).totalResidual.toNat + (Dex.read s dData).totalRewards.toNat +
            (Dex.read s dData).totalBuffer.toNat)
        (hPreSb : (Dex.read sb dData).magic = (Dex.read s dData).magic ∧
            (Dex.read sb dData).quoteMint = (Dex.read s dData).quoteMint ∧
            (Dex.read sb dData).vaultPda = (Dex.read s dData).vaultPda ∧
            (Dex.read sb dData).vaultBalance = (Dex.read s dData).vaultBalance)
        (resM : MemStackOr sb s1a (inSpan mData Market.size) ∧
          Dex.read s1a dData = Dex.read sb dData ∧ MktPresRes (Market.read s1a mData) (Market.read sb mData))
        (resD : MemStackOr s1a s1 (inSpan dData Dex.size) ∧ Market.read s1 mData = Market.read s1a mData ∧
          (Dex.read s1 dData).magic = (Dex.read s1a dData).magic ∧
          (Dex.read s1 dData).quoteMint = (Dex.read s1a dData).quoteMint ∧
          (Dex.read s1 dData).vaultPda = (Dex.read s1a dData).vaultPda ∧
          (Dex.read s1 dData).vaultBalance = (Dex.read s1a dData).vaultBalance ∧
          (Dex.read s1 dData).totalCapital.toNat + (Dex.read s1 dData).totalInsurance.toNat +
            (Dex.read s1 dData).totalResidual.toNat + (Dex.read s1 dData).totalRewards.toNat +
            (Dex.read s1 dData).totalBuffer.toNat =
          (Dex.read s1a dData).totalCapital.toNat + (Dex.read s1a dData).totalInsurance.toNat +
            (Dex.read s1a dData).totalResidual.toNat + (Dex.read s1a dData).totalRewards.toNat +
            (Dex.read s1a dData).totalBuffer.toNat + dust.toNat)
        (hA : afterDustCont s1 = .ok () t),
        MemStackOr s t (fun x => inSpan dData Dex.size x ∨ inSpan mData Market.size x) ∧
        DexPresFields (Dex.read t dData) (Dex.read s dData) ∧
        MktPresFields (Market.read t mData) (Market.read s mData) ∧
        (Market.read t mData).insFronted = 0 := by
      intro sb s1a s1 _ _ dust hFr0 hMp0 hSumSb hPreSb ⟨fm, dsc, msc⟩ ⟨fd, msd, hD1, hD2, hD3, hD4, hSumSd⟩ hA
      have hDex : DexPresFields (Dex.read s1 dData) (Dex.read s dData) := by
        rw [dsc] at hD1 hD2 hD3 hD4 hSumSd
        refine ⟨hD1.trans hPreSb.1, hD2.trans hPreSb.2.1, hD3.trans hPreSb.2.2.1, hD4.trans hPreSb.2.2.2, ?_⟩
        unfold DexBucketsConserved
        rw [hSumSd, hSumSb, hD4.trans hPreSb.2.2.2]
      have hMkt : MktPresRes (Market.read s1 mData) (Market.read s mData) := by
        rw [msd]; exact mktPresRes_trans msc hMp0
      exact stepAfter s1 ((hFr0.trans_same (fm.weaken fun _ hx => Or.inr hx)).trans_same
        (fd.weaken fun _ hx => Or.inl hx)) hDex hMkt hA
    by_cases hdPos : dust > 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hdPos)] at hRun
      step hRun into ⟨⟩, sa, hRp0
      obtain ⟨rdM0, wrM0⟩ := Market.read_after_set_realizedPool _ _ _ _ hm hRp0
      have hDsa := hDM (structMemWrites_within hm (by decide) wrM0)
      step hRun into _, sb, hSubRes
      obtain ⟨rdD0, hEqSub, hTND0, hLeD0, wrD0⟩ := Dex.read_after_sub_totalResidual _ _ _ _ _ _ hd hSubRes
      have hMsb := hMD (structMemWrites_within hd (by decide) wrD0)
      have hFr0 := (hSetM (by decide) wrM0).trans_same (hSetD (by decide) wrD0)
      have hMp0 : MktPresRes (Market.read sb mData) (Market.read s mData) := by
        rw [hMsb, rdM0]; exact mktPresRes_refl _
      have hSumSb : (Dex.read sb dData).totalCapital.toNat + (Dex.read sb dData).totalInsurance.toNat +
          (Dex.read sb dData).totalResidual.toNat + (Dex.read sb dData).totalRewards.toNat +
          (Dex.read sb dData).totalBuffer.toNat + dust.toNat =
          (Dex.read s dData).totalCapital.toNat + (Dex.read s dData).totalInsurance.toNat +
          (Dex.read s dData).totalResidual.toNat + (Dex.read s dData).totalRewards.toNat +
          (Dex.read s dData).totalBuffer.toNat := by
        rw [rdD0]; rw [← hEqSub, hTND0, hDsa]; rw [hDsa] at hLeD0; dsimp only at *; omega
      have hPreSb : (Dex.read sb dData).magic = (Dex.read s dData).magic ∧
          (Dex.read sb dData).quoteMint = (Dex.read s dData).quoteMint ∧
          (Dex.read sb dData).vaultPda = (Dex.read s dData).vaultPda ∧
          (Dex.read sb dData).vaultBalance = (Dex.read s dData).vaultBalance := by
        rw [rdD0, hDsa]; exact ⟨rfl, rfl, rfl, rfl⟩
      by_cases hIA : (!zIA) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hIA)] at hRun
        step hRun into rM, s1a, hm1
        step hRun into rD, s1, hd1
        exact finishAdd sb s1a s1 rM rD dust hFr0 hMp0 hSumSb hPreSb
          (hAM_ins dust sb s1a rM hm1) (hAD_ins dust s1a s1 rD hd1) hRun
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hIA)] at hRun
        by_cases hRR : (!zRR) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hRR)] at hRun
          step hRun into rM, s1a, hm1
          step hRun into rD, s1, hd1
          exact finishAdd sb s1a s1 rM rD dust hFr0 hMp0 hSumSb hPreSb
            (hAM_rew dust sb s1a rM hm1) (hAD_rew dust s1a s1 rD hd1) hRun
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hRR)] at hRun
          step hRun into rM, s1a, hm1
          step hRun into rD, s1, hd1
          exact finishAdd sb s1a s1 rM rD dust hFr0 hMp0 hSumSb hPreSb
            (hAM_ins dust sb s1a rM hm1) (hAD_ins dust s1a s1 rD hd1) hRun
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hdPos)] at hRun
      exact stepAfter s (MemStackOr.refl s _) (dexPres_refl _) (mktPresRes_refl _) hRun
  · have hpf : (totPnl == 0) = false := Bool.eq_false_iff.mpr hp0
    simp only [hpf, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hRun
    obtain ⟨_, hs⟩ := hRun; subst t
    exact ⟨MemStackOr.refl s _, dexPres_refl _, mktPres_refl _, hIns0⟩

private theorem resolveMarket_set4 {mData : Ptr} (vm : SpanValid mData Market.size)
    {s s1 s2 s3 s4 : SvmState} {rPool totPnl : UInt64}
    (hrp : rPool = (Market.read s mData).realizedPool)
    (htp : totPnl = (Market.read s mData).totalPosPnl)
    (setNum : Market.set_resolvedNum mData (if rPool < totPnl then rPool else totPnl) s = .ok () s1)
    (setDen : Market.set_resolvedDen mData totPnl s1 = .ok () s2)
    (setStatus : Market.set_status mData STATUS_RESOLVED s2 = .ok () s3)
    (clearFront : Market.set_insFronted mData 0 s3 = .ok () s4) :
    MemStackOr s s4 (inSpan mData Market.size) ∧
    Market.read s4 mData = { Market.read s mData with
      status := STATUS_RESOLVED
      insFronted := 0
      resolvedNum := min (Market.read s mData).realizedPool (Market.read s mData).totalPosPnl
      resolvedDen := (Market.read s mData).totalPosPnl } := by
  obtain ⟨rf1, w1⟩ := Market.read_after_set_resolvedNum _ _ _ _ vm setNum
  obtain ⟨rf2, w2⟩ := Market.read_after_set_resolvedDen _ _ _ _ vm setDen
  obtain ⟨rf3, w3⟩ := Market.read_after_set_status _ _ _ _ vm setStatus
  obtain ⟨rf4, w4⟩ := Market.read_after_set_insFronted _ _ _ _ vm clearFront
  have hFr : MemStackOr s s4 (inSpan mData Market.size) :=
    ((structMemWrites_within vm (by decide) w1).trans_same
      (structMemWrites_within vm (by decide) w2)).trans_same
      ((structMemWrites_within vm (by decide) w3).trans_same
        (structMemWrites_within vm (by decide) w4))
  have hMin : (if rPool < totPnl then rPool else totPnl) =
      min (Market.read s mData).realizedPool (Market.read s mData).totalPosPnl := by
    rw [hrp, htp, UInt64.min_def]
    by_cases hlt : (Market.read s mData).realizedPool < (Market.read s mData).totalPosPnl
    · have hle : (Market.read s mData).realizedPool ≤ (Market.read s mData).totalPosPnl := UInt64.le_of_lt hlt
      rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), ite_eq_left_of_eq_true _ _ (eq_true hle)]
    · by_cases heq : (Market.read s mData).realizedPool = (Market.read s mData).totalPosPnl
      · rw [heq, ite_eq_right_of_eq_false _ _ (eq_false (UInt64.lt_irrefl _)),
          ite_eq_left_of_eq_true _ _ (eq_true (UInt64.le_refl _))]
      · have hnle : ¬ (Market.read s mData).realizedPool ≤ (Market.read s mData).totalPosPnl :=
          fun hle => hlt (UInt64.lt_of_le_of_ne hle heq)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hlt), ite_eq_right_of_eq_false _ _ (eq_false hnle)]
  refine ⟨hFr, ?_⟩
  rw [rf4, rf3, rf2, rf1]
  change { Market.read s mData with
    resolvedNum := if rPool < totPnl then rPool else totPnl
    resolvedDen := totPnl
    status := STATUS_RESOLVED
    insFronted := 0 } = _
  rw [hMin, htp]

private theorem resolveMarket_frame {c metas signers ix p t}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.ResolveMarketAccs.Bundle c metas signers ix p,
      ∃ d m, c.accts b.dexKey = some d ∧ c.accts b.mktKey = some m ∧
        d.owner = p ∧ d.data.size = Dex.size.toNat ∧ (dexOf d).magic = MAGIC_DEX ∧
        m.owner = p ∧ m.data.size = Market.size.toNat ∧ (mktOf m).magic = MAGIC_MARKET ∧
        metaIsWritable metas b.dexKey = true ∧ metaIsWritable metas b.mktKey = true ∧
        SpanValid b.dexData Dex.size ∧ SpanValid b.mktData Market.size ∧
        spansDisjoint b.dexData Dex.size b.mktData Market.size ∧
        (mktOf m).dex = b.dexKey ∧
        MemStackOr b.tx.sPre t (fun x => inSpan b.dexData Dex.size x ∨ inSpan b.mktData Market.size x) ∧
        DexPresFields (Dex.read t b.dexData) (dexOf d) ∧
        MktPresFields (Market.read t b.mktData) { mktOf m with
          status := STATUS_RESOLVED
          resolvedNum := min (mktOf m).realizedPool (mktOf m).totalPosPnl
          resolvedDen := (mktOf m).totalPosPnl } ∧
        (Market.read t b.mktData).status = STATUS_RESOLVED ∧
        (Market.read t b.mktData).insFronted = 0 ∧
        (Market.read t b.mktData).resolvedNum = min (mktOf m).realizedPool (mktOf m).totalPosPnl ∧
        (Market.read t b.mktData).resolvedDen = (mktOf m).totalPosPnl := by
  unfold handleResolveMarket at run
  step run into ⟨_, _, _, _⟩, _, unpack
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl⟩ := Lifecycle.ResolveMarketAccs.unpack_sound bounds unpack
  let i : Fin 2 := 0; let j : Fin 2 := 1
  have ni := b.allNonDup i; have nj := b.allNonDup j
  step run into ⟨⟩, _, chkD
  obtain ⟨rfl, d, hd, hDOwn, sd, hDMag, vd⟩ := b.tx.lift_checkOwnedMagic ni (by decide) chkD
  step run into ⟨⟩, _, chkM
  obtain ⟨rfl, m, hm, hMOwn, sm, hMMag, vm⟩ := b.tx.lift_checkOwnedMagic nj (by decide) chkM
  have hdK : c.accts b.dexKey = some d := hd
  have hmK : c.accts b.mktKey = some m := hm
  have ds : Dex.size.toNat ≤ (b.tx.acct i).data.size := by
    unfold TxSlotBundle.acct; change Dex.size.toNat ≤ (c.acctOrEmpty b.dexKey).data.size
    rw [acctOrEmpty_some_eq hdK, sd]; exact Nat.le_refl _
  have ms : Market.size.toNat ≤ (b.tx.acct j).data.size := by
    unfold TxSlotBundle.acct; change Market.size.toNat ≤ (c.acctOrEmpty b.mktKey).data.size
    rw [acctOrEmpty_some_eq hmK, sm]; exact Nat.le_refl _
  have dp := Dex.readBytes_eq_read_pre b.tx ni ds
  have mp := Market.readBytes_eq_read_pre b.tx nj ms
  unfold TxSlotBundle.acct at dp mp
  change Dex.readBytes (c.acctOrEmpty b.dexKey).data = _ at dp
  change Market.readBytes (c.acctOrEmpty b.mktKey).data = _ at mp
  rw [acctOrEmpty_some_eq hdK] at dp
  rw [acctOrEmpty_some_eq hmK] at mp
  have disj := b.tx.lift_disj_data (by decide : i ≠ j) ni nj ds ms
  step run into ⟨⟩, _, chkKey
  obtain ⟨mdl, rfl⟩ := (Market.require_dex_ok_iff ..).mp chkKey
  have hMktDex : (mktOf m).dex = b.dexKey := by
    unfold mktOf; rw [mp]
    change readPubkey b.tx.sPre (b.tx.dataPtr j.val + Market.dexOff) = b.tx.key i
    have h : readPubkey b.tx.sPre (b.tx.dataPtr j.val + Market.dexOff) =
        readPubkey b.tx.sPre (AccountView.keyPtr (b.tx.slotPtr i.val)) := mdl
    rw [h]; exact b.tx.lift_read_keyPtr ni
  getField run via Market.get_status_ok_iff
  obtain ⟨_, run⟩ := bind_require_ok run
  getField run via Market.get_oiLong_ok_iff
  getField run via Market.get_oiShort_ok_iff
  getField run via Market.get_rawBasisLong_ok_iff
  getField run via Market.get_rawBasisShort_ok_iff
  getField run via Market.get_activeLegs_ok_iff
  obtain ⟨_, run⟩ := bind_require_ok run
  step run into rPool, sRp, gRp
  obtain ⟨hrp, hsrp⟩ := (Market.get_realizedPool_ok_iff ..).mp gRp
  rw [hsrp] at run
  step run into totPnl, sTp, gTp
  obtain ⟨htp, hstp⟩ := (Market.get_totalPosPnl_ok_iff ..).mp gTp
  rw [hstp] at run
  step run into ⟨⟩, s1, setNum
  step run into ⟨⟩, s2, setDen
  step run into ⟨⟩, s3, setStatus
  step run into ⟨⟩, s4, clearFront
  have ⟨hFrBefore, mkt4⟩ := resolveMarket_set4 vm hrp htp setNum setDen setStatus clearFront
  have dexSame := Dex.read_eq_of_memStackOr vd hFrBefore
    (fun _ hdx hmx => not_inSpan_of_spansDisjoint disj hmx hdx)
  have ⟨hFrSw, hDexSw, hMktSw, hInsSw⟩ :=
    sweepResolvedDust_pres vd vm disj (by rw [mkt4]) (by rw [mkt4]) run
  have hDexEq : Dex.read b.tx.sPre (b.tx.dataPtr i.val) = dexOf d := dp.symm
  have hMktEq : Market.read b.tx.sPre (b.tx.dataPtr j.val) = mktOf m := mp.symm
  rw [mkt4, hMktEq] at hMktSw
  rw [dexSame, hDexEq] at hDexSw
  refine ⟨b, d, m, hd, hm, hDOwn, sd, by rw [dex_magic_eq_u32]; exact hDMag,
    hMOwn, sm, by rw [mkt_magic_eq_u32]; exact hMMag,
    b.dex_writable, b.mkt_writable, vd, vm, disj, hMktDex,
    (hFrBefore.weaken fun _ hx => Or.inr hx).trans_same hFrSw,
    hDexSw, hMktSw, hMktSw.2.1, hInsSw, hMktSw.2.2.2.2.2.2.2.1, hMktSw.2.2.2.2.2.2.2.2.1⟩

theorem resolveMarket_pres (w : TypedWorld) : HandlerPres w .resolveMarket := by
  intro c metas signers ix hCpi sPost hB hInv _ _ hRun
  obtain ⟨hRun0, _⟩ := handler_of_cpiFree cpiFree_handleResolveMarket hRun
  obtain ⟨b, d, m, hd, hm, hDOwn, sd, hDMag, hMOwn, sm, hMMag, hDWrt, hMWrt, vd, vm, disj,
    hMktDex, hMem0, hDexF, hMktF, hStPost, hInsPost, hNumPost, hDenPost⟩ := resolveMarket_frame hB hRun0
  have hdSzLe : Dex.size.toNat ≤ (b.tx.acct ⟨0, by decide⟩).data.size := by
    unfold TxSlotBundle.acct; rw [show b.tx.key ⟨0, by decide⟩ = b.dexKey from rfl,
      acctOrEmpty_some_eq hd, sd]; exact Nat.le_refl _
  have hmSzLe : Market.size.toNat ≤ (b.tx.acct ⟨1, by decide⟩).data.size := by
    unfold TxSlotBundle.acct; rw [show b.tx.key ⟨1, by decide⟩ = b.mktKey from rfl,
      acctOrEmpty_some_eq hm, sm]; exact Nat.le_refl _
  have hFrame : MemStackOr b.tx.sPre sPost (b.tx.inDirtyDataSlots [0, 1]) :=
    (hMem0 : MemStackOr b.tx.sPre { sPost with cpiHandler := defaultCpiHandler } _).weaken fun _ hx => by
      rcases hx with h1 | h2
      · exact inDirtyDataSlots_sub b.tx (b.allNonDup ⟨0, by decide⟩) (by decide) hdSzLe h1
      · exact inDirtyDataSlots_sub b.tx (b.allNonDup ⟨1, by decide⟩) (by decide) hmSzLe h2
  obtain ⟨dPost, hdPost, hDPostOwn, hDPostSz, _, hDRead⟩ := Dex.readBytes_commitTx b.tx rfl hFrame
    (b.allNonDup ⟨0, by decide⟩) hd (by rw [sd]; exact Nat.le_refl _) hDWrt
  obtain ⟨mPost, hmPost, hMPostOwn, hMPostSz, _, hMRead⟩ := Market.readBytes_commitTx b.tx rfl hFrame
    (b.allNonDup ⟨1, by decide⟩) hm (by rw [sm]; exact Nat.le_refl _) hMWrt
  rw [show b.tx.key ⟨0, by decide⟩ = b.dexKey from rfl] at hdPost
  rw [show b.tx.key ⟨1, by decide⟩ = b.mktKey from rfl] at hmPost
  have hDRead' : dexOf dPost = Dex.read { sPost with cpiHandler := defaultCpiHandler } b.dexData := hDRead
  have hMRead' : mktOf mPost = Market.read { sPost with cpiHandler := defaultCpiHandler } b.mktData := hMRead
  have hNeDM : b.dexKey ≠ b.mktKey := fun h => by
    rw [h, hm] at hd; cases hd; exact absurd (sm.symm.trans sd) (by decide)
  obtain ⟨dA, vA, hD, hDl, _, _, hV, hVi, _, _, _, _, hMk, _⟩ := id hInv
  have hMNeDex : b.mktKey ≠ w.dexKey := fun h => by
    rw [h, hD] at hm; cases hm; exact absurd hDl.2.1 (by rw [sm]; decide)
  have hMNeVault : b.mktKey ≠ w.vaultKey := fun h => by
    rw [h, hV] at hm; cases hm; exact absurd hVi.2.1 (by rw [sm]; decide)
  have hDNeVault : b.dexKey ≠ w.vaultKey := fun h => by
    rw [h, hV] at hd; cases hd; exact absurd hVi.2.1 (by rw [sd]; decide)
  have hDisjDirty := disj_of_inDirtyDataSlots b.tx (fun k => k = b.dexKey ∨ k = b.mktKey) fun i hi => by
    rcases List.mem_cons.mp hi with hi0 | hi1
    · left; have : i = ⟨0, by decide⟩ := Fin.ext hi0; subst this; rfl
    · right; have : i = ⟨1, by decide⟩ := Fin.ext (List.mem_singleton.mp hi1); subst this; rfl
  refine stepFacts_of_dirty_keys hB hInv (fun k => k = b.dexKey ∨ k = b.mktKey)
    (b.tx.inDirtyDataSlots [0, 1]) (fun x hx hNW => memStackOr_accMem hFrame x hx hNW) hDisjDirty
    ?_ (fun h => h.elim hDNeVault.symm hMNeVault.symm) ?_ ?_ ?_ ?_
  · intro dA0 hD0 hDl0 hVk0 hBk0
    by_cases hEq : b.dexKey = w.dexKey
    · rw [hEq] at hd hdPost
      rw [hd] at hD0; cases hD0
      refine ⟨dPost, hdPost, ⟨hDPostOwn.trans hDOwn, hDPostSz.trans sd, ?_⟩, ?_, ?_, ?_, ?_⟩
      · rw [hDRead']; exact hDexF.1.trans hDMag
      · rw [hDRead', hDexF.2.2.1]; exact hVk0
      · rw [hDRead']; exact hDexF.2.2.2.2.mpr hBk0
      · rw [hDRead']; exact hDexF.2.1
      · rw [hDRead']; exact hDexF.2.2.2.1
    · obtain ⟨dA', hD', hDO, hDD, _⟩ := untouched_some_eq (DirtyKeys := fun k => k = b.dexKey ∨ k = b.mktKey) hB
        (fun x hx hNW => memStackOr_accMem hFrame x hx hNW) hDisjDirty hD0
        (fun h => by rcases h with h1 | h1; exact hEq h1.symm; exact hMNeDex h1.symm)
      have hDexEq : dexOf dA' = dexOf dA0 := by unfold dexOf; rw [hDD]
      exact ⟨dA', hD', isDexAcct_of_eq hDO hDD hDl0, by rw [hDexEq, hVk0],
        by rw [hDexEq]; exact hBk0, by rw [hDexEq], by rw [hDexEq]⟩
  · intro k a' hk hka' hMl hMd
    rcases hk with rfl | rfl
    · rw [hdPost] at hka'; cases hka'
      exact absurd hMl (not_isMktAcct_of_size_ne (by rw [hDPostSz, sd]; decide))
    · rw [hmPost] at hka'; cases hka'
      have hOldDex : (mktOf m).dex = w.dexKey := by
        rw [hMRead', hMktF.2.2.2.1] at hMd; exact hMd
      have hGI := hMk b.mktKey m hm ⟨hMOwn, sm, hMMag⟩ hOldDex
      rw [hMRead']
      refine ⟨?_, ?_, ?_, Or.inr hInsPost, fun _ => hInsPost, fun _ => ?_⟩
      · rw [hMktF.2.2.2.2.2.1]; exact hGI.1
      · rw [hMktF.2.2.2.2.2.2.1]; exact hGI.2.1
      · rw [hMktF.2.2.1]; exact hGI.2.2.1
      · rw [hNumPost, hDenPost, UInt64.min_def]
        split
        · exact UInt64.le_iff_toNat_le.mp ‹_›
        · exact Nat.le_refl _
  · intro k a' hk hka' hPl _
    rcases hk with rfl | rfl
    · rw [hdPost] at hka'; cases hka'
      exact absurd hPl (not_isPflAcct_of_size_ne (by rw [hDPostSz, sd]; decide))
    · rw [hmPost] at hka'; cases hka'
      exact absurd hPl (not_isPflAcct_of_size_ne (by rw [hMPostSz, sm]; decide))
  · intro k a hk hka hMl hMd
    rcases hk with rfl | rfl
    · rw [hd] at hka; cases hka
      exact absurd hMl (not_isMktAcct_of_size_ne (by rw [sd]; decide))
    · rw [hm] at hka; cases hka
      refine ⟨mPost, hmPost, Or.inl ⟨⟨hMPostOwn.trans hMOwn, hMPostSz.trans sm, ?_⟩, ?_, ?_⟩⟩
      · rw [hMRead', hMktF.1]; exact hMMag
      · rw [hMRead', hMktF.2.2.2.1]; exact hMd
      · unfold mktAuthKeys
        rw [hMRead', hMktF.2.2.2.2.1, hMktF.2.2.2.2.2.2.2.2.2.1,
          hMktF.2.2.2.2.2.2.2.2.2.2.1, hMktF.2.2.2.2.2.2.2.2.2.2.2]
  · intro k a hk hka hRl
    rcases hk with rfl | rfl
    · rw [hd] at hka; cases hka; exact absurd hRl (not_isRetiredAcct_of_dex hDMag)
    · rw [hm] at hka; cases hka; exact absurd hRl (not_isRetiredAcct_of_mkt hMMag)

end ResolveMarketSec

/-! ## 6. Op 2 `createMarket_pres` -/

section CreateMarketSec

local macro "peelPureCM " h:ident " using " pf:term : tactic =>
  `(tactic| (obtain ⟨_, _, $h:ident⟩ := bind_pureM_ok $pf $h:ident))

local macro "peelGuardCM " h:ident : tactic =>
  `(tactic| (obtain ⟨_, $h:ident⟩ := bind_require_ok $h:ident))

private theorem pureOwnedCM (a : AccountView) (p n : UInt64) : PureM (checkOwned a p n) := by
  unfold checkOwned
  exact PureM.bind (PureM.requireKeyEq a.ownerPtr p Err.illegalOwner) fun _ =>
    PureM.bind (PureM.dataLen _) fun _ => PureM.require _ _

private theorem pureUninitCM (a : AccountView) (e : UInt64) : PureM (checkUninitErr a e) := by
  unfold checkUninitErr checkMagic
  exact PureM.bind (PureM.readDataU32 a 0) fun _ => PureM.require _ _

private theorem pureFundingCM (cfg : UInt64) : PureM (Percolator.Core.Kernels.checkFundingCfg cfg) := by
  unfold Percolator.Core.Kernels.checkFundingCfg
  apply PureM.ite <;> intro _
  · exact PureM.require _ _
  · exact PureM.pure _

private theorem pureZeroKeyCM (p : Ptr) : PureM (Percolator.Core.Kernels.pubkeyIsZero p) := by
  unfold Percolator.Core.Kernels.pubkeyIsZero
  exact PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ =>
    PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ => PureM.pure _

private theorem splitWhenTwoCM {α : Type} {c : Prop} [Decidable c]
    {m n : SolanaM Unit} {k : Unit → SolanaM α} {s t : SvmState} {r : α}
    (h : (if c then (do m; n >>= k) else k ()) s = .ok r t) :
    ∃ u, (if c then (do m; n) else pure ()) s = .ok () u ∧ k () u = .ok r t := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h ⊢
    obtain ⟨⟨⟩, u, hm, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨⟨⟩, v, hn, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    exact ⟨v, (bind_ok_iff _ _ _ _ _).mpr ⟨(), u, hm, hn⟩, h⟩
  · simp only [hc, ↓reduceIte] at h ⊢
    exact ⟨s, rfl, h⟩

private theorem dataKeyDisjCM {c m sg ix p k} (b : TxSlotBundle c m sg ix p k)
    {i j : Fin k} (hne : j ≠ i) (ni : b.nonDup i = true) (nj : b.nonDup j = true)
    {sz : Ptr} (fit : sz.toNat ≤ (b.acct i).data.size) :
    spansDisjoint (b.dataPtr i.val) sz (AccountView.keyPtr (b.slotPtr j.val)) 32 := by
  have hj_lt := Nat.lt_of_lt_of_le j.isLt b.hLen
  have hi_lt := Nat.lt_of_lt_of_le i.isLt b.hLen
  have hjI := b.slot_info nj
  have hiI := b.slot_info ni
  have hSj : b.slotPtr j.val = accPtr ACC_MEM_LO (txAccSpecs c m sg) j.val := rfl
  have hSi : b.slotPtr i.val = accPtr ACC_MEM_LO (txAccSpecs c m sg) i.val := rfl
  have hAj : (c.acctOrEmpty (m[j.val]'hj_lt).key).data.size = (b.acct j).data.size := rfl
  have hAi : (c.acctOrEmpty (m[i.val]'hi_lt).key).data.size = (b.acct i).data.size := rfl
  have hDisj := serializeTx_nonDup_disj_slots c m sg ix p b.hB hj_lt hi_lt
    (Fin.val_ne_of_ne hne) (b.hNonDup j nj) (b.hNonDup i ni)
  dsimp only at hDisj
  rw [← hSj, ← hSi, hAj, hAi] at hDisj
  have hPK := u64_add_toNat_noWrap (a := b.slotPtr j.val) (b := ABI.accKeyOffset)
    (by have : ABI.accKeyOffset.toNat = 8 := rfl; omega)
  have hPD := u64_add_toNat_noWrap (a := b.slotPtr i.val) (b := ABI.accDataOffset)
    (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)
  have h8 : ABI.accKeyOffset.toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hS := b.hB.2.1 (b.accMeta i) (List.getElem_mem hi_lt)
  change (b.acct i).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 at hS
  have hRA : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  unfold spansDisjoint AccountView.keyPtr TxSlotBundle.dataPtr AccountView.dataPtr
  rw [hPK, h8, h32, hPD, h88]
  rcases hDisj with h1 | h2
  · right; omega
  · left; omega

private theorem cpiFree_handleCreateMarket (i : Ptr) : CpiHandlerFree (handleCreateMarket i) := by
  unfold handleCreateMarket
  refine cpiFree_bind (cpiFree_unpack_createMkt i) fun _ => ?_
  refine cpiFree_bind (cpiFree_require _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_requireWritable _) fun _ => ?_
  refine cpiFree_bind (cpiFree_checkOwnedMagic _ _ _ _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_checkFresh _ _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_requireKeyEq _ _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
  refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
  have hAfterCfg : ∀ (initPrice imBps mmBps liqFeeBps tradeFeeBps maxMoveBps maxOi maxStaleness
      minMm fundingCfg : UInt64) (maxFrontBps : UInt16)
      (dex mkt oracleAuth : AccountView) (ix : LeanSVM.ByteSlice),
      CpiHandlerFree (do
        SolanaM.require (minMm > 0) PErr.invalidParams
        SolanaM.require (maxFrontBps.toUInt64 <= BPS_DEN) PErr.invalidParams
        if tradeFeeBps > 0 then
          SolanaM.require (ix.len >= 113) PErr.invalidParams
          SolanaM.require (!(← Percolator.Core.Kernels.pubkeyIsZero (ix.ptr + 81))) PErr.invalidParams
        SolanaM.require (initPrice > 0 && initPrice <= MAX_PRICE) PErr.invalidParams
        SolanaM.require (maxStaleness >= 1 && maxStaleness <= MAX_STALENESS) PErr.invalidParams
        SolanaM.require (mmBps > 0 && mmBps < imBps && imBps <= BPS_DEN) PErr.invalidParams
        SolanaM.require (liqFeeBps <= mmBps && maxMoveBps <= 1500) PErr.invalidParams
        let k5MoveBps := 5 * maxMoveBps + (maxMoveBps * maxMoveBps * 12 + 9999) / 10000
        let liqAtP5 := liqFeeBps + (liqFeeBps * k5MoveBps + 9999) / 10000
        SolanaM.require ((← checkedAdd64 k5MoveBps liqAtP5) <= mmBps &&
                         (← checkedAdd64 mmBps maxMoveBps) <= imBps) PErr.invalidParams
        SolanaM.require (tradeFeeBps <= 1000 && maxOi > 0 && maxOi <= MAX_OI) PErr.invalidParams
        Percolator.Core.Kernels.checkFundingCfg fundingCfg
        let initNot ← mulDiv64Ceil maxOi initPrice POS_SCALE
        SolanaM.require (initNot <= MAX_MKT_NOTIONAL) PErr.invalidParams
        let mid ← Dex.get_nextMarketId (AccountView.dataPtr dex)
        Dex.set_nextMarketId (AccountView.dataPtr dex) (← checkedAdd64 mid 1)
        let mData := AccountView.dataPtr mkt
        zeroWordsRun mData (Market.size >>> 3)
        Market.set_magic mData MAGIC_MARKET
        Market.set_status mData STATUS_ACTIVE
        Market.set_maxFrontBps mData maxFrontBps
        Market.set_marketId mData mid
        Market.copy_dex mData (AccountView.keyPtr dex)
        Market.copy_oracleAuth mData (AccountView.keyPtr oracleAuth)
        Market.set_markPrice mData initPrice
        Market.set_lastOracleSlot mData (← Percolator.Core.Kernels.getClockSlot)
        Market.set_maxStaleness mData maxStaleness
        Market.set_imBps mData imBps
        Market.set_mmBps mData mmBps
        Market.set_liqFeeBps mData liqFeeBps
        Market.set_tradeFeeBps mData tradeFeeBps
        Market.set_maxMoveBps mData maxMoveBps
        Market.set_maxOi mData maxOi
        Market.set_adlLong mData ADL_ONE
        Market.set_adlShort mData ADL_ONE
        Market.set_kLong mData K_ZERO
        Market.set_kShort mData K_ZERO
        Market.set_minMm mData minMm
        if ix.len >= 113 then Market.copy_rewardRecipient mData (ix.ptr + 81)
        Market.set_fundingCfg mData fundingCfg
        if ix.len >= 155 then Market.copy_insuranceAuth mData (ix.ptr + 123)
        if ix.len >= 187 then Market.copy_bufferAuth mData (ix.ptr + 155)) := by
    intro initPrice imBps mmBps liqFeeBps tradeFeeBps maxMoveBps maxOi maxStaleness
      minMm fundingCfg maxFrontBps dex mkt oracleAuth ix
    refine cpiFree_bind (cpiFree_require _ _) fun _ => ?_
    refine cpiFree_bind (cpiFree_require _ _) fun _ => ?_
    have hTail : ∀ dData : UInt64,
        CpiHandlerFree (do
          SolanaM.require (initPrice > 0 && initPrice <= MAX_PRICE) PErr.invalidParams
          SolanaM.require (maxStaleness >= 1 && maxStaleness <= MAX_STALENESS) PErr.invalidParams
          SolanaM.require (mmBps > 0 && mmBps < imBps && imBps <= BPS_DEN) PErr.invalidParams
          SolanaM.require (liqFeeBps <= mmBps && maxMoveBps <= 1500) PErr.invalidParams
          let k5MoveBps := 5 * maxMoveBps + (maxMoveBps * maxMoveBps * 12 + 9999) / 10000
          let liqAtP5 := liqFeeBps + (liqFeeBps * k5MoveBps + 9999) / 10000
          SolanaM.require ((← checkedAdd64 k5MoveBps liqAtP5) <= mmBps &&
                           (← checkedAdd64 mmBps maxMoveBps) <= imBps) PErr.invalidParams
          SolanaM.require (tradeFeeBps <= 1000 && maxOi > 0 && maxOi <= MAX_OI) PErr.invalidParams
          Percolator.Core.Kernels.checkFundingCfg fundingCfg
          let initNot ← mulDiv64Ceil maxOi initPrice POS_SCALE
          SolanaM.require (initNot <= MAX_MKT_NOTIONAL) PErr.invalidParams
          let mid ← Dex.get_nextMarketId dData
          Dex.set_nextMarketId dData (← checkedAdd64 mid 1)
          let mData := AccountView.dataPtr mkt
          zeroWordsRun mData (Market.size >>> 3)
          Market.set_magic mData MAGIC_MARKET
          Market.set_status mData STATUS_ACTIVE
          Market.set_maxFrontBps mData maxFrontBps
          Market.set_marketId mData mid
          Market.copy_dex mData (AccountView.keyPtr dex)
          Market.copy_oracleAuth mData (AccountView.keyPtr oracleAuth)
          Market.set_markPrice mData initPrice
          Market.set_lastOracleSlot mData (← Percolator.Core.Kernels.getClockSlot)
          Market.set_maxStaleness mData maxStaleness
          Market.set_imBps mData imBps
          Market.set_mmBps mData mmBps
          Market.set_liqFeeBps mData liqFeeBps
          Market.set_tradeFeeBps mData tradeFeeBps
          Market.set_maxMoveBps mData maxMoveBps
          Market.set_maxOi mData maxOi
          Market.set_adlLong mData ADL_ONE
          Market.set_adlShort mData ADL_ONE
          Market.set_kLong mData K_ZERO
          Market.set_kShort mData K_ZERO
          Market.set_minMm mData minMm
          if ix.len >= 113 then Market.copy_rewardRecipient mData (ix.ptr + 81)
          Market.set_fundingCfg mData fundingCfg
          if ix.len >= 155 then Market.copy_insuranceAuth mData (ix.ptr + 123)
          if ix.len >= 187 then Market.copy_bufferAuth mData (ix.ptr + 155)) := by
      intro dData
      refine cpiFree_bind (cpiFree_require _ _) fun _ =>
        cpiFree_bind (cpiFree_require _ _) fun _ =>
        cpiFree_bind (cpiFree_require _ _) fun _ =>
        cpiFree_bind (cpiFree_require _ _) fun _ =>
        cpiFree_bind (cpiFree_checkedAdd64 _ _) fun _ =>
        cpiFree_bind (cpiFree_checkedAdd64 _ _) fun _ =>
        cpiFree_bind (cpiFree_require _ _) fun _ =>
        cpiFree_bind (cpiFree_require _ _) fun _ =>
        cpiFree_bind (cpiFree_checkFundingCfg _) fun _ =>
        cpiFree_bind (cpiFree_mulDiv64Ceil _ _ _) fun _ =>
        cpiFree_bind (cpiFree_require _ _) fun _ =>
        cpiFree_bind (cpiFree_loadU64 _ _) fun _ =>
        cpiFree_bind (cpiFree_checkedAdd64 _ _) fun _ =>
        cpiFree_bind (cpiFree_storeU64 _ _ _) fun _ =>
        cpiFree_bind (cpiFree_zeroWordsRun _ _) fun _ =>
        cpiFree_bind (cpiFree_storeU32 _ _ _) fun _ =>
        cpiFree_bind (cpiFree_storeU8 _ _ _) fun _ =>
        cpiFree_bind (cpiFree_storeU16 _ _ _) fun _ =>
        cpiFree_bind (cpiFree_storeU64 _ _ _) fun _ =>
        cpiFree_bind (cpiFree_pubkeyCopy _ _) fun _ =>
        cpiFree_bind (cpiFree_pubkeyCopy _ _) fun _ =>
        cpiFree_bind (cpiFree_storeU64 _ _ _) fun _ =>
        cpiFree_bind cpiFree_getClockSlot fun _ =>
        cpiFree_bind (cpiFree_storeU64 _ _ _) fun _ =>
        cpiFree_bind (cpiFree_storeU64 _ _ _) fun _ =>
        cpiFree_bind (cpiFree_storeU64 _ _ _) fun _ =>
        cpiFree_bind (cpiFree_storeU64 _ _ _) fun _ =>
        cpiFree_bind (cpiFree_storeU64 _ _ _) fun _ =>
        cpiFree_bind (cpiFree_storeU64 _ _ _) fun _ =>
        cpiFree_bind (cpiFree_storeU64 _ _ _) fun _ =>
        cpiFree_bind (cpiFree_storeU64 _ _ _) fun _ =>
        cpiFree_bind (cpiFree_storeU64 _ _ _) fun _ =>
        cpiFree_bind (cpiFree_storeU64 _ _ _) fun _ =>
        cpiFree_bind (cpiFree_storeU64 _ _ _) fun _ =>
        cpiFree_bind (cpiFree_storeU64 _ _ _) fun _ =>
        cpiFree_bind (cpiFree_storeU64 _ _ _) fun _ => ?_
      have hAfterRew : ∀ (mData fundingCfg : UInt64), CpiHandlerFree (do
          Market.set_fundingCfg mData fundingCfg
          if ix.len >= 155 then Market.copy_insuranceAuth mData (ix.ptr + 123)
          if ix.len >= 187 then Market.copy_bufferAuth mData (ix.ptr + 155)) := fun _ _ => by
        refine cpiFree_bind (cpiFree_storeU64 _ _ _) fun _ => ?_
        apply cpiFree_ite
        · refine cpiFree_bind (cpiFree_pubkeyCopy _ _) fun _ => ?_
          exact cpiFree_ite _ (cpiFree_pubkeyCopy _ _) (cpiFree_pure _)
        · exact cpiFree_ite _ (cpiFree_pubkeyCopy _ _) (cpiFree_pure _)
      apply cpiFree_ite
      · exact cpiFree_bind (cpiFree_pubkeyCopy _ _) fun _ => hAfterRew _ _
      · exact hAfterRew _ _
    apply cpiFree_ite
    · exact cpiFree_bind (cpiFree_require _ _) fun _ =>
        cpiFree_bind (cpiFree_pubkeyIsZero _) fun _ =>
        cpiFree_bind (cpiFree_require _ _) fun _ => hTail _
    · exact hTail _
  apply cpiFree_ite
  · refine cpiFree_bind (cpiFree_loadU64 _ _) fun _ => ?_
    apply cpiFree_ite
    · exact cpiFree_bind (cpiFree_loadU16 _ _) fun _ => hAfterCfg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · exact cpiFree_bind (cpiFree_pure _) fun _ => hAfterCfg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · refine cpiFree_bind (cpiFree_pure _) fun _ => ?_
    apply cpiFree_ite
    · exact cpiFree_bind (cpiFree_loadU16 _ _) fun _ => hAfterCfg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · exact cpiFree_bind (cpiFree_pure _) fun _ => hAfterCfg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private def MktCreateFields (d : Pubkey) (m : Market) : Prop :=
  m.magic = MAGIC_MARKET ∧ m.status = STATUS_ACTIVE ∧
  m.maxFrontBps.toNat ≤ BPS_DEN.toNat ∧ m.dex = d ∧
  m.adlLong = ADL_ONE ∧ m.adlShort = ADL_ONE ∧
  m.realizedPool = 0 ∧ m.insFronted = 0

private theorem mktCreate_write_disj {mData off w : UInt64} {s1 s2 : SvmState} {d : Pubkey}
    (vm : SpanValid mData Market.size) (hFit : off.toNat + w.toNat ≤ Market.size.toNat)
    (hDisj08 : off.toNat + w.toNat ≤ 0 ∨ 8 ≤ off.toNat)
    (hDisjDex : off.toNat + w.toNat ≤ 16 ∨ 48 ≤ off.toNat)
    (hDisjRp : off.toNat + w.toNat ≤ 176 ∨ 184 ≤ off.toNat)
    (hDisjAdl : off.toNat + w.toNat ≤ 240 ∨ 256 ≤ off.toNat)
    (hDisjIf : off.toNat + w.toNat ≤ 360 ∨ 368 ≤ off.toNat)
    (hw : StructMemWrites mData [⟨off, w⟩] s1 s2)
    (hPre : MktCreateFields d (Market.read s1 mData)) :
    MemStackOr s1 s2 (inSpan mData Market.size) ∧ MktCreateFields d (Market.read s2 mData) := by
  have hFr := structMemWrites_within vm hFit hw
  have hVm1 : STACK_MEM_HI.toNat ≤ mData.toNat := vm.1
  have hmSize : Market.size.toNat = 464 := rfl
  have hVm2 : mData.toNat + 464 < 2 ^ 64 := by simpa only [hmSize] using vm.2
  have hEq : ∀ a n : UInt64, a.toNat + n.toNat ≤ Market.size.toNat →
      (a.toNat + n.toNat ≤ off.toNat ∨ off.toNat + w.toNat ≤ a.toNat) →
      memEqRange s2.mem s1.mem (mData + a) n := fun a n han hdn x hx =>
    hw x fun hBad => by
      rcases hBad with hSt | ⟨g, hg, hIn⟩
      · unfold inSpan at hx; rw [u64_add_toNat_noWrap (a := mData) (b := a) (by omega)] at hx; omega
      · cases List.mem_singleton.mp hg
        unfold inSpan at hx; unfold inFieldSpan at hIn
        dsimp only at hIn; unfold inSpan at hIn
        rw [u64_add_toNat_noWrap (a := mData) (b := a) (by omega)] at hx
        rw [u64_add_toNat_noWrap (a := mData) (b := off) (by omega)] at hIn
        omega
  have hmNW : ∀ a n : UInt64, a.toNat + n.toNat ≤ Market.size.toNat →
      (mData + a).toNat + n.toNat ≤ 2 ^ 64 := fun a n han => by
    rw [u64_add_toNat_noWrap (a := mData) (b := a) (by omega)]; omega
  refine ⟨hFr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s2.readU32 (mData + 0) = MAGIC_MARKET
    rw [readU32_eq_of_memEqRange (hmNW 0 4 (by decide)) (hEq 0 4 (by decide) (by
      have : (0 : UInt64).toNat = 0 := rfl; have : (4 : UInt64).toNat = 4 := rfl; omega))]
    exact hPre.1
  · change s2.mem (mData + 4) = STATUS_ACTIVE
    rw [hEq 4 1 (by decide) (by
      have : (4 : UInt64).toNat = 4 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega)
      (mData + 4) (by unfold inSpan; have : (1 : UInt64).toNat = 1 := rfl; omega)]
    exact hPre.2.1
  · change (s2.readU16 (mData + 6)).toNat ≤ BPS_DEN.toNat
    rw [readU16_eq_of_memEqRange (hmNW 6 2 (by decide)) (hEq 6 2 (by decide) (by
      have : (6 : UInt64).toNat = 6 := rfl; have : (2 : UInt64).toNat = 2 := rfl; omega))]
    exact hPre.2.2.1
  · change readPubkey s2 (mData + 16) = d
    rw [readPubkey_eq_of_memEqRange (hmNW 16 32 (by decide)) (hEq 16 32 (by decide) (by
      have : (16 : UInt64).toNat = 16 := rfl; have : (32 : UInt64).toNat = 32 := rfl; omega))]
    exact hPre.2.2.2.1
  · change s2.readU64 (mData + 240) = ADL_ONE
    rw [readU64_eq_of_memEqRange (hmNW 240 8 (by decide)) (hEq 240 8 (by decide) (by
      have : (240 : UInt64).toNat = 240 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega))]
    exact hPre.2.2.2.2.1
  · change s2.readU64 (mData + 248) = ADL_ONE
    rw [readU64_eq_of_memEqRange (hmNW 248 8 (by decide)) (hEq 248 8 (by decide) (by
      have : (248 : UInt64).toNat = 248 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega))]
    exact hPre.2.2.2.2.2.1
  · change s2.readU64 (mData + 176) = 0
    rw [readU64_eq_of_memEqRange (hmNW 176 8 (by decide)) (hEq 176 8 (by decide) (by
      have : (176 : UInt64).toNat = 176 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega))]
    exact hPre.2.2.2.2.2.2.1
  · change s2.readU64 (mData + 360) = 0
    rw [readU64_eq_of_memEqRange (hmNW 360 8 (by decide)) (hEq 360 8 (by decide) (by
      have : (360 : UInt64).toNat = 360 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega))]
    exact hPre.2.2.2.2.2.2.2

private theorem pubkeyCopy_stackSp {dst src : Ptr} {s t : SvmState}
    (h : pubkeyCopy dst src s = .ok () t) : t.stackSp = s.stackSp := by
  unfold pubkeyCopy at h
  simp only [bind_ok_iff, rawLoadU64_ok_iff, rawStoreU64_ok_iff] at h
  rcases h with ⟨_, _, ⟨_, rfl⟩, _, _, rfl, _, _, ⟨_, rfl⟩, _, _, rfl,
    _, _, ⟨_, rfl⟩, _, _, rfl, _, _, ⟨_, rfl⟩, rfl⟩
  rfl

private theorem createMarket_initMkt_tail {mData dexKeyPtr oracleKeyPtr ixPtr ixLen : UInt64}
    {d : Pubkey} {maxFrontBps : UInt16} {mid initPrice maxStaleness imBps mmBps liqFeeBps
      tradeFeeBps maxMoveBps maxOi minMm fundingCfg : UInt64}
    {s t : SvmState}
    (vm : SpanValid mData Market.size)
    (vdex : SpanValid dexKeyPtr 32) (hdDisj : spansDisjoint mData Market.size dexKeyPtr 32)
    (hdKey : readPubkey s dexKeyPtr = d)
    (hFront : maxFrontBps.toNat ≤ BPS_DEN.toNat)
    (hSpLo : 41 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSpAlign : s.stackSp.toNat % 8 = 0)
    (run : (do
      zeroWordsRun mData (Market.size >>> 3)
      Market.set_magic mData MAGIC_MARKET
      Market.set_status mData STATUS_ACTIVE
      Market.set_maxFrontBps mData maxFrontBps
      Market.set_marketId mData mid
      Market.copy_dex mData dexKeyPtr
      Market.copy_oracleAuth mData oracleKeyPtr
      Market.set_markPrice mData initPrice
      Market.set_lastOracleSlot mData (← Percolator.Core.Kernels.getClockSlot)
      Market.set_maxStaleness mData maxStaleness
      Market.set_imBps mData imBps
      Market.set_mmBps mData mmBps
      Market.set_liqFeeBps mData liqFeeBps
      Market.set_tradeFeeBps mData tradeFeeBps
      Market.set_maxMoveBps mData maxMoveBps
      Market.set_maxOi mData maxOi
      Market.set_adlLong mData ADL_ONE
      Market.set_adlShort mData ADL_ONE
      Market.set_kLong mData K_ZERO
      Market.set_kShort mData K_ZERO
      Market.set_minMm mData minMm
      if ixLen >= 113 then Market.copy_rewardRecipient mData (ixPtr + 81)
      Market.set_fundingCfg mData fundingCfg
      if ixLen >= 155 then Market.copy_insuranceAuth mData (ixPtr + 123)
      if ixLen >= 187 then Market.copy_bufferAuth mData (ixPtr + 155)) s = .ok () t) :
    MemStackOr s t (inSpan mData Market.size) ∧ MktCreateFields d (Market.read t mData) := by
  step run into ⟨⟩, s0, hZero
  obtain ⟨w0, hSp0, _, _, _, _, _, h64, _⟩ := zeroInit_all_zero_fields _ _ vm (by decide) hZero
  have f0 : MemStackOr s s0 (inSpan mData Market.size) :=
    MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
      cases List.mem_singleton.mp hg; unfold inFieldSpan at hx; rw [u64_add_0] at hx; exact hx) w0
  have hRp0 : (Market.read s0 mData).realizedPool = 0 := h64 Market.realizedPoolOff (by decide)
  have hIf0 : (Market.read s0 mData).insFronted = 0 := h64 Market.insFrontedOff (by decide)
  step run into ⟨⟩, s1, hMag
  obtain ⟨rm1, wm1⟩ := Market.read_after_set_magic _ _ _ _ vm hMag
  have f1 := f0.trans_same (structMemWrites_within vm (by decide) wm1)
  step run into ⟨⟩, s2, hSt
  obtain ⟨rm2, wm2⟩ := Market.read_after_set_status _ _ _ _ vm hSt
  have f2 := f1.trans_same (structMemWrites_within vm (by decide) wm2)
  step run into ⟨⟩, s3, hFb
  obtain ⟨rm3, wm3⟩ := Market.read_after_set_maxFrontBps _ _ _ _ vm hFb
  have f3 := f2.trans_same (structMemWrites_within vm (by decide) wm3)
  step run into ⟨⟩, s4, hId
  obtain ⟨rm4, wm4⟩ := Market.read_after_set_marketId _ _ _ _ vm hId
  have f4 := f3.trans_same (structMemWrites_within vm (by decide) wm4)
  step run into ⟨⟩, s5, hDexC
  obtain ⟨rm5, wm5⟩ := Market.read_after_copy_dex _ _ _ _ vm
    (spansDisjoint_sub_left vm (by decide) hdDisj) (Nat.le_of_lt vdex.2) hDexC
  have hdK4 : readPubkey s4 dexKeyPtr = d := by
    rw [readPubkey_eq_of_memStackOr_span vdex (spansDisjoint_symm hdDisj) f4]; exact hdKey
  have f5 := f4.trans_same (structMemWrites_within vm (by decide) wm5)
  have hMkt5 : (Market.read s5 mData).magic = MAGIC_MARKET ∧
      (Market.read s5 mData).status = STATUS_ACTIVE ∧
      (Market.read s5 mData).maxFrontBps = maxFrontBps ∧
      (Market.read s5 mData).dex = d ∧
      (Market.read s5 mData).realizedPool = 0 ∧
      (Market.read s5 mData).insFronted = 0 := by
    rw [rm5, rm4, rm3, rm2, rm1, hdK4]
    exact ⟨rfl, rfl, rfl, rfl, hRp0, hIf0⟩
  have hNW32 : ∀ off : UInt64, off.toNat + 32 ≤ Market.size.toNat → (mData + off).toNat + 32 ≤ 2 ^ 64 :=
    fun off hf => by have := vm.2; rw [u64_add_toNat_noWrap (by omega)]; omega
  have wDisj : ∀ {off w : UInt64} {sa sb : SvmState},
      off.toNat + w.toNat ≤ Market.size.toNat →
      (off.toNat + w.toNat ≤ 0 ∨ 8 ≤ off.toNat) →
      (off.toNat + w.toNat ≤ 16 ∨ 48 ≤ off.toNat) →
      (off.toNat + w.toNat ≤ 176 ∨ 184 ≤ off.toNat) →
      (off.toNat + w.toNat ≤ 240 ∨ 256 ≤ off.toNat) →
      (off.toNat + w.toNat ≤ 360 ∨ 368 ≤ off.toNat) →
      StructMemWrites mData [⟨off, w⟩] sa sb →
      MemStackOr sa sb (inSpan mData Market.size) ∧
      (MktCreateFields d (Market.read sa mData) → MktCreateFields d (Market.read sb mData)) := by
    intro off w sa sb fit d1 d2 d3 d4 d5 wr
    exact ⟨structMemWrites_within vm fit wr, fun h => (mktCreate_write_disj vm fit d1 d2 d3 d4 d5 wr h).2⟩
  have stepPreAdl : ∀ {sa sb : SvmState} {off w : UInt64},
      off.toNat + w.toNat ≤ Market.size.toNat →
      (off.toNat + w.toNat ≤ 0 ∨ 8 ≤ off.toNat) → (off.toNat + w.toNat ≤ 16 ∨ 48 ≤ off.toNat) →
      (off.toNat + w.toNat ≤ 176 ∨ 184 ≤ off.toNat) → (off.toNat + w.toNat ≤ 360 ∨ 368 ≤ off.toNat) →
      StructMemWrites mData [⟨off, w⟩] sa sb →
      MemStackOr s sa (inSpan mData Market.size) →
      (Market.read sa mData).magic = MAGIC_MARKET ∧ (Market.read sa mData).status = STATUS_ACTIVE ∧
      (Market.read sa mData).maxFrontBps = maxFrontBps ∧ (Market.read sa mData).dex = d ∧
      (Market.read sa mData).realizedPool = 0 ∧ (Market.read sa mData).insFronted = 0 →
      MemStackOr s sb (inSpan mData Market.size) ∧
      (Market.read sb mData).magic = MAGIC_MARKET ∧ (Market.read sb mData).status = STATUS_ACTIVE ∧
      (Market.read sb mData).maxFrontBps = maxFrontBps ∧ (Market.read sb mData).dex = d ∧
      (Market.read sb mData).realizedPool = 0 ∧ (Market.read sb mData).insFronted = 0 := by
    intro sa sb off w fit d1 d2 d3 d5 wr fsa hP
    have hFr := structMemWrites_within vm fit wr
    have hVm1 : STACK_MEM_HI.toNat ≤ mData.toNat := vm.1
    have hmSize : Market.size.toNat = 464 := rfl
    have hVm2 : mData.toNat + 464 < 2 ^ 64 := by simpa only [hmSize] using vm.2
    have hEq : ∀ a n : UInt64, a.toNat + n.toNat ≤ Market.size.toNat →
        (a.toNat + n.toNat ≤ off.toNat ∨ off.toNat + w.toNat ≤ a.toNat) →
        memEqRange sb.mem sa.mem (mData + a) n := fun a n han hdn x hx =>
      wr x fun hBad => by
        rcases hBad with hSt | ⟨g, hg, hIn⟩
        · unfold inSpan at hx; rw [u64_add_toNat_noWrap (a := mData) (b := a) (by omega)] at hx; omega
        · cases List.mem_singleton.mp hg
          unfold inSpan at hx; unfold inFieldSpan at hIn
          dsimp only at hIn; unfold inSpan at hIn
          rw [u64_add_toNat_noWrap (a := mData) (b := a) (by omega)] at hx
          rw [u64_add_toNat_noWrap (a := mData) (b := off) (by omega)] at hIn
          omega
    have hmNW : ∀ a n : UInt64, a.toNat + n.toNat ≤ Market.size.toNat →
        (mData + a).toNat + n.toNat ≤ 2 ^ 64 := fun a n han => by
      rw [u64_add_toNat_noWrap (a := mData) (b := a) (by omega)]; omega
    refine ⟨fsa.trans_same hFr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change sb.readU32 (mData + 0) = MAGIC_MARKET
      rw [readU32_eq_of_memEqRange (hmNW 0 4 (by decide)) (hEq 0 4 (by decide) (by
        have : (0 : UInt64).toNat = 0 := rfl; have : (4 : UInt64).toNat = 4 := rfl; omega))]; exact hP.1
    · change sb.mem (mData + 4) = STATUS_ACTIVE
      rw [hEq 4 1 (by decide) (by
        have : (4 : UInt64).toNat = 4 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega)
        (mData + 4) (by unfold inSpan; have : (1 : UInt64).toNat = 1 := rfl; omega)]; exact hP.2.1
    · change sb.readU16 (mData + 6) = maxFrontBps
      rw [readU16_eq_of_memEqRange (hmNW 6 2 (by decide)) (hEq 6 2 (by decide) (by
        have : (6 : UInt64).toNat = 6 := rfl; have : (2 : UInt64).toNat = 2 := rfl; omega))]; exact hP.2.2.1
    · change readPubkey sb (mData + 16) = d
      rw [readPubkey_eq_of_memEqRange (hmNW 16 32 (by decide)) (hEq 16 32 (by decide) (by
        have : (16 : UInt64).toNat = 16 := rfl; have : (32 : UInt64).toNat = 32 := rfl; omega))]; exact hP.2.2.2.1
    · change sb.readU64 (mData + 176) = 0
      rw [readU64_eq_of_memEqRange (hmNW 176 8 (by decide)) (hEq 176 8 (by decide) (by
        have : (176 : UInt64).toNat = 176 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega))]; exact hP.2.2.2.2.1
    · change sb.readU64 (mData + 360) = 0
      rw [readU64_eq_of_memEqRange (hmNW 360 8 (by decide)) (hEq 360 8 (by decide) (by
        have : (360 : UInt64).toNat = 360 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega))]; exact hP.2.2.2.2.2
  step run into ⟨⟩, s6, hOA
  have ⟨f6, hMkt6⟩ := stepPreAdl (by decide) (by decide) (by decide) (by decide) (by decide)
    (StructMemWrites.pubkeyCopy (hNW32 Market.oracleAuthOff (by decide)) hOA) f5 hMkt5
  step run into ⟨⟩, s7, hMP
  have ⟨f7, hMkt7⟩ := stepPreAdl (by decide) (by decide) (by decide) (by decide) (by decide)
    (Market.read_after_set_markPrice _ _ _ _ vm hMP).2 f6 hMkt6
  have hS7Sp : s7.stackSp = s.stackSp := by
    have sp1 : s1.stackSp = s0.stackSp := by cases hMag; rfl
    have sp2 : s2.stackSp = s1.stackSp := by cases hSt; rfl
    have sp3 : s3.stackSp = s2.stackSp := by cases hFb; rfl
    have sp4 : s4.stackSp = s3.stackSp := by cases hId; rfl
    have sp5 : s5.stackSp = s4.stackSp := pubkeyCopy_stackSp hDexC
    have sp6 : s6.stackSp = s5.stackSp := pubkeyCopy_stackSp hOA
    have sp7 : s7.stackSp = s6.stackSp := by cases hMP; rfl
    exact sp7.trans (sp6.trans (sp5.trans (sp4.trans (sp3.trans (sp2.trans (sp1.trans hSp0))))))
  step run into clkSlot, sClk, hClk
  have hClk0 : getClockSlotWithErr Err.invalidAccountData s7 = .ok clkSlot sClk := by
    simpa only [Percolator.Core.Kernels.getClockSlot, getClockSlotWithErr, getClock, loadU64, u64_add_0] using hClk
  have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have ⟨_, _, _, _, _, hClkOut⟩ := getClockSlotWithErr_ok_spec
    (by rw [hS7Sp]; exact hSpLo) (by rw [hS7Sp]; omega) (by rw [hS7Sp]; exact hSpAlign) hClk0
  have fClk : MemStackOr s7 sClk (fun _ => False) := fun x hx =>
    hClkOut x fun hin => by
      apply hx; left
      unfold inSpan at hin
      have h40 : (40 : UInt64).toNat = 40 := rfl
      have hSub : (s7.stackSp - 40).toNat = s7.stackSp.toNat - 40 := by
        rw [u64_sub_toNat_noWrap (by rw [hS7Sp]; omega)]; rfl
      rw [hSub, hS7Sp] at hin
      omega
  have hMktClk : (Market.read sClk mData).magic = MAGIC_MARKET ∧ (Market.read sClk mData).status = STATUS_ACTIVE ∧
      (Market.read sClk mData).maxFrontBps = maxFrontBps ∧ (Market.read sClk mData).dex = d ∧
      (Market.read sClk mData).realizedPool = 0 ∧ (Market.read sClk mData).insFronted = 0 := by
    rw [Market.read_eq_of_memStackOr vm fClk (fun _ _ h => h.elim)]
    exact hMkt7
  have f7c := f7.trans_same (fClk.weaken fun _ h => h.elim)
  step run into ⟨⟩, s8, hLS
  have ⟨f8, hMkt8⟩ := stepPreAdl (by decide) (by decide) (by decide) (by decide) (by decide)
    (Market.read_after_set_lastOracleSlot _ _ _ _ vm hLS).2 f7c hMktClk
  step run into ⟨⟩, s9, hMS
  have ⟨f9, hMkt9⟩ := stepPreAdl (by decide) (by decide) (by decide) (by decide) (by decide)
    (Market.read_after_set_maxStaleness _ _ _ _ vm hMS).2 f8 hMkt8
  step run into ⟨⟩, s10, hIB
  have ⟨f10, hMkt10⟩ := stepPreAdl (by decide) (by decide) (by decide) (by decide) (by decide)
    (Market.read_after_set_imBps _ _ _ _ vm hIB).2 f9 hMkt9
  step run into ⟨⟩, s11, hMB
  have ⟨f11, hMkt11⟩ := stepPreAdl (by decide) (by decide) (by decide) (by decide) (by decide)
    (Market.read_after_set_mmBps _ _ _ _ vm hMB).2 f10 hMkt10
  step run into ⟨⟩, s12, hLB
  have ⟨f12, hMkt12⟩ := stepPreAdl (by decide) (by decide) (by decide) (by decide) (by decide)
    (Market.read_after_set_liqFeeBps _ _ _ _ vm hLB).2 f11 hMkt11
  step run into ⟨⟩, s13, hTB
  have ⟨f13, hMkt13⟩ := stepPreAdl (by decide) (by decide) (by decide) (by decide) (by decide)
    (Market.read_after_set_tradeFeeBps _ _ _ _ vm hTB).2 f12 hMkt12
  step run into ⟨⟩, s14, hMMB
  have ⟨f14, hMkt14⟩ := stepPreAdl (by decide) (by decide) (by decide) (by decide) (by decide)
    (Market.read_after_set_maxMoveBps _ _ _ _ vm hMMB).2 f13 hMkt13
  step run into ⟨⟩, s15, hMO
  have ⟨f15, hMkt15⟩ := stepPreAdl (by decide) (by decide) (by decide) (by decide) (by decide)
    (Market.read_after_set_maxOi _ _ _ _ vm hMO).2 f14 hMkt14
  step run into ⟨⟩, s16, hAL
  obtain ⟨rm16, wm16⟩ := Market.read_after_set_adlLong _ _ _ _ vm hAL
  have f16 := f15.trans_same (structMemWrites_within vm (by decide) wm16)
  step run into ⟨⟩, s17, hAS
  obtain ⟨rm17, wm17⟩ := Market.read_after_set_adlShort _ _ _ _ vm hAS
  have f17 := f16.trans_same (structMemWrites_within vm (by decide) wm17)
  have hCF17 : MktCreateFields d (Market.read s17 mData) := by
    rw [rm17, rm16]
    exact ⟨hMkt15.1, hMkt15.2.1, by rw [hMkt15.2.2.1]; exact hFront, hMkt15.2.2.2.1,
      rfl, rfl, hMkt15.2.2.2.2.1, hMkt15.2.2.2.2.2⟩
  step run into ⟨⟩, s18, hKL
  have ⟨f18, hCF18⟩ := wDisj (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Market.read_after_set_kLong _ _ _ _ vm hKL).2
  step run into ⟨⟩, s19, hKS
  have ⟨f19, hCF19⟩ := wDisj (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Market.read_after_set_kShort _ _ _ _ vm hKS).2
  step run into ⟨⟩, s20, hMinMm
  have ⟨f20, hCF20⟩ := wDisj (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Market.read_after_set_minMm _ _ _ _ vm hMinMm).2
  have hF20 : MemStackOr s s20 (inSpan mData Market.size) :=
    ((f17.trans_same f18).trans_same f19).trans_same f20
  have hCF20' : MktCreateFields d (Market.read s20 mData) := hCF20 (hCF19 (hCF18 hCF17))
  have stepTailOpt : ∀ sa, MemStackOr s sa (inSpan mData Market.size) →
      MktCreateFields d (Market.read sa mData) →
      (do
        Market.set_fundingCfg mData fundingCfg
        if ixLen >= 155 then Market.copy_insuranceAuth mData (ixPtr + 123)
        if ixLen >= 187 then Market.copy_bufferAuth mData (ixPtr + 155)) sa = .ok () t →
      MemStackOr s t (inSpan mData Market.size) ∧ MktCreateFields d (Market.read t mData) := by
    intro sa fsa hCFa hR
    step hR into ⟨⟩, sb, hFC
    have ⟨fb, hCFb⟩ := wDisj (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Market.read_after_set_fundingCfg _ _ _ _ vm hFC).2
    have hFSb := fsa.trans_same fb
    have hCFSb := hCFb hCFa
    have stepBuf : ∀ sc, MemStackOr s sc (inSpan mData Market.size) →
        MktCreateFields d (Market.read sc mData) →
        (if ixLen >= 187 then Market.copy_bufferAuth mData (ixPtr + 155) else pure ()) sc = .ok () t →
        MemStackOr s t (inSpan mData Market.size) ∧ MktCreateFields d (Market.read t mData) := by
      intro sc fsc hCFc hRb
      by_cases hb : ixLen >= 187
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)] at hRb
        have ⟨fd, hCFd⟩ := wDisj (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (StructMemWrites.pubkeyCopy (hNW32 Market.bufferAuthOff (by decide)) hRb)
        exact ⟨fsc.trans_same fd, hCFd hCFc⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hb), pure_ok_iff] at hRb
        rw [hRb.2]; exact ⟨fsc, hCFc⟩
    by_cases hi : ixLen >= 155
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hi)] at hR
      step hR into ⟨⟩, sc, hIA
      have ⟨fc, hCFc⟩ := wDisj (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (StructMemWrites.pubkeyCopy (hNW32 Market.insuranceAuthOff (by decide)) hIA)
      exact stepBuf sc (hFSb.trans_same fc) (hCFc hCFSb) hR
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hi)] at hR
      exact stepBuf sb hFSb hCFSb hR
  by_cases hrw : ixLen >= 113
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hrw)] at run
    step run into ⟨⟩, s21, hRew
    have ⟨f21, hCF21⟩ := wDisj (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (StructMemWrites.pubkeyCopy (hNW32 Market.rewardRecipientOff (by decide)) hRew)
    exact stepTailOpt s21 (hF20.trans_same f21) (hCF21 hCF20') run
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hrw)] at run
    exact stepTailOpt s20 hF20 hCF20' run

private theorem market_read_magic (s : SvmState) (ptr : UInt64) :
    (Market.read s ptr).magic = s.readU32 ptr := by
  unfold Market.read; simp only [Market.magicOff, u64_add_0]

private theorem createMarket_frame {c metas signers ix p t}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.CreateMarketAccs.Bundle c metas signers ix p,
      ∃ d oldM, c.accts b.dexKey = some d ∧ c.accts b.mktKey = some oldM ∧
        d.owner = p ∧ d.data.size = Dex.size.toNat ∧ (dexOf d).magic = MAGIC_DEX ∧
        oldM.owner = p ∧ oldM.data.size = Market.size.toNat ∧ (mktOf oldM).magic = 0 ∧
        metaIsWritable metas b.dexKey = true ∧ metaIsWritable metas b.mktKey = true ∧
        SpanValid b.dexData Dex.size ∧ SpanValid b.mktData Market.size ∧
        spansDisjoint b.dexData Dex.size b.mktData Market.size ∧
        MemStackOr b.tx.sPre t (fun x => inSpan b.dexData Dex.size x ∨ inSpan b.mktData Market.size x) ∧
        DexPresFields (Dex.read t b.dexData) (dexOf d) ∧
        MktCreateFields b.dexKey (Market.read t b.mktData) := by
  unfold handleCreateMarket at run
  step run into ⟨_, _, _, _, _, _⟩, _, unpack
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.CreateMarketAccs.unpack_sound bounds unpack
  let i : Fin 4 := 0; let j : Fin 4 := 1
  have ni := b.allNonDup i; have nj := b.allNonDup j
  peelGuardCM run
  step run into ⟨⟩, sWD, hWrtD
  have hsWD := PureM.eq_state (PureM.requireWritable _) hWrtD
  rw [hsWD] at hWrtD run
  have hWrtDC : metaIsWritable metas b.dexKey = true := (b.tx.lift_checkWritable ni hWrtD).1
  step run into ⟨⟩, _, chkD
  obtain ⟨rfl, d, hd, hDOwn, sd, hDMag, vd⟩ := b.tx.lift_checkOwnedMagic ni (by decide) chkD
  change c.accts b.dexKey = some d at hd
  step run into ⟨⟩, sChkM, chkM
  have ⟨hFrOwn, hWrtM, oldM, hm, hMOwn, sm, vm⟩ :
      sChkM = b.tx.sPre ∧ metaIsWritable metas b.mktKey = true ∧
        ∃ a, c.accts b.mktKey = some a ∧ a.owner = p ∧ a.data.size = Market.size.toNat ∧
          SpanValid b.mktData Market.size := by
    change (do
      AccountView.requireWritable (b.tx.slotPtr 1)
      checkOwned (b.tx.slotPtr 1) b.tx.progIdPtr Market.size
      checkUninitErr (b.tx.slotPtr 1)) b.tx.sPre = .ok () sChkM at chkM
    obtain ⟨w, chkM⟩ := bind_pureM_unit_ok (PureM.requireWritable _) chkM
    obtain ⟨o, chkM⟩ := bind_pureM_unit_ok (pureOwnedCM _ _ _) chkM
    obtain ⟨_, a, ha, ho, hs, hv⟩ := b.tx.lift_checkOwned nj (by decide) o
    exact ⟨pureUninitCM _ _ _ _ _ chkM, (b.tx.lift_checkWritable nj w).1, a, ha, ho, hs, hv⟩
  change c.accts b.mktKey = some oldM at hm
  have hOldMMag : (mktOf oldM).magic = 0 := by
    change (do
      AccountView.requireWritable (b.tx.slotPtr 1)
      checkOwned (b.tx.slotPtr 1) b.tx.progIdPtr Market.size
      checkUninitErr (b.tx.slotPtr 1)) b.tx.sPre = .ok () sChkM at chkM
    obtain ⟨_, chkM⟩ := bind_pureM_unit_ok (PureM.requireWritable _) chkM
    obtain ⟨_, chkM⟩ := bind_pureM_unit_ok (pureOwnedCM _ _ _) chkM
    unfold checkUninitErr checkMagic AccountView.readDataU32 at chkM
    step chkM into mag, sMag, hRdM
    have hSMag := ((loadU32_ok_iff ..).mp hRdM).2; subst sMag
    obtain ⟨hMag0, _⟩ := (require_ok_iff ..).mp chkM
    have hPreM := Market.readBytes_eq_read_pre b.tx nj (by
      unfold TxSlotBundle.acct; change Market.size.toNat ≤ (c.acctOrEmpty b.mktKey).data.size
      rw [acctOrEmpty_some_eq hm, sm]; exact Nat.le_refl _)
    unfold TxSlotBundle.acct at hPreM
    change Market.readBytes (c.acctOrEmpty b.mktKey).data = Market.read b.tx.sPre b.mktData at hPreM
    rw [acctOrEmpty_some_eq hm] at hPreM
    unfold mktOf; rw [hPreM]
    have hMagVal := ((loadU32_ok_iff ..).mp hRdM).1
    rw [u64_add_0] at hMagVal
    rw [market_read_magic]
    change b.tx.sPre.readU32 (b.tx.slotPtr 1 + ABI.accDataOffset) = 0
    rw [← hMagVal]; exact beq_iff_eq.mp hMag0
  rw [hFrOwn] at run
  step run into ⟨⟩, _, matchMint
  obtain ⟨_, rfl⟩ := (Dex.require_quoteMint_ok_iff ..).mp matchMint
  repeat (peelPureCM run using (PureM.loadU64 _ _))
  obtain ⟨_, f, cfg, run⟩ := Percolator.Verify.KernelSpecs.do_if_val_jp_ok run
  have hf : f = b.tx.sPre := by
    split at cfg
    · exact (loadU64_ok_iff ..).mp cfg |>.2
    · exact (pure_ok_iff ..).mp cfg |>.2
  subst f
  obtain ⟨maxFrontBps, bps, front, run⟩ := Percolator.Verify.KernelSpecs.do_if_val_jp_ok run
  have hbps : bps = b.tx.sPre := by
    split at front
    · exact (loadU16_ok_iff ..).mp front |>.2
    · exact (pure_ok_iff ..).mp front |>.2
  subst bps
  peelGuardCM run
  obtain ⟨hFront, run⟩ := bind_require_ok run
  have hFrontLe : maxFrontBps.toNat ≤ BPS_DEN.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hFront)
  obtain ⟨sFee, fees, run⟩ := splitWhenTwoCM run
  have feeState : sFee = b.tx.sPre := by
    split at fees
    · obtain ⟨_, fees⟩ := bind_require_ok fees
      exact (require_ok_iff ..).mp fees |>.2
    · exact (pure_ok_iff ..).mp fees |>.2
  subst sFee
  repeat (peelGuardCM run)
  peelPureCM run using (PureM.checkedAdd64 _ _)
  peelPureCM run using (PureM.checkedAdd64 _ _)
  repeat (peelGuardCM run)
  peelPureCM run using (pureFundingCM _)
  step run into _, mid, mul
  peelGuardCM run
  step run into rId, sId, gId
  have hsId := ((Dex.get_nextMarketId_ok_iff ..).mp gId).2; rw [hsId] at run
  obtain ⟨⟨_, _⟩, run⟩ := bind_checkedAdd64_ok run
  step run into ⟨⟩, u, setId
  have hSpPre : b.tx.sPre.stackSp = STACK_MEM_HI := rfl
  have ⟨_, _, hMidSp, hMulMem⟩ := Math.mulDiv64Ceil_ok_spec _ _ _ _ _ _ (by rw [hSpPre]; decide) mul
  have memMid : MemStackOr b.tx.sPre mid (fun _ => False) := fun x hx =>
    hMulMem x (by
      have h0 : ¬ x.toNat < STACK_MEM_HI.toNat := fun hn => hx (Or.inl hn)
      have hLt : (b.tx.sPre.stackSp - 8).toNat = STACK_MEM_HI.toNat - 8 := by rw [hSpPre]; decide
      right; exact UInt64.le_iff_toNat_le.mpr (by rw [hSpPre]; omega))
  have ds : Dex.size.toNat ≤ (b.tx.acct i).data.size := by
    unfold TxSlotBundle.acct; change Dex.size.toNat ≤ (c.acctOrEmpty b.dexKey).data.size
    rw [acctOrEmpty_some_eq hd, sd]; exact Nat.le_refl _
  have ms : Market.size.toNat ≤ (b.tx.acct j).data.size := by
    unfold TxSlotBundle.acct; change Market.size.toNat ≤ (c.acctOrEmpty b.mktKey).data.size
    rw [acctOrEmpty_some_eq hm, sm]; exact Nat.le_refl _
  have dp := Dex.readBytes_eq_read_pre b.tx ni ds
  unfold TxSlotBundle.acct at dp
  change Dex.readBytes (c.acctOrEmpty b.dexKey).data = Dex.read b.tx.sPre b.dexData at dp
  rw [acctOrEmpty_some_eq hd] at dp
  have disj := b.tx.lift_disj_data (by decide : i ≠ j) ni nj ds ms
  obtain ⟨rSet, wSet⟩ := Dex.read_after_set_nextMarketId _ _ _ _ vd setId
  have fId := (memMid.weaken fun _ h => h.elim).trans_same
    (structMemWrites_within vd (by decide) wSet)
  have hDexU : DexPresFields (Dex.read u b.dexData) (dexOf d) := by
    have hMidDex : Dex.read mid b.dexData = dexOf d :=
      (Dex.read_eq_of_memStackOr vd memMid (fun _ _ => id)).trans dp.symm
    change DexPresFields (Dex.read u (b.tx.dataPtr i.val)) (dexOf d)
    rw [rSet]
    change DexPresFields
      { Dex.read mid b.dexData with nextMarketId := (Dex.read mid b.dexData).nextMarketId + 1 }
      (dexOf d)
    rw [hMidDex]
    exact ⟨rfl, rfl, rfl, rfl, Iff.rfl⟩
  have hUSp : 41 ≤ u.stackSp.toNat ∧ u.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ u.stackSp.toNat % 8 = 0 := by
    have hSetSp : u.stackSp = mid.stackSp := by cases setId; rfl
    rw [hSetSp]
    rcases hMidSp with h | h <;> rw [h, hSpPre] <;> decide
  have hdKeyU : readPubkey u (AccountView.keyPtr (b.tx.slotPtr 0)) = b.dexKey := by
    have hk0 := b.tx.keyPtr_spanValid ni
    have hKDisj : spansDisjoint (b.tx.dataPtr i.val) Dex.size (AccountView.keyPtr (b.tx.slotPtr i.val)) 32 := by
      have hiI := b.tx.slot_info ni
      have hPD := u64_add_toNat_noWrap (a := b.tx.slotPtr i.val) (b := ABI.accDataOffset)
        (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)
      have hPK := u64_add_toNat_noWrap (a := b.tx.slotPtr i.val) (b := ABI.accKeyOffset)
        (by have : ABI.accKeyOffset.toNat = 8 := rfl; omega)
      have h8 : ABI.accKeyOffset.toNat = 8 := rfl
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have h88 : ABI.accDataOffset.toNat = 88 := rfl
      unfold spansDisjoint AccountView.keyPtr TxSlotBundle.dataPtr AccountView.dataPtr
      change (b.tx.slotPtr i.val + ABI.accDataOffset).toNat + Dex.size.toNat ≤
          (b.tx.slotPtr i.val + ABI.accKeyOffset).toNat ∨
        (b.tx.slotPtr i.val + ABI.accKeyOffset).toNat + (32 : UInt64).toNat ≤
          (b.tx.slotPtr i.val + ABI.accDataOffset).toNat
      rw [hPK, h8, h32, hPD, h88]
      right; omega
    change readPubkey u (AccountView.keyPtr (b.tx.slotPtr i.val)) = b.tx.key i
    rw [readPubkey_eq_of_memStackOr_span hk0 (spansDisjoint_symm hKDisj) fId]
    exact b.tx.lift_read_keyPtr ni
  have hkDisjM : spansDisjoint b.mktData Market.size (AccountView.keyPtr (b.tx.slotPtr 0)) 32 :=
    dataKeyDisjCM b.tx (by decide : i ≠ j) nj ni ms
  have ⟨fMkt, hMktC⟩ := createMarket_initMkt_tail vm (b.tx.keyPtr_spanValid ni) hkDisjM hdKeyU
    hFrontLe hUSp.1 hUSp.2.1 hUSp.2.2 run
  have hDexT : DexPresFields (Dex.read t b.dexData) (dexOf d) := by
    change DexPresFields (Dex.read t (b.tx.dataPtr i.val)) (dexOf d)
    rw [Dex.read_eq_of_memStackOr vd fMkt (fun _ hdx hmx =>
      not_inSpan_of_spansDisjoint (spansDisjoint_symm disj) hdx hmx)]
    exact hDexU
  exact ⟨b, d, oldM, hd, hm, hDOwn, sd, by rw [dex_magic_eq_u32]; exact hDMag,
    hMOwn, sm, hOldMMag, hWrtDC, hWrtM, vd, vm, disj,
    (fId.weaken fun _ hx => Or.inl hx).trans_same (fMkt.weaken fun _ hx => Or.inr hx),
    hDexT, hMktC⟩

theorem createMarket_pres (w : TypedWorld) : HandlerPres w .createMarket := by
  intro c metas signers ix hCpi sPost hB hInv _ _ hRun
  obtain ⟨hRun0, _⟩ := handler_of_cpiFree cpiFree_handleCreateMarket hRun
  obtain ⟨b, d, oldM, hd, hm, hDOwn, sd, hDMag, hMOwn, sm, hOldMMag, hDWrt, hMWrt,
    vd, vm, disj, hMem0, hDexF, hMktC⟩ := createMarket_frame hB hRun0
  have hdSzLe : Dex.size.toNat ≤ (b.tx.acct ⟨0, by decide⟩).data.size := by
    unfold TxSlotBundle.acct; rw [show b.tx.key ⟨0, by decide⟩ = b.dexKey from rfl,
      acctOrEmpty_some_eq hd, sd]; exact Nat.le_refl _
  have hmSzLe : Market.size.toNat ≤ (b.tx.acct ⟨1, by decide⟩).data.size := by
    unfold TxSlotBundle.acct; rw [show b.tx.key ⟨1, by decide⟩ = b.mktKey from rfl,
      acctOrEmpty_some_eq hm, sm]; exact Nat.le_refl _
  have hFrame : MemStackOr b.tx.sPre sPost (b.tx.inDirtyDataSlots [0, 1]) :=
    (hMem0 : MemStackOr b.tx.sPre { sPost with cpiHandler := defaultCpiHandler } _).weaken fun _ hx => by
      rcases hx with h1 | h2
      · exact inDirtyDataSlots_sub b.tx (b.allNonDup ⟨0, by decide⟩) (by decide) hdSzLe h1
      · exact inDirtyDataSlots_sub b.tx (b.allNonDup ⟨1, by decide⟩) (by decide) hmSzLe h2
  obtain ⟨dPost, hdPost, hDPostOwn, hDPostSz, _, hDRead⟩ := Dex.readBytes_commitTx b.tx rfl hFrame
    (b.allNonDup ⟨0, by decide⟩) hd (by rw [sd]; exact Nat.le_refl _) hDWrt
  obtain ⟨mPost, hmPost, hMPostOwn, hMPostSz, _, hMRead⟩ := Market.readBytes_commitTx b.tx rfl hFrame
    (b.allNonDup ⟨1, by decide⟩) hm (by rw [sm]; exact Nat.le_refl _) hMWrt
  rw [show b.tx.key ⟨0, by decide⟩ = b.dexKey from rfl] at hdPost
  rw [show b.tx.key ⟨1, by decide⟩ = b.mktKey from rfl] at hmPost
  have hDRead' : dexOf dPost = Dex.read { sPost with cpiHandler := defaultCpiHandler } b.dexData := hDRead
  have hMRead' : mktOf mPost = Market.read { sPost with cpiHandler := defaultCpiHandler } b.mktData := hMRead
  obtain ⟨dA, vA, hD, hDl, _, _, hV, hVi, _, _, _, _, _, _⟩ := id hInv
  have hMNeDex : b.mktKey ≠ w.dexKey := fun h => by
    rw [h, hD] at hm; cases hm; exact absurd hDl.2.1 (by rw [sm]; decide)
  have hMNeVault : b.mktKey ≠ w.vaultKey := fun h => by
    rw [h, hV] at hm; cases hm; exact absurd hVi.2.1 (by rw [sm]; decide)
  have hDNeVault : b.dexKey ≠ w.vaultKey := fun h => by
    rw [h, hV] at hd; cases hd; exact absurd hVi.2.1 (by rw [sd]; decide)
  have hDisjDirty := disj_of_inDirtyDataSlots b.tx (fun k => k = b.dexKey ∨ k = b.mktKey) fun i hi => by
    rcases List.mem_cons.mp hi with hi0 | hi1
    · left; have : i = ⟨0, by decide⟩ := Fin.ext hi0; subst this; rfl
    · right; have : i = ⟨1, by decide⟩ := Fin.ext (List.mem_singleton.mp hi1); subst this; rfl
  refine stepFacts_of_dirty_keys hB hInv (fun k => k = b.dexKey ∨ k = b.mktKey)
    (b.tx.inDirtyDataSlots [0, 1]) (fun x hx hNW => memStackOr_accMem hFrame x hx hNW) hDisjDirty
    ?_ (fun h => h.elim hDNeVault.symm hMNeVault.symm) ?_ ?_ ?_ ?_
  · intro dA0 hD0 hDl0 hVk0 hBk0
    by_cases hEq : b.dexKey = w.dexKey
    · rw [hEq] at hd hdPost
      rw [hd] at hD0; cases hD0
      refine ⟨dPost, hdPost, ⟨hDPostOwn.trans hDOwn, hDPostSz.trans sd, ?_⟩, ?_, ?_, ?_, ?_⟩
      · rw [hDRead']; exact hDexF.1.trans hDMag
      · rw [hDRead', hDexF.2.2.1]; exact hVk0
      · rw [hDRead']; exact hDexF.2.2.2.2.mpr hBk0
      · rw [hDRead']; exact hDexF.2.1
      · rw [hDRead']; exact hDexF.2.2.2.1
    · obtain ⟨dA', hD', hDO, hDD, _⟩ := untouched_some_eq (DirtyKeys := fun k => k = b.dexKey ∨ k = b.mktKey) hB
        (fun x hx hNW => memStackOr_accMem hFrame x hx hNW) hDisjDirty hD0
        (fun h => by rcases h with h1 | h1; exact hEq h1.symm; exact hMNeDex h1.symm)
      have hDexEq : dexOf dA' = dexOf dA0 := by unfold dexOf; rw [hDD]
      exact ⟨dA', hD', isDexAcct_of_eq hDO hDD hDl0, by rw [hDexEq, hVk0],
        by rw [hDexEq]; exact hBk0, by rw [hDexEq], by rw [hDexEq]⟩
  · intro k a' hk hka' hMl _
    rcases hk with rfl | rfl
    · rw [hdPost] at hka'; cases hka'
      exact absurd hMl (not_isMktAcct_of_size_ne (by rw [hDPostSz, sd]; decide))
    · rw [hmPost] at hka'; cases hka'
      rw [hMRead']
      refine ⟨UInt64.le_iff_toNat_le.mpr (by rw [hMktC.2.2.2.2.1]; exact Nat.le_refl _),
        UInt64.le_iff_toNat_le.mpr (by rw [hMktC.2.2.2.2.2.1]; exact Nat.le_refl _),
        hMktC.2.2.1, Or.inr hMktC.2.2.2.2.2.2.2,
        fun _ => hMktC.2.2.2.2.2.2.2, fun hs => by rw [hMktC.2.1] at hs; exact absurd hs (by decide)⟩
  · intro k a' hk hka' hPl _
    rcases hk with rfl | rfl
    · rw [hdPost] at hka'; cases hka'
      exact absurd hPl (not_isPflAcct_of_size_ne (by rw [hDPostSz, sd]; decide))
    · rw [hmPost] at hka'; cases hka'
      exact absurd hPl (not_isPflAcct_of_size_ne (by rw [hMPostSz, sm]; decide))
  · intro k a hk hka hMl _
    rcases hk with rfl | rfl
    · rw [hd] at hka; cases hka
      exact absurd hMl (not_isMktAcct_of_size_ne (by rw [sd]; decide))
    · rw [hm] at hka; cases hka
      exact absurd (hMl.2.2.symm.trans hOldMMag) (by decide)
  · intro k a hk hka hRl
    rcases hk with rfl | rfl
    · rw [hd] at hka; cases hka; exact absurd hRl (not_isRetiredAcct_of_dex hDMag)
    · rw [hm] at hka; cases hka
      have hM0 : byteArrayReadU32 oldM.data 0 = 0 := by rw [← mkt_magic_eq_u32]; exact hOldMMag
      exact absurd (hRl.2.2.symm.trans hM0) (by decide)

end CreateMarketSec

/-! ## 7. Op 0 `initDex_pres` (With `systemTransfer`/`systemAllocateSigned`/`systemAssignSigned`/`tokenInitializeAccount3` CPIs) -/

section InitDexSec

private theorem pureM_unpack_initDex (i : Ptr) : PureM (Lifecycle.InitDexAccs.unpack i) := by
  unfold Lifecycle.InitDexAccs.unpack LeanSVM.Verify.unpack6
  exact PureM.bind (PureM.parseStrict6 i _) fun _ => PureM.pure _

private theorem pureM_coreTokenProg (a : AccountView) :
    PureM (Percolator.Core.Kernels.checkTokenProg a) := by
  unfold Percolator.Core.Kernels.checkTokenProg
  exact PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.require _ _) fun _ =>
    PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.require _ _) fun _ =>
    PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.require _ _) fun _ =>
    PureM.bind (PureM.loadU64 _ _) fun _ => PureM.require _ _

private theorem pureM_coreSysProg (a : AccountView) :
    PureM (Percolator.Core.Kernels.checkSysProg a) := by
  unfold Percolator.Core.Kernels.checkSysProg
  exact PureM.bind (pureZeroKeyCM _) fun _ => PureM.require _ _

private theorem core_checkTokenProg_ok {tokProg : AccountView} {s s' : SvmState}
    (h : Percolator.Core.Kernels.checkTokenProg tokProg s = .ok () s') :
    accKey s tokProg = splTokenProgId ∧ s' = s := by
  unfold Percolator.Core.Kernels.checkTokenProg at h
  unfold accKey readPubkey splTokenProgId
  simp only [bind_ok_iff, loadU64_ok_iff, require_ok_iff, beq_iff_eq] at h
  have e0 : SPL_TOK_W0 = CPI.TOKEN_PROG_W0 := rfl
  have e1 : SPL_TOK_W1 = CPI.TOKEN_PROG_W1 := rfl
  have e2 : SPL_TOK_W2 = CPI.TOKEN_PROG_W2 := rfl
  have e3 : SPL_TOK_W3 = CPI.TOKEN_PROG_W3 := rfl
  rcases h with ⟨w0, s1, ⟨hw0, hs1⟩, _, s2, ⟨h0, hs2⟩, w1, s3, ⟨hw1, hs3⟩, _, s4, ⟨h1, hs4⟩,
                 w2, s5, ⟨hw2, hs5⟩, _, s6, ⟨h2, hs6⟩, w3, s7, ⟨hw3, hs7⟩, h3, hs'⟩
  subst hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs'
  rw [u64_add_0] at hw0
  rw [← hw0, ← hw1, ← hw2, ← hw3, h0, h1, h2, h3, e0, e1, e2, e3]
  exact ⟨rfl, rfl⟩

private theorem core_checkSysProg_ok {sysProg : AccountView} {s s' : SvmState}
    (h : Percolator.Core.Kernels.checkSysProg sysProg s = .ok () s') :
    accKey s sysProg = systemProgId ∧ s' = s := by
  have hZiff : ∀ (p : Ptr) (r : Bool) (sa sb : SvmState),
      Percolator.Core.Kernels.pubkeyIsZero p sa = .ok r sb ↔
        r = decide (readPubkey sa p = Pubkey.zero) ∧ sb = sa := by
    intro p r sa sb
    unfold Percolator.Core.Kernels.pubkeyIsZero
    simp only [bind_ok_iff, loadU64_ok_iff, pure_ok_iff]
    have hBool : ∀ st : SvmState,
        ((st.readU64 (p + 0) ||| st.readU64 (p + 8) ||| st.readU64 (p + 16) ||| st.readU64 (p + 24)) == 0) =
        decide (readPubkey st p = Pubkey.zero) := by
      intro st; have hMem := memIsZero32_iff_readPubkey st p
      unfold memIsZero32 memReadU64 at hMem; rw [u64_add_0]
      cases hb : ((st.readU64 p ||| st.readU64 (p + 8) ||| st.readU64 (p + 16) ||| st.readU64 (p + 24)) == 0)
      · symm; exact decide_eq_false fun hEq => by
          have := hMem.mpr hEq
          change ((st.readU64 p ||| st.readU64 (p + 8) ||| st.readU64 (p + 16) ||| st.readU64 (p + 24)) == 0) = true at this
          rw [hb] at this; cases this
      · symm; exact decide_eq_true (hMem.mp hb)
    constructor
    · rintro ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩
      exact ⟨hBool sb, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, (hBool sb).symm, rfl⟩
  unfold Percolator.Core.Kernels.checkSysProg at h
  unfold accKey systemProgId
  rw [bind_ok_iff] at h
  rcases h with ⟨b, s1, hZ, hReq⟩
  obtain ⟨rfl, rfl⟩ := (hZiff _ _ _ _).mp hZ
  obtain ⟨hT, hs'⟩ := (require_ok_iff ..).mp hReq
  exact ⟨of_decide_eq_true hT, hs'⟩

private theorem readPubkey_eq_of_mem_eq {sa sb : SvmState} (h : sa.mem = sb.mem) (p : Ptr) :
    readPubkey sa p = readPubkey sb p := by
  unfold readPubkey SvmState.readU64 SvmState.readU32
  rw [h]

private theorem readPubkey_eq_of_disj_W {s1 s2 : SvmState} {pk : Ptr} {W : UInt64 → Prop}
    (hv : SpanValid pk 32) (hMem : MemStackOr s1 s2 W) (hD : ∀ x, inSpan pk 32 x → ¬ W x) :
    readPubkey s2 pk = readPubkey s1 pk :=
  (readPubkey_eq_of_memEqRange (by have := hv.2; have : (32 : UInt64).toNat = 32 := rfl; omega)
    (hMem.accMemUnchanged hv hD)).symm

private theorem readU64_eq_of_disj_W {s1 s2 : SvmState} {p : Ptr} {W : UInt64 → Prop}
    (hv : SpanValid p 8) (hMem : MemStackOr s1 s2 W) (hD : ∀ x, inSpan p 8 x → ¬ W x) :
    s2.readU64 p = s1.readU64 p :=
  (readU64_eq_of_memEqRange (by have := hv.2; have : (8 : UInt64).toNat = 8 := rfl; omega)
    (hMem.accMemUnchanged hv hD)).symm

private theorem bundle_nonDup_disj_slots {c m sg ix p k} (b : TxSlotBundle c m sg ix p k)
    {i j : Fin k} (hne : i ≠ j) (ni : b.nonDup i = true) (nj : b.nonDup j = true) :
    (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat ≤
        (b.slotPtr j.val).toNat ∨
      (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat ≤
        (b.slotPtr i.val).toNat :=
  serializeTx_nonDup_disj_slots c m sg ix p b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (Nat.lt_of_lt_of_le j.isLt b.hLen)
    (Fin.val_ne_of_ne hne) (b.hNonDup i ni) (b.hNonDup j nj)

local macro "peelPureID " h:ident " using " pf:term : tactic =>
  `(tactic| (rw [bind_ok_iff] at $h:ident;
             obtain ⟨_, _, hTmpID, $h:ident⟩ := $h:ident;
             rw [PureM.eq_state $pf hTmpID] at $h:ident))

local macro "peelReqID " h:ident : tactic =>
  `(tactic| (rw [bind_ok_iff] at $h:ident;
             obtain ⟨_, _, hTmpReqID, $h:ident⟩ := $h:ident;
             rw [((require_ok_iff ..).mp hTmpReqID).2] at $h:ident))

private theorem disj_of_inDirtySlots {c metas signers ix p k}
    (b : TxSlotBundle c metas signers ix p k) (DirtyKeys : Pubkey → Prop)
    {dirty : List Nat} (hKey : ∀ i : Fin k, i.val ∈ dirty → DirtyKeys (b.key i)) :
    ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ¬ DirtyKeys (metas[j]'hj).key →
      ∀ x : UInt64, inSlotHeaderOrData (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
        (c.acctOrEmpty (metas[j]'hj).key).data.size x → ¬ b.inDirtySlots dirty x :=
  fun j hj hnd hCl =>
    disj_of_memStackOr_slots b (dirty := dirty)
      (fun _ ⟨i, hi, hndI, hIn⟩ => ⟨i, hi, hndI, hIn⟩)
      j hj hnd (fun i heq hi => hCl (heq ▸ hKey i hi))

private theorem initDex_genesis_frame {base mint vault : Ptr} {bump decimals freeze : UInt8}
    {s t : SvmState} (hv : SpanValid base Dex.size)
    (hm : SpanValid mint 32) (hvault : SpanValid vault 32)
    (dm : spansDisjoint base Dex.size mint 32) (dv : spansDisjoint base Dex.size vault 32)
    (run : (do
      zeroWordsRun base (Dex.size >>> 3)
      Dex.set_magic base MAGIC_DEX
      Dex.set_vaultBump base bump
      Dex.set_decimals base decimals
      Dex.set_allowFreeze base freeze
      Dex.copy_quoteMint base mint
      Dex.copy_vaultPda base vault
      Dex.set_nextMarketId base 1) s = .ok () t) :
    MemStackOr s t (inSpan base Dex.size) := by
  step run into ⟨⟩, s0, hZero
  obtain ⟨w0, _, _, _, _, _, _, _, _⟩ := zeroInit_all_zero_fields _ _ hv (by decide) hZero
  have f0 : MemStackOr s s0 (inSpan base Dex.size) :=
    MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
      cases List.mem_singleton.mp hg; unfold inFieldSpan at hx; rw [u64_add_0] at hx; exact hx) w0
  step run into ⟨⟩, s1, h1
  have f1 := f0.trans_same (structMemWrites_within hv (by decide) (Dex.read_after_set_magic _ _ _ _ hv h1).2)
  step run into ⟨⟩, s2, h2
  have f2 := f1.trans_same (structMemWrites_within hv (by decide) (Dex.read_after_set_vaultBump _ _ _ _ hv h2).2)
  step run into ⟨⟩, s3, h3
  have f3 := f2.trans_same (structMemWrites_within hv (by decide) (Dex.read_after_set_decimals _ _ _ _ hv h3).2)
  step run into ⟨⟩, s4, h4
  have f4 := f3.trans_same (structMemWrites_within hv (by decide) (Dex.read_after_set_allowFreeze _ _ _ _ hv h4).2)
  step run into ⟨⟩, s5, h5
  have f5 := f4.trans_same (structMemWrites_within hv (by decide)
    (Dex.read_after_copy_quoteMint _ _ _ _ hv (spansDisjoint_sub_left hv (by decide) dm) (Nat.le_of_lt hm.2) h5).2)
  step run into ⟨⟩, s6, h6
  have f6 := f5.trans_same (structMemWrites_within hv (by decide)
    (Dex.read_after_copy_vaultPda _ _ _ _ hv (spansDisjoint_sub_left hv (by decide) dv) (Nat.le_of_lt hvault.2) h6).2)
  exact f6.trans_same (structMemWrites_within hv (by decide) (Dex.read_after_set_nextMarketId _ _ _ _ hv run).2)

theorem initDex_pres (w : TypedWorld) : HandlerPres w .initDex := by
  intro c metas signers ix hCpi sPost hB hInv hPol _ hRun
  let s0 := serializeTxWithCpi c metas signers ix w.progId hCpi
  change handleInitDex ACC_MEM_LO s0 = .ok () sPost at hRun
  have hs0Def : { s0 with cpiHandler := defaultCpiHandler } = serializeTx c metas signers ix w.progId := by
    have hr := (serializeTx_resets_runtime c metas signers ix w.progId).2.2.1
    change { serializeTxWithCpi c metas signers ix w.progId hCpi with cpiHandler := defaultCpiHandler } =
      serializeTx c metas signers ix w.progId
    unfold serializeTxWithCpi
    cases hs : serializeTx c metas signers ix w.progId
    rw [hs] at hr; dsimp only at hr; subst hr; rfl
  unfold handleInitDex at hRun
  step hRun into ⟨_, _, _, _, _, _, _, _⟩, sUnp, hUnp
  have hsUnp := PureM.eq_state (pureM_unpack_initDex _) hUnp
  have hUnp0 := cpiFree_unpack_initDex ACC_MEM_LO defaultCpiHandler s0 sUnp _ hUnp
  rw [hsUnp, hs0Def] at hUnp0
  obtain ⟨_, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.InitDexAccs.unpack_sound hB hUnp0
  rw [hsUnp] at hRun
  have hs0PreMem : s0.mem = b.tx.sPre.mem := serializeTxWithCpi_mem c metas signers ix w.progId hCpi
  have hs0Cpi : s0.cpiHandler = hCpi := rfl
  have hs0Sp : s0.stackSp = STACK_MEM_HI := rfl
  have hs0Slot : s0.slot = b.tx.sPre.slot := rfl
  have hs0Caller : s0.callerProgramId = b.tx.sPre.callerProgramId := rfl
  have nd := b.allNonDup
  let d : Fin 6 := 0; let a : Fin 6 := 1; let m : Fin 6 := 2
  let v : Fin 6 := 3; let tk : Fin 6 := 4; let sy : Fin 6 := 5
  peelReqID hRun
  peelPureID hRun using (PureM.requireSigner _)
  step hRun into ⟨⟩, sWV, hWV
  have hsWV := PureM.eq_state (PureM.requireWritable _) hWV
  rw [hsWV] at hWV hRun
  have hWVPre := cpiFree_requireWritable _ defaultCpiHandler s0 s0 () hWV
  rw [hs0Def] at hWVPre
  have hWrtV : metaIsWritable metas b.vaultPdaKey = true := (b.tx.lift_checkWritable (nd v) hWVPre).1
  peelPureID hRun using (PureM.isSigner _)
  peelReqID hRun
  step hRun into ⟨⟩, sFD, hFD
  have hpFD : PureM (AccountView.requireWritable (b.tx.slotPtr 0) >>= fun _ =>
      checkOwned (b.tx.slotPtr 0) b.tx.progIdPtr Dex.size >>= fun _ =>
      checkUninitErr (b.tx.slotPtr 0)) :=
    PureM.bind (PureM.requireWritable _) fun _ =>
      PureM.bind (pureOwnedCM _ _ _) fun _ => pureUninitCM _ _
  have hsFD := PureM.eq_state hpFD hFD
  rw [hsFD] at hFD hRun
  have hFDPre := cpiFree_checkFresh _ _ _ defaultCpiHandler s0 s0 () hFD
  rw [hs0Def] at hFDPre
  obtain ⟨wD, hFDPre⟩ := bind_pureM_unit_ok (PureM.requireWritable _) hFDPre
  have hWrtD : metaIsWritable metas b.dexKey = true := (b.tx.lift_checkWritable (nd d) wD).1
  obtain ⟨oD, hFDPre⟩ := bind_pureM_unit_ok (pureOwnedCM _ _ _) hFDPre
  obtain ⟨_, oldD, hd, hDOwn, sd, vd⟩ := b.tx.lift_checkOwned (nd d) (by decide) oD
  change c.accts b.dexKey = some oldD at hd
  have hOldDMag : byteArrayReadU32 oldD.data 0 = 0 := by
    unfold checkUninitErr checkMagic AccountView.readDataU32 at hFDPre
    step hFDPre into mag, sMag, hRdD
    rw [((loadU32_ok_iff ..).mp hRdD).2] at hFDPre
    obtain ⟨hMag0, _⟩ := (require_ok_iff ..).mp hFDPre
    have hPreD := Dex.readBytes_eq_read_pre b.tx (nd d) (by
      unfold TxSlotBundle.acct; change Dex.size.toNat ≤ (c.acctOrEmpty b.dexKey).data.size
      rw [acctOrEmpty_some_eq hd, sd]; exact Nat.le_refl _)
    unfold TxSlotBundle.acct at hPreD
    change Dex.readBytes (c.acctOrEmpty b.dexKey).data = Dex.read b.tx.sPre b.dexData at hPreD
    rw [acctOrEmpty_some_eq hd] at hPreD
    have hDM := congrArg Dex.magic hPreD
    have hMagDex : (Dex.read b.tx.sPre b.dexData).magic = b.tx.sPre.readU32 b.dexData := by
      unfold Dex.read; simp only [Dex.magicOff, u64_add_0]
    rw [← dex_magic_eq_u32]; unfold dexOf; rw [hDM, hMagDex]
    have hVal := ((loadU32_ok_iff ..).mp hRdD).1
    rw [u64_add_0] at hVal
    change mag = b.tx.sPre.readU32 (b.tx.slotPtr 0 + ABI.accDataOffset) at hVal
    change b.tx.sPre.readU32 (b.tx.slotPtr 0 + ABI.accDataOffset) = 0
    rw [← hVal]; exact beq_iff_eq.mp hMag0
  step hRun into ⟨⟩, sCT, hCT
  have hsCT := PureM.eq_state (pureM_coreTokenProg _) hCT
  rw [hsCT] at hCT hRun
  have hTokId0 : accKey b.tx.sPre (b.tx.slotPtr 4) = splTokenProgId := by
    change readPubkey b.tx.sPre (AccountView.keyPtr (b.tx.slotPtr 4)) = splTokenProgId
    rw [← readPubkey_eq_of_mem_eq hs0PreMem]
    exact (core_checkTokenProg_ok hCT).1
  have hTokKey : b.tx.key tk = splTokenProgId := by
    have hK := b.tx.lift_read_keyPtr (nd tk)
    change readPubkey b.tx.sPre (AccountView.keyPtr (b.tx.slotPtr 4)) = b.tx.key tk at hK
    rw [← hK]; exact hTokId0
  step hRun into ⟨⟩, sCS, hCS
  have hsCS := PureM.eq_state (pureM_coreSysProg _) hCS
  rw [hsCS] at hCS hRun
  have hSysId0 : accKey b.tx.sPre (b.tx.slotPtr 5) = systemProgId := by
    change readPubkey b.tx.sPre (AccountView.keyPtr (b.tx.slotPtr 5)) = systemProgId
    rw [← readPubkey_eq_of_mem_eq hs0PreMem]
    exact (core_checkSysProg_ok hCS).1
  have hSysIdS0 : accKey s0 (b.tx.slotPtr 5) = systemProgId := (core_checkSysProg_ok hCS).1
  have hSysKey : b.tx.key sy = systemProgId := by
    have hK := b.tx.lift_read_keyPtr (nd sy)
    change readPubkey b.tx.sPre (AccountView.keyPtr (b.tx.slotPtr 5)) = b.tx.key sy at hK
    rw [← hK]; exact hSysId0
  peelPureID hRun using (PureM.loadU8 _ _)
  peelPureID hRun using (PureM.loadU8 _ _)
  peelPureID hRun using (PureM.loadU8 _ _)
  peelPureID hRun using (PureM.loadU64 _ _)
  peelReqID hRun
  peelPureID hRun using (PureM.requireKeyEq _ _ _)
  peelPureID hRun using (PureM.dataLen _)
  peelReqID hRun
  peelPureID hRun using (PureM.loadU8 _ _)
  peelReqID hRun
  peelPureID hRun using (PureM.loadU8 _ _)
  peelReqID hRun
  obtain ⟨sFrz, hFrz, hRun⟩ := Percolator.Verify.KernelSpecs.do_if_jp_ok hRun
  have hsFrz : sFrz = s0 := by
    split at hFrz
    · exact ((require_ok_iff ..).mp hFrz).2
    · exact ((pure_ok_iff ..).mp hFrz).2
  rw [hsFrz] at hRun
  peelPureID hRun using (PureM.lamports _)
  obtain ⟨s1, hTr, hRun⟩ := Percolator.Verify.KernelSpecs.do_if_jp_ok hRun
  have hSysI := b.tx.slot_info (nd sy)
  have hAdmI := b.tx.slot_info (nd a)
  have hVaultI := b.tx.slot_info (nd v)
  have hMintI := b.tx.slot_info (nd m)
  have hTokI := b.tx.slot_info (nd tk)
  have hDexI := b.tx.slot_info (nd d)
  have hd0 : d.val = 0 := rfl; have ha1 : a.val = 1 := rfl; have hm2 : m.val = 2 := rfl
  have hv3 : v.val = 3 := rfl; have htk4 : tk.val = 4 := rfl; have hsy5 : sy.val = 5 := rfl
  rw [hsy5] at hSysI; rw [ha1] at hAdmI; rw [hv3] at hVaultI
  rw [hm2] at hMintI; rw [htk4] at hTokI; rw [hd0] at hDexI
  have hMax10240 : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hKeyOff : ABI.accKeyOffset.toNat = 8 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have h200 : (200 : UInt64).toNat = 200 := rfl
  have h224 : (224 : UInt64).toNat = 224 := rfl
  have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStkHiEq : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have hDisjAdmV : spansDisjoint (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8
      (b.tx.slotPtr 3 + ABI.accLamportsOffset) 8 := by
    have hD13 := bundle_nonDup_disj_slots b.tx (by decide : a ≠ v) (nd a) (nd v)
    rw [ha1, hv3] at hD13
    have hP1 := u64_add_toNat_noWrap (a := b.tx.slotPtr 1) (b := ABI.accLamportsOffset) (by omega)
    have hP3 := u64_add_toNat_noWrap (a := b.tx.slotPtr 3) (b := ABI.accLamportsOffset) (by omega)
    unfold spansDisjoint; rw [hP1, hP3, h72, h8]
    rcases hD13 with hL | hR
    · left; omega
    · right; omega
  have hS1Prop : MemStackOr b.tx.sPre s1 (fun x =>
        inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
        inSpan (b.tx.slotPtr 3 + ABI.accLamportsOffset) 8 x) ∧
      s1.cpiHandler = hCpi ∧ s1.slot = b.tx.sPre.slot ∧ s1.callerProgramId = b.tx.sPre.callerProgramId ∧
      (s1.stackSp = STACK_MEM_HI ∨ s1.stackSp = STACK_MEM_HI - 200) := by
    split at hTr
    · obtain ⟨hSp1, hH1, hCal1, hSl1, _, _, _, _, _, _, _, hMem1⟩ :=
        systemTransfer_ok hPol hs0Cpi (by rw [hs0Sp]; decide) (by rw [hs0Sp]; exact Nat.le_refl _)
          hSysI.1 (by omega) hSysIdS0 hAdmI.1 (by omega) hVaultI.1 (by omega) hDisjAdmV hTr
      have hMem1' : MemStackOr b.tx.sPre s1 (fun x =>
          inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
          inSpan (b.tx.slotPtr 3 + ABI.accLamportsOffset) 8 x) := fun x hx =>
        (hMem1 x hx).trans (congrFun hs0PreMem x)
      exact ⟨hMem1', hH1.trans hs0Cpi, hSl1.trans hs0Slot, hCal1.trans hs0Caller, Or.inr (by rw [hSp1, hs0Sp])⟩
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hTr
      exact ⟨fun x _ => congrFun hs0PreMem x, hs0Cpi, hs0Slot, hs0Caller, Or.inl hs0Sp⟩
  obtain ⟨hMem1, hH1, hSl1, hCal1, hSp1⟩ := hS1Prop
  have hSp1Lo : 201 ≤ s1.stackSp.toNat := by
    rcases hSp1 with h | h <;> rw [h] <;> decide
  have hSp1Hi : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rcases hSp1 with h | h <;> rw [h] <;> decide
  have hSp1Ge : STACK_MEM_HI.toNat - 200 ≤ s1.stackSp.toNat := by
    rcases hSp1 with h | h <;> rw [h, hStkHiEq] <;> decide
  have hSysId1 : accKey s1 (b.tx.slotPtr 5) = systemProgId := by
    have hK5 : accKey s1 (b.tx.slotPtr 5) = accKey b.tx.sPre (b.tx.slotPtr 5) := by
      have hk5 := b.tx.keyPtr_spanValid (nd sy)
      rw [hsy5] at hk5
      have hD51 : ∀ x, inSpan (AccountView.keyPtr (b.tx.slotPtr 5)) 32 x →
          ¬ (inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
            inSpan (b.tx.slotPtr 3 + ABI.accLamportsOffset) 8 x) := by
        intro x hx hBad
        have hPK5 := u64_add_toNat_noWrap (a := b.tx.slotPtr 5) (b := ABI.accKeyOffset) (by omega)
        unfold inSpan AccountView.keyPtr at hx
        rw [hPK5, h32] at hx
        have hP1 := u64_add_toNat_noWrap (a := b.tx.slotPtr 1) (b := ABI.accLamportsOffset) (by omega)
        have hP3 := u64_add_toNat_noWrap (a := b.tx.slotPtr 3) (b := ABI.accLamportsOffset) (by omega)
        rcases hBad with h1 | h3
        · unfold inSpan at h1
          have hD5 := bundle_nonDup_disj_slots b.tx (by decide : sy ≠ a) (nd sy) (nd a)
          rw [hsy5, ha1] at hD5
          rw [hP1, h72, h8] at h1
          rcases hD5 with hd1 | hd2 <;> omega
        · unfold inSpan at h3
          have hD5 := bundle_nonDup_disj_slots b.tx (by decide : sy ≠ v) (nd sy) (nd v)
          rw [hsy5, hv3] at hD5
          rw [hP3, h72, h8] at h3
          rcases hD5 with hd1 | hd2 <;> omega
      exact readPubkey_eq_of_disj_W hk5 hMem1 hD51
    rw [hK5]; exact hSysId0
  have hDexKI := b.tx.keyPtr_spanValid (nd d)
  rw [hd0] at hDexKI
  have hDexKP0 := u64_add_toNat_noWrap (a := b.tx.slotPtr 0) (b := ABI.accKeyOffset) (by omega)
  have hTokKP4 := u64_add_toNat_noWrap (a := b.tx.slotPtr 4) (b := ABI.accKeyOffset) (by omega)
  have hVaultKP3 := u64_add_toNat_noWrap (a := b.tx.slotPtr 3) (b := ABI.accKeyOffset) (by omega)
  step hRun into ⟨⟩, s2, hAlloc
  obtain ⟨hSp2, hSl2, hH2, hCal2, _, hDL1, _, _, _, _, _, hMem2⟩ :=
    systemAllocateSigned_memStackOr hPol hH1 hSp1Lo hSp1Hi
      hSysI.1 (by omega) hSysId1 hVaultI.1 (by omega)
      (by unfold AccountView.keyPtr; rw [hDexKP0, hKeyOff]; omega)
      (by unfold AccountView.keyPtr; rw [hDexKP0, hKeyOff]; omega) hAlloc
  have hVaultPreSz0 : (b.tx.acct v).data.size = 0 := by
    have hV80NW : (b.tx.slotPtr 3 + ABI.accDataLenOffset).toNat + 8 < 2 ^ 64 := by
      rw [u64_add_toNat_noWrap (by omega), h80]; omega
    have hV80SV : SpanValid (b.tx.slotPtr 3 + ABI.accDataLenOffset) 8 :=
      ⟨by rw [u64_add_toNat_noWrap (by omega)]; omega, by rw [h8]; exact hV80NW⟩
    have hD80 : ∀ x, inSpan (b.tx.slotPtr 3 + ABI.accDataLenOffset) 8 x →
        ¬ (inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
          inSpan (b.tx.slotPtr 3 + ABI.accLamportsOffset) 8 x) := by
      intro x hx hBad
      have hP380 := u64_add_toNat_noWrap (a := b.tx.slotPtr 3) (b := ABI.accDataLenOffset) (by omega)
      have hP1 := u64_add_toNat_noWrap (a := b.tx.slotPtr 1) (b := ABI.accLamportsOffset) (by omega)
      have hP3 := u64_add_toNat_noWrap (a := b.tx.slotPtr 3) (b := ABI.accLamportsOffset) (by omega)
      unfold inSpan at hx; rw [hP380, h80, h8] at hx
      rcases hBad with h1 | h3
      · unfold inSpan at h1
        have hD13 := bundle_nonDup_disj_slots b.tx (by decide : a ≠ v) (nd a) (nd v)
        rw [ha1, hv3] at hD13
        rw [hP1, h72, h8] at h1
        rcases hD13 with hd1 | hd2 <;> omega
      · unfold inSpan at h3
        rw [hP3, h72, h8] at h3; omega
    have hDLPre := readU64_eq_of_disj_W hV80SV hMem1 hD80
    have hVal0 : UInt64.ofNat (b.tx.acct v).data.size = 0 := by
      rw [← (b.tx.slot_info (nd v)).2.2.2.2.2.2.1, hv3, ← hDLPre]; exact hDL1
    have hSzLt : (b.tx.acct v).data.size < 2 ^ 64 := by omega
    have := congrArg UInt64.toNat hVal0
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt] at this
    exact this
  have hSubAlloc : ∀ x, (inSpan (b.tx.slotPtr 3 + ABI.accDataLenOffset) 8 x ∨
      inSpanNat (AccountView.dataPtr (b.tx.slotPtr 3)) (165 : UInt64).toNat x) →
      b.tx.inDirtySlots [3] x := by
    intro x hx
    refine ⟨v, by rw [hv3]; simp, nd v, ?_⟩
    change inSpanNat (b.tx.slotPtr v.val) (88 + (b.tx.acct v).data.size + ABI.maxPermittedDataIncrease.toNat) x
    rw [hv3]; unfold inSpanNat
    have hP80 := u64_add_toNat_noWrap (a := b.tx.slotPtr 3) (b := ABI.accDataLenOffset) (by omega)
    have hPD := u64_add_toNat_noWrap (a := b.tx.slotPtr 3) (b := ABI.accDataOffset) (by omega)
    rcases hx with hDL | hD
    · unfold inSpan at hDL; rw [hP80, h80, h8] at hDL; omega
    · unfold inSpanNat AccountView.dataPtr at hD; rw [hPD, h88, h165] at hD; omega
  have hMem2Dirty : MemStackOr b.tx.sPre s2 (fun x =>
      inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨ b.tx.inDirtySlots [3] x) :=
    (hMem1.trans (hMem2.weaken hSubAlloc)).weaken fun x hx => by
      rcases hx with (h1 | h3) | hD
      · exact Or.inl h1
      · refine Or.inr ⟨v, by rw [hv3]; simp, nd v, ?_⟩
        change inSpanNat (b.tx.slotPtr v.val) (88 + (b.tx.acct v).data.size + ABI.maxPermittedDataIncrease.toNat) x
        rw [hv3]; unfold inSpanNat; unfold inSpan at h3
        have hP72 := u64_add_toNat_noWrap (a := b.tx.slotPtr 3) (b := ABI.accLamportsOffset) (by omega)
        rw [hP72, h72, h8] at h3; omega
      · exact Or.inr hD
  have hPre2Slots : MemStackOr b.tx.sPre s2 (b.tx.inDirtySlots [1, 3]) :=
    hMem2Dirty.weaken fun x hx => by
      rcases hx with h1 | ⟨i0, hi0, hndi0, hIn0⟩
      · refine ⟨a, by rw [ha1]; simp, nd a, ?_⟩
        change inSpanNat (b.tx.slotPtr a.val) (88 + (b.tx.acct a).data.size + ABI.maxPermittedDataIncrease.toNat) x
        rw [ha1]; unfold inSpanNat; unfold inSpan at h1
        have hP72 := u64_add_toNat_noWrap (a := b.tx.slotPtr 1) (b := ABI.accLamportsOffset) (by omega)
        rw [hP72, h72, h8] at h1; omega
      · exact ⟨i0, List.mem_cons_of_mem _ hi0, hndi0, hIn0⟩
  have hSp2Lo : 225 ≤ s2.stackSp.toNat := by
    rw [hSp2, u64_sub_toNat_noWrap (by omega), h200]; omega
  have hSp2Hi : s2.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hSp2, u64_sub_toNat_noWrap (by omega), h200]; omega
  have hSp2Ge : STACK_MEM_HI.toNat - 400 ≤ s2.stackSp.toNat := by
    rw [hSp2, u64_sub_toNat_noWrap (by omega), h200]; omega
  step hRun into ⟨⟩, s3, hAssign
  have ⟨hSp3, _, hH3, _, _, _, hMem3, _⟩ :=
    b.tx.systemAssignSigned_bundle_frame hPol (nd sy) (nd v) hSysKey hPre2Slots (by rw [hsy5]; decide)
      (hH2.trans hH1) hSp2Lo hSp2Hi
      (by unfold AccountView.keyPtr; rw [hTokKP4, hKeyOff]; omega)
      (by unfold AccountView.keyPtr; rw [hTokKP4, hKeyOff]; omega)
      (by unfold AccountView.keyPtr; rw [hDexKP0, hKeyOff]; omega)
      (by unfold AccountView.keyPtr; rw [hDexKP0, hKeyOff]; omega) hAssign
  have hMem3Dirty : MemStackOr b.tx.sPre s3 (fun x =>
      inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨ b.tx.inDirtySlots [3] x) :=
    (hMem2Dirty.trans hMem3).weaken fun x hx =>
      hx.elim (fun h => h.elim Or.inl Or.inr) Or.inr
  have hPre3Slots : MemStackOr b.tx.sPre s3 (b.tx.inDirtySlots [3, 1]) :=
    hMem3Dirty.weaken fun x hx => by
      rcases hx with h1 | ⟨i0, hi0, hndi0, hIn0⟩
      · refine ⟨a, by rw [ha1]; simp, nd a, ?_⟩
        change inSpanNat (b.tx.slotPtr a.val) (88 + (b.tx.acct a).data.size + ABI.maxPermittedDataIncrease.toNat) x
        rw [ha1]; unfold inSpanNat; unfold inSpan at h1
        have hP72 := u64_add_toNat_noWrap (a := b.tx.slotPtr 1) (b := ABI.accLamportsOffset) (by omega)
        rw [hP72, h72, h8] at h1; omega
      · exact ⟨i0, by rw [List.mem_singleton.mp hi0]; simp, hndi0, hIn0⟩
  have hSp3Lo : 224 ≤ s3.stackSp.toNat := by
    rw [hSp3, u64_sub_toNat_noWrap (by omega), h224]; omega
  have hSp3Hi : s3.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hSp3, u64_sub_toNat_noWrap (by omega), h224]; omega
  step hRun into ⟨⟩, s4, hInit3
  have ⟨_, _, _, _, _, hDL4, _, _, _, _, _, _, hMem4, _⟩ :=
    b.tx.tokenInitializeAccount3_bundle_frame hPol (nd tk) (nd v) (nd m) hTokKey hPre3Slots
      (by rw [htk4]; decide) (by rw [hm2]; decide) (hH3.trans (hH2.trans hH1)) hSp3Lo hSp3Hi
      (by unfold AccountView.keyPtr; rw [hVaultKP3, hKeyOff]; omega)
      (by unfold AccountView.keyPtr; rw [hVaultKP3, hKeyOff]; omega) hInit3
  have hMem4Dirty : MemStackOr b.tx.sPre s4 (fun x =>
      inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨ b.tx.inDirtySlots [3] x) :=
    (hMem3Dirty.trans hMem4).weaken fun x hx =>
      hx.elim (fun h => h.elim Or.inl Or.inr) Or.inr
  have ds : Dex.size.toNat ≤ (b.tx.acct d).data.size := by
    unfold TxSlotBundle.acct; change Dex.size.toNat ≤ (c.acctOrEmpty b.dexKey).data.size
    rw [acctOrEmpty_some_eq hd, sd]; exact Nat.le_refl _
  have hDisjD2 : spansDisjoint b.dexData Dex.size (AccountView.keyPtr (b.tx.slotPtr 2)) 32 := by
    have hD := bundle_nonDup_disj_slots b.tx (by decide : d ≠ m) (nd d) (nd m)
    rw [hd0, hm2] at hD
    have hPD := u64_add_toNat_noWrap (a := b.tx.slotPtr 0) (b := ABI.accDataOffset) (by omega)
    have hPK := u64_add_toNat_noWrap (a := b.tx.slotPtr 2) (b := ABI.accKeyOffset) (by omega)
    change spansDisjoint (b.tx.dataPtr 0) Dex.size (AccountView.keyPtr (b.tx.slotPtr 2)) 32
    unfold spansDisjoint AccountView.keyPtr TxSlotBundle.dataPtr AccountView.dataPtr
    rw [hPK, hKeyOff, h32, hPD, h88]
    rcases hD with hL | hR
    · left; omega
    · right; omega
  have hDisjD3 : spansDisjoint b.dexData Dex.size (AccountView.keyPtr (b.tx.slotPtr 3)) 32 := by
    have hD := bundle_nonDup_disj_slots b.tx (by decide : d ≠ v) (nd d) (nd v)
    rw [hd0, hv3] at hD
    have hPD := u64_add_toNat_noWrap (a := b.tx.slotPtr 0) (b := ABI.accDataOffset) (by omega)
    have hPK := u64_add_toNat_noWrap (a := b.tx.slotPtr 3) (b := ABI.accKeyOffset) (by omega)
    change spansDisjoint (b.tx.dataPtr 0) Dex.size (AccountView.keyPtr (b.tx.slotPtr 3)) 32
    unfold spansDisjoint AccountView.keyPtr TxSlotBundle.dataPtr AccountView.dataPtr
    rw [hPK, hKeyOff, h32, hPD, h88]
    rcases hD with hL | hR
    · left; omega
    · right; omega
  have hMintKI := b.tx.keyPtr_spanValid (nd m); rw [hm2] at hMintKI
  have hVaultKI := b.tx.keyPtr_spanValid (nd v); rw [hv3] at hVaultKI
  have hMemTail := initDex_genesis_frame vd hMintKI hVaultKI hDisjD2 hDisjD3 hRun
  let W : UInt64 → Prop := fun x =>
    inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
    inSpan b.dexData Dex.size x ∨
    b.tx.inDirtySlots [3] x
  have hFrame : MemStackOr b.tx.sPre sPost W :=
    (hMem4Dirty.trans hMemTail).weaken fun x hx => by
      rcases hx with (h1 | h3) | hx
      · exact Or.inl h1
      · exact Or.inr (Or.inr h3)
      · exact Or.inr (Or.inl hx)
  have hDLPostV : sPost.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) = 165 := by
    have hV80NW : (b.tx.slotPtr 3 + ABI.accDataLenOffset).toNat + 8 < 2 ^ 64 := by
      rw [u64_add_toNat_noWrap (by omega), h80]; omega
    have hV80SV : SpanValid (b.tx.slotPtr 3 + ABI.accDataLenOffset) 8 :=
      ⟨by rw [u64_add_toNat_noWrap (by omega)]; omega, by rw [h8]; exact hV80NW⟩
    have hDisjTailV80 : ∀ x, inSpan (b.tx.slotPtr 3 + ABI.accDataLenOffset) 8 x → ¬ inSpan b.dexData Dex.size x := by
      intro x hx hDx
      have hD := bundle_nonDup_disj_slots b.tx (by decide : d ≠ v) (nd d) (nd v)
      rw [hd0, hv3] at hD
      have hP380 := u64_add_toNat_noWrap (a := b.tx.slotPtr 3) (b := ABI.accDataLenOffset) (by omega)
      have hPD0 := u64_add_toNat_noWrap (a := b.tx.slotPtr 0) (b := ABI.accDataOffset) (by omega)
      unfold inSpan at hx hDx
      change (b.tx.slotPtr 0 + ABI.accDataOffset).toNat ≤ x.toNat ∧
        x.toNat < (b.tx.slotPtr 0 + ABI.accDataOffset).toNat + Dex.size.toNat at hDx
      rw [hP380, h80, h8] at hx
      rw [hPD0, h88] at hDx
      rcases hD with hL | hR <;> omega
    rw [readU64_eq_of_disj_W hV80SV hMemTail hDisjTailV80]
    exact hDL4
  have hDLPostD : sPost.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = UInt64.ofNat Dex.size.toNat := by
    have hD80NW : (b.tx.slotPtr 0 + ABI.accDataLenOffset).toNat + 8 < 2 ^ 64 := by
      rw [u64_add_toNat_noWrap (by omega), h80]; omega
    have hD80SV : SpanValid (b.tx.slotPtr 0 + ABI.accDataLenOffset) 8 :=
      ⟨by rw [u64_add_toNat_noWrap (by omega)]; omega, by rw [h8]; exact hD80NW⟩
    have hDisjD80 : ∀ x, inSpan (b.tx.slotPtr 0 + ABI.accDataLenOffset) 8 x → ¬ W x := by
      intro x hx hW
      have hP080 := u64_add_toNat_noWrap (a := b.tx.slotPtr 0) (b := ABI.accDataLenOffset) (by omega)
      unfold inSpan at hx; rw [hP080, h80, h8] at hx
      rcases hW with h1 | hDex | ⟨i0, hi0, hndi0, hIn0⟩
      · have hP1 := u64_add_toNat_noWrap (a := b.tx.slotPtr 1) (b := ABI.accLamportsOffset) (by omega)
        unfold inSpan at h1; rw [hP1, h72, h8] at h1
        have hD := bundle_nonDup_disj_slots b.tx (by decide : d ≠ a) (nd d) (nd a)
        rw [hd0, ha1] at hD
        rcases hD with hL | hR <;> omega
      · have hPD0 := u64_add_toNat_noWrap (a := b.tx.slotPtr 0) (b := ABI.accDataOffset) (by omega)
        unfold inSpan at hDex
        change (b.tx.slotPtr 0 + ABI.accDataOffset).toNat ≤ x.toNat ∧
          x.toNat < (b.tx.slotPtr 0 + ABI.accDataOffset).toNat + Dex.size.toNat at hDex
        rw [hPD0, h88] at hDex; omega
      · change inSpanNat (b.tx.slotPtr i0.val) (88 + (b.tx.acct i0).data.size + ABI.maxPermittedDataIncrease.toNat) x at hIn0
        unfold inSpanNat at hIn0
        have hi3 := List.mem_singleton.mp hi0
        have hne : d ≠ i0 := fun h => by rw [← h, hd0] at hi3; exact absurd hi3 (by decide)
        have hD := bundle_nonDup_disj_slots b.tx hne (nd d) hndi0
        rw [hd0] at hD
        rcases hD with hL | hR <;> omega
    rw [readU64_eq_of_disj_W hD80SV hFrame hDisjD80]
    have hPreLen := (b.tx.slot_info (nd d)).2.2.2.2.2.2.1
    rw [hd0] at hPreLen
    change b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = UInt64.ofNat (b.tx.acct d).data.size at hPreLen
    rw [hPreLen]
    unfold TxSlotBundle.acct; change UInt64.ofNat (c.acctOrEmpty b.dexKey).data.size = _
    rw [acctOrEmpty_some_eq hd, sd]
  have hdPost := commitTx_writable_at_slot c metas signers sPost hWrtD
    (Nat.lt_of_lt_of_le d.isLt b.tx.hLen) rfl (b.tx.hNonDup d (nd d))
  have hvPost := commitTx_writable_at_slot c metas signers sPost hWrtV
    (Nat.lt_of_lt_of_le v.isLt b.tx.hLen) rfl (b.tx.hNonDup v (nd v))
  let dPost := readChainAcctFromSlot sPost b.dexKey (accPtr ACC_MEM_LO (txAccSpecs c metas signers) d.val)
    (c.acctOrEmpty b.dexKey).executable
  let vPost := readChainAcctFromSlot sPost b.vaultPdaKey (accPtr ACC_MEM_LO (txAccSpecs c metas signers) v.val)
    (c.acctOrEmpty b.vaultPdaKey).executable
  have hdPost' : (commitTx c metas signers sPost).accts b.dexKey = some dPost := hdPost
  have hvPost' : (commitTx c metas signers sPost).accts b.vaultPdaKey = some vPost := hvPost
  have hdPostSz : dPost.data.size = Dex.size.toNat := by
    change (readByteArray sPost (AccountView.dataPtr (b.tx.slotPtr 0))
      (sPost.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset)).toNat).size = Dex.size.toNat
    rw [readByteArray_size, hDLPostD]; decide
  have hvPostSz : vPost.data.size = 165 := by
    change (readByteArray sPost (AccountView.dataPtr (b.tx.slotPtr 3))
      (sPost.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset)).toNat).size = 165
    rw [readByteArray_size, hDLPostV]; rfl
  let DirtyKeys : Pubkey → Prop := fun k => k = b.dexKey ∨ k = b.vaultPdaKey
  have hDisjDirty : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ¬ DirtyKeys (metas[j]'hj).key →
      ∀ x : UInt64, inSlotHeaderOrData (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
        (c.acctOrEmpty (metas[j]'hj).key).data.size x → ¬ W x := fun j hj hnd hCl x hx hW => by
    rcases hW with h1 | hDex | hDirty
    · exact absurd h1 (lamports_disj_inSlotHeaderOrData b.tx (nd a) j hj hnd x hx)
    · have hD0 : b.tx.inDirtyDataSlots [0] x :=
        inDirtyDataSlots_sub b.tx (nd d) (by rw [hd0]; simp) ds hDex
      exact absurd hD0 (disj_of_inDirtyDataSlots b.tx DirtyKeys (fun i hi => by
        left; have : i = d := Fin.ext (List.mem_singleton.mp hi); subst this; rfl) j hj hnd hCl x hx)
    · exact absurd hDirty (disj_of_inDirtySlots b.tx DirtyKeys (fun i hi => by
        right; have : i = v := Fin.ext (List.mem_singleton.mp hi); subst this; rfl) j hj hnd hCl x hx)
  obtain ⟨dA, vA, hD, hDl, _, _, hV, hVi, _, _, _, _, _, _⟩ := id hInv
  have hDNeDex : b.dexKey ≠ w.dexKey := fun h => by
    rw [h, hD] at hd; cases hd
    have := hDl.2.2; rw [dex_magic_eq_u32, hOldDMag] at this; exact absurd this (by decide)
  have hVNeDex : b.vaultPdaKey ≠ w.dexKey := fun h => by
    have hSzEq : (b.tx.acct v).data.size = dA.data.size := by
      unfold TxSlotBundle.acct; rw [show b.tx.key v = b.vaultPdaKey from rfl, h, acctOrEmpty_some_eq hD]
    rw [hVaultPreSz0, hDl.2.1] at hSzEq; exact absurd hSzEq (by decide)
  have hDNeVault : b.dexKey ≠ w.vaultKey := fun h => by
    rw [h, hV] at hd; cases hd
    exact absurd hVi.2.1 (by rw [sd]; decide)
  have hVNeVault : b.vaultPdaKey ≠ w.vaultKey := fun h => by
    have hSzEq : (b.tx.acct v).data.size = vA.data.size := by
      unfold TxSlotBundle.acct; rw [show b.tx.key v = b.vaultPdaKey from rfl, h, acctOrEmpty_some_eq hV]
    rw [hVaultPreSz0, hVi.2.1] at hSzEq; exact absurd hSzEq (by decide)
  refine stepFacts_of_dirty_keys hB hInv DirtyKeys W (fun x hx hNW => memStackOr_accMem hFrame x hx hNW)
    hDisjDirty ?_ (fun h => h.elim hDNeVault.symm hVNeVault.symm) ?_ ?_ ?_ ?_
  · intro dA0 hD0 hDl0 hVk0 hBk0
    obtain ⟨dA', hD', hDO, hDD, _⟩ := untouched_some_eq (DirtyKeys := DirtyKeys) hB
      (fun x hx hNW => memStackOr_accMem hFrame x hx hNW) hDisjDirty hD0
      (fun h => h.elim hDNeDex.symm hVNeDex.symm)
    have hDexEq : dexOf dA' = dexOf dA0 := by unfold dexOf; rw [hDD]
    exact ⟨dA', hD', isDexAcct_of_eq hDO hDD hDl0, by rw [hDexEq, hVk0],
      by rw [hDexEq]; exact hBk0, by rw [hDexEq], by rw [hDexEq]⟩
  · intro k a' hk hka' hMl _
    rcases hk with rfl | rfl
    · rw [hdPost'] at hka'; cases hka'
      exact absurd hMl (not_isMktAcct_of_size_ne (by rw [hdPostSz]; decide))
    · rw [hvPost'] at hka'; cases hka'
      exact absurd hMl (not_isMktAcct_of_size_ne (by rw [hvPostSz]; decide))
  · intro k a' hk hka' hPl _
    rcases hk with rfl | rfl
    · rw [hdPost'] at hka'; cases hka'
      exact absurd hPl (not_isPflAcct_of_size_ne (by rw [hdPostSz]; decide))
    · rw [hvPost'] at hka'; cases hka'
      exact absurd hPl (not_isPflAcct_of_size_ne (by rw [hvPostSz]; decide))
  · intro k a0 hk hka hMl _
    rcases hk with rfl | rfl
    · rw [hd] at hka; cases hka
      exact absurd hMl (not_isMktAcct_of_size_ne (by rw [sd]; decide))
    · have hSz0 : a0.data.size = 0 := by
        have hOr : (b.tx.acct v).data.size = a0.data.size := by
          unfold TxSlotBundle.acct; rw [show b.tx.key v = b.vaultPdaKey from rfl, acctOrEmpty_some_eq hka]
        rw [← hOr]; exact hVaultPreSz0
      exact absurd hMl (not_isMktAcct_of_sz0 hSz0)
  · intro k a0 hk hka hRl
    rcases hk with rfl | rfl
    · rw [hd] at hka; cases hka
      exact absurd hRl (not_isRetiredAcct_of_magic0 hOldDMag)
    · have hSz0 : a0.data.size = 0 := by
        have hOr : (b.tx.acct v).data.size = a0.data.size := by
          unfold TxSlotBundle.acct; rw [show b.tx.key v = b.vaultPdaKey from rfl, acctOrEmpty_some_eq hka]
        rw [← hOr]; exact hVaultPreSz0
      exact absurd hRl (not_isRetiredAcct_of_sz0 hSz0)

end InitDexSec

/-! ## 8. Master `SimpleOpsPres` Wire & Kernel-Purity Axiom Verification -/

/-- All 8 `Percolator.Core.SimpleOps` handlers preserve `TypedWorld.Inv`, `TypedWorld.Frozen`,
    and the ledger inequality `S + V' ≤ S' + V` (with zero SPL outflow) unconditionally over
    compiled `Percolator.Core.dispatch` (`CpiPolicyAgave` + `AgaveTxBounds`). -/
theorem simpleOpsPres (w : TypedWorld) : SimpleOpsPres w where
  initDex := initDex_pres w
  createMarket := createMarket_pres w
  updateOracle := updateOracle_pres w
  initPortfolio := initPortfolio_pres w
  startWindDown := startWindDown_pres w
  resolveMarket := resolveMarket_pres w
  closeAccount := closeAccount_pres w
  setPortfolioMatcher := setPortfolioMatcher_pres w

#print axioms simpleOpsPres
#print axioms initDex_pres
#print axioms createMarket_pres
#print axioms updateOracle_pres
#print axioms initPortfolio_pres
#print axioms startWindDown_pres
#print axioms resolveMarket_pres
#print axioms closeAccount_pres
#print axioms setPortfolioMatcher_pres

end Percolator.Verify.TypedSimpleWire

