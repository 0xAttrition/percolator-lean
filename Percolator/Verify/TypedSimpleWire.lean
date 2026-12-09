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
import LeanSVM.Verify.FrameAuto
import LeanSVM.Verify.PeelFrameAuto
import Percolator.Verify.TypedVaultWire

namespace Percolator.Verify.TypedSimpleWire

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math
open Percolator Percolator.TypedAccounts Percolator.Core.SimpleOps
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedSimpleSpecs
open Percolator.Verify.TypedVaultWire (DirtyOK stepFacts_core dirtyOK_market_upd dirtyOK_market)
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.FrameAuto

/-! ## 1. `CpiHandlerFree` Bridge & Shared `AccountDb` Preservation Helpers -/

/-- Primitive state steps commute with replacing the CPI handler. -/
local macro "cpi_prim" : term => `(fun _ _ _ _ h => by
  cases h
  rfl)

private theorem cpiFree_pure {α : Type} (a : α) : CpiHandlerFree (Pure.pure a : SolanaM α) := cpi_prim
private theorem cpiFree_fail {α : Type} (e : UInt64) : CpiHandlerFree (SolanaM.fail (α := α) e) :=
  fun _ _ _ _ h => by cases h
private theorem cpiFree_rawLoadU8 (p : Ptr) : CpiHandlerFree (rawLoadU8 p) := cpi_prim
private theorem cpiFree_rawLoadU16 (p : Ptr) : CpiHandlerFree (rawLoadU16 p) := cpi_prim
private theorem cpiFree_rawLoadU32 (p : Ptr) : CpiHandlerFree (rawLoadU32 p) := cpi_prim
private theorem cpiFree_rawLoadU64 (p : Ptr) : CpiHandlerFree (rawLoadU64 p) := cpi_prim
private theorem cpiFree_rawStoreU8 (p : Ptr) (v : UInt8) : CpiHandlerFree (rawStoreU8 p v) := cpi_prim
private theorem cpiFree_rawStoreU16 (p : Ptr) (v : UInt16) : CpiHandlerFree (rawStoreU16 p v) := cpi_prim
private theorem cpiFree_rawStoreU32 (p : Ptr) (v : UInt32) : CpiHandlerFree (rawStoreU32 p v) := cpi_prim
private theorem cpiFree_rawStoreU64 (p : Ptr) (v : UInt64) : CpiHandlerFree (rawStoreU64 p v) := cpi_prim
private theorem cpiFree_stackAlloc (n : UInt64) : CpiHandlerFree (stackAlloc n) := cpi_prim

private theorem cpiFree_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : CpiHandlerFree m) (hf : ∀ a, CpiHandlerFree (f a)) : CpiHandlerFree (m >>= f) := by
  intro h2 s s' b h
  obtain ⟨a, s1, h1, h2'⟩ := (bind_ok_iff m f b s s').mp h
  exact (bind_ok_iff m f b _ _).mpr ⟨a, { s1 with cpiHandler := h2 }, hm h2 s s1 a h1, hf a h2 s1 s' b h2'⟩

private theorem cpiFree_ite {α : Type} (p : Prop) [Decidable p] {a b : SolanaM α}
    (ha : CpiHandlerFree a) (hb : CpiHandlerFree b) : CpiHandlerFree (if p then a else b) := by
  split <;> assumption

private theorem cpiFree_dite {α : Type} (p : Prop) [Decidable p] {a : p → SolanaM α} {b : ¬ p → SolanaM α}
    (ha : ∀ h, CpiHandlerFree (a h)) (hb : ∀ h, CpiHandlerFree (b h)) :
    CpiHandlerFree (if h : p then a h else b h) := by
  split
  · exact ha _
  · exact hb _

private theorem cpiFree_cond {α : Type} (c : Bool) {t e : SolanaM α}
    (ht : CpiHandlerFree t) (he : CpiHandlerFree e) : CpiHandlerFree (if c then t else e) := by
  cases c <;> assumption

private theorem writeU64_with_cpi (s : SvmState) (p v : UInt64) (h2 : VerifyCpiHandler) :
    ({ s with cpiHandler := h2 }).writeU64 p v = { s.writeU64 p v with cpiHandler := h2 } := by
  cases s
  rfl

private theorem cpiFree_sysGetClock (outPtr : UInt64) : CpiHandlerFree (sysGetClock outPtr) := by
  intro h2 s s' rc h
  unfold sysGetClock at h ⊢
  by_cases h0 : outPtr == 0
  · simp only [h0, ↓reduceIte] at h ⊢
    cases h
    rfl
  · by_cases h1 : decide (outPtr.toNat ≥ ACC_MEM_LO.toNat) || outPtr.toNat % 8 != 0
    · simp [h0, h1] at h
    · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases h
      simp only [writeU64_with_cpi]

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
  refine cpiFree_bind (cpiFree_ite _ (cpiFree_pure _) (cpiFree_fail _)) fun _ =>
    cpiFree_cond _ (cpiFree_pure _) (cpiFree_ite _ (cpiFree_pure _)
      (cpiFree_bind (cpiFree_stackAlloc 8) fun outBuf => cpiFree_bind ?_ fun _ => cpiFree_rawLoadU64 outBuf))
  conv =>
    arg 1
    whnf
  refine bool_rec_split (α := SolanaM Unit) (Q := CpiHandlerFree) _ _ _ _ ?_ ?_ <;> intro _
  · exact cpiFree_bind (cpiFree_ite _ (cpiFree_pure _) (cpiFree_fail _)) fun _ => cpiFree_rawStoreU64 _ _
  · exact cpiFree_rawStoreU64 _ _

private theorem cpiFree_require (c : Bool) (e : UInt64) : CpiHandlerFree (SolanaM.require c e) :=
  cpiFree_ite _ (cpiFree_pure _) (cpiFree_fail _)

private theorem cpiFree_skipAccounts (rem : UInt64) (cursor : Ptr) :
    CpiHandlerFree (Input.skipAccounts cursor rem) := by
  suffices aux : ∀ (n : Nat) (r : UInt64) (c : Ptr), r.toNat = n → CpiHandlerFree (Input.skipAccounts c r) from
    aux rem.toNat rem cursor rfl
  intro n
  induction n with
  | zero =>
    intro r c hr
    rw [Input.skipAccounts, dite_eq_left (UInt64.toNat_inj.mp hr : r = 0)]
    exact cpiFree_pure _
  | succ k ih =>
    intro r c hr
    rw [Input.skipAccounts, dite_eq_right fun h => by simp [h] at hr]
    refine cpiFree_bind (cpiFree_bind (cpiFree_rawLoadU8 _) fun _ =>
      cpiFree_ite _ (cpiFree_bind (cpiFree_rawLoadU64 _) fun _ => cpiFree_pure _) (cpiFree_pure _))
      fun nxt => ih (r - 1) nxt ?_
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp [hr]))]
    simp [hr]

private theorem cpiFree_zeroWords (base offset nWords : UInt64) :
    CpiHandlerFree (CPI.zeroWords base offset nWords) := by
  suffices aux : ∀ (n : Nat) (nw o : UInt64), nw.toNat = n →
      CpiHandlerFree (CPI.zeroWords base o nw) from
    aux nWords.toNat nWords offset rfl
  intro n
  induction n with
  | zero =>
    intro nw o hnw
    rw [CPI.zeroWords, dite_eq_left (by simp [(UInt64.toNat_inj.mp hnw : nw = 0)])]
    exact cpiFree_pure _
  | succ k ih =>
    intro nw o hnw
    rw [CPI.zeroWords, dite_eq_right fun h => by simp_all]
    refine cpiFree_bind (cpiFree_rawStoreU64 _ _) fun _ => ih (nw - 1) (o + 8) ?_
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp [hnw]))]
    simp [hnw]

private theorem cpiFree_zeroWordsLoop (nWords : UInt64) (base off : Ptr) :
    CpiHandlerFree (Percolator.Core.Kernels.zeroWordsLoop base off nWords) :=
  Percolator.Core.Kernels.Specs.zeroWordsLoop_eq base nWords.toNat off nWords rfl ▸
    cpiFree_zeroWords base off nWords

private theorem cpiFree_checkAllLegsFlatLoop (pflData idx : UInt64) :
    CpiHandlerFree (Percolator.Core.Kernels.checkAllLegsFlatLoop pflData idx) := by
  suffices aux : ∀ (n : Nat) (i : UInt64), (MAX_LEGS - i).toNat = n →
      CpiHandlerFree (Percolator.Core.Kernels.checkAllLegsFlatLoop pflData i) from
    aux (MAX_LEGS - idx).toNat idx rfl
  have hmax : MAX_LEGS.toNat = 8 := rfl
  intro n
  induction n with
  | zero =>
    intro i hn
    rw [Percolator.Core.Kernels.checkAllLegsFlatLoop]
    split
    · exact cpiFree_pure _
    · rename_i hlt
      simp only [UInt64.le_iff_toNat_le, Nat.not_le, hmax] at hlt
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))] at hn
      omega
  | succ k ih =>
    intro i hn
    rw [Percolator.Core.Kernels.checkAllLegsFlatLoop]
    split
    · exact cpiFree_pure _
    · rename_i hlt
      refine cpiFree_bind (cpiFree_rawLoadU8 _) fun _ => cpiFree_bind (cpiFree_rawLoadU8 _) fun _ =>
        cpiFree_bind (cpiFree_require _ _) fun _ => ih (i + 1) ?_
      simp only [UInt64.le_iff_toNat_le, Nat.not_le, hmax] at hlt
      have hadd : (i + 1).toNat = i.toNat + 1 := by
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))] at hn
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]
      omega

open Lean Meta Elab Tactic in
/-- Prove `CpiHandlerFree` by structural recursion over binds and branches, unfolding wrappers. -/
local elab "prove_cpi_free" : tactic => do
  let rules := #[(``Bind.bind, ``cpiFree_bind), (``ite, ``cpiFree_ite), (``dite, ``cpiFree_dite),
    (``cond, ``cpiFree_cond), (``Pure.pure, ``cpiFree_pure), (``SolanaM.pure, ``cpiFree_pure),
    (``SolanaM.fail, ``cpiFree_fail), (``rawLoadU8, ``cpiFree_rawLoadU8),
    (``rawLoadU16, ``cpiFree_rawLoadU16), (``rawLoadU32, ``cpiFree_rawLoadU32),
    (``rawLoadU64, ``cpiFree_rawLoadU64), (``rawStoreU8, ``cpiFree_rawStoreU8),
    (``rawStoreU16, ``cpiFree_rawStoreU16), (``rawStoreU32, ``cpiFree_rawStoreU32),
    (``rawStoreU64, ``cpiFree_rawStoreU64), (``stackAlloc, ``cpiFree_stackAlloc),
    (``sysGetClock, ``cpiFree_sysGetClock), (``Math.mulDiv64, ``cpiFree_mulDiv64),
    (``Input.skipAccounts, ``cpiFree_skipAccounts), (``CPI.zeroWords, ``cpiFree_zeroWords),
    (``Percolator.Core.Kernels.zeroWordsLoop, ``cpiFree_zeroWordsLoop),
    (``Percolator.Core.Kernels.checkAllLegsFlatLoop, ``cpiFree_checkAllLegsFlatLoop)]
  let rec solve (fuel : Nat) (goal : MVarId) (program? : Option Expr := none) : MetaM Unit :=
    goal.withContext do
      let fuel + 1 := fuel | throwError "CPI-free proof search exceeded its depth limit"
      let target ← goal.getType
      if target.isForall then
        solve fuel (← goal.intro1P).2
      else
        let_expr CpiHandlerFree _ program := target
          | throwError "Expected CpiHandlerFree, got {target}"
        let program := (program?.getD program).headBeta
        if let some (_, rule) := rules.find? (fun r => program.getAppFn.isConstOf r.1) then
          let goal ← goal.change (mkApp target.appFn! program)
          for premise in ← goal.apply (← mkConstWithFreshMVarLevels rule) do
            solve fuel premise
        else if let some body ← unfoldDefinition? program then
          solve fuel goal (some body)
        else
          let reduced ← whnfCore program
          if reduced == program then
            throwError "No CPI-free proof rule for {program.getAppFn}"
          solve fuel goal (some reduced)
  liftMetaTactic fun goal => do
    solve 300 goal
    return []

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
      split <;> exact ih (idx + 1) ss _

/-- A CPI-free handler obligation only needs the default-handler serialization. -/
private theorem pres_of_cpiFree {w : TypedWorld} {o : LiveOp} (hm : ∀ i, CpiHandlerFree (o.handler i))
    (h : ∀ c metas signers ix t, AgaveTxBounds c metas signers ix → w.Inv c →
      o.handler ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () t →
      StepFacts w (.live o) c (commitTx c metas signers t)) : HandlerPres w o := by
  intro c metas signers ix hCpi sPost hB hInv _ _ hRun
  have hRun0 := hm ACC_MEM_LO defaultCpiHandler _ sPost () hRun
  have hs : { serializeTxWithCpi c metas signers ix w.progId hCpi with cpiHandler := defaultCpiHandler } =
      serializeTx c metas signers ix w.progId := serializeTxWithCpi_default c metas signers ix w.progId
  rw [hs] at hRun0
  have hCmt : commitTx c metas signers { sPost with cpiHandler := defaultCpiHandler } =
      commitTx c metas signers sPost := by
    unfold commitTx
    dsimp only
    congr 1
    exact commitAcctsGo_with_cpi _ _ sPost defaultCpiHandler _ _ _ _
  exact hCmt ▸ h c metas signers ix _ hB hInv hRun0


/-! ## 2. Generic `AccountDb` / `StepFacts` Preservation Helpers -/

local macro "step " h:ident " into " val:rcasesPat ", " st:rcasesPat ", " pf:rcasesPat : tactic =>
  `(tactic| (
    rw [bind_ok_iff] at $h:ident
    obtain ⟨$val:rcasesPat, $st:rcasesPat, $pf:rcasesPat, $h:ident⟩ := $h:ident))

local macro "getField " h:ident " via " thm:ident : tactic =>
  `(tactic| (
    step $h:ident into _, _, gf
    rw [(($thm:ident ..).mp gf).2] at $h:ident))

private theorem ite_ok {α : Type} {c : Prop} [Decidable c] {a b : SolanaM α} {s : SvmState} {r : SvmStep α}
    (h : (if c then a else b) s = r) : a s = r ∨ b s = r := by
  by_cases hc : c
  · exact Or.inl ((congrFun (ite_eq_left hc) s).symm.trans h)
  · exact Or.inr ((congrFun (ite_eq_right hc) s).symm.trans h)

private theorem acctOrEmpty_some_eq {c : AccountDb} {k : Pubkey} {a : ChainAcct}
    (h : c.accts k = some a) : c.acctOrEmpty k = a := by
  rw [Chain.acctOrEmpty, h]

private theorem acct_eq {c metas signers ix p n} (b : TxSlotBundle c metas signers ix p n) {i : Fin n}
    {a : ChainAcct} (h : c.accts (b.key i) = some a) : b.acct i = a :=
  acctOrEmpty_some_eq h

private theorem memStackOr_accMem {s0 s1 : SvmState} {W : UInt64 → Prop} (hMem : MemStackOr s0 s1 W) :
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x → s1.mem x = s0.mem x := fun x hx hNW =>
  hMem x fun h => h.elim (fun hSt => by
    have hLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    omega) hNW

/-- `W` misses the header and data bytes of every canonical slot whose key is outside `D`. -/
private def SlotsAvoid (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey)
    (D : Pubkey → Prop) (W : UInt64 → Prop) : Prop :=
  ∀ (j : Nat) (hj : j < metas.length),
    ((txAccSpecs c metas signers)[j]'(by rwa [txAccSpecs_length])).isDup = false →
    ¬ D (metas[j]'hj).key → ∀ x, inSlotHeaderOrData (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
      (c.acctOrEmpty (metas[j]'hj).key).data.size x → ¬ W x

private theorem SlotsAvoid.or {c metas signers D} {W₁ W₂ : UInt64 → Prop}
    (h₁ : SlotsAvoid c metas signers D W₁) (h₂ : SlotsAvoid c metas signers D W₂) :
    SlotsAvoid c metas signers D (fun x => W₁ x ∨ W₂ x) :=
  fun j hj hnd hD x hx hW => hW.elim (h₁ j hj hnd hD x hx) (h₂ j hj hnd hD x hx)

private theorem slotsAvoid_of_slots {c metas signers ix p k}
    (b : TxSlotBundle c metas signers ix p k) {D : Pubkey → Prop} {R : UInt64 → Prop} {dirty : List Nat}
    (hKey : ∀ i : Fin k, i.val ∈ dirty → D (b.key i))
    (hSub : ∀ x, R x → ∃ (i : Fin k), i.val ∈ dirty ∧ b.nonDup i = true ∧
      inSlotFull (b.slotPtr i.val) (b.acct i).data.size x) : SlotsAvoid c metas signers D R := by
  intro j hj hnd hCl x hx hR
  obtain ⟨i, hi, hndi, hFullI⟩ := hSub x hR
  have hNeIdx : i.val ≠ j := fun heq => hCl (by
    have h := hKey i hi
    change D (metas[i.val]'(Nat.lt_of_lt_of_le i.isLt b.hLen)).key at h
    simpa only [heq] using h)
  have hInfo := serializeTx_slot_info c metas signers ix p b.hB hj hnd
  exact inSlotFull_disjoint_of_ne c metas signers ix p b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) hj hNeIdx (b.hNonDup i hndi) hnd
    (inSlotHeaderOrData_sub_inSlotFull hInfo.2.1 hx) hFullI

private theorem slotsAvoid_dirty {c metas signers ix p k} (b : TxSlotBundle c metas signers ix p k)
    {D : Pubkey → Prop} {dirty : List Nat} (hKey : ∀ i : Fin k, i.val ∈ dirty → D (b.key i)) :
    SlotsAvoid c metas signers D (b.inDirtySlots dirty) :=
  slotsAvoid_of_slots b hKey fun _ h => h

private theorem slotsAvoid_dirtyData {c metas signers ix p k} (b : TxSlotBundle c metas signers ix p k)
    {D : Pubkey → Prop} {dirty : List Nat} (hKey : ∀ i : Fin k, i.val ∈ dirty → D (b.key i)) :
    SlotsAvoid c metas signers D (b.inDirtyDataSlots dirty) :=
  slotsAvoid_of_slots b hKey fun _ h => (b.inDirtyDataSlots_sub_inDirtySlots h)

/-- The account frame needed by `stepFacts_core`: clean keys retain their owner and
    data, and a newly materialized clean key has an empty account. -/
private structure AccountFrame (c c' : AccountDb) (dirty : Pubkey → Prop) : Prop where
  present : ∀ k a, ¬ dirty k → c.accts k = some a →
    ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data
  absent : ∀ k, ¬ dirty k → c.accts k = none → ∀ a', c'.accts k = some a' →
    a'.owner = Pubkey.zero ∧ a'.data.size = 0

private theorem accountFrame_of_avoid {c metas signers ix p sPost} {D : Pubkey → Prop} {W : UInt64 → Prop}
    (hB : AgaveTxBounds c metas signers ix) (hMem : MemStackOr (serializeTx c metas signers ix p) sPost W)
    (hDisj : SlotsAvoid c metas signers D W) : AccountFrame c (commitTx c metas signers sPost) D := by
  have hM := memStackOr_accMem hMem
  refine ⟨fun k a hk ha => ?_, fun k hk hn a ha => ?_⟩
  · obtain ⟨a', ha', owner, bytes, _⟩ := commitTx_preserves_acct_outside_written_slots
      c metas signers ix p defaultCpiHandler sPost W k a hB ha hM (fun j hj hnd hKey x hx =>
        hDisj j hj hnd (hKey ▸ hk) x (by rwa [hKey, acctOrEmpty_some_eq ha]))
    exact ⟨a', ha', owner, bytes⟩
  · exact commitTx_preserves_universal_acct_pred
      (fun key account => c.accts key = none → ¬ D key → account.owner = Pubkey.zero ∧ account.data.size = 0)
      (fun _ _ _ h hNone hClean => h hNone hClean) (fun _ _ _ _ => ⟨rfl, rfl⟩)
      c metas signers ix p defaultCpiHandler sPost W hB (fun _ _ hOld hNone => nomatch hOld.symm.trans hNone)
      hM (fun _ j hj hKey hnd _ ⟨x, hx, hW⟩ _ hClean =>
        absurd hW (hDisj j hj hnd (hKey ▸ hClean) x (hKey ▸ hx))) k a ha hn hk

private def DexAccountPres (w : TypedWorld) (c post : AccountDb) : Prop :=
  ∀ dA, c.accts w.dexKey = some dA → IsDexAcct w.progId dA →
      (dexOf dA).vaultPda = w.vaultKey → DexBucketsConserved (dexOf dA) →
      ∃ dA', post.accts w.dexKey = some dA' ∧
        IsDexAcct w.progId dA' ∧ (dexOf dA').vaultPda = w.vaultKey ∧
        DexBucketsConserved (dexOf dA') ∧
        (dexOf dA').quoteMint = (dexOf dA).quoteMint ∧
        (dexOf dA').vaultBalance = (dexOf dA).vaultBalance

private def DexPresFields (d1 d2 : Dex) : Prop :=
  d1.magic = d2.magic ∧ d1.quoteMint = d2.quoteMint ∧
  d1.vaultPda = d2.vaultPda ∧ d1.vaultBalance = d2.vaultBalance ∧
  (DexBucketsConserved d1 ↔ DexBucketsConserved d2)

private theorem AccountFrame.dex_preserved {w : TypedWorld} {c post : AccountDb} {dirty : Pubkey → Prop}
    (h : AccountFrame c post dirty) (hClean : ¬ dirty w.dexKey) : DexAccountPres w c post := by
  intro d hd hDex hPda hConserved
  obtain ⟨d', hd', hOwner, hData⟩ := h.present _ _ hClean hd
  have hRead : dexOf d' = dexOf d := congrArg Dex.readBytes hData
  exact ⟨d', hd', ⟨hOwner.trans hDex.1, hData ▸ hDex.2.1, hRead ▸ hDex.2.2⟩, hRead ▸ hPda,
    hRead ▸ hConserved, congrArg Dex.quoteMint hRead, congrArg Dex.vaultBalance hRead⟩

private theorem dexAccountPres_of {w : TypedWorld} {c post : AccountDb} {d d' : ChainAcct}
    (hd : c.accts w.dexKey = some d) (hd' : post.accts w.dexKey = some d') (hIs : IsDexAcct w.progId d')
    (hF : DexPresFields (dexOf d') (dexOf d)) : DexAccountPres w c post := by
  intro old hOld _ hv hc
  cases hd.symm.trans hOld
  exact ⟨d', hd', hIs, hF.2.2.1.trans hv, hF.2.2.2.2.mpr hc, hF.2.1, hF.2.2.2.1⟩

private theorem spl_eq_of_data_eq {a a' : ChainAcct} (hO : a'.owner = a.owner) (hD : a'.data = a.data) :
    (a'.isInitSplTokenV1 ↔ a.isInitSplTokenV1) ∧ a'.splMint = a.splMint ∧
    a'.splOwner = a.splOwner ∧ a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splAmount = a.splAmount := by
  simp only [ChainAcct.isInitSplTokenV1, ChainAcct.splState, ChainAcct.splMint, ChainAcct.splOwner,
    ChainAcct.splDelegateOpt, ChainAcct.splAmount, hO, hD, and_self]

/-- `StepFacts` for a commit whose writes `W` avoid every slot outside the dirty keys `D`. -/
private theorem stepFacts_of_avoid {w : TypedWorld} {o : LiveOp} {c metas signers ix sPost}
    {W : UInt64 → Prop} (D : Pubkey → Prop) (hB : AgaveTxBounds c metas signers ix) (hInv : w.Inv c)
    (hMem : MemStackOr (serializeTx c metas signers ix w.progId) sPost W)
    (hDisj : SlotsAvoid c metas signers D W) (hVault : ¬ D w.vaultKey)
    (hDex : D w.dexKey → DexAccountPres w c (commitTx c metas signers sPost))
    (hDirty : ∀ k, D k → DirtyOK w c (commitTx c metas signers sPost) k) :
    StepFacts w (.live o) c (commitTx c metas signers sPost) := by
  have clean := accountFrame_of_avoid hB hMem hDisj
  refine stepFacts_core hInv D clean.present clean.absent hDirty ?_
  intro d v hd hv hDl hPda hConserved hToken hMint hOwner hDelegate hBacked
  obtain ⟨d', hd', hDex', hPda', hConserved', hQuote, hBalance⟩ :=
    Classical.byCases hDex clean.dex_preserved d hd hDl hPda hConserved
  obtain ⟨v', hv', hOwner', hData⟩ := clean.present _ _ hVault hv
  obtain ⟨hToken', hMint', hOwner'', hDelegate', hAmount⟩ := spl_eq_of_data_eq hOwner' hData
  exact ⟨d', v', hd', hDex', hPda', hConserved', hQuote, hv', hToken'.mpr hToken,
    hMint'.trans (hMint.trans hQuote.symm), hOwner''.trans hOwner, hDelegate'.trans hDelegate,
    by rwa [hBalance, hAmount], Nat.le_of_eq (by rw [hBalance, hAmount]),
    fun _ => Nat.le_of_eq (congrArg UInt64.toNat hAmount.symm)⟩

private theorem ne_dex {w : TypedWorld} {c : AccountDb} {k : Pubkey} (hInv : w.Inv c)
    (hD : (c.acctOrEmpty k).data.size ≠ Dex.size.toNat) : w.dexKey ≠ k := by
  obtain ⟨dA, -, hdA, hDl, -⟩ := id hInv
  rintro rfl
  exact hD ((congrArg (·.data.size) (acctOrEmpty_some_eq hdA)).trans hDl.2.1)

private theorem ne_vault {w : TypedWorld} {c : AccountDb} {k : Pubkey} (hInv : w.Inv c)
    (hV : (c.acctOrEmpty k).data.size ≠ 165) : w.vaultKey ≠ k := by
  obtain ⟨-, vA, -, -, -, -, hvA, hVi, -⟩ := id hInv
  rintro rfl
  exact hV ((congrArg (·.data.size) (acctOrEmpty_some_eq hvA)).trans hVi.2.1)

private theorem SlotsAvoid.mono {c metas signers D} {W W' : UInt64 → Prop} (h : SlotsAvoid c metas signers D W)
    (hW : ∀ x, W' x → W x) : SlotsAvoid c metas signers D W' :=
  fun j hj hnd hD x hx hW' => h j hj hnd hD x hx (hW x hW')

private theorem not_mkt {p : Pubkey} {a : ChainAcct} {sz : UInt64} (h : a.data.size = sz.toNat)
    (hne : sz.toNat ≠ Market.size.toNat := by decide) : ¬ IsMktAcct p a := fun hm => hne (h ▸ hm.2.1)

private theorem not_pfl {p : Pubkey} {a : ChainAcct} {sz : UInt64} (h : a.data.size = sz.toNat)
    (hne : sz.toNat ≠ portfolioLayout.totalSize.toNat := by decide) : ¬ IsPflAcct p a :=
  fun hp => hne (h ▸ hp.2.1)

private theorem not_retired {p : Pubkey} {a : ChainAcct} {m : UInt32} (h : byteArrayReadU32 a.data 0 = m)
    (hne : m ≠ MAGIC_CLOSED := by decide) : ¬ IsRetiredAcct p a := fun hr => hne (h ▸ hr.2.2)

/-- One present data slot rewritten in place. -/
private theorem stepFacts_slot {w : TypedWorld} {o : LiveOp} {c metas signers ix n sPost}
    {b : TxSlotBundle c metas signers ix w.progId n} {i : Fin n} {old : ChainAcct} {sz : UInt64}
    (hInv : w.Inv c) (hold : c.accts (b.key i) = some old) (hSz : old.data.size = sz.toNat)
    (hFrame : MemStackOr b.sPre sPost (b.inDirtyDataSlots [i.val]))
    (hDirty : DirtyOK w c (commitTx c metas signers sPost) (b.key i))
    (hD : sz.toNat ≠ Dex.size.toNat := by decide) (hV : sz.toNat ≠ 165 := by decide) :
    StepFacts w (.live o) c (commitTx c metas signers sPost) :=
  stepFacts_of_avoid (· = b.key i) b.hB hInv hFrame
    (slotsAvoid_dirtyData b fun _ h => congrArg b.key (Fin.ext (List.mem_singleton.mp h)))
    (ne_vault hInv (acctOrEmpty_some_eq hold ▸ hSz ▸ hV))
    (absurd · (ne_dex hInv (acctOrEmpty_some_eq hold ▸ hSz ▸ hD))) fun _ h => h ▸ hDirty

private theorem in_slot_dirty {c metas signers ix p n} {b : TxSlotBundle c metas signers ix p n} {i : Fin n}
    {a : ChainAcct} {sz : UInt64} {dirty : List Nat} {x : UInt64} (nd : b.nonDup i = true) (hi : i.val ∈ dirty)
    (h : c.accts (b.key i) = some a) (hs : a.data.size = sz.toNat) (hx : inSpan (b.dataPtr i.val) sz x) :
    b.inDirtyDataSlots dirty x := ⟨i, hi, nd, by
  unfold inSpan at hx
  unfold inSpanNat
  rw [acct_eq b h, hs]
  omega⟩

/-- The dex slot `i` (fields kept) and a market-sized slot `j`, both rewritten in place. -/
private theorem stepFacts_dexMkt {w : TypedWorld} {o : LiveOp} {c metas signers ix n sPost}
    {b : TxSlotBundle c metas signers ix w.progId n} {i j : Fin n} {d m : ChainAcct}
    (hInv : w.Inv c) (ni : b.nonDup i = true) (nj : b.nonDup j = true)
    (wi : metaIsWritable metas (b.key i) = true) (wj : metaIsWritable metas (b.key j) = true)
    (hd : c.accts (b.key i) = some d) (hm : c.accts (b.key j) = some m) (hDl : IsDexAcct w.progId d)
    (sm : m.data.size = Market.size.toNat)
    (hFrame : MemStackOr b.sPre sPost (fun x => inSpan (b.dataPtr i.val) Dex.size x ∨
      inSpan (b.dataPtr j.val) Market.size x))
    (hF : DexPresFields (Dex.read sPost (b.dataPtr i.val)) (dexOf d))
    (hMkt : ∀ m', (commitTx c metas signers sPost).accts (b.key j) = some m' → m'.owner = m.owner →
      m'.data.size = m.data.size → mktOf m' = Market.read sPost (b.dataPtr j.val) →
      DirtyOK w c (commitTx c metas signers sPost) (b.key j)) :
    StepFacts w (.live o) c (commitTx c metas signers sPost) := by
  have hDirty : MemStackOr b.sPre sPost (b.inDirtyDataSlots [i.val, j.val]) := hFrame.weaken fun _ hx =>
    hx.elim (in_slot_dirty ni (by simp) hd hDl.2.1) (in_slot_dirty nj (by simp) hm sm)
  obtain ⟨d', hd', hO, hS, -, hR⟩ := Dex.readBytes_commitTx b rfl hDirty ni hd (hDl.2.1 ▸ Nat.le_refl _) wi
  obtain ⟨m', hm', hO', hS', -, hR'⟩ := Market.readBytes_commitTx b rfl hDirty nj hm (sm ▸ Nat.le_refl _) wj
  have hF' : DexPresFields (Dex.readBytes d'.data) (dexOf d) := hR ▸ hF
  have hIs : IsDexAcct w.progId d' := ⟨hO.trans hDl.1, hS.trans hDl.2.1, hF'.1.trans hDl.2.2⟩
  exact stepFacts_of_avoid (fun k => k = b.key i ∨ k = b.key j) b.hB hInv hDirty
    (slotsAvoid_dirtyData b fun _ h => (List.mem_cons.mp h).imp (congrArg b.key ∘ Fin.ext)
      (congrArg b.key ∘ Fin.ext ∘ List.mem_singleton.mp))
    (fun h => h.elim (ne_vault hInv (acctOrEmpty_some_eq hd ▸ hDl.2.1 ▸ by decide))
      (ne_vault hInv (acctOrEmpty_some_eq hm ▸ sm ▸ by decide)))
    (fun h => h.elim (fun e => dexAccountPres_of (e ▸ hd) (e ▸ hd') hIs hF')
      (absurd · (ne_dex hInv (acctOrEmpty_some_eq hm ▸ sm ▸ by decide))))
    fun _ h => h.elim (· ▸ DirtyOK.sized hd hd' (hDl.2.1 ▸ by decide) (hIs.2.1 ▸ by decide)
      (hIs.2.1 ▸ by decide) (absurd · (not_retired (m := MAGIC_DEX) hDl.2.2))) (· ▸ hMkt m' hm' hO' hS' hR')

/-- A dirty-key certificate from the four clauses specialised to the pre/post accounts. -/
private theorem dirtyOK_of {w : TypedWorld} {c c' : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (hPre : c.accts k = some pre) (hPost : c'.accts k = some post)
    (hMkt : IsMktAcct w.progId post → (mktOf post).dex = w.dexKey → MktGlobalInv (mktOf post))
    (hPfl : IsPflAcct w.progId post → (pflOf post).dex = w.dexKey → PflMmExact post)
    (hFmkt : IsMktAcct w.progId pre → IsRetiredAcct w.progId post)
    (hRet : IsRetiredAcct w.progId pre → IsRetiredAcct w.progId post) : DirtyOK w c c' k where
  mkt _ h := Option.some.inj (hPost.symm.trans h) ▸ hMkt
  pfl _ h := Option.some.inj (hPost.symm.trans h) ▸ hPfl
  fmkt _ h hm _ := ⟨post, hPost, Or.inr (hFmkt (Option.some.inj (hPre.symm.trans h) ▸ hm))⟩
  fret _ h hr := ⟨post, hPost, hRet (Option.some.inj (hPre.symm.trans h) ▸ hr)⟩

private theorem slot_dirty {c metas signers ix p n} {b : TxSlotBundle c metas signers ix p n} {i : Fin n}
    {a : ChainAcct} {sz : UInt64} {s t : SvmState} (nd : b.nonDup i = true)
    (h : c.accts (b.key i) = some a) (hs : a.data.size = sz.toNat)
    (hW : MemStackOr s t (inSpan (b.dataPtr i.val) sz)) : MemStackOr s t (b.inDirtyDataSlots [i.val]) :=
  hW.weaken fun _ => in_slot_dirty nd (List.mem_singleton_self _) h hs

private theorem stackOnly {s t : SvmState} {W : UInt64 → Prop}
    (h : memEqOutside t.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) : MemStackOr s t W :=
  fun x hx => h x fun hs => hx (Or.inl hs)

private theorem structMemWrites_within {s t : SvmState} {base size off width : UInt64}
    (hv : SpanValid base size) (fit : off.toNat + width.toNat ≤ size.toNat)
    (h : StructMemWrites base [⟨off, width⟩] s t) : MemStackOr s t (inSpan base size) :=
  MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
    cases List.mem_singleton.mp hg
    exact hv.inSpan_sub fit hx) h

private theorem clock_frame {c m sg ix p k} (b : TxSlotBundle c m sg ix p k)
    {t : SvmState} {slot : UInt64} (h : Percolator.Core.Kernels.getClockSlot b.sPre = .ok slot t) :
    slot = b.sPre.slot ∧ MemStackOr b.sPre t (fun _ => False) ∧ MathSpecs.StackRoom t 1000 := by
  have hClk : getClockSlotWithErr Err.invalidAccountData b.sPre = .ok slot t := by
    simpa only [Percolator.Core.Kernels.getClockSlot, getClockSlotWithErr, getClock, loadU64, u64_add_0] using h
  have hf := getClockSlotWithErr_preserves_bundle b (dirty := []) (MemStackOr.refl b.sPre _)
    (show 41 ≤ STACK_MEM_HI.toNat by decide) (Nat.le_refl _) (show STACK_MEM_HI.toNat % 8 = 0 by decide) hClk
  refine ⟨hf.1, hf.2.2.2.2.2.1, ?_⟩
  unfold MathSpecs.StackRoom
  rw [hf.2.2.1]
  exact (by decide : 1000 ≤ (STACK_MEM_HI - 40).toNat ∧ (STACK_MEM_HI - 40).toNat ≤ STACK_MEM_HI.toNat)


private theorem legSum_eq_of_slotListBytes_eq {f : Leg → UInt64} {a1 a2 : ChainAcct}
    (h : portfolioLayout.slotListBytes a1.data = portfolioLayout.slotListBytes a2.data) :
    TypedChainComposition.legSum f a1 = TypedChainComposition.legSum f a2 := by
  unfold TypedChainComposition.legSum legOf
  refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
  have hj : j < portfolioLayout.count.toNat := List.mem_range.mp hj
  rw [← portfolioLayout.slotListBytes_getElem a1.data hj, ← portfolioLayout.slotListBytes_getElem a2.data hj]
  simp only [h]

private theorem pureOwnedCM (a : AccountView) (p n : UInt64) : PureM (checkOwned a p n) := by
  unfold checkOwned
  exact PureM.bind (PureM.requireKeyEq a.ownerPtr p Err.illegalOwner) fun _ =>
    PureM.bind (PureM.dataLen _) fun _ => PureM.require _ _

/-- `requireWritable`, `checkOwned` and `checkUninitErr` on a slot: a present, owned, zero-magic account. -/
private theorem fresh_slot {c m sg ix p k} (b : TxSlotBundle c m sg ix p k) {i : Fin k}
    (nd : b.nonDup i = true) {size : UInt64} (min4 : 4 ≤ size.toNat) {err : UInt64} {t : SvmState}
    (h : (AccountView.requireWritable (b.slotPtr i.val) >>= fun _ =>
      checkOwned (b.slotPtr i.val) b.progIdPtr size >>= fun _ => checkUninitErr (b.slotPtr i.val) err)
        b.sPre = .ok () t) :
    t = b.sPre ∧ metaIsWritable m (b.key i) = true ∧ ∃ a, c.accts (b.key i) = some a ∧ a.owner = p ∧
      a.data.size = size.toNat ∧ byteArrayReadU32 a.data 0 = 0 ∧ SpanValid (b.dataPtr i.val) size := by
  obtain ⟨w, h⟩ := bind_pureM_unit_ok (PureM.requireWritable _) h
  obtain ⟨o, h⟩ := bind_pureM_unit_ok (pureOwnedCM _ _ _) h
  obtain ⟨_, a, ha, ho, hs, hv⟩ := b.lift_checkOwned nd (by omega) o
  obtain ⟨rfl, hz⟩ := b.lift_checkUninit_err nd (acct_eq b ha ▸ hs ▸ min4) h
  exact ⟨rfl, (b.lift_checkWritable nd w).1, a, ha, ho, hs, acct_eq b ha ▸ hz, hv⟩

/-! ## 3. Ops 14, 5, 22 (`startWindDown`, `initPortfolio`, `setPortfolioMatcher`) -/

private theorem startWindDown_frame {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t)
    (b0 : StartWindDownAccs.Bundle c metas signers ix p) :
    MemStackOr b0.tx.sPre t (inSpan b0.mktData Market.size) := by
  unfold handleStartWindDown at run
  step run into ⟨_, _, _⟩, _, unpack
  obtain ⟨rfl, b, rfl, rfl, rfl⟩ := StartWindDownAccs.unpack_sound bounds unpack
  getField run via Market.get_status_ok_iff
  obtain ⟨_, run⟩ := bind_require_ok run
  step run into _, _, getSlot
  obtain ⟨rfl, hClock, -⟩ := clock_frame b.tx getSlot
  svm_peel_all run
  exact (hClock.weaken fun _ h => h.elim).trans_same (structMemWrites_within b.mkt_spanValid (by decide)
    (Market.read_after_set_status _ _ _ _ b.mkt_spanValid run).2)

theorem startWindDown_pres (w : TypedWorld) : HandlerPres w .startWindDown :=
  pres_of_cpiFree (fun _ => by prove_cpi_free) fun _ _ _ _ _ hB hInv hRun => by
    obtain ⟨b, -, -, ⟨a, ha, hO, hS, hR⟩, -⟩ := handleStartWindDown_spec hB hRun
    exact stepFacts_slot hInv b.mkt_some b.mkt_size
      (slot_dirty (b.allNonDup 0) b.mkt_some b.mkt_size (startWindDown_frame hB hRun b))
      (dirtyOK_market_upd hInv b.mkt_some ha (hO.trans b.mkt_owner.symm) (hS.trans b.mkt_size.symm)
        b.mkt_owner b.mkt_size b.mkt_magic (au := ({· with status := STATUS_WINDDOWN})) (fun _ =>
          ⟨rfl, rfl, rfl, fun h =>
          ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun hs =>
            absurd hs (by decide : STATUS_WINDDOWN ≠ STATUS_RESOLVED)⟩⟩) hR)

private theorem initPortfolio_frame {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleInitPortfolio ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t)
    (b0 : Lifecycle.InitPortfolioAccs.Bundle c metas signers ix p) :
    ∃ old, c.accts b0.pflKey = some old ∧ old.data.size = PflOff.size.toNat ∧
      byteArrayReadU32 old.data 0 = 0 ∧ MemStackOr b0.tx.sPre t (inSpan b0.pflData PflOff.size) := by
  unfold handleInitPortfolio at run
  step run into ⟨_, _, _, _, _⟩, _, unpack
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.InitPortfolioAccs.unpack_sound bounds unpack
  have nd := b.allNonDup
  step run into ⟨⟩, _, chkDex
  obtain ⟨rfl, _⟩ := b.tx.lift_checkOwnedMagic (nd 0) (by decide) chkDex
  step run into ⟨⟩, _, chkFresh
  obtain ⟨rfl, -, old, hold, -, hSz, hMag0, hv⟩ := fresh_slot b.tx (nd 1) (by decide) chkFresh
  step run into ⟨⟩, _, hZero
  step run into ⟨⟩, _, hMag
  step run into ⟨⟩, _, hDex
  have hszLe : PflOff.size.toNat ≤ (b.tx.acct 1).data.size := acct_eq b.tx hold ▸ hSz ▸ Nat.le_refl _
  have hh : SpanValid (b.tx.dataPtr 1) PortfolioHeader.size := hv.mono (by decide)
  have w0 := structMemWrites_within hv (by decide) (zeroInit_all_zero_fields _ _ hv (by decide) hZero).1
  obtain ⟨dd, dn⟩ := b.tx.data_disj_keyPtr (nd 1) (nd 0) (off := PortfolioHeader.dexOff)
    (Nat.le_trans (by decide) hszLe)
  obtain ⟨od, on⟩ := b.tx.data_disj_keyPtr (nd 1) (nd 2) (off := PortfolioHeader.ownerOff)
    (Nat.le_trans (by decide) hszLe)
  exact ⟨old, hold, hSz, hMag0, w0.trans_same ((structMemWrites_within hv (by decide)
    (PortfolioHeader.read_after_set_magic _ _ _ _ hh hMag).2).trans_same ((structMemWrites_within hv
      (by decide) (PortfolioHeader.read_after_copy_dex _ _ _ _ hh dd dn hDex).2).trans_same
        (structMemWrites_within hv (by decide) (PortfolioHeader.read_after_copy_owner _ _ _ _ hh od on run).2)))⟩

theorem initPortfolio_pres (w : TypedWorld) : HandlerPres w .initPortfolio :=
  pres_of_cpiFree (fun _ => by prove_cpi_free) fun _ _ _ _ _ hB hInv hRun => by
    obtain ⟨b, _, ⟨aPost, haPost, _, hSz, hHdr, hLegs⟩, _⟩ := handleInitPortfolio_spec hB hRun
    obtain ⟨old, hold, hOldSz, hMag0, hMem⟩ := initPortfolio_frame hB hRun b
    refine stepFacts_slot hInv hold hOldSz (slot_dirty (b.allNonDup 1) hold hOldSz hMem)
      (dirtyOK_of hold haPost (absurd · (not_mkt hSz)) (fun _ _ => ?_) (absurd · (not_mkt hOldSz))
        (absurd · (not_retired hMag0)))
    unfold PflMmExact TypedChainComposition.legSum pflOf legOf
    rw [hHdr]
    refine (List.sum_eq_zero_iff_forall_eq_nat.mpr fun x hx => ?_).symm
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    rw [hLegs j (List.mem_range.mp hj)]
    rfl

private theorem setPortfolioMatcher_frame {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t)
    (b0 : Lifecycle.SetPortfolioMatcherBaseAccs.Bundle c metas signers ix p) :
    ∃ old, c.accts b0.pflKey = some old ∧ old.owner = p ∧ old.data.size = PflOff.size.toNat ∧
      byteArrayReadU32 old.data 0 = MAGIC_PORTFOLIO ∧
      MemStackOr b0.tx.sPre t (inSpan b0.pflData PflOff.size) := by
  unfold handleSetPortfolioMatcher at run
  step run into ⟨_, _, _, _⟩, _, unpack
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl⟩ := Lifecycle.SetPortfolioMatcherBaseAccs.unpack_sound bounds unpack
  step run into ⟨⟩, _, chkW
  obtain ⟨_, rfl⟩ := b.tx.lift_checkWritable (b.allNonDup 0) chkW
  step run into ⟨⟩, _, chkM
  obtain ⟨rfl, old, hold, hOwn, sz, hMag, hv⟩ := b.tx.lift_checkOwnedMagic (b.allNonDup 0) (by decide) chkM
  step run into ⟨⟩, _, chkO
  obtain ⟨_, rfl⟩ := (PortfolioHeader.require_owner_ok_iff ..).mp chkO
  step run into count, _, getCount
  obtain rfl := PureM.numAccounts ACC_MEM_LO _ _ _ getCount
  have hSub : ∀ x, inSpan (b.tx.dataPtr 0 + PortfolioHeader.matcherCtxOff) 32 x →
      inSpan (b.tx.dataPtr 0) PflOff.size x := fun _ => hv.inSpan_sub (by decide)
  refine ⟨old, hold, hOwn, sz, hMag, ?_⟩
  split at run
  · step run into w1, _, cursor
    rw [PureM.eq_state (PureM.bind (PureM.rawLoadU8 _) fun _ => PureM.ite _
      (fun _ => PureM.bind (PureM.rawLoadU64 _) fun _ => PureM.pure _) fun _ => PureM.pure _) cursor] at run
    step run into nd, _, chk
    obtain ⟨rfl, rfl⟩ := (isNonDupAcc_ok_iff ..).mp chk
    obtain ⟨_, run⟩ := bind_require_ok run
    exact (PeelFrameAuto.pubkeyCopy_memStackOr (hv.field_noWrap (by decide)).2.1 run).weaken hSub
  · exact (PeelFrameAuto.zeroWords_memStackOr_span (hv.subspan (by decide)) (by decide) run).weaken hSub

theorem setPortfolioMatcher_pres (w : TypedWorld) : HandlerPres w .setPortfolioMatcher :=
  pres_of_cpiFree (fun _ => by prove_cpi_free) fun _ _ _ _ _ hB hInv hRun => by
    obtain ⟨b, old, hold, _, _, aPost, haPost, _, hSz, hHdrPost, hSlotsPost, _⟩ :=
      handleSetPortfolioMatcher_spec hB hRun
    obtain ⟨old', hold', hOwn, hOldSz, hMag, hMem⟩ := setPortfolioMatcher_frame hB hRun b
    cases hold.symm.trans hold'
    refine stepFacts_slot hInv hold hOldSz (slot_dirty (b.allNonDup 0) hold hOldSz hMem)
      (dirtyOK_of hold haPost (absurd · (not_mkt hSz)) (fun _ hPd => ?_) (absurd · (not_mkt hOldSz))
        (absurd · (not_retired hMag)))
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hPf⟩ := id hInv
    have hOldMm := hPf b.pflKey old hold ⟨hOwn, hOldSz.trans (congrArg UInt64.toNat portfolioLayout_totalSize),
      hMag⟩ (by rwa [pflOf, hHdrPost] at hPd)
    unfold PflMmExact pflOf at hOldMm ⊢
    rw [hHdrPost]
    exact hOldMm.trans (legSum_eq_of_slotListBytes_eq hSlotsPost.symm)

/-! ## 4. Op 4 (`updateOracle`) -/

private def oracleWriteSpan (mData : Ptr) (x : UInt64) : Prop :=
  inSpan (mData + Market.markPriceOff) 16 x ∨ inSpan (mData + Market.kLongOff) 16 x

private theorem oracleWriteSpan_sub {mData : Ptr} (hv : SpanValid mData Market.size)
    {x : UInt64} (hx : oracleWriteSpan mData x) : inSpan mData Market.size x := by
  rcases hx with hx | hx <;> exact hv.inSpan_sub (by decide) hx

private def mktInvFields (m : Market) :=
  (m.adlLong, m.adlShort, m.maxFrontBps, m.realizedPool, m.insFronted, m.status, m.resolvedNum, m.resolvedDen)

private theorem mktGlobalInv_of_fields {m m' : Market} (h : mktInvFields m' = mktInvFields m)
    (hm : MktGlobalInv m) : MktGlobalInv m' := by
  simp only [mktInvFields, Prod.mk.injEq] at h
  simp only [MktGlobalInv, h]
  exact hm

/-- What `dirtyOK_market` needs of a rewritten market record `m'` with predecessor `m`. -/
private def MktKeep (m' m : Market) : Prop :=
  m'.dex = m.dex ∧ mktFrozenFields m' = mktFrozenFields m ∧ m'.magic = m.magic ∧ (MktGlobalInv m → MktGlobalInv m')

private theorem MktKeep.congr {m1 m2 m : Market} (h : m1 = m2) (k : MktKeep m2 m) : MktKeep m1 m := h ▸ k

/-- The oracle writes keep everything `dirtyOK_market` needs. -/
private theorem oracle_keep {s1 s2 : SvmState} {base : Ptr} (hv : SpanValid base Market.size)
    (hMem : MemStackOr s1 s2 (oracleWriteSpan base)) : MktKeep (Market.read s2 base) (Market.read s1 base) := by
  have frame (off w : UInt64) (hFit : off.toNat + w.toNat ≤ Market.size.toNat)
      (hPrice : off.toNat + w.toNat ≤ 80 ∨ 96 ≤ off.toNat)
      (hFunding : off.toNat + w.toNat ≤ 256 ∨ 272 ≤ off.toNat) :
      AccMemUnchanged s1 s2 (base + off) w := by
    apply hMem.accMemUnchanged (hv.subspan hFit)
    intro x hx
    unfold oracleWriteSpan
    apply not_or_intro
    · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm (fields_disjoint hv hFit
        (by decide : Market.markPriceOff.toNat + 16 ≤ Market.size.toNat) hPrice)) hx
    · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm (fields_disjoint hv hFit
        (by decide : Market.kLongOff.toNat + 16 ≤ Market.size.toNat) hFunding)) hx
  have read8 (off : Ptr) (hf : off.toNat + 1 ≤ Market.size.toNat) (hp) (hk) :=
    (frame off 1 hf hp hk).symm (base + off) (by simp [inSpan])
  have read16 (off : Ptr) (hf : off.toNat + 2 ≤ Market.size.toNat) (hp) (hk) :=
    readU16_eq_of_memEqRange (Nat.le_of_lt (hv.subspan (subSz := 2) hf).2) (frame off 2 hf hp hk).symm
  have read32 (off : Ptr) (hf : off.toNat + 4 ≤ Market.size.toNat) (hp) (hk) :=
    readU32_eq_of_memEqRange (Nat.le_of_lt (hv.subspan (subSz := 4) hf).2) (frame off 4 hf hp hk).symm
  have read64 (off : Ptr) (hf : off.toNat + 8 ≤ Market.size.toNat) (hp) (hk) :=
    readU64_eq_of_memEqRange (Nat.le_of_lt (hv.subspan (subSz := 8) hf).2) (frame off 8 hf hp hk).symm
  have readKey (off : Ptr) (hf : off.toNat + 32 ≤ Market.size.toNat) (hp) (hk) :=
    readPubkey_eq_of_memEqRange (Nat.le_of_lt (hv.subspan (subSz := 32) hf).2) (frame off 32 hf hp hk).symm
  have h : (Market.read s2 base).dex = (Market.read s1 base).dex ∧
      mktFrozenFields (Market.read s2 base) = mktFrozenFields (Market.read s1 base) ∧
      (Market.read s2 base).magic = (Market.read s1 base).magic ∧
      mktInvFields (Market.read s2 base) = mktInvFields (Market.read s1 base) := by
    simp only [mktFrozenFields, mktAuthKeys, marketRules, mktInvFields, Prod.mk.injEq, MarketRules.mk.injEq]
    repeat' apply And.intro
    all_goals first
      | exact read8 _ (by decide) (by decide) (by decide)
      | exact read16 _ (by decide) (by decide) (by decide)
      | exact read32 _ (by decide) (by decide) (by decide)
      | exact read64 _ (by decide) (by decide) (by decide)
      | exact readKey _ (by decide) (by decide) (by decide)
  exact ⟨h.1, h.2.1, h.2.2.1, mktGlobalInv_of_fields h.2.2.2⟩

/-- An 8-byte field at `lo` or `lo + 8` lies in the 16-byte span at `lo`. -/
private theorem pair_span {mData lo off : UInt64} (hv : SpanValid mData Market.size)
    (hlo : lo.toNat + 16 ≤ Market.size.toNat) (ho : off.toNat = lo.toNat ∨ off.toNat = lo.toNat + 8)
    {t0 t : SvmState} (hw : StructMemWrites mData [⟨off, 8⟩] t0 t) : MemStackOr t0 t (inSpan (mData + lo) 16) :=
  MemStackOr.weaken (fun x ⟨_, hq, hx⟩ => by
    cases List.mem_singleton.mp hq
    have h1 := (hv.field_noWrap (w := 16) hlo).1
    have h2 := (hv.field_noWrap (w := 8) (off := off) (by omega)).1
    change inSpan (mData + off) 8 x at hx
    unfold inSpan at hx ⊢
    simp only [h1, h2, show (16 : UInt64).toNat = 16 from rfl, show (8 : UInt64).toNat = 8 from rfl] at hx ⊢
    omega) hw

private theorem applySidePay_core {mData : Ptr} (delta : UInt64) {s s' : SvmState}
    (hSp : MathSpecs.StackRoom s 16) (getOiW getRW getOiL getRL : SolanaM UInt64)
    (addK subK : UInt64 → SolanaM UInt64)
    (h1 : PureM getOiW) (h2 : PureM getRW) (h3 : PureM getOiL) (h4 : PureM getRL)
    (hAdd : ∀ s g a t, addK g s = .ok a t →
      MemStackOr s t (inSpan (mData + Market.kLongOff) 16) ∧ t.stackSp = s.stackSp)
    (hSub : ∀ s l a t, subK l s = .ok a t → MemStackOr s t (inSpan (mData + Market.kLongOff) 16))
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
    MemStackOr s s' (inSpan (mData + Market.kLongOff) 16) := by
  obtain ⟨_, -, h⟩ := bind_pureM_ok h1 h
  obtain ⟨_, -, h⟩ := bind_pureM_ok h2 h
  obtain ⟨_, -, h⟩ := bind_pureM_ok h3 h
  obtain ⟨_, -, h⟩ := bind_pureM_ok h4 h
  obtain ⟨_, -, h⟩ := bind_pureM_ok (PureM.checkedMul64 _ _) h
  step h into _, s6, hGain
  have ⟨f6, r6⟩ : MemStackOr s s6 (fun _ => False) ∧ MathSpecs.StackStep s s6 8 := by
    unfold winnerGainK at hGain
    split at hGain
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hGain
      exact ⟨MemStackOr.refl _ _, MathSpecs.StackStep.refl _ 8⟩
    · have hf := MathSpecs.mulDiv64_full_spec _ _ _ _ _ _ (hSp.mono (by decide)) hGain
      exact ⟨stackOnly hf.2.2.2.2.2.1, hf.2.2.2.2.1⟩
  step h into _, s7, hAddK
  obtain ⟨f7, sp7⟩ := hAdd _ _ _ _ hAddK
  obtain ⟨_, s8, f8, h⟩ : ∃ loss s8, MemStackOr s7 s8 (fun _ => False) ∧
      (subK loss >>= fun _ => pure ()) s8 = .ok () s' := by
    split at h
    · step h into _, _, hp
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hp
      exact ⟨_, _, MemStackOr.refl _ _, h⟩
    · step h into _, s8, hLoss
      exact ⟨_, s8, stackOnly (MathSpecs.mulDiv64Ceil_full_spec _ _ _ _ _ _ (PeelFrameAuto.StackRoom.of_sp_eq
        (r6.room_after hSp) sp7) hLoss).2.2.2.2.2.2.1, h⟩
  step h into _, _, hSubK
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  exact ((f6.weaken fun _ h => h.elim).trans_same f7).trans_same
    ((f8.weaken fun _ h => h.elim).trans_same (hSub _ _ _ _ hSubK))

private theorem applySidePay_frame (mData : Ptr) (hv : SpanValid mData Market.size)
    (winLong : Bool) (delta : UInt64) {s s' : SvmState} (hSp : MathSpecs.StackRoom s 16)
    (h : Percolator.Core.SimpleOps.applySidePay mData winLong delta s = .ok () s') :
    MemStackOr s s' (inSpan (mData + Market.kLongOff) 16) := by
  change (if delta == 0 then return () else do
    let oiW ← if winLong then Market.get_oiLong mData else Market.get_oiShort mData
    let rW ← if winLong then Market.get_rawBasisLong mData else Market.get_rawBasisShort mData
    let oiL ← if winLong then Market.get_oiShort mData else Market.get_oiLong mData
    let rL ← if winLong then Market.get_rawBasisShort mData else Market.get_rawBasisLong mData
    let deltaK ← checkedMul64 delta K_SCALE
    let gain ← winnerGainK oiW rW deltaK
    let _ ← if winLong then Market.add_kLong mData gain else Market.add_kShort mData gain
    let loss ← if rL == 0 then pure deltaK else mulDiv64Ceil oiL deltaK rL
    if winLong then
      let _ ← Market.sub_kShort mData loss
      pure ()
    else
      let _ ← Market.sub_kLong mData loss
      pure ()) s = .ok () s' at h
  split at h
  · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact MemStackOr.refl _ _
  cases winLong <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · exact applySidePay_core delta hSp _ _ _ _ _ _ (fun _ _ _ hg => ((Market.get_oiShort_ok_iff ..).mp hg).2)
      (fun _ _ _ hg => ((Market.get_rawBasisShort_ok_iff ..).mp hg).2)
      (fun _ _ _ hg => ((Market.get_oiLong_ok_iff ..).mp hg).2)
      (fun _ _ _ hg => ((Market.get_rawBasisLong_ok_iff ..).mp hg).2)
      (fun _ _ _ _ hr => ⟨pair_span hv (by decide) (Or.inr (by decide))
        (Market.read_after_add_kShort _ _ _ _ _ hv hr).2.2.2.2,
        (congrArg SvmState.stackSp ((addU64AtErr_ok_iff ..).mp hr).2.2.2).trans rfl⟩)
      (fun _ _ _ _ hr => pair_span hv (by decide) (Or.inl rfl)
        (Market.read_after_sub_kLong _ _ _ _ _ _ hv hr).2.2.2.2) h
  · exact applySidePay_core delta hSp _ _ _ _ _ _ (fun _ _ _ hg => ((Market.get_oiLong_ok_iff ..).mp hg).2)
      (fun _ _ _ hg => ((Market.get_rawBasisLong_ok_iff ..).mp hg).2)
      (fun _ _ _ hg => ((Market.get_oiShort_ok_iff ..).mp hg).2)
      (fun _ _ _ hg => ((Market.get_rawBasisShort_ok_iff ..).mp hg).2)
      (fun _ _ _ _ hr => ⟨pair_span hv (by decide) (Or.inl rfl)
        (Market.read_after_add_kLong _ _ _ _ _ hv hr).2.2.2.2,
        (congrArg SvmState.stackSp ((addU64AtErr_ok_iff ..).mp hr).2.2.2).trans rfl⟩)
      (fun _ _ _ _ hr => pair_span hv (by decide) (Or.inr (by decide))
        (Market.read_after_sub_kShort _ _ _ _ _ _ hv hr).2.2.2.2) h

/-- The oracle tail after the notional check: optional side payment, then price and slot. -/
private theorem oracleSet_frame {mData : Ptr} (hv : SpanValid mData Market.size) {net : Bool × UInt64}
    {price slot : UInt64} {s t : SvmState} (hRoom : MathSpecs.StackRoom s 16)
    (h : (if net.2 > 0 then Percolator.Core.SimpleOps.applySidePay mData net.1 net.2 >>= fun _ => do
        Market.set_markPrice mData price
        Market.set_lastOracleSlot mData slot
      else do
        Market.set_markPrice mData price
        Market.set_lastOracleSlot mData slot) s = .ok () t) :
    MemStackOr s t (oracleWriteSpan mData) := by
  obtain ⟨s5, hFr5, hSet⟩ : ∃ s5, MemStackOr s s5 (inSpan (mData + Market.kLongOff) 16) ∧
      (do
        Market.set_markPrice mData price
        Market.set_lastOracleSlot mData slot) s5 = .ok () t := by
    split at h
    · step h into ⟨⟩, s5, hs1
      exact ⟨s5, applySidePay_frame mData hv _ _ hRoom hs1, h⟩
    · exact ⟨_, MemStackOr.refl _ _, h⟩
  step hSet into ⟨⟩, s6, hSetP
  exact (hFr5.weaken fun _ h => Or.inr h).trans_same
    (((pair_span hv (by decide) (Or.inl rfl) (Market.read_after_set_markPrice _ _ _ _ hv hSetP).2).trans_same
      (pair_span hv (by decide) (Or.inr (by decide)) (Market.read_after_set_lastOracleSlot _ _ _ _ hv hSet).2)).weaken
        fun _ => Or.inl)

/-- The oracle tail from the notional check on. -/
private theorem oracleTail_frame {mData maxOi price : UInt64}
    {jp : Unit → SolanaM Unit} {s2 t : SvmState} (hRoom2 : MathSpecs.StackRoom s2 500)
    (hTail : (if maxOi > 0 then mulDiv64Ceil maxOi price POS_SCALE >>= fun c =>
      SolanaM.require (decide (c ≤ MAX_MKT_NOTIONAL)) PErr.oiLimitExceeded >>= jp else jp ()) s2 = .ok () t)
    (hJp : ∀ {s3}, MathSpecs.StackRoom s3 16 → jp () s3 = .ok () t → MemStackOr s3 t (oracleWriteSpan mData)) :
    MemStackOr s2 t (oracleWriteSpan mData) := by
  split at hTail
  · step hTail into _, s3, mdc
    have hf := MathSpecs.mulDiv64Ceil_full_spec _ _ _ _ _ _ (hRoom2.mono (by decide)) mdc
    obtain ⟨_, hTail⟩ := bind_require_ok hTail
    exact (stackOnly hf.2.2.2.2.2.2.1).trans_same (hJp ((hf.2.2.2.2.2.1.room_after hRoom2).mono (by decide)) hTail)
  · exact hJp (hRoom2.mono (by decide)) hTail

private theorem updateOracle_frame {c metas signers ix p t}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.UpdateOracleAccs.Bundle c metas signers ix p,
      ∃ old, c.accts b.mktKey = some old ∧ old.owner = p ∧ old.data.size = Market.size.toNat ∧
      (mktOf old).magic = MAGIC_MARKET ∧ metaIsWritable metas b.mktKey = true ∧
      SpanValid b.mktData Market.size ∧ MemStackOr b.tx.sPre t (oracleWriteSpan b.mktData) := by
  unfold handleUpdateOracle at run
  step run into ⟨_, _, _, _⟩, _, unpack
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl⟩ := Lifecycle.UpdateOracleAccs.unpack_sound bounds unpack
  obtain ⟨_, run⟩ := bind_require_ok run
  step run into ⟨⟩, _, sig
  obtain ⟨_, rfl⟩ := b.tx.lift_checkSigner (b.allNonDup 1) sig
  step run into ⟨⟩, _, wrt
  obtain ⟨hWrt, rfl⟩ := b.tx.lift_checkWritable (b.allNonDup 0) wrt
  step run into ⟨⟩, _, owned
  obtain ⟨rfl, old, hOld, hOwn, size, hMag, hv⟩ := b.tx.lift_checkOwnedMagic (b.allNonDup 0) (by decide) owned
  getField run via Market.get_status_ok_iff
  obtain ⟨_, run⟩ := bind_require_ok run
  getField run via Market.require_oracleAuth_ok_iff
  step run into _, sClk, getSlot
  obtain ⟨-, hClk, hRoomClk⟩ := clock_frame b.tx getSlot
  svm_peel_all run
  dsimp only at run
  refine ⟨b, old, hOld, hOwn, size, hMag, hWrt, hv, ?_⟩
  rcases ite_ok run with run | run
  · obtain ⟨_, run⟩ := bind_require_ok run
    exact (hClk.weaken fun _ h => h.elim).trans_same
      (oracleTail_frame (hRoomClk.mono (by decide)) run fun r h => oracleSet_frame hv r h)
  getField run via Market.get_maxMoveBps_ok_iff
  step run into _, s2a, md1
  have hf1 := MathSpecs.mulDiv64_full_spec _ _ _ _ _ _ (hRoomClk.mono (by decide)) md1
  have hR2a : MathSpecs.StackRoom s2a 900 := (hf1.2.2.2.2.1.room_after hRoomClk).mono (by decide)
  have hF1 : MemStackOr b.tx.sPre s2a (oracleWriteSpan b.mktData) :=
    (hClk.trans_same (stackOnly hf1.2.2.2.2.2.1)).weaken fun _ h => h.elim
  obtain ⟨_, run⟩ := bind_require_ok run
  getField run via Market.get_fundingCfg_ok_iff
  rcases ite_ok run with run | run
  · obtain ⟨_, run⟩ := bind_require_ok run
    exact hF1.trans_same (oracleTail_frame (hR2a.mono (by decide)) run fun r h => oracleSet_frame hv r h)
  rcases ite_ok run with run | run
  · obtain ⟨_, -, run⟩ := bind_pureM_ok (PureM.pure _) run
    obtain ⟨_, run⟩ := bind_require_ok run
    exact hF1.trans_same (oracleTail_frame (hR2a.mono (by decide)) run fun r h => oracleSet_frame hv r h)
  step run into _, s2b, md2
  have hf2 := MathSpecs.mulDiv64_full_spec _ _ _ _ _ _ (hR2a.mono (by decide)) md2
  obtain ⟨_, run⟩ := bind_require_ok run
  exact (hF1.trans_same (stackOnly hf2.2.2.2.2.2.1)).trans_same (oracleTail_frame
    ((hf2.2.2.2.2.1.room_after hR2a).mono (by decide)) run fun r h => oracleSet_frame hv r h)

theorem updateOracle_pres (w : TypedWorld) : HandlerPres w .updateOracle :=
  pres_of_cpiFree (fun _ => by prove_cpi_free) fun _ _ _ _ _ hB hInv hRun => by
    obtain ⟨b, old, hold, hOwn, hSz, hMag, hWrt, hv, hMem⟩ := updateOracle_frame hB hRun
    have hFrame := slot_dirty (b.allNonDup 0) hold hSz (hMem.weaken fun _ => oracleWriteSpan_sub hv)
    obtain ⟨post, hPost, hO, hS, -, hRead⟩ :=
      Market.readBytes_commitTx b.tx rfl hFrame (b.allNonDup 0) hold (hSz ▸ Nat.le_refl _) hWrt
    have hPre := acct_eq b.tx hold ▸ Market.readBytes_eq_read_pre b.tx (b.allNonDup 0)
      (acct_eq b.tx hold ▸ hSz ▸ Nat.le_refl _)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hMk, -⟩ := id hInv
    refine stepFacts_slot hInv hold hSz hFrame
      (dirtyOK_market hold hPost hO hS ⟨hOwn, hSz, hMag⟩ ?_ (hMk _ _ hold ⟨hOwn, hSz, hMag⟩))
    exact MktKeep.congr hRead (m := Market.readBytes old.data) (hPre ▸ oracle_keep hv hMem)

/-! ## 5. Op 19 `closeAccount_pres` -/

/-- Lamport writes to a canonical slot avoid every slot's header and data bytes. -/
private theorem lamports_avoid {c metas signers ix p k} (b : TxSlotBundle c metas signers ix p k) {i : Fin k}
    (ndi : b.nonDup i = true) {D : Pubkey → Prop} :
    SlotsAvoid c metas signers D (inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8) := by
  intro j hj hndj _ x hx hLam
  have hIi := serializeTx_slot_info c metas signers ix p b.hB (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i ndi)
  have hIj := serializeTx_slot_info c metas signers ix p b.hB hj hndj
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80 : (80 : UInt64).toNat = 80 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  unfold inSpan TxSlotBundle.slotPtr TxSlotBundle.specs at hLam
  rw [u64_add_toNat_noWrap (by omega)] at hLam
  by_cases hEq : i.val = j
  · subst hEq
    unfold inSlotHeaderOrData inSpanNat AccountView.dataPtr at hx
    rw [u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)] at hx
    omega
  · have hFullJ := inSlotHeaderOrData_sub_inSlotFull hIj.2.1 hx
    unfold inSlotFull inSpanNat at hFullJ
    rcases serializeTx_nonDup_disj_slots c metas signers ix p b.hB
      (Nat.lt_of_lt_of_le i.isLt b.hLen) hj hEq (b.hNonDup i ndi) hndj with h | h <;> omega

private theorem setLamports_memStackOr {c metas signers ix p k}
    (b : TxSlotBundle c metas signers ix p k) {i : Fin k} (ndi : b.nonDup i = true)
    {v : UInt64} {s t : SvmState} (h : AccountView.setLamports (b.slotPtr i.val) v s = .ok () t) :
    MemStackOr s t (inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8) := by
  have hIi := b.slot_info ndi
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  obtain rfl := (rawStoreU64_ok_iff ..).mp h
  have hNW : (b.slotPtr i.val + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  exact fun x hx => mem_writeU64_outside_span s _ x v hNW (fun hIn => hx (Or.inr hIn))

private theorem closeAccount_frame {c metas signers ix p t}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Percolator.Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix p,
      ∃ old, c.accts b.accKey = some old ∧ old.owner = p ∧
      (old.data.size = PflOff.size.toNat ∨ old.data.size = Market.size.toNat) ∧
      metaIsWritable metas b.accKey = true ∧ t.readU32 b.accData = MAGIC_CLOSED ∧
      MemStackOr b.tx.sPre t (fun x => b.tx.inDirtyDataSlots [0] x ∨
        inSpan (b.tx.slotPtr 0 + ABI.accLamportsOffset) 8 x ∨
        inSpan (b.tx.slotPtr b.destCanon.val + ABI.accLamportsOffset) 8 x) := by
  unfold handleCloseAccount at run
  step run into ⟨_, _, _, _, _⟩, _, unpack
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl⟩ := Percolator.Core.SimpleOps.CloseAccountAccs.unpack_sound bounds unpack
  have ni : b.tx.nonDup 0 = true := b.acc_nonDup
  have nj := b.dest_canon_nonDup
  step run into ⟨⟩, _, sig
  obtain ⟨_, rfl⟩ := b.tx.lift_checkSigner b.authority_nonDup sig
  step run into ⟨⟩, _, wrtA
  obtain ⟨wi, rfl⟩ := b.tx.lift_checkWritable ni wrtA
  step run into ⟨⟩, _, wrtD
  obtain ⟨_, rfl⟩ := b.tx.lift_checkWritable nj wrtD
  getField run via requireKeyNe_ok_iff
  step run into ⟨⟩, _, own
  obtain ⟨hOwn0, rfl⟩ := (requireKeyEq_ok_iff ..).mp own
  have hOwnPre : (b.tx.acct 0).owner = p := (b.tx.slot_info ni).2.2.2.2.1.symm.trans (hOwn0.trans b.tx.lift_progId)
  step run into size, _, len
  change rawLoadU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) b.tx.sPre = .ok size _ at len
  obtain ⟨hSzVal, rfl⟩ := (rawLoadU64_ok_iff ..).mp len
  have hSzB := bounds.2.1 (b.tx.accMeta 0) (List.getElem_mem (Nat.lt_of_lt_of_le (by decide) b.tx.hLen))
  change (b.tx.acct 0).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 at hSzB
  have info : size.toNat = (b.tx.acct 0).data.size := by
    rw [show size = UInt64.ofNat (b.tx.acct 0).data.size from hSzVal.trans (b.tx.slot_info ni).2.2.2.2.2.2.1,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  getField run via PortfolioHeader.get_magic_ok_iff
  have hTail (closeSize : UInt64) (szEq : closeSize = size) (fit4 : 4 ≤ closeSize.toNat)
      (align8 : closeSize.toNat % 8 = 0)
      (hRun : (do
        zeroWordsRun (AccountView.dataPtr (b.tx.slotPtr 0)) (closeSize >>> 3)
        PortfolioHeader.set_magic (AccountView.dataPtr (b.tx.slotPtr 0)) MAGIC_CLOSED
        let accLam ← AccountView.lamports (b.tx.slotPtr 0)
        let destLam ← AccountView.lamports b.destPtr
        AccountView.setLamports b.destPtr (← checkedAdd64 destLam accLam)
        AccountView.setLamports (b.tx.slotPtr 0) 0) b.tx.sPre = .ok () t) :
      ∃ old, c.accts b.accKey = some old ∧ old.owner = p ∧ old.data.size = closeSize.toNat ∧
      t.readU32 b.accData = MAGIC_CLOSED ∧ MemStackOr b.tx.sPre t (fun x => b.tx.inDirtyDataSlots [0] x ∨
        inSpan (b.tx.slotPtr 0 + ABI.accLamportsOffset) 8 x ∨
        inSpan (b.tx.slotPtr b.destCanon.val + ABI.accLamportsOffset) 8 x) := by
    subst szEq
    obtain ⟨old, hold⟩ : ∃ old, c.accts b.accKey = some old := by
      cases he : c.accts (b.tx.key 0) with
      | none =>
        have h0 : (b.tx.acct 0).data.size = 0 := by simp [TxSlotBundle.acct, Chain.acctOrEmpty, he]
        omega
      | some old => exact ⟨old, he⟩
    have hs : old.data.size = closeSize.toNat := by rw [← acct_eq b.tx (i := 0) hold, info]
    have hv := b.tx.slot_dataSpanValid_of_eq ni hSzVal.symm
    step hRun into ⟨⟩, s0, zero
    step hRun into ⟨⟩, s1, setMag
    have hFitM : PortfolioHeader.magicOff.toNat + 4 ≤ closeSize.toNat := fit4
    obtain ⟨rm1, w1⟩ := storeU32_at_spec hv hFitM setMag
    have hFr0 : MemStackOr b.tx.sPre s1 (b.tx.inDirtyDataSlots [0]) := slot_dirty ni hold hs
      ((structMemWrites_within hv (by simp) (zeroInit_all_zero_fields _ _ hv align8 zero).1).trans_same
        (structMemWrites_within hv hFitM w1))
    getField hRun via rawLoadU64_ok_iff
    getField hRun via rawLoadU64_ok_iff
    obtain ⟨⟨_, _⟩, hRun⟩ := bind_checkedAdd64_ok hRun
    step hRun into ⟨⟩, s2, setDest
    have hLam := (setLamports_memStackOr b.tx nj setDest).trans_union (setLamports_memStackOr b.tx ni hRun)
    have h4 : 4 ≤ (b.tx.acct 0).data.size := acct_eq b.tx hold ▸ hs ▸ fit4
    have hm := (hLam.readU32_outside hv hFitM fun x hx => by
      rw [show PortfolioHeader.magicOff = 0 from rfl, u64_add_0] at hx
      have sep {j : Fin 3} (hj : b.tx.nonDup j = true) := lamports_avoid b.tx hj (D := fun _ => False)
        (0 : Fin 3).val (Nat.lt_of_lt_of_le (0 : Fin 3).isLt b.tx.hLen) (b.tx.hNonDup 0 ni) id x
        (Or.inr (Or.inr ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left h4 _)⟩))
      exact fun h => h.elim (sep nj) (sep ni)).trans rm1
    rw [show PortfolioHeader.magicOff = 0 from rfl, u64_add_0] at hm
    exact ⟨old, hold, acct_eq b.tx (i := 0) hold ▸ hOwnPre, hs, hm,
      hFr0.trans_union hLam |>.weaken fun _ => Or.imp_right Or.symm⟩
  rcases ite_ok run with run | run
  · obtain ⟨sizeB, run⟩ := bind_require_ok run
    step run into ⟨⟩, _, hOwnR
    rw [((PortfolioHeader.require_owner_ok_iff ..).mp hOwnR).2] at run
    obtain ⟨_, run⟩ := bind_require_ok run
    step run into ⟨⟩, sMid, hFlat
    obtain rfl := (Percolator.Core.Kernels.Specs.checkAllLegsFlatLoop_spec _ _ _ _ hFlat).1
    obtain ⟨_, hp, run⟩ := bind_pureM_ok (PureM.pure _) run
    rw [((pure_ok_iff ..).mp hp).1] at run
    obtain ⟨old, hold, hOwn, hSz, hMag, hMem⟩ := hTail _ (beq_iff_eq.mp sizeB).symm (by decide) (by decide) run
    exact ⟨b, old, hold, hOwn, Or.inl hSz, wi, hMag, hMem⟩
  rcases ite_ok run with run | run
  · obtain ⟨sizeB, run⟩ := bind_require_ok run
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
    obtain ⟨_, hp, run⟩ := bind_pureM_ok (PureM.pure _) run
    rw [((pure_ok_iff ..).mp hp).1] at run
    obtain ⟨old, hold, hOwn, hSz, hMag, hMem⟩ := hTail _ (beq_iff_eq.mp sizeB).symm (by decide) (by decide) run
    exact ⟨b, old, hold, hOwn, Or.inr hSz, wi, hMag, hMem⟩
  cases run

private theorem ownerLen_pres_of_close_frame {c metas signers ix p k}
    (b : TxSlotBundle c metas signers ix p k) {i j : Fin k}
    (ni : b.nonDup i = true) (nj : b.nonDup j = true) {s t : SvmState}
    (h : MemStackOr s t (fun x => b.inDirtyDataSlots [i.val] x ∨
      inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x ∨
      inSpan (b.slotPtr j.val + ABI.accLamportsOffset) 8 x))
    (x : UInt64) (hx : inSlotOwnerDataLen (b.slotPtr i.val) x) : t.mem x = s.mem x := by
  have hi := b.slot_info ni
  have stack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have dataStart : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have low : (b.slotPtr i.val).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr i.val).toNat := by
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have h80 : (80 : UInt64).toNat = 80 := rfl
    unfold inSlotOwnerDataLen inSpanNat at hx
    rw [u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)] at hx
    omega
  have sep {z : Fin k} (nz : b.nonDup z = true) := lamports_avoid b nz (D := fun _ => False) i.val
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i ni) id x (inSlotOwnerDataLen_sub_inSlotHeaderOrData hx)
  apply h x
  rintro (hStack | ⟨z, hz, _, hIn⟩ | hLam | hLam)
  · omega
  · obtain rfl : z = i := Fin.ext (List.mem_singleton.mp hz)
    exact (Nat.not_le_of_lt low.2) hIn.1
  · exact sep ni hLam
  · exact sep nj hLam

theorem closeAccount_pres (w : TypedWorld) : HandlerPres w .closeAccount :=
  pres_of_cpiFree (fun _ => by prove_cpi_free) fun _ _ _ _ _ hB hInv hRun => by
    obtain ⟨b, old, hold, hOwn, hCase, hWrt, hMagClose, hMem⟩ := closeAccount_frame hB hRun
    have hdr := ownerLen_pres_of_close_frame b.tx b.acc_nonDup b.dest_canon_nonDup hMem
    obtain ⟨aPost, haPost, hPostOwn, hPostSz, -, -, -, hPostU32, -⟩ := b.tx.commitTx_dirty_readback _
      (i := 0) b.acc_nonDup hold hWrt (fun x h => hdr x (Or.inl h)) (fun x h => hdr x (Or.inr h))
    have h4 : 4 ≤ old.data.size := hCase.elim (· ▸ by decide) (· ▸ by decide)
    have hRet : IsRetiredAcct w.progId aPost := ⟨hPostOwn.trans hOwn, hPostSz ▸ h4, by
      rw [hPostU32 0 h4, show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0]
      exact hMagClose⟩
    exact stepFacts_of_avoid (· = b.accKey) hB hInv hMem
      ((slotsAvoid_dirtyData b.tx (D := (· = b.accKey)) (dirty := [0]) fun _ h =>
        congrArg b.tx.key (Fin.ext (List.mem_singleton.mp h))).or
        ((lamports_avoid b.tx b.acc_nonDup).or (lamports_avoid b.tx b.dest_canon_nonDup)))
      (ne_vault hInv (acctOrEmpty_some_eq hold ▸ hCase.elim (· ▸ by decide) (· ▸ by decide)))
      (absurd · (ne_dex hInv (acctOrEmpty_some_eq hold ▸ hCase.elim (· ▸ by decide) (· ▸ by decide))))
      fun _ h => h ▸
        dirtyOK_of hold haPost (fun h => absurd (h.2.2.symm.trans hRet.2.2) (by decide))
          (fun h => absurd (h.2.2.symm.trans hRet.2.2) (by decide)) (fun _ => hRet) fun _ => hRet

/-! ## 6. Op 16 `resolveMarket_pres` -/

private def MktPresFields (m1 m2 : Market) : Prop :=
  m1.magic = m2.magic ∧ m1.status = m2.status ∧ m1.maxFrontBps = m2.maxFrontBps ∧
  m1.dex = m2.dex ∧ m1.adlLong = m2.adlLong ∧ m1.adlShort = m2.adlShort ∧
  m1.resolvedNum = m2.resolvedNum ∧ m1.resolvedDen = m2.resolvedDen ∧
  mktFrozenFields m1 = mktFrozenFields m2

private theorem mktPres_refl (m : Market) : MktPresFields m m :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem mktPres_trans {a b c : Market} (h1 : MktPresFields a b) (h2 : MktPresFields b c) :
    MktPresFields a c := by
  obtain ⟨hm1, hs1, hf1, hd1, hl1, hr1, hn1, hden1, hfreeze1⟩ := h1
  obtain ⟨hm2, hs2, hf2, hd2, hl2, hr2, hn2, hden2, hfreeze2⟩ := h2
  exact ⟨hm1.trans hm2, hs1.trans hs2, hf1.trans hf2, hd1.trans hd2, hl1.trans hl2, hr1.trans hr2,
    hn1.trans hn2, hden1.trans hden2, hfreeze1.trans hfreeze2⟩

private def MktPresRes (m1 m2 : Market) : Prop :=
  MktPresFields m1 m2 ∧ m1.insFronted = m2.insFronted

private theorem mktPresRes_refl (m : Market) : MktPresRes m m := ⟨mktPres_refl m, rfl⟩
private theorem mktPresRes_trans {a b c : Market} (h1 : MktPresRes a b) (h2 : MktPresRes b c) :
    MktPresRes a c := ⟨mktPres_trans h1.1 h2.1, h1.2.trans h2.2⟩

private theorem pureZeroKeyCM (p : Ptr) : PureM (Percolator.Core.Kernels.pubkeyIsZero p) := by
  unfold Percolator.Core.Kernels.pubkeyIsZero
  exact PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ =>
    PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ => PureM.pure _

private def dexBucketTotal (d : Dex) : Nat :=
  d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat +
    d.totalRewards.toNat + d.totalBuffer.toNat

private structure SweepFrame (d m : Ptr) (s t : SvmState) (delta : Int) : Prop where
  memory : MemStackOr s t (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x)
  magic : (Dex.read t d).magic = (Dex.read s d).magic
  mint : (Dex.read t d).quoteMint = (Dex.read s d).quoteMint
  vault : (Dex.read t d).vaultPda = (Dex.read s d).vaultPda
  balance : (Dex.read t d).vaultBalance = (Dex.read s d).vaultBalance
  buckets : (dexBucketTotal (Dex.read t d) : Int) = dexBucketTotal (Dex.read s d) + delta
  market : MktPresRes (Market.read t m) (Market.read s m)

private theorem SweepFrame.refl (d m : Ptr) (s : SvmState) : SweepFrame d m s s 0 :=
  ⟨MemStackOr.refl _ _, rfl, rfl, rfl, rfl, by rw [Int.add_zero], mktPresRes_refl _⟩

private theorem SweepFrame.trans {d m : Ptr} {s t u : SvmState} {a b : Int}
    (f : SweepFrame d m s t a) (g : SweepFrame d m t u b) : SweepFrame d m s u (a + b) :=
  ⟨f.memory.trans_same g.memory, g.magic.trans f.magic, g.mint.trans f.mint,
    g.vault.trans f.vault, g.balance.trans f.balance,
    by rw [g.buckets, f.buckets, Int.add_assoc], mktPresRes_trans g.market f.market⟩

private theorem SweepFrame.marketWrite {d m : Ptr} {s t : SvmState} {off size : UInt64}
    (hd : SpanValid d Dex.size) (hm : SpanValid m Market.size)
    (disj : spansDisjoint d Dex.size m Market.size) (hFit : off.toNat + size.toNat ≤ Market.size.toNat)
    (writes : StructMemWrites m [⟨off, size⟩] s t)
    (hMarket : MktPresRes (Market.read t m) (Market.read s m)) : SweepFrame d m s t 0 := by
  have frame := structMemWrites_within hm hFit writes
  have eq := Dex.read_eq_of_memStackOr hd frame
    (fun _ hx hy => not_inSpan_of_spansDisjoint disj hy hx)
  exact ⟨frame.weaken fun _ => Or.inr, congrArg Dex.magic eq, congrArg Dex.quoteMint eq,
    congrArg Dex.vaultPda eq, congrArg Dex.vaultBalance eq, by rw [eq, Int.add_zero], hMarket⟩

private theorem SweepFrame.dexWrite {d m : Ptr} {s t : SvmState} {off size : UInt64} {delta : Int}
    (hd : SpanValid d Dex.size) (hm : SpanValid m Market.size)
    (disj : spansDisjoint d Dex.size m Market.size) (hFit : off.toNat + size.toNat ≤ Dex.size.toNat)
    (writes : StructMemWrites d [⟨off, size⟩] s t)
    (hMagic : (Dex.read t d).magic = (Dex.read s d).magic)
    (hMint : (Dex.read t d).quoteMint = (Dex.read s d).quoteMint)
    (hVault : (Dex.read t d).vaultPda = (Dex.read s d).vaultPda)
    (hBalance : (Dex.read t d).vaultBalance = (Dex.read s d).vaultBalance)
    (hBuckets : (dexBucketTotal (Dex.read t d) : Int) = dexBucketTotal (Dex.read s d) + delta) :
    SweepFrame d m s t delta := by
  have frame := structMemWrites_within hd hFit writes
  have eq := Market.read_eq_of_memStackOr hm frame
    (fun _ hx hy => not_inSpan_of_spansDisjoint disj hx hy)
  exact ⟨frame.weaken fun _ => Or.inl, hMagic, hMint, hVault, hBalance, hBuckets, eq ▸ mktPresRes_refl _⟩

local macro "sweep_debit " h:ident " for " amount:ident " by " setM:ident ", " subD:ident
    " using " hd:ident ", " hm:ident ", " sep:ident " as " prior:ident : tactic =>
  `(tactic| (
    step $h into ⟨⟩, _, zeroMarket
    obtain ⟨read0, write0⟩ := $setM _ _ _ _ $hm zeroMarket
    have f0 := SweepFrame.marketWrite $hd $hm $sep (by decide) write0 (read0 ▸ mktPresRes_refl _)
    step $h into _, _, debit
    obtain ⟨read1, eq1, nat1, le1, write1⟩ := $subD _ _ _ _ _ _ $hd debit
    have f1 := SweepFrame.dexWrite (delta := -(($amount).toNat : Int)) $hd $hm $sep (by decide) write1
      (by rw [read1]) (by rw [read1]) (by rw [read1]) (by rw [read1])
      (by
        simp only [read1, dexBucketTotal, ← eq1, nat1]
        omega)
    have $prior := f0.trans f1))

local macro "sweep_credit " h:ident " for " amount:ident " by " addM:ident ", " addD:ident
    " using " hd:ident ", " hm:ident ", " sep:ident " after " prior:ident " as " result:ident : tactic =>
  `(tactic| (
    step $h into _, _, creditMarket
    obtain ⟨read2, _, _, write2⟩ := $addM _ _ _ _ _ $hm creditMarket
    have f2 := SweepFrame.marketWrite $hd $hm $sep (by decide) write2.2 (read2 ▸ mktPresRes_refl _)
    step $h into _, _, creditDex
    obtain ⟨read3, eq3, nat3, write3⟩ := $addD _ _ _ _ _ $hd creditDex
    have f3 := SweepFrame.dexWrite (delta := (($amount).toNat : Int)) $hd $hm $sep (by decide) write3.2
      (by rw [read3]) (by rw [read3]) (by rw [read3]) (by rw [read3])
      (by
        simp only [read3, dexBucketTotal, ← eq3, nat3]
        omega)
    have $result := (SweepFrame.trans $prior f2).trans f3
    have cancel : -((($amount).toNat : Int)) + (($amount).toNat : Int) = 0 := by omega
    simp only [Int.zero_add, Int.add_zero, cancel] at $result:ident))

local macro "sweep_move " h:ident " for " amount:ident " by " setM:ident ", " subD:ident ", " addM:ident ", "
    addD:ident " using " hd:ident ", " hm:ident ", " sep:ident : tactic =>
  `(tactic| (
    sweep_debit $h for $amount by $setM, $subD using $hd, $hm, $sep as debitFrame
    sweep_credit $h for $amount by $addM, $addD using $hd, $hm, $sep after debitFrame as credited
    obtain ⟨_, stateEq⟩ := (pure_ok_iff ..).mp $h
    rw [stateEq]
    exact credited))

private theorem sweepResolvedDust_pres {dData mData : Ptr}
    (hd : SpanValid dData Dex.size) (hm : SpanValid mData Market.size)
    (hDisj : spansDisjoint dData Dex.size mData Market.size)
    {s t : SvmState} (hIns0 : (Market.read s mData).insFronted = 0)
    (hRun : Percolator.Core.Kernels.sweepResolvedDust dData mData s = .ok () t) :
    MemStackOr s t (fun x => inSpan dData Dex.size x ∨ inSpan mData Market.size x) ∧
    DexPresFields (Dex.read t dData) (Dex.read s dData) ∧
    MktPresFields (Market.read t mData) (Market.read s mData) ∧
    (Market.read t mData).insFronted = 0 := by
  suffices frame : SweepFrame dData mData s t 0 by
    have buckets : dexBucketTotal (Dex.read t dData) = dexBucketTotal (Dex.read s dData) := by
      have h := frame.buckets
      omega
    refine ⟨frame.memory, ⟨frame.magic, frame.mint, frame.vault, frame.balance, ?_⟩,
      frame.market.1, frame.market.2.trans hIns0⟩
    change (dexBucketTotal _ = _) ↔ (dexBucketTotal _ = _)
    rw [buckets, frame.balance]
  let bufferTail (noIns noReward : Bool) : SolanaM Unit := do
    let hasBufAuth := !(← Percolator.Core.Kernels.pubkeyIsZero (Market.ptr_bufferAuth mData))
    if !hasBufAuth then
      let orphanBuf ← Market.get_buffer mData
      if orphanBuf > 0 then
        if !noReward then
          Market.set_buffer mData 0
          let _ ← Dex.sub_totalBuffer dData orphanBuf
          let _ ← Market.add_rewardAccrued mData orphanBuf
          let _ ← Dex.add_totalRewards dData orphanBuf
        else if !noIns then
          Market.set_buffer mData 0
          let _ ← Dex.sub_totalBuffer dData orphanBuf
          let _ ← Market.add_insurance mData orphanBuf
          let _ ← Dex.add_totalInsurance dData orphanBuf
  have bufferFrame (noIns noReward : Bool) {u v : SvmState}
      (h : bufferTail noIns noReward u = .ok () v) : SweepFrame dData mData u v 0 := by
    unfold bufferTail at h
    step h into _, _, auth
    rw [pureZeroKeyCM _ _ _ _ auth] at h
    split at h
    · step h into amount, _, getBuffer
      rw [((Market.get_buffer_ok_iff ..).mp getBuffer).2] at h
      split at h
      · split at h
        · sweep_move h for amount by Market.read_after_set_buffer, Dex.read_after_sub_totalBuffer,
            Market.read_after_add_rewardAccrued, Dex.read_after_add_totalRewards using hd, hm, hDisj
        · split at h
          · sweep_move h for amount by Market.read_after_set_buffer, Dex.read_after_sub_totalBuffer,
              Market.read_after_add_insurance, Dex.read_after_add_totalInsurance using hd, hm, hDisj
          · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
            exact SweepFrame.refl _ _ _
      · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
        exact SweepFrame.refl _ _ _
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
      exact SweepFrame.refl _ _ _
  let resolvedTail (noIns noReward : Bool) : SolanaM Unit := do
    if (← Market.get_status mData) == STATUS_RESOLVED then
      Market.set_insFronted mData 0
      if !(!noIns) && !noReward then
        let orphanIns ← Market.get_insurance mData
        if orphanIns > 0 then
          Market.set_insurance mData 0
          let _ ← Dex.sub_totalInsurance dData orphanIns
          let _ ← Market.add_rewardAccrued mData orphanIns
          let _ ← Dex.add_totalRewards dData orphanIns
      bufferTail noIns noReward
  have finish (noIns noReward : Bool) {u : SvmState} (f : SweepFrame dData mData s u 0)
      (h : resolvedTail noIns noReward u = .ok () t) : SweepFrame dData mData s t 0 := by
    unfold resolvedTail at h
    getField h via Market.get_status_ok_iff
    split at h
    · step h into ⟨⟩, _, resetFronted
      obtain ⟨read, writes⟩ := Market.read_after_set_insFronted _ _ _ _ hm resetFronted
      have reset := SweepFrame.marketWrite hd hm hDisj (by decide) writes
        (read ▸ ⟨mktPres_refl _, (f.market.2.trans hIns0).symm⟩)
      have f := f.trans reset
      split at h
      · step h into amount, _, getInsurance
        rw [((Market.get_insurance_ok_iff ..).mp getInsurance).2] at h
        split at h
        · sweep_debit h for amount by Market.read_after_set_insurance, Dex.read_after_sub_totalInsurance
            using hd, hm, hDisj as debitFrame
          sweep_credit h for amount by Market.read_after_add_rewardAccrued, Dex.read_after_add_totalRewards
            using hd, hm, hDisj after debitFrame as credited
          simpa only [Int.add_zero] using (f.trans credited).trans (bufferFrame _ _ h)
        · simpa only [Int.add_zero] using f.trans (bufferFrame _ _ h)
      · simpa only [Int.add_zero] using f.trans (bufferFrame _ _ h)
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
      exact f
  unfold Percolator.Core.Kernels.sweepResolvedDust at hRun
  getField hRun via Market.get_totalPosPnl_ok_iff
  split at hRun
  · step hRun into noIns, _, insuranceAuth
    rw [pureZeroKeyCM _ _ _ _ insuranceAuth] at hRun
    step hRun into noReward, _, rewardRecipient
    rw [pureZeroKeyCM _ _ _ _ rewardRecipient] at hRun
    step hRun into amount, _, pool
    rw [((Market.get_realizedPool_ok_iff ..).mp pool).2] at hRun
    split at hRun
    · sweep_debit hRun for amount by Market.read_after_set_realizedPool, Dex.read_after_sub_totalResidual
        using hd, hm, hDisj as debitFrame
      by_cases ins : (!noIns) = true
      · rw [ite_eq_left ins] at hRun
        sweep_credit hRun for amount by Market.read_after_add_insurance, Dex.read_after_add_totalInsurance
          using hd, hm, hDisj after debitFrame as credited
        exact finish noIns noReward credited hRun
      · rw [ite_eq_right ins] at hRun
        by_cases reward : (!noReward) = true
        · rw [ite_eq_left reward] at hRun
          sweep_credit hRun for amount by Market.read_after_add_rewardAccrued, Dex.read_after_add_totalRewards
            using hd, hm, hDisj after debitFrame as credited
          exact finish noIns noReward credited hRun
        · rw [ite_eq_right reward] at hRun
          sweep_credit hRun for amount by Market.read_after_add_insurance, Dex.read_after_add_totalInsurance
            using hd, hm, hDisj after debitFrame as credited
          exact finish noIns noReward credited hRun
    · exact finish noIns noReward (SweepFrame.refl _ _ _) hRun
  · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hRun
    exact SweepFrame.refl _ _ _

private theorem mktGlobalInv_resolved {m' m : Market} {a d : UInt64} (h : MktGlobalInv m)
    (hL : m'.adlLong = m.adlLong) (hS : m'.adlShort = m.adlShort) (hF : m'.maxFrontBps = m.maxFrontBps)
    (hI : m'.insFronted = 0) (hN : m'.resolvedNum = if a < d then a else d) (hD : m'.resolvedDen = d) :
    MktGlobalInv m' := by
  refine ⟨hL ▸ h.1, hS ▸ h.2.1, hF ▸ h.2.2.1, Or.inr hI, fun _ => hI, fun _ => ?_⟩
  rw [hN, hD]
  split
  · exact UInt64.le_iff_toNat_le.mp (UInt64.le_of_lt ‹_›)
  · exact Nat.le_refl _

private theorem resolveMarket_frame {c metas signers ix p t}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.ResolveMarketAccs.Bundle c metas signers ix p, ∃ d m,
      c.accts b.dexKey = some d ∧ c.accts b.mktKey = some m ∧ IsDexAcct p d ∧ IsMktAcct p m ∧
      MemStackOr b.tx.sPre t (fun x => inSpan b.dexData Dex.size x ∨ inSpan b.mktData Market.size x) ∧
      DexPresFields (Dex.read t b.dexData) (dexOf d) ∧ MktKeep (Market.read t b.mktData) (mktOf m) := by
  unfold handleResolveMarket at run
  step run into ⟨_, _, _, _⟩, _, unpack
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl⟩ := Lifecycle.ResolveMarketAccs.unpack_sound bounds unpack
  have ni := b.allNonDup 0
  have nj := b.allNonDup 1
  step run into ⟨⟩, _, chkD
  obtain ⟨rfl, d, hd, hDOwn, sd, hDMag, vd⟩ := b.tx.lift_checkOwnedMagic ni (by decide) chkD
  step run into ⟨⟩, _, chkM
  obtain ⟨rfl, m, hm, hMOwn, sm, hMMag, vm⟩ := b.tx.lift_checkOwnedMagic nj (by decide) chkM
  have ds : Dex.size.toNat ≤ (b.tx.acct 0).data.size := acct_eq b.tx hd ▸ sd ▸ Nat.le_refl _
  have ms : Market.size.toNat ≤ (b.tx.acct 1).data.size := acct_eq b.tx hm ▸ sm ▸ Nat.le_refl _
  have dp := acct_eq b.tx hd ▸ Dex.readBytes_eq_read_pre b.tx ni ds
  have mp := acct_eq b.tx hm ▸ Market.readBytes_eq_read_pre b.tx nj ms
  have disj := b.tx.lift_disj_data (by decide : (0 : Fin 2) ≠ 1) ni nj ds ms
  getField run via Market.require_dex_ok_iff
  getField run via Market.get_status_ok_iff
  obtain ⟨_, run⟩ := bind_require_ok run
  getField run via Market.get_oiLong_ok_iff
  getField run via Market.get_oiShort_ok_iff
  getField run via Market.get_rawBasisLong_ok_iff
  getField run via Market.get_rawBasisShort_ok_iff
  getField run via Market.get_activeLegs_ok_iff
  obtain ⟨_, run⟩ := bind_require_ok run
  getField run via Market.get_realizedPool_ok_iff
  getField run via Market.get_totalPosPnl_ok_iff
  step run into ⟨⟩, s1, setNum
  step run into ⟨⟩, s2, setDen
  step run into ⟨⟩, s3, setStatus
  step run into ⟨⟩, s4, clearFront
  obtain ⟨rf1, w1⟩ := Market.read_after_set_resolvedNum _ _ _ _ vm setNum
  obtain ⟨rf2, w2⟩ := Market.read_after_set_resolvedDen _ _ _ _ vm setDen
  obtain ⟨rf3, w3⟩ := Market.read_after_set_status _ _ _ _ vm setStatus
  obtain ⟨rf4, w4⟩ := Market.read_after_set_insFronted _ _ _ _ vm clearFront
  have hFr : MemStackOr b.tx.sPre s4 (inSpan b.mktData Market.size) :=
    ((structMemWrites_within vm (by decide) w1).trans_same (structMemWrites_within vm (by decide) w2)).trans_same
      ((structMemWrites_within vm (by decide) w3).trans_same (structMemWrites_within vm (by decide) w4))
  rw [rf3, rf2, rf1] at rf4
  obtain ⟨hFrSw, hDexSw, hMktSw, hInsSw⟩ := sweepResolvedDust_pres vd vm disj (by rw [rf4]) run
  rw [rf4, ← mp] at hMktSw
  rw [Dex.read_eq_of_memStackOr vd hFr (fun _ hdx hmx => not_inSpan_of_spansDisjoint disj hmx hdx), ← dp] at hDexSw
  obtain ⟨hMag, -, hFront, hDex, hAdlL, hAdlS, hNum, hDen, hFrozen⟩ := hMktSw
  exact ⟨b, d, m, hd, hm, ⟨hDOwn, sd, hDMag⟩, ⟨hMOwn, sm, hMMag⟩, (hFr.weaken fun _ => Or.inr).trans_same hFrSw,
    hDexSw, hDex, hFrozen, hMag, fun h => mktGlobalInv_resolved h hAdlL hAdlS hFront hInsSw hNum hDen⟩

theorem resolveMarket_pres (w : TypedWorld) : HandlerPres w .resolveMarket :=
  pres_of_cpiFree (fun _ => by prove_cpi_free) fun _ _ _ _ _ hB hInv hRun => by
    obtain ⟨b, d, m, hd, hm, hDl, hMl, hMem, hDexF, hKeep⟩ := resolveMarket_frame hB hRun
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hMk, -⟩ := id hInv
    exact stepFacts_dexMkt hInv (b.allNonDup 0) (b.allNonDup 1) b.dex_writable b.mkt_writable hd hm hDl
      hMl.2.1 hMem hDexF fun _ hm' hO hS hR => dirtyOK_market hm hm' hO hS hMl (MktKeep.congr hR hKeep)
        (hMk _ _ hm hMl)

/-! ## 7. Op 2 `createMarket_pres` -/

local macro "peelPureCM " h:ident " using " pf:term : tactic =>
  `(tactic| (obtain ⟨_, _, $h:ident⟩ := bind_pureM_ok $pf $h:ident))

local macro "peelGuardCM " h:ident : tactic =>
  `(tactic| (obtain ⟨_, $h:ident⟩ := bind_require_ok $h:ident))

private theorem pureFundingCM (cfg : UInt64) : PureM (Percolator.Core.Kernels.checkFundingCfg cfg) := by
  unfold Percolator.Core.Kernels.checkFundingCfg
  apply PureM.ite <;> intro _
  · exact PureM.require _ _
  · exact PureM.pure _

private theorem splitWhenTwoCM {α : Type} {c : Prop} [Decidable c]
    {m n : SolanaM Unit} {k : Unit → SolanaM α} {s t : SvmState} {r : α}
    (h : (if c then (do
      m
      n >>= k) else k ()) s = .ok r t) :
    ∃ u, (if c then (do
      m
      n) else pure ()) s = .ok () u ∧ k () u = .ok r t := by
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
  have hi := slot_data_span ni (w := sz) (Nat.le_trans fit (Nat.le_add_right _ _))
  have hj := slot_subspan (off := ABI.accKeyOffset) (w := 32) nj (by
    simp [slotSize, ABI.accKeyOffset]
    omega)
  svm_disj

private def MarketInitFields (d : Pubkey) (long short : UInt64) (m : Market) : Prop :=
  m.magic = MAGIC_MARKET ∧ m.status = STATUS_ACTIVE ∧
  m.maxFrontBps.toNat ≤ BPS_DEN.toNat ∧ m.dex = d ∧
  m.adlLong = long ∧ m.adlShort = short ∧
  m.realizedPool = 0 ∧ m.insFronted = 0

private abbrev MktCreateFields (d : Pubkey) := MarketInitFields d ADL_ONE ADL_ONE

private theorem mktCreate_globalInv {d : Pubkey} {m : Market} (h : MktCreateFields d m) : MktGlobalInv m :=
  ⟨UInt64.le_of_eq h.2.2.2.2.1, UInt64.le_of_eq h.2.2.2.2.2.1, h.2.2.1, Or.inr h.2.2.2.2.2.2.2,
    fun _ => h.2.2.2.2.2.2.2, fun hs => absurd (hs.symm.trans h.2.1) (by decide)⟩

private theorem mktCreate_write_disj {mData off w : UInt64} {s1 s2 : SvmState} {d : Pubkey} {long short : UInt64}
    (vm : SpanValid mData Market.size) (hFit : off.toNat + w.toNat ≤ Market.size.toNat)
    (hDisj08 : off.toNat + w.toNat ≤ 0 ∨ 8 ≤ off.toNat)
    (hDisjDex : off.toNat + w.toNat ≤ 16 ∨ 48 ≤ off.toNat)
    (hDisjRp : off.toNat + w.toNat ≤ 176 ∨ 184 ≤ off.toNat)
    (hDisjAdl : off.toNat + w.toNat ≤ 240 ∨ 256 ≤ off.toNat)
    (hDisjIf : off.toNat + w.toNat ≤ 360 ∨ 368 ≤ off.toNat)
    (hw : StructMemWrites mData [⟨off, w⟩] s1 s2)
    (hPre : MarketInitFields d long short (Market.read s1 mData)) :
    MemStackOr s1 s2 (inSpan mData Market.size) ∧ MarketInitFields d long short (Market.read s2 mData) := by
  have fits : ∀ g ∈ ([⟨off, w⟩] : List FieldSpan), g.off.toNat + g.size.toNat ≤ Market.size.toNat := by
    intro g hg
    cases List.mem_singleton.mp hg
    exact hFit
  have separate {off' : UInt64} {size : Nat}
      (h : off'.toNat + size ≤ off.toNat ∨ off.toNat + w.toNat ≤ off'.toNat) :
      ∀ g ∈ ([⟨off, w⟩] : List FieldSpan), off'.toNat + size ≤ g.off.toNat ∨
        g.off.toNat + g.size.toNat ≤ off'.toNat := by
    intro g hg
    cases List.mem_singleton.mp hg
    exact h
  have e : Market.magicOff.toNat = 0 ∧ Market.statusOff.toNat = 4 ∧ Market.maxFrontBpsOff.toNat = 6 ∧
      Market.dexOff.toNat = 16 ∧ Market.adlLongOff.toNat = 240 ∧ Market.adlShortOff.toNat = 248 ∧
      Market.realizedPoolOff.toNat = 176 ∧ Market.insFrontedOff.toNat = 360 := by decide
  obtain ⟨magic, status, front, dex, adlL, adlS, pool, fronted⟩ := hPre
  refine ⟨structMemWrites_within vm hFit hw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hw.readU32_of_disj vm (off := Market.magicOff) (by decide) fits (separate (by omega))).trans magic
  · exact (hw.readU8_of_disj vm (off := Market.statusOff) (by decide) fits (separate (by omega))).trans status
  · exact (congrArg UInt16.toNat (hw.readU16_of_disj vm (off := Market.maxFrontBpsOff) (by decide) fits
      (separate (by omega)))).symm ▸ front
  · exact (hw.readPubkey_of_disj vm (off := Market.dexOff) (by decide) fits (separate (by omega))).trans dex
  · exact (hw.readU64_of_disj vm (off := Market.adlLongOff) (by decide) fits (separate (by omega))).trans adlL
  · exact (hw.readU64_of_disj vm (off := Market.adlShortOff) (by decide) fits (separate (by omega))).trans adlS
  · exact (hw.readU64_of_disj vm (off := Market.realizedPoolOff) (by decide) fits
      (separate (by omega))).trans pool
  · exact (hw.readU64_of_disj vm (off := Market.insFrontedOff) (by decide) fits
      (separate (by omega))).trans fronted

private theorem marketInit_transport {d : Pubkey} {long short : UInt64} {m m' : Market}
    (h : m' = m) (hm : MarketInitFields d long short m) : MarketInitFields d long short m' := h ▸ hm

local macro "market_store " h:ident " via " setter:ident " in " span:ident " keeping " frame:ident ", "
    facts:ident : tactic =>
  `(tactic| (
    step $h into ⟨⟩, next, write
    obtain ⟨readback, writes⟩ := $setter _ _ _ _ $span write
    have updated := MemStackOr.trans_same $frame (structMemWrites_within $span (by decide) writes)
    have $facts := marketInit_transport readback (by exact $facts)
    have $frame := updated))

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
  have f0 : MemStackOr s s0 (inSpan mData Market.size) := structMemWrites_within vm (by decide) w0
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
  have hdK4 : readPubkey s4 dexKeyPtr = d :=
    (readPubkey_eq_of_memStackOr_span vdex (spansDisjoint_symm hdDisj) f4).trans hdKey
  have f5 := f4.trans_same (structMemWrites_within vm (by decide) wm5)
  have facts : MarketInitFields d 0 0 (Market.read s5 mData) := by
    rw [rm5, rm4, rm3, rm2, rm1, hdK4]
    exact ⟨rfl, rfl, hFront, rfl, h64 Market.adlLongOff (by decide), h64 Market.adlShortOff (by decide),
      hRp0, hIf0⟩
  have copy {off src : UInt64} {sa sb : SvmState}
      (fit : off.toNat + 32 ≤ Market.size.toNat)
      (low : 8 ≤ off.toNat) (dex : off.toNat + 32 ≤ 16 ∨ 48 ≤ off.toNat)
      (pool : off.toNat + 32 ≤ 176 ∨ 184 ≤ off.toNat)
      (adl : off.toNat + 32 ≤ 240 ∨ 256 ≤ off.toNat)
      (fronted : off.toNat + 32 ≤ 360 ∨ 368 ≤ off.toNat)
      {long short} (pre : MarketInitFields d long short (Market.read sa mData))
      (h : pubkeyCopy (mData + off) src sa = .ok () sb) := by
    exact mktCreate_write_disj (w := 32) vm fit (Or.inr low) dex pool adl fronted
      (StructMemWrites.pubkeyCopy (vm.field_noWrap fit).2.1 h) pre
  step run into ⟨⟩, s6, hOracle
  obtain ⟨f6, facts⟩ := copy (off := Market.oracleAuthOff)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) facts hOracle
  step run into ⟨⟩, s7, hMark
  obtain ⟨rm7, wm7⟩ := Market.read_after_set_markPrice _ _ _ _ vm hMark
  have facts : MarketInitFields d 0 0 (Market.read s7 mData) := marketInit_transport rm7 facts
  have frame := (f5.trans_same f6).trans_same (structMemWrites_within vm (by decide) wm7)
  have hSp7 : s7.stackSp = s.stackSp := by
    cases hMag
    cases hSt
    cases hFb
    cases hId
    cases hMark
    exact (PeelFrameAuto.pubkeyCopy_stackSp hOracle).trans ((PeelFrameAuto.pubkeyCopy_stackSp hDexC).trans hSp0)
  step run into clkSlot, sClk, hClk
  have hClk0 : getClockSlotWithErr Err.invalidAccountData s7 = .ok clkSlot sClk := by
    simpa only [Percolator.Core.Kernels.getClockSlot, getClockSlotWithErr, getClock, loadU64, u64_add_0] using hClk
  have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have ⟨_, _, _, _, _, hClkOut⟩ := getClockSlotWithErr_ok_spec
    (hSp7 ▸ hSpLo) (hSp7 ▸ Nat.lt_of_le_of_lt hSpHi hSep) (hSp7 ▸ hSpAlign) hClk0
  have fClk : MemStackOr s7 sClk (fun _ => False) := by
    intro x hx
    apply hClkOut x
    intro hIn
    apply hx (Or.inl ?_)
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have hLo : 40 ≤ s7.stackSp.toNat := hSp7 ▸ by omega
    unfold inSpan at hIn
    rw [u64_sub_toNat_noWrap (by omega), h40, hSp7] at hIn
    omega
  have facts : MarketInitFields d 0 0 (Market.read sClk mData) := by
    rwa [Market.read_eq_of_memStackOr vm fClk (fun _ _ h => h.elim)]
  have frame := frame.trans_same (fClk.weaken fun _ h => h.elim)
  market_store run via Market.read_after_set_lastOracleSlot in vm keeping frame, facts
  market_store run via Market.read_after_set_maxStaleness in vm keeping frame, facts
  market_store run via Market.read_after_set_imBps in vm keeping frame, facts
  market_store run via Market.read_after_set_mmBps in vm keeping frame, facts
  market_store run via Market.read_after_set_liqFeeBps in vm keeping frame, facts
  market_store run via Market.read_after_set_tradeFeeBps in vm keeping frame, facts
  market_store run via Market.read_after_set_maxMoveBps in vm keeping frame, facts
  market_store run via Market.read_after_set_maxOi in vm keeping frame, facts
  step run into ⟨⟩, _, setLong
  obtain ⟨rl, fl⟩ := Market.read_after_set_adlLong _ _ _ _ vm setLong
  step run into ⟨⟩, sa, setShort
  obtain ⟨rs, fs⟩ := Market.read_after_set_adlShort _ _ _ _ vm setShort
  have facts : MktCreateFields d (Market.read sa mData) := by
    rw [rs, rl]
    exact ⟨facts.1, facts.2.1, facts.2.2.1, facts.2.2.2.1,
      rfl, rfl, facts.2.2.2.2.2.2.1, facts.2.2.2.2.2.2.2⟩
  have frame := (frame.trans_same (structMemWrites_within vm (by decide) fl)).trans_same
    (structMemWrites_within vm (by decide) fs)
  market_store run via Market.read_after_set_kLong in vm keeping frame, facts
  market_store run via Market.read_after_set_kShort in vm keeping frame, facts
  market_store run via Market.read_after_set_minMm in vm keeping frame, facts
  have optional {cond : Prop} [Decidable cond] {off src : UInt64} {u v : SvmState}
      (fit : off.toNat + 32 ≤ Market.size.toNat)
      (low : 8 ≤ off.toNat) (dex : off.toNat + 32 ≤ 16 ∨ 48 ≤ off.toNat)
      (pool : off.toNat + 32 ≤ 176 ∨ 184 ≤ off.toNat)
      (adl : off.toNat + 32 ≤ 240 ∨ 256 ≤ off.toNat)
      (fronted : off.toNat + 32 ≤ 360 ∨ 368 ≤ off.toNat)
      (pre : MktCreateFields d (Market.read u mData))
      (h : (if cond then pubkeyCopy (mData + off) src else pure ()) u = .ok () v) :
      MemStackOr u v (inSpan mData Market.size) ∧ MktCreateFields d (Market.read v mData) := by
    split at h
    · exact copy fit low dex pool adl fronted pre h
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
      exact ⟨MemStackOr.refl _ _, pre⟩
  obtain ⟨_, rewardRecipient, run⟩ := Percolator.Verify.KernelSpecs.do_if_jp_ok run
  obtain ⟨f, facts⟩ := optional (off := Market.rewardRecipientOff)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) facts rewardRecipient
  have frame := frame.trans_same f
  market_store run via Market.read_after_set_fundingCfg in vm keeping frame, facts
  obtain ⟨_, insuranceAuth, run⟩ := Percolator.Verify.KernelSpecs.do_if_jp_ok run
  obtain ⟨f, facts⟩ := optional (off := Market.insuranceAuthOff)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) facts insuranceAuth
  obtain ⟨g, facts⟩ := optional (off := Market.bufferAuthOff)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) facts run
  exact ⟨(frame.trans_same f).trans_same g, facts⟩

private theorem createMarket_frame {c metas signers ix p t}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.CreateMarketAccs.Bundle c metas signers ix p, ∃ d oldM,
      c.accts b.dexKey = some d ∧ c.accts b.mktKey = some oldM ∧ IsDexAcct p d ∧
      oldM.data.size = Market.size.toNat ∧ (mktOf oldM).magic = 0 ∧
      metaIsWritable metas b.dexKey = true ∧ metaIsWritable metas b.mktKey = true ∧
      MemStackOr b.tx.sPre t (fun x => inSpan b.dexData Dex.size x ∨ inSpan b.mktData Market.size x) ∧
      DexPresFields (Dex.read t b.dexData) (dexOf d) ∧ MktCreateFields b.dexKey (Market.read t b.mktData) := by
  unfold handleCreateMarket at run
  step run into ⟨_, _, _, _, _, _⟩, _, unpack
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.CreateMarketAccs.unpack_sound bounds unpack
  let i : Fin 4 := 0
  let j : Fin 4 := 1
  have ni := b.allNonDup i
  have nj := b.allNonDup j
  peelGuardCM run
  step run into ⟨⟩, _, hWrtD
  obtain ⟨hWrtDC, rfl⟩ := b.tx.lift_checkWritable ni hWrtD
  step run into ⟨⟩, _, chkD
  obtain ⟨rfl, d, hd, hDOwn, sd, hDMag, vd⟩ := b.tx.lift_checkOwnedMagic ni (by decide) chkD
  step run into ⟨⟩, _, chkM
  obtain ⟨rfl, hWrtM, oldM, hm, -, sm, hOldMMag, vm⟩ := fresh_slot b.tx nj (by decide) chkM
  step run into ⟨⟩, _, matchMint
  obtain ⟨_, rfl⟩ := (Dex.require_quoteMint_ok_iff ..).mp matchMint
  repeat (peelPureCM run using (PureM.loadU64 _ _))
  obtain ⟨_, f, cfg, run⟩ := Percolator.Verify.KernelSpecs.do_if_val_jp_ok run
  obtain rfl : f = b.tx.sPre := by
    split at cfg
    · exact (loadU64_ok_iff ..).mp cfg |>.2
    · exact (pure_ok_iff ..).mp cfg |>.2
  obtain ⟨maxFrontBps, bps, front, run⟩ := Percolator.Verify.KernelSpecs.do_if_val_jp_ok run
  obtain rfl : bps = b.tx.sPre := by
    split at front
    · exact (loadU16_ok_iff ..).mp front |>.2
    · exact (pure_ok_iff ..).mp front |>.2
  peelGuardCM run
  obtain ⟨hFront, run⟩ := bind_require_ok run
  obtain ⟨sFee, fees, run⟩ := splitWhenTwoCM run
  obtain rfl : sFee = b.tx.sPre := by
    split at fees
    · obtain ⟨_, fees⟩ := bind_require_ok fees
      exact (require_ok_iff ..).mp fees |>.2
    · exact (pure_ok_iff ..).mp fees |>.2
  repeat (peelGuardCM run)
  peelPureCM run using (PureM.checkedAdd64 _ _)
  peelPureCM run using (PureM.checkedAdd64 _ _)
  repeat (peelGuardCM run)
  peelPureCM run using (pureFundingCM _)
  step run into _, mid, mul
  peelGuardCM run
  getField run via Dex.get_nextMarketId_ok_iff
  obtain ⟨⟨_, _⟩, run⟩ := bind_checkedAdd64_ok run
  step run into ⟨⟩, u, setId
  have hSpPre : b.tx.sPre.stackSp = STACK_MEM_HI := rfl
  have ⟨_, _, hMidSp, hMulMem⟩ := Math.mulDiv64Ceil_ok_spec _ _ _ _ _ _ (hSpPre ▸ by decide) mul
  have memMid : MemStackOr b.tx.sPre mid (fun _ => False) := fun x hx => hMulMem x (Or.inr
    (UInt64.le_iff_toNat_le.mpr (by
      have h0 : ¬ x.toNat < STACK_MEM_HI.toNat := fun hn => hx (Or.inl hn)
      have := congrArg UInt64.toNat hSpPre
      omega)))
  have ds : Dex.size.toNat ≤ (b.tx.acct i).data.size := acct_eq b.tx hd ▸ sd ▸ Nat.le_refl _
  have ms : Market.size.toNat ≤ (b.tx.acct j).data.size := acct_eq b.tx hm ▸ sm ▸ Nat.le_refl _
  have dp := acct_eq b.tx hd ▸ Dex.readBytes_eq_read_pre b.tx ni ds
  have disj := b.tx.lift_disj_data (by decide : i ≠ j) ni nj ds ms
  obtain ⟨rSet, wSet⟩ := Dex.read_after_set_nextMarketId _ _ _ _ vd setId
  have fId := (memMid.weaken fun _ h => h.elim).trans_same (structMemWrites_within vd (by decide) wSet)
  have hDexU : DexPresFields (Dex.read u (b.tx.dataPtr i.val)) (dexOf d) := by
    rw [rSet, Dex.read_eq_of_memStackOr vd memMid (fun _ _ => id), ← dp]
    exact ⟨rfl, rfl, rfl, rfl, Iff.rfl⟩
  have hUSp : 41 ≤ u.stackSp.toNat ∧ u.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ u.stackSp.toNat % 8 = 0 := by
    have hSetSp : u.stackSp = mid.stackSp := by
      cases setId
      rfl
    rw [hSetSp]
    rcases hMidSp with h | h <;> rw [h, hSpPre] <;> decide
  have hdKeyU : readPubkey u (AccountView.keyPtr (b.tx.slotPtr i.val)) = b.tx.key i := by
    have hiI := b.tx.slot_info ni
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    have hKDisj : spansDisjoint (b.tx.dataPtr i.val) Dex.size (AccountView.keyPtr (b.tx.slotPtr i.val)) 32 := by
      unfold spansDisjoint AccountView.keyPtr TxSlotBundle.dataPtr AccountView.dataPtr
      rw [u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)]
      omega
    rw [readPubkey_eq_of_memStackOr_span (b.tx.keyPtr_spanValid ni) (spansDisjoint_symm hKDisj) fId]
    exact b.tx.lift_read_keyPtr ni
  have ⟨fMkt, hMktC⟩ := createMarket_initMkt_tail vm (b.tx.keyPtr_spanValid ni)
    (dataKeyDisjCM b.tx (by decide : i ≠ j) nj ni ms) hdKeyU
    (UInt64.le_iff_toNat_le.mp (of_decide_eq_true hFront)) hUSp.1 hUSp.2.1 hUSp.2.2 run
  refine ⟨b, d, oldM, hd, hm, ⟨hDOwn, sd, hDMag⟩, sm, hOldMMag, hWrtDC, hWrtM,
    (fId.weaken fun _ => Or.inl).trans_same (fMkt.weaken fun _ => Or.inr), ?_, hMktC⟩
  show DexPresFields (Dex.read t (b.tx.dataPtr i.val)) (dexOf d)
  rwa [Dex.read_eq_of_memStackOr vd fMkt fun _ hdx hmx =>
    not_inSpan_of_spansDisjoint (spansDisjoint_symm disj) hdx hmx]

theorem createMarket_pres (w : TypedWorld) : HandlerPres w .createMarket :=
  pres_of_cpiFree (fun _ => by prove_cpi_free) fun _ _ _ _ _ hB hInv hRun => by
    obtain ⟨b, d, oldM, hd, hm, hDl, sm, hMag0, hDWrt, hMWrt, hMem, hDexF, hMktC⟩ := createMarket_frame hB hRun
    exact stepFacts_dexMkt hInv (b.allNonDup 0) (b.allNonDup 1) hDWrt hMWrt hd hm hDl sm hMem hDexF
      fun _ hm' _ hS hR => dirtyOK_of hm hm' (fun _ _ => hR ▸ mktCreate_globalInv hMktC)
        (absurd · (not_pfl (hS.trans sm))) (fun h => absurd (h.2.2.symm.trans hMag0) (by decide))
        (absurd · (not_retired hMag0))

/-! ## 8. Op 0 `initDex_pres` (system transfer / allocate / assign and token `InitializeAccount3` CPIs) -/

private theorem pureM_unpack_initDex (i : Ptr) : PureM (Lifecycle.InitDexAccs.unpack i) := by
  unfold Lifecycle.InitDexAccs.unpack LeanSVM.Verify.unpack6
  exact PureM.bind (PureM.parseStrict6 i _) fun _ => PureM.pure _

private theorem pureUninitCM (a : AccountView) (e : UInt64) : PureM (checkUninitErr a e) := by
  unfold checkUninitErr checkMagic
  exact PureM.bind (PureM.readDataU32 a 0) fun _ => PureM.require _ _

private theorem pureM_coreTokenProg (a : AccountView) :
    PureM (Percolator.Core.Kernels.checkTokenProg a) := by
  unfold Percolator.Core.Kernels.checkTokenProg
  exact PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.require _ _) fun _ =>
    PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.require _ _) fun _ =>
    PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.require _ _) fun _ =>
    PureM.bind (PureM.loadU64 _ _) fun _ => PureM.require _ _

private theorem core_checkTokenProg_ok {tokProg : AccountView} {s s' : SvmState}
    (h : Percolator.Core.Kernels.checkTokenProg tokProg s = .ok () s') :
    accKey s tokProg = splTokenProgId ∧ s' = s := by
  unfold Percolator.Core.Kernels.checkTokenProg at h
  unfold accKey readPubkey splTokenProgId
  simp only [bind_ok_iff, loadU64_ok_iff, require_ok_iff, beq_iff_eq] at h
  rcases h with ⟨w0, s1, ⟨hw0, rfl⟩, _, s2, ⟨h0, rfl⟩, w1, s3, ⟨hw1, rfl⟩, _, s4, ⟨h1, rfl⟩,
                 w2, s5, ⟨hw2, rfl⟩, _, s6, ⟨h2, rfl⟩, w3, s7, ⟨hw3, rfl⟩, h3, rfl⟩
  rw [u64_add_0] at hw0
  rw [← hw0, ← hw1, ← hw2, ← hw3, h0, h1, h2, h3]
  exact ⟨rfl, rfl⟩

private theorem readPubkey_eq_of_mem_eq {sa sb : SvmState} (h : sa.mem = sb.mem) (p : Ptr) :
    readPubkey sa p = readPubkey sb p := by
  unfold readPubkey SvmState.readU64 SvmState.readU32
  rw [h]

local macro "peelPureID " h:ident " using " pf:term : tactic =>
  `(tactic| (
    rw [bind_ok_iff] at $h:ident
    obtain ⟨_, _, hTmpID, $h:ident⟩ := $h:ident
    rw [PureM.eq_state $pf hTmpID] at $h:ident))

local macro "peelReqID " h:ident : tactic =>
  `(tactic| (
    rw [bind_ok_iff] at $h:ident
    obtain ⟨_, _, hTmpReqID, $h:ident⟩ := $h:ident
    rw [((require_ok_iff ..).mp hTmpReqID).2] at $h:ident))

private theorem withinSlot_full {c metas signers ix p n} {b : TxSlotBundle c metas signers ix p n}
    {i : Fin n} {base size x : Ptr} (h : WithinSlot b i base size) (hx : inSpan base size x) :
    inSlotFull (b.slotPtr i.val) (b.acct i).data.size x := by
  unfold WithinSlot slotSize inSpan inSlotFull inSpanNat at *
  omega

private theorem initDex_genesis_frame {base mint vault : Ptr} {bump decimals freeze : UInt8}
    {s t : SvmState} (hv : SpanValid base Dex.size)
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
  have w {off width : UInt64} {sa sb : SvmState} (fit : off.toNat + width.toNat ≤ Dex.size.toNat)
      (h : StructMemWrites base [⟨off, width⟩] sa sb) := structMemWrites_within hv fit h
  step run into ⟨⟩, s0, h0
  step run into ⟨⟩, s1, h1
  step run into ⟨⟩, s2, h2
  step run into ⟨⟩, s3, h3
  step run into ⟨⟩, s4, h4
  step run into ⟨⟩, s5, h5
  step run into ⟨⟩, s6, h6
  exact (w (by decide) (zeroInit_all_zero_fields _ _ hv (by decide) h0).1).trans_same <|
    (w (by decide) (Dex.read_after_set_magic _ _ _ _ hv h1).2).trans_same <|
    (w (by decide) (Dex.read_after_set_vaultBump _ _ _ _ hv h2).2).trans_same <|
    (w (by decide) (Dex.read_after_set_decimals _ _ _ _ hv h3).2).trans_same <|
    (w (by decide) (Dex.read_after_set_allowFreeze _ _ _ _ hv h4).2).trans_same <|
    (w (by decide) (StructMemWrites.pubkeyCopy (off := Dex.quoteMintOff)
      (hv.field_noWrap (by decide)).2.1 h5)).trans_same <|
    (w (by decide) (StructMemWrites.pubkeyCopy (off := Dex.vaultPdaOff)
      (hv.field_noWrap (by decide)).2.1 h6)).trans_same
    (w (by decide) (Dex.read_after_set_nextMarketId _ _ _ _ hv run).2)

theorem initDex_pres (w : TypedWorld) : HandlerPres w .initDex := by
  intro c metas signers ix hCpi sPost hB hInv hPol _ hRun
  let s0 := serializeTxWithCpi c metas signers ix w.progId hCpi
  change handleInitDex ACC_MEM_LO s0 = .ok () sPost at hRun
  have hs0Def : { s0 with cpiHandler := defaultCpiHandler } = serializeTx c metas signers ix w.progId :=
    serializeTxWithCpi_default c metas signers ix w.progId
  unfold handleInitDex at hRun
  step hRun into ⟨_, _, _, _, _, _, _, _⟩, sUnp, hUnp
  have hsUnp := PureM.eq_state (pureM_unpack_initDex _) hUnp
  have hUnp0 := (show CpiHandlerFree (Lifecycle.InitDexAccs.unpack ACC_MEM_LO) by prove_cpi_free)
    defaultCpiHandler s0 sUnp _ hUnp
  rw [hsUnp, hs0Def] at hUnp0
  obtain ⟨_, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.InitDexAccs.unpack_sound hB hUnp0
  rw [hsUnp] at hRun
  have hs0PreMem : s0.mem = b.tx.sPre.mem := serializeTxWithCpi_mem c metas signers ix w.progId hCpi
  have hs0Cpi : s0.cpiHandler = hCpi := rfl
  have hs0Sp : s0.stackSp = STACK_MEM_HI := rfl
  have nd := b.allNonDup
  let d : Fin 6 := 0
  let a : Fin 6 := 1
  let m : Fin 6 := 2
  let v : Fin 6 := 3
  let tk : Fin 6 := 4
  let sy : Fin 6 := 5
  peelReqID hRun
  peelPureID hRun using (PureM.requireSigner _)
  step hRun into ⟨⟩, sWV, hWV
  obtain rfl := PureM.eq_state (PureM.requireWritable _) hWV
  have hWVPre := (show CpiHandlerFree (AccountView.requireWritable (b.tx.slotPtr 3)) by prove_cpi_free)
    defaultCpiHandler s0 s0 () hWV
  rw [hs0Def] at hWVPre
  have hWrtV : metaIsWritable metas b.vaultPdaKey = true := (b.tx.lift_checkWritable (nd v) hWVPre).1
  peelPureID hRun using (PureM.isSigner _)
  peelReqID hRun
  step hRun into ⟨⟩, sFD, hFD
  obtain rfl := PureM.eq_state (PureM.bind (PureM.requireWritable _) fun _ =>
    PureM.bind (pureOwnedCM _ _ _) fun _ => pureUninitCM _ _) hFD
  have hFDPre := (show CpiHandlerFree (AccountView.requireWritable (b.tx.slotPtr 0) >>= fun _ =>
    checkOwned (b.tx.slotPtr 0) b.tx.progIdPtr Dex.size >>= fun _ => checkUninitErr (b.tx.slotPtr 0)) by
      prove_cpi_free) defaultCpiHandler s0 s0 () hFD
  rw [hs0Def] at hFDPre
  obtain ⟨-, hWrtD, oldD, hd, hDOwn, sd, hOldDMag, vd⟩ := fresh_slot b.tx (nd d) (by decide) hFDPre
  step hRun into ⟨⟩, sCT, hCT
  obtain rfl := PureM.eq_state (pureM_coreTokenProg _) hCT
  have hK0 (i : Fin 6) : readPubkey s0 (AccountView.keyPtr (b.tx.slotPtr i.val)) = b.tx.key i :=
    (readPubkey_eq_of_mem_eq hs0PreMem _).trans (b.tx.lift_read_keyPtr (nd i))
  have hTokKey : b.tx.key tk = splTokenProgId := (hK0 tk).symm.trans (core_checkTokenProg_ok hCT).1
  step hRun into ⟨⟩, sCS, hCS
  obtain rfl := PureM.eq_state (PureM_checkSystemProgWithErr _ PErr.invalidSysProg) hCS
  have hSysIdS0 : accKey s0 (b.tx.slotPtr 5) = systemProgId :=
    ((checkSystemProgWithErr_ok_iff _ PErr.invalidSysProg _ _).mp hCS).1
  have hSysKey : b.tx.key sy = systemProgId := (hK0 sy).symm.trans hSysIdS0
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
  obtain rfl : sFrz = s0 := by
    split at hFrz
    · exact ((require_ok_iff ..).mp hFrz).2
    · exact ((pure_ok_iff ..).mp hFrz).2
  peelPureID hRun using (PureM.lamports _)
  obtain ⟨s1, hTr, hRun⟩ := Percolator.Verify.KernelSpecs.do_if_jp_ok hRun
  have hSysI := b.tx.slot_info (nd sy)
  have hAdmI := b.tx.slot_info (nd a)
  have hVaultI := b.tx.slot_info (nd v)
  have hTokI := b.tx.slot_info (nd tk)
  have hDexI := b.tx.slot_info (nd d)
  rw [show sy.val = 5 from rfl] at hSysI
  rw [show a.val = 1 from rfl] at hAdmI
  rw [show v.val = 3 from rfl] at hVaultI
  rw [show tk.val = 4 from rfl] at hTokI
  rw [show d.val = 0 from rfl] at hDexI
  have hMax10240 : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hKeyOff : ABI.accKeyOffset.toNat = 8 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have h200 : (200 : UInt64).toNat = 200 := rfl
  have h224 : (224 : UInt64).toNat = 224 := rfl
  have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hNdA := nd a
  have hNdV := nd v
  have hLamA := slot_subspan (off := ABI.accLamportsOffset) (w := 8) hNdA (by
    simp [slotSize, ABI.accLamportsOffset]
    omega)
  have hLamV := slot_subspan (off := ABI.accLamportsOffset) (w := 8) hNdV (by
    simp [slotSize, ABI.accLamportsOffset]
    omega)
  have hDisjAdmV : spansDisjoint (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8
      (b.tx.slotPtr 3 + ABI.accLamportsOffset) 8 := by
    change spansDisjoint (b.tx.slotPtr a.val + ABI.accLamportsOffset) 8
      (b.tx.slotPtr v.val + ABI.accLamportsOffset) 8
    svm_disj
  obtain ⟨hMem1, hH1, hSp1⟩ : MemStackOr b.tx.sPre s1 (fun x =>
        inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
        inSpan (b.tx.slotPtr 3 + ABI.accLamportsOffset) 8 x) ∧
      s1.cpiHandler = hCpi ∧ (s1.stackSp = STACK_MEM_HI ∨ s1.stackSp = STACK_MEM_HI - 200) := by
    split at hTr
    · obtain ⟨hSp1, hH1, -, -, -, -, -, -, -, -, -, hMem1⟩ :=
        systemTransfer_ok hPol hs0Cpi (hs0Sp ▸ by decide) (hs0Sp ▸ Nat.le_refl _)
          hSysI.1 (by omega) hSysIdS0 hAdmI.1 (by omega) hVaultI.1 (by omega) hDisjAdmV hTr
      exact ⟨fun x hx => (hMem1 x hx).trans (congrFun hs0PreMem x), hH1.trans hs0Cpi, Or.inr (hSp1.trans
        (congrArg (· - 200) hs0Sp))⟩
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hTr
      exact ⟨fun x _ => congrFun hs0PreMem x, hs0Cpi, Or.inl hs0Sp⟩
  have hSp1Lo : 201 ≤ s1.stackSp.toNat := by
    rcases hSp1 with h | h <;> rw [h] <;> decide
  have hSp1Hi : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rcases hSp1 with h | h <;> rw [h] <;> decide
  have hStkHiEq : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hSp1Ge : STACK_MEM_HI.toNat - 200 ≤ s1.stackSp.toNat := by
    rcases hSp1 with h | h <;> rw [h, hStkHiEq] <;> decide
  have hSysId1 : accKey s1 (b.tx.slotPtr 5) = systemProgId := by
    have hK5 : readPubkey s1 (AccountView.keyPtr (b.tx.slotPtr sy.val)) =
        readPubkey b.tx.sPre (AccountView.keyPtr (b.tx.slotPtr sy.val)) := by
      have hNdSys := nd sy
      have hk5 := b.tx.keyPtr_spanValid hNdSys
      change MemStackOr b.tx.sPre s1 (fun x =>
        inSpan (b.tx.slotPtr a.val + ABI.accLamportsOffset) 8 x ∨
        inSpan (b.tx.slotPtr v.val + ABI.accLamportsOffset) 8 x) at hMem1
      svm_frame
    exact hK5.trans ((readPubkey_eq_of_mem_eq hs0PreMem _).symm.trans hSysIdS0)
  have hDexKP0 : (AccountView.keyPtr (b.tx.slotPtr 0)).toNat = (b.tx.slotPtr 0).toNat + ABI.accKeyOffset.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hTokKP4 : (AccountView.keyPtr (b.tx.slotPtr 4)).toNat = (b.tx.slotPtr 4).toNat + ABI.accKeyOffset.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hVaultKP3 : (AccountView.keyPtr (b.tx.slotPtr 3)).toNat = (b.tx.slotPtr 3).toNat + ABI.accKeyOffset.toNat :=
    u64_add_toNat_noWrap (by omega)
  step hRun into ⟨⟩, s2, hAlloc
  obtain ⟨hSp2, -, hH2, -, -, hDL1, -, -, -, -, -, hMem2⟩ :=
    systemAllocateSigned_memStackOr hPol hH1 hSp1Lo hSp1Hi hSysI.1 (by omega) hSysId1 hVaultI.1 (by omega)
      (by omega) (by omega) hAlloc
  have hLenV := slot_subspan (off := ABI.accDataLenOffset) (w := 8) hNdV (by
    simp [slotSize, ABI.accDataLenOffset]
    omega)
  have hVaultPreSz0 : (b.tx.acct v).data.size = 0 := by
    have hHeader : SpanValid (b.tx.slotPtr v.val) 88 := FrameAuto.slot_spanValid (slot_base_span (by
      simp [slotSize]
      omega)) hNdV
    have hLenValid := FrameAuto.slot_spanValid hLenV hNdV
    have hDLPre : s1.readU64 (b.tx.slotPtr v.val + ABI.accDataLenOffset) =
        b.tx.sPre.readU64 (b.tx.slotPtr v.val + ABI.accDataLenOffset) := by
      change MemStackOr b.tx.sPre s1 (fun x =>
        inSpan (b.tx.slotPtr a.val + ABI.accLamportsOffset) 8 x ∨
        inSpan (b.tx.slotPtr v.val + ABI.accLamportsOffset) 8 x) at hMem1
      svm_frame
    have hVal0 : UInt64.ofNat (b.tx.acct v).data.size = 0 := by
      rw [← (b.tx.slot_info hNdV).2.2.2.2.2.2.1, ← hDLPre]
      exact hDL1
    have := congrArg UInt64.toNat hVal0
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
  let LV : UInt64 → Prop := fun x => inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨ b.tx.inDirtySlots [3] x
  have hStep {s s' : SvmState} (h : MemStackOr b.tx.sPre s LV) (h' : MemStackOr s s' (b.tx.inDirtySlots [3])) :
      MemStackOr b.tx.sPre s' LV := (h.trans h').weaken fun _ hx => hx.elim (fun h => h.elim Or.inl Or.inr) Or.inr
  have hMem2Dirty : MemStackOr b.tx.sPre s2 LV :=
    (hMem1.trans_union (hMem2.weaken fun x hx => (⟨v, by decide, hNdV, hx.elim (withinSlot_full hLenV)
      (withinSlot_full (slot_data_span (w := 165) hNdV (by simp [ABI.maxPermittedDataIncrease])))⟩ :
        b.tx.inDirtySlots [3] x))).weaken fun _ hx => by
      rcases hx with (ha | hv) | hData
      · exact Or.inl ha
      · exact Or.inr ⟨v, by decide, hNdV, withinSlot_full hLamV hv⟩
      · exact Or.inr hData
  have hSlots {s : SvmState} {l : List Nat} (hl : ∀ i ∈ [3], i ∈ l) (h1 : 1 ∈ l)
      (h : MemStackOr b.tx.sPre s LV) : MemStackOr b.tx.sPre s (b.tx.inDirtySlots l) :=
    h.weaken fun _ hx => hx.elim (fun ha => ⟨a, h1, hNdA, withinSlot_full hLamA ha⟩)
      fun ⟨i, hi, nd, hp⟩ => ⟨i, hl _ hi, nd, hp⟩
  have hSp2v : s2.stackSp.toNat = s1.stackSp.toNat - 200 := by rw [hSp2, u64_sub_toNat_noWrap (by omega), h200]
  step hRun into ⟨⟩, s3, hAssign
  have ⟨hSp3, _, hH3, _, _, _, hMem3, _⟩ :=
    b.tx.systemAssignSigned_bundle_frame hPol (nd sy) (nd v) hSysKey
      (hSlots (l := [1, 3]) (by simp) (by simp) hMem2Dirty) (by decide) (hH2.trans hH1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hAssign
  have hMem3Dirty := hStep hMem2Dirty hMem3
  have hSp3v : s3.stackSp.toNat = s2.stackSp.toNat - 224 := by rw [hSp3, u64_sub_toNat_noWrap (by omega), h224]
  step hRun into ⟨⟩, s4, hInit3
  have ⟨_, _, _, _, _, hDL4, _, _, _, _, _, _, hMem4, h4Slots⟩ :=
    b.tx.tokenInitializeAccount3_bundle_frame hPol (nd tk) (nd v) (nd m) hTokKey
      (hSlots (l := [3, 1]) (by simp) (by simp) hMem3Dirty) (by decide) (by decide) (hH3.trans (hH2.trans hH1))
      (by omega) (by omega) (by omega) (by omega) hInit3
  have hMem4Dirty := hStep hMem3Dirty hMem4
  have hMemTail := initDex_genesis_frame vd hRun
  have hFrame : MemStackOr b.tx.sPre sPost (fun x => inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
      inSpan b.dexData Dex.size x ∨ b.tx.inDirtySlots [3] x) :=
    (hMem4Dirty.trans hMemTail).weaken fun _ hx => hx.elim (fun h => h.elim Or.inl (Or.inr ∘ Or.inr))
      (Or.inr ∘ Or.inl)
  have hTailVault := (b.tx.slot_unchanged_of_memStackOr ((slot_dirty (nd d) hd sd hMemTail).weaken
    fun _ => b.tx.inDirtyDataSlots_sub_inDirtySlots) (nd v) (by decide)).1
  have hDLPostV : sPost.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) = 165 :=
    (hTailVault.readU64 (off := ABI.accDataLenOffset) (b.tx.slot_spanValid (nd v)).2
      (hVaultPreSz0 ▸ by decide)).symm.trans hDL4
  have hDexHdr4 : AccMemUnchanged b.tx.sPre s4 (b.tx.slotPtr 0) (UInt64.ofNat (88 + (b.tx.acct d).data.size)) :=
    (b.tx.slot_unchanged_of_memStackOr h4Slots (nd d) (by decide)).1
  have hds := (acct_eq b.tx hd ▸ sd : (b.tx.acct d).data.size = Dex.size.toNat)
  have hDexHdr : AccMemUnchanged b.tx.sPre sPost (b.tx.slotPtr 0) 88 := by
    intro x hx
    have h88' : (88 : UInt64).toNat = 88 := rfl
    rw [hDexHdr4 x (by
      unfold inSpan at hx ⊢
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega)]
    symm
    apply hMemTail x
    have hPtr : (b.tx.dataPtr d.val).toNat = (b.tx.slotPtr 0).toNat + 88 := by
      rw [show d.val = 0 from rfl]
      exact dataPtr_toNat_of_lt (by omega)
    unfold inSpan at hx
    rintro (hStack | hData)
    · omega
    · unfold inSpan at hData
      rw [hPtr] at hData
      omega
  have dRead := (readback_of_header (b := b.tx) (i := d) ⟨nd d, hWrtD⟩ hDexHdr).1
  have hdPostSz := dRead.data_size_eq.trans hds
  have hvPost : (commitTx c metas signers sPost).accts b.vaultPdaKey = some (readChainAcctFromSlot sPost
      b.vaultPdaKey (b.tx.slotPtr 3) (b.tx.acct v).executable) :=
    commitTx_writable_at_slot c metas signers sPost hWrtV (Nat.lt_of_lt_of_le v.isLt b.tx.hLen) rfl
      (b.tx.hNonDup v (nd v))
  have hvPostSz : (readChainAcctFromSlot sPost b.vaultPdaKey (b.tx.slotPtr 3)
      (b.tx.acct v).executable).data.size = 165 := by
    change (readByteArray sPost (b.tx.dataPtr 3) (sPost.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset)).toNat).size
      = 165
    rw [readByteArray_size, hDLPostV]
    rfl
  have hv0 {a} (h : c.accts b.vaultPdaKey = some a) : a.data.size = (0 : UInt64).toNat :=
    acct_eq b.tx (i := v) h ▸ hVaultPreSz0
  have hDNeDex : w.dexKey ≠ b.dexKey := by
    obtain ⟨dA, -, hdA, hDl, -⟩ := id hInv
    rintro e
    cases (e ▸ hdA).symm.trans hd
    exact absurd (hDl.2.2.symm.trans hOldDMag) (by decide)
  exact stepFacts_of_avoid (fun k => k = b.dexKey ∨ k = b.vaultPdaKey) hB hInv hFrame
    ((lamports_avoid b.tx (nd a)).or ((SlotsAvoid.mono (slotsAvoid_dirtyData b.tx (dirty := [0])
      fun _ h => Or.inl (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp h)))) fun _ =>
        in_slot_dirty (nd d) (List.mem_singleton_self 0) hd sd).or (slotsAvoid_dirty b.tx (dirty := [3])
          fun _ h => Or.inr (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp h))))))
    (fun h => h.elim (ne_vault hInv (show (b.tx.acct d).data.size ≠ 165 from hds ▸ by decide))
      (ne_vault hInv (show (b.tx.acct v).data.size ≠ 165 from hVaultPreSz0 ▸ by decide)))
    (fun h => h.elim (absurd · hDNeDex)
      (absurd · (ne_dex hInv (show (b.tx.acct v).data.size ≠ Dex.size.toNat from hVaultPreSz0 ▸ by decide))))
    fun _ h => h.elim (· ▸ DirtyOK.sized hd dRead.lookup (sd ▸ by decide) (hdPostSz ▸ by decide)
      (hdPostSz ▸ by decide) (absurd · (not_retired hOldDMag))) fun e => e ▸
        { mkt := fun _ h hm _ => absurd hm (not_mkt (sz := 165) (Option.some.inj (hvPost.symm.trans h) ▸ hvPostSz))
          pfl := fun _ h hp _ => absurd hp (not_pfl (sz := 165) (Option.some.inj (hvPost.symm.trans h) ▸ hvPostSz))
          fmkt := fun _ h hm _ => absurd hm (not_mkt (hv0 h))
          fret := fun _ h hr => absurd hr.2.1 (hv0 h ▸ by decide) }

/-! ## 8b. Private compatibility shims for `TypedGenesisReachable` (`wire%`) -/

private theorem bundle_nonDup_disj_slots {c m sg ix p k} (b : TxSlotBundle c m sg ix p k)
    {i j : Fin k} (hne : i ≠ j) (ni : b.nonDup i = true) (nj : b.nonDup j = true) :
    (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat ≤
        (b.slotPtr j.val).toNat ∨
      (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat ≤
        (b.slotPtr i.val).toNat :=
  TxCommitFrame.slotDisjoint hne ni nj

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
    SlotsAvoid c metas signers DirtyKeys (b.inDirtyDataSlots dirty) :=
  slotsAvoid_dirtyData b hKey

private theorem disj_of_inDirtySlots {c metas signers ix p k}
    (b : TxSlotBundle c metas signers ix p k) (DirtyKeys : Pubkey → Prop)
    {dirty : List Nat} (hKey : ∀ i : Fin k, i.val ∈ dirty → DirtyKeys (b.key i)) :
    SlotsAvoid c metas signers DirtyKeys (b.inDirtySlots dirty) :=
  slotsAvoid_dirty b hKey

private theorem cpiFree_unpack_initDex (i : Ptr) :
    CpiHandlerFree (Lifecycle.InitDexAccs.unpack i) := by
  prove_cpi_free

private theorem cpiFree_requireWritable (a : AccountView) :
    CpiHandlerFree (AccountView.requireWritable a) := by
  prove_cpi_free

private theorem cpiFree_checkFresh (a : AccountView) (p n : UInt64) :
    CpiHandlerFree (AccountView.requireWritable a >>= fun _ =>
      checkOwned a p n >>= fun _ => checkUninitErr a) := by
  prove_cpi_free

private theorem pureM_coreSysProg (a : AccountView) :
    PureM (Percolator.Core.Kernels.checkSysProg a) :=
  PureM_checkSystemProgWithErr a PErr.invalidSysProg

private theorem core_checkSysProg_ok {sysProg : AccountView} {s s' : SvmState}
    (h : Percolator.Core.Kernels.checkSysProg sysProg s = .ok () s') :
    accKey s sysProg = systemProgId ∧ s' = s :=
  (checkSystemProgWithErr_ok_iff sysProg PErr.invalidSysProg s s').mp h

private theorem readPubkey_eq_of_disj_W {s1 s2 : SvmState} {pk : Ptr} {W : UInt64 → Prop}
    (hv : SpanValid pk 32) (hMem : MemStackOr s1 s2 W) (hD : ∀ x, inSpan pk 32 x → ¬ W x) :
    readPubkey s2 pk = readPubkey s1 pk :=
  hMem.readPubkey_disjoint hv hD

private theorem lamports_disj_inSlotHeaderOrData {c metas signers ix p k}
    (b : TxSlotBundle c metas signers ix p k) {i : Fin k} (ndi : b.nonDup i = true)
    (j : Nat) (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    ∀ x : UInt64, inSlotHeaderOrData (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
      (c.acctOrEmpty (metas[j]'hj).key).data.size x →
      ¬ inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x := by
  intro x hx hLam
  have hIi := serializeTx_slot_info c metas signers ix p b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i ndi)
  have hIj := serializeTx_slot_info c metas signers ix p b.hB hj hndj
  unfold inSpan TxSlotBundle.slotPtr TxSlotBundle.specs at hLam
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
    have h40 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
      (b := 40) (by omega)
    have h80 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
      (b := 80) (by omega)
    have h88 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
      (b := ABI.accDataOffset) (by omega)
    rw [hEq] at hLam
    rcases hx with h | h | h <;> unfold inSpanNat at h
    · rw [h40, h40c] at h; omega
    · rw [h80, h80c] at h; omega
    · unfold AccountView.dataPtr at h; rw [h88, h88c] at h; omega
  · have hDisj := serializeTx_nonDup_disj_slots c metas signers ix p b.hB
      (Nat.lt_of_lt_of_le i.isLt b.hLen) hj hEq (b.hNonDup i ndi) hndj
    have hFullJ := inSlotHeaderOrData_sub_inSlotFull hIj.2.1 hx
    unfold inSlotFull inSpanNat at hFullJ
    rcases hDisj with h1 | h2 <;> omega

/-! ## 9. Master `SimpleOpsPres` Wire & Kernel-Purity Axiom Verification -/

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

