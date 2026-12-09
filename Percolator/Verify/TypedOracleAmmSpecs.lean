/-
  Percolator.Verify.TypedOracleAmmSpecs
  Handler specifications for the compiled `OracleAmmMatcher` entrypoints
  (`handleInitOracleAmm`, `dispatch`, `handleOracleAmmQuote` / `oracleAmmQuoteBody`).

  Pure Lean 4 kernel: `[propext, Classical.choice, Quot.sound]` only.
  Zero `sorry`, zero custom axioms, zero heartbeat bumps.
-/
import Percolator.OracleAmmMatcher
import LeanSVM.Verify.DoStep
import LeanSVM.Verify.Pure
import LeanSVM.Verify.HandlerScaffolding

open LeanSVM
open LeanSVM.Input
open LeanSVM.Verify
open LeanSVM.Verify.DoStep
open Percolator
open Percolator.OracleAdapter
open Percolator.OracleAmmMatcher

namespace Percolator.Verify.TypedOracleAmmSpecs

/-! ### Pure readers and the fill cap -/

theorem pure_findAmmMarketSlotLoop (d mid idx count : UInt64) :
    PureM (findAmmMarketSlotLoop d mid idx count) := by
  induction hfuel : (count.toNat - idx.toNat) generalizing idx count with
  | zero =>
    unfold findAmmMarketSlotLoop
    split
    · next hlt =>
      have : idx.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp hlt
      omega
    · exact PureM.solanaPure MAX_LEGS
  | succ n ih =>
    unfold findAmmMarketSlotLoop
    split
    · next hlt =>
      refine PureM.bind (PureM.loadU64 d (AmmOff.allowedMarkets + idx * 8)) ?_
      intro v
      apply PureM.cond (v == mid)
      · intro _; exact PureM.solanaPure idx
      · intro _
        apply ih (idx + 1) count
        have hltN : idx.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp hlt
        have hi := idx.toNat_lt
        have hc := count.toNat_lt
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hadd : (idx + 1).toNat = idx.toNat + 1 := by
          rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
        omega
    · exact PureM.solanaPure MAX_LEGS

theorem pure_findPflLegSlotLoop (fData mid idx : UInt64) :
    PureM (findPflLegSlotLoop fData mid idx) := by
  induction hfuel : (MAX_LEGS.toNat - idx.toNat) generalizing idx with
  | zero =>
    unfold findPflLegSlotLoop
    split
    · next hlt =>
      have : idx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp hlt
      omega
    · exact PureM.solanaPure MAX_LEGS
  | succ n ih =>
    unfold findPflLegSlotLoop
    split
    · next hlt =>
      refine PureM.bind (PureM.loadU8 (fData + PflOff.headerSize + idx * PflOff.legStride) LegOff.active) ?_
      intro act
      refine PureM.bind
        (PureM.loadU64 (fData + PflOff.headerSize + idx * PflOff.legStride) LegOff.marketId) ?_
      intro m
      apply PureM.cond ((act != 0) && (m == mid))
      · intro _; exact PureM.solanaPure idx
      · intro _
        apply ih (idx + 1)
        have hltN : idx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp hlt
        have hi := idx.toNat_lt
        have h8 : MAX_LEGS.toNat = 8 := rfl
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hadd : (idx + 1).toNat = idx.toNat + 1 := by
          rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
        omega
    · exact PureM.solanaPure MAX_LEGS

/-- `fillQty` is `min(maxQty, maxFill)` and, on a reducing clip, `min` with `ammInv`. -/
theorem quotedFill_le_maxQty (maxQty maxFill ammInv : UInt64) (isReducing : Bool) :
    (let rawFill := if maxQty < maxFill then maxQty else maxFill
     if isReducing && rawFill > ammInv then ammInv else rawFill) ≤ maxQty := by
  by_cases hlt : maxQty < maxFill
  · simp only [hlt, ↓reduceIte]
    by_cases hclip : (isReducing && decide (maxQty > ammInv)) = true
    · simp only [hclip, ↓reduceIte]
      have hltA : ammInv < maxQty := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hclip
        exact hclip.2
      exact UInt64.le_of_lt hltA
    · simp only [hclip]
      exact UInt64.le_iff_toNat_le.mpr (Nat.le_refl _)
  · simp only [hlt, ↓reduceIte]
    have hle : maxFill ≤ maxQty := by
      have hnat : ¬ maxQty.toNat < maxFill.toNat := by
        simpa [UInt64.lt_iff_toNat_lt] using hlt
      exact UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt hnat)
    by_cases hclip : (isReducing && decide (maxFill > ammInv)) = true
    · simp only [hclip, ↓reduceIte]
      have hltA : ammInv < maxFill := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hclip
        exact hclip.2
      exact UInt64.le_iff_toNat_le.mpr
        (Nat.le_trans (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hltA))
          (UInt64.le_iff_toNat_le.mp hle))
    · simp only [hclip]
      exact hle

/-- The first two checks of `parseOracleFeed` pin the live feed key and owner. -/
theorem parseOracleFeed_pins_feed
    (feed : AccountView) (kPtr oPtr fPtr : Ptr) (ft : UInt8) (pin stale : Bool)
    (maxAge curSlot curTs price conf : UInt64) {s s' : SvmState}
    (h : parseOracleFeed feed kPtr oPtr fPtr ft pin stale maxAge curSlot curTs s =
        .ok (price, conf) s') :
    readPubkey s (AccountView.keyPtr feed) = readPubkey s kPtr ∧
    readPubkey s (AccountView.ownerPtr feed) = readPubkey s oPtr := by
  unfold parseOracleFeed at h
  rw [do_bind_pure_ok_iff (PureM.pubkeyEq (AccountView.keyPtr feed) kPtr)] at h
  rcases h with ⟨bk, hbk, h⟩
  rw [do_require_bind_ok] at h
  rcases h with ⟨hk, h⟩
  rw [do_bind_pure_ok_iff (PureM.pubkeyEq (AccountView.ownerPtr feed) oPtr)] at h
  rcases h with ⟨bo, hbo, h⟩
  rw [do_require_bind_ok] at h
  rcases h with ⟨ho, _⟩
  have hk' := (do_pubkeyEq_ok hbk).1
  have ho' := (do_pubkeyEq_ok hbo).1
  rw [hk] at hk'; rw [ho] at ho'
  exact ⟨of_decide_eq_true hk'.symm, of_decide_eq_true ho'.symm⟩

/-! ### Match: header writes and `fillQty ≤ maxQty` -/

/-- Pull a shared continuation out of both branches of a `Prop` `if`. -/
theorem bind_ite_join {α β : Type} (c : Prop) [Decidable c]
    (t e : SolanaM α) (k : α → SolanaM β) :
    (if c then t >>= k else e >>= k) = ((if c then t else e) >>= k) := by
  by_cases hc : c <;> simp [hc]

theorem readU32_writeU64_disj (s : SvmState) (a b v : UInt64)
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 4 ≤ 2 ^ 64)
    (hd : spansDisjoint a 8 b 4) :
    (s.writeU64 a v).readU32 b = s.readU32 b :=
  readU32_eq_of_memEqRange hb
    (memEqRange_of_memEqOutside_span
      (fun x hx => mem_writeU64_outside_span s a x v ha hx) hd)

theorem readU64_writeU32_disj (s : SvmState) (a : UInt64) (v : UInt32) (b : UInt64)
    (ha : a.toNat + 4 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64)
    (hd : spansDisjoint a 4 b 8) :
    (s.writeU32 a v).readU64 b = s.readU64 b :=
  readU64_eq_of_memEqRange hb
    (memEqRange_of_memEqOutside_span
      (fun x hx => mem_writeU32_outside s a x v ha hx) hd)

theorem readU32_writeU32_disj (s : SvmState) (a b : UInt64) (v : UInt32)
    (ha : a.toNat + 4 ≤ 2 ^ 64) (hb : b.toNat + 4 ≤ 2 ^ 64)
    (hd : spansDisjoint a 4 b 4) :
    (s.writeU32 a v).readU32 b = s.readU32 b :=
  readU32_eq_of_memEqRange hb
    (memEqRange_of_memEqOutside_span
      (fun x hx => mem_writeU32_outside s a x v ha hx) hd)

/-- Successful runs of `m` end in a valid matcher return header and `fillQty ≤ maxQty`. -/
def EndsWithHeader (d req maxQty : UInt64) (m : SolanaM Unit) : Prop :=
  ∀ s s', m s = .ok () s' →
    s'.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
    s'.readU32 (d + AmmOff.status) = 0 ∧
    s'.readU64 (d + AmmOff.seq) = req ∧
    s'.readU64 (d + AmmOff.quotesBase + 8) ≤ maxQty

theorem header_bind {α : Type} {d req maxQty : UInt64} {m : SolanaM α} {f : α → SolanaM Unit}
    (hf : ∀ a, EndsWithHeader d req maxQty (f a)) :
    EndsWithHeader d req maxQty (m >>= f) := by
  intro s s' h
  rcases (do_bind_ok_iff m f () s s').mp h with ⟨a, s1, _, hf'⟩
  exact hf a s1 s' hf'

theorem header_ite {d req maxQty : UInt64} {c : Prop} [Decidable c] {t e : SolanaM Unit}
    (ht : EndsWithHeader d req maxQty t) (he : EndsWithHeader d req maxQty e) :
    EndsWithHeader d req maxQty (if c then t else e) := by
  intro s s' h
  rcases (do_ite_ok_iff c t e () s s').mp h with ⟨_, ht'⟩ | ⟨_, he'⟩
  · exact ht s s' ht'
  · exact he s s' he'

theorem header_cond {d req maxQty : UInt64} {b : Bool} {t e : SolanaM Unit}
    (ht : EndsWithHeader d req maxQty t) (he : EndsWithHeader d req maxQty e) :
    EndsWithHeader d req maxQty (if b then t else e) := by
  intro s s' h
  rcases (do_cond_ok_iff b t e () s s').mp h with ⟨_, ht'⟩ | ⟨_, he'⟩
  · exact ht s s' ht'
  · exact he s s' he'

theorem header_dite {d req maxQty : UInt64} {c : Prop} [Decidable c]
    {t : c → SolanaM Unit} {e : ¬ c → SolanaM Unit}
    (ht : ∀ hc, EndsWithHeader d req maxQty (t hc))
    (he : ∀ hnc, EndsWithHeader d req maxQty (e hnc)) :
    EndsWithHeader d req maxQty (dite c t e) := by
  intro s s' h
  by_cases hc : c
  · simp only [hc, ↓reduceDIte] at h
    exact ht hc s s' h
  · simp only [hc, ↓reduceDIte] at h
    exact he hc s s' h

/-- `if h : c` elaborates as `Bool.rec` on `decide c`. Branches stay abstract, so the proof does not unfold them. -/
theorem header_boolRec {c : Prop} [inst : Decidable c] {d req maxQty : UInt64}
    {t : c → SolanaM Unit} {e : ¬ c → SolanaM Unit}
    (ht : ∀ hc, EndsWithHeader d req maxQty (t hc))
    (he : ∀ hnc, EndsWithHeader d req maxQty (e hnc)) :
    EndsWithHeader d req maxQty
      (Bool.rec (motive := fun b => b.Reflects c → SolanaM Unit)
        e t inst.decide inst.reflects_decide) := by
  intro s s' hRun
  cases inst with
  | isFalse h => exact he h s s' hRun
  | isTrue h => exact ht h s s' hRun

theorem header_boolMatch {d req maxQty : UInt64} {b : Bool} {e t : SolanaM Unit}
    (he : EndsWithHeader d req maxQty e) (ht : EndsWithHeader d req maxQty t) :
    EndsWithHeader d req maxQty
      (Bool.rec (motive := fun _ => SolanaM Unit) e t b) := by
  intro s s' h
  cases b with
  | false => exact he s s' h
  | true => exact ht s s' h

/-- Both arms call the same continuation, so the header proof follows that continuation once. -/
theorem header_ite_join {α : Type} {d req maxQty : UInt64} {c : Prop} [Decidable c]
    {t e : SolanaM α} {k : α → SolanaM Unit}
    (hk : ∀ a, EndsWithHeader d req maxQty (k a)) :
    EndsWithHeader d req maxQty (if c then t >>= k else e >>= k) :=
  header_ite (header_bind hk) (header_bind hk)

theorem header_cond_join {α : Type} {d req maxQty : UInt64} {b : Bool}
    {t e : SolanaM α} {k : α → SolanaM Unit}
    (hk : ∀ a, EndsWithHeader d req maxQty (k a)) :
    EndsWithHeader d req maxQty (if b then t >>= k else e >>= k) :=
  header_cond (header_bind hk) (header_bind hk)

theorem header_boolRec_join {α : Type} {c : Prop} [inst : Decidable c]
    {d req maxQty : UInt64}
    {t : c → SolanaM α} {e : ¬ c → SolanaM α} {k : α → SolanaM Unit}
    (hk : ∀ a, EndsWithHeader d req maxQty (k a)) :
    EndsWithHeader d req maxQty
      (Bool.rec (motive := fun b => b.Reflects c → SolanaM Unit)
        (fun h => e h >>= k) (fun h => t h >>= k) inst.decide inst.reflects_decide) :=
  header_boolRec (fun _ => header_bind hk) (fun _ => header_bind hk)

private theorem fieldDisj (hv : SpanValid d AmmOff.size) (o1 w1 o2 w2 : UInt64)
    (h1 : o1.toNat + w1.toNat ≤ AmmOff.size.toNat)
    (h2 : o2.toNat + w2.toNat ≤ AmmOff.size.toNat)
    (hsep : o1.toNat + w1.toNat ≤ o2.toNat ∨ o2.toNat + w2.toNat ≤ o1.toNat) :
    spansDisjoint (d + o1) w1 (d + o2) w2 := by
  have e1 := (hv.field_noWrap (off := o1) (w := w1.toNat) h1).1
  have e2 := (hv.field_noWrap (off := o2) (w := w2.toNat) h2).1
  rcases hsep with h | h
  · exact Or.inl (by rw [e1, e2]; omega)
  · exact Or.inr (by rw [e1, e2]; omega)

private theorem fieldNW (hv : SpanValid d AmmOff.size) (off w : UInt64)
    (hfit : off.toNat + w.toNat ≤ AmmOff.size.toNat) :
    (d + off).toNat + w.toNat ≤ 2 ^ 64 :=
  (hv.field_noWrap (off := off) (w := w.toNat) hfit).2.1

/-- The five return-area stores are the whole post-state that the header reads. -/
theorem commit_header (hv : SpanValid d AmmOff.size) (execP fill req maxQty : UInt64)
    (hf : fill ≤ maxQty) :
    EndsWithHeader d req maxQty
      (storeU64 d AmmOff.quotesBase execP >>= fun _ =>
       storeU64 d (AmmOff.quotesBase + 8) fill >>= fun _ =>
       storeU32 d AmmOff.magic MAGIC_MRET >>= fun _ =>
       storeU32 d AmmOff.status 0 >>= fun _ =>
       storeU64 d AmmOff.seq req) := by
  intro s s' h
  have step64 {off v : UInt64} {k : Unit → SolanaM Unit} {s0 : SvmState} :
      (storeU64 d off v >>= k) s0 = k () (s0.writeU64 (d + off) v) := by
    simp only [storeU64, rawStoreU64, Bind.bind, SolanaM.bind]
  have step32 {off : UInt64} {v : UInt32} {k : Unit → SolanaM Unit} {s0 : SvmState} :
      (storeU32 d off v >>= k) s0 = k () (s0.writeU32 (d + off) v) := by
    simp only [storeU32, rawStoreU32, Bind.bind, SolanaM.bind]
  rw [step64, step64, step32, step32, storeU64, rawStoreU64] at h
  cases h
  have nFill := fieldNW hv (AmmOff.quotesBase + 8) 8 (by decide)
  have nMag := fieldNW hv AmmOff.magic 4 (by decide)
  have nStat := fieldNW hv AmmOff.status 4 (by decide)
  have nSeq := fieldNW hv AmmOff.seq 8 (by decide)
  have fillAddr : d + AmmOff.quotesBase + 8 = d + (AmmOff.quotesBase + 8) :=
    u64_add_assoc d AmmOff.quotesBase 8
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [readU32_writeU64_disj _ (d + AmmOff.seq) (d + AmmOff.magic) req nSeq nMag
        (fieldDisj hv AmmOff.seq 8 AmmOff.magic 4 (by decide) (by decide) (by decide))]
    rw [readU32_writeU32_disj _ (d + AmmOff.status) (d + AmmOff.magic) 0 nStat nMag
        (fieldDisj hv AmmOff.status 4 AmmOff.magic 4 (by decide) (by decide) (by decide))]
    rw [readU32_writeU32_same]
  · rw [readU32_writeU64_disj _ (d + AmmOff.seq) (d + AmmOff.status) req nSeq nStat
        (fieldDisj hv AmmOff.seq 8 AmmOff.status 4 (by decide) (by decide) (by decide))]
    rw [readU32_writeU32_same]
  · rw [readU64_writeU64_same']
  · rw [fillAddr]
    rw [readU64_writeU64_disjoint_span _ (d + AmmOff.seq) (d + (AmmOff.quotesBase + 8)) req
        nSeq nFill
        (fieldDisj hv AmmOff.seq 8 (AmmOff.quotesBase + 8) 8 (by decide) (by decide) (by decide))]
    rw [readU64_writeU32_disj _ (d + AmmOff.status) 0 (d + (AmmOff.quotesBase + 8)) nStat nFill
        (fieldDisj hv AmmOff.status 4 (AmmOff.quotesBase + 8) 8 (by decide) (by decide) (by decide))]
    rw [readU64_writeU32_disj _ (d + AmmOff.magic) MAGIC_MRET (d + (AmmOff.quotesBase + 8))
        nMag nFill
        (fieldDisj hv AmmOff.magic 4 (AmmOff.quotesBase + 8) 8 (by decide) (by decide) (by decide))]
    rw [readU64_writeU64_same']
    exact hf

open Lean Meta in
private partial def burstLets (e : Expr) : MetaM Expr := do
  let e := e.cleanupAnnotations
  if e.isFVar then
    match (← e.fvarId!.getDecl).value? with
    | some v => burstLets v
    | none => return e
  else
    match e with
    | .app f a => return .app (← burstLets f) (← burstLets a)
    | .lam n t b i => return .lam n (← burstLets t) (← burstLets b) i
    | .letE n t v b d => return .letE n (← burstLets t) (← burstLets v) (← burstLets b) d
    | .mdata m b => return .mdata m (← burstLets b)
    | .proj n i b => return .proj n i (← burstLets b)
    | _ => return e

open Lean Meta in
private partial def proveHeader (fuel : Nat)
    (cache : IO.Ref (List (FVarId × Expr))) (g : MVarId) : MetaM Unit := do
  if fuel = 0 then throwError "proveHeader fuel exhausted"
  let go := proveHeader (fuel - 1) cache
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some (d, req, maxQty, raw) :=
        match ty.getAppFnArgs with
        | (``EndsWithHeader, #[d, req, maxQty, m]) => some (d, req, maxQty, m)
        | _ => none
      | throwError "not EndsWithHeader: {← ppExpr ty}"
    let m ← do
      let m := raw.cleanupAnnotations
      -- Do not zeta-unfold a let-bound join point; that copies the continuation into every branch.
      if m.isHeadBetaTarget && !m.getAppFn.isFVar then
        whnf m
      else
        pure m
    let rebuild (prog : Expr) : Expr :=
      mkAppN (mkConst ``EndsWithHeader) #[d, req, maxQty, prog]
    let passive (c : Meta.Config) : Meta.Config :=
      { c with beta := false, iota := false }
    -- Outermost `bind` continuation, if it does not depend on a fresh binder.
    let joinK (branch : Expr) : Option Expr :=
      let peel :=
        match branch.cleanupAnnotations with
        | .lam _ _ body _ => body.cleanupAnnotations
        | e => e
      let fn := peel.getAppFn
      if (fn.isConstOf ``Bind.bind || fn.isConstOf ``SolanaM.bind) && peel.getAppArgs.size ≥ 2 then
        let k := peel.getAppArgs[peel.getAppArgs.size - 1]!
        if k.hasLooseBVars then none else some k
      else
        none
    let joinId (k : Expr) : Option FVarId :=
      match k.cleanupAnnotations with
      | .fvar id => some id
      | .lam _ _ body _ =>
          match body.cleanupAnnotations with
          | .app f a =>
              let f := f.cleanupAnnotations
              let a := a.cleanupAnnotations
              if a.isBVar && a.bvarIdx! == 0 && f.isFVar then some f.fvarId! else none
          | _ => none
      | _ => none
    let sameK (k1 k2 : Expr) : Bool :=
      match joinId k1, joinId k2 with
      | some a, some b => a == b
      | _, _ => false
    -- A do-join `jp arg` is proved once for a generic argument and reused at every call.
    if m.getAppFn.isFVar && m.getAppNumArgs == 1 then
      let id := m.getAppFn.fvarId!
      let arg := m.appArg!
      let some val := (← id.getDecl).value?
        | throwError "join point has no value"
      match val.cleanupAnnotations with
      | .lam n ty body bi =>
          let cached ← cache.get
          let mut found : Option Expr := none
          for (i, p) in cached do
            if i == id then found := some p
          match found with
          | some forallProof =>
              let proof := mkApp forallProof arg
              let pty ← inferType proof
              unless ← withConfig (fun c => { c with iota := false }) (isDefEq pty (← g.getType)) do
                throwError "jp reuse defeq failed"
              g.assign proof
          | none =>
              let fv ← mkFreshFVarId
              let x := mkFVar fv
              let lctx := (← getLCtx).mkLocalDecl fv n ty
              let subTy := rebuild (body.instantiate1 x)
              let sub ← withLCtx lctx (← getLocalInstances) do
                mkFreshExprSyntheticOpaqueMVar subTy
              go sub.mvarId!
              let subVal ← instantiateMVars sub
              let forallProof := Expr.lam n ty (subVal.abstract #[x]) bi
              cache.modify fun cs => (id, forallProof) :: cs
              let proof := mkApp forallProof arg
              let pty ← inferType proof
              unless ← withConfig (fun c => { c with iota := false }) (isDefEq pty (← g.getType)) do
                throwError "jp assign defeq failed"
              g.assign proof
          return
      | _ => pure ()
    match m with
    | .lam _ _ b0 _ =>
        let b := b0.cleanupAnnotations
        if b.getAppFn.isConstOf ``SolanaM.bind.match_1 && b.getAppArgs.size ≥ 5 then
          let as := b.getAppArgs
          let ms := as[2]!
          let cont := as[3]!
          let mExpr0 :=
            if ms.isApp && (ms.appArg!.cleanupAnnotations).isBVar then ms.appFn! else ms
          let mExpr := mExpr0.lowerLooseBVars 1 1
          match cont with
          | .lam _ _ (.lam _ _ body _) _ =>
              match body.cleanupAnnotations with
              | .app (.app f (.bvar 1)) (.bvar 0) =>
                  -- `f` sits under `fun s =>` and `fun a s' =>`.
                  let f := f.lowerLooseBVars 3 3
                  let joined ← mkAppM ``Bind.bind #[mExpr, f]
                  let folded := Expr.lam `s (mkConst ``SvmState) b .default
                  -- `storeU64` is a pure beta-iota redex. Leave it folded so `isDefEq` does not
                  -- reduce the return-header chain and walk the inlined pricing term.
                  let passive (c : Meta.Config) : Meta.Config :=
                    { c with beta := false, iota := false }
                  if ← withConfig passive (isDefEq folded joined) then
                    let g ← withConfig passive (g.replaceTargetDefEq (rebuild joined))
                    go g
                  else
                    throwError "bind reassoc failed"
              | _ => throwError "bind cont shape {body.ctorName} {body.getAppFn}"
          | _ => throwError "bind cont not a double lambda"
        else
          match b with
          | .app f a =>
              let a := a.cleanupAnnotations
              if a.isBVar && a.bvarIdx! == 0 && !f.hasLooseBVars then
                let g ← g.replaceTargetDefEq (rebuild f)
                go g
              else
                throwError "header lam app {a.ctorName}"
          | _ => throwError "header lam body {b.ctorName}"
    | .letE n t v b _ =>
        let fvarId ← mkFreshFVarId
        let fvar := mkFVar fvarId
        let newTy := rebuild (b.instantiate1 fvar)
        let lctx ← getLCtx
        let lctx := lctx.mkLetDecl fvarId n t v
        let sub ← withLCtx lctx (← getLocalInstances) do
          mkFreshExprSyntheticOpaqueMVar newTy
        go sub.mvarId!
        let subVal ← instantiateMVars sub
        let proof := Expr.letE n t v (subVal.abstract #[fvar]) true
        let pty ← inferType proof
        unless ← isDefEq pty (← g.getType) do
          throwError "let header defeq failed for {n}"
        g.assign proof
    | _ =>
      let fn := m.getAppFn
      let args := m.getAppArgs
      if fn.isConstOf ``ite &&
          (match joinK (args[args.size - 2]!), joinK (args[args.size - 1]!) with
            | some k1, some k2 => sameK k1 k2
            | _, _ => false) then
        let gs ← withConfig passive <| g.apply (mkConst ``header_ite_join)
        match gs with
        | [sg] =>
            let (_, sg) ← sg.intro1
            go sg
        | _ => throwError s!"ite join goals {gs.length}"
      else if fn.isConstOf ``ite then
        let gs ← g.apply (mkConst ``header_ite)
        gs.forM go
      else if fn.isConstOf ``cond &&
          (match joinK (args[args.size - 2]!), joinK (args[args.size - 1]!) with
            | some k1, some k2 => sameK k1 k2
            | _, _ => false) then
        let gs ← withConfig passive <| g.apply (mkConst ``header_cond_join)
        match gs with
        | [sg] =>
            let (_, sg) ← sg.intro1
            go sg
        | _ => throwError s!"cond join goals {gs.length}"
      else if fn.isConstOf ``cond then
        let gs ← g.apply (mkConst ``header_cond)
        gs.forM go
      else if fn.isConstOf ``dite then
        let gs ← g.apply (mkConst ``header_dite)
        for sg in gs do
          let (_, sg) ← sg.intro1
          go sg
      else if fn.isConstOf ``Bind.bind || fn.isConstOf ``SolanaM.bind then
        let mExpr := args[args.size - 2]!
        let mFn := mExpr.getAppFn
        let isCommit :=
          mFn.isConstOf ``storeU64 &&
            match mExpr.getAppArgs with
            | #[] => false
            | as => (as[as.size - 2]!).getAppFn.isConstOf ``AmmOff.quotesBase
        if isCommit then
          -- `d` is auto-implicit; do not pass `hv` in its slot. `apply` leaves `SpanValid` and `fill ≤ maxQty`.
          let gs ← withConfig (fun c => { c with beta := false, iota := false }) <|
            g.apply (mkConst ``commit_header)
          for sg in gs do
            sg.withContext do
              let sty ← instantiateMVars (← sg.getType)
              if sty.getAppFn.isConstOf ``SpanValid then
                let some hvDecl := (← getLCtx).findFromUserName? `hv
                  | throwError "commit: SpanValid hv not in scope"
                unless ← withConfig (fun c => { c with beta := false, iota := false }) (isDefEq sty hvDecl.type) do
                  throwError "commit: hv type mismatch"
                sg.assign (mkFVar hvDecl.fvarId)
              else
                let sty' ← zetaReduce (← burstLets sty)
                let sg ← sg.replaceTargetDefEq sty'
                let gs2 ← withConfig (fun c => { c with beta := false, iota := false }) <|
                  sg.apply (mkConst ``quotedFill_le_maxQty)
                if !gs2.isEmpty then
                  throwError s!"fill cap left {gs2.length}"
        else
          let gs ← g.apply (mkConst ``header_bind)
          match gs with
          | [sg] =>
              let (_, sg) ← sg.intro1
              go sg
          | _ => throwError s!"header_bind goals {gs.length}"
      else if fn.isConstOf ``Bool.rec && args.size ≥ 4 then
        -- Apply a lemma with abstract branches. Do not `isDefEq` the concrete term.
        if args.size ≥ 5 && (args[1]!).isLambda && (args[2]!).isLambda &&
            (match joinK (args[1]!), joinK (args[2]!) with
              | some k1, some k2 => sameK k1 k2
              | _, _ => false) then
          let gs ← withConfig passive <| g.apply (mkConst ``header_boolRec_join)
          match gs with
          | [sg] =>
              let (_, sg) ← sg.intro1
              go sg
          | _ => throwError s!"boolRec join goals {gs.length}"
        else if args.size ≥ 5 && (args[1]!).isLambda && (args[2]!).isLambda then
          let gs ← g.apply (mkConst ``header_boolRec)
          if gs.length != 2 then
            throwError s!"boolRec goals {gs.length}"
          for sg in gs do
            let (_, sg) ← sg.intro1
            go sg
        else
          let gs ← g.apply (mkConst ``header_boolMatch)
          if gs.length != 2 then
            throwError s!"boolMatch goals {gs.length}"
          gs.forM go
      else if m.isHeadBetaTarget then
        let g ← g.replaceTargetDefEq (rebuild m.headBeta)
        go g
      else
        throwError s!"header stuck at {fn} nargs {args.size}"

open Lean Elab Tactic Meta in
set_option hygiene false in
elab "close_header" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let g ← g.withContext do
    let some hd := (← getLCtx).findFromUserName? `h
      | throwError "no h"
    let ty ← instantiateMVars hd.type
    let lhs ←
      match ty.getAppFnArgs with
      | (``Eq, #[_, lhs, _]) => pure lhs
      | _ => throwError "h is not an equality"
    let prog ←
      match lhs.cleanupAnnotations with
      | .app f _ => pure f
      | _ => throwError "h lhs is not an application"
    let d ← Lean.Elab.Term.elabTerm (← `(d)) none
    let req ← Lean.Elab.Term.elabTerm (← `(reqSeq)) none
    let maxQty ← Lean.Elab.Term.elabTerm (← `(maxQty)) none
    let specTy := mkAppN (mkConst ``EndsWithHeader) #[d, req, maxQty, prog]
    let spec ← mkFreshExprSyntheticOpaqueMVar specTy
    let cache ← IO.mkRef ([] : List (FVarId × Expr))
    proveHeader 8000 cache spec.mvarId!
    let asserted ← g.assert `hEnd specTy spec
    let (_, existsGoal) ← asserted.intro1P
    pure existsGoal
  Lean.Elab.Tactic.replaceMainGoal [g]
  Lean.Elab.Tactic.evalTactic (← `(tactic|
    exact ⟨_, _, _, _, _, _, _, _, _, hFeed, (parseOracleFeed_pins_feed (h := hFeed)).1, (parseOracleFeed_pins_feed (h := hFeed)).2, (hEnd _ _ h).1, (hEnd _ _ h).2.1, (hEnd _ _ h).2.2.1, (hEnd _ _ h).2.2.2⟩))

theorem quoteBody_header_and_fill
    (d sPtr fData : Ptr) (feedAcc : AccountView)
    (reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64)
    (mode takerIsLong isRamping : UInt8) {s s' : SvmState}
    (h : oracleAmmQuoteBody d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed
        mode takerIsLong isRamping s = .ok () s')
    (hv : SpanValid d AmmOff.size) :
    ∃ (s0 s1 : SvmState) (ft : UInt8) (pin : Bool) (maxAge curSlot curTs price conf : UInt64),
      parseOracleFeed feedAcc (sPtr + AmmSlotOff.feedAccount) (sPtr + AmmSlotOff.feedOwner)
        (sPtr + AmmSlotOff.feedId) ft pin false maxAge curSlot curTs s0 = .ok (price, conf) s1 ∧
      readPubkey s0 (AccountView.keyPtr feedAcc) =
        readPubkey s0 (sPtr + AmmSlotOff.feedAccount) ∧
      readPubkey s0 (AccountView.ownerPtr feedAcc) =
        readPubkey s0 (sPtr + AmmSlotOff.feedOwner) ∧
      s'.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
      s'.readU32 (d + AmmOff.status) = 0 ∧
      s'.readU64 (d + AmmOff.seq) = reqSeq ∧
      s'.readU64 (d + AmmOff.quotesBase + 8) ≤ maxQty := by
  unfold oracleAmmQuoteBody at h
  rw [do_bind_pure_ok_iff (pure_findPflLegSlotLoop fData mid 0)] at h
  rcases h with ⟨_, _, h⟩
  rw [bind_ite_join] at h
  rw [do_bind_ok_iff] at h
  rcases h with ⟨_, _, _, h⟩
  dsimp (config := { zeta := false }) only at h
  rw [bind_ite_join] at h
  rw [do_bind_ok_iff] at h
  rcases h with ⟨_, _, _, h⟩
  dsimp (config := { zeta := false }) only at h
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, _, _, h⟩
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, _, _, h⟩
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, _, _, h⟩
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, _, _, h⟩
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, _, _, h⟩
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, _, _, h⟩
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, _, _, h⟩
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, _, _, h⟩
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, _, hFeed, h⟩
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, _, _, h⟩
  rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, _, _, h⟩
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, _, _, h⟩
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, _, _, h⟩
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, _, _, h⟩
  rw [bind_ite_join] at h
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, _, _, h⟩
  dsimp (config := { zeta := false }) only at h
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, _, _, h⟩
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, _, _, h⟩
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, _, _, h⟩
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, _, _, h⟩
  close_header

set_option hygiene false in
macro "peelP" hm:term : tactic =>
  `(tactic| (rw [do_bind_pure_ok_iff $hm] at h; rcases h with ⟨_, _, h⟩))

set_option hygiene false in
macro "peelR" : tactic =>
  `(tactic| (rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩))

set_option hygiene false in
macro "peelB" : tactic =>
  `(tactic| (rw [do_bind_ok_iff] at h; rcases h with ⟨_, _, _, h⟩))

set_option hygiene false in
macro "zetaH" : tactic =>
  `(tactic| dsimp (config := { zeta := true }) only at h)

theorem pure_ammPubkeyIsZero (p : Ptr) : PureM (ammPubkeyIsZero p) := by
  unfold ammPubkeyIsZero
  refine PureM.bind (PureM.loadU64 p 0) ?_
  intro w0
  refine PureM.bind (PureM.loadU64 p 8) ?_
  intro w1
  refine PureM.bind (PureM.loadU64 p 16) ?_
  intro w2
  refine PureM.bind (PureM.loadU64 p 24) ?_
  intro w3
  exact PureM.pure (w0 == 0 && w1 == 0 && w2 == 0 && w3 == 0)

theorem storeU32_read {ptr off : UInt64} {v : UInt32} {s s' : SvmState}
    (h : storeU32 ptr off v s = .ok () s') :
    s'.readU32 (ptr + off) = v := by
  simp only [storeU32, rawStoreU32] at h
  cases h
  exact readU32_writeU32_same s (ptr + off) v

/-- A successful adapter-PDA check has already read `MAGIC_ADAPTER`. -/
theorem adapter_pda_pins_magic (adp : AccountView) (mData : Ptr) {s s' : SvmState}
    (h : verifyOracleAdapterPda adp mData s = .ok () s') :
    ∃ mag, mag = MAGIC_ADAPTER ∧
      s.readU32 (AccountView.dataPtr adp + AdpOff.magic) = mag := by
  unfold verifyOracleAdapterPda at h
  peelP (PureM.dataLen adp)
  peelR
  rw [do_bind_pure_ok_iff (PureM.loadU32 (AccountView.dataPtr adp) AdpOff.magic)] at h
  rcases h with ⟨mag, hLoad, h⟩
  rw [do_require_bind_ok] at h
  rcases h with ⟨hEq, _⟩
  have hMag : mag = MAGIC_ADAPTER := (beq_iff_eq).mp hEq
  exact ⟨mag, hMag, hMag ▸ (do_loadU32_ok hLoad).1.symm⟩

open Lean Elab Tactic Meta in
set_option hygiene false in
elab "peelToAdapter" : tactic => do
  for i in List.range 45 do
    let g ← getMainGoal
    let kind ← g.withContext do
      let some ld := (← getLCtx).findFromUserName? `h | throwError "no h"
      let ty ← instantiateMVars ld.type
      let lhs := ty.getAppArgs[1]!
      let f := match lhs.cleanupAnnotations with
        | .app fn _ => fn.cleanupAnnotations
        | e => e
      let fn := f.getAppFn
      if f.isLet then
        return "let"
      else if fn.isConstOf ``ite then
        return "ite"
      else if fn.isConstOf ``Bind.bind || fn.isConstOf ``SolanaM.bind then
        let m := f.getAppArgs[4]!
        if m.getAppFn.isConstOf ``verifyOracleAdapterPda then
          return "adapter"
        else
          return "bind"
      else
        throwError m!"stuck at step {i} head {fn}"
    if kind == "adapter" then
      return
    else if kind == "let" then
      evalTactic (← `(tactic| dsimp (config := { zeta := true }) only at h))
    else if kind == "ite" then
      evalTactic (← `(tactic| simp only [beq_self_eq_true, ↓reduceIte] at h))
    else
      evalTactic (← `(tactic| (rw [do_bind_ok_iff] at h; rcases h with ⟨_, _, _, h⟩)))
  throwError "fuel"

open Lean Elab Tactic Meta in
set_option hygiene false in
elab "closeInit" : tactic =>
  withConfig (fun c => { c with transparency := .reducible }) do
    evalTactic (← `(tactic|
      exact first_market_adapter_magic (AccountView.dataPtr ctx) ix.ptr
        (AccountView.keyPtr percProg) feed0 (nMkts8.toUInt64) hlt h))

open Lean Elab Tactic Meta in
set_option hygiene false in
elab "closeQuote" : tactic =>
  withConfig (fun c => { c with transparency := .reducible }) do
    evalTactic (← `(tactic|
      rcases quoteBody_header_and_fill (h := h) (hv := hv) with ⟨s0, _, _, _, _, _, _, _, _, _, hKey, hOwn, hm, hst, hq, hf⟩;
      exact ⟨hm, hst, hq, hf, ⟨s0, _, hKey, hOwn⟩⟩))

/-- `nMkts ≥ 1`, so the first market iteration's adapter PDA check sees `MAGIC_ADAPTER`. -/
theorem first_market_adapter_magic
    (d ixPtr percKey : Ptr) (cur : AccountView) (nMkts : UInt64) {s s' : SvmState}
    (hlt : (0 : UInt64) < nMkts)
    (h : initAmmMarketsLoop d ixPtr percKey cur 0 nMkts s = .ok () s') :
    ∃ (adp : AccountView) (mData : Ptr) (sA sB : SvmState),
      verifyOracleAdapterPda adp mData sA = .ok () sB ∧
      sA.readU32 (AccountView.dataPtr adp + AdpOff.magic) = MAGIC_ADAPTER := by
  unfold initAmmMarketsLoop at h
  simp only [hlt, ↓reduceDIte] at h
  peelToAdapter
  rw [do_bind_ok_iff] at h
  rcases h with ⟨_, _, hAdp, _⟩
  rcases adapter_pda_pins_magic (h := hAdp) with ⟨_, hMag, hRead⟩
  exact ⟨_, _, _, _, hAdp, hMag ▸ hRead⟩

/-- Init requires the context signer (the authority), rejects a zero LP key (issue #30),
    requires an executable foreign `percProg`, accepts only the checked risk bounds, writes
    `MAGIC_MRET`, copies the LP and program keys, and checks the first market adapter. -/
theorem oracleAmm_init_pins_lpPfl_and_authorities
    {input : Ptr} {s s' : SvmState}
    (h : handleInitOracleAmm input s = .ok () s') :
    ∃ (ctx lpPflAcc percProg : AccountView) (progId : Ptr) (paused nMkts8 : UInt8)
      (baseSpread reduceSpread maxSkew impact confMult maxUtil : UInt64)
      (cross tox bas quad vol : UInt16),
      AccountView.isSigner ctx s = .ok true s ∧
      (∃ nz, ammPubkeyIsZero (AccountView.keyPtr lpPflAcc) s = .ok nz s ∧ nz = false) ∧
      AccountView.isExecutable percProg s = .ok true s ∧
      (∃ b, pubkeyEq (AccountView.keyPtr percProg) progId s = .ok b s ∧ b = false) ∧
      (decide (paused ≤ 1) && decide (nMkts8.toUInt64 ≥ 1) &&
        decide (nMkts8.toUInt64 ≤ MAX_LEGS)) = true ∧
      (decide (baseSpread ≥ 1) && decide (reduceSpread ≤ baseSpread) &&
        decide (baseSpread ≤ BPS_DEN) && decide (cross.toUInt64 ≤ baseSpread) &&
        decide (maxSkew ≤ BPS_DEN) &&
        decide (maxSkew + cross.toUInt64 ≤ baseSpread + reduceSpread) &&
        decide (impact ≤ BPS_DEN) && decide (quad.toUInt64 ≤ BPS_DEN) &&
        decide (tox.toUInt64 ≤ BPS_DEN) && decide (bas.toUInt64 ≤ 50000) &&
        decide (vol.toUInt64 ≤ 50000) && decide (confMult ≥ 10000) &&
        decide (confMult ≤ 50000) && decide (maxUtil ≥ 1) &&
        decide (maxUtil ≤ 20000)) = true ∧
      ∃ (d : Ptr), d = AccountView.dataPtr ctx ∧
        (∃ (sMag : SvmState), sMag.readU32 (d + AmmOff.magic) = MAGIC_MRET) ∧
        (∃ (s1 s2 : SvmState), pubkeyCopy (d + AmmOff.lpPfl) (AccountView.keyPtr lpPflAcc) s1
          = .ok () s2) ∧
        (∃ (s1 s2 : SvmState), pubkeyCopy (d + AmmOff.percolatorProg)
          (AccountView.keyPtr percProg) s1 = .ok () s2) ∧
        ∃ (adp : AccountView) (mData : Ptr) (sA sB : SvmState),
          verifyOracleAdapterPda adp mData sA = .ok () sB ∧
          sA.readU32 (AccountView.dataPtr adp + AdpOff.magic) = MAGIC_ADAPTER := by
  unfold handleInitOracleAmm at h
  rw [do_bind_pure_ok_iff (PureM.parseIxOnly input)] at h
  rcases h with ⟨parsed, _, h⟩
  rcases parsed with ⟨_, ctx, ix, progId⟩
  peelR
  rw [do_bind_pure_ok_iff (PureM.nextCursor ctx)] at h
  rcases h with ⟨lpPflAcc, _, h⟩
  rw [do_bind_pure_ok_iff (PureM.nextCursor lpPflAcc)] at h
  rcases h with ⟨percProg, _, h⟩
  rw [do_bind_pure_ok_iff (PureM.nextCursor percProg)] at h
  rcases h with ⟨feed0, _, h⟩
  peelP (PureM.rawLoadU8 ctx)
  peelP (PureM.rawLoadU8 lpPflAcc)
  peelP (PureM.rawLoadU8 percProg)
  peelR
  rw [do_bind_pure_ok_iff (PureM.isSigner ctx)] at h
  rcases h with ⟨signer, hSigRun, h⟩
  rw [do_require_bind_ok] at h
  rcases h with ⟨hSig, h⟩
  peelP (PureM.isWritable ctx); peelR
  peelP (PureM.pubkeyEq (AccountView.ownerPtr ctx) progId); peelR
  peelP (PureM.dataLen ctx); peelR
  peelP (PureM.loadU32 (AccountView.dataPtr ctx) 0); peelR
  rw [do_bind_pure_ok_iff (pure_ammPubkeyIsZero (AccountView.keyPtr lpPflAcc))] at h
  rcases h with ⟨nz, hNzRun, h⟩
  rw [do_require_bind_ok] at h
  rcases h with ⟨hNz, h⟩
  rw [do_bind_pure_ok_iff (PureM.isExecutable percProg)] at h
  rcases h with ⟨exe, hExeRun, h⟩
  rw [do_require_bind_ok] at h
  rcases h with ⟨hExe, h⟩
  rw [do_bind_pure_ok_iff (PureM.pubkeyEq (AccountView.keyPtr percProg) progId)] at h
  rcases h with ⟨bSelf, hSelfRun, h⟩
  rw [do_require_bind_ok] at h
  rcases h with ⟨hSelf, h⟩
  rw [do_bind_pure_ok_iff (PureM.loadU8 ix.ptr 1)] at h
  rcases h with ⟨paused, _, h⟩
  rw [do_bind_pure_ok_iff (PureM.loadU8 ix.ptr 2)] at h
  rcases h with ⟨nMkts8, _, h⟩
  zetaH
  rw [do_require_bind_ok] at h
  rcases h with ⟨hCnt, h⟩
  peelR
  rw [do_bind_pure_ok_iff (PureM.loadU64 ix.ptr 4)] at h
  rcases h with ⟨baseSpread, _, h⟩
  rw [do_bind_pure_ok_iff (PureM.loadU64 ix.ptr 12)] at h
  rcases h with ⟨reduceSpread, _, h⟩
  rw [do_bind_pure_ok_iff (PureM.loadU64 ix.ptr 20)] at h
  rcases h with ⟨maxSkew, _, h⟩
  rw [do_bind_pure_ok_iff (PureM.loadU64 ix.ptr 28)] at h
  rcases h with ⟨impact, _, h⟩
  rw [do_bind_pure_ok_iff (PureM.loadU64 ix.ptr 36)] at h
  rcases h with ⟨confMult, _, h⟩
  rw [do_bind_pure_ok_iff (PureM.loadU64 ix.ptr 44)] at h
  rcases h with ⟨maxUtil, _, h⟩
  rw [do_bind_pure_ok_iff (PureM.loadU16 ix.ptr 52)] at h
  rcases h with ⟨cross, _, h⟩
  rw [do_bind_pure_ok_iff (PureM.loadU16 ix.ptr 54)] at h
  rcases h with ⟨tox, _, h⟩
  rw [do_bind_pure_ok_iff (PureM.loadU16 ix.ptr 56)] at h
  rcases h with ⟨bas, _, h⟩
  rw [do_bind_pure_ok_iff (PureM.loadU16 ix.ptr 58)] at h
  rcases h with ⟨quad, _, h⟩
  rw [do_bind_pure_ok_iff (PureM.loadU16 ix.ptr 60)] at h
  rcases h with ⟨vol, _, h⟩
  rw [do_bind_pure_ok_iff (PureM.loadU16 ix.ptr 62)] at h
  rcases h with ⟨_, _, h⟩
  rw [do_require_bind_ok] at h
  rcases h with ⟨hRisk, h⟩
  have hlt : (0 : UInt64) < nMkts8.toUInt64 := by
    have hparts := hCnt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hparts
    have h1 : (1 : UInt64) ≤ nMkts8.toUInt64 := hparts.1.2
    have hn0 : (1 : UInt64).toNat ≤ (nMkts8.toUInt64).toNat := (UInt64.le_iff_toNat_le).mp h1
    have hn : 1 ≤ (nMkts8.toUInt64).toNat := by simpa using hn0
    exact UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  peelB
  rw [do_bind_ok_iff] at h
  rcases h with ⟨_, _, hMagicStore, h⟩
  peelB
  rw [do_bind_ok_iff] at h
  rcases h with ⟨_, _, hLpCopy, h⟩
  rw [do_bind_ok_iff] at h
  rcases h with ⟨_, _, hPercCopy, h⟩
  peelB; peelB; peelB; peelB; peelB; peelB; peelB
  peelB; peelB; peelB; peelB; peelB; peelB; peelB
  have hfalse : nz = false := by
    cases nz with
    | false => rfl
    | true =>
      rw [Bool.not_true] at hNz
      cases hNz
  have hSelfFalse : bSelf = false := by
    cases bSelf with
    | false => rfl
    | true =>
      rw [Bool.not_true] at hSelf
      cases hSelf
  refine ⟨ctx, lpPflAcc, percProg, progId, paused, nMkts8, baseSpread, reduceSpread, maxSkew,
    impact, confMult, maxUtil, cross, tox, bas, quad, vol,
    hSig ▸ hSigRun, ⟨nz, hNzRun, hfalse⟩, hExe ▸ hExeRun, ⟨bSelf, hSelfRun, hSelfFalse⟩,
    hCnt, hRisk,
    ⟨AccountView.dataPtr ctx, rfl, ⟨_, storeU32_read hMagicStore⟩, ⟨_, _, hLpCopy⟩,
      ⟨_, _, hPercCopy⟩, ?_⟩⟩
  closeInit

/-- Quote checks context magic and the pinned LP key, then writes a matcher header whose
    `fillQty` is at most `maxQty`. The live feed key and owner are the quote-time adapter pin. -/
theorem oracleAmm_match_bounds_and_return_header
    {input : Ptr} {s s' : SvmState}
    (h : handleOracleAmmQuote input s = .ok () s') :
    ∃ (ctx feedAcc lpPfl : AccountView) (ix : LeanSVM.ByteSlice) (progId d : Ptr) (reqSeq maxQty : UInt64),
      Input.parseStrict3 input PErr.aliasedAccounts s = .ok (ctx, feedAcc, lpPfl, ix, progId) s ∧
      d = AccountView.dataPtr ctx ∧
      reqSeq = s.readU64 (ix.ptr + 24) ∧
      maxQty = s.readU64 (ix.ptr + 32 + 16) ∧
      s.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
      readPubkey s (AccountView.keyPtr lpPfl) = readPubkey s (d + AmmOff.lpPfl) ∧
      (SpanValid d AmmOff.size →
        s'.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
        s'.readU32 (d + AmmOff.status) = 0 ∧
        s'.readU64 (d + AmmOff.seq) = reqSeq ∧
        s'.readU64 (d + AmmOff.quotesBase + 8) ≤ maxQty ∧
        ∃ (s0 : SvmState) (slotPtr : Ptr),
          readPubkey s0 (AccountView.keyPtr feedAcc) =
            readPubkey s0 (slotPtr + AmmSlotOff.feedAccount) ∧
          readPubkey s0 (AccountView.ownerPtr feedAcc) =
            readPubkey s0 (slotPtr + AmmSlotOff.feedOwner)) := by
  unfold handleOracleAmmQuote at h
  rw [do_bind_pure_ok_iff (PureM.parseStrict3 input PErr.aliasedAccounts)] at h
  rcases h with ⟨parsed, hParse, h⟩
  rcases parsed with ⟨ctx, feedAcc, lpPfl, ix, progId⟩
  peelR
  peelP (PureM.isWritable ctx); peelR
  peelP (PureM.pubkeyEq (AccountView.ownerPtr ctx) progId); peelR
  peelP (PureM.dataLen ctx); peelR
  rw [do_bind_pure_ok_iff (PureM.loadU32 (AccountView.dataPtr ctx) AmmOff.magic)] at h
  rcases h with ⟨mag, hLoad, h⟩
  rw [do_require_bind_ok] at h
  rcases h with ⟨hMag, h⟩
  peelP (PureM.loadU8 ix.ptr 1)
  zetaH
  peelR
  rw [do_bind_pure_ok_iff (PureM.loadU64 ix.ptr 24)] at h
  rcases h with ⟨reqSeq, hSeq, h⟩
  peelP (PureM.loadU8 (ix.ptr + 32) 0)
  peelP (PureM.loadU8 (ix.ptr + 32) 1)
  peelP (PureM.loadU8 (ix.ptr + 32) 2)
  rw [do_bind_pure_ok_iff (PureM.loadU64 (ix.ptr + 32) 8)] at h
  rcases h with ⟨mid, _, h⟩
  rw [do_bind_pure_ok_iff (PureM.loadU64 (ix.ptr + 32) 16)] at h
  rcases h with ⟨maxQty, hMaxQ, h⟩
  peelP (PureM.loadU64 (ix.ptr + 32) 32)
  peelP (PureM.loadU64 (ix.ptr + 32) 40)
  peelR
  rw [do_bind_pure_ok_iff (PureM.loadU8 (AccountView.dataPtr ctx) AmmOff.allowedCount)] at h
  rcases h with ⟨nAl8, _, h⟩
  peelR
  rw [do_bind_pure_ok_iff
    (pure_findAmmMarketSlotLoop (AccountView.dataPtr ctx) mid 0 nAl8.toUInt64)] at h
  rcases h with ⟨_, _, h⟩
  peelR
  peelP (PureM.pubkeyEq (AccountView.ownerPtr lpPfl)
    (AccountView.dataPtr ctx + AmmOff.percolatorProg))
  peelR
  peelP (PureM.dataLen lpPfl)
  peelR
  peelP (PureM.loadU32 (AccountView.dataPtr lpPfl) PflOff.magic)
  peelR
  peelP (PureM.pubkeyEq (AccountView.dataPtr lpPfl + PflOff.dex)
    (AccountView.dataPtr ctx + AmmOff.dex))
  peelR
  peelP (PureM.pubkeyEq (AccountView.dataPtr lpPfl + PflOff.matcherCtx) (AccountView.keyPtr ctx))
  peelR
  rw [do_bind_pure_ok_iff (PureM.pubkeyEq (AccountView.keyPtr lpPfl)
    (AccountView.dataPtr ctx + AmmOff.lpPfl))] at h
  rcases h with ⟨bLp, hLp, h⟩
  rw [do_require_bind_ok] at h
  rcases h with ⟨hbLp, h⟩
  have hPre : s.readU32 (AccountView.dataPtr ctx + AmmOff.magic) = MAGIC_MRET := by
    have hEq : mag = MAGIC_MRET := (beq_iff_eq).mp hMag
    simpa [hEq] using (do_loadU32_ok hLoad).1.symm
  have hPin : readPubkey s (AccountView.keyPtr lpPfl) =
      readPubkey s (AccountView.dataPtr ctx + AmmOff.lpPfl) := by
    have hb := (do_pubkeyEq_ok hLp).1
    rw [hbLp] at hb
    exact of_decide_eq_true hb.symm
  refine ⟨ctx, feedAcc, lpPfl, ix, progId, AccountView.dataPtr ctx, reqSeq, maxQty,
    hParse, rfl, (do_loadU64_ok hSeq).1, (do_loadU64_ok hMaxQ).1, hPre, hPin, ?_⟩
  intro hv
  closeQuote

/-- `dispatch` succeeds only for init (`op = 0`) and quote (`op = 2`). There is no config
    opcode. Init demands the context signer. Quote re-checks `MAGIC_MRET` and the pinned
    `lpPfl` key, then writes a header whose magic is `MAGIC_MRET` again. -/
theorem oracleAmm_config_requires_authority
    {input : Ptr} {s s' : SvmState}
    (h : OracleAmmMatcher.dispatch input s = .ok () s') :
    ∃ (op : UInt8),
      (op = 0 ∨ op = 2) ∧
      (op = 0 →
        ∃ (ctx lpPflAcc : AccountView),
          AccountView.isSigner ctx s = .ok true s ∧
          ∃ nz, ammPubkeyIsZero (AccountView.keyPtr lpPflAcc) s = .ok nz s ∧ nz = false) ∧
      (op = 2 →
        ∃ (ctx feedAcc lpPfl : AccountView) (ix : LeanSVM.ByteSlice) (progId d : Ptr) (reqSeq maxQty : UInt64),
          Input.parseStrict3 input PErr.aliasedAccounts s = .ok (ctx, feedAcc, lpPfl, ix, progId) s ∧
          reqSeq = s.readU64 (ix.ptr + 24) ∧
          maxQty = s.readU64 (ix.ptr + 32 + 16) ∧
          s.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
          readPubkey s (AccountView.keyPtr lpPfl) = readPubkey s (d + AmmOff.lpPfl) ∧
          (SpanValid d AmmOff.size →
            s'.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
            s'.readU32 (d + AmmOff.status) = 0 ∧
            s'.readU64 (d + AmmOff.seq) = reqSeq ∧
            s'.readU64 (d + AmmOff.quotesBase + 8) ≤ maxQty)) := by
  unfold OracleAmmMatcher.dispatch at h
  rw [do_bind_pure_ok_iff (PureM.parseIxOnly input)] at h
  rcases h with ⟨parsed, _, h⟩
  rcases parsed with ⟨_, _, ix, _⟩
  peelR
  rw [do_bind_pure_ok_iff (PureM.loadU8 ix.ptr 0)] at h
  rcases h with ⟨op, _, h⟩
  cases hop : op == 0 with
  | false =>
    rw [hop] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases hop2 : op == 2 with
    | false =>
      rw [hop2] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [do_fail_ok_iff] at h
      exact h.elim
    | true =>
      rw [hop2] at h
      simp only [↓reduceIte] at h
      have h2 : op = 2 := (beq_iff_eq).mp hop2
      rcases oracleAmm_match_bounds_and_return_header h with
        ⟨ctx, feedAcc, lpPfl, ix', progId', d, reqSeq, maxQty, hP', _, hS', hM', hPre, hPin, hPost⟩
      refine ⟨op, Or.inr h2, ?_, ?_⟩
      · intro hz
        exact absurd (h2.symm.trans hz) (by decide : (2 : UInt8) ≠ 0)
      · intro _
        refine ⟨ctx, feedAcc, lpPfl, ix', progId', d, reqSeq, maxQty, hP', hS', hM', hPre, hPin, ?_⟩
        intro hv
        rcases hPost hv with ⟨hm, hst, hq, hf, _⟩
        exact ⟨hm, hst, hq, hf⟩
  | true =>
    rw [hop] at h
    simp only [↓reduceIte] at h
    have h0 : op = 0 := (beq_iff_eq).mp hop
    rcases oracleAmm_init_pins_lpPfl_and_authorities h with
      ⟨ctx, lpPflAcc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSig, hNz, _, _, _, _, _⟩
    refine ⟨op, Or.inl h0, ?_, ?_⟩
    · intro _
      rcases hNz with ⟨nz, hZ, hz⟩
      exact ⟨ctx, lpPflAcc, hSig, nz, hZ, hz⟩
    · intro h2
      exact absurd (h0.symm.trans h2) (by decide : (0 : UInt8) ≠ 2)

end Percolator.Verify.TypedOracleAmmSpecs
