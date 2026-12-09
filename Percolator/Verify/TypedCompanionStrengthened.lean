import Percolator.Verify.TypedEwmaAndOcoSpecs
import Percolator.Verify.TypedOracleAmmSpecs
import Percolator.Verify.TypedMatcherSpecs
import Percolator.Verify.TypedCompanionFixes
import Percolator.Verify.TypedCompanionSuite
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.TypedCompanionStrengthened

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep
open LeanSVM.CPI LeanSVM.Math Percolator

local macro "step " h:ident " with " v:rcasesPat st:rcasesPat run:rcasesPat : tactic =>
  `(tactic| obtain ⟨$v, $st, $run, $h⟩ := (bind_ok_iff ..).mp $h)

local macro "peel " h:ident " using " p:term " with " v:rcasesPat run:rcasesPat : tactic =>
  `(tactic| obtain ⟨$v, $run, $h⟩ := (do_bind_pure_ok_iff $p ..).mp $h)

local macro "guard " h:ident " with " hc:rcasesPat : tactic =>
  `(tactic| obtain ⟨$hc, $h⟩ := LeanSVM.Verify.bind_require_ok $h)

local macro "readByte " h:ident : tactic =>
  `(tactic| replace $h := LeanSVM.Verify.bind_loadU8_ok $h)

local macro "readWord " h:ident : tactic =>
  `(tactic| replace $h := LeanSVM.Verify.bind_loadU64_ok $h)

open Lean Meta Elab Tactic in
local elab "exposeBind " h:ident " as " result:ident : tactic => withMainContext do
  -- Take the bind arguments from the elaborated expression so that elaboration
  -- does not search through the full quote continuation.
  let id ← getFVarId h
  let ty ← inferType (.fvar id)
  let eqArgs := ty.getAppArgs
  let lhs := eqArgs[1]!.headBeta
  let value := eqArgs[2]!.getAppArgs
  let bind := lhs.appFn!.headBeta
  unless bind.getAppFn.isConstOf ``Bind.bind do
    throwError "expected a SolanaM bind"
  let args := bind.getAppArgs
  let lemma := mkAppN (mkConst ``LeanSVM.Verify.bind_ok_iff)
    #[args[args.size - 4]!, args[args.size - 3]!, args[args.size - 2]!, args.back!,
      value[1]!, lhs.appArg!, value[2]!]
  let out := (← inferType lemma).getAppArgs.back!
  let proof := mkAppN (mkConst ``Iff.mp) #[ty, out, lemma, .fvar id]
  let goal ← (← getMainGoal).assert result.getId out proof
  let (_, goal) ← goal.intro1P
  replaceMainGoal [goal]

open Lean Meta Elab Tactic in
local elab "keepProofContext " "[" names:ident,* "]" : tactic => withMainContext do
  let keep ← names.getElems.mapM getFVarId
  let goal ← (← getMainGoal).cleanup keep false
  replaceMainGoal [goal]

private theorem signerOk {a : AccountView} {s : SvmState}
    (h : AccountView.isSigner a s = .ok true s) :
    s.readU8 (a + ABI.accIsSignerOffset) ≠ 0 := by
  unfold AccountView.isSigner at h
  step h with b st hr
  obtain ⟨rfl, rfl⟩ := do_rawReadU8_ok hr
  exact bne_iff_ne.mp ((pure_ok_iff ..).mp h).1.symm

private theorem keyOk {a b : Ptr} {s : SvmState}
    (h : pubkeyEq a b s = .ok true s) : readPubkey s a = readPubkey s b :=
  of_decide_eq_true ((do_pubkeyEq_ok h).1.symm)

private theorem nextIndex (i k : UInt64) (h : i < k) :
    (i + 1).toNat = i.toNat + 1 := by
  have := UInt64.lt_iff_toNat_lt.mp h
  have := k.toNat_lt
  exact u64_add_toNat_noWrap (by change i.toNat + 1 < 2 ^ 64; omega)

private theorem pureBranch {α : Type} {R : UInt64 → Prop} {m : SolanaM α} (h : PureM m) :
    WritesWithin R m := WritesWithin.of_pureM_any _ h

private theorem storeByteFrame {R : UInt64 → Prop} {p off : UInt64} {v : UInt8}
    (h : R (p + off)) : WritesWithin R (storeU8 p off v) := by
  apply WritesWithin.weaken _ (WritesWithin.storeU8 p off v)
  intro x hx
  have he := show (1 : UInt64).toNat = 1 from rfl
  unfold inSpan at hx
  rw [he] at hx
  have e : x = p + off := UInt64.toNat_inj.mp (by omega)
  exact e ▸ h

private theorem storeWordFrame {R : UInt64 → Prop} {p off v : UInt64}
    (h : (p + off).toNat + 8 ≤ 2 ^ 64) (hsub : ∀ x, inSpan (p + off) 8 x → R x) :
    WritesWithin R (storeU64 p off v) :=
  WritesWithin.weaken hsub (WritesWithin.storeU64 p off v h)

section Limit
open LimitMatcher

private def OrderBytes (d x : Ptr) : Prop :=
  d.toNat + 256 ≤ x.toNat ∧ x.toNat < d.toNat + 896

private theorem orderAddr {d j : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64) (hj : j < MAX_ORDERS) :
    (orderPtrAt d j).toNat = d.toNat + 256 + j.toNat * 80 := by
  have h := UInt64.lt_iff_toNat_lt.mp hj
  change j.toNat < 8 at h
  unfold orderPtrAt BookOff.ordersBase BookOff.orderStride
  simp only [UInt64.toNat_add, UInt64.toNat_mul, show (256 : UInt64).toNat = 256 from rfl,
    show (80 : UInt64).toNat = 80 from rfl]
  omega

private theorem orderField {d j off : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64)
    (hj : j < MAX_ORDERS) (ho : off.toNat < 80) :
    (orderPtrAt d j + off).toNat = d.toNat + 256 + j.toNat * 80 + off.toNat := by
  have h := UInt64.lt_iff_toNat_lt.mp hj
  change j.toNat < 8 at h
  rw [UInt64.toNat_add, orderAddr hd hj, Nat.mod_eq_of_lt (by omega)]

private theorem orderByte {d j off : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64)
    (hj : j < MAX_ORDERS) (ho : off.toNat < 80) (v : UInt8) :
    WritesWithin (OrderBytes d) (storeU8 (orderPtrAt d j) off v) := by
  apply storeByteFrame
  have h := UInt64.lt_iff_toNat_lt.mp hj
  change j.toNat < 8 at h
  unfold OrderBytes
  rw [orderField hd hj ho]
  omega

private theorem orderWord {d j off : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64)
    (hj : j < MAX_ORDERS) (ho : off.toNat + 8 ≤ 80) (v : UInt64) :
    WritesWithin (OrderBytes d) (storeU64 (orderPtrAt d j) off v) := by
  have h := UInt64.lt_iff_toNat_lt.mp hj
  change j.toNat < 8 at h
  have addr := orderField hd hj (show off.toNat < 80 by omega)
  apply storeWordFrame (by rw [addr]; omega)
  intro x hx
  unfold inSpan at hx
  change _ ∧ x.toNat < _ + 8 at hx
  rw [addr] at hx
  unfold OrderBytes
  omega

private theorem clearSlotFrame {d j : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64)
    (hj : j < MAX_ORDERS) : WritesWithin (OrderBytes d) (clearOrderSlot d j) := by
  have ha := orderAddr hd hj
  have hj' := UInt64.lt_iff_toNat_lt.mp hj
  change j.toNat < 8 at hj'
  have zeroFrame : WritesWithin (OrderBytes d) (zeroWords (orderPtrAt d j) 0 10) := by
    apply WritesWithin.weaken _ (WritesWithin.zeroWords _ _ _
      (by simp only [UInt64.add_zero]; change (orderPtrAt d j).toNat + 80 ≤ _; omega)
      (by decide))
    intro x hx
    unfold inSpanNat at hx
    rw [UInt64.add_zero, ha] at hx
    change _ ∧ x.toNat < _ + 80 at hx
    unfold OrderBytes
    omega
  unfold clearOrderSlot
  apply WritesWithin.bind (pureBranch (PureM.loadU8 _ _))
  intro a
  apply WritesWithin.ite
  · intro _
    apply WritesWithin.bind (pureBranch (PureM.loadU8 _ _))
    intro o
    apply WritesWithin.ite
    · intro ho
      have ho' : o.toUInt64 < MAX_ORDERS := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ho
        exact ho.1
      apply WritesWithin.bind (pureBranch (PureM.loadU8 _ _))
      intro _
      apply WritesWithin.bind (pureBranch (PureM.loadU8 _ _))
      intro _
      apply WritesWithin.ite
      · intro _
        exact WritesWithin.seqRight (orderByte hd ho' (by decide) _) zeroFrame
      · intro _
        exact zeroFrame
    · intro _
      exact zeroFrame
  · intro _
    exact zeroFrame

private theorem clearAllFrame {d : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64) (i : UInt64) :
    WritesWithin (OrderBytes d) (clearAllOrdersLoop d i) := by
  rw [clearAllOrdersLoop]
  apply WritesWithin.dite
  · intro hi
    exact WritesWithin.seqRight (clearSlotFrame hd hi) (clearAllFrame hd (i + 1))
  · intro _
    exact WritesWithin.pure _ _
termination_by 8 - i.toNat
decreasing_by
  have h := UInt64.lt_iff_toNat_lt.mp hi
  change i.toNat < 8 at h
  rw [nextIndex i MAX_ORDERS hi]
  omega

private theorem guardedFrame {m : SolanaM Unit} {R : UInt64 → Prop}
    {c : Bool} {e : UInt64} (h : c = true → WritesWithin R m) :
    WritesWithin R (SolanaM.require c e >>= fun _ => m) := by
  intro s u t run
  cases u
  obtain ⟨hc, run⟩ := bind_require_ok run
  exact h hc s () t run

private theorem placeFrame {d : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64)
    {slot : UInt64} (hs : slot < MAX_ORDERS) {typ buy flags link : UInt8}
    {mid limit trigger rem expiry param : UInt64} :
    WritesWithin (OrderBytes d) (do
      if link != OCO_NONE then
        let partner := link.toUInt64
        SolanaM.require (partner < MAX_ORDERS && partner != slot) LErr.badSlot
        let p := orderPtrAt d partner
        SolanaM.require ((← loadU8 p OrdOff.active) != 0 &&
          (← loadU64 p OrdOff.marketId) == mid) LErr.badSlot
        let back ← loadU8 p OrdOff.ocoLink
        SolanaM.require (back == OCO_NONE || back.toUInt64 == slot) LErr.badSlot
      clearOrderSlot d slot
      let p := orderPtrAt d slot
      storeU8 p OrdOff.active 1
      storeU8 p OrdOff.orderType typ
      storeU8 p OrdOff.makerIsBuy (if buy != 0 then 1 else 0)
      storeU8 p OrdOff.flags flags
      storeU8 p OrdOff.ocoLink link
      storeU64 p OrdOff.marketId mid
      storeU64 p OrdOff.limitPrice limit
      storeU64 p OrdOff.triggerPrice trigger
      storeU64 p OrdOff.remainingQty rem
      storeU64 p OrdOff.expirySlot expiry
      storeU64 p OrdOff.paramA param
      storeU64 p OrdOff.lastFillSlot 0
      if link != OCO_NONE then
        storeU8 (orderPtrAt d link.toUInt64) OrdOff.ocoLink slot.toUInt8) := by
  apply WritesWithin.ite
  · intro hlink
    apply guardedFrame
    intro hp
    have hpartner : link.toUInt64 < MAX_ORDERS := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      exact hp.1
    apply WritesWithin.bind (pureBranch (PureM.loadU8 _ _))
    intro _
    apply WritesWithin.bind (pureBranch (PureM.loadU64 _ _))
    intro _
    apply guardedFrame
    intro _
    apply WritesWithin.bind (pureBranch (PureM.loadU8 _ _))
    intro _
    apply guardedFrame
    intro _
    apply WritesWithin.seqRight (clearSlotFrame hd hs)
    iterate 5 (apply WritesWithin.seqRight (orderByte hd hs (by decide) _))
    iterate 7 (apply WritesWithin.seqRight (orderWord hd hs (by decide) _))
    simpa only [hlink, ↓reduceIte] using
      (orderByte hd hpartner (off := OrdOff.ocoLink) (by decide) slot.toUInt8)
  · intro hlink
    apply WritesWithin.seqRight (clearSlotFrame hd hs)
    iterate 5 (apply WritesWithin.seqRight (orderByte hd hs (by decide) _))
    iterate 7 (apply WritesWithin.seqRight (orderWord hd hs (by decide) _))
    simp only [hlink, ↓reduceIte]
    exact WritesWithin.pure _ _

private theorem bookKeyFrame {d off : Ptr} {s t : SvmState}
    (hd : d.toNat + 896 ≤ 2 ^ 64) (ho : off.toNat + 32 ≤ 256)
    (frame : memEqOutside t.mem s.mem (OrderBytes d)) :
    readPubkey t (d + off) = readPubkey s (d + off) := by
  have hn := u64_add_toNat_noWrap (a := d) (b := off) (by omega)
  refine readPubkey_eq_of_mem_eq_outside (by rw [hn]; omega) frame ?_
  intro x hx h
  have h' := h.1
  unfold inSpan at hx
  change _ ∧ x.toNat < _ + 32 at hx
  rw [hn] at hx
  omega

/-- The three owner operations share the same authentication and preserve all three
    pinned book keys as well as the owner key in the account header. -/
theorem limitMatcher_place_and_cancel_require_owner_signer
    {input : Ptr} {s t : SvmState} {ctx owner : AccountView} {ix : LeanSVM.ByteSlice}
    {prog : Ptr} (parsed : parseStrict2 input PErr.aliasedAccounts s = .ok (ctx, owner, ix, prog) s)
    (hd : ctx.dataPtr.toNat + 896 ≤ 2 ^ 64)
    (run : handlePlaceOrder input s = .ok () t ∨ handleCancelOrder input s = .ok () t ∨
      handleCancelAll input s = .ok () t) :
    s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
    readPubkey s owner.keyPtr = readPubkey s (ctx.dataPtr + BookOff.owner) ∧
    (∀ x, x.toNat < ctx.dataPtr.toNat + 256 → t.mem x = s.mem x) ∧
    readPubkey t (ctx.dataPtr + BookOff.owner) = readPubkey s (ctx.dataPtr + BookOff.owner) ∧
    readPubkey t (ctx.dataPtr + BookOff.percolatorProg) = readPubkey s (ctx.dataPtr + BookOff.percolatorProg) ∧
    readPubkey t (ctx.dataPtr + BookOff.dex) = readPubkey s (ctx.dataPtr + BookOff.dex) := by
  suffices out : s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s owner.keyPtr = readPubkey s (ctx.dataPtr + BookOff.owner) ∧
      memEqOutside t.mem s.mem (OrderBytes ctx.dataPtr) by
    exact ⟨out.1, out.2.1, fun x hx => out.2.2 x (fun h => by have := h.1; omega),
      bookKeyFrame hd (by decide) out.2.2, bookKeyFrame hd (by decide) out.2.2,
      bookKeyFrame hd (by decide) out.2.2⟩
  rcases run with h | h | h
  · unfold handlePlaceOrder at h
    rw [do_bind_pure_ok_iff (PureM.parseStrict2 _ _)] at h
    obtain ⟨_, hp, h⟩ := h
    rw [parsed] at hp
    cases hp
    guard h with _
    peel h using (PureM.isSigner _) with _ hs
    guard h with hsig
    peel h using (PureM.isWritable _) with _ _
    guard h with _
    peel h using (PureM.pubkeyEq _ _) with _ _
    guard h with _
    peel h using (PureM.dataLen _) with _ _
    guard h with _
    have h := bind_loadU32_ok h
    guard h with _
    peel h using (PureM.pubkeyEq _ _) with _ hk
    guard h with hkey
    iterate 5 (readByte h)
    iterate 6 (readWord h)
    guard h with hslot
    guard h with _
    guard h with _
    refine ⟨signerOk (hsig ▸ hs), keyOk (hkey ▸ hk), ?_⟩
    repeat first
      | exact placeFrame hd (of_decide_eq_true hslot) s () t h
      | guard h with _
      | obtain ⟨_, h⟩ | ⟨_, h⟩ := (do_ite_ok_iff ..).mp h
  · unfold handleCancelOrder at h
    rw [do_bind_pure_ok_iff (PureM.parseStrict2 _ _)] at h
    obtain ⟨_, hp, h⟩ := h
    rw [parsed] at hp
    cases hp
    guard h with _
    peel h using (PureM.isSigner _) with _ hs
    guard h with hsig
    peel h using (PureM.isWritable _) with _ _
    guard h with _
    peel h using (PureM.pubkeyEq _ _) with _ _
    guard h with _
    peel h using (PureM.dataLen _) with _ _
    guard h with _
    have h := bind_loadU32_ok h
    guard h with _
    peel h using (PureM.pubkeyEq _ _) with _ hk
    guard h with hkey
    readByte h
    guard h with hslot
    exact ⟨signerOk (hsig ▸ hs), keyOk (hkey ▸ hk),
      clearSlotFrame hd (of_decide_eq_true hslot) s () t h⟩
  · unfold handleCancelAll at h
    rw [do_bind_pure_ok_iff (PureM.parseStrict2 _ _)] at h
    obtain ⟨_, hp, h⟩ := h
    rw [parsed] at hp
    cases hp
    peel h using (PureM.isSigner _) with _ hs
    guard h with hsig
    peel h using (PureM.isWritable _) with _ _
    guard h with _
    peel h using (PureM.pubkeyEq _ _) with _ _
    guard h with _
    peel h using (PureM.dataLen _) with _ _
    guard h with _
    have h := bind_loadU32_ok h
    guard h with _
    peel h using (PureM.pubkeyEq _ _) with _ hk
    guard h with hkey
    exact ⟨signerOk (hsig ▸ hs), keyOk (hkey ▸ hk), clearAllFrame hd 0 s () t h⟩

end Limit

private theorem bindPureValue {α β : Type} {a : α} {f : α → SolanaM β}
    {s t : SvmState} {b : β} (h : ((pure a : SolanaM α) >>= f) s = .ok b t) :
    f a s = .ok b t := h

private theorem svmBindAssoc {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β)
    (g : β → SolanaM γ) : ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
  funext s
  change SolanaM.bind (SolanaM.bind m f) g s = SolanaM.bind m (fun a => SolanaM.bind (f a) g) s
  unfold SolanaM.bind
  cases m s <;> rfl

private theorem iteBind {α β : Type} (c : Prop) [Decidable c] (a b : SolanaM α)
    (f : α → SolanaM β) : ((if c then a else b) >>= f) =
      (if c then a >>= f else b >>= f) := by
  split <;> rfl

private theorem conditionalMapBind {α β γ : Type} (c : Prop) [Decidable c]
    (m : SolanaM α) (g : α → β) (b : β) (f : β → SolanaM γ) :
    ((if c then m >>= fun x => pure (g x) else pure b) >>= f) =
      (if c then m >>= fun x => pure (g x) >>= f else pure b >>= f) := by
  split <;> first | rw [svmBindAssoc] | rfl

private theorem noEarlyFalse {c : Prop} [Decidable c] {m : SolanaM Bool} {s t : SvmState}
    (h : (if c then pure false else m) s = .ok true t) : ¬ c ∧ m s = .ok true t := by
  rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | h
  · exact False.elim (Bool.noConfusion ((pure_ok_iff ..).mp h).1)
  · exact h

private theorem minWord (a b : UInt64) :
    (if a < b then a else b).toNat = min a.toNat b.toNat := by
  split <;> rename_i h
  · exact (Nat.min_eq_left (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h))).symm
  · exact (Nat.min_eq_right (Nat.le_of_not_gt (fun hh => h (UInt64.lt_iff_toNat_lt.mpr hh)))).symm

section Ewma
open EwmaOracle OracleAdapter

/-- The two divisions and two clamps used in the after-hours crank. -/
def ewmaAfterHoursPrice (mark last now move maxStep premium decay horizon : UInt64) :
    SolanaM UInt64 := do
  let up := premium > PREM_ZERO
  let mag := if up then premium - PREM_ZERO else PREM_ZERO - premium
  let capped := if mag < move * 100 then mag else move * 100
  let elapsed := if now > last then now - last else 0
  let dt := if elapsed < decay then elapsed else decay
  let step ← mulDiv64 mark capped POS_SCALE
  let raw ← mulDiv64 step dt horizon
  let nudge := if raw < maxStep then raw else maxStep
  if up then
    return if mark + nudge ≤ MAX_PRICE then mark + nudge else MAX_PRICE
  else
    return if mark > nudge + BPS_DEN then mark - nudge else BPS_DEN

theorem ewmaAfterHoursPrice_exact {mark last now move maxStep premium decay horizon price : UInt64}
    {s t : SvmState} (room : 16 ≤ s.stackSp.toNat)
    (h : ewmaAfterHoursPrice mark last now move maxStep premium decay horizon s = .ok price t) :
    let mag := if premium > PREM_ZERO then premium - PREM_ZERO else PREM_ZERO - premium
    let step := mark.toNat * min mag.toNat (move * 100).toNat / POS_SCALE.toNat
    let raw := step * min (now.toNat - last.toNat) decay.toNat / horizon.toNat
    let nudge := UInt64.ofNat (min raw maxStep.toNat)
    0 < horizon.toNat ∧ price =
      if premium > PREM_ZERO then
        if mark + nudge ≤ MAX_PRICE then mark + nudge else MAX_PRICE
      else if mark > nudge + BPS_DEN then mark - nudge else BPS_DEN := by
  unfold ewmaAfterHoursPrice at h
  step h with first st hFirst
  step h with raw u hRaw
  have ⟨_, h1, hsp, _⟩ := mulDiv64_ok_spec _ _ _ _ _ _ (by omega) hFirst
  have room' : 8 ≤ st.stackSp.toNat := by
    rcases hsp with hs | hs
    · rw [hs]; omega
    · rw [hs, u64_sub_toNat_noWrap (by change 8 ≤ s.stackSp.toNat; omega)]
      change 8 ≤ s.stackSp.toNat - 8
      omega
  have ⟨hz, h2, _, _⟩ := mulDiv64_ok_spec _ _ _ _ _ _ room' hRaw
  rw [minWord] at h1 h2
  have elapsed : (if now > last then now - last else 0).toNat = now.toNat - last.toNat := by
    by_cases hh : last < now
    · rw [ite_eq_left hh, u64_sub_toNat_noWrap (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hh))]
    · rw [ite_eq_right hh, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt fun ht => hh (UInt64.lt_iff_toNat_lt.mpr ht))]
      rfl
  rw [h1, elapsed] at h2
  dsimp only
  rw [← h2]
  have hn : UInt64.ofNat (min raw.toNat maxStep.toNat) = (if raw < maxStep then raw else maxStep) := by
    rw [← minWord raw maxStep, UInt64.ofNat_toNat]
  rw [hn]
  refine ⟨hz, ?_⟩
  split <;> rename_i hp
  · simp only [hp, ↓reduceIte] at h
    exact ((pure_ok_iff ..).mp h).1
  · simp only [hp, ↓reduceIte] at h
    exact ((pure_ok_iff ..).mp h).1

/-- The CPI builder writes the selected price at byte 1 of the 18-byte
    UpdateOracle payload and successfully invokes the signed CPI. -/
theorem ewmaOracle_updateOracle_cpi_builder
    {cfg mkt pda prog : AccountView} {price : UInt64} {bump : UInt8} {s t : SvmState}
    (h : cpiUpdateOracle cfg mkt pda prog price bump s = .ok () t) :
    ∃ buf allocated afterOpcode afterPrice beforeInstruction afterInstruction signers ready,
      stackAlloc 280 s = .ok buf allocated ∧
      storeU8 (buf + 184) 0 IxOp.updateOracle allocated = .ok () afterOpcode ∧
      storeU64 (buf + 184) 1 price afterOpcode = .ok () afterPrice ∧
      writeInstruction buf prog.keyPtr (buf + 40) 2 (buf + 184) 18 beforeInstruction =
        .ok () afterInstruction ∧
      writeEwoPdaSeeds (buf + 208) cfg.keyPtr bump afterInstruction = .ok signers ready ∧
      sysInvokeSignedC buf (buf + 72) 2 signers 1 ready = .ok 0 t ∧
      t.cpiTrace = ready.cpiTrace ++
        [decodeCpiInvocation ready.mem buf (buf + 72) 2 signers 1 ready.callerProgramId ready.txDataAllocated] := by
  unfold cpiUpdateOracle at h
  step h with buf allocated hAlloc
  step h with _ afterOpcode hOp
  step h with _ afterPrice hPrice
  iterate 5 (step h with _ _ _)
  step h with _ beforeInstruction _
  step h with _ afterInstruction hIx
  step h with signers ready hSeeds
  step h with rc post hInvoke
  obtain ⟨hr, ht⟩ := (require_ok_iff ..).mp h
  have hr0 : rc = 0 := beq_iff_eq.mp hr
  have cpi : sysInvokeSignedC buf (buf + 72) 2 signers 1 ready = .ok 0 t := by
    simpa only [hr0, ht] using hInvoke
  exact ⟨buf, allocated, afterOpcode, afterPrice, beforeInstruction, afterInstruction, signers, ready,
    hAlloc, hOp, hPrice, hIx, hSeeds, cpi, (sysInvokeSignedC_cpiTrace_spec buf (buf + 72) 2 signers 1 ready t 0 cpi).1 rfl⟩

def CrankReturn (cfg mkt pda prog : AccountView) (next curSlot : UInt64)
    (bump : UInt8) (t : SvmState) : Prop :=
  ∃ beforeCpi afterCpi afterPrice afterSlot,
    cpiUpdateOracle cfg mkt pda prog next bump beforeCpi = .ok () afterCpi ∧
    storeU64 cfg.dataPtr EwoOff.ewmaPrice next afterCpi = .ok () afterPrice ∧
    storeU64 cfg.dataPtr EwoOff.lastCrankSlot curSlot afterPrice = .ok () afterSlot ∧
    (t = afterSlot ∨ storeU8 cfg.dataPtr EwoOff.state STATE_TERMINATED afterSlot = .ok () t)

def LiveCrankPrice (d m mark last now move maxStep rawP : UInt64)
    (empty confOk : Bool) (ready : SvmState) (next : UInt64) : Prop :=
  let prem := ready.readU64 (m + MktOff.premiumEwma)
  if rawP > 0 && confOk then
    next = computeSettleStepU64 mark (if rawP < BPS_DEN then BPS_DEN else rawP) maxStep empty
  else if empty then next = mark
  else if prem == 0 || prem == PREM_ZERO then next = mark
  else ∃ after, ewmaAfterHoursPrice mark last now move maxStep prem
    (ready.readU64 (d + EwoOff.decaySlots)) (ready.readU64 (d + EwoOff.markHorizonSlots))
    ready = .ok next after

/-- The compiled crank passes the computed step to the Core CPI builder and persists that
    price. The fallback reads the two time parameters from the config at the fallback. -/
theorem ewmaOracle_crank_binds_horizon_and_cpi_price
    {input : Ptr} {s t : SvmState} (h : EwmaOracle.handleCrank input s = .ok () t) :
    ∃ (n : UInt64) (cfg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (mkt live pda prog : AccountView) (now : UInt64) (ts : UInt64)
      (clockState boundState : SvmState) (maxStep next : UInt64),
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok live s ∧
      AccountView.nextCursor live s = .ok pda s ∧
      AccountView.nextCursor pda s = .ok prog s ∧
      getClockSlotAndTs s = .ok (now, ts) clockState ∧
      let d := cfg.dataPtr
      let m := AccountView.dataPtr mkt
      let mark := clockState.readU64 (m + MktOff.markPrice)
      let last := clockState.readU64 (m + MktOff.lastOracleSlot)
      let move := clockState.readU64 (m + MktOff.maxMoveBps)
      let empty := clockState.readU64 (m + MktOff.oiLong) == 0 &&
        clockState.readU64 (m + MktOff.oiShort) == 0 &&
        clockState.readU64 (m + MktOff.rawBasisLong) == 0 &&
        clockState.readU64 (m + MktOff.rawBasisShort) == 0
      mulDiv64 mark (if now == last + 1 && move > 1 then move >>> 1 else move)
        BPS_DEN clockState = .ok maxStep boundState ∧
      CrankReturn cfg mkt pda prog next now (boundState.readU8 (d + EwoOff.pdaBump)) t ∧
      (if s.readU8 (d + EwoOff.state) == STATE_SETTLING then
        next = computeSettleStepU64 mark (boundState.readU64 (d + EwoOff.settledPrice)) maxStep empty
      else
        ∃ rawP rawC feedState ready confOk,
          parseOracleFeed live (d + EwoOff.liveFeed) (d + EwoOff.liveFeedOwner) (d + EwoOff.liveFeedId)
            (boundState.readU8 (d + EwoOff.feedKind))
            ((boundState.readU8 (d + EwoOff.flags) &&& FLAG_PIN_LIVE_FID) != 0)
            true (boundState.readU64 (d + EwoOff.maxFeedAge)) now ts boundState =
              .ok (rawP, rawC) feedState ∧
          (if rawP > 0 then do
            let maxC ← mulDiv64 rawP (boundState.readU64 (d + EwoOff.maxConfBps)) BPS_DEN
            return decide (rawC ≤ maxC)
          else pure false : SolanaM Bool) feedState = .ok confOk ready ∧
          LiveCrankPrice d m mark last now move maxStep rawP empty confOk ready next) := by
  unfold EwmaOracle.handleCrank at h
  rw [do_bind_pure_ok_iff (PureM.parseIxOnly _)] at h
  obtain ⟨⟨n, cfg, ix, progId⟩, hp, h⟩ := h
  guard h with _
  peel h using (PureM.nextCursor _) with mkt hm
  peel h using (PureM.nextCursor _) with live hl
  peel h using (PureM.nextCursor _) with pda hd
  peel h using (PureM.nextCursor _) with prog hg
  iterate 5 (replace h := bind_rawLoadU8_ok h)
  guard h with _
  peel h using (PureM.isWritable _) with _ _
  guard h with _
  peel h using (PureM.pubkeyEq _ _) with _ _
  guard h with _
  peel h using (PureM.dataLen _) with _ _
  guard h with _
  replace h := bind_loadU32_ok h
  guard h with _
  readByte h
  guard h with _
  iterate 3
    peel h using (PureM.pubkeyEq _ _) with _ _
    guard h with _
  peel h using (PureM.dataLen _) with _ _
  guard h with _
  replace h := bind_loadU32_ok h
  guard h with _
  rw [bind_ok_iff] at h
  obtain ⟨⟨now, ts⟩, clockState, hc, h⟩ := h
  iterate 7 (readWord h)
  step h with maxStep boundState hb
  readByte h
  let d := cfg.dataPtr
  let m := AccountView.dataPtr mkt
  let mark := clockState.readU64 (m + MktOff.markPrice)
  let last := clockState.readU64 (m + MktOff.lastOracleSlot)
  let move := clockState.readU64 (m + MktOff.maxMoveBps)
  let empty := clockState.readU64 (m + MktOff.oiLong) == 0 &&
    clockState.readU64 (m + MktOff.oiShort) == 0 &&
    clockState.readU64 (m + MktOff.rawBasisLong) == 0 &&
    clockState.readU64 (m + MktOff.rawBasisShort) == 0
  let bump := boundState.readU8 (d + EwoOff.pdaBump)
  have finish {st : SvmState} {next : UInt64}
      (h : (do
        cpiUpdateOracle cfg mkt pda prog next bump
        storeU64 d EwoOff.ewmaPrice next
        storeU64 d EwoOff.lastCrankSlot now : SolanaM Unit) st = .ok () t) :
      CrankReturn cfg mkt pda prog next now bump t := by
    step h with _ s1 hCpi
    step h with _ s2 hPrice
    exact ⟨st, s1, s2, t, hCpi, hPrice, h, Or.inl rfl⟩
  by_cases hs : (s.readU8 (d + EwoOff.state) == STATE_SETTLING) = true
  · rw [ite_eq_left hs] at h
    readWord h
    let next := computeSettleStepU64 mark (boundState.readU64 (d + EwoOff.settledPrice)) maxStep empty
    step h with _ s1 hCpi
    step h with _ s2 hPrice
    step h with _ s3 hSlot
    refine ⟨n, cfg, ix, progId, mkt, live, pda, prog, now, ts, clockState, boundState, maxStep,
      next, hp, hm, hl, hd, hg, hc, hb, ⟨boundState, s1, s2, s3, hCpi, hPrice, hSlot, ?_⟩, ?_⟩
    · rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inr h
      · exact Or.inl ((pure_ok_iff ..).mp h).2
    · change (if (s.readU8 (d + EwoOff.state) == STATE_SETTLING) = true then _ else _)
      rw [ite_eq_left hs]
  · rw [ite_eq_right hs] at h
    iterate 2 (readByte h)
    iterate 2 (readWord h)
    rw [bind_ok_iff] at h
    obtain ⟨⟨rawP, rawC⟩, feedState, hf, h⟩ := h
    dsimp only at h
    rw [← conditionalMapBind] at h
    step h with confOk ready hConf
    have choose : ∃ next, CrankReturn cfg mkt pda prog next now bump t ∧
        LiveCrankPrice d m mark last now move maxStep rawP empty confOk ready next := by
      unfold LiveCrankPrice
      by_cases liveOk : (decide (rawP > 0) && confOk) = true
      · rw [ite_eq_left liveOk] at h
        replace h := bind_pure_ok h
        simp only [liveOk, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
        exact ⟨_, finish h, by rw [ite_eq_left liveOk]⟩
      · rw [ite_eq_right liveOk] at h
        have hLiveF : (decide (rawP > 0) && confOk) = false := Bool.eq_false_iff.mpr liveOk
        by_cases he : empty = true
        · rw [ite_eq_left he] at h
          replace h := bind_pure_ok h
          have he' := he; dsimp only [empty, m] at he'
          simp only [hLiveF, he', Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
          exact ⟨mark, finish h, by rw [ite_eq_right liveOk, ite_eq_left he]⟩
        · rw [ite_eq_right he] at h
          have hEmptyF : empty = false := Bool.eq_false_iff.mpr he
          have hEmptyF' := hEmptyF; dsimp only [empty, m] at hEmptyF'
          readWord h
          let prem := ready.readU64 (m + MktOff.premiumEwma)
          by_cases hz : (prem == 0 || prem == PREM_ZERO) = true
          · rw [ite_eq_left hz] at h
            replace h := bind_pure_ok h
            simp only [hLiveF, hEmptyF', Bool.not_false, Bool.and_self, ↓reduceIte] at h
            guard h with hNe
            simp at hNe
          · rw [ite_eq_right hz] at h
            iterate 2 (readWord h)
            step h with first intermediate hFirst
            step h with raw after hRaw
            rw [← iteBind] at h
            step h with next nextState hNext
            simp only [hLiveF, hEmptyF', Bool.not_false, Bool.and_self, ↓reduceIte] at h
            guard h with _
            have hPrice : ewmaAfterHoursPrice mark last now move maxStep prem
                (ready.readU64 (d + EwoOff.decaySlots)) (ready.readU64 (d + EwoOff.markHorizonSlots))
                ready = .ok next nextState := by
              unfold ewmaAfterHoursPrice
              exact (bind_ok_iff ..).mpr ⟨first, intermediate, hFirst,
                (bind_ok_iff ..).mpr ⟨raw, after, hRaw, hNext⟩⟩
            exact ⟨next, finish h, by
              rw [ite_eq_right liveOk, ite_eq_right he, ite_eq_right hz]
              exact ⟨nextState, hPrice⟩⟩
    obtain ⟨next, ret, price⟩ := choose
    refine ⟨n, cfg, ix, progId, mkt, live, pda, prog, now, ts, clockState, boundState, maxStep,
      next, hp, hm, hl, hd, hg, hc, hb, ret, ?_⟩
    rw [ite_eq_right hs]
    exact ⟨rawP, rawC, feedState, ready, confOk, hf, hConf, price⟩

end Ewma

private theorem mulStep {a b den q : UInt64} {s t : SvmState}
    (lo : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : mulDiv64 a b den s = .ok q t) :
    q.toNat = a.toNat * b.toNat / den.toNat ∧
    s.stackSp.toNat ≤ t.stackSp.toNat + 8 ∧ t.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    memEqOutside t.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by
  have spec := mulDiv64_ok_spec _ _ _ _ _ _ lo h
  refine ⟨spec.2.1, ?_, ?_, WritesWithin.mulDiv64_stack_frame _ _ _ _ _ _ lo hi h⟩
  all_goals
    rcases spec.2.2.1 with hs | hs
    · rw [hs]; omega
    · rw [hs, u64_sub_toNat_noWrap (show (8 : UInt64).toNat ≤ s.stackSp.toNat from lo),
        show (8 : UInt64).toNat = 8 from rfl]
      omega

section Matcher
open Matcher

/-- Membership is witnessed by an index read by the executable allowlist loop. -/
private theorem matcherAllowed {d mid i count : UInt64} {s t : SvmState}
    (h : checkMarketAllowedLoop d mid i count s = .ok () t) :
    ∃ j, i ≤ j ∧ j < count ∧ s.readU64 (d + (PropOff.allowedMarkets + j * 8)) = mid ∧ t = s := by
  rw [checkMarketAllowedLoop] at h
  by_cases hi : i < count
  · rw [dite_eq_left hi] at h
    readWord h
    rcases (do_ite_ok_iff ..).mp h with ⟨he, h⟩ | ⟨_, h⟩
    · exact ⟨i, UInt64.le_refl _, hi, beq_iff_eq.mp he, ((pure_ok_iff ..).mp h).2⟩
    · obtain ⟨j, hj, hk, hm, ht⟩ := matcherAllowed h
      have hn := nextIndex i count hi
      exact ⟨j, UInt64.le_iff_toNat_le.mpr (by have := UInt64.le_iff_toNat_le.mp hj; omega), hk, hm, ht⟩
  · rw [dite_eq_right hi] at h
    exact False.elim (do_fail_ne_ok _ _ _ _ h)
termination_by count.toNat - i.toNat
decreasing_by
  rw [nextIndex i count hi]
  have := UInt64.lt_iff_toNat_lt.mp hi
  omega

private theorem scanPure (ix i k maxFill : UInt64) (b a : Notional) :
    PureM (scanBatchNotionals ix i k maxFill b a) := by
  rw [scanBatchNotionals]
  apply PureM.dite
  · intro hi
    apply PureM.bind (PureM.loadU8 _ _); intro _
    apply PureM.bind (PureM.loadU8 _ _); intro _
    apply PureM.bind (PureM.loadU64 _ _); intro _
    apply PureM.bind (PureM.loadU64 _ _); intro _
    apply PureM.bind (PureM.require _ _); intro _
    apply PureM.ite <;> intro _
    · exact scanPure _ _ _ _ _ _
    · exact scanPure _ _ _ _ _ _
  · intro _
    exact PureM.pure _
termination_by k.toNat - i.toNat
decreasing_by all_goals
  rw [nextIndex i k hi]
  have := UInt64.lt_iff_toNat_lt.mp hi
  omega

private def QuoteFrame (d i k x : UInt64) : Prop :=
  (d.toNat + 16 + i.toNat * 16 ≤ x.toNat ∧ x.toNat < d.toNat + 16 + k.toNat * 16) ∨
  x.toNat < STACK_MEM_HI.toNat

private theorem quoteAddr {d j : UInt64} (hd : d.toNat + 272 ≤ 2 ^ 64)
    (hj : j.toNat < 8) :
    (d + (PropOff.quotesBase + j * 16)).toNat = d.toNat + 16 + j.toNat * 16 ∧
    (d + ((PropOff.quotesBase + j * 16) + 8)).toNat = d.toNat + 16 + j.toNat * 16 + 8 := by
  simp only [PropOff.quotesBase, UInt64.toNat_add, UInt64.toNat_mul,
    show (8 : UInt64).toNat = 8 from rfl, show (16 : UInt64).toNat = 16 from rfl]
  omega

private theorem allowedAddr {d j : UInt64} (hd : d.toNat + 272 ≤ 2 ^ 64)
    (hj : j.toNat < 8) :
    (d + (PropOff.allowedMarkets + j * 8)).toNat = d.toNat + 208 + j.toNat * 8 := by
  simp only [PropOff.allowedMarkets, UInt64.toNat_add, UInt64.toNat_mul,
    show (208 : UInt64).toNat = 208 from rfl, show (8 : UInt64).toNat = 8 from rfl]
  omega

private theorem wordStable {s t : SvmState} {R : UInt64 → Prop} {p : UInt64}
    (h : memEqOutside t.mem s.mem R) (hw : p.toNat + 8 ≤ 2 ^ 64)
    (hf : ∀ x, p.toNat ≤ x.toNat → x.toNat < p.toNat + 8 → ¬ R x) :
    t.readU64 p = s.readU64 p := by
  apply readU64_eq_of_mem_eq_outside hw h
  intro x hx
  exact hf x hx.1 hx.2

private theorem byteStable {s t : SvmState} {R : UInt64 → Prop} {p : UInt64}
    (h : memEqOutside t.mem s.mem R) (hf : ¬ R p) : t.readU8 p = s.readU8 p := h p hf

private theorem wordStoreMem {s : SvmState} {a v : UInt64} (h : a.toNat + 8 ≤ 2 ^ 64) :
    memEqOutside (s.writeU64 a v).mem s.mem (inSpan a 8) :=
  fun _ hx => mem_writeU64_outside_span _ _ _ _ h hx

/-- The runtime spread for an offer, before adding the impact term. -/
def matcherLegSpread (mode side : UInt8) (buy sell : UInt64) : UInt64 :=
  if offerIsBuying mode side then buy else sell

/-- The exact price written by an accepted leg, with unsigned flooring as in the program. -/
def matcherLegPrice (mode side : UInt8) (requested mark maxMove maxFill impact buy sell : UInt64) :
    Nat :=
  let qty := (cappedFill requested maxFill).toNat
  let rawBps := (matcherLegSpread mode side buy sell).toNat + qty * impact.toNat / POS_SCALE.toNat
  let delta := mark.toNat * min rawBps maxMove.toNat / BPS_DEN.toNat
  if offerIsBuying mode side then mark.toNat + delta else max 1 (mark.toNat - delta)

def ExactLeg (s t : SvmState) (d ix j nAllowed maxFill buy sell : UInt64) : Prop :=
  let o := ix + 32 + j * 48
  let mid := s.readU64 (o + 8)
  let qty := s.readU64 (o + 16)
  let mark := s.readU64 (o + 32)
  let move := s.readU64 (o + 40)
  let impact := s.readU64 (d + PropOff.impactBps)
  checkMarketAllowedLoop d mid 0 nAllowed s = .ok () s ∧
  (∃ a, a < nAllowed ∧ mid = s.readU64 (d + (PropOff.allowedMarkets + a * 8))) ∧
  (t.readU64 (d + (PropOff.quotesBase + j * 16))).toNat =
    matcherLegPrice (s.readU8 (o + 0)) (s.readU8 (o + 1)) qty mark move maxFill impact buy sell

private theorem checkSame {d mid count : UInt64} {s t : SvmState}
    (hw : ∀ j, j < count →
      t.readU64 (d + (PropOff.allowedMarkets + j * 8)) =
        s.readU64 (d + (PropOff.allowedMarkets + j * 8))) (i : UInt64) :
    checkMarketAllowedLoop d mid i count t = .ok () t →
    checkMarketAllowedLoop d mid i count s = .ok () s := by
  conv => lhs; rw [checkMarketAllowedLoop]
  conv => rhs; rw [checkMarketAllowedLoop]
  by_cases hi : i < count
  · rw [dite_eq_left hi]
    intro h
    readWord h
    rw [hw i hi] at h
    change (if (s.readU64 (d + (PropOff.allowedMarkets + i * 8)) == mid) = true then
        (pure () : SolanaM Unit) else checkMarketAllowedLoop d mid (i + 1) count) s = _
    by_cases he : (s.readU64 (d + (PropOff.allowedMarkets + i * 8)) == mid) = true
    · rw [ite_eq_left he]
      rfl
    · rw [ite_eq_right he] at h ⊢
      exact checkSame hw (i + 1) h
  · rw [dite_eq_right hi]
    intro h
    exact False.elim (do_fail_ne_ok _ _ _ _ h)
termination_by count.toNat - i.toNat
decreasing_by
  rw [nextIndex i count hi]
  have := UInt64.lt_iff_toNat_lt.mp hi
  omega

private theorem legPriceOk (buying : Bool) (mark delta : UInt64)
    {_price : UInt64} {s t : SvmState}
    (h : (if buying then checkedAdd64 mark delta
      else pure (if mark > delta then mark - delta else 1)) s = .ok _price t) :
    _price.toNat = (if buying then mark.toNat + delta.toNat else max 1 (mark.toNat - delta.toNat)) ∧ t = s := by
  cases hb : buying
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
    refine ⟨?_, rfl⟩
    by_cases hc : delta < mark
    · have hn := UInt64.lt_iff_toNat_lt.mp hc
      rw [ite_eq_left hc, u64_sub_toNat_noWrap (by omega), Nat.max_eq_right (by omega)]
    · have hn : mark.toNat ≤ delta.toNat := Nat.le_of_not_gt (fun hh => hc (UInt64.lt_iff_toNat_lt.mpr hh))
      rw [ite_eq_right hc, Nat.sub_eq_zero_of_le hn]
      rfl
  · simp only [hb, ↓reduceIte] at h ⊢
    exact (checkedAdd64_ok_iff ..).mp h |>.2.2

private theorem exactQuoteLoop {d ix buy sell maxFill count i k : UInt64} {origin s t : SvmState}
    (hd : d.toNat + 272 ≤ 2 ^ 64) (ha : STACK_MEM_HI.toNat ≤ d.toNat)
    (hk : k.toNat ≤ 8) (hc : count.toNat ≤ 8)
    (hl : 16 * (k.toNat - i.toNat) ≤ s.stackSp.toNat) (hh : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (outsideIx : ∀ j : UInt64, j < k →
      ∀ x : UInt64, (ix + 32 + j * 48).toNat ≤ x.toNat →
        x.toNat < (ix + 32 + j * 48).toNat + 48 → ¬ QuoteFrame d 0 k x)
    (ixNW : ∀ j : UInt64, j < k → (ix + 32 + j * 48).toNat + 48 ≤ 2 ^ 64)
    (prior : memEqOutside s.mem origin.mem (QuoteFrame d 0 k))
    (h : quoteBatchOffersLoop d ix buy sell maxFill count i k s = .ok () t) :
    memEqOutside t.mem s.mem (QuoteFrame d i k) ∧
      ∀ j, i ≤ j → j < k → ExactLeg origin t d ix j count maxFill buy sell := by
  rw [quoteBatchOffersLoop] at h
  by_cases hi : i < k
  · rw [dite_eq_left hi] at h
    let o := ix + 32 + i * 48
    have hin := UInt64.lt_iff_toNat_lt.mp hi
    have hinc := nextIndex i k hi
    have hneed : 16 ≤ s.stackSp.toNat := by omega
    have ixOffset (off : UInt64) (hf : off.toNat < 48) :
        (o + off).toNat = o.toNat + off.toNat :=
      u64_add_toNat_noWrap (by have := ixNW i hi; change o.toNat + 48 ≤ _ at this; omega)
    have wIx (off : UInt64) (hf : off.toNat + 8 ≤ 48) :
        s.readU64 (o + off) = origin.readU64 (o + off) := by
      have ho := ixOffset off (by omega)
      apply wordStable prior (by rw [ho]; have := ixNW i hi; change o.toNat + 48 ≤ _ at this; omega)
      intro x h1 h2
      rw [ho] at h1 h2
      exact outsideIx i hi x (by change o.toNat ≤ x.toNat; omega)
        (by change x.toNat < o.toNat + 48; omega)
    have bIx (off : UInt64) (hf : off.toNat < 48) :
        s.readU8 (o + off) = origin.readU8 (o + off) := by
      apply byteStable prior
      exact outsideIx i hi _ (by change o.toNat ≤ _; rw [ixOffset off hf]; omega)
        (by change _ < o.toNat + 48; rw [ixOffset off hf]; omega)
    have wAllow (j : UInt64) (hj : j < count) :
        s.readU64 (d + (PropOff.allowedMarkets + j * 8)) =
          origin.readU64 (d + (PropOff.allowedMarkets + j * 8)) := by
      have hn := UInt64.lt_iff_toNat_lt.mp hj
      have addr := allowedAddr hd (show j.toNat < 8 by omega)
      apply wordStable prior (by rw [addr]; omega)
      intro x h1 h2 hx
      rw [addr] at h1 h2
      rcases hx with ⟨_, hx⟩ | hx <;> omega
    have wImpact : s.readU64 (d + PropOff.impactBps) = origin.readU64 (d + PropOff.impactBps) := by
      have addr : (d + PropOff.impactBps).toNat = d.toNat + 184 :=
        u64_add_toNat_noWrap (by change d.toNat + 184 < _; omega)
      apply wordStable prior (by rw [addr]; omega)
      intro x h1 h2 hx
      rw [addr] at h1 h2
      rcases hx with ⟨_, hx⟩ | hx <;> omega
    iterate 2 (readByte h)
    iterate 4 (readWord h)
    guard h with hparams
    step h with _ allowed hAllowed
    obtain ⟨jAllowed, _, hjAllowed, hmid, same⟩ := matcherAllowed hAllowed
    rw [same] at h hAllowed
    readWord h
    step h with imp s1 hImp
    obtain ⟨eqImp, sp1, hi1, f1⟩ := mulStep (by omega) hh hImp
    step h with raw s2 hRaw
    obtain ⟨_, _, eqRaw, eqS2⟩ := (checkedAdd64_ok_iff ..).mp hRaw
    rw [eqS2] at h
    step h with delta s3 hDelta
    obtain ⟨eqDelta, sp3, hi3, f3⟩ := mulStep (by omega) hi1 hDelta
    rw [← iteBind] at h
    step h with price s4 hPrice
    obtain ⟨eqPrice, eqState⟩ := legPriceOk _ _ _ hPrice
    rw [eqState] at h
    replace h := bind_storeU64_ok h
    replace h := bind_storeU64_ok h
    let p := d + (PropOff.quotesBase + i * 16)
    let q := d + ((PropOff.quotesBase + i * 16) + 8)
    let fill := cappedFill (s.readU64 (o + 16)) maxFill
    let w := (s3.writeU64 p price).writeU64 q fill
    have ⟨ap, aq⟩ := quoteAddr hd (show i.toNat < 8 by omega)
    have preTail : memEqOutside w.mem s.mem (QuoteFrame d i k) := by
      intro x hx
      have noStack : ¬ x.toNat < STACK_MEM_HI.toNat := fun a => hx (Or.inr a)
      have np : ¬ inSpan p 8 x := by
        intro ha
        apply hx
        left
        change _ ∧ x.toNat < _ + 8 at ha
        change _ ≤ x.toNat ∧ x.toNat < _
        change p.toNat = _ at ap
        rw [ap] at ha
        omega
      have nq : ¬ inSpan q 8 x := by
        intro ha
        apply hx
        left
        change _ ∧ x.toNat < _ + 8 at ha
        change q.toNat = _ at aq
        rw [aq] at ha
        omega
      exact (wordStoreMem (by change q.toNat = _ at aq; rw [aq]; omega) x nq).trans
        ((wordStoreMem (by change p.toNat = _ at ap; rw [ap]; omega) x np).trans
          ((f3 x noStack).trans (f1 x noStack)))
    have prior' : memEqOutside w.mem origin.mem (QuoteFrame d 0 k) := by
      intro x hx
      exact (preTail x (fun h => hx (h.elim (fun ⟨a,b⟩ => Or.inl ⟨by change d.toNat + 16 ≤ x.toNat; omega,b⟩) Or.inr))).trans (prior x hx)
    have frameTail := exactQuoteLoop hd ha hk hc
      (s := w) (i := i + 1) (by
        change 16 * (k.toNat - (i + 1).toNat) ≤ s3.stackSp.toNat
        rw [hinc]
        omega) hi3 outsideIx ixNW prior' h
    refine ⟨?_, ?_⟩
    · intro x hx
      refine (frameTail.1 x (fun h => hx (h.elim (fun ⟨a,b⟩ => ?_) Or.inr))).trans (preTail x hx)
      rw [hinc] at a
      exact Or.inl ⟨by omega, b⟩
    · intro j hji hjk
      by_cases hj : j = i
      · subst j
        have qp : t.readU64 p = price := by
          change p.toNat = _ at ap
          change q.toNat = _ at aq
          rw [wordStable frameTail.1 (p := p) (by rw [ap]; omega) (by
            intro x h1 h2 hx
            rw [ap] at h1 h2
            rcases hx with ⟨hx, _⟩ | hx
            · rw [hinc] at hx; omega
            · omega)]
          change ((s3.writeU64 p price).writeU64 q fill).readU64 p = price
          have sep : spansDisjoint q 8 p 8 := Or.inr (by
            rw [ap, aq]
            exact Nat.le_refl _)
          rw [readU64_writeU64_disjoint_span _ q p _ (by rw [aq]; omega)
            (by rw [ap]; omega) sep, readU64_writeU64_same']
        refine ⟨?_, ⟨jAllowed, hjAllowed, ?_⟩, ?_⟩
        · rw [← wIx 8 (by decide)]
          exact checkSame wAllow 0 hAllowed
        · rw [← wIx 8 (by decide), ← wAllow jAllowed hjAllowed, hmid]
        · change (t.readU64 p).toNat = _
          rw [qp, ← bIx 0 (by decide), ← bIx 1 (by decide), ← wIx 16 (by decide),
            ← wIx 32 (by decide), ← wIx 40 (by decide), ← wImpact]
          rw [eqPrice, eqDelta]
          unfold matcherLegPrice matcherLegSpread
          rw [show (if s.readU64 (o + 40) < raw then s.readU64 (o + 40) else raw).toNat =
              min raw.toNat (s.readU64 (o + 40)).toNat from (minWord _ _).trans (Nat.min_comm ..),
            eqRaw, eqImp]
      · have hnext : i + 1 ≤ j := UInt64.le_iff_toNat_le.mpr (by
          rw [hinc]
          have hle := UInt64.le_iff_toNat_le.mp hji
          have hne : j.toNat ≠ i.toNat := fun hh => hj (UInt64.toNat_inj.mp hh)
          omega)
        exact frameTail.2 j hnext hjk
  · rw [dite_eq_right hi] at h
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    refine ⟨fun _ _ => rfl, fun j hij hjk => False.elim ?_⟩
    exact hi (UInt64.lt_iff_toNat_lt.mpr (by
      have := UInt64.le_iff_toNat_le.mp hij
      have := UInt64.lt_iff_toNat_lt.mp hjk
      omega))
termination_by k.toNat - i.toNat
decreasing_by rw [hinc]; omega

/-- The two limbs of the executable notional accumulator, interpreted as a natural. -/
def matcherNotional (n : Notional) : Nat := n.hi.toNat * 2 ^ 64 + n.lo.toNat

private theorem notionalHighStep (n : Notional) (qty mark : UInt64) (hp : mark ≤ MAX_PRICE) :
    (n.addProduct qty mark).hi.toNat ≤ n.hi.toNat + 1_000_000_000_001 := by
  have hm : mark.toNat ≤ 1_000_000_000_000 := UInt64.le_iff_toNat_le.mp hp
  have prod : qty.toNat * mark.toNat ≤ 2 ^ 64 * 1_000_000_000_000 := by
    exact Nat.mul_le_mul (Nat.le_of_lt qty.toNat_lt) hm
  have wide : (Core.Kernels.mulHi64 qty mark).toNat ≤ 1_000_000_000_000 := by
    rw [Core.Kernels.Specs.mulHi64_spec]
    exact (Nat.div_le_iff_le_mul (by decide)).2 (by omega)
  have carry : (if n.lo + qty * mark < n.lo then (1 : UInt64) else 0).toNat ≤ 1 := by
    split <;> decide
  have addLe (x y : UInt64) : (x + y).toNat ≤ x.toNat + y.toNat := by
    rw [UInt64.toNat_add]
    exact Nat.mod_le ..
  change (n.hi + Core.Kernels.mulHi64 qty mark +
    (if n.lo + qty * mark < n.lo then 1 else 0)).toNat ≤ _
  have h1 := addLe n.hi (Core.Kernels.mulHi64 qty mark)
  have h2 := addLe (n.hi + Core.Kernels.mulHi64 qty mark)
    (if n.lo + qty * mark < n.lo then 1 else 0)
  omega

private theorem highAccumulate {x y m n : Nat}
    (hs : x ≤ y + 1_000_000_000_001) (hn : m + 1 = n) :
    x + m * 1_000_000_000_001 ≤ y + n * 1_000_000_000_001 := by
  subst n
  rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem scanHigh {ix i k maxFill : UInt64} {b a outB outA : Notional} {s : SvmState}
    (h : scanBatchNotionals ix i k maxFill b a s = .ok (outB, outA) s) :
    outB.hi.toNat ≤ b.hi.toNat + (k.toNat - i.toNat) * 1_000_000_000_001 ∧
    outA.hi.toNat ≤ a.hi.toNat + (k.toNat - i.toNat) * 1_000_000_000_001 := by
  rw [scanBatchNotionals] at h
  by_cases hi : i < k
  · rw [dite_eq_left hi] at h
    iterate 2 (readByte h)
    iterate 2 (readWord h)
    guard h with hp
    have inc := nextIndex i k hi
    have il := UInt64.lt_iff_toNat_lt.mp hi
    let qty := cappedFill (s.readU64 (ix + 32 + i * 48 + 16)) maxFill
    let mark := s.readU64 (ix + 32 + i * 48 + 32)
    have markOk : mark ≤ MAX_PRICE := of_decide_eq_true hp
    have countStep : (k.toNat - (i + 1).toNat) + 1 = k.toNat - i.toNat := by
      rw [inc]
      omega
    have unchanged (x : Nat) :
        x + (k.toNat - (i + 1).toNat) * 1_000_000_000_001 ≤
          x + (k.toNat - i.toNat) * 1_000_000_000_001 :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (by rw [← countStep]; exact Nat.le_succ _)) _
    rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨hb, ha⟩ := scanHigh (i := i + 1) (b := b.addProduct qty mark) (a := a) h
      exact ⟨Nat.le_trans hb (highAccumulate (notionalHighStep b qty mark markOk) countStep),
        Nat.le_trans ha (unchanged _)⟩
    · obtain ⟨hb, ha⟩ := scanHigh (i := i + 1) (b := b) (a := a.addProduct qty mark) h
      exact ⟨Nat.le_trans hb (unchanged _),
        Nat.le_trans ha (highAccumulate (notionalHighStep a qty mark markOk) countStep)⟩
  · rw [dite_eq_right hi] at h
    obtain ⟨he, _⟩ := (pure_ok_iff ..).mp h
    cases he
    exact ⟨Nat.le_add_right .., Nat.le_add_right ..⟩
termination_by k.toNat - i.toNat
decreasing_by all_goals rw [inc]; omega

private theorem scanFits {ix k maxFill : UInt64} {outB outA : Notional} {s : SvmState}
    (hk : k.toNat ≤ 8)
    (h : scanBatchNotionals ix 0 k maxFill ⟨0, 0⟩ ⟨0, 0⟩ s = .ok (outB, outA) s) :
    matcherNotional outB * 5000 < 2 ^ 128 ∧ matcherNotional outA * 5000 < 2 ^ 128 := by
  obtain ⟨hb, ha⟩ := scanHigh h
  change outB.hi.toNat ≤ 0 + (k.toNat - 0) * _ at hb
  change outA.hi.toNat ≤ 0 + (k.toNat - 0) * _ at ha
  have lb := outB.lo.toNat_lt
  have la := outA.lo.toNat_lt
  unfold matcherNotional
  exact ⟨by omega, by omega⟩

private theorem notionalLe (a b : Notional) :
    a.le b = true ↔ matcherNotional a ≤ matcherNotional b := by
  unfold Notional.le matcherNotional
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj]
  have := a.lo.toNat_lt
  have := b.lo.toNat_lt
  omega

private theorem notionalZero (a : Notional) :
    (a.hi ||| a.lo) == 0 ↔ matcherNotional a = 0 := by
  simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_or, show (0 : UInt64).toNat = 0 from rfl,
    Nat.or_eq_zero_iff, matcherNotional]
  omega

private theorem searchExactNat (side matched : Notional) (half : UInt64)
    (pos : 0 < matcherNotional side) (le : matcherNotional matched ≤ matcherNotional side)
    (hs : half.toNat ≤ 10000) (fit : matcherNotional side * 5000 < 2 ^ 128) :
    (searchDiscount side (matched.scale (half / 2)) (half / 2) 0 4096).toNat =
      notionalDiscountNat half.toNat (matcherNotional matched) (matcherNotional side) :=
  TypedCompanionFixes.matcher_searchDiscount_exact side matched half pos le hs fit

private theorem batchSpreadExact (half : UInt64) (buy sell : Notional) (side : Bool)
    (hh : half.toNat ≤ 10000) (hb : matcherNotional buy * 5000 < 2 ^ 128)
    (hs : matcherNotional sell * 5000 < 2 ^ 128) :
    let sideTotal := if side then matcherNotional buy else matcherNotional sell
    let discount := notionalDiscountNat half.toNat (min (matcherNotional buy) (matcherNotional sell)) sideTotal
    let actual := if side then (batchHalfSpreads half buy sell).1 else (batchHalfSpreads half buy sell).2
    actual.toNat = half.toNat - discount ∧ discount ≤ half.toNat / 2 ∧
      discount * sideTotal ≤ (half.toNat / 2) * min (matcherNotional buy) (matcherNotional sell) := by
  have bounds := TypedCompanionFixes.matcher_notional_weighted_discount_bound
    (matcherNotional buy) (matcherNotional sell) half.toNat side
  refine ⟨?_, bounds.1, bounds.2.2⟩
  by_cases hzero : (((buy.hi ||| buy.lo) == 0) || ((sell.hi ||| sell.lo) == 0)) = true
  · have hz := hzero
    simp only [Bool.or_eq_true, notionalZero] at hz
    unfold batchHalfSpreads
    rw [ite_eq_left hzero]
    rcases hz with hz | hz <;> cases side <;> simp [hz, notionalDiscountNat]
  · have hpos (a : Notional) (ha : ¬ ((a.hi ||| a.lo) == 0) = true) :
        0 < matcherNotional a := Nat.pos_of_ne_zero (fun hz => ha ((notionalZero _).mpr hz))
    have bp := hpos buy (fun h => hzero (Bool.or_eq_true_iff.mpr (Or.inl h)))
    have sp := hpos sell (fun h => hzero (Bool.or_eq_true_iff.mpr (Or.inr h)))
    unfold batchHalfSpreads
    rw [ite_eq_right hzero]
    by_cases hc : buy.le sell = true
    · rw [ite_eq_left hc]
      have hle := (notionalLe ..).mp hc
      have search := searchExactNat sell buy half sp hle hh hs
      change (searchDiscount sell (buy.scale (half / 2)) (half / 2) 0 4096).toNat =
        notionalDiscountNat half.toNat (matcherNotional buy) (matcherNotional sell) at search
      cases side
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.min_eq_left hle]
        rw [u64_sub_toNat_noWrap (by rw [search]; simpa [Nat.min_eq_left hle] using
          (Nat.le_trans bounds.1 (Nat.div_le_self half.toNat 2))), search]
      · simp only [↓reduceIte, Nat.min_eq_left hle]
        rw [u64_sub_toNat_noWrap (by change half.toNat / 2 ≤ half.toNat; exact Nat.div_le_self ..)]
        change half.toNat - half.toNat / 2 = half.toNat -
          (half.toNat / 2 * matcherNotional buy / matcherNotional buy)
        rw [Nat.mul_div_cancel _ bp]
    · rw [ite_eq_right hc]
      have hle : matcherNotional sell ≤ matcherNotional buy :=
        Nat.le_of_lt (Nat.lt_of_not_ge (fun h => hc ((notionalLe ..).mpr h)))
      have search := searchExactNat buy sell half bp hle hh hb
      change (searchDiscount buy (sell.scale (half / 2)) (half / 2) 0 4096).toNat =
        notionalDiscountNat half.toNat (matcherNotional sell) (matcherNotional buy) at search
      cases side
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.min_eq_right hle]
        rw [u64_sub_toNat_noWrap (by change half.toNat / 2 ≤ half.toNat; exact Nat.div_le_self ..)]
        change half.toNat - half.toNat / 2 = half.toNat -
          (half.toNat / 2 * matcherNotional sell / matcherNotional sell)
        rw [Nat.mul_div_cancel _ sp]
      · simp only [↓reduceIte, Nat.min_eq_right hle]
        rw [u64_sub_toNat_noWrap (by rw [search]; simpa [Nat.min_eq_right hle] using
          (Nat.le_trans bounds.1 (Nat.div_le_self half.toNat 2))), search]

private theorem headerPreservesQuotes {d seq : UInt64} {s t : SvmState}
    (hd : d.toNat + 272 ≤ 2 ^ 64)
    (run : (do
      storeU32 d PropOff.magic MAGIC_MRET
      storeU32 d PropOff.status 0
      storeU64 d PropOff.seq seq : SolanaM Unit) s = .ok () t)
    {j : UInt64} (hj : j.toNat < 8) :
    t.readU64 (d + (PropOff.quotesBase + j * 16)) = s.readU64 (d + (PropOff.quotesBase + j * 16)) := by
  have hm : (d + PropOff.magic).toNat = d.toNat := by simp [PropOff.magic]
  have hs : (d + PropOff.status).toNat = d.toNat + 4 :=
    u64_add_toNat_noWrap (by change d.toNat + 4 < _; omega)
  have hq : (d + PropOff.seq).toNat = d.toNat + 8 :=
    u64_add_toNat_noWrap (by change d.toNat + 8 < _; omega)
  have frame : WritesWithin (fun x : UInt64 => x.toNat < d.toNat + 16)
      (do
        storeU32 d PropOff.magic MAGIC_MRET
        storeU32 d PropOff.status 0
        storeU64 d PropOff.seq seq : SolanaM Unit) := by
    apply WritesWithin.seqRight
    · apply WritesWithin.weaken _ (WritesWithin.storeU32 _ _ _ (by rw [hm]; omega))
      intro x hx
      change _ ∧ x.toNat < _ + 4 at hx
      rw [hm] at hx
      omega
    · apply WritesWithin.seqRight
      · apply WritesWithin.weaken _ (WritesWithin.storeU32 _ _ _ (by rw [hs]; omega))
        intro x hx
        change _ ∧ x.toNat < _ + 4 at hx
        rw [hs] at hx
        omega
      · apply storeWordFrame (by rw [hq]; omega)
        intro x hx
        change _ ∧ x.toNat < _ + 8 at hx
        rw [hq] at hx
        omega
  have addr := (quoteAddr hd hj).1
  exact wordStable (frame s () t run) (by rw [addr]; omega) (fun _ h1 _ h2 => by rw [addr] at h1; omega)

/-- On a successful compiled quote, every offer passes the executable allowlist check
    and its stored price uses the exact half-spread selected for that side of the batch. -/
theorem matcher_match_binds_allowed_and_notional_spread
    {input : Ptr} {s t : SvmState} {n : UInt64} {ctx : AccountView}
    {ix : LeanSVM.ByteSlice} {prog : Ptr}
    (parsed : parseIxOnly input s = .ok (n, ctx, ix, prog) s)
    (hd : ctx.dataPtr.toNat + 272 ≤ 2 ^ 64)
    (ha : STACK_MEM_HI.toNat ≤ ctx.dataPtr.toNat)
    (hlo : 128 ≤ s.stackSp.toNat) (hhi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (ixNW : ∀ j : UInt64, j < (s.readU8 (ix.ptr + 1)).toUInt64 →
      (ix.ptr + 32 + j * 48).toNat + 48 ≤ 2 ^ 64)
    (ixSeparate : ∀ j : UInt64, j < (s.readU8 (ix.ptr + 1)).toUInt64 →
      ∀ x : UInt64, (ix.ptr + 32 + j * 48).toNat ≤ x.toNat →
        x.toNat < (ix.ptr + 32 + j * 48).toNat + 48 →
        STACK_MEM_HI.toNat ≤ x.toNat ∧
          (x.toNat < ctx.dataPtr.toNat ∨ ctx.dataPtr.toNat + 272 ≤ x.toNat))
    (h : handlePropAmmQuote input s = .ok () t) :
    let d := ctx.dataPtr
    let k := (s.readU8 (ix.ptr + 1)).toUInt64
    let count := (s.readU8 (d + PropOff.allowedCount)).toUInt64
    let half := s.readU64 (d + PropOff.halfSpreadBps)
    let maxFill := s.readU64 (d + PropOff.maxFillQty)
    ∃ buy sell,
      (if k == 1 then (buy, sell) = (half, half) else
        ∃ b a, scanBatchNotionals ix.ptr 0 k maxFill ⟨0, 0⟩ ⟨0, 0⟩ s = .ok (b, a) s ∧
          (buy, sell) = batchHalfSpreads half b a ∧
          (∀ side : Bool,
              let total := if side then matcherNotional b else matcherNotional a
              let discount := notionalDiscountNat half.toNat (min (matcherNotional b) (matcherNotional a)) total
              (if side then buy else sell).toNat = half.toNat - discount ∧
              discount ≤ half.toNat / 2 ∧
              discount * total ≤ (half.toNat / 2) * min (matcherNotional b) (matcherNotional a))) ∧
      ∀ j, j < k → ExactLeg s t d ix.ptr j count maxFill buy sell := by
  unfold handlePropAmmQuote at h
  rw [do_bind_pure_ok_iff (PureM.parseIxOnly _)] at h
  obtain ⟨_, hp, h⟩ := h
  rw [parsed] at hp
  cases hp
  guard h with _
  peel h using (PureM.requireNonDup _ _) with _ _
  peel h using (PureM.isWritable _) with _ _
  guard h with _
  peel h using (PureM.pubkeyEq _ _) with _ _
  guard h with _
  peel h using (PureM.dataLen _) with _ _
  guard h with _
  replace h := bind_loadU32_ok h
  guard h with _
  readByte h
  guard h with _
  readByte h
  guard h with hk
  readByte h
  guard h with hc
  iterate 2 (readWord h)
  guard h with hh
  readWord h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk hc
  let d := ctx.dataPtr
  let k := (s.readU8 (ix.ptr + 1)).toUInt64
  let count := (s.readU8 (d + PropOff.allowedCount)).toUInt64
  let half := s.readU64 (d + PropOff.halfSpreadBps)
  let maxFill := s.readU64 (d + PropOff.maxFillQty)
  have hkn : k.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hk.1.2
  have hcn : count.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hc.2
  have hhn : half.toNat ≤ 10000 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hh)
  have after {buy sell : UInt64}
      (h : (do
        quoteBatchOffersLoop d ix.ptr buy sell maxFill count 0 k
        storeU32 d PropOff.magic MAGIC_MRET
        storeU32 d PropOff.status 0
        storeU64 d PropOff.seq (s.readU64 (ix.ptr + 24)) : SolanaM Unit) s = .ok () t) :
      ∀ j, j < k → ExactLeg s t d ix.ptr j count maxFill buy sell := by
    step h with _ q hq
    have frame := exactQuoteLoop hd ha hkn hcn (by change 16 * (k.toNat - 0) ≤ _; omega) hhi
      (fun j hj x h1 h2 hf => by
        obtain ⟨hS, hx⟩ := ixSeparate j hj x h1 h2
        rcases hf with ⟨hlo, hhi⟩ | hf
        · rcases hx <;> omega
        · omega) ixNW (memEqOutside_refl _ _) hq
    intro j hj
    have leg := frame.2 j (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)) hj
    have hj8 : j.toNat < 8 := by have := UInt64.lt_iff_toNat_lt.mp hj; omega
    unfold ExactLeg at leg ⊢
    rw [headerPreservesQuotes hd h hj8]
    exact leg
  change ∃ _, _
  by_cases one : (k == 1) = true
  · rw [ite_eq_left one] at h
    exact ⟨half, half, by rw [ite_eq_left one], after (bindPureValue h)⟩
  · rw [ite_eq_right one] at h
    rw [do_bind_pure_ok_iff (scanPure _ _ _ _ _ _)] at h
    obtain ⟨⟨b, a⟩, hb, h⟩ := h
    dsimp only at h
    let spreads := batchHalfSpreads half b a
    refine ⟨spreads.1, spreads.2, ?_, after (bindPureValue h)⟩
    rw [ite_eq_right one]
    have ⟨bFit, aFit⟩ := scanFits hkn hb
    exact ⟨b, a, hb, rfl, fun side => batchSpreadExact half b a side hhn bFit aFit⟩

end Matcher

private abbrev Reaches {α β : Type} (f : α → SolanaM β) (b : β) (t : SvmState) : Prop :=
  ∃ a s, f a s = .ok b t

private theorem reached {α β : Type} {f : α → SolanaM β} {b : β} {a : α}
    {s t : SvmState} (h : f a s = .ok b t) : Reaches f b t := ⟨a, s, h⟩

private theorem reachBind {α β γ : Type} {m : SolanaM α} {f : α → SolanaM β}
    {g : γ → SolanaM β} {b : β} {s t : SvmState}
    (next : ∀ a u, f a u = .ok b t → Reaches g b t)
    (h : (m >>= f) s = .ok b t) : Reaches g b t := by
  step h with a u _
  exact next a u h

private theorem reachStep {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {b : β} {s t : SvmState} (h : (m >>= f) s = .ok b t) : Reaches f b t :=
  reachBind (fun _ _ => reached) h

private theorem reachIf {α β : Type} {c : Prop} [Decidable c] {a b : SolanaM β}
    {f : α → SolanaM β} {v : β} {s t : SvmState}
    (yes : a s = .ok v t → Reaches f v t) (no : b s = .ok v t → Reaches f v t)
    (h : (if c then a else b) s = .ok v t) : Reaches f v t := by
  rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨_, h⟩
  · exact yes h
  · exact no h

private theorem reachThen {α β γ : Type} {f : α → SolanaM β} {g : γ → SolanaM β}
    {b : β} {t : SvmState} (h : Reaches f b t)
    (next : ∀ a s, f a s = .ok b t → Reaches g b t) : Reaches g b t := by
  obtain ⟨a, s, h⟩ := h
  exact next a s h

private theorem readIf {α β : Type} {c : Prop} [Decidable c]
    {a b : SolanaM α} {x y : α} {f : α → SolanaM β}
    {s t : SvmState} {v : β}
    (ha : ∀ a' st, a s = .ok a' st → a' = x ∧ st = s)
    (hb : ∀ b' st, b s = .ok b' st → b' = y ∧ st = s)
    (h : (if c then a >>= f else b >>= f) s = .ok v t) :
    f (if c then x else y) s = .ok v t := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h ⊢
    obtain ⟨arg, u, hr, ht⟩ := (bind_ok_iff a f v s t).mp h
    obtain ⟨he, hs⟩ := ha arg u hr
    simpa only [he, hs] using ht
  · rw [ite_eq_right hc] at h ⊢
    obtain ⟨arg, u, hr, ht⟩ := (bind_ok_iff b f v s t).mp h
    obtain ⟨he, hs⟩ := hb arg u hr
    simpa only [he, hs] using ht

section Amm
open OracleAmmMatcher OracleAdapter
open TypedOracleAmmSpecs

private theorem ammAllow {d mid i count index : UInt64} {s : SvmState}
    (hbound : index < count) (h : findAmmMarketSlotLoop d mid i count s = .ok index s)
    (countBound : count ≤ MAX_LEGS) :
    s.readU64 (d + (AmmOff.allowedMarkets + index * 8)) = mid := by
  rw [findAmmMarketSlotLoop] at h
  by_cases hi : i < count
  · rw [dite_eq_left hi] at h
    readWord h
    rcases (do_ite_ok_iff ..).mp h with ⟨hh, h⟩ | ⟨_, h⟩
    · simpa only [((pure_ok_iff ..).mp h).1] using (beq_iff_eq.mp hh)
    · exact ammAllow hbound h countBound
  · rw [dite_eq_right hi] at h
    have he := ((pure_ok_iff ..).mp h).1
    rw [he] at hbound
    exact False.elim (Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp countBound) (UInt64.lt_iff_toNat_lt.mp hbound))
termination_by count.toNat - i.toNat
decreasing_by
  rw [nextIndex i count hi]
  have := UInt64.lt_iff_toNat_lt.mp hi
  omega

private theorem skipAmmVolume {c stale prior : Prop} [Decidable c] [Decidable stale] [Decidable prior]
    {decay sample : SolanaM UInt64} {cap : UInt64 → UInt64} {combine : UInt64 → UInt64 → UInt64}
    {f : UInt64 → SolanaM Unit} {s t : SvmState}
    (h : (if c then
      let next := fun dec =>
        let finish := fun inst => pure (combine dec inst) >>= f
        if prior then sample >>= (fun x => pure (cap x) >>= finish) else pure 0 >>= finish
      if stale then pure 0 >>= next else decay >>= next
      else pure 0 >>= f) s = .ok () t) : Reaches f () t :=
  reachIf (fun h =>
    reachThen (reachIf reachStep reachStep h) fun _ _ h =>
      reachThen (reachIf (reachBind fun _ _ => reachStep) reachStep h) fun _ _ => reachStep)
    reachStep h

def AmmUtilization (post mark feed equity util count : UInt64) (capState : SvmState) : Prop :=
  if util > 0 then
    ∃ postNot maxNot midState endState,
      mulDiv64Ceil post (if mark > feed then mark else feed) POS_SCALE capState = .ok postNot midState ∧
      mulDiv64 equity util BPS_DEN midState = .ok maxNot endState ∧
      postNot ≤ maxNot / count
  else util = 0

def AmmRiskCaps (d slot portfolio : Ptr) (feed : AccountView) (mid maxQty mark count : UInt64)
    (mode takerLong ramp : UInt8) (s : SvmState) : Prop :=
  ∃ invSlot equity beforeClock now ts beforeFeed afterFeed feedP feedC maxC afterConf,
    findPflLegSlotLoop portfolio mid 0 s = .ok invSlot s ∧
    checkedAdd64 (s.readU64 (portfolio + PflOff.capital))
      (s.readU64 (portfolio + PflOff.totalLockedMm)) s = .ok equity beforeClock ∧
    getClockSlotAndTs beforeClock = .ok (now, ts) beforeFeed ∧
    parseOracleFeed feed (slot + AmmSlotOff.feedAccount) (slot + AmmSlotOff.feedOwner)
      (slot + AmmSlotOff.feedId) (beforeFeed.readU8 (slot + AmmSlotOff.feedType))
      ((beforeFeed.readU8 (slot + AmmSlotOff.flags) &&& 1) != 0) false
      (beforeFeed.readU64 (slot + AmmSlotOff.maxFeedAge)) now ts beforeFeed =
        .ok (feedP, feedC) afterFeed ∧
    mulDiv64 feedP (beforeFeed.readU64 (slot + AmmSlotOff.maxConfBps)) BPS_DEN afterFeed =
      .ok maxC afterConf ∧ feedC ≤ maxC ∧
    let leg := portfolio + PflOff.headerSize + invSlot * PflOff.legStride
    let side := if invSlot < MAX_LEGS then s.readU8 (leg + LegOff.side) else SIDE_FLAT
    let inv := if invSlot < MAX_LEGS then s.readU64 (leg + LegOff.rawBasis) else 0
    let buying := (mode != 1 && takerLong != 0) || (mode == 1 && takerLong == 0)
    let reducing := (buying && side == SIDE_LONG && inv > 0) ||
      (!buying && side == SIDE_SHORT && inv > 0)
    let raw := if maxQty < afterConf.readU64 (slot + AmmSlotOff.maxFillQty) then maxQty
      else afterConf.readU64 (slot + AmmSlotOff.maxFillQty)
    if reducing then
      (mode == 1 || (mode == 4 && (ramp &&& 2) == 0)) = true ∧
      0 < min raw.toNat inv.toNat ∧
      inv.toNat - min raw.toNat inv.toNat < inv.toNat
    else
      ∃ capState post,
        capState.readU8 (d + AmmOff.paused) = 0 ∧
        post.toNat = inv.toNat + raw.toNat ∧ post ≤ afterConf.readU64 (slot + AmmSlotOff.maxInvQty) ∧
        AmmUtilization post mark feedP equity (capState.readU64 (d + AmmOff.maxUtilBps)) count capState

private theorem ammCapsBody
    {d slot portfolio : Ptr} {feed : AccountView} {seq mid maxQty mark maxMove slotIdx count : UInt64}
    {mode takerLong ramp : UInt8} {s t : SvmState}
    (h : oracleAmmQuoteBody d slot portfolio feed seq mid maxQty mark maxMove slotIdx count
      mode takerLong ramp s = .ok () t) :
    AmmRiskCaps d slot portfolio feed mid maxQty mark count mode takerLong ramp s := by
  unfold oracleAmmQuoteBody at h
  peel h using (pure_findPflLegSlotLoop _ _ _) with invSlot hSlot
  have h := readIf (fun _ _ hr => do_readU8_ok hr) (fun _ _ hr => (pure_ok_iff ..).mp hr) h
  have h := readIf (fun _ _ hr => do_readU64_ok hr) (fun _ _ hr => (pure_ok_iff ..).mp hr) h
  readWord h
  readWord h
  step h with equity beforeClock hEq
  rw [bind_ok_iff] at h
  obtain ⟨⟨now, ts⟩, beforeFeed, hClock, h⟩ := h
  iterate 2 (readByte h)
  iterate 2 (readWord h)
  rw [bind_ok_iff] at h
  obtain ⟨⟨feedP, feedC⟩, afterFeed, hFeed, h⟩ := h
  dsimp only at h
  step h with maxC afterConf hMax
  guard h with hConf
  refine ⟨invSlot, equity, beforeClock, now, ts, beforeFeed, afterFeed, feedP, feedC, maxC, afterConf,
    hSlot, hEq, hClock, hFeed, hMax, of_decide_eq_true hConf, ?_⟩
  as_aux_lemma =>
    iterate 4 (readWord h)
    obtain ⟨_, _, h⟩ := reachIf reachStep reachStep h
    iterate 4 (step h with _ _ _)
    as_aux_lemma =>
      obtain ⟨_, _, h⟩ := reachIf
        (reachBind fun _ _ => reachBind fun _ _ => reachStep) (reached (a := ())) h
      iterate 5 (step h with _ _ _)
      obtain ⟨_, _, h⟩ := skipAmmVolume
        (cap := fun x => if x < BPS_DEN then x else BPS_DEN)
        (combine := fun dec inst => if dec + inst < BPS_DEN then dec + inst else BPS_DEN) h
      as_aux_lemma =>
        obtain ⟨_, _, h⟩ := reachIf (fun h =>
          reachThen (reachIf reachStep
            (reachIf (reachBind fun _ _ => reachStep) (reachBind fun _ _ => reachStep)) h)
            fun _ _ => reachIf (reachBind fun _ _ => reachIf reachStep reachStep) reachStep)
          reachStep h
        as_aux_lemma =>
          let leg := portfolio + PflOff.headerSize + invSlot * PflOff.legStride
          let side := if invSlot < MAX_LEGS then s.readU8 (leg + LegOff.side) else SIDE_FLAT
          let inv := if invSlot < MAX_LEGS then s.readU64 (leg + LegOff.rawBasis) else 0
          let buying := (mode != 1 && takerLong != 0) || (mode == 1 && takerLong == 0)
          let reducing := (buying && side == SIDE_LONG && inv > 0) ||
            (!buying && side == SIDE_SHORT && inv > 0)
          let raw := if maxQty < afterConf.readU64 (slot + AmmSlotOff.maxFillQty) then maxQty
            else afterConf.readU64 (slot + AmmSlotOff.maxFillQty)
          change if reducing = true then _ else _
          dsimp only at h
          keepProofContext [h, reducing, raw, inv]
          by_cases red : reducing = true
          · rw [ite_eq_left red]
            have hr := red
            dsimp only [reducing, buying, side, inv, leg] at hr
            rw [ite_eq_left hr] at h
            guard h with hMode
            guard h with hQty
            have hp := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hQty)
            change 0 < (if (reducing && decide (raw > inv)) = true then inv else raw).toNat at hp
            simp only [red, Bool.true_and, decide_eq_true_eq] at hp
            rw [minWord, Nat.min_comm] at hp
            exact ⟨hMode, hp, Nat.sub_lt (Nat.lt_of_lt_of_le hp (Nat.min_le_right ..)) hp⟩
          · rw [ite_eq_right red]
            have hr := red
            dsimp only [reducing, buying, side, inv, leg] at hr
            rw [ite_eq_right hr] at h
            as_aux_lemma =>
              readByte h
              guard h with paused
              keepProofContext [h, paused, red, reducing, raw, inv]
              exposeBind h as run
              obtain ⟨post, capState, hPost, h⟩ := run
              guard h with hInv
              have he := (checkedAdd64_ok_iff ..).mp hPost
              have hEq := he.2.2.1
              change post.toNat = inv.toNat +
                (if (reducing && decide (raw > inv)) = true then inv else raw).toNat at hEq
              simp only [Bool.eq_false_iff.mpr red, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hEq
              refine ⟨_, post, beq_iff_eq.mp paused, hEq, of_decide_eq_true hInv, ?_⟩
              as_aux_lemma =>
                unfold AmmUtilization
                peel h using (PureM.loadU64 d AmmOff.maxUtilBps) with util hRead
                have hu := (do_loadU64_ok hRead).1
                let maxUtil := capState.readU64 (d + AmmOff.maxUtilBps)
                have hu' : util = maxUtil := hu
                rw [hu'] at h
                have eqUtil := congrArg (fun st : SvmState => st.readU64 (d + AmmOff.maxUtilBps)) he.2.2.2
                rw [← eqUtil, ← he.2.2.2]
                by_cases on : maxUtil > 0
                · rw [ite_eq_left on] at h ⊢
                  step h with postNot midState hNot
                  step h with maxNot endState hTotal
                  guard h with hUtil
                  exact ⟨postNot, maxNot, midState, endState, hNot, hTotal, of_decide_eq_true hUtil⟩
                · rw [ite_eq_right on]
                  apply UInt64.toNat_inj.mp
                  change ¬(0 : UInt64) < maxUtil at on
                  rw [UInt64.lt_iff_toNat_lt] at on
                  change ¬ 0 < maxUtil.toNat at on
                  change maxUtil.toNat = 0
                  omega

/-- Oracle AMM admits one allowlisted market per quote. The increasing branch enforces
    pause, inventory and configured utilization limits. The reducing branch decreases
    inventory and uses the executable close-mode authorization. The execution-price band
    for increasing trades is the Core offer's maxMove band in modes 0 and 4. -/
theorem oracleAmm_match_enforces_paused_allowed_and_caps
    {input : Ptr} {s t : SvmState} (h : handleOracleAmmQuote input s = .ok () t) :
    ∃ (ctx feed ply : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr) (index : UInt64),
      parseStrict3 input PErr.aliasedAccounts s = .ok (ctx, feed, ply, ix, prog) s ∧
      let d := ctx.dataPtr
      let o := ix.ptr + 32
      let mid := s.readU64 (o + 8)
      let mark := s.readU64 (o + 32)
      let move := s.readU64 (o + 40)
      let qty := s.readU64 (o + 16)
      let count := (s.readU8 (d + AmmOff.allowedCount)).toUInt64
      let slot := d + AmmOff.slotsBase + index * AmmOff.slotStride
      (s.readU8 (ix.ptr + 1)).toUInt64 = 1 ∧
      index < count ∧ s.readU64 (d + (AmmOff.allowedMarkets + index * 8)) = mid ∧
      AmmRiskCaps d slot ply.dataPtr feed mid qty mark count (s.readU8 (o + 0))
        (s.readU8 (o + 1)) (s.readU8 (o + 2)) s ∧
      (d.toNat + 32 ≤ 2 ^ 64 → ∃ afterConfidence,
        TypedCompanionSuite.AmmFeedAccepted slot feed afterConfidence ∧
        TypedCompanionSuite.AmmQuoteBounds d slot ply.dataPtr mid qty mark move
          (s.readU8 (o + 0)) (s.readU8 (o + 1)) s t afterConfidence) := by
  unfold handleOracleAmmQuote at h
  rw [do_bind_pure_ok_iff (PureM.parseStrict3 _ _)] at h
  obtain ⟨⟨ctx, feed, ply, ix, prog⟩, hp, h⟩ := h
  guard h with _
  peel h using (PureM.isWritable _) with _ _
  guard h with _
  peel h using (PureM.pubkeyEq _ _) with _ _
  guard h with _
  peel h using (PureM.dataLen _) with _ _
  guard h with _
  replace h := bind_loadU32_ok h
  guard h with _
  readByte h
  guard h with hLegs
  readWord h
  iterate 3 (readByte h)
  iterate 4 (readWord h)
  guard h with hParams
  readByte h
  guard h with hCount
  peel h using (pure_findAmmMarketSlotLoop _ _ _ _) with index hi
  guard h with hIndex
  peel h using (PureM.pubkeyEq _ _) with _ _
  guard h with _
  peel h using (PureM.dataLen _) with _ _
  guard h with _
  replace h := bind_loadU32_ok h
  guard h with _
  iterate 3
    peel h using (PureM.pubkeyEq _ _) with _ _
    guard h with _
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hCount hParams
  exact ⟨ctx, feed, ply, ix, prog, index, hp, beq_iff_eq.mp hLegs, of_decide_eq_true hIndex,
    ammAllow (of_decide_eq_true hIndex) hi hCount.2, ammCapsBody h,
    fun span => TypedCompanionSuite.oracleAmm_nonReducing_clamp_exact span hParams.2 h⟩

end Amm

section Oco
open LimitMatcher

def ocoCommit (d q slot mid rem fill price now : UInt64) (typ : UInt8) : SolanaM Bool := do
  let order := orderPtrAt d slot
  let link ← loadU8 order OrdOff.ocoLink
  let left := rem - fill
  storeU64 order OrdOff.remainingQty left
  if left == 0 then
    storeU8 order OrdOff.active 0
    storeU8 order OrdOff.ocoLink OCO_NONE
  if typ == OrdType.twap then
    storeU64 order OrdOff.lastFillSlot now
  let sibling := link.toUInt64
  if sibling < MAX_ORDERS && sibling != slot then
    let p := orderPtrAt d sibling
    if (← loadU8 p OrdOff.active) != 0 && (← loadU64 p OrdOff.marketId) == mid then
      let qty ← loadU64 p OrdOff.remainingQty
      let dec := if fill < qty then fill else qty
      let qty' := qty - dec
      storeU64 p OrdOff.remainingQty qty'
      if qty' == 0 then
        storeU8 p OrdOff.active 0
        storeU8 p OrdOff.ocoLink OCO_NONE
        storeU8 order OrdOff.ocoLink OCO_NONE
      else if left == 0 then
        storeU8 p OrdOff.ocoLink OCO_NONE
  storeU64 d q price
  storeU64 d (q + 8) fill
  return true

private theorem fillCommit {d o q j now : UInt64} {s t : SvmState}
    (h : tryFillOrderSlot d o q j now s = .ok true t) :
    ∃ before rem fill price typ,
      s.readU8 (orderPtrAt d j + OrdOff.active) ≠ 0 ∧ fill ≠ 0 ∧
      ocoCommit d q j (s.readU64 (o + 8)) rem fill price now typ before = .ok true t := by
  unfold tryFillOrderSlot at h
  readByte h
  obtain ⟨active, h⟩ := noEarlyFalse h
  have active' : s.readU8 (orderPtrAt d j + OrdOff.active) ≠ 0 := fun h => active (beq_iff_eq.mpr h)
  readWord h
  readWord h
  replace h := (noEarlyFalse h).2
  readWord h
  replace h := (noEarlyFalse h).2
  readWord h
  replace h := (noEarlyFalse h).2
  iterate 2 (readByte h)
  iterate 4 (readWord h)
  readByte h
  replace h := (noEarlyFalse h).2
  readByte h
  replace h := (noEarlyFalse h).2
  readByte h
  replace h := (noEarlyFalse h).2
  readByte h
  iterate 3 (readWord h)
  step h with _ _ _
  as_aux_lemma =>
    let mid := s.readU64 (o + 8)
    have finish {before : SvmState} {rem fill price : UInt64} {typ : UInt8}
        (hn : fill ≠ 0)
        (h : ocoCommit d q j mid rem fill price now typ before = .ok true t) :
        ∃ before rem fill price typ,
          s.readU8 (orderPtrAt d j + OrdOff.active) ≠ 0 ∧ fill ≠ 0 ∧
          ocoCommit d q j mid rem fill price now typ before = .ok true t :=
      ⟨before, rem, fill, price, typ, active', hn, h⟩
    have finishBranch {before : SvmState} {rem fill price : UInt64} {typ : UInt8}
        (h : (if (fill == 0) = true then pure false else ocoCommit d q j mid rem fill price now typ) before =
          .ok true t) :
        ∃ before rem fill price typ,
          s.readU8 (orderPtrAt d j + OrdOff.active) ≠ 0 ∧ fill ≠ 0 ∧
          ocoCommit d q j mid rem fill price now typ before = .ok true t := by
      obtain ⟨hn, h⟩ := noEarlyFalse h
      exact finish (fun h => hn (beq_iff_eq.mpr h)) h
    clear finish
    repeat first
      | exact finishBranch h
      | exact False.elim (Bool.noConfusion ((pure_ok_iff ..).mp h).1)
      | replace h := (noEarlyFalse h).2
      | step h with _ _ _
      | obtain ⟨_, h⟩ | ⟨_, h⟩ := (do_ite_ok_iff ..).mp h

private theorem wordAfterByte {p a : UInt64} {v : UInt8} {s : SvmState}
    (hw : p.toNat + 8 ≤ 2 ^ 64)
    (ha : a.toNat < p.toNat ∨ p.toNat + 8 ≤ a.toNat) :
    (s.writeU8 a v).readU64 p = s.readU64 p := by
  have frame : memEqOutside (s.writeU8 a v).mem s.mem (fun x => x = a) :=
    fun x hx => readU8_writeU8_ne s a x v hx
  apply wordStable frame hw
  intro x h1 h2 he
  subst x
  omega

private theorem byteAfterWord {p a v : UInt64} {s : SvmState}
    (hw : a.toNat + 8 ≤ 2 ^ 64) (ha : p.toNat < a.toNat ∨ a.toNat + 8 ≤ p.toNat) :
    (s.writeU64 a v).readU8 p = s.readU8 p := by
  exact wordStoreMem hw p (fun h => by change _ ∧ p.toNat < _ + 8 at h; omega)

private theorem ocoReadback {d q j now mid rem fill price : UInt64} {typ : UInt8} {s t : SvmState}
    (hd : d.toNat + 896 ≤ 2 ^ 64) (hj : j < MAX_ORDERS) (hq : q.toNat + 16 ≤ 144)
    (h : ocoCommit d q j mid rem fill price now typ s = .ok true t) :
    let sib := (s.readU8 (orderPtrAt d j + OrdOff.ocoLink)).toUInt64
    let p := orderPtrAt d sib
    let r := s.readU64 (p + OrdOff.remainingQty)
    sib < MAX_ORDERS → sib ≠ j → s.readU8 (p + OrdOff.active) ≠ 0 →
      s.readU64 (p + OrdOff.marketId) = mid →
      t.readU64 (d + (q + 8)) = fill ∧
      (t.readU64 (p + OrdOff.remainingQty)).toNat = r.toNat - min fill.toNat r.toNat ∧
      (r ≤ fill → t.readU64 (p + OrdOff.remainingQty) = 0 ∧
        t.readU8 (p + OrdOff.active) = 0) := by
  dsimp only
  let sib := (s.readU8 (orderPtrAt d j + OrdOff.ocoLink)).toUInt64
  let p := orderPtrAt d sib
  let r := s.readU64 (p + OrdOff.remainingQty)
  intro hs hn ha hm
  change sib < MAX_ORDERS at hs
  change sib ≠ j at hn
  change s.readU8 (p + OrdOff.active) ≠ 0 at ha
  have hJ := UInt64.lt_iff_toNat_lt.mp hj
  have hS := UInt64.lt_iff_toNat_lt.mp hs
  change j.toNat < 8 at hJ
  change sib.toNat < 8 at hS
  have hne : sib.toNat ≠ j.toNat := fun h => hn (UInt64.toNat_inj.mp h)
  have addr {off : UInt64} (hf : off.toNat < 80) :
      (p + off).toNat = d.toNat + 256 + sib.toNat * 80 + off.toNat := orderField hd hs hf
  have addrJ {off : UInt64} (hf : off.toNat < 80) :
      (orderPtrAt d j + off).toNat = d.toNat + 256 + j.toNat * 80 + off.toNat := orderField hd hj hf
  have aq : (d + q).toNat = d.toNat + q.toNat := u64_add_toNat_noWrap (by omega)
  have aq8 : (d + (q + 8)).toNat = d.toNat + q.toNat + 8 := by
    rw [← u64_add_assoc, u64_add_toNat_noWrap (by rw [aq]; change _ + 8 < _; omega), aq]
    rfl
  have readStable {u : SvmState} (hMem : ∀ x : UInt64,
      p.toNat ≤ x.toNat → x.toNat < p.toNat + 80 → u.mem x = s.mem x) :
      u.readU8 (p + OrdOff.active) = s.readU8 (p + OrdOff.active) ∧
      u.readU64 (p + OrdOff.marketId) = s.readU64 (p + OrdOff.marketId) ∧
      u.readU64 (p + OrdOff.remainingQty) = r := by
    have bp : p.toNat = d.toNat + 256 + sib.toNat * 80 := orderAddr hd hs
    have ba := addr (off := OrdOff.active) (by decide)
    have bm := addr (off := OrdOff.marketId) (by decide)
    have br := addr (off := OrdOff.remainingQty) (by decide)
    change _ = _ + 0 at ba
    change _ = _ + 8 at bm
    change _ = _ + 32 at br
    have word {a : UInt64} {off : Nat} (aN : a.toNat = p.toNat + off) (fit : off + 8 ≤ 80) :
        u.readU64 a = s.readU64 a := by
      apply readU64_eq_of_memEqRange (by rw [aN, bp]; omega)
      intro x hx
      change _ ∧ x.toNat < _ + 8 at hx
      rw [aN] at hx
      exact hMem x (by omega) (by omega)
    refine ⟨hMem _ ?_ ?_, word (by rw [bp, bm]) (by decide), word (by rw [bp, br]) (by decide)⟩
    · rw [bp, ba]; omega
    · rw [bp, ba]; omega
  have commitTail {u : SvmState}
      (hMem : ∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 80 → u.mem x = s.mem x)
      (h : (do
        if (← loadU8 p OrdOff.active) != 0 && (← loadU64 p OrdOff.marketId) == mid then
          let qty ← loadU64 p OrdOff.remainingQty
          let qty' := qty - (if fill < qty then fill else qty)
          storeU64 p OrdOff.remainingQty qty'
          if qty' == 0 then
            storeU8 p OrdOff.active 0
            storeU8 p OrdOff.ocoLink OCO_NONE
            storeU8 (orderPtrAt d j) OrdOff.ocoLink OCO_NONE
          else if rem - fill == 0 then
            storeU8 p OrdOff.ocoLink OCO_NONE
        storeU64 d q price
        storeU64 d (q + 8) fill
        return true : SolanaM Bool) u = .ok true t) :
      t.readU64 (d + (q + 8)) = fill ∧
      (t.readU64 (p + OrdOff.remainingQty)).toNat = r.toNat - min fill.toNat r.toNat ∧
      (r ≤ fill → t.readU64 (p + OrdOff.remainingQty) = 0 ∧ t.readU8 (p + OrdOff.active) = 0) := by
    obtain ⟨ar, mr, rr⟩ := readStable hMem
    readByte h
    readWord h
    rw [ar, mr, hm, ite_eq_left (show (s.readU8 (p + OrdOff.active) != 0 && mid == mid) = true by
      exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr ha, beq_iff_eq.mpr rfl⟩)] at h
    readWord h
    rw [rr] at h
    let dec := if fill < r then fill else r
    let left := r - dec
    have hdN : dec.toNat ≤ r.toNat := by
      change (if fill < r then fill else r).toNat ≤ _
      rw [minWord]
      exact Nat.min_le_right ..
    have hLeft : left.toNat = r.toNat - min fill.toNat r.toNat := by
      change (r - dec).toNat = _
      rw [u64_sub_toNat_noWrap hdN, minWord]
    have drained (hr : r ≤ fill) : left = 0 := by
      apply UInt64.toNat_inj.mp
      rw [hLeft, Nat.min_eq_right (UInt64.le_iff_toNat_le.mp hr), Nat.sub_self]
      rfl
    let pRem := p + OrdOff.remainingQty
    let pAct := p + OrdOff.active
    let pLink := p + OrdOff.ocoLink
    let jLink := orderPtrAt d j + OrdOff.ocoLink
    have aRem := addr (off := OrdOff.remainingQty) (by decide)
    have aAct := addr (off := OrdOff.active) (by decide)
    have aLink := addr (off := OrdOff.ocoLink) (by decide)
    have aJL := addrJ (off := OrdOff.ocoLink) (by decide)
    change pRem.toNat = _ + 32 at aRem
    change pAct.toNat = _ + 0 at aAct
    change pLink.toNat = _ + 4 at aLink
    change jLink.toNat = _ + 4 at aJL
    have emit {w : SvmState} (h : (do
        storeU64 d q price
        storeU64 d (q + 8) fill
        return true : SolanaM Bool) w = .ok true t) :
        t.readU64 (d + (q + 8)) = fill ∧
        t.readU64 pRem = w.readU64 pRem ∧ t.readU8 pAct = w.readU8 pAct := by
      replace h := bind_storeU64_ok h
      replace h := bind_storeU64_ok h
      have ht := ((pure_ok_iff ..).mp h).2
      rw [ht]
      have qFit : (d + q).toNat + 8 ≤ 2 ^ 64 := by rw [aq]; omega
      have q8Fit : (d + (q + 8)).toNat + 8 ≤ 2 ^ 64 := by rw [aq8]; omega
      have pFit : pRem.toNat + 8 ≤ 2 ^ 64 := by rw [aRem]; omega
      refine ⟨readU64_writeU64_same' .., ?_, ?_⟩
      · rw [readU64_writeU64_disjoint_span _ _ _ _ q8Fit pFit
          (Or.inl (by rw [aq8, aRem]; change _ + 8 ≤ _; omega)),
          readU64_writeU64_disjoint_span _ _ _ _ qFit pFit
          (Or.inl (by rw [aq, aRem]; change _ + 8 ≤ _; omega))]
      · rw [byteAfterWord q8Fit (Or.inr (by rw [aq8, aAct]; omega)),
          byteAfterWord qFit (Or.inr (by rw [aq, aAct]; omega))]
    replace h := bind_storeU64_ok h
    by_cases hz : (left == 0) = true
    · rw [ite_eq_left hz] at h
      iterate 3 (replace h := bind_storeU8_ok h)
      obtain ⟨qeq, req, aeq⟩ := emit h
      change t.readU64 pRem = ((((u.writeU64 pRem left).writeU8 pAct 0).writeU8 pLink OCO_NONE).writeU8 jLink OCO_NONE).readU64 pRem at req
      change t.readU8 pAct = ((((u.writeU64 pRem left).writeU8 pAct 0).writeU8 pLink OCO_NONE).writeU8 jLink OCO_NONE).readU8 pAct at aeq
      have pFit : pRem.toNat + 8 ≤ 2 ^ 64 := by rw [aRem]; omega
      rw [wordAfterByte pFit (by rw [aJL, aRem]; omega),
        wordAfterByte pFit (Or.inl (by rw [aLink, aRem]; omega)),
        wordAfterByte pFit (Or.inl (by rw [aAct, aRem]; omega)), readU64_writeU64_same'] at req
      rw [readU8_writeU8_ne _ _ _ _ (by intro h; have := congrArg UInt64.toNat h; rw [aAct, aJL] at this; omega),
        readU8_writeU8_ne _ _ _ _ (by intro h; have := congrArg UInt64.toNat h; rw [aAct, aLink] at this; omega),
        readU8_writeU8_same] at aeq
      exact ⟨qeq, congrArg UInt64.toNat req |>.trans hLeft, fun hr => ⟨req.trans (drained hr), aeq⟩⟩
    · rw [ite_eq_right hz] at h
      have pFit : pRem.toNat + 8 ≤ 2 ^ 64 := by rw [aRem]; omega
      refine ⟨?_, ?_, fun hr => False.elim (hz (beq_iff_eq.mpr (drained hr)))⟩
      all_goals
        rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨_, h⟩
      · replace h := bind_storeU8_ok h
        exact (emit h).1
      · exact (emit h).1
      · replace h := bind_storeU8_ok h
        have req := (emit h).2.1
        change t.readU64 pRem = ((u.writeU64 pRem left).writeU8 pLink OCO_NONE).readU64 pRem at req
        rw [wordAfterByte pFit (Or.inl (by rw [aLink, aRem]; omega)), readU64_writeU64_same'] at req
        exact (congrArg UInt64.toNat req).trans hLeft
      · have req := (emit h).2.1
        change t.readU64 pRem = (u.writeU64 pRem left).readU64 pRem at req
        rw [readU64_writeU64_same'] at req
        exact (congrArg UInt64.toNat req).trans hLeft
  unfold ocoCommit at h
  readByte h
  replace h := bind_storeU64_ok h
  have stable (x : UInt64) (hx : p.toNat ≤ x.toNat) (hx' : x.toNat < p.toNat + 80)
      {off : UInt64} (hoff : off.toNat + 8 ≤ 80) (width : Nat) (hw : width ≤ 8) :
      x.toNat < (orderPtrAt d j + off).toNat ∨
        (orderPtrAt d j + off).toNat + width ≤ x.toNat := by
    rw [addrJ (by omega)]
    have hp : p.toNat = d.toNat + 256 + sib.toNat * 80 := orderAddr hd hs
    rw [hp] at hx hx'
    omega
  have nw {off : UInt64} (hoff : off.toNat + 8 ≤ 80) :
      (orderPtrAt d j + off).toNat + 8 ≤ 2 ^ 64 := by rw [addrJ (by omega)]; omega
  have disjLink : (decide (sib < MAX_ORDERS) && sib != j) = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true hs, bne_iff_ne.mpr hn⟩
  have fw (st : SvmState) (off v : UInt64) (hoff : off.toNat + 8 ≤ 80)
      (x : UInt64) (hx : p.toNat ≤ x.toNat) (hx' : x.toNat < p.toNat + 80) :
      (st.writeU64 (orderPtrAt d j + off) v).mem x = st.mem x := by
    apply mem_writeU64_outside_span _ _ _ _ (nw hoff)
    intro ha
    change _ ∧ x.toNat < _ + 8 at ha
    exact (stable x hx hx' hoff 8 (by decide)).elim (Nat.not_lt_of_ge ha.1)
      (fun h => Nat.not_lt_of_ge h ha.2)
  have fb (st : SvmState) (off : UInt64) (v : UInt8) (hoff : off.toNat + 8 ≤ 80)
      (x : UInt64) (hx : p.toNat ≤ x.toNat) (hx' : x.toNat < p.toNat + 80) :
      (st.writeU8 (orderPtrAt d j + off) v).mem x = st.mem x := by
    apply readU8_writeU8_ne
    intro he
    subst x
    rcases stable _ hx hx' hoff 1 (by decide) <;> omega
  rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨_, h⟩
  · iterate 2 (replace h := bind_storeU8_ok h)
    rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨_, h⟩
    · replace h := bind_storeU64_ok h
      rw [ite_eq_left disjLink] at h
      apply commitTail _ h
      intro x hx hx'
      rw [fw _ OrdOff.lastFillSlot _ (by decide) x hx hx',
        fb _ OrdOff.ocoLink _ (by decide) x hx hx',
        fb _ OrdOff.active _ (by decide) x hx hx',
        fw _ OrdOff.remainingQty _ (by decide) x hx hx']
    · rw [ite_eq_left disjLink] at h
      apply commitTail _ h
      intro x hx hx'
      rw [fb _ OrdOff.ocoLink _ (by decide) x hx hx',
        fb _ OrdOff.active _ (by decide) x hx hx',
        fw _ OrdOff.remainingQty _ (by decide) x hx hx']
  · rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨_, h⟩
    · replace h := bind_storeU64_ok h
      rw [ite_eq_left disjLink] at h
      apply commitTail _ h
      intro x hx hx'
      rw [fw _ OrdOff.lastFillSlot _ (by decide) x hx hx',
        fw _ OrdOff.remainingQty _ (by decide) x hx hx']
    · rw [ite_eq_left disjLink] at h
      apply commitTail _ h
      exact fun x hx hx' => fw _ _ _ (by decide) x hx hx'

/-- A successful fill reaches the actual OCO commit with a positive fill. An active,
    same-market sibling identified by the captured link loses the minimum of its
    remaining size and the published fill and becomes inactive on exhaustion. -/
theorem limitMatcher_oco_sync_reduces_sibling {d o q j now : UInt64} {s t : SvmState}
    (hd : d.toNat + 896 ≤ 2 ^ 64) (hj : j < MAX_ORDERS) (hq : q.toNat + 16 ≤ 144)
    (h : tryFillOrderSlot d o q j now s = .ok true t) :
    ∃ before rem fill price typ,
      ocoCommit d q j (s.readU64 (o + 8)) rem fill price now typ before = .ok true t ∧
      s.readU8 (orderPtrAt d j + OrdOff.active) ≠ 0 ∧ 0 < fill.toNat ∧
      let sib := (before.readU8 (orderPtrAt d j + OrdOff.ocoLink)).toUInt64
      let p := orderPtrAt d sib
      let r := before.readU64 (p + OrdOff.remainingQty)
      sib < MAX_ORDERS → sib ≠ j → before.readU8 (p + OrdOff.active) ≠ 0 →
        before.readU64 (p + OrdOff.marketId) = s.readU64 (o + 8) →
        t.readU64 (d + (q + 8)) = fill ∧
        (t.readU64 (p + OrdOff.remainingQty)).toNat = r.toNat - min fill.toNat r.toNat ∧
        (r ≤ fill → t.readU64 (p + OrdOff.remainingQty) = 0 ∧ t.readU8 (p + OrdOff.active) = 0) := by
  obtain ⟨before, rem, fill, price, typ, ha, hf, commit⟩ := fillCommit h
  exact ⟨before, rem, fill, price, typ, commit, ha,
    Nat.pos_of_ne_zero (fun hn => hf (UInt64.toNat_inj.mp hn)), ocoReadback hd hj hq commit⟩

end Oco

section EwmaInit
open EwmaOracle OracleAdapter

private theorem fitAdd {d off : UInt64} {size width : Nat} (hd : d.toNat + size ≤ 2 ^ 64)
    (hf : off.toNat + width ≤ size) (hw : 0 < width) :
    (d + off).toNat = d.toNat + off.toNat ∧ (d + off).toNat + width ≤ 2 ^ 64 := by
  have hn := u64_add_toNat_noWrap (a := d) (b := off) (by omega)
  exact ⟨hn, by omega⟩

def copyKeys (d : Ptr) : List (UInt64 × Ptr) → SolanaM Unit
  | [] => pure ()
  | (off, src) :: rest => do
    pubkeyCopy (d + off) src
    copyKeys d rest

def keySources (perc mkt live settle : AccountView) : List (UInt64 × Ptr) :=
  [(EwoOff.percProg, perc.keyPtr), (EwoOff.market, mkt.keyPtr),
    (EwoOff.liveFeed, live.keyPtr), (EwoOff.liveFeedOwner, live.ownerPtr),
    (EwoOff.settleFeed, settle.keyPtr), (EwoOff.settleFeedOwner, settle.ownerPtr)]

def SafeKeys (d : Ptr) (keys : List (UInt64 × Ptr)) : Prop :=
  ∀ off src, (off, src) ∈ keys → src.toNat + 32 ≤ 2 ^ 64 ∧
    (src.toNat + 32 ≤ d.toNat ∨ d.toNat + 368 ≤ src.toNat)

private theorem copyKeyFields {d : Ptr} {keys : List (UInt64 × Ptr)} {s t : SvmState}
    (hd : d.toNat + 368 ≤ 2 ^ 64)
    (inside : ∀ k ∈ keys, k.1.toNat + 32 ≤ 368)
    (separate : keys.Pairwise (fun a b => a.1.toNat + 32 ≤ b.1.toNat))
    (safe : SafeKeys d keys) (h : copyKeys d keys s = .ok () t) :
    (∀ k ∈ keys, readPubkey t (d + k.1) = readPubkey s k.2) ∧
    memEqOutside t.mem s.mem (fun x => ∃ k ∈ keys, inSpan (d + k.1) 32 x) := by
  induction keys generalizing s with
  | nil =>
    change (pure () : SolanaM Unit) s = .ok () t at h
    have ht := ((pure_ok_iff ..).mp h).2
    exact ⟨by simp, fun x _ => congrArg (fun st : SvmState => st.mem x) ht⟩
  | cons key rest ih =>
    rcases key with ⟨off, src⟩
    simp only [List.pairwise_cons] at separate
    change (pubkeyCopy (d + off) src >>= fun _ => copyKeys d rest) s = .ok () t at h
    step h with _ u hCopy
    have here : (off, src) ∈ (off, src) :: rest := List.mem_cons_self
    have offFit : off.toNat + 32 ≤ 368 := inside _ here
    have ⟨a, aFit⟩ := fitAdd hd offFit (by decide : 0 < 32)
    obtain ⟨srcFit, srcSep⟩ := safe off src here
    have srcDisj : spansDisjoint (d + off) 32 src 32 := by
      change (d + off).toNat + 32 ≤ src.toNat ∨ src.toNat + 32 ≤ (d + off).toNat
      rw [a]
      have := offFit
      rcases srcSep <;> omega
    have out := (pubkeyCopy_ok_iff _ _ _ _ srcDisj aFit srcFit).mp hCopy
    have fr := WritesWithin.pubkeyCopy (d + off) src aFit s () u hCopy
    obtain ⟨tail, tailFr⟩ := ih (fun k hk => inside k (List.mem_cons_of_mem _ hk))
      separate.2 (fun f p hp => safe f p (List.mem_cons_of_mem _ hp)) h
    refine ⟨?_, ?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with hk | hk
      · subst k
        rw [readPubkey_eq_of_mem_eq_outside aFit tailFr (p := d + off) (by
          intro x hx ⟨p, hp, hs⟩
          have next := separate.1 p hp
          change off.toNat + 32 ≤ p.1.toNat at next
          have addr := (fitAdd hd (inside p (List.mem_cons_of_mem _ hp)) (by decide : 0 < 32)).1
          change _ ∧ x.toNat < _ + 32 at hx
          rw [a] at hx
          have hn := hs.1
          rw [addr] at hn
          omega), out, readPubkey_writePubkey_same _ _ _ aFit]
      · rw [tail k hk]
        obtain ⟨fit, sep⟩ := safe k.1 k.2 (List.mem_cons_of_mem _ hk)
        apply readPubkey_eq_of_mem_eq_outside fit fr
        intro x hx hw
        change _ ∧ x.toNat < _ + 32 at hx hw
        rw [a] at hw
        have := offFit
        rcases sep <;> omega
    · intro x hx
      exact (tailFr x (fun ⟨k, hk, h⟩ => hx ⟨k, List.mem_cons_of_mem _ hk, h⟩)).trans
        (fr x (fun h => hx ⟨(off, src), here, h⟩))

def initWords (d age conf horizon expiry lo hi settleAge settleConf mark now decay : UInt64) :
    SolanaM Unit := do
  storeU64 d EwoOff.maxFeedAge age
  storeU64 d EwoOff.maxConfBps conf
  storeU64 d EwoOff.markHorizonSlots horizon
  storeU64 d EwoOff.expirySlot expiry
  storeU64 d EwoOff.minSettlePrice lo
  storeU64 d EwoOff.maxSettlePrice hi
  storeU64 d EwoOff.settleMaxAge settleAge
  storeU64 d EwoOff.settleMaxConfBps settleConf
  storeU64 d EwoOff.ewmaPrice mark
  storeU64 d EwoOff.settledPrice 0
  storeU64 d EwoOff.lastCrankSlot now
  storeU64 d EwoOff.decaySlots decay

private theorem initWordFrame {d off val : UInt64} (hd : d.toNat + 368 ≤ 2 ^ 64)
    (hlo : 272 ≤ off.toNat) (hhi : off.toNat + 8 ≤ 368) :
    WritesWithin (fun x : UInt64 => d.toNat + 272 ≤ x.toNat) (storeU64 d off val) := by
  obtain ⟨addr, hf⟩ := fitAdd hd hhi (by decide : 0 < 8)
  apply storeWordFrame hf
  intro x hx
  have hx := hx.1
  rw [addr] at hx
  omega

private theorem initWordsFrame {d age conf horizon expiry lo hi sa sc mark now decay : UInt64}
    (hd : d.toNat + 368 ≤ 2 ^ 64) :
    WritesWithin (fun x : UInt64 => d.toNat + 272 ≤ x.toNat)
      (initWords d age conf horizon expiry lo hi sa sc mark now decay) := by
  unfold initWords
  iterate 11 (apply WritesWithin.seqRight (initWordFrame hd (by decide) (by decide)))
  exact initWordFrame hd (by decide) (by decide)

private theorem readWordAfterField {d a b v : UInt64} {s : SvmState}
    (hd : d.toNat + 368 ≤ 2 ^ 64) (ha : a.toNat + 8 ≤ 368) (hb : b.toNat + 8 ≤ 368)
    (sep : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    (s.writeU64 (d + a) v).readU64 (d + b) = s.readU64 (d + b) := by
  obtain ⟨aa, aw⟩ := fitAdd hd ha (by decide : 0 < 8)
  obtain ⟨ba, bw⟩ := fitAdd hd hb (by decide : 0 < 8)
  apply readU64_writeU64_disjoint_span _ _ _ _ aw bw
  change (d + a).toNat + 8 ≤ (d + b).toNat ∨ (d + b).toNat + 8 ≤ (d + a).toNat
  rw [aa, ba]
  rcases sep <;> omega

/-- The recorded CPI argument is also the final EWMA price field on both crank paths. -/
theorem ewmaOracle_crank_readback {cfg mkt pda prog : AccountView}
    {next curSlot : UInt64} {bump : UInt8} {t : SvmState}
    (hd : cfg.dataPtr.toNat + 368 ≤ 2 ^ 64)
    (h : CrankReturn cfg mkt pda prog next curSlot bump t) :
    t.readU64 (cfg.dataPtr + EwoOff.ewmaPrice) = next ∧
    t.readU64 (cfg.dataPtr + EwoOff.lastCrankSlot) = curSlot := by
  obtain ⟨_, afterCpi, afterPrice, afterSlot, _, hw, hc, he⟩ := h
  have hPrice := (storeU64_ok_iff ..).mp hw
  have hSlot := (storeU64_ok_iff ..).mp hc
  have atSlot : afterSlot.readU64 (cfg.dataPtr + EwoOff.ewmaPrice) = next ∧
      afterSlot.readU64 (cfg.dataPtr + EwoOff.lastCrankSlot) = curSlot := by
    rw [hSlot, readWordAfterField hd (by decide : EwoOff.lastCrankSlot.toNat + 8 ≤ 368)
      (by decide : EwoOff.ewmaPrice.toNat + 8 ≤ 368) (by decide), hPrice]
    exact ⟨readU64_writeU64_same' .., readU64_writeU64_same' ..⟩
  rcases he with ht | hw
  · exact ht.symm ▸ atSlot
  · have hState := (storeU8_ok_iff ..).mp hw
    rw [hState]
    have hst : (cfg.dataPtr + EwoOff.state).toNat = cfg.dataPtr.toNat + 4 :=
      (fitAdd hd (by decide : EwoOff.state.toNat + 1 ≤ 368) (by decide)).1
    have hprice : (cfg.dataPtr + EwoOff.ewmaPrice).toNat = cfg.dataPtr.toNat + 336 :=
      (fitAdd hd (by decide : EwoOff.ewmaPrice.toNat + 8 ≤ 368) (by decide)).1
    have hslot : (cfg.dataPtr + EwoOff.lastCrankSlot).toNat = cfg.dataPtr.toNat + 352 :=
      (fitAdd hd (by decide : EwoOff.lastCrankSlot.toNat + 8 ≤ 368) (by decide)).1
    rw [wordAfterByte (p := cfg.dataPtr + EwoOff.ewmaPrice) (by rw [hprice]; omega)
      (Or.inl (by rw [hst, hprice]; omega)),
      wordAfterByte (p := cfg.dataPtr + EwoOff.lastCrankSlot) (by rw [hslot]; omega)
      (Or.inl (by rw [hst, hslot]; omega))]
    exact atSlot

private theorem initWordsOut {d age conf horizon expiry lo hi sa sc mark now decay : UInt64}
    {s t : SvmState} (hd : d.toNat + 368 ≤ 2 ^ 64)
    (h : initWords d age conf horizon expiry lo hi sa sc mark now decay s = .ok () t) :
    t.readU64 (d + EwoOff.markHorizonSlots) = horizon ∧
    t.readU64 (d + EwoOff.expirySlot) = expiry ∧
    t.readU64 (d + EwoOff.decaySlots) = decay := by
  unfold initWords at h
  iterate 11 (replace h := bind_storeU64_ok h)
  have ht := (storeU64_ok_iff ..).mp h
  rw [ht]
  refine ⟨?_, ?_, readU64_writeU64_same' ..⟩
  · rw [readWordAfterField (a := EwoOff.decaySlots) (b := EwoOff.markHorizonSlots) hd (by decide) (by decide) (by decide),
        readWordAfterField (a := EwoOff.lastCrankSlot) (b := EwoOff.markHorizonSlots) hd (by decide) (by decide) (by decide),
        readWordAfterField (a := EwoOff.settledPrice) (b := EwoOff.markHorizonSlots) hd (by decide) (by decide) (by decide),
        readWordAfterField (a := EwoOff.ewmaPrice) (b := EwoOff.markHorizonSlots) hd (by decide) (by decide) (by decide),
        readWordAfterField (a := EwoOff.settleMaxConfBps) (b := EwoOff.markHorizonSlots) hd (by decide) (by decide) (by decide),
        readWordAfterField (a := EwoOff.settleMaxAge) (b := EwoOff.markHorizonSlots) hd (by decide) (by decide) (by decide),
        readWordAfterField (a := EwoOff.maxSettlePrice) (b := EwoOff.markHorizonSlots) hd (by decide) (by decide) (by decide),
        readWordAfterField (a := EwoOff.minSettlePrice) (b := EwoOff.markHorizonSlots) hd (by decide) (by decide) (by decide),
        readWordAfterField (a := EwoOff.expirySlot) (b := EwoOff.markHorizonSlots) hd (by decide) (by decide) (by decide),
        readU64_writeU64_same']
  · rw [readWordAfterField (a := EwoOff.decaySlots) (b := EwoOff.expirySlot) hd (by decide) (by decide) (by decide),
        readWordAfterField (a := EwoOff.lastCrankSlot) (b := EwoOff.expirySlot) hd (by decide) (by decide) (by decide),
        readWordAfterField (a := EwoOff.settledPrice) (b := EwoOff.expirySlot) hd (by decide) (by decide) (by decide),
        readWordAfterField (a := EwoOff.ewmaPrice) (b := EwoOff.expirySlot) hd (by decide) (by decide) (by decide),
        readWordAfterField (a := EwoOff.settleMaxConfBps) (b := EwoOff.expirySlot) hd (by decide) (by decide) (by decide),
        readWordAfterField (a := EwoOff.settleMaxAge) (b := EwoOff.expirySlot) hd (by decide) (by decide) (by decide),
        readWordAfterField (a := EwoOff.maxSettlePrice) (b := EwoOff.expirySlot) hd (by decide) (by decide) (by decide),
        readWordAfterField (a := EwoOff.minSettlePrice) (b := EwoOff.expirySlot) hd (by decide) (by decide) (by decide),
        readU64_writeU64_same']

private theorem initKeyOut {d age conf horizon expiry lo hi sa sc mark now decay : UInt64}
    {s u t : SvmState} {perc mkt live settle : AccountView}
    (hd : d.toNat + 368 ≤ 2 ^ 64) (safe : SafeKeys d (keySources perc mkt live settle))
    (keys : copyKeys d (keySources perc mkt live settle) s = .ok () u)
    (words : initWords d age conf horizon expiry lo hi sa sc mark now decay u = .ok () t) :
    ∀ k ∈ keySources perc mkt live settle, readPubkey t (d + k.1) = readPubkey s k.2 := by
  have offsets : ∀ k ∈ keySources perc mkt live settle, k.1.toNat + 32 ≤ 272 := by
    intro k hk
    simp only [keySources, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
  have paired : (keySources perc mkt live settle).Pairwise (fun a b => a.1.toNat + 32 ≤ b.1.toNat) := by
    simp only [keySources, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, and_true]
    repeat' constructor
    all_goals
      intro b h
      first
      | subst b; dsimp only; decide
      | rcases h with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
  have kOut := (copyKeyFields hd (fun k hk => Nat.le_trans (offsets k hk) (by decide))
    paired safe keys).1
  intro k hk
  rw [← kOut k hk]
  obtain ⟨addr, hf⟩ := fitAdd hd (Nat.le_trans (offsets k hk) (by decide)) (by decide : 0 < 32)
  apply readPubkey_eq_of_mem_eq_outside hf (initWordsFrame hd u () t words)
  intro x hx hx'
  change _ ∧ x.toNat < _ + 32 at hx
  rw [addr] at hx
  have := offsets k hk
  omega

private def writeEwmaConfig (d age conf horizon expiry lo hi sa sc mark now decay : UInt64)
    (flags bump mode kind settleKind : UInt8) (perc mkt live settle : AccountView) : SolanaM Unit := do
  storeU32 d EwoOff.magic MAGIC_EWMA_ORACLE
  storeU8 d EwoOff.state STATE_LIVE
  storeU8 d EwoOff.pdaBump bump
  storeU8 d EwoOff.feedKind kind
  storeU8 d EwoOff.settleFeedKind settleKind
  storeU8 d EwoOff.flags flags
  storeU8 d EwoOff.mode mode
  pubkeyCopy (d + EwoOff.percProg) perc.keyPtr
  pubkeyCopy (d + EwoOff.market) mkt.keyPtr
  pubkeyCopy (d + EwoOff.liveFeed) live.keyPtr
  pubkeyCopy (d + EwoOff.liveFeedOwner) live.ownerPtr
  pubkeyCopy (d + EwoOff.settleFeed) settle.keyPtr
  pubkeyCopy (d + EwoOff.settleFeedOwner) settle.ownerPtr
  initWords d age conf horizon expiry lo hi sa sc mark now decay

private theorem peelInitStores
    {d age conf horizon expiry lo hi sa sc mark now decay : UInt64}
    {flags bump mode kind settleKind : UInt8} {perc mkt live settle : AccountView} {s t : SvmState}
    (h : writeEwmaConfig d age conf horizon expiry lo hi sa sc mark now decay flags bump mode kind settleKind
      perc mkt live settle s = .ok () t) :
    ∃ start written, copyKeys d (keySources perc mkt live settle) start = .ok () written ∧
      initWords d age conf horizon expiry lo hi sa sc mark now decay written = .ok () t := by
  unfold writeEwmaConfig at h
  iterate 6 (step h with _ _ _)
  step h with _ start _
  step h with _ s1 h1
  step h with _ s2 h2
  step h with _ s3 h3
  step h with _ s4 h4
  step h with _ s5 h5
  step h with _ s6 h6
  refine ⟨start, s6, ?_, h⟩
  simp only [keySources, copyKeys]
  exact (bind_ok_iff ..).mpr ⟨(), s1, h1, (bind_ok_iff ..).mpr ⟨(), s2, h2,
    (bind_ok_iff ..).mpr ⟨(), s3, h3, (bind_ok_iff ..).mpr ⟨(), s4, h4,
    (bind_ok_iff ..).mpr ⟨(), s5, h5, (bind_ok_iff ..).mpr ⟨(), s6, h6, rfl⟩⟩⟩⟩⟩⟩

private def feedIdThen (c : Prop) [Decidable c] (d ix off0 off1 off2 off3 field : UInt64)
    (flags bit : UInt8) (f : UInt8 → SolanaM Unit) : SolanaM Unit :=
  if c then do
    let w0 ← loadU64 ix off0
    let w1 ← loadU64 ix off1
    let w2 ← loadU64 ix off2
    let w3 ← loadU64 ix off3
    if (w0 ||| w1 ||| w2 ||| w3) != 0 then
      pubkeyCopy (d + field) (ix + off0)
      f (flags ||| bit)
    else f flags
  else f flags

private theorem reachFeedId {c : Prop} [Decidable c] {d ix off0 off1 off2 off3 field : UInt64}
    {flags bit : UInt8} {f : UInt8 → SolanaM Unit} {s t : SvmState}
    (h : feedIdThen c d ix off0 off1 off2 off3 field flags bit f s = .ok () t) :
    ∃ flags' u, f flags' u = .ok () t := by
  unfold feedIdThen at h
  rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨_, h⟩
  · iterate 4 (readWord h)
    rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨_, h⟩
    · step h with _ u _
      exact ⟨_, u, h⟩
    · exact ⟨_, s, h⟩
  · exact ⟨_, s, h⟩

/-- Initialization checks the exact EV budget against the Core market configuration,
    caches the decay from fundingCfg, and writes the instruction horizon and expiry.
    Core's maxMoveBps is the budget input and remains a Core market field. -/
theorem ewmaOracle_init_binds_evBudget_and_state
    {input : Ptr} {s t : SvmState} (h : handleInitEwmaOracle input s = .ok () t) :
    ∃ (n : UInt64) (cfg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (pda perc mkt live settle : AccountView) (marketState : SvmState),
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok pda s ∧
      AccountView.nextCursor pda s = .ok perc s ∧
      AccountView.nextCursor perc s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok live s ∧
      verifyEwoPda cfg pda (s.readU8 (ix.ptr + 1)) progId s = .ok () marketState ∧
      (if n ≥ 6 then AccountView.nextCursor live marketState = .ok settle marketState else settle = live) ∧
      let d := cfg.dataPtr
      let m := mkt.dataPtr
      let cfgFunding := marketState.readU64 (m + MktOff.fundingCfg)
      let decay := (cfgFunding >>> 48) &&& 0xFFFF
      let move := marketState.readU64 (m + MktOff.maxMoveBps)
      let horizon := s.readU64 (ix.ptr + 24)
      let expiry := s.readU64 (ix.ptr + 32)
      evBudgetOkU64 move ((cfgFunding >>> 32) &&& 0xFFFF) decay
        (marketState.readU64 (m + MktOff.tradeFeeBps)) horizon = true ∧
      readPubkey marketState (m + MktOff.oracleAuth) = readPubkey marketState pda.keyPtr ∧
      ∃ keyState wordState now,
        copyKeys d (keySources perc mkt live settle) keyState = .ok () wordState ∧
        initWords d (s.readU64 (ix.ptr + 8)) (s.readU64 (ix.ptr + 16)) horizon expiry
          (s.readU64 (ix.ptr + 40)) (s.readU64 (ix.ptr + 48)) (s.readU64 (ix.ptr + 56))
          (s.readU64 (ix.ptr + 64)) (marketState.readU64 (m + MktOff.markPrice)) now decay
          wordState = .ok () t ∧
        (d.toNat + 368 ≤ 2 ^ 64 →
          t.readU64 (d + EwoOff.markHorizonSlots) = horizon ∧
          t.readU64 (d + EwoOff.expirySlot) = expiry ∧ t.readU64 (d + EwoOff.decaySlots) = decay ∧
          (SafeKeys d (keySources perc mkt live settle) →
            ∀ k ∈ keySources perc mkt live settle, readPubkey t (d + k.1) = readPubkey keyState k.2)) := by
  unfold handleInitEwmaOracle at h
  rw [do_bind_pure_ok_iff (PureM.parseIxOnly _)] at h
  obtain ⟨⟨n, cfg, ix, progId⟩, hp, h⟩ := h
  guard h with _
  guard h with _
  peel h using (PureM.nextCursor _) with pda hPda
  peel h using (PureM.nextCursor _) with perc hPerc
  peel h using (PureM.nextCursor _) with mkt hMkt
  peel h using (PureM.nextCursor _) with live hLive
  iterate 5 (replace h := bind_rawLoadU8_ok h)
  guard h with _
  peel h using (PureM.isSigner _) with _ _
  guard h with _
  peel h using (PureM.isWritable _) with _ _
  guard h with _
  peel h using (PureM.pubkeyEq _ _) with _ _
  guard h with _
  peel h using (PureM.dataLen _) with _ _
  guard h with _
  replace h := bind_loadU32_ok h
  guard h with _
  peel h using (PureM.isExecutable _) with _ _
  guard h with _
  peel h using (PureM.pubkeyEq _ _) with _ _
  guard h with _
  iterate 4 (readByte h)
  iterate 8 (readWord h)
  step h with _ marketState hVerified
  peel h using (PureM.pubkeyEq _ _) with _ _
  guard h with _
  peel h using (PureM.dataLen _) with _ _
  guard h with _
  replace h := bind_loadU32_ok h
  guard h with _
  readByte h
  guard h with _
  peel h using (PureM.pubkeyEq _ _) with _ hAuth
  guard h with auth
  iterate 3 (guard h with _)
  as_aux_lemma =>
    have reach :
        ∃ (settle : AccountView) (now : UInt64) (ts : UInt64) (clockState keyState wordState : SvmState),
          (if n ≥ 6 then AccountView.nextCursor live marketState = .ok settle marketState else settle = live) ∧
          getClockSlotAndTs marketState = .ok (now, ts) clockState ∧
          evBudgetOkU64 (marketState.readU64 (AccountView.dataPtr mkt + MktOff.maxMoveBps))
            ((marketState.readU64 (AccountView.dataPtr mkt + MktOff.fundingCfg) >>> 32) &&& 0xFFFF)
            ((marketState.readU64 (AccountView.dataPtr mkt + MktOff.fundingCfg) >>> 48) &&& 0xFFFF)
            (marketState.readU64 (AccountView.dataPtr mkt + MktOff.tradeFeeBps))
            (s.readU64 (ix.ptr + 24)) = true ∧
          copyKeys cfg.dataPtr (keySources perc mkt live settle) keyState = .ok () wordState ∧
          initWords cfg.dataPtr (s.readU64 (ix.ptr + 8)) (s.readU64 (ix.ptr + 16))
            (s.readU64 (ix.ptr + 24)) (s.readU64 (ix.ptr + 32)) (s.readU64 (ix.ptr + 40))
            (s.readU64 (ix.ptr + 48)) (s.readU64 (ix.ptr + 56)) (s.readU64 (ix.ptr + 64))
            (marketState.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)) now
            ((marketState.readU64 (AccountView.dataPtr mkt + MktOff.fundingCfg) >>> 48) &&& 0xFFFF)
            wordState = .ok () t := by
      have stage {f : AccountView → SolanaM Unit}
          (h : (if n ≥ 6 then
              AccountView.nextCursor live >>= fun a => rawLoadU8 a >>= fun b =>
                SolanaM.require (b == ABI.nonDupMarker) PErr.aliasedAccounts >>= fun _ => pure a >>= f
            else pure live >>= f) marketState = .ok () t) :
          ∃ a, (if n ≥ 6 then AccountView.nextCursor live marketState = .ok a marketState else a = live) ∧
            f a marketState = .ok () t := by
        by_cases hn : n ≥ 6
        · rw [ite_eq_left hn] at h
          peel h using (PureM.nextCursor _) with a ha
          replace h := bind_rawLoadU8_ok h
          guard h with _
          exact ⟨a, by rw [ite_eq_left hn]; exact ha, bindPureValue h⟩
        · rw [ite_eq_right hn] at h
          exact ⟨live, by rw [ite_eq_right hn], bindPureValue h⟩
      have common {f : SolanaM Unit} {c g1 g2 : Bool} {e1 e2 : UInt64}
          (h : (if c then
              SolanaM.require g1 e1 >>= fun _ => SolanaM.require g2 e2 >>= fun _ => f
            else f) marketState = .ok () t) : f marketState = .ok () t := by
        rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨_, h⟩
        · guard h with _
          guard h with _
          exact h
        · exact h
      replace h := common h
      iterate 4 (readWord h)
      guard h with _
      guard h with _
      guard h with fee
      obtain ⟨settle, hs, h⟩ := stage h
      rw [bind_ok_iff] at h
      obtain ⟨⟨now, ts⟩, st, hc, h⟩ := h
      dsimp only at h
      step h with _ _ _
      as_aux_lemma =>
        let d := cfg.dataPtr
        let write (flags : UInt8) := writeEwmaConfig d (s.readU64 (ix.ptr + 8)) (s.readU64 (ix.ptr + 16))
          (s.readU64 (ix.ptr + 24)) (s.readU64 (ix.ptr + 32)) (s.readU64 (ix.ptr + 40))
          (s.readU64 (ix.ptr + 48)) (s.readU64 (ix.ptr + 56)) (s.readU64 (ix.ptr + 64))
          (marketState.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)) now
          ((marketState.readU64 (AccountView.dataPtr mkt + MktOff.fundingCfg) >>> 48) &&& 0xFFFF)
          flags (s.readU8 (ix.ptr + 1)) (s.readU8 (ix.ptr + 2)) (s.readU8 (ix.ptr + 3))
          (s.readU8 (ix.ptr + 4)) perc mkt live settle
        let settleId (flags : UInt8) := feedIdThen (ix.len ≥ 136) d ix.ptr 104 112 120 128
          EwoOff.settleFeedId flags FLAG_PIN_SETTLE_FID write
        change feedIdThen (ix.len ≥ 104) d ix.ptr 72 80 88 96 EwoOff.liveFeedId
          0 FLAG_PIN_LIVE_FID settleId _ = .ok () t at h
        obtain ⟨flags, st', h⟩ := reachFeedId h
        change feedIdThen (ix.len ≥ 136) d ix.ptr 104 112 120 128 EwoOff.settleFeedId
          flags FLAG_PIN_SETTLE_FID write st' = .ok () t at h
        obtain ⟨flags, st'', h⟩ := reachFeedId h
        change write flags st'' = .ok () t at h
        unfold write at h
        obtain ⟨ks, ws, hk, hw⟩ := peelInitStores h
        exact ⟨settle, now, ts, st, ks, ws, hs, hc, fee, hk, hw⟩
    obtain ⟨settle, now, _, _, ks, ws, hs, _, fee, hk, hw⟩ := reach
    refine ⟨n, cfg, ix, progId, pda, perc, mkt, live, settle, marketState, hp, hPda, hPerc, hMkt,
      hLive, hVerified, hs, fee, keyOk (auth ▸ hAuth), ks, ws, now, hk, hw, ?_⟩
    intro hd
    obtain ⟨ha, hb, hc⟩ := initWordsOut hd hw
    exact ⟨ha, hb, hc, fun safe => initKeyOut hd safe hk hw⟩

end EwmaInit
end Percolator.Verify.TypedCompanionStrengthened
