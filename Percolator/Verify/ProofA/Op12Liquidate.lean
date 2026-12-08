/-
  Percolator.Verify.ProofA.Op12Liquidate — Proof A Rules 2 & 3 (`Op 12` `handleLiquidate`
  exact trigger, non-vacuous contrapositive rejection of healthy victims, & Cut 9b flat fee).
  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY.
-/
import Percolator.Verify.ProofA.Shared

namespace Percolator.Verify.ProofA_ExactRules

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs

open Percolator.Verify.ProofA.Shared

private theorem if_unit2_jp_elim {α : Type} {c : Prop} [Decidable c] {a : SolanaM Unit} {k : Unit → SolanaM α}
    {r : α} {s s' : SvmState} (h : (if c then (a >>= k) else k ()) s = .ok r s') :
    ∃ s1, ((c ∧ a s = .ok () s1) ∨ (¬ c ∧ s1 = s)) ∧ k () s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h
    rcases h with ⟨⟨⟩, s1, ha, hk⟩; exact ⟨s1, Or.inl ⟨hc, ha⟩, hk⟩
  · simp only [hc, ↓reduceIte] at h
    exact ⟨s, Or.inr ⟨hc, rfl⟩, h⟩


private theorem accPtr_le_mono_of_valid {s : SvmState} {input : Ptr} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) {i j : Nat} (hij : i ≤ j) (hj : j < accs.length) :
    (accPtr input accs i).toNat ≤ (accPtr input accs j).toNat := by
  rw [hv.accPtr_toNat (Nat.le_of_lt (Nat.lt_of_le_of_lt hij hj)), hv.accPtr_toNat (Nat.le_of_lt hj)]
  have := accOffsetNat_mono hij (Nat.le_of_lt hj)
  omega


private def mktOffOutsideSettle (o : UInt64) : Bool :=
  decide (o.toNat + 8 ≤ MktOff.size.toNat) &&
  FieldSpan.disjoint ⟨o, 8⟩ ⟨MktOff.insurance, 8⟩ && FieldSpan.disjoint ⟨o, 8⟩ ⟨MktOff.insFronted, 8⟩ &&
  FieldSpan.disjoint ⟨o, 8⟩ ⟨MktOff.cumFronted, 8⟩ && FieldSpan.disjoint ⟨o, 8⟩ ⟨MktOff.cumRepaid, 8⟩ &&
  FieldSpan.disjoint ⟨o, 8⟩ ⟨MktOff.realizedPool, 8⟩ && FieldSpan.disjoint ⟨o, 8⟩ ⟨MktOff.totalPosPnl, 8⟩ &&
  FieldSpan.disjoint ⟨o, 8⟩ ⟨MktOff.buffer, 8⟩ && FieldSpan.disjoint ⟨o, 8⟩ ⟨MktOff.cumBadDebtPaid, 8⟩ &&
  FieldSpan.disjoint ⟨o, 8⟩ ⟨MktOff.status, 1⟩

private theorem settleRefresh_mkt_readU64_eq {dData mData fData slotIdx o : UInt64} {ab : Bool} {sCk sSet : SvmState}
    (hdV : DexPtrValid dData) (hmV : MktPtrValid mData) (hfV : PflPtrValid fData) (hIdx : slotIdx.toNat < MAX_LEGS.toNat)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size) (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hFrame : memEqOutside sSet.mem sCk.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx ab)))
    (hOut : mktOffOutsideSettle o = true) : sSet.readU64 (mData + o) = sCk.readU64 (mData + o) := by
  unfold mktOffOutsideSettle at hOut; simp only [Bool.and_eq_true, decide_eq_true_eq] at hOut
  rcases hOut with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ho, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
  exact hmV.memEqOutside_readU64 ho hFrame fun x hx hr => by
    rcases hr with h | h | h | h | h | h | h | h | h | ⟨_, h | h | h | h⟩ | (h | h | h | h | h)
    · exact spanValid_disj_other_acct hmV hdV ho (by decide) (spansDisjoint_symm hDM) hx h
    · exact spanValid_field_disj hmV ho (by decide) h1 hx h
    · exact spanValid_field_disj hmV ho (by decide) h2 hx h
    · exact spanValid_field_disj hmV ho (by decide) h3 hx h
    · exact spanValid_field_disj hmV ho (by decide) h4 hx h
    · exact spanValid_disj_other_acct hmV hdV ho (by decide) (spansDisjoint_symm hDM) hx h
    · exact spanValid_disj_other_acct hmV hdV ho (by decide) (spansDisjoint_symm hDM) hx h
    · exact spanValid_field_disj hmV ho (by decide) h5 hx h
    · exact spanValid_field_disj hmV ho (by decide) h6 hx h
    · exact spanValid_disj_other_acct hmV hdV ho (by decide) (spansDisjoint_symm hDM) hx h
    · exact spanValid_field_disj hmV ho (by decide) h7 hx h
    · exact spanValid_field_disj hmV ho (by decide) h8 hx h
    · exact spanValid_field_disj hmV ho (by decide) h9 hx h
    · exact spanValid_disj_other_acct hmV hfV ho (by decide) hMF hx h
    · exact spanValid_disj_other_acct hmV hfV ho (by decide) hMF hx h
    · exact spanValid_disj_other_acct hmV hfV ho (by decide) hMF hx h
    · exact spanValid_disj_other_acct hmV hfV ho (by decide) hMF hx h
    · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hfV hIdx h) (hmV.inSpan_sub ho hx)


/-! ## Section 1: Rules 2 & 3 — `Op 12` (`handleLiquidate`) Trigger, Contrapositive & Flat Fee -/

private theorem loadOptU8_ok (ixPtr ixLen off : UInt64) (v : UInt8) (s s' : SvmState)
    (h : Program.loadOptU8 ixPtr ixLen off s = .ok v s') :
    s' = s ∧ v = (if ixLen > off then s.readU8 (ixPtr + off) else 0) := by
  unfold Program.loadOptU8 at h
  by_cases hc : ixLen > off <;> simp only [hc, ↓reduceIte] at h ⊢
  · rw [loadU8_ok_iff] at h; exact ⟨h.2, h.1⟩
  · rw [pure_ok_iff] at h; exact ⟨h.2, h.1⟩

private theorem loadOptU64_ok (ixPtr ixLen off : UInt64) (v : UInt64) (s s' : SvmState)
    (h : Program.loadOptU64 ixPtr ixLen off s = .ok v s') :
    s' = s ∧ v = (if ixLen >= off + 8 then s.readU64 (ixPtr + off) else 0) := by
  unfold Program.loadOptU64 at h
  by_cases hc : ixLen >= off + 8 <;> simp only [hc, ↓reduceIte] at h ⊢
  · rw [loadU64_ok_iff] at h; exact ⟨h.2, h.1⟩
  · rw [pure_ok_iff] at h; exact ⟨h.2, h.1⟩

private def SvmMetaEq (s s' : SvmState) : Prop :=
  s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot

private theorem SvmMetaEq.refl (s : SvmState) : SvmMetaEq s s := ⟨rfl, rfl, rfl⟩
private theorem SvmMetaEq.trans {s1 s2 s3 : SvmState} (h1 : SvmMetaEq s1 s2) (h2 : SvmMetaEq s2 s3) :
    SvmMetaEq s1 s3 := ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

private def SvmMetaPres {α : Type} (m : SolanaM α) : Prop := ∀ s r s', m s = .ok r s' → SvmMetaEq s s'
private theorem SvmMetaPres.of_pm {α} {m : SolanaM α} (hp : PreservesMeta m) : SvmMetaPres m :=
  fun s r s' h => let m := hp s r s' h; ⟨m.2.2.2.2.2.2.2, m.2.2.2.2.2.2.1, m.1⟩
private theorem SvmMetaPres.pure {α} (a : α) : SvmMetaPres (Pure.pure a) := fun _ _ _ h => by cases h; exact ⟨rfl, rfl, rfl⟩
private theorem SvmMetaPres.fail {α} (e : UInt64) : SvmMetaPres (SolanaM.fail (α := α) e) := fun _ _ _ h => by cases h
private theorem SvmMetaPres.of_pureM {α} {m : SolanaM α} (hp : PureM m) : SvmMetaPres m :=
  fun s r s' h => by rw [hp s r s' h]; exact ⟨rfl, rfl, rfl⟩
private theorem SvmMetaPres.bind {α β} {m : SolanaM α} {f : α → SolanaM β}
    (hm : SvmMetaPres m) (hf : ∀ a, SvmMetaPres (f a)) : SvmMetaPres (m >>= f) :=
  fun s b s' h => by rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨a, s1, h1, h2⟩; exact (hm _ _ _ h1).trans (hf a _ _ _ h2)
private theorem SvmMetaPres.ite {α} (p : Prop) [Decidable p] {a b : SolanaM α}
    (ha : SvmMetaPres a) (hb : SvmMetaPres b) : SvmMetaPres (if p then a else b) := by split <;> assumption
private theorem SvmMetaPres.storeU64 (p o v : UInt64) : SvmMetaPres (storeU64 p o v) := fun _ _ _ h => by cases h; exact ⟨rfl, rfl, rfl⟩
private theorem SvmMetaPres.storeU8 (p o : UInt64) (v : UInt8) : SvmMetaPres (storeU8 p o v) := fun _ _ _ h => by cases h; exact ⟨rfl, rfl, rfl⟩
private theorem SvmMetaPres.loadU64 (p o : UInt64) : SvmMetaPres (loadU64 p o) := SvmMetaPres.of_pureM (PureM.loadU64 p o)
private theorem SvmMetaPres.loadU32 (p o : UInt64) : SvmMetaPres (loadU32 p o) := SvmMetaPres.of_pureM (PureM.loadU32 p o)
private theorem SvmMetaPres.loadU8 (p o : UInt64) : SvmMetaPres (loadU8 p o) := SvmMetaPres.of_pureM (PureM.loadU8 p o)
private theorem SvmMetaPres.require (c : Bool) (e : UInt64) : SvmMetaPres (SolanaM.require c e) := SvmMetaPres.of_pureM (PureM.require c e)
private theorem SvmMetaPres.cadd (a b : UInt64) : SvmMetaPres (checkedAdd64 a b) := SvmMetaPres.of_pureM (PureM.checkedAdd64 a b)
private theorem SvmMetaPres.csub (a b : UInt64) : SvmMetaPres (checkedSub64 a b) := SvmMetaPres.of_pureM (PureM.checkedSub64 a b)
private theorem SvmMetaPres.md (a b d : UInt64) : SvmMetaPres (Math.mulDiv64 a b d) := SvmMetaPres.of_pm (MathSpecs.mulDiv64_preservesMeta a b d)
private theorem SvmMetaPres.mdc (a b d : UInt64) : SvmMetaPres (Math.mulDiv64Ceil a b d) := SvmMetaPres.of_pm (MathSpecs.mulDiv64Ceil_preservesMeta a b d)
private theorem SvmMetaPres.add64 (b o d : UInt64) : SvmMetaPres (Program.addU64At b o d) :=
  SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.cadd _ _) fun _ => SvmMetaPres.storeU64 _ _ _
private theorem SvmMetaPres.sub64 (b o d : UInt64) : SvmMetaPres (Program.subU64At b o d) :=
  SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.csub _ _) fun _ => SvmMetaPres.storeU64 _ _ _

private theorem computeMarginWithFloor_pres (effQty markPrice bps floor : UInt64) :
    SvmMetaPres (Program.computeMarginWithFloor effQty markPrice bps floor) := by
  unfold Program.computeMarginWithFloor Program.computeMarginReq
  exact SvmMetaPres.ite _ (SvmMetaPres.pure _) <|
    SvmMetaPres.bind (SvmMetaPres.ite _ (SvmMetaPres.pure _)
      (SvmMetaPres.bind (SvmMetaPres.mdc _ _ _) fun _ => SvmMetaPres.mdc _ _ _)) fun _ => SvmMetaPres.pure _

private theorem mulDiv64Sat_pres (a b d : UInt64) : SvmMetaPres (Program.mulDiv64Sat a b d) :=
  SvmMetaPres.ite _ (SvmMetaPres.pure _) (SvmMetaPres.md _ _ _)

private theorem mulDiv64CeilSat_pres (a b d : UInt64) : SvmMetaPres (Program.mulDiv64CeilSat a b d) := by
  unfold Program.mulDiv64CeilSat
  exact SvmMetaPres.ite _ (SvmMetaPres.pure _) (SvmMetaPres.bind (SvmMetaPres.md _ _ _) fun _ =>
    SvmMetaPres.ite _ (SvmMetaPres.pure _) (SvmMetaPres.ite _
      (SvmMetaPres.ite _ (SvmMetaPres.pure _) (SvmMetaPres.pure _))
      (SvmMetaPres.ite _ (SvmMetaPres.pure _) (SvmMetaPres.pure _))))

private theorem subU64At_meta {b o d : UInt64} {s s' : SvmState} (h : Program.subU64At b o d s = .ok () s') : SvmMetaEq s s' :=
  SvmMetaPres.sub64 b o d s () s' h
private theorem addU64At_meta {b o d : UInt64} {s s' : SvmState} (h : Program.addU64At b o d s = .ok () s') : SvmMetaEq s s' :=
  SvmMetaPres.add64 b o d s () s' h
private theorem mulDiv64_meta (a b d ret : UInt64) (s s' : SvmState) (h : Math.mulDiv64 a b d s = .ok ret s') : SvmMetaEq s s' :=
  SvmMetaPres.md a b d s ret s' h

private theorem realizeFrontedPnl_pres (dData mData fData posPnl rPool totPnl availIns : UInt64) :
    SvmMetaPres (Program.realizeFrontedPnl dData mData fData posPnl rPool totPnl availIns) := by
  intro s r s' h
  unfold Program.realizeFrontedPnl at h
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) h with ⟨_, _, h⟩
  rcases ite_sol_cases h with hDo | hRet
  · have h1Ex : ∃ s1, SvmMetaEq s s1 ∧
        (if (posPnl - if posPnl < rPool then posPnl else rPool) > 0 then do
            Program.subU64At mData MktOff.insurance (posPnl - if posPnl < rPool then posPnl else rPool)
            Program.subU64At dData DexOff.totalInsurance (posPnl - if posPnl < rPool then posPnl else rPool)
            Program.addU64At mData MktOff.insFronted (posPnl - if posPnl < rPool then posPnl else rPool)
            storeU64 mData MktOff.cumFronted ((← loadU64 mData MktOff.cumFronted) + (posPnl - if posPnl < rPool then posPnl else rPool))
            Program.addU64At fData PflOff.capital posPnl
            Program.addU64At dData DexOff.totalCapital posPnl
            Program.subU64At mData MktOff.totalPosPnl posPnl
            pure 0
          else do
            Program.addU64At fData PflOff.capital posPnl
            Program.addU64At dData DexOff.totalCapital posPnl
            Program.subU64At mData MktOff.totalPosPnl posPnl
            pure 0) s1 = .ok r s' := by
      by_cases hR : (if posPnl < rPool then posPnl else rPool) > 0
      · simp only [hR, ↓reduceIte] at hDo
        rw [bind_ok_iff] at hDo; rcases hDo with ⟨_, sa, ha, hDo⟩
        rw [bind_ok_iff] at hDo; rcases hDo with ⟨_, sb, hb, hDo⟩
        exact ⟨sb, (subU64At_meta ha).trans (subU64At_meta hb), hDo⟩
      · simp only [hR, ↓reduceIte] at hDo
        exact ⟨s, SvmMetaEq.refl _, hDo⟩
    rcases h1Ex with ⟨s1, m1, hDo⟩
    have h2 : ∃ s2, SvmMetaEq s1 s2 ∧
        (Program.addU64At fData PflOff.capital posPnl >>= fun _ =>
          Program.addU64At dData DexOff.totalCapital posPnl >>= fun _ =>
          Program.subU64At mData MktOff.totalPosPnl posPnl >>= fun _ => pure 0) s2 = .ok r s' := by
      by_cases hI : (posPnl - if posPnl < rPool then posPnl else rPool) > 0
      · simp only [hI, ↓reduceIte] at hDo
        rw [bind_ok_iff] at hDo; rcases hDo with ⟨_, sa, ha, hDo⟩
        rw [bind_ok_iff] at hDo; rcases hDo with ⟨_, sb, hb, hDo⟩
        rw [bind_ok_iff] at hDo; rcases hDo with ⟨_, sc, hc, hDo⟩
        have hDo := bind_loadU64_ok hDo
        rw [bind_ok_iff] at hDo; rcases hDo with ⟨_, sd, hd, ht⟩
        exact ⟨sd, (((subU64At_meta ha).trans (subU64At_meta hb)).trans (addU64At_meta hc)).trans (SvmMetaPres.storeU64 _ _ _ _ _ _ hd), ht⟩
      · simp only [hI, ↓reduceIte] at hDo
        exact ⟨s1, SvmMetaEq.refl _, hDo⟩
    rcases h2 with ⟨s2, m2, hDo⟩
    rw [bind_ok_iff] at hDo; rcases hDo with ⟨_, sa, ha, hDo⟩
    rw [bind_ok_iff] at hDo; rcases hDo with ⟨_, sb, hb, hDo⟩
    rw [bind_ok_iff] at hDo; rcases hDo with ⟨_, sc, hc, hR⟩
    rw [pure_ok_iff] at hR; rcases hR with ⟨_, rfl⟩
    exact (m1.trans m2).trans (((addU64At_meta ha).trans (addU64At_meta hb)).trans (subU64At_meta hc))
  · rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, rfl⟩; exact SvmMetaEq.refl _

private theorem realizeWinnerPnl_pres (dData mData fData posPnl : UInt64) :
    SvmMetaPres (Program.realizeWinnerPnl dData mData fData posPnl) := by
  intro s r s' h
  unfold Program.realizeWinnerPnl at h
  rcases ite_sol_cases h with h0 | h1
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, rfl⟩; exact SvmMetaEq.refl _
  · have h1 := bind_loadU64_ok h1; have h1 := bind_loadU64_ok h1; have h1 := bind_loadU8_ok h1
    rcases ite_sol_cases h1 with hNotAct | hNorm
    · rw [pure_ok_iff] at hNotAct; rcases hNotAct with ⟨_, rfl⟩; exact SvmMetaEq.refl _
    · rcases ite_sol_cases hNorm with hFull | hFront
      · rw [bind_ok_iff] at hFull; rcases hFull with ⟨_, a, ha, hFull⟩
        rw [bind_ok_iff] at hFull; rcases hFull with ⟨_, b, hb, hFull⟩
        rw [bind_ok_iff] at hFull; rcases hFull with ⟨_, c, hc, hFull⟩
        rw [bind_ok_iff] at hFull; rcases hFull with ⟨_, d, hd, hFull⟩
        rw [bind_ok_iff] at hFull; rcases hFull with ⟨_, e, he, hRet⟩
        rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, rfl⟩
        exact (((((subU64At_meta ha).trans (subU64At_meta hb)).trans (addU64At_meta hc)).trans
          (addU64At_meta hd)).trans (subU64At_meta he))
      · have hFront := bind_loadU16_ok hFront
        rcases ite_sol_cases hFront with hFr | hPend
        · have hFr := bind_loadU64_ok hFr; have hFr := bind_loadU64_ok hFr
          rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hFr with ⟨nav, _, hFr⟩
          by_cases hFullCap : ((s.readU16 (mData + MktOff.maxFrontBps)).toUInt64 == BPS_DEN) = true
          · simp only [hFullCap, ↓reduceIte] at hFr
            rw [pure_bind] at hFr; exact realizeFrontedPnl_pres _ _ _ _ _ _ _ _ _ _ hFr
          · simp only [hFullCap, Bool.false_eq_true, ↓reduceIte] at hFr
            rw [bind_ok_iff] at hFr; rcases hFr with ⟨capIns, s1, hMd, hRF⟩
            exact (mulDiv64_meta _ _ _ _ _ _ hMd).trans (realizeFrontedPnl_pres _ _ _ _ _ _ _ _ _ _ hRF)
        · rw [pure_ok_iff] at hPend; rcases hPend with ⟨_, rfl⟩; exact SvmMetaEq.refl _

private theorem syncLegMargins_pres (mData fData slotIdx curSlot : UInt64) :
    SvmMetaPres (Program.syncLegMargins mData fData slotIdx curSlot) := by
  unfold Program.syncLegMargins Program.legEffectiveQty
  exact SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU8 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.bind (SvmMetaPres.loadU8 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
      SvmMetaPres.ite _ (SvmMetaPres.pure _) (SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.md _ _ _)) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (computeMarginWithFloor_pres _ _ _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (computeMarginWithFloor_pres _ _ _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.cadd _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.cadd _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.storeU8 _ _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.storeU8 _ _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
    SvmMetaPres.ite _
      (SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.sub64 _ _ _) fun _ => SvmMetaPres.add64 _ _ _)
      (SvmMetaPres.ite _
        (SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.ite _
          (SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.add64 _ _ _) fun _ => SvmMetaPres.storeU64 _ _ _)
          (SvmMetaPres.pure _))
        (SvmMetaPres.pure _))

private theorem settleAndRefreshLeg_meta (dData mData fData slotIdx curSlot : UInt64) (allowBankrupt : Bool) :
    SvmMetaPres (Program.settleAndRefreshLeg dData mData fData slotIdx curSlot allowBankrupt) := by
  have hCr : ∀ a, SvmMetaPres (Program.creditMarketFromLoser dData mData a) := fun a st r st' hc => by
    unfold Program.creditMarketFromLoser at hc
    have hc := bind_loadU64_ok hc
    have h1 : ∃ s1, SvmMetaEq st s1 ∧
        (if a - (if a < st.readU64 (mData + MktOff.insFronted) then a else st.readU64 (mData + MktOff.insFronted)) > 0 then
          Program.addU64At mData MktOff.realizedPool (a - (if a < st.readU64 (mData + MktOff.insFronted) then a else st.readU64 (mData + MktOff.insFronted))) >>= fun _ =>
          Program.addU64At dData DexOff.totalResidual (a - (if a < st.readU64 (mData + MktOff.insFronted) then a else st.readU64 (mData + MktOff.insFronted)))
        else pure ()) s1 = .ok r st' := by
      by_cases hRep : (if a < st.readU64 (mData + MktOff.insFronted) then a else st.readU64 (mData + MktOff.insFronted)) > 0
      · simp only [hRep, ↓reduceIte] at hc
        rw [bind_ok_iff] at hc; rcases hc with ⟨_, s1, h1, hc⟩
        rw [bind_ok_iff] at hc; rcases hc with ⟨_, s2, h2, hc⟩
        rw [bind_ok_iff] at hc; rcases hc with ⟨_, s3, h3, hc⟩
        have hc := bind_loadU64_ok hc
        rw [bind_ok_iff] at hc; rcases hc with ⟨_, s4, h4, hTail⟩
        exact ⟨s4, (((subU64At_meta h1).trans (addU64At_meta h2)).trans (addU64At_meta h3)).trans
          (SvmMetaPres.storeU64 _ _ _ _ _ _ h4), hTail⟩
      · simp only [hRep, ↓reduceIte] at hc; exact ⟨st, SvmMetaEq.refl _, hc⟩
    rcases h1 with ⟨s1, hs1, hTail⟩
    by_cases hToR : a - (if a < st.readU64 (mData + MktOff.insFronted) then a else st.readU64 (mData + MktOff.insFronted)) > 0
    · simp only [hToR, ↓reduceIte] at hTail
      exact hs1.trans ((SvmMetaPres.bind (SvmMetaPres.add64 _ _ _) fun _ => SvmMetaPres.add64 _ _ _) s1 r st' hTail)
    · simp only [hToR, ↓reduceIte] at hTail; exact hs1.trans (SvmMetaPres.pure () s1 r st' hTail)
  have hWo : ∀ sf', SvmMetaPres (Program.writeOffShortfall dData mData sf' allowBankrupt) := fun sf' => by
    unfold Program.writeOffShortfall
    have hAfter : SvmMetaPres (do
        let buf ← loadU64 mData MktOff.buffer
        let c := if sf' < buf then sf' else buf
        if c > 0 then
          Program.subU64At mData MktOff.buffer c
          Program.subU64At dData DexOff.totalBuffer c
          storeU64 mData MktOff.cumBadDebtPaid ((← loadU64 mData MktOff.cumBadDebtPaid) + c)
          Program.creditMarketFromLoser dData mData c
        pure sf') :=
      SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun buf =>
      let c := if sf' < buf then sf' else buf
      SvmMetaPres.ite (c > 0)
        (SvmMetaPres.bind (SvmMetaPres.sub64 _ _ _) fun _ =>
         SvmMetaPres.bind (SvmMetaPres.sub64 _ _ _) fun _ =>
         SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
         SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ =>
         SvmMetaPres.bind (hCr _) fun _ => SvmMetaPres.pure _)
        (SvmMetaPres.pure _)
    exact SvmMetaPres.ite _ (SvmMetaPres.pure _) <|
      SvmMetaPres.ite _ (SvmMetaPres.bind (SvmMetaPres.fail _) fun _ => hAfter) hAfter
  have hCg : ∀ p g, SvmMetaPres (Program.creditSatGain mData p g) := fun _ _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ => SvmMetaPres.pure _
  have hFw : ∀ lp pp loss, SvmMetaPres (Program.settleFirewallLoss dData mData fData lp pp loss allowBankrupt) := fun lp pp loss => by
    unfold Program.settleFirewallLoss
    have hK3 : ∀ (capDeb sf' : UInt64), SvmMetaPres (if capDeb > 0 then (do
        Program.subU64At dData DexOff.totalCapital capDeb
        Program.creditMarketFromLoser dData mData capDeb
        pure (pp - if loss < pp then loss else pp, sf')) else pure (pp - if loss < pp then loss else pp, sf')) :=
      fun _ _ => SvmMetaPres.ite _ (SvmMetaPres.bind (SvmMetaPres.sub64 _ _ _) fun _ =>
        SvmMetaPres.bind (hCr _) fun _ => SvmMetaPres.pure _) (SvmMetaPres.pure _)
    have hK2 : ∀ (freeCap legLock : UInt64), SvmMetaPres (
        let pnlB := if loss < pp then loss else pp
        let rem1 := loss - pnlB
        let freeDeb := if rem1 < freeCap then rem1 else freeCap
        let rem2 := rem1 - freeDeb
        let lockDeb := if rem2 < legLock then rem2 else legLock
        let jp := fun (_ : Unit) => do
          let sf' ← Program.writeOffShortfall dData mData (rem2 - lockDeb) allowBankrupt
          let capDeb := freeDeb + lockDeb
          if capDeb > 0 then (do Program.subU64At dData DexOff.totalCapital capDeb; Program.creditMarketFromLoser dData mData capDeb; pure (pp - pnlB, sf'))
          else pure (pp - pnlB, sf')
        if lockDeb > 0 then (do storeU64 lp LegOff.lockedMm (legLock - lockDeb); let r ← Program.subU64At fData PflOff.totalLockedMm lockDeb; jp r)
        else jp ()) := fun _ _ =>
      let hjp : ∀ _ : Unit, SvmMetaPres _ := fun _ => SvmMetaPres.bind (hWo _) fun sf' => hK3 _ sf'
      SvmMetaPres.ite _ (SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.sub64 _ _ _) hjp) (hjp ())
    have hK1 : SvmMetaPres (
        let pnlB := if loss < pp then loss else pp
        let rem1 := loss - pnlB
        do let freeCap ← loadU64 fData PflOff.capital
           let freeDeb := if rem1 < freeCap then rem1 else freeCap
           let jp := fun (_ : Unit) => do
             let legLock ← loadU64 lp LegOff.lockedMm
             let rem2 := rem1 - freeDeb
             let lockDeb := if rem2 < legLock then rem2 else legLock
             let jp2 := fun (_ : Unit) => do
               let sf' ← Program.writeOffShortfall dData mData (rem2 - lockDeb) allowBankrupt
               let capDeb := freeDeb + lockDeb
               if capDeb > 0 then (do Program.subU64At dData DexOff.totalCapital capDeb; Program.creditMarketFromLoser dData mData capDeb; pure (pp - pnlB, sf'))
               else pure (pp - pnlB, sf')
             if lockDeb > 0 then (do storeU64 lp LegOff.lockedMm (legLock - lockDeb); let r ← Program.subU64At fData PflOff.totalLockedMm lockDeb; jp2 r)
             else jp2 ()
           if freeDeb > 0 then (do let r ← storeU64 fData PflOff.capital (freeCap - freeDeb); jp r) else jp ()) :=
      SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun freeCap =>
        let hjp : ∀ _ : Unit, SvmMetaPres _ := fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun legLock => hK2 freeCap legLock
        SvmMetaPres.ite _ (SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) hjp) (hjp ())
    exact SvmMetaPres.ite _ (SvmMetaPres.bind (SvmMetaPres.sub64 _ _ _) fun _ => hK1) hK1
  have hTail : ∀ pp sh : UInt64, SvmMetaPres (do
      let pp' ← Program.realizeWinnerPnl dData mData fData pp
      storeU64 (Program.legPtrAt fData slotIdx) LegOff.posPnl pp'
      Program.syncLegMargins mData fData slotIdx curSlot
      pure sh) := fun _ _ =>
    SvmMetaPres.bind (realizeWinnerPnl_pres _ _ _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ =>
    SvmMetaPres.bind (syncLegMargins_pres _ _ _ _) fun _ => SvmMetaPres.pure _
  unfold Program.settleAndRefreshLeg
  exact SvmMetaPres.bind (SvmMetaPres.loadU8 _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
    SvmMetaPres.ite _
      (SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun kSide =>
       SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
       let hJp2 := fun (_ : Unit) (pp sh : UInt64) => SvmMetaPres.bind (SvmMetaPres.storeU64 (Program.legPtrAt fData slotIdx) LegOff.entryK kSide) fun _ => hTail pp sh
       SvmMetaPres.ite _
         (SvmMetaPres.bind (mulDiv64Sat_pres _ _ _) fun _ => SvmMetaPres.bind (hCg _ _) fun pp => hJp2 () pp 0)
         (SvmMetaPres.ite _
           (SvmMetaPres.bind (mulDiv64CeilSat_pres _ _ _) fun _ =>
            SvmMetaPres.bind (hFw _ _ _) fun ⟨pp', sf'⟩ =>
            SvmMetaPres.ite _
              (SvmMetaPres.bind (SvmMetaPres.loadU8 _ _) fun _ =>
               SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
               SvmMetaPres.ite _
                 (SvmMetaPres.bind (SvmMetaPres.storeU8 _ _ _) fun _ => hJp2 () pp' sf')
                 (hJp2 () pp' sf'))
              (hJp2 () pp' sf'))
           (hJp2 () _ 0)))
      (hTail _ 0)

private theorem checkAllLegsFreshLoop_meta (fData freshCtx curSlot idx : UInt64) (requireLocked : Bool) :
    SvmMetaPres (Program.checkAllLegsFreshLoop fData freshCtx curSlot idx requireLocked) := by
  have hDL : ∀ a, SvmMetaPres (AccountView.dataLen a) := fun _ _ _ _ hdl => by
    unfold AccountView.dataLen rawLoadU64 at hdl; cases hdl; exact ⟨rfl, rfl, rfl⟩
  have hVerMkt : ∀ lp mkt progId, SvmMetaPres (Program.verifyLegFreshAgainstMkt fData lp mkt progId curSlot requireLocked) := fun _ _ _ =>
    SvmMetaPres.bind (SvmMetaPres.of_pureM (pureM_prog_requireKeyEq _ _ _)) fun _ =>
    SvmMetaPres.bind (hDL _) fun _ => SvmMetaPres.bind (SvmMetaPres.require _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU32 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.require _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU8 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU8 _ _) fun _ =>
    SvmMetaPres.ite _
      (SvmMetaPres.bind (SvmMetaPres.require _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.require _ _) fun _ =>
       SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
       SvmMetaPres.bind (SvmMetaPres.loadU8 _ _) fun _ =>
       SvmMetaPres.bind (SvmMetaPres.require _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
       SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
       SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
       SvmMetaPres.bind (SvmMetaPres.md _ _ _) fun _ => SvmMetaPres.bind (computeMarginWithFloor_pres _ _ _ _) fun _ =>
       SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.require _ _)
      (SvmMetaPres.bind (SvmMetaPres.require _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
       SvmMetaPres.bind (mulDiv64CeilSat_pres _ _ _) fun _ =>
       SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
       SvmMetaPres.bind (SvmMetaPres.cadd _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
       SvmMetaPres.bind (SvmMetaPres.cadd _ _) fun _ => SvmMetaPres.require _ _)
  have hVerCtx : ∀ lp, SvmMetaPres (Program.verifyLegMktFresh fData lp freshCtx curSlot requireLocked) := fun lp =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun progId => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun mktArr =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun nArr => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun trailStart =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun trailCnt =>
    let hJp2 : ∀ mFound : UInt64, SvmMetaPres (do SolanaM.require (mFound != 0) PErr.stalePortfolioLeg; Program.verifyLegFreshAgainstMkt fData lp mFound progId curSlot requireLocked) :=
      fun mFound => SvmMetaPres.bind (SvmMetaPres.require _ _) fun _ => hVerMkt lp mFound progId
    let hJp1 : ∀ m1 : UInt64, SvmMetaPres _ := fun m1 =>
      SvmMetaPres.ite _ (SvmMetaPres.bind (SvmMetaPres.pure m1) hJp2)
        (SvmMetaPres.ite _ (SvmMetaPres.bind (SvmMetaPres.of_pureM (findMktInTrailLoop_pure trailStart (lp + LegOff.market) trailCnt)) hJp2)
          (SvmMetaPres.bind (SvmMetaPres.pure 0) hJp2))
    SvmMetaPres.ite _ (SvmMetaPres.bind (SvmMetaPres.of_pureM (findMktInArrLoop_pure mktArr (lp + LegOff.market) 0 nArr)) hJp1)
      (SvmMetaPres.bind (SvmMetaPres.pure 0) hJp1)
  suffices ∀ n : Nat, ∀ i : UInt64, (MAX_LEGS - i).toNat = n → SvmMetaPres (Program.checkAllLegsFreshLoop fData freshCtx curSlot i requireLocked) from
    this (MAX_LEGS - idx).toNat idx rfl
  intro n; induction n with
  | zero =>
    intro i hn; unfold Program.checkAllLegsFreshLoop
    by_cases hge : i ≥ MAX_LEGS
    · simp only [hge, ↓reduceDIte]; exact SvmMetaPres.pure ()
    · exfalso; have hlt : i.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge fun h => hge (UInt64.le_iff_toNat_le.mpr h)
      rw [u64_sub_toNat_noWrap (by omega)] at hn; omega
  | succ k ih =>
    intro i hn; unfold Program.checkAllLegsFreshLoop
    by_cases hge : i ≥ MAX_LEGS
    · simp only [hge, ↓reduceDIte]; exact SvmMetaPres.pure ()
    · simp only [hge, ↓reduceDIte]
      have hlt : i.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge fun h => hge (UInt64.le_iff_toNat_le.mpr h)
      have hSub : (MAX_LEGS - (i + 1)).toNat = k := by
        have h1 : (1 : UInt64).toNat = 1 := rfl; have h8 : MAX_LEGS.toNat = 8 := rfl
        have hAdd : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (by omega)
        rw [u64_sub_toNat_noWrap (by omega)] at hn; rw [u64_sub_toNat_noWrap (by omega), hAdd]; omega
      let hNext := ih (i + 1) hSub
      let hFresh := SvmMetaPres.ite (freshCtx != 0) (SvmMetaPres.bind (hVerCtx (Program.legPtrAt fData i)) fun _ => hNext) hNext
      exact SvmMetaPres.bind (SvmMetaPres.loadU8 _ _) fun _ =>
        SvmMetaPres.ite _ (SvmMetaPres.bind (SvmMetaPres.loadU8 _ _) fun _ => SvmMetaPres.ite _
          (SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.require _ _) fun _ =>
           SvmMetaPres.ite _ (SvmMetaPres.bind (SvmMetaPres.loadU8 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
             SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.require _ _) fun _ => hFresh) hFresh)
          hNext) hNext

private theorem getClockSlot_meta {curSlot : UInt64} {s s' : SvmState}
    (h : Program.getClockSlot s = .ok curSlot s') : SvmMetaEq s s' := by
  unfold Program.getClockSlot at h
  rw [bind_ok_iff] at h; rcases h with ⟨buf, s1, hAl, h⟩
  rw [stackAlloc_ok_iff] at hAl; rcases hAl with ⟨_, rfl⟩
  rw [bind_ok_iff] at h; rcases h with ⟨rc, s2, hSys, h⟩
  rcases bind_require_ok h with ⟨_, hLd⟩
  rw [loadU64_ok_iff] at hLd; rcases hLd with ⟨_, rfl⟩
  unfold sysGetClock at hSys; split at hSys <;> (cases hSys; exact ⟨rfl, rfl, rfl⟩)

private theorem creditMarketFromLoser_writes (dData mData capDeb : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hOk : Program.creditMarketFromLoser dData mData capDeb s = .ok () s') :
    s'.stackSp = s.stackSp ∧
    memEqOutside s'.mem s.mem (fun x =>
      inSpan dData DexOff.size x ∨
      inSpan (mData + MktOff.insFronted) 8 x ∨
      inSpan (mData + MktOff.insurance) 8 x ∨
      inSpan (mData + MktOff.cumRepaid) 8 x ∨
      inSpan (mData + MktOff.realizedPool) 8 x) := by
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  unfold Program.creditMarketFromLoser at hOk
  have hOk := bind_loadU64_ok hOk
  have h1 : ∃ s1, s1.stackSp = s.stackSp ∧
      memEqOutside s1.mem s.mem (fun x =>
        inSpan dData DexOff.size x ∨ inSpan (mData + MktOff.insFronted) 8 x ∨
        inSpan (mData + MktOff.insurance) 8 x ∨ inSpan (mData + MktOff.cumRepaid) 8 x) ∧
      (if capDeb - (if capDeb < s.readU64 (mData + MktOff.insFronted) then capDeb else s.readU64 (mData + MktOff.insFronted)) > 0 then
        Program.addU64At mData MktOff.realizedPool (capDeb - (if capDeb < s.readU64 (mData + MktOff.insFronted) then capDeb else s.readU64 (mData + MktOff.insFronted))) >>= fun _ =>
        Program.addU64At dData DexOff.totalResidual (capDeb - (if capDeb < s.readU64 (mData + MktOff.insFronted) then capDeb else s.readU64 (mData + MktOff.insFronted)))
      else pure ()) s1 = .ok () s' := by
    rcases ite_sol_cases hOk with hRep | hNo
    · rw [bind_ok_iff] at hRep; rcases hRep with ⟨_, s1, ha, hRep⟩
      rw [bind_ok_iff] at hRep; rcases hRep with ⟨_, s2, hb, hRep⟩
      rw [bind_ok_iff] at hRep; rcases hRep with ⟨_, s3, hc, hRep⟩
      have hRep := bind_loadU64_ok hRep
      rw [bind_ok_iff] at hRep; rcases hRep with ⟨_, s4, hSt, hTail⟩
      rw [storeU64_ok_iff] at hSt; subst s4
      have ⟨ma, spa, _⟩ := subU64At_step hm (by decide) ha
      have ⟨mb, spb, _⟩ := addU64At_step hm (by decide) hb
      have ⟨mc, spc, _⟩ := addU64At_step hd (by decide) hc
      refine ⟨s3.writeU64 (mData + MktOff.cumRepaid) _, ?_, fun x hx => ?_, hTail⟩
      · change s3.stackSp = s.stackSp; rw [spc, spb, spa]
      rw [mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.cumRepaid (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr h)))),
          mc x (fun h => hx (Or.inl (hd.inSpan_sub (by decide) h))),
          mb x (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
          ma x (fun h => hx (Or.inr (Or.inl h)))]
    · exact ⟨s, rfl, memEqOutside_refl _ _, hNo⟩
  rcases h1 with ⟨s1, sp1, m1, hOk⟩
  rcases ite_sol_cases hOk with hToR | hNo
  · rw [bind_ok_iff] at hToR; rcases hToR with ⟨_, s2, ha, hb⟩
    have ⟨ma, spa, _⟩ := addU64At_step hm (by decide) ha
    have ⟨mb, spb, _⟩ := addU64At_step hd (by decide) hb
    have hM1' : memEqOutside s1.mem s.mem (fun x =>
        inSpan dData DexOff.size x ∨ inSpan (mData + MktOff.insFronted) 8 x ∨
        inSpan (mData + MktOff.insurance) 8 x ∨ inSpan (mData + MktOff.cumRepaid) 8 x ∨
        inSpan (mData + MktOff.realizedPool) 8 x) := fun x hx =>
      m1 x fun h => h.elim (fun h1 => hx (Or.inl h1)) fun h => h.elim (fun h2 => hx (Or.inr (Or.inl h2)))
        fun h => h.elim (fun h3 => hx (Or.inr (Or.inr (Or.inl h3)))) fun h4 => hx (Or.inr (Or.inr (Or.inr (Or.inl h4))))
    refine ⟨by rw [spb, spa, sp1], fun x hx => ?_⟩
    rw [mb x (fun h => hx (Or.inl (hd.inSpan_sub (by decide) h))),
        ma x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr h))))),
        hM1' x hx]
  · rw [pure_ok_iff] at hNo; rcases hNo with ⟨_, rfl⟩
    exact ⟨sp1, fun x hx => m1 x fun h => h.elim (fun h1 => hx (Or.inl h1)) fun h => h.elim (fun h2 => hx (Or.inr (Or.inl h2)))
      fun h => h.elim (fun h3 => hx (Or.inr (Or.inr (Or.inl h3)))) fun h4 => hx (Or.inr (Or.inr (Or.inr (Or.inl h4))))⟩

private theorem writeOffShortfall_writes (dData mData sf ret : UInt64) (ab : Bool) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hOk : Program.writeOffShortfall dData mData sf ab s = .ok ret s') :
    ret = sf ∧ s'.stackSp = s.stackSp ∧
    memEqOutside s'.mem s.mem (fun x =>
      inSpan dData DexOff.size x ∨
      inSpan (mData + MktOff.buffer) 8 x ∨
      inSpan (mData + MktOff.cumBadDebtPaid) 8 x ∨
      inSpan (mData + MktOff.insFronted) 8 x ∨
      inSpan (mData + MktOff.insurance) 8 x ∨
      inSpan (mData + MktOff.cumRepaid) 8 x ∨
      inSpan (mData + MktOff.realizedPool) 8 x) := by
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  unfold Program.writeOffShortfall at hOk
  by_cases h0 : (sf == 0) = true
  · simp only [h0, ↓reduceIte, pure_ok_iff] at hOk; rcases hOk with ⟨hEq, rfl⟩
    have hSf0 : sf = 0 := beq_iff_eq.mp h0
    exact ⟨by rw [hEq, hSf0], rfl, memEqOutside_refl _ _⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hOk
    by_cases hAb : (!ab) = true
    · simp only [hAb, ↓reduceIte] at hOk; unfold SolanaM.fail at hOk; cases hOk
    · simp only [hAb, Bool.false_eq_true, ↓reduceIte] at hOk
      have hOk := bind_loadU64_ok hOk
      by_cases hC : (if sf < s.readU64 (mData + MktOff.buffer) then sf else s.readU64 (mData + MktOff.buffer)) > 0
      · simp only [hC, ↓reduceIte] at hOk
        rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, sa, ha, hB⟩
        rw [bind_ok_iff] at hB; rcases hB with ⟨_, sb, hb, hc⟩
        have hc := bind_loadU64_ok hc
        rw [bind_ok_iff] at hc; rcases hc with ⟨_, sc, hSt, hB⟩
        rw [storeU64_ok_iff] at hSt; subst sc
        rw [bind_ok_iff] at hB; rcases hB with ⟨_, sd, hCr, hRet⟩
        rw [pure_ok_iff] at hRet; rcases hRet with ⟨rfl, rfl⟩
        have ⟨ma, spa, _⟩ := subU64At_step hm (by decide) ha
        have ⟨mb, spb, _⟩ := subU64At_step hd (by decide) hb
        have ⟨spCr, mCr⟩ := creditMarketFromLoser_writes dData mData _ _ _ hd hm hCr
        refine ⟨rfl, ?_, fun x hx => ?_⟩
        · rw [spCr]; change (sb.writeU64 (mData + MktOff.cumBadDebtPaid) _).stackSp = s.stackSp
          simp only [writeU64_stackSp]; rw [spb, spa]
        · rw [mCr x (fun h => hx (h.elim Or.inl fun h2 => Or.inr (Or.inr (Or.inr h2)))),
              mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.cumBadDebtPaid (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
              mb x (fun h => hx (Or.inl (hd.inSpan_sub (by decide) h))),
              ma x (fun h => hx (Or.inr (Or.inl h)))]
      · simp only [hC, ↓reduceIte, pure_ok_iff] at hOk; rcases hOk with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, memEqOutside_refl _ _⟩

private theorem settleFirewallLoss_tail
    (dData mData fData lp posPnl1 freeDeb lockDeb rem3 pp' sf' : UInt64) (ab : Bool) (sc s1 : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData)
    (hLpV : SpanValid lp PflOff.legStride) (_hDisjHdrLp : spansDisjoint fData PflOff.headerSize lp PflOff.legStride)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hDL : spansDisjoint dData DexOff.size lp PflOff.legStride)
    (hML : spansDisjoint mData MktOff.size lp PflOff.legStride)
    (hFw : (do
      let sf ← Program.writeOffShortfall dData mData rem3 ab
      let capDeb := freeDeb + lockDeb
      if capDeb > 0 then
        Program.subU64At dData DexOff.totalCapital capDeb
        Program.creditMarketFromLoser dData mData capDeb
      return (posPnl1, sf)) sc = .ok (pp', sf') s1) :
    pp' = posPnl1 ∧ sf' = rem3 ∧ s1.stackSp = sc.stackSp ∧
    s1.readU64 (fData + PflOff.capital) = sc.readU64 (fData + PflOff.capital) ∧
    s1.readU64 (lp + LegOff.lockedMm) = sc.readU64 (lp + LegOff.lockedMm) ∧
    memEqOutside s1.mem sc.mem (fun x =>
      inSpan dData DexOff.size x ∨ inSpan (mData + MktOff.buffer) 8 x ∨
      inSpan (mData + MktOff.cumBadDebtPaid) 8 x ∨ inSpan (mData + MktOff.insFronted) 8 x ∨
      inSpan (mData + MktOff.insurance) 8 x ∨ inSpan (mData + MktOff.cumRepaid) 8 x ∨
      inSpan (mData + MktOff.realizedPool) 8 x) := by
  rw [bind_ok_iff] at hFw; rcases hFw with ⟨sfW, sd, hWo, hFw⟩
  have ⟨hSfWEq, spWo, mWo⟩ := writeOffShortfall_writes dData mData rem3 sfW ab sc sd hd hm hWo
  subst sfW
  have hSdCap : sd.readU64 (fData + PflOff.capital) = sc.readU64 (fData + PflOff.capital) :=
    hf.memEqOutside_readU64 (by decide) (memEqOutside_weaken mWo fun _ h => Or.inr h) fun _ hx hr => by
      rcases hr with h | h | h | h | h | h | h
      · exact not_inSpan_of_spansDisjoint hDF (hf.inSpan_sub (by decide) hx) h
      all_goals exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
  have hSdLock : sd.readU64 (lp + LegOff.lockedMm) = sc.readU64 (lp + LegOff.lockedMm) :=
    hLpV.memEqOutside_readU64 (by decide) (memEqOutside_weaken mWo fun _ h => Or.inr h) fun _ hx hr => by
      rcases hr with h | h | h | h | h | h | h
      · exact not_inSpan_of_spansDisjoint hDL (hLpV.inSpan_sub (by decide) hx) h
      all_goals exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hML) hx h
  have ⟨hPpEq, hSfEq, mCap, spCap⟩ : pp' = posPnl1 ∧ sf' = rem3 ∧ memEqOutside s1.mem sd.mem (fun x =>
      inSpan dData DexOff.size x ∨ inSpan (mData + MktOff.buffer) 8 x ∨
      inSpan (mData + MktOff.cumBadDebtPaid) 8 x ∨ inSpan (mData + MktOff.insFronted) 8 x ∨
      inSpan (mData + MktOff.insurance) 8 x ∨ inSpan (mData + MktOff.cumRepaid) 8 x ∨
      inSpan (mData + MktOff.realizedPool) 8 x) ∧ s1.stackSp = sd.stackSp := by
    by_cases hCdPos : freeDeb + lockDeb > 0
    · simp only [hCdPos, ↓reduceIte, bind_ok_iff] at hFw
      rcases hFw with ⟨_, sa', ha', _, se, hb', hRet⟩
      rw [pure_ok_iff] at hRet; rcases hRet with ⟨hRetEq, rfl⟩
      have ⟨ma', spa', _⟩ := subU64At_step hd (by decide) ha'
      have ⟨spCr, mCr⟩ := creditMarketFromLoser_writes dData mData _ _ _ hd hm hb'
      refine ⟨congrArg Prod.fst hRetEq, congrArg Prod.snd hRetEq, fun x hx => ?_, by rw [spCr, ← spa']⟩
      rw [mCr x (fun h => hx (h.elim Or.inl fun h2 => Or.inr (Or.inr (Or.inr h2)))),
          ma' x (fun h => hx (Or.inl (hd.inSpan_sub (by decide) h)))]
    · simp only [hCdPos, ↓reduceIte, pure_ok_iff] at hFw
      rcases hFw with ⟨hRetEq, rfl⟩
      exact ⟨congrArg Prod.fst hRetEq, congrArg Prod.snd hRetEq, memEqOutside_refl _ _, rfl⟩
  refine ⟨hPpEq, hSfEq, by rw [spCap, spWo], ?_, ?_, fun x hx => ?_⟩
  · rw [← hSdCap]
    exact hf.memEqOutside_readU64 (by decide) (memEqOutside_weaken mCap fun _ h => Or.inr h) fun _ hx hr => by
      rcases hr with h | h | h | h | h | h | h
      · exact not_inSpan_of_spansDisjoint hDF (hf.inSpan_sub (by decide) hx) h
      all_goals exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
  · rw [← hSdLock]
    exact hLpV.memEqOutside_readU64 (by decide) (memEqOutside_weaken mCap fun _ h => Or.inr h) fun _ hx hr => by
      rcases hr with h | h | h | h | h | h | h
      · exact not_inSpan_of_spansDisjoint hDL (hLpV.inSpan_sub (by decide) hx) h
      all_goals exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hML) hx h
  · rw [mCap x hx, mWo x hx]

private theorem settleFirewallLoss_exact
    (dData mData fData lp posPnl loss pp' sf' : UInt64) (ab : Bool) (s s1 : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hLpV : SpanValid lp PflOff.legStride)
    (hDisjHdrLp : spansDisjoint fData PflOff.headerSize lp PflOff.legStride)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hDL : spansDisjoint dData DexOff.size lp PflOff.legStride)
    (hML : spansDisjoint mData MktOff.size lp PflOff.legStride)
    (hFw : Program.settleFirewallLoss dData mData fData lp posPnl loss ab s = .ok (pp', sf') s1) :
    s1.stackSp = s.stackSp ∧
    memEqOutside s1.mem s.mem (fun x =>
      inSpan dData DexOff.size x ∨
      inSpan (mData + MktOff.totalPosPnl) 8 x ∨
      inSpan (mData + MktOff.buffer) 8 x ∨
      inSpan (mData + MktOff.cumBadDebtPaid) 8 x ∨
      inSpan (mData + MktOff.insFronted) 8 x ∨
      inSpan (mData + MktOff.insurance) 8 x ∨
      inSpan (mData + MktOff.cumRepaid) 8 x ∨
      inSpan (mData + MktOff.realizedPool) 8 x ∨
      inSpan (fData + PflOff.capital) 8 x ∨
      inSpan (fData + PflOff.totalLockedMm) 8 x ∨
      inSpan (lp + LegOff.lockedMm) 8 x) ∧
    (loss.toNat ≤ (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (lp + LegOff.lockedMm)).toNat + posPnl.toNat →
      sf' = 0 ∧
      (s1.readU64 (fData + PflOff.capital)).toNat + (s1.readU64 (lp + LegOff.lockedMm)).toNat + pp'.toNat =
        (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (lp + LegOff.lockedMm)).toNat + posPnl.toNat - loss.toNat) := by
  have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_L := fun o hf' => (hLpV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  let pnlBurned := if loss < posPnl then loss else posPnl
  let posPnl1 := posPnl - pnlBurned
  let rem1 := loss - pnlBurned
  have hPnlB : pnlBurned.toNat = min loss.toNat posPnl.toNat := u64_min_ite_toNat loss posPnl
  have hPosPnl1 : posPnl1.toNat = posPnl.toNat - pnlBurned.toNat := u64_sub_toNat_noWrap (by rw [hPnlB]; exact Nat.min_le_right _ _)
  have hRem1 : rem1.toNat = loss.toNat - pnlBurned.toNat := u64_sub_toNat_noWrap (by rw [hPnlB]; exact Nat.min_le_left _ _)
  unfold Program.settleFirewallLoss at hFw
  rcases if_unit2_jp_elim hFw with ⟨sa, hSa, hFw⟩
  have ⟨ma, spa, hSaCap, hSaLock⟩ : memEqOutside sa.mem s.mem (fun x => inSpan (mData + MktOff.totalPosPnl) 8 x) ∧ sa.stackSp = s.stackSp ∧
      sa.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) ∧
      sa.readU64 (lp + LegOff.lockedMm) = s.readU64 (lp + LegOff.lockedMm) := by
    rcases hSa with ⟨_, ha⟩ | ⟨_, rfl⟩
    · have ⟨ma', spa', _⟩ := subU64At_step hm (by decide) ha
      exact ⟨ma', spa',
        hf.memEqOutside_readU64 (by decide) (memEqOutside_weaken ma' fun _ h => Or.inr h)
          (fun _ hx hm' => spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx hm'),
        hLpV.memEqOutside_readU64 (by decide) (memEqOutside_weaken ma' fun _ h => Or.inr h)
          (fun _ hx hm' => spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hML) hx hm')⟩
    · exact ⟨memEqOutside_refl _ _, rfl, rfl, rfl⟩
  have hFw := bind_loadU64_ok hFw
  let freeCap := s.readU64 (fData + PflOff.capital)
  let freeDeb := if rem1 < freeCap then rem1 else freeCap
  let rem2 := rem1 - freeDeb
  have hFreeB : freeDeb.toNat = min rem1.toNat freeCap.toNat := by
    change (if rem1 < freeCap then rem1 else freeCap).toNat = _; exact u64_min_ite_toNat rem1 freeCap
  have hRem2 : rem2.toNat = rem1.toNat - freeDeb.toNat := u64_sub_toNat_noWrap (by rw [hFreeB]; exact Nat.min_le_left _ _)
  have hCapDebNoW : freeDeb.toNat ≤ freeCap.toNat := by rw [hFreeB]; exact Nat.min_le_right _ _
  rcases if_unit2_jp_elim hFw with ⟨sb, hSb, hFw⟩
  have hIfC : (if rem1 < sa.readU64 (fData + PflOff.capital) then rem1 else sa.readU64 (fData + PflOff.capital)) = freeDeb := by
    change (if rem1 < sa.readU64 (fData + PflOff.capital) then rem1 else sa.readU64 (fData + PflOff.capital)) =
      (if rem1 < freeCap then rem1 else freeCap)
    rw [hSaCap]
  have ⟨mb, spb, hSbCap, hSbLock⟩ :
      memEqOutside sb.mem sa.mem (fun x => inSpan (fData + PflOff.capital) 8 x) ∧ sb.stackSp = sa.stackSp ∧
      (sb.readU64 (fData + PflOff.capital)).toNat = freeCap.toNat - freeDeb.toNat ∧
      sb.readU64 (lp + LegOff.lockedMm) = s.readU64 (lp + LegOff.lockedMm) := by
    rcases hSb with ⟨_, hb⟩ | ⟨hFdNeg, rfl⟩
    · rw [storeU64_ok_iff] at hb; subst sb
      refine ⟨fun x hx => mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.capital (by decide)) hx, rfl, ?_, ?_⟩
      · rw [hIfC, hSaCap, SvmState.readU64_writeU64_same]; exact u64_sub_toNat_noWrap hCapDebNoW
      · rw [← hSaLock]; exact hLpV.memEqOutside_readU64 (by decide)
          (fun x hx => mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.capital (by decide)) (fun h => hx (Or.inr h)))
          (fun _ hx hf' => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) hf'))
    · have hFdPos' : ¬ freeDeb > 0 := by rwa [← hIfC]
      have hFd0 : freeDeb.toNat = 0 :=
        Classical.byContradiction fun hne => hFdPos' (UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero hne))
      refine ⟨memEqOutside_refl _ _, rfl, ?_, hSaLock⟩
      rw [hSaCap, hFd0]; exact (Nat.sub_zero _).symm
  have hFw := bind_loadU64_ok hFw
  let legLock := s.readU64 (lp + LegOff.lockedMm)
  let lockDeb := if rem2 < legLock then rem2 else legLock
  let rem3 := rem2 - lockDeb
  have hLockB : lockDeb.toNat = min rem2.toNat legLock.toNat := u64_min_ite_toNat rem2 legLock
  have hRem3 : rem3.toNat = rem2.toNat - lockDeb.toNat := u64_sub_toNat_noWrap (by rw [hLockB]; exact Nat.min_le_left _ _)
  have hLockDebNoW : lockDeb.toNat ≤ legLock.toNat := by rw [hLockB]; exact Nat.min_le_right _ _
  have hIfL : (if rem2 < sb.readU64 (lp + LegOff.lockedMm) then rem2 else sb.readU64 (lp + LegOff.lockedMm)) = lockDeb := by
    rw [hSbLock]
  have hRem2Eq : rem1 - (if rem1 < sa.readU64 (fData + PflOff.capital) then rem1 else sa.readU64 (fData + PflOff.capital)) = rem2 := by
    rw [hIfC]
  have hRem3Eq : rem2 - (if rem2 < sb.readU64 (lp + LegOff.lockedMm) then rem2 else sb.readU64 (lp + LegOff.lockedMm)) = rem3 := by
    rw [hIfL]
  have hRem1Def : loss - (if loss < posPnl then loss else posPnl) = rem1 := rfl
  have ⟨sc, mc, spc, hScCap, hScLock, hPpEq, hSfEq, spTail, hS1Cap, hS1Lock, mTail⟩ : ∃ sc : SvmState,
      memEqOutside sc.mem sb.mem (fun x => inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x) ∧
      sc.stackSp = sb.stackSp ∧
      (sc.readU64 (fData + PflOff.capital)).toNat = freeCap.toNat - freeDeb.toNat ∧
      (sc.readU64 (lp + LegOff.lockedMm)).toNat = legLock.toNat - lockDeb.toNat ∧
      pp' = posPnl1 ∧ sf' = rem3 ∧ s1.stackSp = sc.stackSp ∧
      s1.readU64 (fData + PflOff.capital) = sc.readU64 (fData + PflOff.capital) ∧
      s1.readU64 (lp + LegOff.lockedMm) = sc.readU64 (lp + LegOff.lockedMm) ∧
      memEqOutside s1.mem sc.mem (fun x =>
        inSpan dData DexOff.size x ∨ inSpan (mData + MktOff.buffer) 8 x ∨
        inSpan (mData + MktOff.cumBadDebtPaid) 8 x ∨ inSpan (mData + MktOff.insFronted) 8 x ∨
        inSpan (mData + MktOff.insurance) 8 x ∨ inSpan (mData + MktOff.cumRepaid) 8 x ∨
        inSpan (mData + MktOff.realizedPool) 8 x) := by
    rw [hRem1Def, hRem2Eq, hIfL] at hFw
    rcases ite_sol_cases_iff hFw with ⟨_, hFw⟩ | ⟨hLdPos, hFw⟩
    · rw [bind_ok_iff] at hFw; rcases hFw with ⟨_, sa', hStL, hFw⟩; rw [storeU64_ok_iff] at hStL; subst sa'
      rw [bind_ok_iff] at hFw; rcases hFw with ⟨_, sc, hSubT, hTail⟩
      have ⟨mSub, spSub, _⟩ := subU64At_step hf (by decide) hSubT
      rw [hIfC] at hTail; dsimp only at hTail
      have hTailRes := settleFirewallLoss_tail dData mData fData lp posPnl1 freeDeb lockDeb rem3 pp' sf' ab sc s1
        hd hm hf hLpV hDisjHdrLp hDF hMF hDL hML hTail
      refine ⟨sc, fun x hx => by
          rw [mSub x (fun h => hx (Or.inr h)),
              mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lockedMm (by decide)) (fun h => hx (Or.inl h))],
        spSub, ?_, ?_, hTailRes⟩
      · rw [← hSbCap]
        exact congrArg UInt64.toNat (hf.memEqOutside_readU64 (off := PflOff.capital)
          (R := fun x => inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x) (by decide)
          (fun x hx => by rw [mSub x (fun h => hx (Or.inr (Or.inr h))), mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lockedMm (by decide)) (fun h => hx (Or.inr (Or.inl h)))])
          (fun x hx hr => hr.elim
            (fun hL => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hL) (hHdrV.inSpan_sub (by decide) hx))
            (fun hT => spanValid_field_disj hf (by decide) (by decide) (by decide) hx hT)))
      · have hRdL : sc.readU64 (lp + LegOff.lockedMm) = (sb.writeU64 (lp + LegOff.lockedMm) (sb.readU64 (lp + LegOff.lockedMm) - lockDeb)).readU64 (lp + LegOff.lockedMm) :=
          hLpV.memEqOutside_readU64 (R := fun x => inSpan (fData + PflOff.totalLockedMm) 8 x) (by decide)
            (fun x hx => mSub x (fun h => hx (Or.inr h)))
            fun x hx hT => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) hT)
        rw [hRdL, SvmState.readU64_writeU64_same, hSbLock]; exact u64_sub_toNat_noWrap hLockDebNoW
    · have hLd0 : lockDeb.toNat = 0 :=
        Classical.byContradiction fun hne => hLdPos (UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero hne))
      rw [hIfC] at hFw; dsimp only at hFw
      have hTailRes := settleFirewallLoss_tail dData mData fData lp posPnl1 freeDeb lockDeb rem3 pp' sf' ab sb s1
        hd hm hf hLpV hDisjHdrLp hDF hMF hDL hML hFw
      refine ⟨sb, memEqOutside_refl _ _, rfl, hSbCap, ?_, hTailRes⟩
      rw [hSbLock, hLd0]; exact (Nat.sub_zero _).symm
  refine ⟨by rw [spTail, spc, spb, spa], fun x hx => ?_, fun hLe => ?_⟩
  · have hMTx : memEqOutside s1.mem sc.mem (fun y =>
        inSpan dData DexOff.size y ∨ inSpan (mData + MktOff.totalPosPnl) 8 y ∨
        inSpan (mData + MktOff.buffer) 8 y ∨ inSpan (mData + MktOff.cumBadDebtPaid) 8 y ∨
        inSpan (mData + MktOff.insFronted) 8 y ∨ inSpan (mData + MktOff.insurance) 8 y ∨
        inSpan (mData + MktOff.cumRepaid) 8 y ∨ inSpan (mData + MktOff.realizedPool) 8 y ∨
        inSpan (fData + PflOff.capital) 8 y ∨ inSpan (fData + PflOff.totalLockedMm) 8 y ∨
        inSpan (lp + LegOff.lockedMm) 8 y) :=
      memEqOutside_weaken mTail fun _ h => by
        rcases h with h | h | h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    rw [hMTx x hx,
        mc x (fun h => hx (h.elim (fun hl => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hl))))))))))
          (fun ht => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht)))))))))))),
        mb x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))),
        ma x (fun h => hx (Or.inr (Or.inl h)))]
  · have hRem3Z : rem3.toNat = 0 := by
      dsimp only [freeCap, legLock] at *
      rw [hRem3, hLockB, hRem2, hFreeB, hRem1, hPnlB]; omega
    refine ⟨by rw [hSfEq]; exact UInt64.toNat_inj.mp hRem3Z, ?_⟩
    rw [hS1Cap, hScCap, hS1Lock, hScLock, hPpEq]
    dsimp only [freeCap, legLock] at *
    rw [hPosPnl1, hPnlB, hRem1, hFreeB, hRem2, hLockB] at *
    omega

private theorem settleAndRefreshLeg_health_lower_bound
    (dData mData fData slotIdx curSlot sf : UInt64) (ab : Bool) (s sSet : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < MAX_LEGS.toNat)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 56)
    (hSet : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot ab s = .ok sf sSet) :
    let lp := Program.legPtrAt fData slotIdx
    let side := s.readU8 (lp + LegOff.side)
    let rawB := s.readU64 (lp + LegOff.rawBasis)
    let entryK := s.readU64 (lp + LegOff.entryK)
    let kSide := s.readU64 (mData + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
    let adlSide := s.readU64 (mData + if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)
    let effQty := if side == SIDE_FLAT || rawB == 0 then 0 else floorMulDiv rawB.toNat adlSide.toNat ADL_ONE.toNat
    let mmReq := marginWithFloorActiveNat side rawB.toNat effQty
      (s.readU64 (mData + MktOff.markPrice)).toNat (s.readU64 (mData + MktOff.mmBps)).toNat (s.readU64 (mData + MktOff.minMm)).toNat
    let loss := if side ≠ SIDE_FLAT ∧ 0 < rawB.toNat ∧ kSide.toNat < entryK.toNat
      then mulDivCeilSatNat rawB.toNat (entryK.toNat - kSide.toNat) (POS_SCALE * K_SCALE).toNat else 0
    let preAvail := (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (lp + LegOff.lockedMm)).toNat + (s.readU64 (lp + LegOff.posPnl)).toNat
    let postAvail := (sSet.readU64 (fData + PflOff.capital)).toNat + (sSet.readU64 (lp + LegOff.lockedMm)).toNat + (sSet.readU64 (lp + LegOff.posPnl)).toNat
    (sSet.readU64 (lp + LegOff.cachedMm)).toNat = mmReq ∧
    (loss ≤ preAvail → sf = 0 ∧ preAvail - loss ≤ postAvail) := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_L := fun o hf' => (hLpV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hDL : spansDisjoint dData DexOff.size lp PflOff.legStride := by
    have hLp := legPtrAt_toNat hf hIdx; have : PflOff.legStride.toNat = 104 := rfl
    have : PflOff.size.toNat = 976 := rfl; have : MAX_LEGS.toNat = 8 := rfl
    unfold spansDisjoint at hDF ⊢; dsimp only [lp]; omega
  have hML : spansDisjoint mData MktOff.size lp PflOff.legStride := by
    have hLp := legPtrAt_toNat hf hIdx; have : PflOff.legStride.toNat = 104 := rfl
    have : PflOff.size.toNat = 976 := rfl; have : MAX_LEGS.toNat = 8 := rfl
    unfold spansDisjoint at hMF ⊢; dsimp only [lp]; omega
  unfold Program.settleAndRefreshLeg at hSet
  have hSet := bind_loadU8_ok hSet
  stepLoad64 hSet; stepLoad64 hSet
  let loss := if s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧ 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat ∧
        (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat < (s.readU64 (lp + LegOff.entryK)).toNat
      then mulDivCeilSatNat (s.readU64 (lp + LegOff.rawBasis)).toNat
        ((s.readU64 (lp + LegOff.entryK)).toNat - (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat)
        (POS_SCALE * K_SCALE).toNat else 0
  let preAvail := (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (lp + LegOff.lockedMm)).toNat + (s.readU64 (lp + LegOff.posPnl)).toNat
  have hTailSpec : ∀ (ppMid sf' : UInt64) (s1 : SvmState),
      StackStep s s1 8 →
      memEqOutside s1.mem s.mem (MemStackOr fun x =>
        inSpan dData DexOff.size x ∨ inSpan (mData + MktOff.totalPosPnl) 8 x ∨ inSpan (mData + MktOff.buffer) 8 x ∨
        inSpan (mData + MktOff.cumBadDebtPaid) 8 x ∨ inSpan (mData + MktOff.insFronted) 8 x ∨
        inSpan (mData + MktOff.insurance) 8 x ∨ inSpan (mData + MktOff.cumRepaid) 8 x ∨
        inSpan (mData + MktOff.realizedPool) 8 x ∨ inSpan (mData + MktOff.status) 1 x ∨
        inSpan (fData + PflOff.capital) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x ∨
        inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (lp + LegOff.entryK) 8 x) →
      (loss ≤ preAvail → sf' = 0 ∧
        preAvail - loss ≤ (s1.readU64 (fData + PflOff.capital)).toNat + (s1.readU64 (lp + LegOff.lockedMm)).toNat + ppMid.toNat) →
      (do let posPnl2 ← Program.realizeWinnerPnl dData mData fData ppMid
          storeU64 lp LegOff.posPnl posPnl2
          Program.syncLegMargins mData fData slotIdx curSlot
          return sf') s1 = .ok sf sSet →
      (sSet.readU64 (lp + LegOff.cachedMm)).toNat =
        marginWithFloorActiveNat (s.readU8 (lp + LegOff.side)) (s.readU64 (lp + LegOff.rawBasis)).toNat
          (if s.readU8 (lp + LegOff.side) == SIDE_FLAT || s.readU64 (lp + LegOff.rawBasis) == 0 then 0
           else floorMulDiv (s.readU64 (lp + LegOff.rawBasis)).toNat
             (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat ADL_ONE.toNat)
          (s.readU64 (mData + MktOff.markPrice)).toNat (s.readU64 (mData + MktOff.mmBps)).toNat (s.readU64 (mData + MktOff.minMm)).toNat ∧
      (loss ≤ preAvail → sf = 0 ∧
        preAvail - loss ≤ (sSet.readU64 (fData + PflOff.capital)).toNat + (sSet.readU64 (lp + LegOff.lockedMm)).toNat + (sSet.readU64 (lp + LegOff.posPnl)).toNat) := by
    intro ppMid sf' s1 hSt1 hM1 hAv1 hTail
    have hSp1 : StackRoom s1 48 := hSt1.room_after (need := 48) hSp
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨posPnl2, s2, hReal, hTail⟩
    stepStore64 hTail
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s4, hSync, hRet⟩
    rw [pure_ok_iff] at hRet; rcases hRet with ⟨rfl, rfl⟩
    have hRealK := kernel_realizeWinnerPnl_spec dData mData fData ppMid posPnl2 s1 s2 hd hm hf hDM hDF hMF (hSp1.mono (by omega)) hReal
    have ⟨hCap12, _, hPayEq, _⟩ := realizeWinnerPnl_exact_eq dData mData fData ppMid posPnl2 s1 s2 hd hm hf hDM hDF hMF (hSp1.mono (by omega)) hReal
    have hM2 := hRealK.1
    have hSt2 := hRealK.2.1
    have hLock21 : s2.readU64 (lp + LegOff.lockedMm) = s1.readU64 (lp + LegOff.lockedMm) :=
      hLpV.memEqOutside_readU64 (by decide) hM2 fun _ hx hr => by
        rcases hr with h | h | h | h | h | h | h | h | h
        · exact spanValid_disj_other_acct hLpV hd (by decide) (by decide) (spansDisjoint_symm hDL) hx h
        · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hML) hx h
        · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hML) hx h
        · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hML) hx h
        · exact spanValid_disj_other_acct hLpV hd (by decide) (by decide) (spansDisjoint_symm hDL) hx h
        · exact spanValid_disj_other_acct hLpV hd (by decide) (by decide) (spansDisjoint_symm hDL) hx h
        · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hML) hx h
        · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hML) hx h
        · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h)
    have hS3Cap : (s2.writeU64 (lp + LegOff.posPnl) posPnl2).readU64 (fData + PflOff.capital) = s2.readU64 (fData + PflOff.capital) :=
      readU64_eq_of_memEqRange (hNW_F PflOff.capital (by decide)) fun x hx =>
        mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.posPnl (by decide)) fun hl =>
          not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hl)
            (hHdrV.inSpan_sub (by decide) hx)
    have hS3Lock : (s2.writeU64 (lp + LegOff.posPnl) posPnl2).readU64 (lp + LegOff.lockedMm) = s2.readU64 (lp + LegOff.lockedMm) :=
      readU64_eq_of_memEqRange (hNW_L LegOff.lockedMm (by decide)) fun x hx =>
        mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.posPnl (by decide))
          (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)
    have hS3Pp : (s2.writeU64 (lp + LegOff.posPnl) posPnl2).readU64 (lp + LegOff.posPnl) = posPnl2 :=
      SvmState.readU64_writeU64_same _ _ _
    have hSp3 : StackRoom (s2.writeU64 (lp + LegOff.posPnl) posPnl2) 40 := hSt2.room_after (need := 40) hSp1
    have ⟨hMmSync, hCapLockSync, _, hPpSync⟩ := syncLegMargins_exact_mm_and_cap_lock mData fData slotIdx curSlot _ sSet hm hf hIdx hMF hSp3 hSync
    have hS1NotLp : ∀ x, inSpan (lp + LegOff.side) 1 x ∨ inSpan (lp + LegOff.rawBasis) 8 x →
        ¬ (inSpan dData DexOff.size x ∨
          inSpan (mData + MktOff.totalPosPnl) 8 x ∨ inSpan (mData + MktOff.buffer) 8 x ∨ inSpan (mData + MktOff.cumBadDebtPaid) 8 x ∨
          inSpan (mData + MktOff.insFronted) 8 x ∨ inSpan (mData + MktOff.insurance) 8 x ∨ inSpan (mData + MktOff.cumRepaid) 8 x ∨
          inSpan (mData + MktOff.realizedPool) 8 x ∨ inSpan (mData + MktOff.status) 1 x ∨
          inSpan (fData + PflOff.capital) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x ∨
          inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (lp + LegOff.entryK) 8 x) := by
      intro x hIn hr
      have hLpX : inSpan lp PflOff.legStride x := hIn.elim (hLpV.inSpan_sub (by decide)) (hLpV.inSpan_sub (by decide))
      rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact not_inSpan_of_spansDisjoint hDL hLpX h
      · exact not_inSpan_of_spansDisjoint hML hLpX (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hML hLpX (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hML hLpX (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hML hLpX (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hML hLpX (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hML hLpX (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hML hLpX (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hML hLpX (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjHdrLp hLpX (hHdrV.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjHdrLp hLpX (hHdrV.inSpan_sub (by decide) h)
      · exact hIn.elim (fun hs => spanValid_field_disj hLpV (by decide) (by decide) (by decide) hs h)
          (fun hr' => spanValid_field_disj hLpV (by decide) (by decide) (by decide) hr' h)
      · exact hIn.elim (fun hs => spanValid_field_disj hLpV (by decide) (by decide) (by decide) hs h)
          (fun hr' => spanValid_field_disj hLpV (by decide) (by decide) (by decide) hr' h)
    have hS3Side : (s2.writeU64 (lp + LegOff.posPnl) posPnl2).readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) := by
      unfold SvmState.readU8
      have hSideNW := (hLpV.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).1
      have hInS : inSpan (lp + LegOff.side) 1 (lp + LegOff.side) := ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
      have hStAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      rw [mem_writeU64_outside_span _ _ _ _ (hNW_L LegOff.posPnl (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hInS),
          hM2 _ (fun hr => hr.elim (fun hSt => by rw [hSideNW] at hSt; have := hLpV.1; omega) fun hr => by
            rcases hr with h | h | h | h | h | h | h | h | h
            · exact not_inSpan_of_spansDisjoint hDL (hLpV.inSpan_sub (by decide) hInS) (hd.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hML (hLpV.inSpan_sub (by decide) hInS) (hm.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hML (hLpV.inSpan_sub (by decide) hInS) (hm.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hML (hLpV.inSpan_sub (by decide) hInS) (hm.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hDL (hLpV.inSpan_sub (by decide) hInS) (hd.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hDL (hLpV.inSpan_sub (by decide) hInS) (hd.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hML (hLpV.inSpan_sub (by decide) hInS) (hm.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hML (hLpV.inSpan_sub (by decide) hInS) (hm.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hInS) (hHdrV.inSpan_sub (by decide) h)),
          hM1 _ (fun hr => hr.elim (fun hSt => by rw [hSideNW] at hSt; have := hLpV.1; omega) (hS1NotLp _ (Or.inl hInS)))]
    have hS3Raw : (s2.writeU64 (lp + LegOff.posPnl) posPnl2).readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) := by
      rw [readU64_eq_of_memEqRange (hNW_L LegOff.rawBasis (by decide)) fun x hx =>
            mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.posPnl (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx),
          hLpV.memEqOutside_readU64 (by decide) hM2 fun _ hx hr => by
            rcases hr with h | h | h | h | h | h | h | h | h
            · exact spanValid_disj_other_acct hLpV hd (by decide) (by decide) (spansDisjoint_symm hDL) hx h
            · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hML) hx h
            · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hML) hx h
            · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hML) hx h
            · exact spanValid_disj_other_acct hLpV hd (by decide) (by decide) (spansDisjoint_symm hDL) hx h
            · exact spanValid_disj_other_acct hLpV hd (by decide) (by decide) (spansDisjoint_symm hDL) hx h
            · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hML) hx h
            · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hML) hx h
            · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h),
          hLpV.memEqOutside_readU64 (by decide) hM1 fun _ hx hr => hS1NotLp _ (Or.inr hx) hr]
    have hS3Mkt : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
        ({ off := o, size := 8 } : FieldSpan).disjoint ⟨MktOff.totalPosPnl, 8⟩ = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint ⟨MktOff.buffer, 8⟩ = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint ⟨MktOff.cumBadDebtPaid, 8⟩ = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint ⟨MktOff.insFronted, 8⟩ = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint ⟨MktOff.insurance, 8⟩ = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint ⟨MktOff.cumRepaid, 8⟩ = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint ⟨MktOff.realizedPool, 8⟩ = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint ⟨MktOff.cumFronted, 8⟩ = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint ⟨MktOff.status, 1⟩ = true →
        (s2.writeU64 (lp + LegOff.posPnl) posPnl2).readU64 (mData + o) = s.readU64 (mData + o) := fun o ho d1 d2 d3 d4 d5 d6 d7 d8 d9 => by
      rw [readU64_eq_of_memEqRange (hm.off_noWrap ho (by decide)).2.1 fun x hx =>
            mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.posPnl (by decide)) fun hl =>
              not_inSpan_of_spansDisjoint hML (hLpV.inSpan_sub (by decide) hl) (hm.inSpan_sub ho hx),
          hm.memEqOutside_readU64 ho hM2 fun _ hx hr => by
            rcases hr with h | h | h | h | h | h | h | h | h
            · exact spanValid_disj_other_acct hm hd ho (by decide) (spansDisjoint_symm hDM) hx h
            · exact spanValid_field_disj hm ho (by decide) d5 hx h
            · exact spanValid_field_disj hm ho (by decide) d4 hx h
            · exact spanValid_field_disj hm ho (by decide) d8 hx h
            · exact spanValid_disj_other_acct hm hd ho (by decide) (spansDisjoint_symm hDM) hx h
            · exact spanValid_disj_other_acct hm hd ho (by decide) (spansDisjoint_symm hDM) hx h
            · exact spanValid_field_disj hm ho (by decide) d7 hx h
            · exact spanValid_field_disj hm ho (by decide) d1 hx h
            · exact spanValid_disj_other_acct hm hf ho (by decide) hMF hx h,
          hm.memEqOutside_readU64 ho hM1 fun _ hx hr => by
            rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h
            · exact not_inSpan_of_spansDisjoint hDM (hm.inSpan_sub ho hx) h
            · exact spanValid_field_disj hm ho (by decide) d1 hx h
            · exact spanValid_field_disj hm ho (by decide) d2 hx h
            · exact spanValid_field_disj hm ho (by decide) d3 hx h
            · exact spanValid_field_disj hm ho (by decide) d4 hx h
            · exact spanValid_field_disj hm ho (by decide) d5 hx h
            · exact spanValid_field_disj hm ho (by decide) d6 hx h
            · exact spanValid_field_disj hm ho (by decide) d7 hx h
            · exact spanValid_field_disj hm ho (by decide) d9 hx h
            · exact spanValid_disj_other_acct hm hf ho (by decide) hMF hx h
            · exact spanValid_disj_other_acct hm hf ho (by decide) hMF hx h
            · exact not_inSpan_of_spansDisjoint hML (hLpV.inSpan_sub (by decide) h) (hm.inSpan_sub ho hx)
            · exact not_inSpan_of_spansDisjoint hML (hLpV.inSpan_sub (by decide) h) (hm.inSpan_sub ho hx)]
    have hS3Adl : (s2.writeU64 (lp + LegOff.posPnl) posPnl2).readU64
          (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort) =
        s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort) := by
      split <;> exact hS3Mkt _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨?_, fun hLe => ?_⟩
    · dsimp only [lp] at hMmSync hS3Side hS3Raw ⊢
      rw [hMmSync, hS3Side, hS3Raw, hS3Adl,
          hS3Mkt MktOff.markPrice (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hS3Mkt MktOff.mmBps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hS3Mkt MktOff.minMm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    · rcases hAv1 hLe with ⟨hSf0, hAv1'⟩
      refine ⟨hSf0, ?_⟩
      rw [hCapLockSync, hPpSync, hS3Cap, hS3Lock, hS3Pp, hLock21]
      omega
  by_cases hAct : (s.readU8 (lp + LegOff.side) != SIDE_FLAT && decide (s.readU64 (lp + LegOff.rawBasis) > 0)) = true
  · dsimp only [lp] at hAct
    simp only [hAct, ↓reduceIte] at hSet
    stepLoad64 hSet; stepLoad64 hSet
    by_cases hWin : s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort) > s.readU64 (lp + LegOff.entryK)
    · dsimp only [lp] at hWin
      simp only [hWin, ↓reduceIte] at hSet
      rw [bind_ok_iff] at hSet; rcases hSet with ⟨rg, sa, hRg, hSet⟩
      have hAccA : AccMemUnchanged s sa := by
        unfold Program.mulDiv64Sat at hRg
        rcases ite_sol_cases hRg with hSat | hNo
        · rw [pure_ok_iff] at hSat; rw [hSat.2]; exact AccMemUnchanged.refl _
        · exact (MathSpecs.mulDiv64_full_spec _ _ _ _ _ _ (hSp.mono (by omega)) hNo).2.2.2.2.2.1
      have hStA : StackStep s sa 8 := by
        unfold Program.mulDiv64Sat at hRg
        rcases ite_sol_cases hRg with hSat | hNo
        · rw [pure_ok_iff] at hSat; rw [hSat.2]; exact StackStep.refl _ _
        · exact (MathSpecs.mulDiv64_full_spec _ _ _ _ _ _ (hSp.mono (by omega)) hNo).2.2.2.2.1
      rw [bind_ok_iff] at hSet; rcases hSet with ⟨pp1, sb, hCr, hSet⟩
      unfold Program.creditSatGain at hCr; stepLoad64 hCr; rw [bind_ok_iff] at hCr; rcases hCr with ⟨_, sc, hWm, hRet⟩
      rw [storeU64_ok_iff] at hWm; rw [pure_ok_iff] at hRet; rcases hRet with ⟨hPp1Eq, hSbEq⟩
      rw [bind_ok_iff] at hSet; rcases hSet with ⟨_, s1, hW1, hSet⟩; rw [storeU64_ok_iff] at hW1
      have hF1 : memEqOutside s1.mem s.mem (MemStackOr fun x =>
          inSpan (mData + MktOff.totalPosPnl) 8 x ∨ inSpan (lp + LegOff.entryK) 8 x) := fun x hx => by
        rw [hW1, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.entryK (by decide)) (fun h => hx (Or.inr (Or.inr h))),
            hSbEq, hWm, mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (off := MktOff.totalPosPnl) (w := 8) (by decide) (by decide)).2.1
              (fun h => hx (Or.inr (Or.inl h))),
            hAccA x (fun h => hx (Or.inl h))]
      have hNotK : ¬ (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat < (s.readU64 (lp + LegOff.entryK)).toNat := by
        dsimp only [lp]
        have := UInt64.lt_iff_toNat_lt.mp hWin; omega
      have hLoss0 : loss = 0 := by
        dsimp only [loss]
        by_cases hL : s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧ 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat ∧
            (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat < (s.readU64 (lp + LegOff.entryK)).toNat
        · exact absurd hL.2.2 hNotK
        · simp only [hL, ↓reduceIte]
      have hCap1 : s1.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) :=
        hf.memEqOutside_readU64 (by decide) hF1 fun _ hx hr => hr.elim
          (fun hm' => spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx hm')
          (fun hl => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hl) (hHdrV.inSpan_sub (by decide) hx))
      have hLock1 : s1.readU64 (lp + LegOff.lockedMm) = s.readU64 (lp + LegOff.lockedMm) :=
        hLpV.memEqOutside_readU64 (by decide) hF1 fun _ hx hr => hr.elim
          (fun hm' => spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hML) hx hm')
          (fun hl => spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx hl)
      have hSatGe : (s.readU64 (lp + LegOff.posPnl)).toNat ≤ pp1.toNat := by
        rw [hPp1Eq]; dsimp only [lp]
        have hMaxN : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
        have hPnlLe : (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl)).toNat ≤ (0xFFFFFFFFFFFFFFFF : UInt64).toNat := by
          have := (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl)).toNat_lt; omega
        have hSatLe : (Program.satAddGain rg (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl)) (sa.readU64 (mData + MktOff.totalPosPnl))).toNat ≤
            (0xFFFFFFFFFFFFFFFF : UInt64).toNat - (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl)).toNat := by
          unfold Program.satAddGain
          rw [u64_min_ite_toNat, u64_min_ite_toNat, u64_sub_toNat_noWrap hPnlLe]
          exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
        rw [u64_add_toNat_noWrap (by omega)]; omega
      have hF1Weak : memEqOutside s1.mem s.mem (MemStackOr fun x =>
          inSpan dData DexOff.size x ∨ inSpan (mData + MktOff.totalPosPnl) 8 x ∨ inSpan (mData + MktOff.buffer) 8 x ∨
          inSpan (mData + MktOff.cumBadDebtPaid) 8 x ∨ inSpan (mData + MktOff.insFronted) 8 x ∨
          inSpan (mData + MktOff.insurance) 8 x ∨ inSpan (mData + MktOff.cumRepaid) 8 x ∨
          inSpan (mData + MktOff.realizedPool) 8 x ∨ inSpan (mData + MktOff.status) 1 x ∨
          inSpan (fData + PflOff.capital) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x ∨
          inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (lp + LegOff.entryK) 8 x) :=
        memEqOutside_weaken hF1 fun _ h => by
          rcases h with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))))
      have hStS1 : StackStep s s1 8 := by
        refine ⟨Nat.le_trans hStA.1 ?_, ?_⟩
        · rw [hW1, writeU64_stackSp, hSbEq, hWm, writeU64_stackSp]; exact Nat.le_refl _
        · rw [hW1, writeU64_stackSp, hSbEq, hWm, writeU64_stackSp]; exact hStA.2
      refine hTailSpec pp1 0 s1 hStS1 hF1Weak (fun _ => ⟨rfl, ?_⟩) (by dsimp only [lp] at hSet ⊢; exact hSet)
      dsimp only [preAvail]; rw [hLoss0, hCap1, hLock1, Nat.sub_zero]
      exact Nat.add_le_add_left hSatGe ((s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (lp + LegOff.lockedMm)).toNat)
    · dsimp only [lp] at hWin
      simp only [hWin, ↓reduceIte] at hSet
      by_cases hLoss : s.readU64 (lp + LegOff.entryK) > s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)
      · dsimp only [lp] at hLoss
        simp only [hLoss, ↓reduceIte] at hSet
        rw [bind_ok_iff] at hSet; rcases hSet with ⟨lossU, sa, hMulC, hSet⟩
        have ⟨hLossNat, hAccA, hStA⟩ := mulDiv64CeilSat_spec _ _ (POS_SCALE * K_SCALE) lossU s sa (hSp.mono (by omega)) (by decide) hMulC
        rw [bind_ok_iff] at hSet; rcases hSet with ⟨⟨pp1, sf1⟩, sb, hFw, hSet⟩
        have hSaCap : sa.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) :=
          hf.memEqOutside_readU64 (R := fun _ => False) (by decide) (memEqOutside_weaken hAccA fun _ h => Or.inl h) (fun _ _ h => h)
        have hSaLock : sa.readU64 (lp + LegOff.lockedMm) = s.readU64 (lp + LegOff.lockedMm) :=
          hLpV.memEqOutside_readU64 (R := fun _ => False) (by decide) (memEqOutside_weaken hAccA fun _ h => Or.inl h) (fun _ _ h => h)
        have ⟨spFw, mFw, hFwEx⟩ := settleFirewallLoss_exact dData mData fData lp (s.readU64 (lp + LegOff.posPnl)) lossU pp1 sf1 ab sa sb hd hm hf hLpV hDisjHdrLp hDF hMF hDL hML hFw
        rw [hSaCap, hSaLock] at hFwEx
        have hSaKS : sa.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort) =
            s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort) := by
          refine hm.memEqOutside_readU64 (R := fun _ => False) ?_ (memEqOutside_weaken hAccA fun _ h => Or.inl h) (fun _ _ h => h)
          split <;> decide
        have ⟨sc, mSc, spSc, hScCap, hScLock, hSetTail⟩ : ∃ sc : SvmState,
            memEqOutside sc.mem sb.mem (inSpan (mData + MktOff.status) 1) ∧ sc.stackSp = sb.stackSp ∧
            sc.readU64 (fData + PflOff.capital) = sb.readU64 (fData + PflOff.capital) ∧
            sc.readU64 (lp + LegOff.lockedMm) = sb.readU64 (lp + LegOff.lockedMm) ∧
            (do
              storeU64 (Program.legPtrAt fData slotIdx) LegOff.entryK (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort))
              let __x ← Program.realizeWinnerPnl dData mData fData pp1
              storeU64 (Program.legPtrAt fData slotIdx) LegOff.posPnl __x
              Program.syncLegMargins mData fData slotIdx curSlot
              pure sf1) sc = .ok sf sSet := by
          dsimp only [lp] at hSet ⊢
          by_cases hSfPos : sf1 > 0
          · simp only [hSfPos, ↓reduceIte] at hSet
            have hSet := bind_loadU8_ok hSet
            have hSet := bind_loadU64_ok hSet
            by_cases hFlip : (sb.readU8 (mData + MktOff.status) == STATUS_ACTIVE && sb.readU64 (mData + MktOff.buffer) == 0) = true
            · simp only [hFlip, ↓reduceIte] at hSet
              rw [bind_ok_iff] at hSet; rcases hSet with ⟨_, sc, hWst, hSet⟩; rw [storeU8_ok_iff] at hWst; subst sc
              refine ⟨sb.writeU8 (mData + MktOff.status) STATUS_WINDDOWN, fun x hx => mem_writeU8_outside _ _ x _ hx, rfl, ?_, ?_, hSet⟩
              · exact hf.memEqOutside_readU64 (by decide)
                  (memEqOutside_weaken (fun x hx => mem_writeU8_outside _ _ x _ hx) fun _ h => Or.inr h)
                  fun _ hx hm' => spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx hm'
              · exact hLpV.memEqOutside_readU64 (by decide)
                  (memEqOutside_weaken (fun x hx => mem_writeU8_outside _ _ x _ hx) fun _ h => Or.inr h)
                  fun _ hx hm' => spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hML) hx hm'
            · simp only [hFlip, Bool.false_eq_true, ↓reduceIte] at hSet
              exact ⟨sb, memEqOutside_refl _ _, rfl, rfl, rfl, hSet⟩
          · simp only [hSfPos, ↓reduceIte] at hSet
            exact ⟨sb, memEqOutside_refl _ _, rfl, rfl, rfl, hSet⟩
        stepStore64 hSetTail
        let s1 := sc.writeU64 (lp + LegOff.entryK) (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort))
        have hCap1 : s1.readU64 (fData + PflOff.capital) = sc.readU64 (fData + PflOff.capital) :=
          hf.memEqOutside_readU64 (by decide)
            (memEqOutside_weaken (fun x hx => mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.entryK (by decide)) hx) fun _ h => Or.inr h)
            fun _ hx hl => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hl) (hHdrV.inSpan_sub (by decide) hx)
        have hLock1 : s1.readU64 (lp + LegOff.lockedMm) = sc.readU64 (lp + LegOff.lockedMm) :=
          hLpV.memEqOutside_readU64 (by decide)
            (memEqOutside_weaken (fun x hx => mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.entryK (by decide)) hx) fun _ h => Or.inr h)
            fun _ hx hl => spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx hl
        have hActT : s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧ 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat := by
          simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hAct
          exact ⟨hAct.1, UInt64.lt_iff_toNat_lt.mp hAct.2⟩
        have hLossLt : (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat <
            (s.readU64 (lp + LegOff.entryK)).toNat := UInt64.lt_iff_toNat_lt.mp hLoss
        have hLossEq : lossU.toNat = loss := by
          dsimp only [loss]
          have hCond : s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧ 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat ∧
              (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat <
                (s.readU64 (lp + LegOff.entryK)).toNat := ⟨hActT.1, hActT.2, hLossLt⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hCond), hLossNat]
          dsimp only [lp] at hLossLt ⊢
          rw [u64_sub_toNat_noWrap (by omega)]
        exact hTailSpec pp1 sf1 s1
          ⟨Nat.le_trans hStA.1 (by rw [writeU64_stackSp, spSc, spFw]; exact Nat.le_refl _),
           by rw [writeU64_stackSp, spSc, spFw]; exact hStA.2⟩
          (fun x hx => by
            rw [mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.entryK (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))))))),
                mSc x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))),
                mFw x (fun h => hx (Or.inr (by
                  rcases h with h | h | h | h | h | h | h | h | h | h | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr (Or.inl h))
                  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))),
                hAccA x (fun h => hx (Or.inl h))])
          (fun hLe => by
            rcases hFwEx (by rw [hLossEq]; exact hLe) with ⟨hSf0, hAvEq⟩
            rw [hCap1, hScCap, hLock1, hScLock]; exact ⟨hSf0, by rw [← hLossEq]; omega⟩) hSetTail
      · dsimp only [lp] at hLoss
        simp only [hLoss, ↓reduceIte] at hSet
        stepStore64 hSet
        let s1 := s.writeU64 (lp + LegOff.entryK) (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort))
        have hNotLt : ¬ (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat < (s.readU64 (lp + LegOff.entryK)).toNat := by
          intro hlt; exact hLoss (UInt64.lt_iff_toNat_lt.mpr hlt)
        have hLoss0 : loss = 0 := by
          dsimp only [loss]
          by_cases h : (s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧ 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat ∧
              (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat < (s.readU64 (lp + LegOff.entryK)).toNat)
          · exact absurd h.2.2 hNotLt
          · simp only [h, ↓reduceIte]
        have hCap1 : s1.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) :=
          hf.memEqOutside_readU64 (by decide)
            (memEqOutside_weaken (fun x hx => mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.entryK (by decide)) hx) fun _ h => Or.inr h)
            fun _ hx hl => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hl) (hHdrV.inSpan_sub (by decide) hx)
        have hLock1 : s1.readU64 (lp + LegOff.lockedMm) = s.readU64 (lp + LegOff.lockedMm) :=
          hLpV.memEqOutside_readU64 (by decide)
            (memEqOutside_weaken (fun x hx => mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.entryK (by decide)) hx) fun _ h => Or.inr h)
            fun _ hx hl => spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx hl
        exact hTailSpec (s.readU64 (lp + LegOff.posPnl)) 0 s1 (StackStep.refl _ _)
          (fun x hx => mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.entryK (by decide))
            (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))))))))
          (fun _ => ⟨rfl, by rw [hLoss0, hCap1, hLock1]; omega⟩) hSet
  · dsimp only [lp] at hAct
    simp only [hAct, Bool.false_eq_true, ↓reduceIte] at hSet
    have hNotAct : ¬ (s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧ 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat) := fun ⟨hs, hr⟩ => by
      have hT : (s.readU8 (lp + LegOff.side) != SIDE_FLAT && decide (s.readU64 (lp + LegOff.rawBasis) > 0)) = true := by
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]; exact ⟨hs, UInt64.lt_iff_toNat_lt.mpr hr⟩
      dsimp only [lp] at hT; exact hAct hT
    have hLoss0 : loss = 0 := by
      dsimp only [loss]
      by_cases h : (s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧ 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat ∧
          (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat < (s.readU64 (lp + LegOff.entryK)).toNat)
      · exact absurd ⟨h.1, h.2.1⟩ hNotAct
      · simp only [h, ↓reduceIte]
    exact hTailSpec (s.readU64 (lp + LegOff.posPnl)) 0 s (StackStep.refl _ _) (memEqOutside_refl _ _)
      (fun _ => ⟨rfl, by rw [hLoss0]; omega⟩) hSet



/-! ### Op 12 (`handleLiquidate`) Rules 2 & 3 — Non-Vacuous Trigger, Contrapositive & Cut 9b Flat Fee -/


private theorem mulDiv64Ceil_meta (a b d ret : UInt64) (s s' : SvmState)
    (h : Math.mulDiv64Ceil a b d s = .ok ret s') : SvmMetaEq s s' :=
  SvmMetaPres.mdc a b d s ret s' h

private theorem computeMarginWithFloor_meta (effQty markPrice bps floor ret : UInt64) (s s' : SvmState)
    (h : Program.computeMarginWithFloor effQty markPrice bps floor s = .ok ret s') : SvmMetaEq s s' :=
  computeMarginWithFloor_pres effQty markPrice bps floor s ret s' h

private theorem cpi_ptr_add_A {b : UInt64} (c : UInt64) (n : Nat) (h : b.toNat + n < 2 ^ 64) (hc : c.toNat = n) :
    (b + c).toNat = b.toNat + n := by
  rw [u64_add_toNat_noWrap (by rw [hc]; exact h), hc]

private theorem defaultCpiHandler_splTransferChecked_bal_A
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv) (hLen : inv.dataLen ≥ 10) (hOp : mem inv.dataPtr = 12)
    (hInfos : inv.infos = src :: mint :: dst :: auth :: rest)
    (hNotSelf : memEq32 mem src.keyPtr dst.keyPtr = false)
    (hSrcDNW : (src.dataPtr + 64).toNat + 65 ≤ 2 ^ 64) (hDstDNW : (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (hSrcLNW : src.lamportsPtr.toNat + 8 ≤ 2 ^ 64) (hDstLNW : dst.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (hDisjSD : spansDisjoint (src.dataPtr + 64) 65 (dst.dataPtr + 64) 8)
    (hDisjSL_SD : spansDisjoint src.lamportsPtr 8 (src.dataPtr + 64) 8)
    (hDisjSL_DD : spansDisjoint src.lamportsPtr 8 (dst.dataPtr + 64) 8)
    (hDisjDL_SD : spansDisjoint dst.lamportsPtr 8 (src.dataPtr + 64) 8)
    (hDisjDL_DD : spansDisjoint dst.lamportsPtr 8 (dst.dataPtr + 64) 8)
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    let amt := memReadU64 mem (inv.dataPtr + 1)
    cpiCalleeIsWritable mem inv 0 src = true ∧ cpiCalleeIsWritable mem inv 2 dst = true ∧
    memEq32 mem src.ownerPtr inv.progKeyPtr = true ∧ memEq32 mem dst.ownerPtr inv.progKeyPtr = true ∧
    src.dataLen = 165 ∧ dst.dataLen = 165 ∧
    amt.toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat ∧
    (memReadU64 mem (dst.dataPtr + 64)).toNat + amt.toNat < 2 ^ 64 ∧
    memReadU64 mem' (src.dataPtr + 64) = memReadU64 mem (src.dataPtr + 64) - amt ∧
    memReadU64 mem' (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) + amt ∧
    (∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 65 x → ¬ inSpan (dst.dataPtr + 64) 8 x →
      ¬ inSpan src.lamportsPtr 8 x → ¬ inSpan dst.lamportsPtr 8 x → mem' x = mem x) := by
  have hBase := defaultCpiHandler_splTransferChecked_ok mem mem' inv src mint dst auth rest hProg hLen hOp hInfos hOk
  have hGen := defaultCpiHandler_splTransferChecked_general_frame mem mem' inv src mint dst auth rest hProg hLen hOp hInfos hOk hSrcDNW hDstDNW hSrcLNW hDstLNW
  rcases hBase with ⟨hW0, hW2, _, hSrcOwn, _, hDstOwn, hSrcSz, hDstSz, _, _, _, _, _, _, _, hAmtLe, _, hNonNatSpec⟩
  rcases hGen with ⟨_, _, hGenFrame⟩
  have hNatSpec :
      (memReadU64 mem (dst.dataPtr + 64)).toNat + (memReadU64 mem (inv.dataPtr + 1)).toNat < 2 ^ 64 ∧
      memReadU64 mem' (src.dataPtr + 64) = memReadU64 mem (src.dataPtr + 64) - memReadU64 mem (inv.dataPtr + 1) ∧
      memReadU64 mem' (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) + memReadU64 mem (inv.dataPtr + 1) := by
    by_cases hNN : memReadU32 mem (src.dataPtr + 109) = 0
    · rcases hNonNatSpec hNotSelf hNN hDisjSD hSrcDNW hDstDNW with ⟨hOv, hS', hD', _⟩
      exact ⟨hOv, hS', hD'⟩
    · have hNatT : (memReadU32 mem (src.dataPtr + 109) != 0) = true := bne_iff_ne.mpr hNN
      rcases hProg with ⟨hw0, hw1, hw2, hw3⟩
      have hNotSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
          memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false := by rw [hw0, hw1, hw2, hw3]; decide
      have hIsTok : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 && memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
          memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c && memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by rw [hw0, hw1, hw2, hw3]; decide
      have hLen1 : ¬ (inv.dataLen < 1) := fun hlt => by have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; have : (1 : UInt64).toNat = 1 := rfl; have : (10 : UInt64).toNat = 10 := rfl; omega
      have hLen10 : ¬ (inv.dataLen < 10) := fun hlt => by have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; omega
      unfold defaultCpiHandler at hOk
      simp only [hNotSys, hIsTok, hLen1, hLen10, hOp, hInfos, Bool.false_eq_true, ↓reduceIte,
        show ((12 : UInt8) == 3) = false by decide, show ((12 : UInt8) == 12) = true by decide] at hOk
      by_cases hMintBad : (!memEq32 mem mint.ownerPtr inv.progKeyPtr || !(mint.dataLen == 82) ||
          mem (mint.dataPtr + 45) != 1 || mem (mint.dataPtr + 44) != mem (inv.dataPtr + 9) ||
          !memEq32 mem src.dataPtr mint.keyPtr) = true
      · simp only [hMintBad, ↓reduceIte] at hOk; cases hOk
      simp only [hMintBad, Bool.false_eq_true, ↓reduceIte] at hOk
      by_cases hVABad : (!(cpiCalleeIsWritable mem inv 0 src && cpiCalleeIsWritable mem inv 2 dst &&
          cpiCalleeIsSigner mem inv 3 auth && memEq32 mem src.ownerPtr inv.progKeyPtr &&
          memEq32 mem dst.ownerPtr inv.progKeyPtr && (src.dataLen == 165) && (dst.dataLen == 165) &&
          (mem (src.dataPtr + 108) == 1) && (mem (dst.dataPtr + 108) == 1) &&
          memEq32 mem src.dataPtr dst.dataPtr)) = true
      · simp only [hVABad, ↓reduceIte] at hOk; cases hOk
      simp only [hVABad, Bool.false_eq_true, ↓reduceIte] at hOk
      by_cases hNatMis : ((memReadU32 mem (src.dataPtr + 109) != 0) != (memReadU32 mem (dst.dataPtr + 109) != 0)) = true
      · simp only [hNatMis, ↓reduceIte] at hOk; cases hOk
      simp only [hNatMis, Bool.false_eq_true, ↓reduceIte] at hOk
      by_cases hNoAuth : (!memEq32 mem (src.dataPtr + 32) auth.keyPtr &&
          !(!memEq32 mem (src.dataPtr + 32) auth.keyPtr && memReadU32 mem (src.dataPtr + 72) == 1 &&
            memEq32 mem (src.dataPtr + 76) auth.keyPtr && decide (memReadU64 mem (src.dataPtr + 121) ≥ memReadU64 mem (inv.dataPtr + 1)))) = true
      · simp only [hNoAuth, ↓reduceIte] at hOk; cases hOk
      simp only [hNoAuth, Bool.false_eq_true, ↓reduceIte] at hOk
      by_cases hLowBal : memReadU64 mem (src.dataPtr + 64) < memReadU64 mem (inv.dataPtr + 1)
      · simp only [hLowBal, ↓reduceIte] at hOk; cases hOk
      simp only [hLowBal, hNotSelf, Bool.false_eq_true, ↓reduceIte] at hOk
      let amt := memReadU64 mem (inv.dataPtr + 1)
      let isDel := !memEq32 mem (src.dataPtr + 32) auth.keyPtr && (memReadU32 mem (src.dataPtr + 72) == 1) &&
        memEq32 mem (src.dataPtr + 76) auth.keyPtr && decide (memReadU64 mem (src.dataPtr + 121) ≥ amt)
      let m0 := if isDel then
          let newDel := memReadU64 mem (src.dataPtr + 121) - amt
          let md := memWriteU64 mem (src.dataPtr + 121) newDel
          if newDel == 0 then memZeroBytes md (src.dataPtr + 72) 36 else md
        else mem
      let m1 := memWriteU64 m0 (src.dataPtr + 64) (memReadU64 mem (src.dataPtr + 64) - amt)
      let dstAmt := memReadU64 m1 (dst.dataPtr + 64)
      let m2 := memWriteU64 m1 (dst.dataPtr + 64) (dstAmt + amt)
      change (if dstAmt + amt < dstAmt then (1, mem)
        else if (memReadU32 mem (src.dataPtr + 109) != 0) = true then
          if (decide (memReadU64 m2 src.lamportsPtr < amt) || decide (memReadU64 m2 dst.lamportsPtr + amt < memReadU64 m2 dst.lamportsPtr)) = true then (1, mem)
          else (0, memWriteU64 (memWriteU64 m2 src.lamportsPtr (memReadU64 m2 src.lamportsPtr - amt)) dst.lamportsPtr (memReadU64 m2 dst.lamportsPtr + amt))
        else (0, m2)) = (0, mem') at hOk
      by_cases hOv : dstAmt + amt < dstAmt
      · simp -zeta only [hOv, ↓reduceIte] at hOk; cases hOk
      · simp -zeta only [hOv, hNatT, ↓reduceIte] at hOk
        by_cases hLamBad : (decide (memReadU64 m2 src.lamportsPtr < amt) ||
            decide (memReadU64 m2 dst.lamportsPtr + amt < memReadU64 m2 dst.lamportsPtr)) = true
        · simp -zeta only [hLamBad, ↓reduceIte] at hOk; cases hOk
        simp -zeta only [hLamBad, Bool.false_eq_true, ↓reduceIte] at hOk
        injection hOk with _ hm'; subst hm'
        have h8 : (8 : UInt64).toNat = 8 := rfl; have h57 : (57 : UInt64).toNat = 57 := rfl; have h65 : (65 : UInt64).toNat = 65 := rfl
        have h72Eq : src.dataPtr + 72 = src.dataPtr + 64 + 8 := by rw [u64_add_assoc]; rfl
        have h121Eq : src.dataPtr + 121 = src.dataPtr + 64 + 57 := by rw [u64_add_assoc]; rfl
        have h72NW : (src.dataPtr + 72).toNat + 36 ≤ 2 ^ 64 := by rw [h72Eq, u64_add_toNat_noWrap (by omega), h8]; omega
        have h121NW : (src.dataPtr + 121).toNat + 8 ≤ 2 ^ 64 := by rw [h121Eq, u64_add_toNat_noWrap (by omega), h57]; omega
        have hm0_out : ∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 65 x → m0 x = mem x := fun x hx => by
          dsimp only [m0]; split
          · have hx121 : ¬ inSpan (src.dataPtr + 121) 8 x := fun hin => hx <| by unfold inSpan at hin ⊢; rw [h121Eq, u64_add_toNat_noWrap (by omega), h57] at hin; omega
            have hx72 : ¬ inSpanNat (src.dataPtr + 72) 36 x := fun hin => hx <| by unfold inSpanNat at hin; unfold inSpan; rw [h72Eq, u64_add_toNat_noWrap (by omega), h8] at hin; omega
            split
            · rw [memZeroBytes_outside _ _ x 36 h72NW hx72, memWriteU64_outside mem _ x _ h121NW hx121]
            · exact memWriteU64_outside mem _ x _ h121NW hx121
          · rfl
        have hSubDisj : spansDisjoint (src.dataPtr + 64) 8 (dst.dataPtr + 64) 8 := by
          unfold spansDisjoint at hDisjSD ⊢; exact hDisjSD.elim (fun h1 => Or.inl (by omega)) (fun h2 => Or.inr (by omega))
        have hDstEq : dstAmt = memReadU64 mem (dst.dataPtr + 64) := by
          dsimp only [dstAmt, m1]
          rw [memReadU64_writeU64_disjoint m0 (src.dataPtr + 64) (dst.dataPtr + 64) _ (by omega) hDstDNW hSubDisj]
          exact readU64_eq_of_memEqRange (s1 := { SvmState.empty with mem := m0 }) (s2 := { SvmState.empty with mem := mem }) hDstDNW
            (fun x hx => hm0_out x (not_inSpan_of_spansDisjoint hDisjSD hx))
        refine ⟨by rw [hDstEq] at hOv; exact (u64_add_ge_self_iff _ _).mp (UInt64.not_lt.mp hOv), ?_, ?_⟩
        · rw [memReadU64_writeU64_disjoint _ _ _ _ hDstLNW (by omega) hDisjDL_SD,
              memReadU64_writeU64_disjoint _ _ _ _ hSrcLNW (by omega) hDisjSL_SD,
              memReadU64_writeU64_disjoint _ _ _ _ hDstDNW (by omega) (spansDisjoint_symm hSubDisj), memReadU64_writeU64_same]
        · rw [memReadU64_writeU64_disjoint _ _ _ _ hDstLNW hDstDNW hDisjDL_DD,
              memReadU64_writeU64_disjoint _ _ _ _ hSrcLNW hDstDNW hDisjSL_DD, memReadU64_writeU64_same, hDstEq]
  exact ⟨hW0, hW2, hSrcOwn, hDstOwn, hSrcSz, hDstSz, hAmtLe, hNatSpec.1, hNatSpec.2.1, hNatSpec.2.2, hGenFrame⟩

private theorem spl_decodeInfo_eq_A {sPrep sInfo s0 : SvmState} {ptr : Ptr} {acc : AccountView}
    (hNW : ptr.toNat + 51 < 2 ^ 64) (hEq : ∀ x, inSpanNat ptr 51 x → sPrep.mem x = sInfo.mem x)
    (h0 : sInfo.readU64 ptr = AccountView.keyPtr acc) (h1 : sInfo.readU64 (ptr + 8) = acc + ABI.accLamportsOffset)
    (h2 : sInfo.readU64 (ptr + 16) = s0.readU64 (acc + ABI.accDataLenOffset))
    (h3 : sInfo.readU64 (ptr + 24) = AccountView.dataPtr acc) (h4 : sInfo.readU64 (ptr + 32) = AccountView.ownerPtr acc)
    (h5 : sInfo.mem (ptr + 48) = s0.mem (acc + ABI.accIsSignerOffset))
    (h6 : sInfo.mem (ptr + 49) = s0.mem (acc + ABI.accIsWritableOffset)) :
    ({ infoPtr := ptr, keyPtr := memReadU64 sPrep.mem ptr, lamportsPtr := memReadU64 sPrep.mem (ptr + 8),
       dataLen := memReadU64 sPrep.mem (ptr + 16), dataPtr := memReadU64 sPrep.mem (ptr + 24),
       ownerPtr := memReadU64 sPrep.mem (ptr + 32), isSigner := sPrep.mem (ptr + 48) != 0,
       isWritable := sPrep.mem (ptr + 49) != 0 } : CpiAccountInfo) =
    { infoPtr := ptr, keyPtr := AccountView.keyPtr acc, lamportsPtr := acc + ABI.accLamportsOffset,
      dataLen := s0.readU64 (acc + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr acc,
      ownerPtr := AccountView.ownerPtr acc, isSigner := s0.mem (acc + ABI.accIsSignerOffset) != 0,
      isWritable := s0.mem (acc + ABI.accIsWritableOffset) != 0 } := by
  have hR64 : ∀ off : UInt64, off.toNat + 8 ≤ 51 → memReadU64 sPrep.mem (ptr + off) = sInfo.readU64 (ptr + off) := fun off ho => by
    have hO := u64_add_toNat_noWrap (a := ptr) (b := off) (by omega); rw [memReadU64_eq_readU64]
    exact readU64_eq_of_mem_agree (by omega) fun x hx => hEq x ⟨by unfold inSpanNat at hx; omega, by unfold inSpanNat at hx; omega⟩
  have hR8 : ∀ off : UInt64, off.toNat < 51 → sPrep.mem (ptr + off) = sInfo.mem (ptr + off) := fun off ho =>
    hEq _ ⟨by rw [u64_add_toNat_noWrap (by omega)]; omega, by rw [u64_add_toNat_noWrap (by omega)]; omega⟩
  rw [show memReadU64 sPrep.mem ptr = sInfo.readU64 ptr from by simpa [u64_add_0] using hR64 0 (by decide),
      hR64 8 (by decide), hR64 16 (by decide), hR64 24 (by decide), hR64 32 (by decide),
      hR8 48 (by decide), hR8 49 (by decide), h0, h1, h2, h3, h4, h5, h6]

private theorem pda3_stores_bind_ok_A {k : SolanaM Unit} {sbuf keySeedPtr : Ptr} {tagU32 : UInt32} {bump : UInt8}
    {s0 s' : SvmState} (hNW : sbuf.toNat + 72 < 2 ^ 64)
    (h : (do storeU32 sbuf 0 tagU32
             storeU8  sbuf 4 bump
             storeU64 (sbuf + 8)  0 sbuf
             storeU64 (sbuf + 8)  8 4
             storeU64 (sbuf + 8)  16 keySeedPtr
             storeU64 (sbuf + 8)  24 32
             storeU64 (sbuf + 8)  32 (sbuf + 4)
             storeU64 (sbuf + 8)  40 1
             storeU64 (sbuf + 56) 0 (sbuf + 8)
             storeU64 (sbuf + 56) 8 3
             k) s0 = .ok () s') :
    ∃ sA : SvmState,
      sA.stackSp = s0.stackSp ∧ sA.cpiHandler = s0.cpiHandler ∧
      sA.callerProgramId = s0.callerProgramId ∧ sA.slot = s0.slot ∧
      (∀ x : UInt64, ¬ inSpanNat sbuf 72 x → sA.mem x = s0.mem x) ∧ k sA = .ok () s' := by
  rcases (bind_ok_iff ..).mp h with ⟨_, s1, h1, h⟩; rw [storeU32_ok_iff] at h1
  rcases (bind_ok_iff ..).mp h with ⟨_, s2, h2, h⟩; rw [storeU8_ok_iff] at h2
  rcases (bind_ok_iff ..).mp h with ⟨_, s3, h3, h⟩; rw [storeU64_ok_iff] at h3
  rcases (bind_ok_iff ..).mp h with ⟨_, s4, h4, h⟩; rw [storeU64_ok_iff] at h4
  rcases (bind_ok_iff ..).mp h with ⟨_, s5, h5, h⟩; rw [storeU64_ok_iff] at h5
  rcases (bind_ok_iff ..).mp h with ⟨_, s6, h6, h⟩; rw [storeU64_ok_iff] at h6
  rcases (bind_ok_iff ..).mp h with ⟨_, s7, h7, h⟩; rw [storeU64_ok_iff] at h7
  rcases (bind_ok_iff ..).mp h with ⟨_, s8, h8, h⟩; rw [storeU64_ok_iff] at h8
  rcases (bind_ok_iff ..).mp h with ⟨_, s9, h9, h⟩; rw [storeU64_ok_iff] at h9
  rcases (bind_ok_iff ..).mp h with ⟨_, s10, h10, hK⟩; rw [storeU64_ok_iff] at h10
  simp only [u64_add_0, u64_add_assoc, show (8 : UInt64) + 8 = 16 from rfl, show (8 : UInt64) + 16 = 24 from rfl,
    show (8 : UInt64) + 24 = 32 from rfl, show (8 : UInt64) + 32 = 40 from rfl,
    show (8 : UInt64) + 40 = 48 from rfl, show (56 : UInt64) + 8 = 64 from rfl] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hO : ∀ (st : SvmState) (off v x : UInt64), off.toNat + 8 ≤ 72 → ¬ inSpanNat sbuf 72 x → (st.writeU64 (sbuf + off) v).mem x = st.mem x :=
    fun st off v x hf hx => by
      have ho := u64_add_toNat_noWrap (a := sbuf) (b := off) (by omega)
      exact mem_writeU64_outside_span st _ x v (by omega) fun hin => hx ⟨by unfold inSpan at hin; omega, by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega⟩
  have h4p : (sbuf + 4).toNat = sbuf.toNat + 4 := u64_add_toNat_noWrap (by have : (4 : UInt64).toNat = 4 := rfl; omega)
  refine ⟨s10, by rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]; rfl,
    by rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]; rfl,
    by rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]; rfl,
    by rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]; rfl, fun x hx => ?_, hK⟩
  rw [h10, hO _ 64 _ x (by decide) hx, h9, hO _ 56 _ x (by decide) hx, h8, hO _ 48 _ x (by decide) hx,
      h7, hO _ 40 _ x (by decide) hx, h6, hO _ 32 _ x (by decide) hx, h5, hO _ 24 _ x (by decide) hx,
      h4, hO _ 16 _ x (by decide) hx, h3, hO _ 8 _ x (by decide) hx,
      h2, mem_writeU8_ne _ _ x _ (fun heq => hx ⟨by rw [heq, h4p]; omega, by rw [heq, h4p]; omega⟩),
      h1, mem_writeU32_outside _ _ x _ (by omega) (fun hin => hx ⟨hin.1, by have := hin.2; have : (4 : UInt64).toNat = 4 := rfl; omega⟩)]

private theorem tokenTransferCheckedSigned_ok_A
    (tokProg src mint dst pda : AccountView) (amt : UInt64) (dec : UInt8)
    (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) (s s' : SvmState)
    (hSpLo : 448 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hTok : accKey s tokProg = splTokenProgId)
    (hSrcNeDst : accKey s src ≠ accKey s dst)
    (hSrcOk : ACC_MEM_LO.toNat ≤ src.toNat ∧ src.toNat + 88 + SPL_TOKEN_SIZE.toNat < 2 ^ 64)
    (hDstOk : ACC_MEM_LO.toNat ≤ dst.toNat ∧ dst.toNat + 88 + SPL_TOKEN_SIZE.toNat < 2 ^ 64)
    (hTokOk : ACC_MEM_LO.toNat ≤ tokProg.toNat ∧ tokProg.toNat + 88 < 2 ^ 64)
    (hPdaOk : ACC_MEM_LO.toNat ≤ pda.toNat ∧ pda.toNat + 88 < 2 ^ 64)
    (hSrcDstDisj : src.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ dst.toNat ∨
                   dst.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ src.toNat)
    (hOk : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s = .ok () s') :
    SvmMetaEq s s' ∧
    StackStep s s' 448 ∧
    accOwner s src = splTokenProgId ∧ accOwner s dst = splTokenProgId ∧
    s.readU64 (src + ABI.accDataLenOffset) = 165 ∧ s.readU64 (dst + ABI.accDataLenOffset) = 165 ∧
    s.mem (src + ABI.accIsWritableOffset) ≠ 0 ∧ s.mem (dst + ABI.accIsWritableOffset) ≠ 0 ∧
    amt.toNat ≤ (s.readU64 (AccountView.dataPtr src + 64)).toNat ∧
    (s.readU64 (AccountView.dataPtr dst + 64)).toNat + amt.toNat < 2 ^ 64 ∧
    s'.readU64 (AccountView.dataPtr src + 64) = s.readU64 (AccountView.dataPtr src + 64) - amt ∧
    s'.readU64 (AccountView.dataPtr dst + 64) = s.readU64 (AccountView.dataPtr dst + 64) + amt ∧
    (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr src + 64) 65 x →
      ¬ inSpan (AccountView.dataPtr dst + 64) 8 x →
      ¬ inSpan (src + ABI.accLamportsOffset) 8 x →
      ¬ inSpan (dst + ABI.accLamportsOffset) 8 x →
      s'.mem x = s.mem x) := by
  have hDef : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump =
      (do let sbuf ← stackAlloc 104
          storeU64 sbuf 0 src; storeU64 sbuf 8 mint; storeU64 sbuf 16 dst; storeU64 sbuf 24 pda
          storeU32 (sbuf + 32) 0 tagU32; storeU8 (sbuf + 32) 4 bump
          storeU64 (sbuf + 40) 0 (sbuf + 32); storeU64 (sbuf + 40) 8 4; storeU64 (sbuf + 40) 16 keySeedPtr
          storeU64 (sbuf + 40) 24 32; storeU64 (sbuf + 40) 32 (sbuf + 32 + 4); storeU64 (sbuf + 40) 40 1
          storeU64 (sbuf + 88) 0 (sbuf + 40); storeU64 (sbuf + 88) 8 3
          let source ← loadU64 sbuf 0; let m ← loadU64 sbuf 8; let dest ← loadU64 sbuf 16; let auth ← loadU64 sbuf 24
          let buf ← stackAlloc 344; let metas := buf + 40; let infos := buf + 104; let data := buf + 328
          storeU8 data 0 12; storeU64 data 1 amt; storeU8 data 9 dec
          CPI.writeMeta metas source 1 0; CPI.writeMeta (metas + 16) m 0 0
          CPI.writeMeta (metas + 32) dest 1 0; CPI.writeMeta (metas + 48) auth 0 1
          CPI.writeAccountInfo infos source; CPI.writeAccountInfo (infos + 56) m
          CPI.writeAccountInfo (infos + 112) dest; CPI.writeAccountInfo (infos + 168) auth
          CPI.writeInstruction buf (AccountView.keyPtr tokProg) metas 4 data 10
          let signersLen : UInt64 := if (sbuf + 88) == 0 then 0 else 1
          let rc ← sysInvokeSignedC buf infos 4 (sbuf + 88) signersLen; SolanaM.require (rc == 0) rc) := rfl
  rw [hDef] at hOk
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨a, s1, hAl1, hOk⟩
  rw [stackAlloc_ok_iff, show ((104 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 104 by decide] at hAl1
  rcases hAl1 with ⟨hAEq, hs1⟩; subst hs1
  have hANat : a.toNat = s.stackSp.toNat - 104 := by rw [hAEq]; exact u64_sub_toNat_noWrap (by change 104 ≤ s.stackSp.toNat; omega)
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sW0, hW0, hOk⟩; rw [storeU64_ok_iff] at hW0
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sW1, hW1, hOk⟩; rw [storeU64_ok_iff] at hW1
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sW2, hW2, hOk⟩; rw [storeU64_ok_iff] at hW2
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sA0, hW3, hOk⟩; rw [storeU64_ok_iff] at hW3
  have hsA0 : sA0 = writePubkey { s with stackSp := a } a ⟨src, mint, dst, pda⟩ := by rw [hW3, hW2, hW1, hW0, u64_add_0]; rfl
  have ha32 : (a + 32).toNat = a.toNat + 32 := u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)
  rw [show a + 40 = a + 32 + 8 by rw [u64_add_assoc]; rfl, show a + 88 = a + 32 + 56 by rw [u64_add_assoc]; rfl] at hOk
  obtain ⟨sA, hASp, hACpi, hACal, hASlot, hPdaOut, hOk⟩ := pda3_stores_bind_ok_A (by rw [ha32]; omega) hOk
  have hS4r := readPubkey_writePubkey_same { s with stackSp := a } a ⟨src, mint, dst, pda⟩ (by omega)
  unfold readPubkey at hS4r; injection hS4r with hS4_0 hS4_1 hS4_2 hS4_3
  have haO : ∀ c : UInt64, c.toNat ≤ 104 → (a + c).toNat = a.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
  have hEqA0 : ∀ p : UInt64, p.toNat + 8 ≤ a.toNat + 32 → sA.readU64 p = sA0.readU64 p := fun p hp =>
    readU64_eq_of_mem_agree (by omega) fun x hx => hPdaOut x (fun hin => by unfold inSpanNat at hx hin; rw [ha32] at hin; omega)
  have hAOut : ∀ x : UInt64, ¬ inSpanNat a 104 x → sA.mem x = s.mem x := fun x hx => by
    rw [hPdaOut x (fun hin => hx ⟨by unfold inSpanNat at hin; rw [ha32] at hin; omega, by unfold inSpanNat at hin; rw [ha32] at hin; omega⟩),
        hsA0, mem_writePubkey_outside_span _ a x _ (by omega) (fun hin => hx ⟨hin.1, by have := hin.2; have : (32 : UInt64).toNat = 32 := rfl; omega⟩)]
  have hASpEq : sA.stackSp = a := by rw [hASp, hsA0]; rfl
  have hOk := bind_loadU64_ok hOk; have hOk := bind_loadU64_ok hOk
  have hOk := bind_loadU64_ok hOk; have hOk := bind_loadU64_ok hOk
  rw [u64_add_0, hEqA0 a (by omega), hEqA0 _ (by rw [cpi_ptr_add_A 8 8 (by omega) rfl]; omega),
      hEqA0 _ (by rw [cpi_ptr_add_A 16 16 (by omega) rfl]; omega), hEqA0 _ (by rw [cpi_ptr_add_A 24 24 (by omega) rfl]; omega),
      hsA0, hS4_0, hS4_1, hS4_2, hS4_3] at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨b, sB, hAl2, hOk⟩
  rw [stackAlloc_ok_iff, show ((344 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 344 by decide] at hAl2
  rcases hAl2 with ⟨hBEq, hsB⟩; subst hsB
  have hBNat : b.toNat = a.toNat - 344 := by rw [hBEq, hASpEq]; exact u64_sub_toNat_noWrap (by change 344 ≤ a.toNat; omega)
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sD0, hD0, hOk⟩; rw [storeU8_ok_iff] at hD0
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sD1, hD1, hOk⟩; rw [storeU64_ok_iff] at hD1
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sD2, hD2, hOk⟩; rw [storeU8_ok_iff] at hD2
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sM0, hM0, hOk⟩; rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sM1, hM1, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sM2, hM2, hOk⟩; rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sM3, hM3, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sI0, hI0, hOk⟩; rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sI1, hI1, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sI2, hI2, hOk⟩; rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sI3, hI3, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sPrep, hIx, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨rc, sSys, hSys, hReq⟩
  rw [require_ok_iff] at hReq; rcases hReq with ⟨hRcB, hs'⟩; subst hs'; have hRc0 : rc = 0 := beq_iff_eq.mp hRcB; subst hRc0
  simp only [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, show (40 : UInt64) + 32 = 72 from rfl,
    show (40 : UInt64) + 48 = 88 from rfl, show (104 : UInt64) + 56 = 160 from rfl,
    show (104 : UInt64) + 112 = 216 from rfl, show (104 : UInt64) + 168 = 272 from rfl] at hM1 hM2 hM3 hI1 hI2 hI3
  have hP : ∀ c : UInt64, c.toNat ≤ 344 → (b + c).toNat = b.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
  have h328 := cpi_ptr_add_A (b := b) 328 328 (by omega) rfl
  have h329 : (b + 328 + 1).toNat = b.toNat + 329 := by rw [cpi_ptr_add_A 1 1 (by omega) rfl, h328]
  have h337 : (b + 328 + 9).toNat = b.toNat + 337 := by rw [cpi_ptr_add_A 9 9 (by omega) rfl, h328]
  have hWData : ∀ x, ¬ inSpanNat (b + 328) 10 x → sD2.mem x = sA.mem x := fun x hx => by
    rw [hD2, hD1, hD0, u64_add_0,
        mem_writeU8_ne _ _ x _ (fun h => hx ⟨by rw [h, h337]; omega, by rw [h, h337]; omega⟩),
        mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => hx ⟨by have := hin.1; omega, by have := hin.2; have : (8 : UInt64).toNat = 8 := rfl; omega⟩),
        mem_writeU8_ne _ _ x _ (fun h => hx ⟨by rw [h]; omega, by rw [h]; omega⟩)]
  have hS_M0 := writeMeta_ok_spec _ _ _ _ _ _ (by rw [cpi_ptr_add_A 40 40 (by omega) rfl]; omega) hM0
  have hS_M1 := writeMeta_ok_spec _ _ _ _ _ _ (by rw [cpi_ptr_add_A 56 56 (by omega) rfl]; omega) hM1
  have hS_M2 := writeMeta_ok_spec _ _ _ _ _ _ (by rw [cpi_ptr_add_A 72 72 (by omega) rfl]; omega) hM2
  have hS_M3 := writeMeta_ok_spec _ _ _ _ _ _ (by rw [cpi_ptr_add_A 88 88 (by omega) rfl]; omega) hM3
  have hS_I0 := writeAccountInfo_ok_spec _ _ _ _ (by rw [cpi_ptr_add_A 104 104 (by omega) rfl]; omega) hI0
  have hS_I1 := writeAccountInfo_ok_spec _ _ _ _ (by rw [cpi_ptr_add_A 160 160 (by omega) rfl]; omega) hI1
  have hS_I2 := writeAccountInfo_ok_spec _ _ _ _ (by rw [cpi_ptr_add_A 216 216 (by omega) rfl]; omega) hI2
  have hS_I3 := writeAccountInfo_ok_spec _ _ _ _ (by rw [cpi_ptr_add_A 272 272 (by omega) rfl]; omega) hI3
  have hS_Ix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hIx
  have hSub : ∀ (c : UInt64) (len : Nat) (x : UInt64), c.toNat + len ≤ 344 → ¬ inSpanNat b 344 x → ¬ inSpanNat (b + c) len x :=
    fun c len x hcl hx hin => hx ⟨by have := hin.1; rw [hP c (by omega)] at this; omega, by have := hin.2; rw [hP c (by omega)] at this; omega⟩
  have hPrepOutB : ∀ x, ¬ inSpanNat b 344 x → sPrep.mem x = sA.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => hx ⟨hin.1, by unfold inSpanNat at hin; omega⟩),
        hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hSub 272 51 x (by decide) hx), hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hSub 216 51 x (by decide) hx),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hSub 160 51 x (by decide) hx), hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hSub 104 51 x (by decide) hx),
        hS_M3.2.2.2.2.2.2.2 x (hSub 88 10 x (by decide) hx), hS_M2.2.2.2.2.2.2.2 x (hSub 72 10 x (by decide) hx),
        hS_M1.2.2.2.2.2.2.2 x (hSub 56 10 x (by decide) hx), hS_M0.2.2.2.2.2.2.2 x (hSub 40 10 x (by decide) hx),
        hWData x (hSub 328 10 x (by decide) hx)]
  have hAbv : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sPrep.mem x = s.mem x := fun x hx =>
    (hPrepOutB x (fun hin => by unfold inSpanNat at hin; omega)).trans (hAOut x (fun hin => by unfold inSpanNat at hin; omega))
  have hStepAbv : ∀ (st1 st2 : SvmState) (c : UInt64) (len : Nat), c.toNat + len ≤ 344 →
      (∀ x, ¬ inSpanNat (b + c) len x → st2.mem x = st1.mem x) →
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → st1.mem x = s.mem x) →
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → st2.mem x = s.mem x) := fun st1 st2 c len hcl h1 h2 x hx => by
    rw [h1 x fun hin => by unfold inSpanNat at hin; rw [hP c (by omega)] at hin; omega]; exact h2 x hx
  have hAbvD2 : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sD2.mem x = s.mem x := fun x hx =>
    (hWData x (fun hin => by unfold inSpanNat at hin; omega)).trans (hAOut x (fun hin => by unfold inSpanNat at hin; omega))
  have hAbvM3 := hStepAbv _ _ 88 10 (by decide) hS_M3.2.2.2.2.2.2.2 (hStepAbv _ _ 72 10 (by decide) hS_M2.2.2.2.2.2.2.2
    (hStepAbv _ _ 56 10 (by decide) hS_M1.2.2.2.2.2.2.2 (hStepAbv _ _ 40 10 (by decide) hS_M0.2.2.2.2.2.2.2 hAbvD2)))
  have hAbvI0 := hStepAbv _ _ 104 51 (by decide) hS_I0.2.2.2.2.2.2.2.2.2.2.2 hAbvM3
  have hAbvI1 := hStepAbv _ _ 160 51 (by decide) hS_I1.2.2.2.2.2.2.2.2.2.2.2 hAbvI0
  have hAbvI2 := hStepAbv _ _ 216 51 (by decide) hS_I2.2.2.2.2.2.2.2.2.2.2.2 hAbvI1
  have hAccHdr : ∀ (st : SvmState) (acc : AccountView), ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 < 2 ^ 64 →
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → st.mem x = s.mem x) →
      st.readU64 (acc + ABI.accDataLenOffset) = s.readU64 (acc + ABI.accDataLenOffset) ∧
      st.mem (acc + ABI.accIsSignerOffset) = s.mem (acc + ABI.accIsSignerOffset) ∧
      st.mem (acc + ABI.accIsWritableOffset) = s.mem (acc + ABI.accIsWritableOffset) := fun st acc hLo hNW hE => by
    have h80 := cpi_ptr_add_A (b := acc) ABI.accDataLenOffset 80 (by omega) rfl
    have h1 := cpi_ptr_add_A (b := acc) ABI.accIsSignerOffset 1 (by omega) rfl
    have h2 := cpi_ptr_add_A (b := acc) ABI.accIsWritableOffset 2 (by omega) rfl
    exact ⟨readU64_eq_of_mem_agree (by omega) (fun x hx => hE x (by unfold inSpanNat at hx; omega)), hE _ (by omega), hE _ (by omega)⟩
  have hRSub : ∀ (c1 : UInt64) (l1 : Nat) (c2 : UInt64) (l2 : Nat), c1.toNat + l1 ≤ 344 → c2.toNat + l2 ≤ 344 →
      (c1.toNat + l1 ≤ c2.toNat ∨ c2.toNat + l2 ≤ c1.toNat) → ∀ x, inSpanNat (b + c1) l1 x → ¬ inSpanNat (b + c2) l2 x :=
    fun c1 l1 c2 l2 h1 h2 hd x hx hin => by unfold inSpanNat at hx hin; rw [hP c1 (by omega)] at hx; rw [hP c2 (by omega)] at hin; omega
  have hDataEq : ∀ x, inSpanNat (b + 328) 10 x → sPrep.mem x = sD2.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega),
        hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 272 51 (by decide) (by decide) (by decide) x hx),
        hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 216 51 (by decide) (by decide) (by decide) x hx),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 160 51 (by decide) (by decide) (by decide) x hx),
        hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 104 51 (by decide) (by decide) (by decide) x hx),
        hS_M3.2.2.2.2.2.2.2 x (hRSub 328 10 88 10 (by decide) (by decide) (by decide) x hx),
        hS_M2.2.2.2.2.2.2.2 x (hRSub 328 10 72 10 (by decide) (by decide) (by decide) x hx),
        hS_M1.2.2.2.2.2.2.2 x (hRSub 328 10 56 10 (by decide) (by decide) (by decide) x hx),
        hS_M0.2.2.2.2.2.2.2 x (hRSub 328 10 40 10 (by decide) (by decide) (by decide) x hx)]
  have hOp12 : sPrep.mem (b + 328) = 12 := by
    rw [hDataEq _ ⟨Nat.le_refl _, by omega⟩, hD2, hD1, hD0, u64_add_0,
        mem_writeU8_ne _ _ _ _ (fun h => by have := congrArg UInt64.toNat h; omega),
        mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => by unfold inSpan at hin; omega), mem_writeU8_same]
  have hAmt : memReadU64 sPrep.mem (b + 328 + 1) = amt := by
    rw [memReadU64_eq_readU64, readU64_eq_of_mem_agree (s2 := sD1) (by omega) (fun x hx => by
      unfold inSpanNat at hx; rw [hDataEq x ⟨by omega, by omega⟩, hD2, mem_writeU8_ne _ _ x _ (fun h => by subst h; omega)]),
      hD1, SvmState.readU64_writeU64_same]
  have hSpS : SPL_TOKEN_SIZE.toNat = 165 := rfl
  have hRS0 := hAccHdr sM3 src hSrcOk.1 (by omega) hAbvM3
  have hRS2 := hAccHdr sI1 dst hDstOk.1 (by omega) hAbvI1
  have hRS3 := hAccHdr sI2 pda hPdaOk.1 hPdaOk.2 hAbvI2
  have hInfo0 := spl_decodeInfo_eq_A (sPrep := sPrep) (sInfo := sI0) (s0 := s) (ptr := b + 104) (acc := src) (by rw [cpi_ptr_add_A 104 104 (by omega) rfl]; omega)
    (fun x hx => by rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [cpi_ptr_add_A 104 104 (by omega) rfl] at hx; omega),
      hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 272 51 (by decide) (by decide) (by decide) x hx),
      hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 216 51 (by decide) (by decide) (by decide) x hx),
      hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 160 51 (by decide) (by decide) (by decide) x hx)])
    hS_I0.2.2.2.2.1 hS_I0.2.2.2.2.2.1 (hS_I0.2.2.2.2.2.2.1.trans hRS0.1) hS_I0.2.2.2.2.2.2.2.1 hS_I0.2.2.2.2.2.2.2.2.1
    (hS_I0.2.2.2.2.2.2.2.2.2.1.trans hRS0.2.1) (hS_I0.2.2.2.2.2.2.2.2.2.2.1.trans hRS0.2.2)
  have hInfo2 := spl_decodeInfo_eq_A (sPrep := sPrep) (sInfo := sI2) (s0 := s) (ptr := b + 216) (acc := dst) (by rw [cpi_ptr_add_A 216 216 (by omega) rfl]; omega)
    (fun x hx => by rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [cpi_ptr_add_A 216 216 (by omega) rfl] at hx; omega),
      hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 216 51 272 51 (by decide) (by decide) (by decide) x hx)])
    hS_I2.2.2.2.2.1 hS_I2.2.2.2.2.2.1 (hS_I2.2.2.2.2.2.2.1.trans hRS2.1) hS_I2.2.2.2.2.2.2.2.1 hS_I2.2.2.2.2.2.2.2.2.1
    (hS_I2.2.2.2.2.2.2.2.2.2.1.trans hRS2.2.1) (hS_I2.2.2.2.2.2.2.2.2.2.2.1.trans hRS2.2.2)
  have hInfo3 := spl_decodeInfo_eq_A (sPrep := sPrep) (sInfo := sI3) (s0 := s) (ptr := b + 272) (acc := pda) (by rw [cpi_ptr_add_A 272 272 (by omega) rfl]; omega)
    (fun x hx => hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [cpi_ptr_add_A 272 272 (by omega) rfl] at hx; omega))
    hS_I3.2.2.2.2.1 hS_I3.2.2.2.2.2.1 (hS_I3.2.2.2.2.2.2.1.trans hRS3.1) hS_I3.2.2.2.2.2.2.2.1 hS_I3.2.2.2.2.2.2.2.2.1
    (hS_I3.2.2.2.2.2.2.2.2.2.1.trans hRS3.2.1) (hS_I3.2.2.2.2.2.2.2.2.2.2.1.trans hRS3.2.2)
  obtain ⟨_, _, _, propMem, hCall, hSpPost, hCpiPost, hCallerPost, hSlotPost, hMemPost⟩ :=
    sysInvokeSignedC_ok0_elim b (b + 104) 4 (a + 32 + 56) (if a + 32 + 56 == 0 then 0 else 1) sPrep s' hSys
  have hPrepSp : sPrep.stackSp = b := by rw [hS_Ix.1, hS_I3.1, hS_I2.1, hS_I1.1, hS_I0.1, hS_M3.1, hS_M2.1, hS_M1.1, hS_M0.1, hD2, hD1, hD0]; rfl
  have hPrepCpi : sPrep.cpiHandler = defaultCpiHandler := by
    rw [hS_Ix.2.1, hS_I3.2.1, hS_I2.2.1, hS_I1.2.1, hS_I0.2.1, hS_M3.2.1, hS_M2.2.1, hS_M1.2.1, hS_M0.2.1, hD2, hD1, hD0]
    exact hACpi.trans (by rw [hsA0]; exact hCpi)
  have hPrepCaller : sPrep.callerProgramId = s.callerProgramId := by
    rw [hS_Ix.2.2.1, hS_I3.2.2.1, hS_I2.2.2.1, hS_I1.2.2.1, hS_I0.2.2.1, hS_M3.2.2.1, hS_M2.2.2.1, hS_M1.2.2.1, hS_M0.2.2.1, hD2, hD1, hD0]
    exact hACal.trans (by rw [hsA0]; rfl)
  have hPrepSlot : sPrep.slot = s.slot := by
    have hWMs : ∀ {p : Ptr} {acc : AccountView} {w sg : UInt8} {st st' : SvmState}, CPI.writeMeta p acc w sg st = .ok () st' → st'.slot = st.slot := by
      intro p acc w sg st st' h; unfold CPI.writeMeta storeU64 storeU8 rawStoreU64 rawStoreU8 at h; simp only [Bind.bind, SolanaM.bind] at h; cases h; rfl
    have hWIs : ∀ {p : Ptr} {acc : AccountView} {st st' : SvmState}, CPI.writeAccountInfo p acc st = .ok () st' → st'.slot = st.slot := by
      intro p acc st st' h; unfold CPI.writeAccountInfo AccountView.dataLen storeU64 storeU8 rawStoreU64 rawStoreU8 rawLoadU64 rawLoadU8 at h; simp only [Bind.bind, SolanaM.bind] at h; cases h; rfl
    have hWIx : ∀ {ix pk mp nm dp dl : UInt64} {st st' : SvmState}, CPI.writeInstruction ix pk mp nm dp dl st = .ok () st' → st'.slot = st.slot := by
      intro ix pk mp nm dp dl st st' h; unfold CPI.writeInstruction storeU64 rawStoreU64 at h; simp only [Bind.bind, SolanaM.bind] at h; cases h; rfl
    rw [hWIx hIx, hWIs hI3, hWIs hI2, hWIs hI1, hWIs hI0, hWMs hM3, hWMs hM2, hWMs hM1, hWMs hM0, hD2, hD1, hD0]
    exact hASlot.trans (by rw [hsA0]; rfl)
  rw [hPrepCpi] at hCall
  let inv := decodeCpiInvocation sPrep.mem b (b + 104) 4 (a + 32 + 56) (if a + 32 + 56 == 0 then 0 else 1) sPrep.callerProgramId sPrep.txDataAllocated
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr tokProg := hS_Ix.2.2.2.2.1
  have hInvDP : inv.dataPtr = b + 328 := hS_Ix.2.2.2.2.2.2.2.1
  have hInvDL : inv.dataLen = 10 := hS_Ix.2.2.2.2.2.2.2.2.1
  let i0 : CpiAccountInfo :=
    { infoPtr := b + 104, keyPtr := AccountView.keyPtr src, lamportsPtr := src + ABI.accLamportsOffset,
      dataLen := s.readU64 (src + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr src, ownerPtr := AccountView.ownerPtr src,
      isSigner := s.mem (src + ABI.accIsSignerOffset) != 0, isWritable := s.mem (src + ABI.accIsWritableOffset) != 0 }
  let i1 : CpiAccountInfo :=
    { infoPtr := b + 160, keyPtr := memReadU64 sPrep.mem (b + 160), lamportsPtr := memReadU64 sPrep.mem (b + 160 + 8),
      dataLen := memReadU64 sPrep.mem (b + 160 + 16), dataPtr := memReadU64 sPrep.mem (b + 160 + 24),
      ownerPtr := memReadU64 sPrep.mem (b + 160 + 32), isSigner := sPrep.mem (b + 160 + 48) != 0, isWritable := sPrep.mem (b + 160 + 49) != 0 }
  let i2 : CpiAccountInfo :=
    { infoPtr := b + 216, keyPtr := AccountView.keyPtr dst, lamportsPtr := dst + ABI.accLamportsOffset,
      dataLen := s.readU64 (dst + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr dst, ownerPtr := AccountView.ownerPtr dst,
      isSigner := s.mem (dst + ABI.accIsSignerOffset) != 0, isWritable := s.mem (dst + ABI.accIsWritableOffset) != 0 }
  let i3 : CpiAccountInfo :=
    { infoPtr := b + 272, keyPtr := AccountView.keyPtr pda, lamportsPtr := pda + ABI.accLamportsOffset,
      dataLen := s.readU64 (pda + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr pda, ownerPtr := AccountView.ownerPtr pda,
      isSigner := s.mem (pda + ABI.accIsSignerOffset) != 0, isWritable := s.mem (pda + ABI.accIsWritableOffset) != 0 }
  have hInfos : inv.infos = [i0, i1, i2, i3] := by
    change decodeCpiInfos sPrep.mem (b + 104) 4 = _
    unfold decodeCpiInfos; rw [hInfo0, show b + 104 + 56 = b + 160 by rw [u64_add_assoc]; rfl]
    unfold decodeCpiInfos; rw [show b + 160 + 56 = b + 216 by rw [u64_add_assoc]; rfl]
    unfold decodeCpiInfos; rw [hInfo2, show b + 216 + 56 = b + 272 by rw [u64_add_assoc]; rfl]
    unfold decodeCpiInfos; rw [hInfo3]; rfl
  have hProgSpl : isSplTokenV1Inv sPrep.mem inv := by
    rw [isSplTokenV1Inv_iff_readPubkey sPrep inv, hInvProg]
    have hK := keyPtr_toNat_of_lt (a := tokProg) (by omega)
    exact (readPubkey_eq_of_mem_agree (by omega) (fun x hx => hAbv x (by unfold inSpanNat at hx; omega))).trans hTok
  have hSrcD := dataPtr_toNat_of_lt (a := src) (by omega); have hDstD := dataPtr_toNat_of_lt (a := dst) (by omega)
  have hSrcL := cpi_ptr_add_A (b := src) ABI.accLamportsOffset 72 (by omega) rfl
  have hDstL := cpi_ptr_add_A (b := dst) ABI.accLamportsOffset 72 (by omega) rfl
  have hS64 : (AccountView.dataPtr src + 64).toNat = src.toNat + 152 := by rw [cpi_ptr_add_A 64 64 (by omega) rfl, hSrcD]
  have hD64 : (AccountView.dataPtr dst + 64).toNat = dst.toNat + 152 := by rw [cpi_ptr_add_A 64 64 (by omega) rfl, hDstD]
  have hNotSelf : memEq32 sPrep.mem i0.keyPtr i2.keyPtr = false := by
    cases hq : memEq32 sPrep.mem i0.keyPtr i2.keyPtr
    · rfl
    · exfalso; apply hSrcNeDst
      have hEq := (memEq32_iff_readPubkey sPrep _ _).mp hq
      dsimp only [i0, i2] at hEq
      have hKS := keyPtr_toNat_of_lt (a := src) (by omega); have hKD := keyPtr_toNat_of_lt (a := dst) (by omega)
      rw [readPubkey_eq_of_mem_agree (s2 := s) (by omega) (fun x hx => hAbv x (by unfold inSpanNat at hx; omega)),
          readPubkey_eq_of_mem_agree (s2 := s) (by omega) (fun x hx => hAbv x (by unfold inSpanNat at hx; omega))] at hEq
      exact hEq
  have hCpiOk := defaultCpiHandler_splTransferChecked_bal_A sPrep.mem propMem inv i0 i1 i2 i3 []
    hProgSpl (by rw [hInvDL]; decide) (by rw [hInvDP]; exact hOp12) hInfos hNotSelf
    (by dsimp only [i0]; rw [hS64]; omega) (by dsimp only [i2]; rw [hD64]; omega)
    (by dsimp only [i0]; rw [hSrcL]; omega) (by dsimp only [i2]; rw [hDstL]; omega)
    (by dsimp only [i0, i2]; unfold spansDisjoint; rw [hS64, hD64]; have : (65 : UInt64).toNat = 65 := rfl; have : (8 : UInt64).toNat = 8 := rfl; exact hSrcDstDisj.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
    (by dsimp only [i0]; unfold spansDisjoint; rw [hSrcL, hS64]; have : (8 : UInt64).toNat = 8 := rfl; left; omega)
    (by dsimp only [i0, i2]; unfold spansDisjoint; rw [hSrcL, hD64]; have : (8 : UInt64).toNat = 8 := rfl; exact hSrcDstDisj.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
    (by dsimp only [i0, i2]; unfold spansDisjoint; rw [hDstL, hS64]; have : (8 : UInt64).toNat = 8 := rfl; exact hSrcDstDisj.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
    (by dsimp only [i2]; unfold spansDisjoint; rw [hDstL, hD64]; have : (8 : UInt64).toNat = 8 := rfl; left; omega) hCall
  rcases hCpiOk with ⟨hW0, hW2, hSrcOwnM, hDstOwnM, hSrcSzM, hDstSzM, hAmtLeM, hNoOvM, hPropSrc, hPropDst, hPropFrame⟩
  rw [hInvDP, hAmt] at hAmtLeM hNoOvM hPropSrc hPropDst
  have hPrepS64 : memReadU64 sPrep.mem (AccountView.dataPtr src + 64) = s.readU64 (AccountView.dataPtr src + 64) :=
    readU64_eq_of_mem_agree (by omega) fun x hx => hAbv x (by unfold inSpanNat at hx; omega)
  have hPrepD64 : memReadU64 sPrep.mem (AccountView.dataPtr dst + 64) = s.readU64 (AccountView.dataPtr dst + 64) :=
    readU64_eq_of_mem_agree (by omega) fun x hx => hAbv x (by unfold inSpanNat at hx; omega)
  have hOwn0 : ∀ (acc : AccountView), ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 < 2 ^ 64 →
      memEq32 sPrep.mem (AccountView.ownerPtr acc) inv.progKeyPtr = true → accOwner s acc = splTokenProgId := fun acc hLo hNW hO => by
    have hEq := (memEq32_iff_readPubkey sPrep _ _).mp hO; rw [hInvProg] at hEq
    have hOP := ownerPtr_toNat_of_lt (a := acc) (by omega); have hKT := keyPtr_toNat_of_lt (a := tokProg) (by omega)
    rw [readPubkey_eq_of_mem_agree (s2 := s) (by omega) (fun x hx => hAbv x (by unfold inSpanNat at hx; omega)),
        readPubkey_eq_of_mem_agree (s2 := s) (by omega) (fun x hx => hAbv x (by unfold inSpanNat at hx; omega))] at hEq
    exact hEq.trans hTok
  have hLift64 : ∀ (info : CpiAccountInfo) (p : AccountView) (idx : Nat), info ∈ inv.infos →
      cpiCalleeIsWritable sPrep.mem inv idx info = true → memEq32 sPrep.mem info.ownerPtr inv.progKeyPtr = true →
      info.dataLen = 165 → info.dataPtr = AccountView.dataPtr p → p.toNat + 88 + 165 < 2 ^ 64 →
      s'.readU64 (AccountView.dataPtr p + 64) = memReadU64 propMem (info.dataPtr + 64) := fun info p idx hMemI hWI hOwnI hDL hDP hP => by
    have hD := dataPtr_toNat_of_lt (a := p) (by omega)
    have h64 : (AccountView.dataPtr p + 64).toNat = p.toNat + 152 := by rw [cpi_ptr_add_A 64 64 (by omega) rfl, hD]
    rw [hDP, memReadU64_eq_readU64 (s := { SvmState.empty with mem := propMem })]
    refine readU64_eq_of_mem_agree (by rw [h64]; omega) fun x hx => ?_
    rw [hMemPost x]; have hIn : x - info.dataPtr < info.dataLen := by
      rw [hDP, hDL]; unfold inSpanNat at hx; have : (165 : UInt64).toNat = 165 := rfl
      exact UInt64.lt_iff_toNat_lt.mpr (by rw [u64_sub_toNat_noWrap (by omega)]; omega)
    rw [cpiAddrWritable_of_owned_data sPrep.mem propMem inv info x hMemI (cpiMetaAllowsWrite_of_calleeWritable _ _ idx info hWI) hOwnI (by rw [hDL]; decide) hIn]; rfl
  have hWrtOf : ∀ (acc : AccountView) (idx : Nat) (info : CpiAccountInfo), info.isWritable = (s.mem (acc + ABI.accIsWritableOffset) != 0) →
      cpiCalleeIsWritable sPrep.mem inv idx info = true → s.mem (acc + ABI.accIsWritableOffset) ≠ 0 := fun acc idx info hIW hW h0 => by
    unfold cpiCalleeIsWritable at hW; simp [hIW, h0] at hW
  refine ⟨⟨(hCpiPost.trans hPrepCpi).trans hCpi.symm, hCallerPost.trans hPrepCaller, hSlotPost.trans hPrepSlot⟩,
    by unfold StackStep; rw [hSpPost, hPrepSp, hBNat, hANat]; exact ⟨by omega, by omega⟩,
    hOwn0 src hSrcOk.1 (by omega) hSrcOwnM, hOwn0 dst hDstOk.1 (by omega) hDstOwnM, hSrcSzM, hDstSzM,
    hWrtOf src 0 i0 rfl hW0, hWrtOf dst 2 i2 rfl hW2,
    by rw [← hPrepS64]; exact hAmtLeM, by rw [← hPrepD64]; exact hNoOvM,
    by rw [hLift64 i0 src 0 (by rw [hInfos]; simp) hW0 hSrcOwnM hSrcSzM rfl (by omega)]; dsimp only [i0] at hPropSrc; rw [hPropSrc]; exact congrArg (· - amt) hPrepS64,
    by rw [hLift64 i2 dst 2 (by rw [hInfos]; simp) hW2 hDstOwnM hDstSzM rfl (by omega)]; dsimp only [i2] at hPropDst; rw [hPropDst]; exact congrArg (· + amt) hPrepD64,
    fun x hx h1 h2 h3 h4 => by rw [hMemPost x, hPropFrame x h1 h2 h3 h4, ite_self]; exact hAbv x hx⟩

private theorem op12_fee_lock_step
    (fData lp slotIdxU feeLock legLock : UInt64)
    (hfV : PflPtrValid fData) (hSlotLt : slotIdxU.toNat < MAX_LEGS.toNat)
    (hLpEq : lp = Program.legPtrAt fData slotIdxU)
    (s1 sPost : SvmState) (k2 : SolanaM Unit)
    (hF0 : (if feeLock > 0 then do
        storeU64 lp LegOff.lockedMm (legLock - feeLock)
        Program.subU64At fData PflOff.totalLockedMm feeLock
        k2
      else k2) s1 = .ok () sPost) :
    ∃ s2 : SvmState,
      memEqOutside s2.mem s1.mem (fun x => inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x) ∧
      s2.stackSp = s1.stackSp ∧ SvmMetaEq s1 s2 ∧
      (s2.readU64 (fData + PflOff.totalLockedMm)).toNat + feeLock.toNat = (s1.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      k2 s2 = .ok () sPost := by
  subst hLpEq
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hfV.1, by have := hfV.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hfV hSlotLt
  have hNW_F : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → (fData + o).toNat + 8 ≤ 2 ^ 64 :=
    fun o ho => (hfV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  have hNW_L : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.legStride.toNat → (Program.legPtrAt fData slotIdxU + o).toNat + 8 ≤ 2 ^ 64 :=
    fun o ho => (hLpV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  rcases ite_sol_cases_iff hF0 with ⟨_, hSt⟩ | ⟨hFLZero, hSkip2⟩
  · rw [bind_ok_iff] at hSt; rcases hSt with ⟨_, sa, hStL, hSt⟩; rw [storeU64_ok_iff] at hStL; subst sa
    rw [bind_ok_iff] at hSt; rcases hSt with ⟨_, s2, hSub, hk2⟩
    have ⟨hMT, hSpT, hTotEq⟩ := subU64At_step hfV (by decide) hSub
    have hTotSa : (s1.writeU64 (Program.legPtrAt fData slotIdxU + LegOff.lockedMm) (legLock - feeLock)).readU64 (fData + PflOff.totalLockedMm) =
        s1.readU64 (fData + PflOff.totalLockedMm) :=
      readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
        mem_writeU64_outside_span s1 _ x _ (hNW_L LegOff.lockedMm (by decide)) fun hxL =>
          not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxL) (hHdrV.inSpan_sub (by decide) hx)
    rw [hTotSa] at hTotEq
    have hSpT' : s2.stackSp = s1.stackSp := hSpT.trans (writeU64_stackSp _ _ _)
    have hMeta1Sa : SvmMetaEq s1 (s1.writeU64 (Program.legPtrAt fData slotIdxU + LegOff.lockedMm) (legLock - feeLock)) := ⟨rfl, rfl, rfl⟩
    have hMeta2 : SvmMetaEq s1 s2 := hMeta1Sa.trans (subU64At_meta hSub)
    exact ⟨s2, fun x hx => (hMT x (fun h => hx (Or.inr h))).trans
        (mem_writeU64_outside_span s1 _ x _ (hNW_L LegOff.lockedMm (by decide)) (fun h => hx (Or.inl h))),
      hSpT', hMeta2, hTotEq, hk2⟩
  · have hFL0 : feeLock.toNat = 0 := by have : ¬ 0 < feeLock.toNat := fun h => hFLZero (UInt64.lt_iff_toNat_lt.mpr h); omega
    exact ⟨s1, memEqOutside_refl _ _, rfl, SvmMetaEq.refl _, by omega, hSkip2⟩

private theorem op12_fee_blk_step
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray)
    (hB : AgaveTxBounds c metas signers ix)
    (h0 : 0 < metas.length) (h2 : 2 < metas.length) (h3 : 3 < metas.length)
    (h5 : 5 < metas.length) (h6 : 6 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false)
    (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false)
    (hnd6 : ((txAccSpecs c metas signers)[6]'(by rw [txAccSpecs_length]; exact h6)).isDup = false)
    (hOr0 : (c.acctOrEmpty (metas[0]'h0).key).data.size = DexOff.size.toNat)
    (hOr2 : (c.acctOrEmpty (metas[2]'h2).key).data.size = PflOff.size.toNat)
    (hNe35Key : (metas[3]'h3).key ≠ (metas[5]'h5).key)
    (hTokKey6 : accKey (serializeTx c metas signers ix df.percProgId)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) = splTokenProgId)
    (slotIdxU freeCap legLock liqFee : UInt64)
    (hSlotLt : slotIdxU.toNat < MAX_LEGS.toNat)
    (sSet sPreFee sPost : SvmState)
    (hStPreFee : StackRoom sPreFee 3500)
    (hMetaPreFee : SvmMetaEq (serializeTx c metas signers ix df.percProgId) sPreFee)
    (hPreFeeAgreeAll : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPreFee.mem x = sSet.mem x)
    (hPreFeeAgreeNonSettle : ∀ (j : Nat) (hj : j < metas.length)
      (_ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ 0 → j ≠ 1 → j ≠ 2 →
      ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
          (88 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x →
        sPreFee.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hFreePre : freeCap = sPreFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital))
    (hLockPre : legLock = sPreFee.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.lockedMm))
    (_hFeeLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (k : SolanaM Unit)
    (hF0 : ((do
      if liqFee > 0 then do
        let feeFree := if liqFee < freeCap then liqFee else freeCap
        let feeLock := liqFee - feeFree
        if feeFree > 0 then storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.capital (freeCap - feeFree)
        if feeLock > 0 then do
          storeU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU) LegOff.lockedMm (legLock - feeLock)
          Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.totalLockedMm feeLock
        Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.totalCapital liqFee
        Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.vaultBalance liqFee
        let dec ← loadU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.decimals
        let bump ← loadU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.vaultBump
        CPI.tokenTransferCheckedSigned
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6)
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
          liqFee dec TAG_DEX_VAULT
          (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) bump
      k) : SolanaM Unit) sPreFee = .ok () sPost) :
    let specs := txAccSpecs c metas signers
    let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
    let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
    let lp := Program.legPtrAt fData slotIdxU
    ∃ (sFee : SvmState),
      StackRoom sFee 3052 ∧
      (sFee.readU64 (fData + PflOff.capital)).toNat + (sFee.readU64 (fData + PflOff.totalLockedMm)).toNat + liqFee.toNat =
        (sSet.readU64 (fData + PflOff.capital)).toNat + (sSet.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (sFee.readU64 (dData + DexOff.totalCapital)).toNat + liqFee.toNat = (sSet.readU64 (dData + DexOff.totalCapital)).toNat ∧
      (sFee.readU64 (dData + DexOff.vaultBalance)).toNat + liqFee.toNat = (sSet.readU64 (dData + DexOff.vaultBalance)).toNat ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpan (dData + DexOff.totalCapital) 8 x →
        ¬ inSpan (dData + DexOff.vaultBalance) 8 x →
        ¬ inSpan (fData + PflOff.capital) 8 x →
        ¬ inSpan (fData + PflOff.totalLockedMm) 8 x →
        ¬ inSpan (lp + LegOff.lockedMm) 8 x →
        (0 < liqFee.toNat →
          ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64) 65 x ∧
          ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + 64) 8 x ∧
          ¬ inSpan (accPtr ACC_MEM_LO specs 5 + ABI.accLamportsOffset) 8 x ∧
          ¬ inSpan (accPtr ACC_MEM_LO specs 3 + ABI.accLamportsOffset) 8 x) →
        sFee.mem x = sPreFee.mem x) ∧
      (0 < liqFee.toNat →
        accOwner (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO specs 3) = splTokenProgId ∧
        accOwner (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO specs 5) = splTokenProgId ∧
        (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO specs 3 + ABI.accDataLenOffset) = 165 ∧
        (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset) = 165 ∧
        (serializeTx c metas signers ix df.percProgId).mem (accPtr ACC_MEM_LO specs 3 + ABI.accIsWritableOffset) ≠ 0 ∧
        (serializeTx c metas signers ix df.percProgId).mem (accPtr ACC_MEM_LO specs 5 + ABI.accIsWritableOffset) ≠ 0 ∧
        sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + 64) =
          (serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + 64) + liqFee ∧
        sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64) =
          (serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64) - liqFee ∧
        liqFee.toNat ≤ ((serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64)).toNat ∧
        ((serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + 64)).toNat + liqFee.toNat < 2 ^ 64) ∧
      k sFee = .ok () sPost := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hInfo0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hInfo2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hInfo3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
  have hInfo5 := serializeTx_slot_info c metas signers ix df.percProgId hB h5 hnd5
  have hInfo6 := serializeTx_slot_info c metas signers ix df.percProgId hB h6 hnd6
  have hMax10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDexSz : DexOff.size.toNat = 136 := rfl
  have hPflSz : PflOff.size.toNat = 976 := rfl
  have hHdrSz : PflOff.headerSize.toNat = 144 := rfl
  have hSpS : SPL_TOKEN_SIZE.toNat = 165 := rfl
  have hDP0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hInfo0.2.1; rw [hMax10k] at this; omega)
  have hDP2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := hInfo2.2.1; rw [hMax10k] at this; omega)
  have hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) :=
    ⟨by rw [hDP0]; have := hInfo0.1; omega,
     by rw [hDP0]; have := hInfo0.2.1; rw [hOr0, hMax10k] at this; omega⟩
  have hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) :=
    ⟨by rw [hDP2]; have := hInfo2.1; omega,
     by rw [hDP2]; have := hInfo2.2.1; rw [hOr2, hMax10k] at this; omega⟩
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have hLpNat := legPtrAt_toNat hfV hSlotLt
  have hHdrV : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.headerSize :=
    ⟨hfV.1, by have := hfV.2; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hfV hSlotLt
  have hDF := slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h2 (by decide) hnd0 hnd2
    (by rw [hOr0]; exact Nat.le_refl _) (by rw [hOr2]; exact Nat.le_refl _)
  have hNW_D : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat →
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + o).toNat + 8 ≤ 2 ^ 64 :=
    fun o ho => (hdV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  have hNW_F : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat →
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + o).toNat + 8 ≤ 2 ^ 64 :=
    fun o ho => (hfV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  have hNW_L : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.legStride.toNat →
      (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + o).toNat + 8 ≤ 2 ^ 64 :=
    fun o ho => (hLpV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  have hEqSetF : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat →
      sPreFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + o) =
        sSet.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + o) := fun o ho =>
    readU64_eq_of_memEqRange (hNW_F o ho) fun x hx =>
      hPreFeeAgreeAll x (by have := hInfo2.1; have := hfV.inSpan_sub ho hx; unfold inSpan at this; rw [hDP2] at this; omega)
  have hEqSetD : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat →
      sPreFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + o) =
        sSet.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + o) := fun o ho =>
    readU64_eq_of_memEqRange (hNW_D o ho) fun x hx =>
      hPreFeeAgreeAll x (by have := hInfo0.1; have := hdV.inSpan_sub ho hx; unfold inSpan at this; rw [hDP0] at this; omega)
  dsimp only at hF0
  rcases ite_sol_cases_iff hF0 with ⟨hFeePos, hFeeBlk⟩ | ⟨hFeeZero, hSkip⟩
  · have hFeePosN : 0 < liqFee.toNat := UInt64.lt_iff_toNat_lt.mp hFeePos
    let feeFree := if liqFee < freeCap then liqFee else freeCap
    let feeLock := liqFee - feeFree
    have hFFLe : feeFree.toNat ≤ freeCap.toNat ∧ feeFree.toNat ≤ liqFee.toNat := by
      dsimp only [feeFree]; split
      · next hlt => have := UInt64.lt_iff_toNat_lt.mp hlt; omega
      · next hnl => have := Nat.le_of_not_lt fun h => hnl (UInt64.lt_iff_toNat_lt.mpr h); omega
    have hFLNat : feeLock.toNat = liqFee.toNat - feeFree.toNat := u64_sub_toNat_noWrap hFFLe.2
    rcases if_unit2_jp_elim hFeeBlk with ⟨s1, h1C, hFeeBlk⟩
    have hS1 : memEqOutside s1.mem sPreFee.mem (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital) 8) ∧
        s1.stackSp = sPreFee.stackSp ∧ SvmMetaEq sPreFee s1 ∧
        (s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital)).toNat + feeFree.toNat =
          (sPreFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital)).toNat := by
      rcases h1C with ⟨_, hSt⟩ | ⟨hFFZero, rfl⟩
      · rw [storeU64_ok_iff] at hSt; subst s1
        refine ⟨fun x hx => mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.capital (by decide)) hx, rfl, SvmMetaEq.refl _, ?_⟩
        rw [SvmState.readU64_writeU64_same, ← hFreePre, u64_sub_toNat_noWrap hFFLe.1]; omega
      · have hFF0 : feeFree.toNat = 0 := by have : ¬ 0 < feeFree.toNat := fun h => hFFZero (UInt64.lt_iff_toNat_lt.mpr h); omega
        exact ⟨memEqOutside_refl _ _, rfl, SvmMetaEq.refl _, by omega⟩
    rcases hS1 with ⟨h1Mem, h1Sp, h1Meta, h1Cap⟩
    have hTot1 : s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm) =
        sPreFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm) :=
      readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
        h1Mem x (spanValid_field_disj hfV (by decide) (by decide) (by decide) hx)
    rcases op12_fee_lock_step (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
        (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU)
        slotIdxU feeLock legLock hfV hSlotLt rfl s1 sPost _ hFeeBlk with
      ⟨s2, h2Mem, h2Sp, h2Meta, h2Tot, hFeeBlk⟩
    rw [hTot1] at h2Tot
    rw [bind_ok_iff] at hFeeBlk; rcases hFeeBlk with ⟨_, s3, hSubC, hFeeBlk⟩
    have ⟨hMC, hSpC, hDC3⟩ := subU64At_step hdV (by decide) hSubC
    rw [bind_ok_iff] at hFeeBlk; rcases hFeeBlk with ⟨_, s4, hSubV, hFeeBlk⟩
    have ⟨hMV, hSpV, hDV4⟩ := subU64At_step hdV (by decide) hSubV
    have hFeeBlk := bind_loadU8_ok hFeeBlk; have hFeeBlk := bind_loadU8_ok hFeeBlk
    rw [bind_ok_iff] at hFeeBlk; rcases hFeeBlk with ⟨_, sFee, hXfer, hTail⟩
    have hS4Out : memEqOutside s4.mem sPreFee.mem (fun x =>
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) 8 x ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) 8 x ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital) 8 x ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm) 8 x ∨
        inSpan (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.lockedMm) 8 x) := fun x hx => by
      rw [hMV x (fun h => hx (Or.inr (Or.inl h))), hMC x (fun h => hx (Or.inl h)),
          h2Mem x (by rintro (h | h); exact hx (Or.inr (Or.inr (Or.inr (Or.inr h)))); exact hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
          h1Mem x (fun h => hx (Or.inr (Or.inr (Or.inl h))))]
    have hInS4_sub : ∀ x,
        (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) 8 x ∨
         inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) 8 x ∨
         inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital) 8 x ∨
         inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm) 8 x ∨
         inSpan (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.lockedMm) 8 x) →
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size x ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size x := fun x hx => by
      rcases hx with h | h | h | h | h
      · exact Or.inl (hdV.inSpan_sub (by decide) h)
      · exact Or.inl (hdV.inSpan_sub (by decide) h)
      · exact Or.inr (hfV.inSpan_sub (by decide) h)
      · exact Or.inr (hfV.inSpan_sub (by decide) h)
      · exact Or.inr (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) h))
    have hDisjSlotToDF : ∀ (j : Nat) (hj : j < metas.length) (hne0 : j ≠ 0) (hne2 : j ≠ 2)
        (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
        (sz : UInt64) (_ : sz.toNat ≤ 88 + ABI.maxPermittedDataIncrease.toNat),
        spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) sz ∧
        spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) sz := fun j hj hne0 hne2 hndj sz hsz => by
      have hD0 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 hj hne0.symm hnd0 hndj
      have hD2' := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h2 hj hne2.symm hnd2 hndj
      rw [hOr0] at hD0; rw [hOr2] at hD2'
      exact ⟨hD0.elim (fun h => Or.inl (by rw [hDP0]; omega)) (fun h => Or.inr (by rw [hDP0]; omega)),
             hD2'.elim (fun h => Or.inl (by rw [hDP2]; omega)) (fun h => Or.inr (by rw [hDP2]; omega))⟩
    have hD_S88 := hDisjSlotToDF 5 h5 (by decide) (by decide) hnd5 88 (by decide)
    have hD_L88 := hDisjSlotToDF 3 h3 (by decide) (by decide) hnd3 88 (by decide)
    have hD_S := hDisjSlotToDF 5 h5 (by decide) (by decide) hnd5 (88 + SPL_TOKEN_SIZE) (by decide)
    have hD_L := hDisjSlotToDF 3 h3 (by decide) (by decide) hnd3 (88 + SPL_TOKEN_SIZE) (by decide)
    have hD_T := hDisjSlotToDF 6 h6 (by decide) (by decide) hnd6 88 (by decide)
    have hS4AgreeSpan : ∀ (p w : UInt64),
        spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size p w →
        spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size p w →
        ∀ x, inSpan p w x → s4.mem x = sPreFee.mem x := fun p w hD hF x hx =>
      hS4Out x fun hin => (hInS4_sub x hin).elim (fun hd => not_inSpan_of_spansDisjoint hD hx hd) (fun hf => not_inSpan_of_spansDisjoint hF hx hf)
    have hS4HdrPre : ∀ (j : Nat) (hj : j < metas.length) (hne0 : j ≠ 0) (hne1 : j ≠ 1) (hne2 : j ≠ 2)
        (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
        (_ : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 88 ∧
             spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 88),
        ∀ x, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 88 x → s4.mem x = sPre.mem x := fun j hj hne0 hne1 hne2 hndj hDisj x hx =>
      (hS4AgreeSpan _ 88 hDisj.1 hDisj.2 x hx).trans
        (hPreFeeAgreeNonSettle j hj hndj hne0 hne1 hne2 x ⟨hx.1, by have := hx.2; have : (88 : UInt64).toNat = 88 := rfl; omega⟩)
    have hS4Tok : accKey s4 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) = splTokenProgId := by
      have hK := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) (by have := hInfo6.2.1; rw [hMax10k] at this; omega)
      have hAgree6 := hS4HdrPre 6 h6 (by decide) (by decide) (by decide) hnd6 hD_T
      unfold accKey
      rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [hK]; have := hInfo6.2.1; rw [hMax10k] at this; omega)
        (fun x hx => hAgree6 x (by unfold inSpanNat at hx; unfold inSpan; rw [hK] at hx; have : (88 : UInt64).toNat = 88 := rfl; omega))]
      exact hTokKey6
    have hS4Ne53 : accKey s4 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) ≠
        accKey s4 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) := by
      have hEqK : ∀ (j : Nat) (hj : j < metas.length) (hne0 : j ≠ 0) (hne1 : j ≠ 1) (hne2 : j ≠ 2)
          (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
          (hDisj : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 88 ∧
            spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 88),
          accKey s4 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = (metas[j]'hj).key := fun j hj hne0 hne1 hne2 hndj hDisj => by
        have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
        have hK := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; rw [hMax10k] at this; omega)
        have hAgree := hS4HdrPre j hj hne0 hne1 hne2 hndj hDisj
        unfold accKey
        rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [hK]; have := hIj.2.1; rw [hMax10k] at this; omega)
          (fun x hx => hAgree x (by unfold inSpanNat at hx; unfold inSpan; rw [hK] at hx; have : (88 : UInt64).toNat = 88 := rfl; omega))]
        exact hIj.2.2.2.1
      rw [hEqK 5 h5 (by decide) (by decide) (by decide) hnd5 hD_S88, hEqK 3 h3 (by decide) (by decide) (by decide) hnd3 hD_L88]
      exact Ne.symm hNe35Key
    have hDisj35 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h3 h5 (by decide) hnd3 hnd5
    have hSp4 : s4.stackSp = sPreFee.stackSp := hSpV.trans (hSpC.trans (h2Sp.trans h1Sp))
    have hMeta4 : SvmMetaEq sPreFee s4 := ((h1Meta.trans h2Meta).trans (subU64At_meta hSubC)).trans (subU64At_meta hSubV)
    have hCpiSpec := tokenTransferCheckedSigned_ok_A
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) liqFee
      (s4.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.decimals))
      TAG_DEX_VAULT (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
      (s4.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBump)) s4 sFee
      (by rw [hSp4]; have := hStPreFee.1; omega) (by rw [hSp4]; exact hStPreFee.2)
      ((hMeta4.1.trans hMetaPreFee.1).trans rfl) hS4Tok hS4Ne53
      ⟨hInfo5.1, by have := hInfo5.2.1; rw [hMax10k] at this; omega⟩ ⟨hInfo3.1, by have := hInfo3.2.1; rw [hMax10k] at this; omega⟩
      ⟨hInfo6.1, by have := hInfo6.2.1; rw [hMax10k] at this; omega⟩ ⟨hInfo5.1, by have := hInfo5.2.1; rw [hMax10k] at this; omega⟩
      (hDisj35.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))) hXfer
    rcases hCpiSpec with ⟨_, hStFee, hOwnV4, hOwnL4, hDLV4, hDLL4, hWrV4, hWrL4, hAmtLe4, hNoOv4, hVBal', hLBal', hCpiFr⟩
    have hSz35 : ∀ (j : Nat) (hj : j < metas.length) (hj35 : j = 3 ∨ j = 5)
        (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
        (hD88 : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 88 ∧
             spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 88),
        (c.acctOrEmpty (metas[j]'hj).key).data.size = SPL_TOKEN_SIZE.toNat := fun j hj hj35 hndj hD88 => by
      have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
      have hNW := hIj.2.1; rw [hMax10k] at hNW
      have h80 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) ABI.accDataLenOffset 80 (by omega) rfl
      have hAgree := hS4HdrPre j hj (by rcases hj35 with rfl | rfl <;> decide) (by rcases hj35 with rfl | rfl <;> decide)
        (by rcases hj35 with rfl | rfl <;> decide) hndj hD88
      have hDL : s4.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = 165 := by
        rcases hj35 with rfl | rfl; exact hDLL4; exact hDLV4
      have hDLPre : s4.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) =
          UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size :=
        (readU64_eq_of_mem_agree (by rw [h80]; omega) fun x hx =>
          hAgree x (by unfold inSpanNat at hx; unfold inSpan; rw [h80] at hx; have : (88 : UInt64).toNat = 88 := rfl; omega)).trans hIj.2.2.2.2.2.2.1
      rw [hDL] at hDLPre
      have hBj := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
      have hSz64 : UInt64.size = 2 ^ 64 := rfl
      have := congrArg UInt64.toNat hDLPre
      rw [UInt64.toNat_ofNat_of_lt' (by rw [hSz64]; omega)] at this
      exact this.symm.trans (by decide : (165 : UInt64).toNat = SPL_TOKEN_SIZE.toNat)
    have hSz3 := hSz35 3 h3 (Or.inl rfl) hnd3 hD_L88
    have hSz5 := hSz35 5 h5 (Or.inr rfl) hnd5 hD_S88
    have h253 : (88 + SPL_TOKEN_SIZE).toNat = 253 := by decide
    have hS4Pre3 : ∀ x, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (88 + SPL_TOKEN_SIZE) x → s4.mem x = sPre.mem x := fun x hx =>
      (hS4AgreeSpan _ _ hD_L.1 hD_L.2 x hx).trans (hPreFeeAgreeNonSettle 3 h3 hnd3 (by decide) (by decide) (by decide) x
        ⟨hx.1, by have := hx.2; omega⟩)
    have hS4Pre5 : ∀ x, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (88 + SPL_TOKEN_SIZE) x → s4.mem x = sPre.mem x := fun x hx =>
      (hS4AgreeSpan _ _ hD_S.1 hD_S.2 x hx).trans (hPreFeeAgreeNonSettle 5 h5 hnd5 (by decide) (by decide) (by decide) x
        ⟨hx.1, by have := hx.2; omega⟩)
    have hAgreeSlot : ∀ (j : Nat) (hj : j < metas.length) (hj35 : j = 3 ∨ j = 5)
        (_ : ∀ x, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + SPL_TOKEN_SIZE) x → s4.mem x = sPre.mem x),
        accOwner s4 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = accOwner sPre (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) ∧
        s4.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) =
          sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) ∧
        s4.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accIsWritableOffset) =
          sPre.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accIsWritableOffset) ∧
        s4.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) =
          sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) := by
      intro j hj hj35 hEqS
      have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj (by rcases hj35 with rfl | rfl; exact hnd3; exact hnd5)
      have hNW := hIj.2.1; rw [hMax10k] at hNW
      have h32n : (32 : UInt64).toNat = 32 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl; have h80n : ABI.accDataLenOffset.toNat = 80 := rfl
      have hOwnP := ownerPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
      have h80 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) ABI.accDataLenOffset 80 (by omega) rfl
      have h2 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) ABI.accIsWritableOffset 2 (by omega) rfl
      have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
      have h64 := ptr_add_nat (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) 64 64 (by omega) rfl
      have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = 165 := by rcases hj35 with rfl | rfl; exact hSz3; exact hSz5
      refine ⟨readPubkey_eq_of_mem_agree (by omega) fun x hx => hEqS x ⟨by unfold inSpanNat at hx; omega, by unfold inSpanNat at hx; omega⟩,
        readU64_eq_of_mem_agree (by omega) fun x hx => hEqS x ⟨by unfold inSpanNat at hx; omega, by unfold inSpanNat at hx; omega⟩,
        hEqS _ ⟨by omega, by omega⟩,
        readU64_eq_of_mem_agree (by omega) fun x hx => hEqS x ⟨by unfold inSpanNat at hx; omega, by unfold inSpanNat at hx; omega⟩⟩
    have hAg3 := hAgreeSlot 3 h3 (Or.inl rfl) hS4Pre3
    have hAg5 := hAgreeSlot 5 h5 (Or.inr rfl) hS4Pre5
    have hSubTok : ∀ (j : Nat) (hj : j < metas.length) (hj35 : j = 3 ∨ j = 5) (x : UInt64),
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) 65 x ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) 8 x ∨
        inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset) 8 x →
        inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + SPL_TOKEN_SIZE) x := fun j hj hj35 x hx => by
      have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj (by rcases hj35 with rfl | rfl; exact hnd3; exact hnd5)
      have hNW := hIj.2.1; rw [hMax10k] at hNW
      have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
      have h64 := ptr_add_nat (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) 64 64 (by omega) rfl
      have h72 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) ABI.accLamportsOffset 72 (by omega) rfl
      have h8n : (8 : UInt64).toNat = 8 := rfl; have h65n : (65 : UInt64).toNat = 65 := rfl
      rcases hx with h | h | h <;> unfold inSpan at h ⊢ <;> omega
    have hFeeFrame : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) 8 x →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) 8 x →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital) 8 x →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm) 8 x →
        ¬ inSpan (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.lockedMm) 8 x →
        (0 < liqFee.toNat →
          ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) 65 x ∧
          ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) 8 x ∧
          ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accLamportsOffset) 8 x ∧
          ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accLamportsOffset) 8 x) →
        sFee.mem x = sPreFee.mem x := fun x hx h1 h2 h3 h4 h5 h6 => by
      have ⟨hV1, hL1, hVL1, hLL1⟩ := h6 hFeePosN
      rw [hCpiFr x (by omega) hV1 hL1 hVL1 hLL1,
          hS4Out x (by rintro (h | h | h | h | h); exact h1 h; exact h2 h; exact h3 h; exact h4 h; exact h5 h)]
    have hFeeAgreeDF : ∀ x,
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size x ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size x →
        sFee.mem x = s4.mem x := fun x hx => by
      have hxLo : STACK_MEM_HI.toNat ≤ x.toNat := by
        rcases hx with h | h
        · have := hdV.1; have := h.1; omega
        · have := hfV.1; have := h.1; omega
      apply hCpiFr x hxLo
      · intro hV; have := hSubTok 5 h5 (Or.inr rfl) x (Or.inl hV)
        rcases hx with hd | hf; exact not_inSpan_of_spansDisjoint hD_S.1 this hd; exact not_inSpan_of_spansDisjoint hD_S.2 this hf
      · intro hL; have := hSubTok 3 h3 (Or.inl rfl) x (Or.inr (Or.inl hL))
        rcases hx with hd | hf; exact not_inSpan_of_spansDisjoint hD_L.1 this hd; exact not_inSpan_of_spansDisjoint hD_L.2 this hf
      · intro hV; have := hSubTok 5 h5 (Or.inr rfl) x (Or.inr (Or.inr hV))
        rcases hx with hd | hf; exact not_inSpan_of_spansDisjoint hD_S.1 this hd; exact not_inSpan_of_spansDisjoint hD_S.2 this hf
      · intro hL; have := hSubTok 3 h3 (Or.inl rfl) x (Or.inr (Or.inr hL))
        rcases hx with hd | hf; exact not_inSpan_of_spansDisjoint hD_L.1 this hd; exact not_inSpan_of_spansDisjoint hD_L.2 this hf
    have hFeeF_cap : (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital)).toNat =
        (s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital)).toNat :=
      congrArg UInt64.toNat <| readU64_eq_of_memEqRange (s1 := sFee) (s2 := s1) (hNW_F PflOff.capital (by decide)) fun x hx =>
        (hFeeAgreeDF x (Or.inr (hfV.inSpan_sub (by decide) hx))).trans <|
        (hMV x (spanValid_disj_other_acct hfV hdV (by decide) (by decide) (spansDisjoint_symm hDF) hx)).trans <|
        (hMC x (spanValid_disj_other_acct hfV hdV (by decide) (by decide) (spansDisjoint_symm hDF) hx)).trans <|
        h2Mem x (by rintro (h | h); exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by decide) hx); exact spanValid_field_disj hfV (by decide) (by decide) (by decide) hx h)
    have hFeeF_tot : (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm)).toNat =
        (s2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm)).toNat :=
      congrArg UInt64.toNat <| readU64_eq_of_memEqRange (s1 := sFee) (s2 := s2) (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
        (hFeeAgreeDF x (Or.inr (hfV.inSpan_sub (by decide) hx))).trans <|
        (hMV x (spanValid_disj_other_acct hfV hdV (by decide) (by decide) (spansDisjoint_symm hDF) hx)).trans <|
        hMC x (spanValid_disj_other_acct hfV hdV (by decide) (by decide) (spansDisjoint_symm hDF) hx)
    have hFeeD_cap : (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital)).toNat =
        (s3.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital)).toNat :=
      congrArg UInt64.toNat <| readU64_eq_of_memEqRange (s1 := sFee) (s2 := s3) (hNW_D DexOff.totalCapital (by decide)) fun x hx =>
        (hFeeAgreeDF x (Or.inl (hdV.inSpan_sub (by decide) hx))).trans <|
        hMV x (spanValid_field_disj hdV (by decide) (by decide) (by decide) hx)
    have hS2D_cap : s2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) =
        sPreFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) :=
      readU64_eq_of_memEqRange (s1 := s2) (s2 := sPreFee) (hNW_D DexOff.totalCapital (by decide)) fun x hx =>
        (h2Mem x (by rintro (h | h); exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) h)) (hdV.inSpan_sub (by decide) hx); exact spanValid_disj_other_acct hdV hfV (by decide) (by decide) hDF hx h)).trans <|
        h1Mem x (spanValid_disj_other_acct hdV hfV (by decide) (by decide) hDF hx)
    have hFeeD_val : (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance)).toNat =
        (s4.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance)).toNat :=
      congrArg UInt64.toNat <| readU64_eq_of_memEqRange (s1 := sFee) (s2 := s4) (hNW_D DexOff.vaultBalance (by decide)) fun x hx =>
        hFeeAgreeDF x (Or.inl (hdV.inSpan_sub (by decide) hx))
    have hS3D_val : s3.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) =
        sPreFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) :=
      readU64_eq_of_memEqRange (s1 := s3) (s2 := sPreFee) (hNW_D DexOff.vaultBalance (by decide)) fun x hx =>
        (hMC x (spanValid_field_disj hdV (by decide) (by decide) (by decide) hx)).trans <|
        (h2Mem x (by rintro (h | h); exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) h)) (hdV.inSpan_sub (by decide) hx); exact spanValid_disj_other_acct hdV hfV (by decide) (by decide) hDF hx h)).trans <|
        h1Mem x (spanValid_disj_other_acct hdV hfV (by decide) (by decide) hDF hx)
    have hSt4 : StackRoom s4 3500 := ⟨by rw [hSp4]; exact hStPreFee.1, by rw [hSp4]; exact hStPreFee.2⟩
    refine ⟨sFee, hStFee.room_after (need := 3052) hSt4, ?_, ?_, ?_, hFeeFrame, fun _ => ?_, hTail⟩
    · rw [hFeeF_cap, hFeeF_tot, ← hEqSetF PflOff.capital (by decide), ← hEqSetF PflOff.totalLockedMm (by decide)]; omega
    · rw [hFeeD_cap, ← hEqSetD DexOff.totalCapital (by decide), ← hS2D_cap]; exact hDC3
    · rw [hFeeD_val, ← hEqSetD DexOff.vaultBalance (by decide), ← hS3D_val]; exact hDV4
    · rw [hAg3.1] at hOwnL4; rw [hAg5.1] at hOwnV4
      rw [hAg3.2.1] at hDLL4; rw [hAg5.2.1] at hDLV4
      rw [hAg3.2.2.1] at hWrL4; rw [hAg5.2.2.1] at hWrV4
      rw [hAg3.2.2.2] at hLBal' hNoOv4; rw [hAg5.2.2.2] at hVBal' hAmtLe4
      exact ⟨hOwnL4, hOwnV4, hDLL4, hDLV4, hWrL4, hWrV4, hLBal', hVBal', hAmtLe4, hNoOv4⟩
  · have hFee0 : liqFee.toNat = 0 := by have : ¬ 0 < liqFee.toNat := fun h => hFeeZero (UInt64.lt_iff_toNat_lt.mpr h); omega
    refine ⟨sPreFee, hStPreFee.mono (by omega), ?_, ?_, ?_, fun _ _ _ _ _ _ _ _ => rfl, fun h => absurd h (by omega), hSkip⟩
    · rw [hFee0, hEqSetF PflOff.capital (by decide), hEqSetF PflOff.totalLockedMm (by decide)]; omega
    · rw [hFee0, hEqSetD DexOff.totalCapital (by decide)]; omega
    · rw [hFee0, hEqSetD DexOff.vaultBalance (by decide)]; omega

private theorem op12_mode1_step
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hB : AgaveTxBounds c metas signers ix)
    (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length)
    (h3 : 3 < metas.length) (h5 : 5 < metas.length) (h6 : 6 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false)
    (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false)
    (hnd6 : ((txAccSpecs c metas signers)[6]'(by rw [txAccSpecs_length]; exact h6)).isDup = false)
    (hOr0 : (c.acctOrEmpty (metas[0]'h0).key).data.size = DexOff.size.toNat)
    (hOr1 : (c.acctOrEmpty (metas[1]'h1).key).data.size = MktOff.size.toNat)
    (hOr2 : (c.acctOrEmpty (metas[2]'h2).key).data.size = PflOff.size.toNat)
    (slotIdxU curSlot rawB rawClose shortfall liqFee freshCtx mid : UInt64) (side : UInt8)
    (hSlotLt : slotIdxU.toNat < MAX_LEGS.toNat)
    (sFee sPost : SvmState)
    (hSpFee : StackRoom sFee 3052)
    (hFeeRaw : sFee.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis) = rawB)
    (hFeeAgreeGe6 : ∀ x : UInt64, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat ≤ x.toNat →
      sFee.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hFeeKey0 : readPubkey sFee (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) =
      readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)))
    (hFeeSpl : 0 < liqFee.toNat →
      (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) = 165 ∧
      (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset) = 165)
    (hTail : ((do
      SolanaM.require (shortfall == 0) PErr.insufficientMargin
      SolanaM.require (UInt64.ofNat (txAccSpecs c metas signers).length >= 9) Err.notEnoughAccountKeys
      let liqPfl ← AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6)
      let liqOwner ← AccountView.nextCursor liqPfl
      Program.requireNonDup liqPfl; Program.requireNonDup liqOwner
      Program.requireSigner liqOwner; Program.requireWritable liqPfl
      Program.requireKeyNe (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
      Program.checkOwnedMagic liqPfl (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) PflOff.size MAGIC_PORTFOLIO
      let lData := AccountView.dataPtr liqPfl
      Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) (lData + PflOff.dex) PErr.dexMismatch
      Program.requireKeyEq (AccountView.keyPtr liqOwner) (lData + PflOff.owner) PErr.ownerMismatch
      let oiSide ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
        (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)
      SolanaM.require (oiSide > 0) PErr.adlHaircutActive
      let liqSlot ← Program.findOrAllocLegSlot lData (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) mid
      let liqLp := Program.legPtrAt lData liqSlot
      let liqSide ← loadU8 liqLp LegOff.side
      SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
      let _ ← Program.settleAndRefreshLeg (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) lData liqSlot curSlot false
      Program.creditLegRaw (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) lData liqSlot side rawClose curSlot
      Program.requirePortfolioIm lData freshCtx curSlot
      Program.debitLegRaw (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU rawClose curSlot
      Program.freeLegIfEmpty (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU) : SolanaM Unit) sFee = .ok () sPost) :
    let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
    let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
    let lp := Program.legPtrAt fData slotIdxU
    ∃ (sMid : SvmState),
      (sMid.readU64 (fData + PflOff.capital)).toNat + (sMid.readU64 (fData + PflOff.totalLockedMm)).toNat =
        (sFee.readU64 (fData + PflOff.capital)).toNat + (sFee.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      sMid.readU64 (lp + LegOff.rawBasis) = rawB ∧
      (0 < liqFee.toNat →
        sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) =
          sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) ∧
        sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) =
          sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) ∧
        (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat ≤ x.toNat →
          x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)).toNat → sMid.mem x = sFee.mem x) ∧
        (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat ≤ x.toNat →
          x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)).toNat → sMid.mem x = sFee.mem x) ∧
        sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) =
          sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) ∧
        sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset) =
          sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset)) ∧
      (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2).toNat ≤ x.toNat → x.toNat < fData.toNat → sMid.mem x = sFee.mem x) ∧
      sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + ABI.accDataLenOffset) =
        sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + ABI.accDataLenOffset) ∧
      StackRoom sMid 50 ∧
      shortfall = 0 ∧
      (do Program.debitLegRaw mData fData slotIdxU rawClose curSlot; Program.freeLegIfEmpty fData slotIdxU) sMid = .ok () sPost := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hv := hB.valid_input df.percProgId
  have hInfo0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hInfo1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hInfo2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hInfo6 := serializeTx_slot_info c metas signers ix df.percProgId hB h6 hnd6
  have hMax10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDexSz : DexOff.size.toNat = 136 := rfl
  have hMktSz : MktOff.size.toNat = 464 := rfl
  have hPflSz : PflOff.size.toNat = 976 := rfl
  have hSpS : SPL_TOKEN_SIZE.toNat = 165 := rfl
  have hDP0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hInfo0.2.1; rw [hMax10k] at this; omega)
  have hDP1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hInfo1.2.1; rw [hMax10k] at this; omega)
  have hDP2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := hInfo2.2.1; rw [hMax10k] at this; omega)
  have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h64Sz : UInt64.size = 2 ^ 64 := rfl
  have hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) :=
    ⟨by rw [hDP0]; have := hInfo0.1; omega, by rw [hDP0]; have := hInfo0.2.1; rw [hOr0, hMax10k] at this; omega⟩
  have hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) :=
    ⟨by rw [hDP1]; have := hInfo1.1; omega, by rw [hDP1]; have := hInfo1.2.1; rw [hOr1, hMax10k] at this; omega⟩
  have hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) :=
    ⟨by rw [hDP2]; have := hInfo2.1; omega, by rw [hDP2]; have := hInfo2.2.1; rw [hOr2, hMax10k] at this; omega⟩
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have hNW_F := fun o ho => (hfV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  have hNW_L := fun o ho => (hLpV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  have hDM := slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr0]; exact Nat.le_refl _) (by rw [hOr1]; exact Nat.le_refl _)
  rcases bind_require_ok hTail with ⟨hSf0B, hTail⟩; have hSf0 : shortfall = 0 := beq_iff_eq.mp hSf0B
  rcases bind_require_ok hTail with ⟨hN9B, hTail⟩
  have hN9 : 9 ≤ metas.length := by
    have hGe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hN9B)
    rw [UInt64.toNat_ofNat_of_lt' (by rw [txAccSpecs_length]; have := hB.1; omega), txAccSpecs_length] at hGe; exact hGe
  have h7 : 7 < metas.length := by omega
  rcases bind_pureM_ok (PureM.nextCursor _) hTail with ⟨liqPfl, hNxt7, hTail⟩
  have hLiqPflEq : liqPfl = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7 := by
    have hN6 := (nextCursor_ok_iff _ _ _ _).mp (hv.nextCursor_at (k := 6) (by rw [txAccSpecs_length]; exact h6))
    rw [nextCursor_ok_iff] at hNxt7; rcases hNxt7 with ⟨_, hCur7⟩
    have hM : sFee.readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) = sPre.readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) :=
      hFeeAgreeGe6 _ (Nat.le_refl _)
    have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6 + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat + 80 :=
      ptr_add_nat ABI.accDataLenOffset 80 (by have := hInfo6.2.1; omega) rfl
    have hDL : sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6 + ABI.accDataLenOffset) =
        sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6 + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_agree (by rw [h80]; have := hInfo6.2.1; omega) fun x hx =>
        hFeeAgreeGe6 x (by unfold inSpanNat at hx; rw [h80] at hx; omega)
    dsimp only [sPre] at hM hDL; rw [hCur7, hM, hDL]; exact hN6.2.symm
  subst hLiqPflEq
  rcases bind_pureM_ok (PureM.nextCursor _) hTail with ⟨liqOwner, _, hTail⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hTail with ⟨_, hNd7, hTail⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hTail with ⟨_, _, hTail⟩
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hTail with ⟨_, _, hTail⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hTail with ⟨_, _, hTail⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hTail with ⟨_, _, hTail⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hTail with ⟨_, hChk7, hTail⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hTail with ⟨_, hDex7, hTail⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hTail with ⟨_, _, hTail⟩
  have hTail := bind_loadU64_ok hTail
  rcases bind_require_ok hTail with ⟨_, hTail⟩
  have hnd7 : ((txAccSpecs c metas signers)[7]'(by rw [txAccSpecs_length]; exact h7)).isDup = false :=
    nonDup_of_marker_on_validInput hv (by rw [txAccSpecs_length]; exact h7)
      (by have := ((prog_requireNonDup_ok_iff ..).mp hNd7).1; change sFee.mem _ = 0xFF at this; rw [hFeeAgreeGe6 _ (accPtr_le_mono_of_valid hv (by show 6 ≤ 7; omega) (by rw [txAccSpecs_length]; omega))] at this; exact this)
  have hP7Le := accPtr_le_mono_of_valid hv (by show 6 ≤ 7; omega) (by rw [txAccSpecs_length]; exact h7)
  have hInfo7 := serializeTx_slot_info c metas signers ix df.percProgId hB h7 hnd7
  have hDP7 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) (by have := hInfo7.2.1; rw [hMax10k] at this; omega)
  have hChk7Pre : Program.checkOwnedMagic (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) PflOff.size MAGIC_PORTFOLIO sPre = .ok () sPre := by
    have hP7Sz : sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7 + ABI.accDataLenOffset) = PflOff.size := by
      rcases (prog_checkOwnedMagic_ok_iff ..).mp hChk7 with ⟨_, hL7, _, _⟩
      have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7 + ABI.accDataLenOffset).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7).toNat + 80 :=
        ptr_add_nat ABI.accDataLenOffset 80 (by have := hInfo7.2.1; omega) rfl
      rw [← hL7]; symm; exact readU64_eq_of_mem_agree (by rw [h80]; have := hInfo7.2.1; omega) fun x hx =>
        hFeeAgreeGe6 x (by unfold inSpanNat at hx; rw [h80] at hx; omega)
    rcases (prog_checkOwnedMagic_ok_iff ..).mp hChk7 with ⟨hO7, _, hM7, _⟩
    rw [prog_checkOwnedMagic_ok_iff]
    refine ⟨?_, hP7Sz, ?_, rfl⟩
    · have hK := ownerPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) (by have := hInfo7.2.1; omega)
      have hIxB := ixPtr_bounds (progId := df.percProgId) hB
      have hIxLt64 : ix.size < 2 ^ 64 := by have := hB.2.2; omega
      have hIxU : (UInt64.ofNat ix.size).toNat = ix.size := UInt64.toNat_ofNat_of_lt' hIxLt64
      have hIxp : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size).toNat + 32 ≤ 2 ^ 64 := by
        rw [u64_add_toNat_noWrap (by rw [hIxU]; omega), hIxU]; omega
      have hIxP7 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat ≤
          (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size).toNat := by
        have hP6 := hv.accPtr_toNat (show 6 ≤ (txAccSpecs c metas signers).length by rw [txAccSpecs_length]; omega)
        have hAP := hv.accPtr_toNat (Nat.le_refl (txAccSpecs c metas signers).length)
        have hAP' : afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) =
            accPtr ACC_MEM_LO (txAccSpecs c metas signers) (txAccSpecs c metas signers).length := rfl
        have hMono := accOffsetNat_mono (accs := txAccSpecs c metas signers) (i := 6) (j := (txAccSpecs c metas signers).length) (by rw [txAccSpecs_length]; omega) (Nat.le_refl _)
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hP6Le : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat ≤
            (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat := by
          rw [hAP', hAP]; omega
        have hNo1 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat + 8 < 2 ^ 64 := by
          have hTot : totalAccsBytes (txAccSpecs c metas signers) =
              accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length := rfl
          rw [hAP', hAP, ← hTot]; have := hB.2.2; omega
        have hNo2 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat + (UInt64.ofNat ix.size).toNat < 2 ^ 64 := by
          have hTot : totalAccsBytes (txAccSpecs c metas signers) =
              accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length := rfl
          rw [u64_add_toNat_noWrap hNo1, hIxU, hAP', hAP, ← hTot]; have := hB.2.2; omega
        rw [u64_add_toNat_noWrap hNo2, u64_add_toNat_noWrap hNo1]
        omega
      have hAO : accOwner sFee (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) =
          accOwner sPre (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) :=
        readPubkey_eq_of_mem_agree (by rw [hK]; have := hInfo7.2.1; omega) fun x hx =>
          hFeeAgreeGe6 x (by unfold inSpanNat at hx; rw [hK] at hx; omega)
      have hPI : readPubkey sFee (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) =
          readPubkey sPre (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) :=
        readPubkey_eq_of_mem_agree hIxp fun x hx => hFeeAgreeGe6 x (by unfold inSpanNat at hx; omega)
      rw [← hAO, ← hPI]; exact hO7
    · rw [← hM7]; symm
      exact readU32_eq_of_mem_agree (by rw [u64_add_0, hDP7]; have := hInfo7.2.1; omega) fun x hx =>
        hFeeAgreeGe6 x (by unfold inSpanNat at hx; rw [u64_add_0, hDP7] at hx; omega)
  have hDex7Pre : Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) + PflOff.dex) PErr.dexMismatch sPre = .ok () sPre := by
    rw [prog_requireKeyEq_ok_iff]; refine ⟨?_, rfl⟩
    have hEq := ((prog_requireKeyEq_ok_iff _ _ _ sFee sFee).mp hDex7).1
    have hP24 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) + PflOff.dex).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7).toNat + 112 := by
      rw [u64_add_toNat_noWrap (by have := hInfo7.2.1; have : PflOff.dex.toNat = 24 := rfl; omega), hDP7]; rfl
    rw [← hFeeKey0, hEq]; symm
    exact readPubkey_eq_of_mem_agree (by rw [hP24]; have := hInfo7.2.1; omega) fun x hx =>
      (hFeeAgreeGe6 x (by unfold inSpanNat at hx; rw [hP24] at hx; omega)).symm
  obtain ⟨lAcct1, hl1, hlLive, _, (hlSpan : _), _, _, _⟩ := Spec.requirePflAcct_ok rfl hB h0 h7 hnd0 hnd7 hChk7Pre hDex7Pre
  have hlV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) := ⟨hlSpan.1, hlSpan.2⟩
  have hOr7 : c.acctOrEmpty (metas[7]'h7).key = lAcct1 := by unfold Chain.acctOrEmpty; rw [hl1]
  have hDisjDL := slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h7 (by omega) hnd0 hnd7 (by rw [hOr0, hDexSz]; exact Nat.le_refl _) (by rw [hOr7, hlLive.2.1]; exact Nat.le_refl _)
  have hDisjML := slot_dataPtr_disjoint (progId := df.percProgId) hB h1 h7 (by omega) hnd1 hnd7 (by rw [hOr1, hMktSz]; exact Nat.le_refl _) (by rw [hOr7, hlLive.2.1]; exact Nat.le_refl _)
  have hDisjFL := slot_dataPtr_disjoint (progId := df.percProgId) hB h2 h7 (by omega) hnd2 hnd7 (by rw [hOr2, hPflSz]; exact Nat.le_refl _) (by rw [hOr7, hlLive.2.1]; exact Nat.le_refl _)
  let lData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨liqSlot, sAl, hAl, hTail⟩
  have ⟨hLSlotLt, hSpAl, hMAl⟩ := findOrAllocLegSlot_spec lData (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
    mid liqSlot sFee sAl hlV hAl
  have hTail := bind_loadU8_ok hTail
  rcases bind_require_ok hTail with ⟨_, hTail⟩
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, sSet2, hSet2, hTail⟩
  have hSpAlR : StackRoom sAl 400 := ⟨by rw [hSpAl]; have := hSpFee.1; omega, by rw [hSpAl]; exact hSpFee.2⟩
  have hSet2S := kernel_settleAndRefreshLeg_spec (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) lData liqSlot curSlot _ false sAl sSet2
    hdV hmV hlV hLSlotLt hDM hDisjDL hDisjML (hSpAlR.mono (by omega)) hSet2
  have hSpSet2 : StackRoom sSet2 344 := hSet2S.2.1.room_after (need := 344) hSpAlR
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, sCred, hCred, hTail⟩
  have hCredS := kernel_creditLegRaw_spec (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
    lData liqSlot side rawClose curSlot sSet2 sCred hmV hlV hLSlotLt hDisjML (hSpSet2.mono (by omega)) hCred
  have hSpCred : StackRoom sCred 304 := hCredS.2.1.room_after (need := 304) hSpSet2
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, sMid, hIm, hTail⟩
  have hImS := kernel_requirePortfolioIm_spec lData freshCtx curSlot sCred sMid hlV (hSpCred.mono (by omega)) hIm
  have hSpMid : StackRoom sMid 50 := (hImS.2.1.room_after (need := 50) (hSpCred.mono (by omega)))
  have hNotL_in_F : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (88 + PflOff.size.toNat) x → sMid.mem x = sFee.mem x := by
    intro x hx
    have hxLo : STACK_MEM_HI.toNat ≤ x.toNat := by have := hInfo2.1; unfold inSpanNat at hx; omega
    have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := by omega
    have hD02 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 h2 (by decide) hnd0 hnd2
    have hD12 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 h2 (by decide) hnd1 hnd2
    have hD72 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h2 h7 (by decide) hnd2 hnd7
    have hNotSet2 : ¬ MemStackOr (SettleRefreshFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) lData liqSlot false) x := fun h => h.elim hxSt fun hS => by
      rcases settleRefreshFootprint_sub hdV hmV hlV hLSlotLt hS with h | h | h
      · unfold inSpanNat at hx; unfold inSpan at h; rw [hOr0, hDexSz] at hD02; rw [hDP0] at h; omega
      · unfold inSpanNat at hx; unfold inSpan at h; rw [hOr1, hMktSz] at hD12; rw [hDP1] at h; omega
      · unfold inSpanNat at hx; unfold inSpan at h; rw [hOr2, hPflSz] at hD72; rw [hDP7] at h; omega
    have hNotCred : ¬ MemStackOr (LegRawFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) lData liqSlot) x :=
      fun h => h.elim hxSt fun hL => by
        rcases hL with h | h | h | h | h | h
        · have := hmV.inSpan_sub (by decide) h; unfold inSpanNat at hx; unfold inSpan at this; rw [hOr1, hMktSz] at hD12; rw [hDP1] at this; omega
        · have := hlV.inSpan_sub (by decide) h; unfold inSpanNat at hx; unfold inSpan at this; rw [hOr2, hPflSz] at hD72; rw [hDP7] at this; omega
        · have := hlV.inSpan_sub (by decide) h; unfold inSpanNat at hx; unfold inSpan at this; rw [hOr2, hPflSz] at hD72; rw [hDP7] at this; omega
        · have := hlV.inSpan_sub (by decide) h; unfold inSpanNat at hx; unfold inSpan at this; rw [hOr2, hPflSz] at hD72; rw [hDP7] at this; omega
        · have := hlV.inSpan_sub (by decide) h; unfold inSpanNat at hx; unfold inSpan at this; rw [hOr2, hPflSz] at hD72; rw [hDP7] at this; omega
        · have := legPtrAt_inSpan_pfl hlV hLSlotLt h; unfold inSpanNat at hx; unfold inSpan at this; rw [hOr2, hPflSz] at hD72; rw [hDP7] at this; omega
    have hNotAl : ¬ inSpan (Program.legPtrAt lData liqSlot) PflOff.legStride x := fun h => by
      have := legPtrAt_inSpan_pfl hlV hLSlotLt h; unfold inSpanNat at hx; unfold inSpan at this; rw [hOr2, hPflSz] at hD72; rw [hDP7] at this; omega
    rw [hImS.1 x hxSt, hCredS.1 x hNotCred, hSet2S.1 x hNotSet2, hMAl x hNotAl]
  have hNotTok35 : 0 < liqFee.toNat → ∀ (j : Nat) (hj : j < metas.length), j = 3 ∨ j = 5 →
      ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + SPL_TOKEN_SIZE.toNat) x → sMid.mem x = sFee.mem x := fun _ j hj hj35 x hx => by
    have hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false := by
      rcases hj35 with rfl | rfl; exact hnd3; exact hnd5
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
    have hxLo : STACK_MEM_HI.toNat ≤ x.toNat := by have := hIj.1; unfold inSpanNat at hx; omega
    have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := by omega
    have hD0j := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 hj (by omega) hnd0 hndj
    have hD1j := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 hj (by omega) hnd1 hndj
    have hD7j := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj h7 (by omega) hndj hnd7
    have hOrJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = SPL_TOKEN_SIZE.toNat := by
      have := hFeeSpl (by assumption)
      have hDLJ : sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = 165 := by
        rcases hj35 with rfl | rfl; exact this.1; exact this.2
      have hBj := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
      have := congrArg UInt64.toNat (hIj.2.2.2.2.2.2.1.symm.trans hDLJ)
      rw [UInt64.toNat_ofNat_of_lt' (by rw [h64Sz]; omega)] at this; exact this
    have hNotSet2 : ¬ MemStackOr (SettleRefreshFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) lData liqSlot false) x := fun h => h.elim hxSt fun hS => by
      rcases settleRefreshFootprint_sub hdV hmV hlV hLSlotLt hS with h | h | h
      · unfold inSpanNat at hx; unfold inSpan at h; rw [hOr0, hDexSz] at hD0j; rw [hDP0] at h; omega
      · unfold inSpanNat at hx; unfold inSpan at h; rw [hOr1, hMktSz] at hD1j; rw [hDP1] at h; omega
      · unfold inSpanNat at hx; unfold inSpan at h; rw [hOrJ] at hD7j; rw [hDP7] at h; omega
    have hNotCred : ¬ MemStackOr (LegRawFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) lData liqSlot) x :=
      fun h => h.elim hxSt fun hL => by
        rcases hL with h | h | h | h | h | h
        · have := hmV.inSpan_sub (by decide) h; unfold inSpanNat at hx; unfold inSpan at this; rw [hOr1, hMktSz] at hD1j; rw [hDP1] at this; omega
        · have := hlV.inSpan_sub (by decide) h; unfold inSpanNat at hx; unfold inSpan at this; rw [hOrJ] at hD7j; rw [hDP7] at this; omega
        · have := hlV.inSpan_sub (by decide) h; unfold inSpanNat at hx; unfold inSpan at this; rw [hOrJ] at hD7j; rw [hDP7] at this; omega
        · have := hlV.inSpan_sub (by decide) h; unfold inSpanNat at hx; unfold inSpan at this; rw [hOrJ] at hD7j; rw [hDP7] at this; omega
        · have := hlV.inSpan_sub (by decide) h; unfold inSpanNat at hx; unfold inSpan at this; rw [hOrJ] at hD7j; rw [hDP7] at this; omega
        · have := legPtrAt_inSpan_pfl hlV hLSlotLt h; unfold inSpanNat at hx; unfold inSpan at this; rw [hOrJ] at hD7j; rw [hDP7] at this; omega
    have hNotAl : ¬ inSpan (Program.legPtrAt lData liqSlot) PflOff.legStride x := fun h => by
      have := legPtrAt_inSpan_pfl hlV hLSlotLt h; unfold inSpanNat at hx; unfold inSpan at this; rw [hOrJ] at hD7j; rw [hDP7] at this; omega
    rw [hImS.1 x hxSt, hCredS.1 x hNotCred, hSet2S.1 x hNotSet2, hMAl x hNotAl]
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hPflEq88 : ∀ (o : UInt64), o.toNat + 8 ≤ PflOff.size.toNat →
      sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + o) =
        sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + o) := fun o ho =>
    readU64_eq_of_mem_agree (hNW_F o ho) fun x hx => hNotL_in_F x (by
      have hSub := hfV.inSpan_sub ho ⟨hx.1, by rw [h8n]; exact hx.2⟩
      unfold inSpan at hSub; unfold inSpanNat; rw [hDP2] at hSub; omega)
  have h80_2 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) ABI.accDataLenOffset 80 (by have := hInfo2.2.1; rw [hOr2, hPflSz, hMax10k] at this; omega) rfl
  refine ⟨sMid, by rw [hPflEq88 PflOff.capital (by decide), hPflEq88 PflOff.totalLockedMm (by decide)],
    by rw [readU64_eq_of_mem_agree (hNW_L LegOff.rawBasis (by decide)) fun x hx => hNotL_in_F x (by
      have hSub := legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (off := LegOff.rawBasis) (w := 8) (by decide) ⟨hx.1, by rw [h8n]; exact hx.2⟩)
      unfold inSpan at hSub; unfold inSpanNat; rw [hDP2] at hSub; omega), hFeeRaw],
    fun hFeeP => ?_,
    fun x hLo hHi => hNotL_in_F x ⟨hLo, by omega⟩,
    readU64_eq_of_mem_agree (by rw [h80_2]; have := hInfo2.2.1; rw [hOr2, hPflSz, hMax10k] at this; omega) fun x hx =>
      hNotL_in_F x ⟨by unfold inSpanNat at hx; rw [h80_2] at hx; omega, by unfold inSpanNat at hx; rw [h80_2] at hx; omega⟩,
    hSpMid, hSf0, hTail⟩
  have hTokS : ∀ (j : Nat) (hj : j < metas.length) (hj35 : j = 3 ∨ j = 5),
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      sMid.readU64 (AccountView.dataPtr p + 64) = sFee.readU64 (AccountView.dataPtr p + 64) ∧
      (∀ x, p.toNat ≤ x.toNat → x.toNat < (AccountView.dataPtr p).toNat → sMid.mem x = sFee.mem x) ∧
      sMid.readU64 (p + ABI.accDataLenOffset) = sFee.readU64 (p + ABI.accDataLenOffset) := fun j hj hj35 => by
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj (by rcases hj35 with rfl | rfl; exact hnd3; exact hnd5)
    have hOrJ' : (c.acctOrEmpty (metas[j]'hj).key).data.size = SPL_TOKEN_SIZE.toNat := by
      have := hFeeSpl hFeeP
      have hDLJ : sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = 165 := by
        rcases hj35 with rfl | rfl; exact this.1; exact this.2
      have hBj := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
      have := congrArg UInt64.toNat (hIj.2.2.2.2.2.2.1.symm.trans hDLJ)
      rw [UInt64.toNat_ofNat_of_lt' (by rw [h64Sz]; omega)] at this; exact this
    have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; rw [hOrJ', hSpS, hMax10k] at this; omega)
    have h80 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) ABI.accDataLenOffset 80 (by have := hIj.2.1; rw [hOrJ', hSpS, hMax10k] at this; omega) rfl
    have h64 := ptr_add_nat (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) 64 64 (by have := hIj.2.1; rw [hOrJ', hSpS, hMax10k] at this; omega) rfl
    refine ⟨readU64_eq_of_mem_agree (by rw [h64]; have := hIj.2.1; rw [hOrJ', hSpS, hMax10k] at this; omega) fun x hx =>
        hNotTok35 hFeeP j hj hj35 x ⟨by unfold inSpanNat at hx; rw [h64] at hx; omega, by unfold inSpanNat at hx; rw [h64] at hx; omega⟩,
      fun x hLo hHi => hNotTok35 hFeeP j hj hj35 x ⟨hLo, by omega⟩,
      readU64_eq_of_mem_agree (by rw [h80]; have := hIj.2.1; rw [hOrJ', hSpS, hMax10k] at this; omega) fun x hx =>
        hNotTok35 hFeeP j hj hj35 x ⟨by unfold inSpanNat at hx; rw [h80] at hx; omega, by unfold inSpanNat at hx; rw [h80] at hx; omega⟩⟩
  exact ⟨(hTokS 3 h3 (Or.inl rfl)).1, (hTokS 5 h5 (Or.inr rfl)).1,
    (hTokS 3 h3 (Or.inl rfl)).2.1, (hTokS 5 h5 (Or.inr rfl)).2.1,
    (hTokS 3 h3 (Or.inl rfl)).2.2, (hTokS 5 h5 (Or.inr rfl)).2.2⟩

private theorem op12_mode0_step
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hB : AgaveTxBounds c metas signers ix)
    (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length)
    (h3 : 3 < metas.length) (h5 : 5 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false)
    (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false)
    (hOr0 : (c.acctOrEmpty (metas[0]'h0).key).data.size = DexOff.size.toNat)
    (hOr1 : (c.acctOrEmpty (metas[1]'h1).key).data.size = MktOff.size.toNat)
    (hOr2 : (c.acctOrEmpty (metas[2]'h2).key).data.size = PflOff.size.toNat)
    (slotIdxU curSlot rawB rawClose liqFee : UInt64) (side : UInt8)
    (hSlotLt : slotIdxU.toNat < MAX_LEGS.toNat)
    (sFee sPost : SvmState)
    (hSpFee : StackRoom sFee 3052)
    (hFeeRaw : sFee.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis) = rawB)
    (hFeeSpl : 0 < liqFee.toNat →
      (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) = 165 ∧
      (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset) = 165)
    (hTail : ((do
      if (← loadU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.status) == STATUS_WINDDOWN then
        if side == SIDE_LONG then
          Program.closeSingleLegSide (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.oiLong MktOff.rawBasisLong MktOff.adlLong rawClose true
        else
          Program.closeSingleLegSide (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.oiShort MktOff.rawBasisShort MktOff.adlShort rawClose true
      else do
        let oiL ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.oiLong
        let oiS ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.oiShort
        let rL ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.rawBasisLong
        let rS ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.rawBasisShort
        let minOi := if oiL < oiS then oiL else oiS
        let oiSide := if side == SIDE_LONG then oiL else oiS
        let rawSide := if side == SIDE_LONG then rL else rS
        let effProp ← Program.proportionalOiForRawU64 rawClose oiSide rawSide
        let mut eff := if effProp < minOi then effProp else minOi
        let rL' ← checkedSub64 rL (if side == SIDE_LONG then rawClose else 0)
        let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
        if eff < minOi then
          let remOi := minOi - eff
          if (rL' > 0 && (← Program.deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← Program.deriveAdlU64 remOi rS') == 0) then
            eff := minOi
        let oiL' := oiL - eff
        let oiS' := oiS - eff
        SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
        storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.oiLong oiL'
        storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.oiShort oiS'
        storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.rawBasisLong rL'
        storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.rawBasisShort rS'
        storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.adlLong (← Program.deriveAdlU64 oiL' rL')
        storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
      Program.debitLegRaw (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU rawClose curSlot
      Program.freeLegIfEmpty (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU) : SolanaM Unit) sFee = .ok () sPost) :
    let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
    let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
    let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
    let lp := Program.legPtrAt fData slotIdxU
    ∃ (sMid : SvmState),
      (sMid.readU64 (fData + PflOff.capital)).toNat + (sMid.readU64 (fData + PflOff.totalLockedMm)).toNat =
        (sFee.readU64 (fData + PflOff.capital)).toNat + (sFee.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      sMid.readU64 (lp + LegOff.rawBasis) = rawB ∧
      sMid.readU64 (dData + DexOff.totalCapital) = sFee.readU64 (dData + DexOff.totalCapital) ∧
      sMid.readU64 (dData + DexOff.vaultBalance) = sFee.readU64 (dData + DexOff.vaultBalance) ∧
      sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset) =
        sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset) ∧
      (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat ≤ x.toNat → x.toNat < dData.toNat → sMid.mem x = sFee.mem x) ∧
      (0 < liqFee.toNat →
        sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) =
          sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) ∧
        sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) =
          sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) ∧
        (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat ≤ x.toNat →
          x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)).toNat → sMid.mem x = sFee.mem x) ∧
        (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat ≤ x.toNat →
          x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)).toNat → sMid.mem x = sFee.mem x) ∧
        sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) =
          sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) ∧
        sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset) =
          sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset)) ∧
      (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2).toNat ≤ x.toNat → x.toNat < fData.toNat → sMid.mem x = sFee.mem x) ∧
      sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + ABI.accDataLenOffset) =
        sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + ABI.accDataLenOffset) ∧
      StackRoom sMid 50 ∧
      (do Program.debitLegRaw mData fData slotIdxU rawClose curSlot; Program.freeLegIfEmpty fData slotIdxU) sMid = .ok () sPost := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
  let lp := Program.legPtrAt fData slotIdxU
  have hInfo0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hInfo1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hInfo2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hMax10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDexSz : DexOff.size.toNat = 136 := rfl
  have hMktSz : MktOff.size.toNat = 464 := rfl
  have hPflSz : PflOff.size.toNat = 976 := rfl
  have hDP0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hInfo0.2.1; rw [hMax10k] at this; omega)
  have hDP1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hInfo1.2.1; rw [hMax10k] at this; omega)
  have hDP2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := hInfo2.2.1; rw [hMax10k] at this; omega)
  have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hdV : DexPtrValid dData :=
    ⟨by dsimp only [dData]; rw [hDP0]; have := hInfo0.1; omega, by dsimp only [dData]; rw [hDP0]; have := hInfo0.2.1; rw [hOr0, hMax10k] at this; omega⟩
  have hmV : MktPtrValid mData :=
    ⟨by dsimp only [mData]; rw [hDP1]; have := hInfo1.1; omega, by dsimp only [mData]; rw [hDP1]; have := hInfo1.2.1; rw [hOr1, hMax10k] at this; omega⟩
  have hfV : PflPtrValid fData :=
    ⟨by dsimp only [fData]; rw [hDP2]; have := hInfo2.1; omega, by dsimp only [fData]; rw [hDP2]; have := hInfo2.2.1; rw [hOr2, hMax10k] at this; omega⟩
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have hNW_L := fun o ho => (hLpV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  have hDM : spansDisjoint dData DexOff.size mData MktOff.size :=
    slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr0]; exact Nat.le_refl _) (by rw [hOr1]; exact Nat.le_refl _)
  have hMF : spansDisjoint mData MktOff.size fData PflOff.size :=
    slot_dataPtr_disjoint (progId := df.percProgId) hB h1 h2 (by omega) hnd1 hnd2 (by rw [hOr1]; exact Nat.le_refl _) (by rw [hOr2]; exact Nat.le_refl _)
  have hM0W : ∃ sMid : SvmState,
      memEqOutside sMid.mem sFee.mem (MemStackOr (fun x => inSpan mData MktOff.size x)) ∧
      StackRoom sMid 50 ∧
      (do Program.debitLegRaw mData fData slotIdxU rawClose curSlot; Program.freeLegIfEmpty fData slotIdxU) sMid = .ok () sPost := by
    have hPropSpec : ∀ (oiS rS ret : UInt64) (st st' : SvmState), StackRoom st 8 →
        Program.proportionalOiForRawU64 rawClose oiS rS st = .ok ret st' →
        AccMemUnchanged st st' ∧ StackStep st st' 8 := fun oiS rS ret st st' hSpS hP => by
      unfold Program.proportionalOiForRawU64 at hP
      rcases ite_sol_cases hP with h0' | h1'
      · rw [pure_ok_iff] at h0'; rw [h0'.2]; exact ⟨AccMemUnchanged.refl _, StackStep.refl _ _⟩
      · rcases ite_sol_cases h1' with hE | hM
        · rw [pure_ok_iff] at hE; rw [hE.2]; exact ⟨AccMemUnchanged.refl _, StackStep.refl _ _⟩
        · rw [bind_ok_iff] at hM; rcases hM with ⟨cMul, sM1, hM, hP2⟩
          rw [pure_ok_iff] at hP2; rw [hP2.2]
          have hCs := Math.mulDiv64Ceil_ok_spec rawClose oiS rS cMul st sM1 (by have := hSpS.1; omega) hM
          exact ⟨fun x hx => hCs.2.2.2 x (Or.inr (UInt64.le_iff_toNat_le.mpr (by have := hSpS.2; omega))),
            StackStep.of_mulDiv (hSpS.mono (by omega)) hCs.2.2.1⟩
    have hTail := bind_loadU8_ok hTail
    rcases ite_sol_cases hTail with hWd | hAct
    · have hCsl : ∀ oiOff rawOff adlOff sMid,
          (oiOff.toNat + 8 ≤ MktOff.size.toNat ∧ rawOff.toNat + 8 ≤ MktOff.size.toNat ∧ adlOff.toNat + 8 ≤ MktOff.size.toNat) →
          Program.closeSingleLegSide mData oiOff rawOff adlOff rawClose true sFee = .ok () sMid →
          memEqOutside sMid.mem sFee.mem (MemStackOr (fun x => inSpan mData MktOff.size x)) ∧ StackRoom sMid 50 := by
        intro oiOff rawOff adlOff sMid ⟨hOi, hRw, hAd⟩ hC
        unfold Program.closeSingleLegSide at hC
        have hC := bind_loadU64_ok hC; have hC := bind_loadU64_ok hC
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hC
        rcases bind_pureM_ok (PureM.checkedSub64 _ _) hC with ⟨r', _, hC⟩
        have ⟨oiRed, s1, hAcc1, hSt1, hC⟩ : ∃ oiRed s1, AccMemUnchanged sFee s1 ∧ StackStep sFee s1 8 ∧
            (do
              let oi' ← checkedSub64 (sFee.readU64 (mData + oiOff)) oiRed
              storeU64 mData oiOff oi'
              storeU64 mData rawOff r'
              storeU64 mData adlOff (← Program.deriveAdlU64 oi' r')) s1 = .ok () sMid := by
          rcases ite_sol_cases hC with ha | hb
          · rw [bind_ok_iff] at ha; rcases ha with ⟨oiRed, s1, hP, ha⟩
            rw [pure_ok_iff] at hP; rw [hP.2] at ha
            exact ⟨oiRed, sFee, AccMemUnchanged.refl _, StackStep.refl _ _, ha⟩
          · rcases ite_sol_cases hb with ha | hb
            · rw [bind_ok_iff] at ha; rcases ha with ⟨oiRed, s1, hP, ha⟩
              rw [pure_ok_iff] at hP; rw [hP.2] at ha
              exact ⟨oiRed, sFee, AccMemUnchanged.refl _, StackStep.refl _ _, ha⟩
            · rw [bind_ok_iff] at hb; rcases hb with ⟨oiRed, s1, hM, hb⟩
              have hMs := Math.mulDiv64_ok_spec rawClose _ _ oiRed sFee s1 (by have := hSpFee.1; omega) hM
              exact ⟨oiRed, s1, fun x hx => hMs.2.2.2 x (Or.inr (UInt64.le_iff_toNat_le.mpr (by have := hSpFee.2; omega))),
                StackStep.of_mulDiv (hSpFee.mono (by omega)) hMs.2.2.1, hb⟩
        have hSp1 : StackRoom s1 64 := hSt1.room_after (need := 64) (hSpFee.mono (by omega))
        rcases bind_pureM_ok (PureM.checkedSub64 _ _) hC with ⟨oi', _, hC⟩
        stepStore64 hC; stepStore64 hC
        rw [bind_ok_iff] at hC; rcases hC with ⟨adl', s4, hDer, hC⟩
        have ⟨_, hAcc4, hSt4⟩ := deriveAdlU64_spec oi' r' adl'
          ((s1.writeU64 (mData + oiOff) oi').writeU64 (mData + rawOff) r') s4 (hSp1.mono (by omega)) hDer
        rw [storeU64_ok_iff] at hC
        have hM168 : memEqOutside s4.mem s1.mem (MemStackOr (fun x => inSpan mData MktOff.size x)) := by
          intro x hx
          have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := fun h => hx (Or.inl h)
          have hxM : ¬ inSpan mData MktOff.size x := fun h => hx (Or.inr h)
          rw [hAcc4 x (by omega),
              mem_writeU64_outside_span _ _ x _ (hmV.off_noWrap (off := rawOff) (w := 8) hRw (by decide)).2.1 (fun h => hxM (hmV.inSpan_sub hRw h)),
              mem_writeU64_outside_span _ _ x _ (hmV.off_noWrap (off := oiOff) (w := 8) hOi (by decide)).2.1 (fun h => hxM (hmV.inSpan_sub hOi h))]
        have hOut : memEqOutside sMid.mem sFee.mem (MemStackOr (fun x => inSpan mData MktOff.size x)) := by
          intro x hx
          have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := fun h => hx (Or.inl h)
          have hxM : ¬ inSpan mData MktOff.size x := fun h => hx (Or.inr h)
          rw [hC, mem_writeU64_outside_span _ _ x _ (hmV.off_noWrap (off := adlOff) (w := 8) hAd (by decide)).2.1 (fun h => hxM (hmV.inSpan_sub hAd h)),
              hM168 x hx, hAcc1 x (by omega)]
        have hSpMid : StackRoom sMid 50 := by
          have hSt4' : StackStep s1 s4 8 := hSt4
          have hS4 : StackStep sFee s4 (8 + 8) := hSt1.trans hSt4'
          have hSp4 := hS4.room_after (need := 50) (hSpFee.mono (by omega))
          unfold StackRoom at hSp4 ⊢; rw [hC]; exact hSp4
        exact ⟨hOut, hSpMid⟩
      by_cases hSL : (side == SIDE_LONG) = true
      · simp only [hSL, ↓reduceIte] at hWd
        rw [bind_ok_iff] at hWd; rcases hWd with ⟨_, sMid, hCs, hRest⟩
        rcases hCsl MktOff.oiLong MktOff.rawBasisLong MktOff.adlLong sMid ⟨by decide, by decide, by decide⟩ hCs with ⟨hOut, hSpMid⟩
        exact ⟨sMid, hOut, hSpMid, hRest⟩
      · simp only [hSL, Bool.false_eq_true, ↓reduceIte] at hWd
        rw [bind_ok_iff] at hWd; rcases hWd with ⟨_, sMid, hCs, hRest⟩
        rcases hCsl MktOff.oiShort MktOff.rawBasisShort MktOff.adlShort sMid ⟨by decide, by decide, by decide⟩ hCs with ⟨hOut, hSpMid⟩
        exact ⟨sMid, hOut, hSpMid, hRest⟩
    · have hAct := bind_loadU64_ok hAct; have hAct := bind_loadU64_ok hAct
      have hAct := bind_loadU64_ok hAct; have hAct := bind_loadU64_ok hAct
      rw [bind_ok_iff] at hAct; rcases hAct with ⟨effProp, s1, hProp, hAct⟩
      have ⟨hAcc1, hSt1⟩ := hPropSpec _ _ effProp sFee s1 (hSpFee.mono (by omega)) hProp
      have hSp1 : StackRoom s1 216 := hSt1.room_after (need := 216) (hSpFee.mono (by omega))
      rcases bind_pureM_ok (PureM.checkedSub64 _ _) hAct with ⟨rL', _, hAct⟩
      rcases bind_pureM_ok (PureM.checkedSub64 _ _) hAct with ⟨rS', _, hAct⟩
      have hSnap : ∃ (effFinal : UInt64) (s2 : SvmState),
          AccMemUnchanged s1 s2 ∧ StackStep s1 s2 16 ∧
          (do
            let oiL' := sFee.readU64 (mData + MktOff.oiLong) - effFinal
            let oiS' := sFee.readU64 (mData + MktOff.oiShort) - effFinal
            SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
            storeU64 mData MktOff.oiLong oiL'
            storeU64 mData MktOff.oiShort oiS'
            storeU64 mData MktOff.rawBasisLong rL'
            storeU64 mData MktOff.rawBasisShort rS'
            storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rL')
            storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
            Program.debitLegRaw mData fData slotIdxU rawClose curSlot
            Program.freeLegIfEmpty fData slotIdxU) s2 = .ok () sPost := by
        rcases ite_sol_cases hAct with ha | hb
        · rw [bind_ok_iff] at ha; rcases ha with ⟨aL, sa, hAL, ha⟩
          have ⟨_, hAccA, hStA⟩ := deriveAdlU64_spec _ rL' aL s1 sa (hSp1.mono (by omega)) hAL
          have hSpA : StackRoom sa 192 := hStA.room_after (need := 192) (hSp1.mono (by omega))
          rw [bind_ok_iff] at ha; rcases ha with ⟨aS, sb, hAS, ha⟩
          have ⟨_, hAccB, hStB⟩ := deriveAdlU64_spec _ rS' aS sa sb (hSpA.mono (by omega)) hAS
          rcases ite_sol_cases ha with hc | hd
          · exact ⟨_, sb, hAccA.trans hAccB, hStA.trans hStB, hc⟩
          · exact ⟨_, sb, hAccA.trans hAccB, hStA.trans hStB, hd⟩
        · exact ⟨_, s1, AccMemUnchanged.refl _, StackStep.refl _ _, hb⟩
      rcases hSnap with ⟨effFinal, s2, hAcc2, hSt2, hAct⟩
      have hSp2 : StackRoom s2 150 := hSt2.room_after (need := 150) (hSp1.mono (by omega))
      rcases bind_require_ok hAct with ⟨_, hAct⟩
      stepStore64 hAct; stepStore64 hAct; stepStore64 hAct; stepStore64 hAct
      rw [bind_ok_iff] at hAct; rcases hAct with ⟨aL', s7, hDL, hAct⟩
      have ⟨_, hAcc7, hSt7⟩ := deriveAdlU64_spec _ rL' aL'
        ((((s2.writeU64 (mData + MktOff.oiLong) (sFee.readU64 (mData + MktOff.oiLong) - effFinal)).writeU64
              (mData + MktOff.oiShort) (sFee.readU64 (mData + MktOff.oiShort) - effFinal)).writeU64
          (mData + MktOff.rawBasisLong) rL').writeU64 (mData + MktOff.rawBasisShort) rS')
        s7 (hSp2.mono (by omega)) hDL
      have hSp7 : StackRoom s7 142 := (hSt7 : StackStep s2 s7 8).room_after (need := 142) hSp2
      stepStore64 hAct
      rw [bind_ok_iff] at hAct; rcases hAct with ⟨aS', s9, hDS, hAct⟩
      have ⟨_, hAcc9, hSt9⟩ := deriveAdlU64_spec _ rS' aS' (s7.writeU64 (mData + MktOff.adlLong) aL') s9
        (hSp7.mono (by omega)) hDS
      rw [bind_ok_iff] at hAct; rcases hAct with ⟨_, sMid, hStA, hRest⟩
      rw [storeU64_ok_iff] at hStA
      have hOut : memEqOutside sMid.mem sFee.mem (MemStackOr (fun x => inSpan mData MktOff.size x)) := by
        intro x hx
        have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := fun h => hx (Or.inl h)
        have hxM : ¬ inSpan mData MktOff.size x := fun h => hx (Or.inr h)
        have hAcc9' := hAcc9 x (by omega)
        have hAcc7' := hAcc7 x (by omega)
        rw [hStA,
            mem_writeU64_outside_span _ _ x _ (hmV.off_noWrap (off := MktOff.adlShort) (w := 8) (by decide) (by decide)).2.1 (fun h => hxM (hmV.inSpan_sub (by decide) h)),
            hAcc9',
            mem_writeU64_outside_span _ _ x _ (hmV.off_noWrap (off := MktOff.adlLong) (w := 8) (by decide) (by decide)).2.1 (fun h => hxM (hmV.inSpan_sub (by decide) h)),
            hAcc7',
            mem_writeU64_outside_span _ _ x _ (hmV.off_noWrap (off := MktOff.rawBasisShort) (w := 8) (by decide) (by decide)).2.1 (fun h => hxM (hmV.inSpan_sub (by decide) h)),
            mem_writeU64_outside_span _ _ x _ (hmV.off_noWrap (off := MktOff.rawBasisLong) (w := 8) (by decide) (by decide)).2.1 (fun h => hxM (hmV.inSpan_sub (by decide) h)),
            mem_writeU64_outside_span _ _ x _ (hmV.off_noWrap (off := MktOff.oiShort) (w := 8) (by decide) (by decide)).2.1 (fun h => hxM (hmV.inSpan_sub (by decide) h)),
            mem_writeU64_outside_span _ _ x _ (hmV.off_noWrap (off := MktOff.oiLong) (w := 8) (by decide) (by decide)).2.1 (fun h => hxM (hmV.inSpan_sub (by decide) h)),
            hAcc2 x (by omega), hAcc1 x (by omega)]
      have hSpMid : StackRoom sMid 50 := by
        have hSp10 := (hSt9 : StackStep s7 s9 8).room_after (need := 50) (hSp7.mono (by omega))
        unfold StackRoom at hSp10 ⊢; rw [hStA]; exact hSp10
      exact ⟨sMid, hOut, hSpMid, hRest⟩
  rcases hM0W with ⟨sMid, hOutM, hSpMid, hRest⟩
  have hDisjSlotHdr : ∀ (j : Nat) (hj : j < metas.length) (hne : j ≠ 1)
      (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      ∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat →
        x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat →
        ¬ inSpan mData MktOff.size x := fun j hj hne hndj x hLo hHi hm' => by
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
    have hDj1 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj h1 hne hndj hnd1
    have hDPj := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega)
    unfold inSpan at hm'; dsimp only [mData] at hm'; rw [hOr1, hMktSz] at hDj1; rw [hDP1] at hm'; rw [hDPj] at hHi; omega
  have hAgreeSlotHdr : ∀ (j : Nat) (hj : j < metas.length) (hne : j ≠ 1)
      (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat →
        x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat → sMid.mem x = sFee.mem x) ∧
      sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) =
        sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) := by
    intro j hj hne hndj
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
    have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hxSt : ∀ x : UInt64, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat → ¬ (x.toNat < STACK_MEM_HI.toNat) := fun x hx => by
      have := hIj.1; omega
    have h80 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) ABI.accDataLenOffset 80 (by have := hIj.2.1; omega) rfl
    have hDPj := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega)
    refine ⟨fun x hLo hHi => hOutM x fun h => h.elim (hxSt x hLo) (hDisjSlotHdr j hj hne hndj x hLo hHi),
      readU64_eq_of_mem_agree (by rw [h80]; have := hIj.2.1; omega) fun x hx =>
        hOutM x (fun h => h.elim (hxSt x (by unfold inSpanNat at hx; rw [h80] at hx; omega))
          (hDisjSlotHdr j hj hne hndj x (by unfold inSpanNat at hx; rw [h80] at hx; omega) (by unfold inSpanNat at hx; rw [h80] at hx; rw [hDPj]; omega)))⟩
  have hEqF0 := hAgreeSlotHdr 2 h2 (by decide) hnd2
  have hEqD0 := hAgreeSlotHdr 0 h0 (by decide) hnd0
  have hEq30 := hAgreeSlotHdr 3 h3 (by decide) hnd3
  have hEq50 := hAgreeSlotHdr 5 h5 (by decide) hnd5
  have hPflEq88 : ∀ (o : UInt64), o.toNat + 8 ≤ PflOff.size.toNat → sMid.readU64 (fData + o) = sFee.readU64 (fData + o) := fun o ho =>
    memEqOutside_readU64_disj_span hfV ho hOutM (fun _ hx => hx) hMF
  have hDexEq136 : ∀ (o : UInt64), o.toNat + 8 ≤ DexOff.size.toNat → sMid.readU64 (dData + o) = sFee.readU64 (dData + o) := fun o ho =>
    memEqOutside_readU64_disj_span hdV ho hOutM (fun _ hx => hx) (spansDisjoint_symm hDM)
  have hTok64 : ∀ (j : Nat) (hj : j < metas.length) (hj35 : j = 3 ∨ j = 5), 0 < liqFee.toNat →
      sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) =
        sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) := fun j hj hj35 hFeeP => by
    have hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false := by
      rcases hj35 with rfl | rfl; exact hnd3; exact hnd5
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
    have hD1j := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 hj (by omega) hnd1 hndj
    have hDL := hFeeSpl hFeeP
    have h64Sz : UInt64.size = 2 ^ 64 := rfl
    have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = 165 := by
      have hPreDL : sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = 165 := by
        rcases hj35 with rfl | rfl; exact hDL.1; exact hDL.2
      have hBj := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
      have := congrArg UInt64.toNat (hIj.2.2.2.2.2.2.1.symm.trans hPreDL)
      rw [UInt64.toNat_ofNat_of_lt' (by rw [h64Sz]; omega)] at this; exact this
    have hDPj := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; rw [hMax10k] at this; omega)
    have h64 := ptr_add_nat (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) 64 64 (by have := hIj.2.1; rw [hMax10k] at this; omega) rfl
    refine readU64_eq_of_mem_agree (by rw [h64]; have := hIj.2.1; rw [hMax10k] at this; omega) fun x hx =>
      hOutM x (fun h => h.elim (fun hs => by have := hIj.1; unfold inSpanNat at hx; rw [h64] at hx; omega) fun hm' => by
        unfold inSpan at hm'; dsimp only [mData] at hm'; rw [hOr1, hMktSz] at hD1j; unfold inSpanNat at hx; rw [h64, hDP1, hDPj] at *; omega)
  have h8n : (8 : UInt64).toNat = 8 := rfl
  refine ⟨sMid, by rw [hPflEq88 PflOff.capital (by decide), hPflEq88 PflOff.totalLockedMm (by decide)],
    by rw [hLpV.memEqOutside_readU64 (by decide) hOutM (fun _ hx hm' =>
      not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (off := LegOff.rawBasis) (w := 8) (by decide) ⟨hx.1, by rw [h8n]; exact hx.2⟩)) hm'), hFeeRaw],
    hDexEq136 DexOff.totalCapital (by decide), hDexEq136 DexOff.vaultBalance (by decide), hEqD0.2, hEqD0.1,
    fun hFeeP => ⟨hTok64 3 h3 (Or.inl rfl) hFeeP, hTok64 5 h5 (Or.inr rfl) hFeeP, hEq30.1, hEq50.1, hEq30.2, hEq50.2⟩,
    hEqF0.1, hEqF0.2, hSpMid, hRest⟩

private theorem op12_tail_step
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hB : AgaveTxBounds c metas signers ix)
    (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length)
    (h3 : 3 < metas.length) (h5 : 5 < metas.length) (h6 : 6 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false)
    (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false)
    (hnd6 : ((txAccSpecs c metas signers)[6]'(by rw [txAccSpecs_length]; exact h6)).isDup = false)
    (hOr0 : (c.acctOrEmpty (metas[0]'h0).key).data.size = DexOff.size.toNat)
    (hOr1 : (c.acctOrEmpty (metas[1]'h1).key).data.size = MktOff.size.toNat)
    (hOr2 : (c.acctOrEmpty (metas[2]'h2).key).data.size = PflOff.size.toNat)
    (mode : UInt8) (hMode01 : mode = 0 ∨ mode = 1)
    (slotIdxU curSlot rawB rawClose shortfall liqFee freshCtx : UInt64) (side : UInt8)
    (hSlotLt : slotIdxU.toNat < MAX_LEGS.toNat)
    (sClk sSet sPreFee sFee sPost : SvmState)
    (hSpCk : StackRoom sClk 3900)
    (hClkAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hSet : Program.settleAndRefreshLeg (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU curSlot (mode == 0) sClk = .ok shortfall sSet)
    (hPreFeeAgreeAll : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPreFee.mem x = sSet.mem x)
    (hSpFee : StackRoom sFee 3052)
    (hFeeFrame : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm) 8 x →
      ¬ inSpan (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.lockedMm) 8 x →
      (0 < liqFee.toNat →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) 65 x ∧
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) 8 x ∧
        ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accLamportsOffset) 8 x ∧
        ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accLamportsOffset) 8 x) →
      sFee.mem x = sPreFee.mem x)
    (hFeeSpl : 0 < liqFee.toNat →
      accOwner (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) = splTokenProgId ∧
      accOwner (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) = splTokenProgId ∧
      (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) = 165 ∧
      (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset) = 165 ∧
      (serializeTx c metas signers ix df.percProgId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accIsWritableOffset) ≠ 0 ∧
      (serializeTx c metas signers ix df.percProgId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accIsWritableOffset) ≠ 0 ∧
      sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) =
        (serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) + liqFee ∧
      sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) =
        (serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) - liqFee ∧
      liqFee.toNat ≤ ((serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64)).toNat ∧
      ((serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64)).toNat + liqFee.toNat < 2 ^ 64)
    (hRawEqClk : sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis) = rawB)
    (hTail : ((do
      if mode == 1 then do
        SolanaM.require (shortfall == 0) PErr.insufficientMargin
        SolanaM.require (UInt64.ofNat (txAccSpecs c metas signers).length >= 9) Err.notEnoughAccountKeys
        let liqPfl ← AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6)
        let liqOwner ← AccountView.nextCursor liqPfl
        Program.requireNonDup liqPfl; Program.requireNonDup liqOwner
        Program.requireSigner liqOwner; Program.requireWritable liqPfl
        Program.requireKeyNe (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
        Program.checkOwnedMagic liqPfl (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) PflOff.size MAGIC_PORTFOLIO
        let lData := AccountView.dataPtr liqPfl
        Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) (lData + PflOff.dex) PErr.dexMismatch
        Program.requireKeyEq (AccountView.keyPtr liqOwner) (lData + PflOff.owner) PErr.ownerMismatch
        let oiSide ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
          (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)
        SolanaM.require (oiSide > 0) PErr.adlHaircutActive
        let liqSlot ← Program.findOrAllocLegSlot lData (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
          (sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId))
        let liqLp := Program.legPtrAt lData liqSlot
        let liqSide ← loadU8 liqLp LegOff.side
        SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
        let _ ← Program.settleAndRefreshLeg (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) lData liqSlot curSlot false
        Program.creditLegRaw (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) lData liqSlot side rawClose curSlot
        Program.requirePortfolioIm lData freshCtx curSlot
      else do
        if (← loadU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.status) == STATUS_WINDDOWN then
          if side == SIDE_LONG then
            Program.closeSingleLegSide (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.oiLong MktOff.rawBasisLong MktOff.adlLong rawClose true
          else
            Program.closeSingleLegSide (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.oiShort MktOff.rawBasisShort MktOff.adlShort rawClose true
        else do
          let oiL ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.oiLong
          let oiS ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.oiShort
          let rL ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.rawBasisLong
          let rS ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.rawBasisShort
          let minOi := if oiL < oiS then oiL else oiS
          let oiSide := if side == SIDE_LONG then oiL else oiS
          let rawSide := if side == SIDE_LONG then rL else rS
          let effProp ← Program.proportionalOiForRawU64 rawClose oiSide rawSide
          let mut eff := if effProp < minOi then effProp else minOi
          let rL' ← checkedSub64 rL (if side == SIDE_LONG then rawClose else 0)
          let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
          if eff < minOi then
            let remOi := minOi - eff
            if (rL' > 0 && (← Program.deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← Program.deriveAdlU64 remOi rS') == 0) then
              eff := minOi
          let oiL' := oiL - eff
          let oiS' := oiS - eff
          SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
          storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.oiLong oiL'
          storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.oiShort oiS'
          storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.rawBasisLong rL'
          storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.rawBasisShort rS'
          storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.adlLong (← Program.deriveAdlU64 oiL' rL')
          storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
      Program.debitLegRaw (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU rawClose curSlot
      Program.freeLegIfEmpty (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU) : SolanaM Unit) sFee = .ok () sPost) :
    let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
    let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
    let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
    let lp := Program.legPtrAt fData slotIdxU
    ∃ (sMid : SvmState),
      (sMid.readU64 (fData + PflOff.capital)).toNat + (sMid.readU64 (fData + PflOff.totalLockedMm)).toNat =
        (sFee.readU64 (fData + PflOff.capital)).toNat + (sFee.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      sMid.readU64 (lp + LegOff.rawBasis) = rawB ∧
      (mode = 0 →
        sMid.readU64 (dData + DexOff.totalCapital) = sFee.readU64 (dData + DexOff.totalCapital) ∧
        sMid.readU64 (dData + DexOff.vaultBalance) = sFee.readU64 (dData + DexOff.vaultBalance) ∧
        sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset) =
          sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset) ∧
        (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat ≤ x.toNat → x.toNat < dData.toNat → sMid.mem x = sFee.mem x)) ∧
      (0 < liqFee.toNat →
        sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) =
          sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) ∧
        sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) =
          sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) ∧
        (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat ≤ x.toNat →
          x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)).toNat → sMid.mem x = sFee.mem x) ∧
        (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat ≤ x.toNat →
          x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)).toNat → sMid.mem x = sFee.mem x) ∧
        sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) =
          sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) ∧
        sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset) =
          sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset)) ∧
      (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2).toNat ≤ x.toNat → x.toNat < fData.toNat → sMid.mem x = sFee.mem x) ∧
      sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + ABI.accDataLenOffset) =
        sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + ABI.accDataLenOffset) ∧
      StackRoom sMid 50 ∧
      (mode = 1 → shortfall = 0) ∧
      (do Program.debitLegRaw mData fData slotIdxU rawClose curSlot; Program.freeLegIfEmpty fData slotIdxU) sMid = .ok () sPost := by
  have hv := hB.valid_input df.percProgId
  have hInfo0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hInfo1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hInfo2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hInfo3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
  have hInfo5 := serializeTx_slot_info c metas signers ix df.percProgId hB h5 hnd5
  have hInfo6 := serializeTx_slot_info c metas signers ix df.percProgId hB h6 hnd6
  have h10k' : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDexSz : DexOff.size.toNat = 136 := rfl
  have hMktSz : MktOff.size.toNat = 464 := rfl
  have hPflSz : PflOff.size.toNat = 976 := rfl
  have hHdrSz : PflOff.headerSize.toNat = 144 := rfl
  have hDP0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hInfo0.2.1; rw [h10k'] at this; omega)
  have hDP1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hInfo1.2.1; rw [h10k'] at this; omega)
  have hDP2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := hInfo2.2.1; rw [h10k'] at this; omega)
  have hDP3 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (by have := hInfo3.2.1; rw [h10k'] at this; omega)
  have hDP5 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (by have := hInfo5.2.1; rw [h10k'] at this; omega)
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
  let lp := Program.legPtrAt fData slotIdxU
  have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h64Sz : UInt64.size = 2 ^ 64 := rfl
  have hdV : DexPtrValid dData := ⟨by dsimp only [dData]; rw [hDP0]; have := hInfo0.1; omega, by dsimp only [dData]; rw [hDP0]; have := hInfo0.2.1; rw [hOr0, h10k'] at this; omega⟩
  have hmV : MktPtrValid mData := ⟨by dsimp only [mData]; rw [hDP1]; have := hInfo1.1; omega, by dsimp only [mData]; rw [hDP1]; have := hInfo1.2.1; rw [hOr1, h10k'] at this; omega⟩
  have hfV : PflPtrValid fData := ⟨by dsimp only [fData]; rw [hDP2]; have := hInfo2.1; omega, by dsimp only [fData]; rw [hDP2]; have := hInfo2.2.1; rw [hOr2, h10k'] at this; omega⟩
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have hHdrV : SpanValid fData PflOff.headerSize := ⟨hfV.1, by have := hfV.2; have : PflOff.headerSize.toNat = 144 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hfV hSlotLt
  have hNW_L := fun o ho => (hLpV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  have hDM : spansDisjoint dData DexOff.size mData MktOff.size :=
    slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr0]; exact Nat.le_refl _) (by rw [hOr1]; exact Nat.le_refl _)
  have hDF : spansDisjoint dData DexOff.size fData PflOff.size :=
    slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h2 (by omega) hnd0 hnd2 (by rw [hOr0]; exact Nat.le_refl _) (by rw [hOr2]; exact Nat.le_refl _)
  have hMF : spansDisjoint mData MktOff.size fData PflOff.size :=
    slot_dataPtr_disjoint (progId := df.percProgId) hB h1 h2 (by omega) hnd1 hnd2 (by rw [hOr1]; exact Nat.le_refl _) (by rw [hOr2]; exact Nat.le_refl _)
  have hFeeRaw : sFee.readU64 (lp + LegOff.rawBasis) = rawB := by
    have h253 : (88 + SPL_TOKEN_SIZE).toNat = 253 := by decide
    have h64n : (64 : UInt64).toNat = 64 := rfl; have h65n : (65 : UInt64).toNat = 65 := rfl
    have h72n : ABI.accLamportsOffset.toNat = 72 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
    have hDisj23 : spansDisjoint fData PflOff.size (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (88 + SPL_TOKEN_SIZE) := by
      have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h2 h3 (by decide) hnd2 hnd3
      rw [hOr2, hPflSz] at hD
      dsimp only [fData]; exact hD.elim (fun h => Or.inl (by rw [hDP2]; omega)) (fun h => Or.inr (by rw [hDP2]; omega))
    have hDisj25 : spansDisjoint fData PflOff.size (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (88 + SPL_TOKEN_SIZE) := by
      have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h2 h5 (by decide) hnd2 hnd5
      rw [hOr2, hPflSz] at hD
      dsimp only [fData]; exact hD.elim (fun h => Or.inl (by rw [hDP2]; omega)) (fun h => Or.inr (by rw [hDP2]; omega))
    have hEq := readU64_eq_of_memEqRange (s1 := sFee) (s2 := sSet) (hNW_L LegOff.rawBasis (by decide)) fun x hx => by
      have hxLoF : ACC_MEM_LO.toNat ≤ x.toNat := by
        have := hInfo2.1; have hIn := legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) hx)
        unfold inSpan at hIn; dsimp only [fData] at hIn; rw [hDP2] at hIn; omega
      have h72_5 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) ABI.accLamportsOffset 72
        (by have := hInfo5.2.1; rw [h10k'] at this; omega) rfl
      have h72_3 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) ABI.accLamportsOffset 72
        (by have := hInfo3.2.1; rw [h10k'] at this; omega) rfl
      rw [hFeeFrame x hxLoF
            (fun hd => not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) hx)) (hdV.inSpan_sub (by decide) hd))
            (fun hd => not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) hx)) (hdV.inSpan_sub (by decide) hd))
            (fun hf' => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) hf'))
            (fun hf' => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) hf'))
            (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)
            (fun _ => ⟨fun hs => not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisj25) (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) hx)) (by
                  unfold inSpan at hs ⊢; rw [u64_add_toNat_noWrap (by have := hInfo5.2.1; rw [h10k'] at this; omega), hDP5] at hs; omega),
              fun hl => not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisj23) (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) hx)) (by
                  unfold inSpan at hl ⊢; rw [u64_add_toNat_noWrap (by have := hInfo3.2.1; rw [h10k'] at this; omega), hDP3] at hl; omega),
              fun hs => not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisj25) (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) hx)) (by
                  unfold inSpan at hs ⊢; rw [h72_5] at hs; omega),
              fun hl => not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisj23) (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) hx)) (by
                  unfold inSpan at hl ⊢; rw [h72_3] at hl; omega)⟩),
          hPreFeeAgreeAll x hxLoF]
    have hSetRaw : sSet.readU64 (lp + LegOff.rawBasis) = rawB := by
      have hSr := (settleRefresh_preserves_outside_data4 hdV hmV hfV hSlotLt hDM hDF hMF (hSpCk.mono (by omega)) hSet).2.2.2.2.2
      exact hSr.trans hRawEqClk
    exact hEq.trans hSetRaw
  have hFeeAgreeGe6 : ∀ x : UInt64, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat ≤ x.toNat →
      sFee.mem x = (serializeTx c metas signers ix df.percProgId).mem x := by
    intro x hx
    have hSlotLe6 : ∀ (j : Nat) (hj : j < metas.length), j < 6 →
        ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 +
          (c.acctOrEmpty (metas[j]'hj).key).data.size + 10240 ≤
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat := by
      intro j hj hj6 hndj
      have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj h6 (by omega) hndj hnd6
      have hLe := accPtr_le_mono_of_valid hv (by omega : j ≤ 6) (by rw [txAccSpecs_length]; exact h6)
      omega
    have hP0Le6 := hSlotLe6 0 h0 (by decide) hnd0
    have hP1Le6 := hSlotLe6 1 h1 (by decide) hnd1
    have hP2Le6 := hSlotLe6 2 h2 (by decide) hnd2
    have hP3Le6 := hSlotLe6 3 h3 (by decide) hnd3
    have hP5Le6 := hSlotLe6 5 h5 (by decide) hnd5
    have hInD_false : inSpan dData DexOff.size x → False := fun h => by
      unfold inSpan at h; dsimp only [dData] at h; rw [hDP0] at h; rw [hOr0, hDexSz] at hP0Le6; omega
    have hInM_false : inSpan mData MktOff.size x → False := fun h => by
      unfold inSpan at h; dsimp only [mData] at h; rw [hDP1] at h; rw [hOr1, hMktSz] at hP1Le6; omega
    have hInF_false : inSpan fData PflOff.size x → False := fun h => by
      unfold inSpan at h; dsimp only [fData] at h; rw [hDP2] at h; rw [hOr2, hPflSz] at hP2Le6; omega
    have hNotD : ¬ inSpan (dData + DexOff.totalCapital) 8 x ∧ ¬ inSpan (dData + DexOff.vaultBalance) 8 x :=
      ⟨fun h => hInD_false (hdV.inSpan_sub (by decide) h), fun h => hInD_false (hdV.inSpan_sub (by decide) h)⟩
    have hNotF : ¬ inSpan (fData + PflOff.capital) 8 x ∧ ¬ inSpan (fData + PflOff.totalLockedMm) 8 x ∧ ¬ inSpan (lp + LegOff.lockedMm) 8 x :=
      ⟨fun h => hInF_false (hfV.inSpan_sub (by decide) h),
       fun h => hInF_false (hfV.inSpan_sub (by decide) h),
       fun h => hInF_false (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) h))⟩
    have hNotTok : ∀ (_ : 0 < liqFee.toNat),
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) 65 x ∧
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) 8 x ∧
        ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accLamportsOffset) 8 x ∧
        ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accLamportsOffset) 8 x := fun hFeeP => by
      have hSPL := hFeeSpl hFeeP
      have hSz3 : (c.acctOrEmpty (metas[3]'h3).key).data.size = 165 := by
        have hB3 := hB.2.1 (metas[3]'h3) (List.getElem_mem h3)
        have hMod := congrArg UInt64.toNat (hInfo3.2.2.2.2.2.2.1.symm.trans hSPL.2.2.1)
        rw [UInt64.toNat_ofNat_of_lt' (by rw [h64Sz]; omega)] at hMod; exact hMod
      have hSz5 : (c.acctOrEmpty (metas[5]'h5).key).data.size = 165 := by
        have hB5 := hB.2.1 (metas[5]'h5) (List.getElem_mem h5)
        have hMod := congrArg UInt64.toNat (hInfo5.2.2.2.2.2.2.1.symm.trans hSPL.2.2.2.1)
        rw [UInt64.toNat_ofNat_of_lt' (by rw [h64Sz]; omega)] at hMod; exact hMod
      have h64n : (64 : UInt64).toNat = 64 := rfl
      have h64_5 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 152 := by
        rw [u64_add_toNat_noWrap (by have := hInfo5.2.1; rw [h10k'] at this; omega), hDP5]; rfl
      have h64_3 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat + 152 := by
        rw [u64_add_toNat_noWrap (by have := hInfo3.2.1; rw [h10k'] at this; omega), hDP3]; rfl
      have h72_5 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accLamportsOffset).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 72 :=
        ptr_add_nat ABI.accLamportsOffset 72 (by have := hInfo5.2.1; rw [h10k'] at this; omega) rfl
      have h72_3 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accLamportsOffset).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat + 72 :=
        ptr_add_nat ABI.accLamportsOffset 72 (by have := hInfo3.2.1; rw [h10k'] at this; omega) rfl
      have h8n : (8 : UInt64).toNat = 8 := rfl; have h65n : (65 : UInt64).toNat = 65 := rfl
      refine ⟨fun h => by unfold inSpan at h; omega, fun h => by unfold inSpan at h; omega,
        fun h => by unfold inSpan at h; omega, fun h => by unfold inSpan at h; omega⟩
    have hFeeX := hFeeFrame x (by have := hInfo6.1; omega) hNotD.1 hNotD.2 hNotF.1 hNotF.2.1 hNotF.2.2 hNotTok
    have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := by
      have := hInfo6.1; omega
    have hSetSpec := kernel_settleAndRefreshLeg_spec dData mData fData slotIdxU curSlot shortfall (mode == 0)
      sClk sSet hdV hmV hfV hSlotLt hDM hDF hMF (hSpCk.mono (by omega)) hSet
    have hNotSet : ¬ MemStackOr (SettleRefreshFootprint dData mData fData slotIdxU (mode == 0)) x := fun h => h.elim hxSt fun hS => by
      rcases settleRefreshFootprint_sub hdV hmV hfV hSlotLt hS with h | h | h
      · exact hInD_false h
      · exact hInM_false h
      · exact hInF_false h
    rw [hFeeX, hPreFeeAgreeAll x (by have := hInfo6.1; omega), hSetSpec.1 x hNotSet,
        hClkAcc x (by have := hInfo6.1; omega)]
  have hFeeSpl165 : 0 < liqFee.toNat →
      (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) = 165 ∧
      (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset) = 165 :=
    fun h => ⟨(hFeeSpl h).2.2.1, (hFeeSpl h).2.2.2.1⟩
  by_cases hM1 : (mode == 1) = true
  · simp only [hM1, ↓reduceIte] at hTail
    have hM1Eq : mode = 1 := beq_iff_eq.mp hM1
    have hSetSpec := kernel_settleAndRefreshLeg_spec dData mData fData slotIdxU curSlot shortfall (mode == 0)
      sClk sSet hdV hmV hfV hSlotLt hDM hDF hMF (hSpCk.mono (by omega)) hSet
    have hFeeKey0 : readPubkey sFee (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) =
        readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) := by
      have hK0p := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hInfo0.2.1; rw [hOr0, h10k'] at this; omega)
      exact readPubkey_eq_of_mem_agree (by rw [hK0p]; have := hInfo0.2.1; rw [hOr0, h10k'] at this; omega) fun x hx => by
        have hxLtD : x.toNat < dData.toNat := by unfold inSpanNat at hx; rw [hK0p] at hx; dsimp only [dData]; rw [hDP0]; omega
        have hxLtDNat : x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 88 := by
          unfold inSpanNat at hx; rw [hK0p] at hx; omega
        have hxAccLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; rw [hK0p] at hx; have := hInfo0.1; omega
        have h64_3 := ptr_add_nat (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)) 64 64
          (by have := hInfo3.2.1; rw [h10k'] at this; omega) rfl
        have h64_5 := ptr_add_nat (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) 64 64
          (by have := hInfo5.2.1; rw [h10k'] at this; omega) rfl
        have h72_3 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) ABI.accLamportsOffset 72
          (by have := hInfo3.2.1; rw [h10k'] at this; omega) rfl
        have h72_5 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) ABI.accLamportsOffset 72
          (by have := hInfo5.2.1; rw [h10k'] at this; omega) rfl
        have hD03 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 h3 (by decide) hnd0 hnd3
        rw [hOr0, hDexSz] at hD03
        have hLt01 := accPtr_le_mono_of_valid hv (show 0 ≤ 1 by decide) (by rw [txAccSpecs_length]; exact h1)
        have hLt02 := accPtr_le_mono_of_valid hv (show 0 ≤ 2 by decide) (by rw [txAccSpecs_length]; exact h2)
        have hLt03 := accPtr_le_mono_of_valid hv (show 0 ≤ 3 by decide) (by rw [txAccSpecs_length]; exact h3)
        have hLt35 := accPtr_le_mono_of_valid hv (show 3 ≤ 5 by decide) (by rw [txAccSpecs_length]; exact h5)
        have hSub := hFeeFrame x hxAccLo
          (fun h => by have := hdV.inSpan_sub (by decide) h; unfold inSpan at this; omega)
          (fun h => by have := hdV.inSpan_sub (by decide) h; unfold inSpan at this; omega)
          (fun h => by have := hfV.inSpan_sub (by decide) h; unfold inSpan at this; dsimp only [fData] at this; rw [hDP2] at this; omega)
          (fun h => by have := hfV.inSpan_sub (by decide) h; unfold inSpan at this; dsimp only [fData] at this; rw [hDP2] at this; omega)
          (fun h => by have := legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) h); unfold inSpan at this; dsimp only [fData] at this; rw [hDP2] at this; omega)
          (fun _ => ⟨fun h => by unfold inSpan at h; rw [h64_5, hDP5] at h; omega,
              fun h => by unfold inSpan at h; rw [h64_3, hDP3] at h; omega,
              fun h => by unfold inSpan at h; rw [h72_5] at h; omega,
              fun h => by unfold inSpan at h; rw [h72_3] at h; omega⟩)
        rw [hSub, hPreFeeAgreeAll x hxAccLo]
        have hNotS : ¬ MemStackOr (SettleRefreshFootprint dData mData fData slotIdxU (mode == 0)) x := fun hr => hr.elim
          (fun hs => by omega) fun hS => by
          rcases settleRefreshFootprint_sub hdV hmV hfV hSlotLt hS with h | h | h
          · unfold inSpan at h; omega
          · unfold inSpan at h; dsimp only [mData] at h; rw [hDP1] at h; omega
          · unfold inSpan at h; dsimp only [fData] at h; rw [hDP2] at h; omega
        exact (hSetSpec.1 x hNotS).trans (hClkAcc x hxAccLo)
    rcases op12_mode1_step df c metas signers ix hB h0 h1 h2 h3 h5 h6 hnd0 hnd1 hnd2 hnd3 hnd5 hnd6
        hOr0 hOr1 hOr2 slotIdxU curSlot rawB rawClose shortfall liqFee freshCtx
        (sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId))
        side hSlotLt sFee sPost hSpFee hFeeRaw hFeeAgreeGe6 hFeeKey0 hFeeSpl165 hTail with
      ⟨sMid, hCap, hRaw, hSpl, hHdr2, hDL2, hSpMid, hSf0, hRest⟩
    exact ⟨sMid, hCap, hRaw, fun h => absurd h (by rw [hM1Eq]; decide), hSpl, hHdr2, hDL2, hSpMid, fun _ => hSf0, hRest⟩
  · have hM0 : mode = 0 := by rcases hMode01 with h | h; exact h; exact absurd (by rw [h]; decide) hM1
    simp only [hM1, Bool.false_eq_true, ↓reduceIte] at hTail
    rcases op12_mode0_step df c metas signers ix hB h0 h1 h2 h3 h5 hnd0 hnd1 hnd2 hnd3 hnd5
        hOr0 hOr1 hOr2 slotIdxU curSlot rawB rawClose liqFee side hSlotLt sFee sPost hSpFee hFeeRaw hFeeSpl165 hTail with
      ⟨sMid, hCap, hRaw, hDC, hVB, hDL0, hHdr0, hSpl, hHdr2, hDL2, hSpMid, hRest⟩
    exact ⟨sMid, hCap, hRaw, fun _ => ⟨hDC, hVB, hDL0, hHdr0⟩, hSpl, hHdr2, hDL2, hSpMid, fun h => absurd hM0 (by rw [h]; decide), hRest⟩



private theorem op12_post_commit_step
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hB : AgaveTxBounds c metas signers ix)
    (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length)
    (h3 : 3 < metas.length) (h5 : 5 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false)
    (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false)
    (hWrt0 : metaIsWritable metas (metas[0]'h0).key = true)
    (hWrt2 : metaIsWritable metas (metas[2]'h2).key = true)
    (dAcct1 mAcct1 vAcct1 : ChainAcct)
    (hd1 : c.accts (metas[0]'h0).key = some dAcct1)
    (hm1 : c.accts (metas[1]'h1).key = some mAcct1)
    (hv1 : c.accts (metas[2]'h2).key = some vAcct1)
    (hdSz : dAcct1.data.size = DexOff.size.toNat)
    (hmSz : mAcct1.data.size = MktOff.size.toNat)
    (hvSz : vAcct1.data.size = PflOff.size.toNat)
    (mode : UInt8) (slotIdxU curSlot rawB rawClose shortfall liqFee : UInt64)
    (hSlotLt : slotIdxU.toNat < MAX_LEGS.toNat)
    (hLeRaw : rawClose.toNat ≤ rawB.toNat)
    (sClk sSet sPreFee sFee sMid sPost : SvmState)
    (hSpCk : StackRoom sClk 3900)
    (hClkAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hSet : Program.settleAndRefreshLeg
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
      slotIdxU curSlot (mode == 0) sClk = .ok shortfall sSet)
    (hPreFeeAgreeAll : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPreFee.mem x = sSet.mem x)
    (hPreFeeAgreeNonSettle : ∀ (j : Nat) (hj : j < metas.length)
      (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ 0 → j ≠ 1 → j ≠ 2 →
      ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x →
        sPreFee.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hFeeCapEq : (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital)).toNat +
        (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm)).toNat + liqFee.toNat =
      (sSet.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital)).toNat +
        (sSet.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm)).toNat)
    (hFeeDC : (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital)).toNat + liqFee.toNat =
      (sSet.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital)).toNat)
    (hFeeVB : (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance)).toNat + liqFee.toNat =
      (sSet.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance)).toNat)
    (hFeeFrame : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm) 8 x →
      ¬ inSpan (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.lockedMm) 8 x →
      (0 < liqFee.toNat →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) 65 x ∧
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) 8 x ∧
        ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accLamportsOffset) 8 x ∧
        ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accLamportsOffset) 8 x) →
      sFee.mem x = sPreFee.mem x)
    (hFeeSpl : 0 < liqFee.toNat →
      accOwner (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) = splTokenProgId ∧
      accOwner (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) = splTokenProgId ∧
      (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) = 165 ∧
      (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset) = 165 ∧
      (serializeTx c metas signers ix df.percProgId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accIsWritableOffset) ≠ 0 ∧
      (serializeTx c metas signers ix df.percProgId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accIsWritableOffset) ≠ 0 ∧
      sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) =
        (serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) + liqFee ∧
      sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) =
        (serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) - liqFee ∧
      liqFee.toNat ≤ ((serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64)).toNat ∧
      ((serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64)).toNat + liqFee.toNat < 2 ^ 64)
    (hRawEqV1 : acctLegRawBasis vAcct1 slotIdxU.toNat = rawB)
    (hMidCapEq : (sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital)).toNat +
        (sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm)).toNat =
      (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital)).toNat +
        (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm)).toNat)
    (hMidRaw : sMid.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis) = rawB)
    (hMidDex : mode = 0 →
      sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) =
        sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) ∧
      sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) =
        sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) ∧
      sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset) =
        sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset) ∧
      (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat ≤ x.toNat →
        x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)).toNat → sMid.mem x = sFee.mem x))
    (hMidSpl : 0 < liqFee.toNat →
      sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) =
        sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) ∧
      sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) =
        sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) ∧
      (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat ≤ x.toNat →
        x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)).toNat → sMid.mem x = sFee.mem x) ∧
      (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat ≤ x.toNat →
        x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)).toNat → sMid.mem x = sFee.mem x) ∧
      sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) =
        sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) ∧
      sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset) =
        sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset))
    (hMidHdr2 : ∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2).toNat ≤ x.toNat →
      x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)).toNat → sMid.mem x = sFee.mem x)
    (hMidDL2 : sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + ABI.accDataLenOffset) =
      sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + ABI.accDataLenOffset))
    (hSpMid : StackRoom sMid 50)
    (hTail : (do
      Program.debitLegRaw (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU rawClose curSlot
      Program.freeLegIfEmpty (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU) sMid = .ok () sPost) :
    let cPost := commitTx c metas signers sPost
    let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
    let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
    ∃ vAcct2 : ChainAcct,
      cPost.accts (metas[2]'h2).key = some vAcct2 ∧
      acctPflTotalCap vAcct2 + liqFee.toNat =
        (sSet.readU64 (fData + PflOff.capital)).toNat + (sSet.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (acctLegRawBasis vAcct2 slotIdxU.toNat).toNat =
        (if rawClose.toNat = (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat then 0
         else (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat - rawClose.toNat) ∧
      (0 < liqFee.toNat →
        ∃ lt1 vp1 lt2 vp2 : ChainAcct,
          c.accts (metas[3]'h3).key = some lt1 ∧ c.accts (metas[5]'h5).key = some vp1 ∧
          cPost.accts (metas[3]'h3).key = some lt2 ∧ cPost.accts (metas[5]'h5).key = some vp2 ∧
          lt1.owner = splTokenProgId ∧ vp1.owner = splTokenProgId ∧
          lt1.data.size = SPL_TOKEN_SIZE.toNat ∧ vp1.data.size = SPL_TOKEN_SIZE.toNat ∧
          (byteArrayReadU64 lt2.data 64).toNat = (byteArrayReadU64 lt1.data 64).toNat + liqFee.toNat ∧
          (byteArrayReadU64 vp2.data 64).toNat + liqFee.toNat = (byteArrayReadU64 vp1.data 64).toNat) ∧
      (mode = 0 →
        ∃ dAcct2 : ChainAcct,
          cPost.accts (metas[0]'h0).key = some dAcct2 ∧
          (acctDexTotalCapital dAcct2).toNat + liqFee.toNat = (sSet.readU64 (dData + DexOff.totalCapital)).toNat ∧
          (acctDexVaultBalance dAcct2).toNat + liqFee.toNat = (sSet.readU64 (dData + DexOff.vaultBalance)).toNat) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
  let lp := Program.legPtrAt fData slotIdxU
  have hv := hB.valid_input df.percProgId
  have hOr0 : (c.acctOrEmpty (metas[0]'h0).key).data.size = DexOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hd1]; exact hdSz
  have hOr1 : (c.acctOrEmpty (metas[1]'h1).key).data.size = MktOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hm1]; exact hmSz
  have hOr2 : (c.acctOrEmpty (metas[2]'h2).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hv1]; exact hvSz
  have hInfo0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hInfo1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hInfo2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hInfo3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
  have hInfo5 := serializeTx_slot_info c metas signers ix df.percProgId hB h5 hnd5
  have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hMax10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDexSz' : DexOff.size.toNat = 136 := rfl
  have hMktSz' : MktOff.size.toNat = 464 := rfl
  have hPflSz' : PflOff.size.toNat = 976 := rfl
  have hDP0_n : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 88 :=
    dataPtr_toNat_of_lt (by have := hInfo0.2.1; rw [hMax10k] at this; omega)
  have hDP1_n : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat + 88 :=
    dataPtr_toNat_of_lt (by have := hInfo1.2.1; rw [hMax10k] at this; omega)
  have hDP2_n : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2).toNat + 88 :=
    dataPtr_toNat_of_lt (by have := hInfo2.2.1; rw [hMax10k] at this; omega)
  have hDP3_n : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat + 88 :=
    dataPtr_toNat_of_lt (by have := hInfo3.2.1; rw [hMax10k] at this; omega)
  have hDP5_n : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 88 :=
    dataPtr_toNat_of_lt (by have := hInfo5.2.1; rw [hMax10k] at this; omega)
  have hdV : DexPtrValid dData :=
    ⟨by dsimp only [dData]; rw [hDP0_n]; have := hInfo0.1; omega,
     by dsimp only [dData]; rw [hDP0_n]; have := hInfo0.2.1; rw [hOr0, hMax10k] at this; omega⟩
  have hmV : MktPtrValid mData :=
    ⟨by dsimp only [mData]; rw [hDP1_n]; have := hInfo1.1; omega,
     by dsimp only [mData]; rw [hDP1_n]; have := hInfo1.2.1; rw [hOr1, hMax10k] at this; omega⟩
  have hfV : PflPtrValid fData :=
    ⟨by dsimp only [fData]; rw [hDP2_n]; have := hInfo2.1; omega,
     by dsimp only [fData]; rw [hDP2_n]; have := hInfo2.2.1; rw [hOr2, hMax10k] at this; omega⟩
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have hDM := slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr0]; exact Nat.le_refl _) (by rw [hOr1]; exact Nat.le_refl _)
  have hDF := slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h2 (by omega) hnd0 hnd2 (by rw [hOr0]; exact Nat.le_refl _) (by rw [hOr2]; exact Nat.le_refl _)
  have hMF := slot_dataPtr_disjoint (progId := df.percProgId) hB h1 h2 (by omega) hnd1 hnd2 (by rw [hOr1]; exact Nat.le_refl _) (by rw [hOr2]; exact Nat.le_refl _)
  have hSetSpec := kernel_settleAndRefreshLeg_spec dData mData fData slotIdxU curSlot shortfall (mode == 0)
    sClk sSet hdV hmV hfV hSlotLt hDM hDF hMF (hSpCk.mono (by omega)) hSet
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, sDeb, hDeb, hFree⟩
  have hDebSpec := kernel_debitLegRaw_spec mData fData slotIdxU rawClose curSlot sMid sDeb hmV hfV hSlotLt hMF (hSpMid.mono (by omega)) hDeb
  have hFreeSpec := kernel_freeLegIfEmpty_spec fData slotIdxU sDeb sPost hfV hSlotLt hFree
  have hSlotGap : ∀ {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hij : i < j)
      (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
      (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size ≤
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat := by
    intro i j hi hj hij hndi hndj
    have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hi hj (by omega) hndi hndj
    have hL := accPtr_le_mono_of_valid hv (by omega : i ≤ j) (by rw [txAccSpecs_length]; exact hj)
    omega
  have hG12 := hSlotGap h1 h2 (by decide) hnd1 hnd2; rw [hOr1] at hG12
  have hG01 := hSlotGap h0 h1 (by decide) hnd0 hnd1; rw [hOr0] at hG01
  have hG13 := hSlotGap h1 h3 (by decide) hnd1 hnd3; rw [hOr1] at hG13
  have hG15 := hSlotGap h1 h5 (by decide) hnd1 hnd5; rw [hOr1] at hG15
  have hG02 := hSlotGap h0 h2 (by decide) hnd0 hnd2; rw [hOr0] at hG02
  have hG23 := hSlotGap h2 h3 (by decide) hnd2 hnd3; rw [hOr2] at hG23
  have hG25 := hSlotGap h2 h5 (by decide) hnd2 hnd5; rw [hOr2] at hG25
  have hPostNotLeg : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) 88 x ∨ inSpan dData DexOff.size x ∨
      inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 88 x ∨
      inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (88 + SPL_TOKEN_SIZE.toNat) x ∨
      inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (88 + SPL_TOKEN_SIZE.toNat) x →
      ¬ MemStackOr (LegRawFootprint mData fData slotIdxU) x ∧ ¬ FreeLegFootprint fData slotIdxU x := fun x hx => by
    have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := by
      rcases hx with h | h | h | h | h
      · have := hInfo2.1; unfold inSpanNat at h; omega
      · have := hdV.1; unfold inSpan at h; omega
      · have := hInfo0.1; unfold inSpanNat at h; omega
      · have := hInfo3.1; unfold inSpanNat at h; omega
      · have := hInfo5.1; unfold inSpanNat at h; omega
    have hInM_false : inSpan mData MktOff.size x → False := fun hm' => by
      rcases hx with h | h | h | h | h
      · unfold inSpanNat at h; unfold inSpan at hm'; dsimp only [mData] at hm'; rw [hDP1_n] at hm'; omega
      · exact not_inSpan_of_spansDisjoint hDM hm' h
      · unfold inSpanNat at h; unfold inSpan at hm'; dsimp only [mData] at hm'; rw [hDP1_n] at hm'; omega
      · unfold inSpanNat at h; unfold inSpan at hm'; dsimp only [mData] at hm'; rw [hDP1_n] at hm'; omega
      · unfold inSpanNat at h; unfold inSpan at hm'; dsimp only [mData] at hm'; rw [hDP1_n] at hm'; omega
    have hInF_false : inSpan fData PflOff.size x → False := fun hf' => by
      rcases hx with h | h | h | h | h
      · unfold inSpanNat at h; unfold inSpan at hf'; dsimp only [fData] at hf'; rw [hDP2_n] at hf'; omega
      · exact not_inSpan_of_spansDisjoint hDF hf' h
      · unfold inSpanNat at h; unfold inSpan at hf'; dsimp only [fData] at hf'; rw [hDP2_n] at hf'; omega
      · unfold inSpanNat at h; unfold inSpan at hf'; dsimp only [fData] at hf'; rw [hDP2_n] at hf'; omega
      · unfold inSpanNat at h; unfold inSpan at hf'; dsimp only [fData] at hf'; rw [hDP2_n] at hf'; omega
    refine ⟨fun h => h.elim hxSt fun hL => ?_, fun h => hInF_false (legPtrAt_inSpan_pfl hfV hSlotLt h)⟩
    rcases hL with h | h | h | h | h | h
    · exact hInM_false (hmV.inSpan_sub (by decide) h)
    · exact hInF_false (hfV.inSpan_sub (by decide) h)
    · exact hInF_false (hfV.inSpan_sub (by decide) h)
    · exact hInF_false (hfV.inSpan_sub (by decide) h)
    · exact hInF_false (hfV.inSpan_sub (by decide) h)
    · exact hInF_false (legPtrAt_inSpan_pfl hfV hSlotLt h)
  have hPostSlotEq : ∀ (j : Nat) (hj : j < metas.length) (hMem : j = 0 ∨ j = 2 ∨ j = 3 ∨ j = 5)
      (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat →
        x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat → sPost.mem x = sMid.mem x) ∧
      sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) =
        sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) := by
    intro j hj hMem hndj
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
    have hDPj := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; rw [hMax10k] at this; omega)
    have h80 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) ABI.accDataLenOffset 80 (by have := hIj.2.1; rw [hMax10k] at this; omega) rfl
    have hSub : ∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat →
        x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat →
        inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) 88 x ∨ inSpan dData DexOff.size x ∨
        inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 88 x ∨
        inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (88 + SPL_TOKEN_SIZE.toNat) x ∨
        inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (88 + SPL_TOKEN_SIZE.toNat) x := fun x hLo hHi => by
      have h88 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 = (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat := by omega
      rcases hMem with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl ⟨hLo, by omega⟩))
      · exact Or.inl ⟨hLo, by omega⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hLo, by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hLo, by omega⟩)))
    refine ⟨fun x hLo hHi => by
        have ⟨h1', h2'⟩ := hPostNotLeg x (hSub x hLo hHi)
        rw [hFreeSpec.1 x h2', hDebSpec.1 x h1'],
      readU64_eq_of_mem_agree (by rw [h80]; have := hIj.2.1; rw [hMax10k] at this; omega) fun x hx => by
        have hLo : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat := by unfold inSpanNat at hx; rw [h80] at hx; omega
        have hHi : x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat := by unfold inSpanNat at hx; rw [h80] at hx; omega
        have ⟨h1', h2'⟩ := hPostNotLeg x (hSub x hLo hHi)
        rw [hFreeSpec.1 x h2', hDebSpec.1 x h1']⟩
  have hPostF_cap : (sPost.readU64 (fData + PflOff.capital)).toNat + (sPost.readU64 (fData + PflOff.totalLockedMm)).toNat + liqFee.toNat =
      (sSet.readU64 (fData + PflOff.capital)).toNat + (sSet.readU64 (fData + PflOff.totalLockedMm)).toNat := by
    rw [hFreeSpec.2.2.1, hFreeSpec.2.2.2, hDebSpec.2.2.2.2.2.2.2.2.1, hMidCapEq, hFeeCapEq]
  have hFreeRawEq : sPost.readU64 (lp + LegOff.rawBasis) = sDeb.readU64 (lp + LegOff.rawBasis) := by
    have hFr := hFree; unfold Program.freeLegIfEmpty at hFr
    have hFr := bind_loadU8_ok hFr
    rcases ite_sol_cases_iff hFr with ⟨_, hFr⟩ | ⟨_, hFr⟩
    · have hFr := bind_loadU8_ok hFr; have hFr := bind_loadU64_ok hFr
      have hFr := bind_loadU64_ok hFr; have hFr := bind_loadU64_ok hFr
      rcases ite_sol_cases_iff hFr with ⟨hEmp, hZ⟩ | ⟨_, hFr⟩
      · simp only [Bool.and_eq_true, beq_iff_eq] at hEmp
        have hLpV' : SpanValid (Program.legPtrAt fData slotIdxU) PflOff.legStride := hLpV
        have hZ6 := zeroWordsLoop_zero_u64 (Program.legPtrAt fData slotIdxU) 13 0 (PflOff.legStride >>> 3) 6 sDeb sPost
          (by decide) (by decide) (by rw [u64_add_0]; have := hLpV'.2; have : PflOff.legStride.toNat = 104 := rfl; omega)
          (by decide) hZ
        rw [u64_add_0, show (6 : UInt64) * 8 = LegOff.rawBasis from rfl] at hZ6
        rw [hZ6, hEmp.1.1.2]
      · rw [pure_ok_iff] at hFr; rw [hFr.2]
    · rw [pure_ok_iff] at hFr; rw [hFr.2]
  have hPostRaw : (sPost.readU64 (lp + LegOff.rawBasis)).toNat =
      (if rawClose.toNat = (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat then 0
       else (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat - rawClose.toNat) := by
    have hDebRaw : sDeb.readU64 (lp + LegOff.rawBasis) = rawB - rawClose := by rw [hDebSpec.2.2.1, hMidRaw]
    rw [hFreeRawEq, hDebRaw, u64_sub_toNat_noWrap hLeRaw, ← hRawEqV1]
    by_cases hEq : rawClose.toNat = (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat
    · rw [ite_eq_left hEq, hEq, Nat.sub_self]
    · rw [ite_eq_right hEq]
  have hFeeHdr2 : ∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2).toNat ≤ x.toNat → x.toNat < fData.toNat →
      sFee.mem x = sPre.mem x := fun x hLo hHi => by
    have hxAccLo : ACC_MEM_LO.toNat ≤ x.toNat := by have := hInfo2.1; omega
    have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := by omega
    have hHiN : x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2).toNat + 88 := by dsimp only [fData] at hHi; rw [hDP2_n] at hHi; exact hHi
    have h64_3 := ptr_add_nat (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)) 64 64
      (by rw [hDP3_n]; have := hInfo3.2.1; rw [hMax10k] at this; omega) rfl
    have h64_5 := ptr_add_nat (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) 64 64
      (by rw [hDP5_n]; have := hInfo5.2.1; rw [hMax10k] at this; omega) rfl
    have h72_3 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) ABI.accLamportsOffset 72
      (by have := hInfo3.2.1; rw [hMax10k] at this; omega) rfl
    have h72_5 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) ABI.accLamportsOffset 72
      (by have := hInfo5.2.1; rw [hMax10k] at this; omega) rfl
    have hSubFee := hFeeFrame x hxAccLo
      (fun h => by have := hdV.inSpan_sub (by decide) h; unfold inSpan at this; dsimp only [dData] at this; rw [hDP0_n] at this; omega)
      (fun h => by have := hdV.inSpan_sub (by decide) h; unfold inSpan at this; dsimp only [dData] at this; rw [hDP0_n] at this; omega)
      (fun h => by have := hfV.inSpan_sub (by decide) h; unfold inSpan at this; dsimp only [fData] at this; rw [hDP2_n] at this; omega)
      (fun h => by have := hfV.inSpan_sub (by decide) h; unfold inSpan at this; dsimp only [fData] at this; rw [hDP2_n] at this; omega)
      (fun h => by have := legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) h); unfold inSpan at this; dsimp only [fData] at this; rw [hDP2_n] at this; omega)
      (fun _ => ⟨fun h => by unfold inSpan at h; rw [h64_5, hDP5_n] at h; omega,
          fun h => by unfold inSpan at h; rw [h64_3, hDP3_n] at h; omega,
          fun h => by unfold inSpan at h; rw [h72_5] at h; omega,
          fun h => by unfold inSpan at h; rw [h72_3] at h; omega⟩)
    rw [hSubFee, hPreFeeAgreeAll x hxAccLo, hSetSpec.1 x (fun hr => hr.elim hxSt fun hS => by
      rcases settleRefreshFootprint_sub hdV hmV hfV hSlotLt hS with h | h | h
      · unfold inSpan at h; dsimp only [dData] at h; rw [hDP0_n] at h; omega
      · unfold inSpan at h; dsimp only [mData] at h; rw [hDP1_n] at h; omega
      · unfold inSpan at h; dsimp only [fData] at h; rw [hDP2_n] at h; omega),
      hClkAcc x hxAccLo]
  have hPostHdr2 : (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2).toNat ≤ x.toNat →
        x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)).toNat → sPost.mem x = sPre.mem x) ∧
      sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + ABI.accDataLenOffset) =
        sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + ABI.accDataLenOffset) := by
    have hS := hPostSlotEq 2 h2 (Or.inr (Or.inl rfl)) hnd2
    have h80_2 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) ABI.accDataLenOffset 80
      (by have := hInfo2.2.1; rw [hMax10k] at this; omega) rfl
    have hFeeDL2 : sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + ABI.accDataLenOffset) =
        sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_agree (by rw [h80_2]; have := hInfo2.2.1; rw [hMax10k] at this; omega) fun x hx =>
        hFeeHdr2 x (by unfold inSpanNat at hx; rw [h80_2] at hx; omega) (by unfold inSpanNat at hx; rw [h80_2] at hx; dsimp only [fData]; rw [hDP2_n]; omega)
    exact ⟨fun x hLo hHi => (hS.1 x hLo hHi).trans ((hMidHdr2 x hLo hHi).trans (hFeeHdr2 x hLo hHi)),
      hS.2.trans (hMidDL2.trans hFeeDL2)⟩
  have hC2V := commitTx_writable_at_slot c metas signers sPost hWrt2 h2 rfl hnd2
  let vAcct2 := readChainAcctFromSlot sPost (metas[2]'h2).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (c.acctOrEmpty (metas[2]'h2).key).executable
  have hV2DL : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + ABI.accDataLenOffset)).toNat = PflOff.size.toNat := by
    rw [hPostHdr2.2, hInfo2.2.2.2.2.2.2.1, hOr2, UInt64.toNat_ofNat_of_lt' (by decide)]
  have hPflSz : PflOff.size.toNat = 976 := rfl
  have hV2Pfl64 : ∀ (o : UInt64), o.toNat + 8 ≤ PflOff.size.toNat →
      byteArrayReadU64 vAcct2.data o.toNat = sPost.readU64 (fData + o) := fun o ho => by
    have hInfo2' := hInfo2.2.1; rw [hOr2, hMax10k] at hInfo2'
    have hR := readChainAcctFromSlot_readU64 sPost (metas[2]'h2).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
      (c.acctOrEmpty (metas[2]'h2).key).executable o.toNat (by rw [hV2DL]; exact ho) (by omega)
    simpa [UInt64.ofNat_toNat] using hR
  have hV2Cap : acctPflTotalCap vAcct2 + liqFee.toNat =
      (sSet.readU64 (fData + PflOff.capital)).toNat + (sSet.readU64 (fData + PflOff.totalLockedMm)).toNat := by
    unfold acctPflTotalCap acctPflCapital acctPflTotalLockedMm
    rw [show PflOff.capital.toNat = (PflOff.capital : UInt64).toNat from rfl, hV2Pfl64 PflOff.capital (by decide),
        show PflOff.totalLockedMm.toNat = (PflOff.totalLockedMm : UInt64).toNat from rfl, hV2Pfl64 PflOff.totalLockedMm (by decide)]
    exact hPostF_cap
  have hV2Raw : (acctLegRawBasis vAcct2 slotIdxU.toNat).toNat =
      (if rawClose.toNat = (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat then 0
       else (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat - rawClose.toNat) := by
    have hLegOff : legOffNat slotIdxU.toNat = 144 + slotIdxU.toNat * 104 := rfl
    have h48 : LegOff.rawBasis.toNat = 48 := rfl
    have hMax : MAX_LEGS.toNat = 8 := rfl
    have hLpNat := legPtrAt_toNat hfV hSlotLt
    have hEqPtr : fData + UInt64.ofNat (legOffNat slotIdxU.toNat + LegOff.rawBasis.toNat) = lp + LegOff.rawBasis := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by rw [h48]; have := hfV.2; omega),
          u64_add_toNat_noWrap (by rw [hLpNat, h48]; have := hfV.2; omega), hLpNat, hLegOff]
      omega
    unfold acctLegRawBasis
    have hInfo2' := hInfo2.2.1; rw [hOr2, hMax10k] at hInfo2'
    have hR := readChainAcctFromSlot_readU64 sPost (metas[2]'h2).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
      (c.acctOrEmpty (metas[2]'h2).key).executable (legOffNat slotIdxU.toNat + LegOff.rawBasis.toNat)
      (by rw [hV2DL]; omega) (by omega)
    rw [hEqPtr] at hR; rw [hR]; exact hPostRaw
  refine ⟨vAcct2, hC2V, hV2Cap, hV2Raw, ?_, ?_⟩
  · intro hFeePos
    have ⟨hO3, hO5, hDL3, hDL5, hW3', hW5', hFee3, hFee5, hAmtLe5, hNoOv3⟩ := hFeeSpl hFeePos
    have h35_mid := hMidSpl hFeePos
    have hWrt3 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h3 hnd3 hW3'
    have hWrt5 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h5 hnd5 hW5'
    have hPost3 := hPostSlotEq 3 h3 (Or.inr (Or.inr (Or.inl rfl))) hnd3
    have hPost5 := hPostSlotEq 5 h5 (Or.inr (Or.inr (Or.inr rfl))) hnd5
    have h64_3 := ptr_add_nat (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)) 64 64
      (by rw [hDP3_n]; have := hInfo3.2.1; rw [hMax10k] at this; omega) rfl
    have h64_5 := ptr_add_nat (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) 64 64
      (by rw [hDP5_n]; have := hInfo5.2.1; rw [hMax10k] at this; omega) rfl
    have h72_3 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) ABI.accLamportsOffset 72
      (by have := hInfo3.2.1; rw [hMax10k] at this; omega) rfl
    have h72_5 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) ABI.accLamportsOffset 72
      (by have := hInfo5.2.1; rw [hMax10k] at this; omega) rfl
    have hEqDL : ∀ (j : Nat) (hj : j < metas.length) (hne0 : j ≠ 0) (hne1 : j ≠ 1) (hne2 : j ≠ 2)
        (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
        sPreFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) =
          sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) := fun j hj hne0 hne1 hne2 hndj => by
      have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
      have h80 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) ABI.accDataLenOffset 80 (by have := hIj.2.1; rw [hMax10k] at this; omega) rfl
      refine readU64_eq_of_mem_agree (by rw [h80]; have := hIj.2.1; rw [hMax10k] at this; omega) fun x hx =>
        hPreFeeAgreeNonSettle j hj hndj hne0 hne1 hne2 x ⟨by unfold inSpanNat at hx; rw [h80] at hx; omega,
          by unfold inSpanNat at hx; rw [h80] at hx; omega⟩
    have hSz3Or0 : (c.acctOrEmpty (metas[3]'h3).key).data.size = SPL_TOKEN_SIZE.toNat := by
      have hB3 := hB.2.1 (metas[3]'h3) (List.getElem_mem h3)
      have := congrArg UInt64.toNat (hInfo3.2.2.2.2.2.2.1.symm.trans hDL3)
      rwa [UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 2 ^ 64 := rfl; omega)] at this
    have hSz5Or0 : (c.acctOrEmpty (metas[5]'h5).key).data.size = SPL_TOKEN_SIZE.toNat := by
      have hB5 := hB.2.1 (metas[5]'h5) (List.getElem_mem h5)
      have := congrArg UInt64.toNat (hInfo5.2.2.2.2.2.2.1.symm.trans hDL5)
      rwa [UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 2 ^ 64 := rfl; omega)] at this
    have hFeeDL35 : ∀ (j : Nat) (hj : j < metas.length) (hj35 : j = 3 ∨ j = 5),
        sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) =
          sPreFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) := fun j hj hj35 => by
      have hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false := by
        rcases hj35 with rfl | rfl; exact hnd3; exact hnd5
      have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
      have h80 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) ABI.accDataLenOffset 80 (by have := hIj.2.1; rw [hMax10k] at this; omega) rfl
      refine readU64_eq_of_mem_agree (by rw [h80]; have := hIj.2.1; rw [hMax10k] at this; omega) fun x hx => by
        have hxLo : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 ≤ x.toNat := by unfold inSpanNat at hx; rw [h80] at hx; omega
        have hxHi : x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 := by unfold inSpanNat at hx; rw [h80] at hx; omega
        have hxAccLo : ACC_MEM_LO.toNat ≤ x.toNat := by have := hIj.1; omega
        have hLt01 := accPtr_le_mono_of_valid hv (show 0 ≤ 1 by decide) (by rw [txAccSpecs_length]; exact h1)
        have hLt02 := accPtr_le_mono_of_valid hv (show 0 ≤ 2 by decide) (by rw [txAccSpecs_length]; exact h2)
        have hLt0j := accPtr_le_mono_of_valid hv (Nat.zero_le j) (by rw [txAccSpecs_length]; exact hj)
        have hD0j := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 hj (by rcases hj35 with rfl | rfl <;> decide) hnd0 hndj
        have hD2j := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h2 hj (by rcases hj35 with rfl | rfl <;> decide) hnd2 hndj
        have hD35 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h3 h5 (by decide) hnd3 hnd5
        rw [hOr0, hDexSz'] at hD0j
        rw [hOr2, hPflSz'] at hD2j
        rw [hSz3Or0, hSz5Or0, show SPL_TOKEN_SIZE.toNat = 165 from rfl] at hD35
        dsimp only at hD0j hD2j hD35
        have hSzj : (c.acctOrEmpty (metas[j]'hj).key).data.size = 165 := by
          rcases hj35 with rfl | rfl
          · rw [hSz3Or0]; rfl
          · rw [hSz5Or0]; rfl
        rw [hSzj] at hD0j hD2j
        have h8n : (8 : UInt64).toNat = 8 := rfl
        have h65n : (65 : UInt64).toNat = 65 := rfl
        exact hFeeFrame x hxAccLo
          (fun h => by have := hdV.inSpan_sub (by decide) h; unfold inSpan at this; dsimp only [dData] at this; rw [hDP0_n] at this; rcases hD0j with hc | hc <;> omega)
          (fun h => by have := hdV.inSpan_sub (by decide) h; unfold inSpan at this; dsimp only [dData] at this; rw [hDP0_n] at this; rcases hD0j with hc | hc <;> omega)
          (fun h => by have := hfV.inSpan_sub (by decide) h; unfold inSpan at this; dsimp only [fData] at this; rw [hDP2_n] at this; rcases hD2j with hc | hc <;> omega)
          (fun h => by have := hfV.inSpan_sub (by decide) h; unfold inSpan at this; dsimp only [fData] at this; rw [hDP2_n] at this; rcases hD2j with hc | hc <;> omega)
          (fun h => by have := legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) h); unfold inSpan at this; dsimp only [fData] at this; rw [hDP2_n] at this; rcases hD2j with hc | hc <;> omega)
          (fun _ => ⟨
            (fun h => by
              unfold inSpan at h; rw [h64_5, hDP5_n] at h
              rcases hj35 with rfl | rfl
              · rcases hD35 with hc | hc <;> omega
              · omega),
            (fun h => by
              unfold inSpan at h; rw [h64_3, hDP3_n] at h
              rcases hj35 with rfl | rfl
              · omega
              · rcases hD35 with hc | hc <;> omega),
            (fun h => by
              unfold inSpan at h; rw [h72_5] at h
              rcases hj35 with rfl | rfl
              · rcases hD35 with hc | hc <;> omega
              · omega),
            (fun h => by
              unfold inSpan at h; rw [h72_3] at h
              rcases hj35 with rfl | rfl
              · omega
              · rcases hD35 with hc | hc <;> omega)⟩)
    have hDL3Post : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset)).toNat = SPL_TOKEN_SIZE.toNat := by
      rw [hPost3.2, h35_mid.2.2.2.2.1, hFeeDL35 3 h3 (Or.inl rfl), hEqDL 3 h3 (by decide) (by decide) (by decide) hnd3,
          show sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) = SPL_TOKEN_SIZE from hDL3]
    have hDL5Post : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset)).toNat = SPL_TOKEN_SIZE.toNat := by
      rw [hPost5.2, h35_mid.2.2.2.2.2, hFeeDL35 5 h5 (Or.inr rfl), hEqDL 5 h5 (by decide) (by decide) (by decide) hnd5,
          show sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset) = SPL_TOKEN_SIZE from hDL5]
    have h64Sz : UInt64.size = 2 ^ 64 := rfl
    have hSz3Or : (c.acctOrEmpty (metas[3]'h3).key).data.size = SPL_TOKEN_SIZE.toNat := by
      have hB3 := hB.2.1 (metas[3]'h3) (List.getElem_mem h3)
      have := congrArg UInt64.toNat (hInfo3.2.2.2.2.2.2.1.symm.trans hDL3)
      rw [UInt64.toNat_ofNat_of_lt' (by rw [h64Sz]; omega)] at this; exact this
    have hSz5Or : (c.acctOrEmpty (metas[5]'h5).key).data.size = SPL_TOKEN_SIZE.toNat := by
      have hB5 := hB.2.1 (metas[5]'h5) (List.getElem_mem h5)
      have := congrArg UInt64.toNat (hInfo5.2.2.2.2.2.2.1.symm.trans hDL5)
      rw [UInt64.toNat_ofNat_of_lt' (by rw [h64Sz]; omega)] at this; exact this
    obtain ⟨lt1, hlt1⟩ : ∃ lt1 : ChainAcct, c.accts (metas[3]'h3).key = some lt1 := by
      cases hc : c.accts (metas[3]'h3).key with
      | none => exfalso; have : (c.acctOrEmpty (metas[3]'h3).key).data.size = 0 := by unfold Chain.acctOrEmpty; rw [hc]; rfl
                rw [hSz3Or] at this; exact absurd this (by decide)
      | some a => exact ⟨a, rfl⟩
    obtain ⟨vp1, hvp1⟩ : ∃ vp1 : ChainAcct, c.accts (metas[5]'h5).key = some vp1 := by
      cases hc : c.accts (metas[5]'h5).key with
      | none => exfalso; have : (c.acctOrEmpty (metas[5]'h5).key).data.size = 0 := by unfold Chain.acctOrEmpty; rw [hc]; rfl
                rw [hSz5Or] at this; exact absurd this (by decide)
      | some a => exact ⟨a, rfl⟩
    have hLt1Sz : lt1.data.size = SPL_TOKEN_SIZE.toNat := by unfold Chain.acctOrEmpty at hSz3Or; rw [hlt1] at hSz3Or; exact hSz3Or
    have hVp1Sz : vp1.data.size = SPL_TOKEN_SIZE.toNat := by unfold Chain.acctOrEmpty at hSz5Or; rw [hvp1] at hSz5Or; exact hSz5Or
    have hLt1Own : lt1.owner = splTokenProgId := by
      have := hInfo3.2.2.2.2.1; unfold Chain.acctOrEmpty at this; rw [hlt1] at this; exact this.symm.trans hO3
    have hVp1Own : vp1.owner = splTokenProgId := by
      have := hInfo5.2.2.2.2.1; unfold Chain.acctOrEmpty at this; rw [hvp1] at this; exact this.symm.trans hO5
    have hC2_3 := commitTx_writable_at_slot c metas signers sPost hWrt3 h3 rfl hnd3
    have hC2_5 := commitTx_writable_at_slot c metas signers sPost hWrt5 h5 rfl hnd5
    let lt2 := readChainAcctFromSlot sPost (metas[3]'h3).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (c.acctOrEmpty (metas[3]'h3).key).executable
    let vp2 := readChainAcctFromSlot sPost (metas[5]'h5).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (c.acctOrEmpty (metas[5]'h5).key).executable
    have hPostTok64 : ∀ (j : Nat) (hj : j < metas.length) (hj35 : j = 3 ∨ j = 5),
        sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) =
          sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) := fun j hj hj35 => by
      have hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false := by
        rcases hj35 with rfl | rfl; exact hnd3; exact hnd5
      have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
      have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; rw [hMax10k] at this; omega)
      have h64 := ptr_add_nat (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) 64 64 (by rw [hDP]; have := hIj.2.1; rw [hMax10k] at this; omega) rfl
      refine readU64_eq_of_mem_agree (by rw [h64, hDP]; have := hIj.2.1; rw [hMax10k] at this; omega) fun x hx => ?_
      have hLo : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat := by unfold inSpanNat at hx; rw [h64, hDP] at hx; omega
      have hHi : x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + (88 + SPL_TOKEN_SIZE.toNat) := by
        unfold inSpanNat at hx; rw [h64, hDP] at hx; have : SPL_TOKEN_SIZE.toNat = 165 := rfl; omega
      have ⟨h1', h2'⟩ := hPostNotLeg x (by
        rcases hj35 with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hLo, hHi⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hLo, hHi⟩))))
      rw [hFreeSpec.1 x h2', hDebSpec.1 x h1']
    have hPreFeeTok64 : ∀ (j : Nat) (hj : j < metas.length) (hne0 : j ≠ 0) (hne1 : j ≠ 1) (hne2 : j ≠ 2)
        (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
        (hSzTok : (c.acctOrEmpty (metas[j]'hj).key).data.size = SPL_TOKEN_SIZE.toNat),
        sPreFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) =
          sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) := fun j hj hne0 hne1 hne2 hndj hSzTok => by
      have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
      have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; rw [hMax10k] at this; omega)
      have h64 := ptr_add_nat (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) 64 64 (by rw [hDP]; have := hIj.2.1; rw [hMax10k] at this; omega) rfl
      refine readU64_eq_of_mem_agree (by rw [h64, hDP]; have := hIj.2.1; rw [hMax10k] at this; omega) fun x hx =>
        hPreFeeAgreeNonSettle j hj hndj hne0 hne1 hne2 x ⟨by unfold inSpanNat at hx; rw [h64, hDP] at hx; omega,
          by unfold inSpanNat at hx; rw [h64, hDP] at hx; have : SPL_TOKEN_SIZE.toNat = 165 := rfl; rw [hSzTok]; omega⟩
    have hPre3_64 : byteArrayReadU64 lt1.data 64 = sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) := by
      have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h3 hnd3 (off := 64) (by rw [hSz3Or]; decide)
      rw [show (Chain.acctOrEmpty c (metas[3]'h3).key) = lt1 from by unfold Chain.acctOrEmpty; rw [hlt1]] at hR
      exact hR.symm
    have hPre5_64 : byteArrayReadU64 vp1.data 64 = sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) := by
      have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h5 hnd5 (off := 64) (by rw [hSz5Or]; decide)
      rw [show (Chain.acctOrEmpty c (metas[5]'h5).key) = vp1 from by unfold Chain.acctOrEmpty; rw [hvp1]] at hR
      exact hR.symm
    have hLt2Bal : (byteArrayReadU64 lt2.data 64).toNat = (byteArrayReadU64 lt1.data 64).toNat + liqFee.toNat := by
      have hInfo3' := hInfo3.2.1; rw [hSz3Or, hMax10k] at hInfo3'
      have hR2 := readChainAcctFromSlot_readU64 sPost (metas[3]'h3).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)
        (c.acctOrEmpty (metas[3]'h3).key).executable 64 (by rw [hDL3Post]; decide) (by omega)
      change byteArrayReadU64 lt2.data 64 = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) at hR2
      rw [hR2, hPostTok64 3 h3 (Or.inl rfl), h35_mid.1, hFee3, u64_add_toNat_noWrap hNoOv3, ← hPre3_64]
    have hVp2Bal : (byteArrayReadU64 vp2.data 64).toNat + liqFee.toNat = (byteArrayReadU64 vp1.data 64).toNat := by
      have hInfo5' := hInfo5.2.1; rw [hSz5Or, hMax10k] at hInfo5'
      have hR2 := readChainAcctFromSlot_readU64 sPost (metas[5]'h5).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
        (c.acctOrEmpty (metas[5]'h5).key).executable 64 (by rw [hDL5Post]; decide) (by omega)
      change byteArrayReadU64 vp2.data 64 = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) at hR2
      have hAmtLe5' : liqFee.toNat ≤ (byteArrayReadU64 vp1.data 64).toNat := by
        rw [← hPre5_64] at hAmtLe5; exact hAmtLe5
      rw [hR2, hPostTok64 5 h5 (Or.inr rfl), h35_mid.2.1, hFee5, u64_sub_toNat_noWrap hAmtLe5, ← hPre5_64]; omega
    exact ⟨lt1, vp1, lt2, vp2, hlt1, hvp1, hC2_3, hC2_5, hLt1Own, hVp1Own, hLt1Sz, hVp1Sz, hLt2Bal, hVp2Bal⟩
  · intro hM0
    have ⟨hMidDC, hMidVB, hMidDL0, hMidHdr0⟩ := hMidDex hM0
    have hPost0 := hPostSlotEq 0 h0 (Or.inl rfl) hnd0
    have hDL0Post : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset)).toNat = DexOff.size.toNat := by
      have hFeeDL0 : sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset) =
          sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset) := by
        have h80 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) ABI.accDataLenOffset 80
          (by have := hInfo0.2.1; rw [hMax10k] at this; omega) rfl
        have hLt01 := accPtr_le_mono_of_valid hv (show 0 ≤ 1 by decide) (by rw [txAccSpecs_length]; exact h1)
        have hLt02 := accPtr_le_mono_of_valid hv (show 0 ≤ 2 by decide) (by rw [txAccSpecs_length]; exact h2)
        have hLt03 := accPtr_le_mono_of_valid hv (show 0 ≤ 3 by decide) (by rw [txAccSpecs_length]; exact h3)
        have hLt35 := accPtr_le_mono_of_valid hv (show 3 ≤ 5 by decide) (by rw [txAccSpecs_length]; exact h5)
        have hD03 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 h3 (by decide) hnd0 hnd3
        rw [hOr0, hDexSz'] at hD03
        have h64_3 := ptr_add_nat (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)) 64 64
          (by rw [hDP3_n]; have := hInfo3.2.1; rw [hMax10k] at this; omega) rfl
        have h64_5 := ptr_add_nat (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) 64 64
          (by rw [hDP5_n]; have := hInfo5.2.1; rw [hMax10k] at this; omega) rfl
        have h72_3 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) ABI.accLamportsOffset 72
          (by have := hInfo3.2.1; rw [hMax10k] at this; omega) rfl
        have h72_5 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) ABI.accLamportsOffset 72
          (by have := hInfo5.2.1; rw [hMax10k] at this; omega) rfl
        refine readU64_eq_of_mem_agree (by rw [h80]; have := hInfo0.2.1; rw [hMax10k] at this; omega) fun x hx => ?_
        have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; rw [h80] at hx; have := hInfo0.1; omega
        have hxHi : x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 88 := by unfold inSpanNat at hx; rw [h80] at hx; omega
        have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := by omega
        have hSubFee := hFeeFrame x hxLo
          (fun h => by have := hdV.inSpan_sub (by decide) h; unfold inSpan at this; dsimp only [dData] at this; rw [hDP0_n] at this; omega)
          (fun h => by have := hdV.inSpan_sub (by decide) h; unfold inSpan at this; dsimp only [dData] at this; rw [hDP0_n] at this; omega)
          (fun h => by have := hfV.inSpan_sub (by decide) h; unfold inSpan at this; dsimp only [fData] at this; rw [hDP2_n] at this; omega)
          (fun h => by have := hfV.inSpan_sub (by decide) h; unfold inSpan at this; dsimp only [fData] at this; rw [hDP2_n] at this; omega)
          (fun h => by have := legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) h); unfold inSpan at this; dsimp only [fData] at this; rw [hDP2_n] at this; omega)
          (fun _ => ⟨fun h => by unfold inSpan at h; rw [h64_5, hDP5_n] at h; omega,
            fun h => by unfold inSpan at h; rw [h64_3, hDP3_n] at h; omega,
            fun h => by unfold inSpan at h; rw [h72_5] at h; omega,
            fun h => by unfold inSpan at h; rw [h72_3] at h; omega⟩)
        rw [hSubFee, hPreFeeAgreeAll x hxLo, hSetSpec.1 x (fun hr => hr.elim hxSt fun hS => by
          rcases settleRefreshFootprint_sub hdV hmV hfV hSlotLt hS with h | h | h
          · unfold inSpan at h; dsimp only [dData] at h; rw [hDP0_n] at h; omega
          · unfold inSpan at h; dsimp only [mData] at h; rw [hDP1_n] at h; omega
          · unfold inSpan at h; dsimp only [fData] at h; rw [hDP2_n] at h; omega),
          hClkAcc x hxLo]
      rw [hPost0.2, hMidDL0, hFeeDL0, hInfo0.2.2.2.2.2.2.1, hOr0, UInt64.toNat_ofNat_of_lt' (by decide)]
    have hPostDex64 : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → sPost.readU64 (dData + o) = sMid.readU64 (dData + o) := fun o ho =>
      (readU64_eq_of_memEqRange (hdV.off_noWrap ho (by decide)).2.1 fun x hx =>
        hFreeSpec.1 x (hPostNotLeg x (Or.inr (Or.inl (hdV.inSpan_sub ho hx)))).2).trans
      (readU64_eq_of_memEqRange (hdV.off_noWrap ho (by decide)).2.1 fun x hx =>
        hDebSpec.1 x (hPostNotLeg x (Or.inr (Or.inl (hdV.inSpan_sub ho hx)))).1)
    have hC2D := commitTx_writable_at_slot c metas signers sPost hWrt0 h0 rfl hnd0
    let dAcct2 := readChainAcctFromSlot sPost (metas[0]'h0).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (c.acctOrEmpty (metas[0]'h0).key).executable
    have hD2_64 : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat →
        byteArrayReadU64 dAcct2.data o.toNat = sPost.readU64 (dData + o) := fun o ho => by
      have hR := readChainAcctFromSlot_readU64 sPost (metas[0]'h0).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
        (c.acctOrEmpty (metas[0]'h0).key).executable o.toNat (by rw [hDL0Post]; exact ho) (by have := hInfo0.2.1; rw [hOr0, hdSz, hMax10k] at *; omega)
      simpa [UInt64.ofNat_toNat] using hR
    refine ⟨dAcct2, hC2D, ?_, ?_⟩
    · unfold acctDexTotalCapital; rw [show DexOff.totalCapital.toNat = (DexOff.totalCapital : UInt64).toNat from rfl,
        hD2_64 DexOff.totalCapital (by decide), hPostDex64 DexOff.totalCapital (by decide), hMidDC]; exact hFeeDC
    · unfold acctDexVaultBalance; rw [show DexOff.vaultBalance.toNat = (DexOff.vaultBalance : UInt64).toNat from rfl,
        hD2_64 DexOff.vaultBalance (by decide), hPostDex64 DexOff.vaultBalance (by decide), hMidVB]; exact hFeeVB

private theorem op12_pre_fee_step
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hB : AgaveTxBounds c metas signers ix)
    (h1 : 1 < metas.length)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (mAcct1 vAcct1 : ChainAcct) (hm1 : c.accts (metas[1]'h1).key = some mAcct1)
    (hmLive : isLiveMktAcct df.percProgId mAcct1)
    (hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)))
    (hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)))
    (hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)))
    (hDM : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size)
    (hMF : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size)
    (mode : UInt8) (slotIdxU curSlot rawClose remRaw shortfall freeCap legLock legMm posPnl : UInt64)
    (hSlotLt : slotIdxU.toNat < MAX_LEGS.toNat)
    (sClk sSet sPost : SvmState)
    (hAccM1 : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)).toNat)
    (hLegSideV : acctLegSide vAcct1 slotIdxU.toNat =
      sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.side))
    (hSpCk : StackRoom sClk 3900)
    (hSpSet : StackRoom sSet 3844)
    (hClkAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hSetSpec : memEqOutside sSet.mem sClk.mem
      (MemStackOr (SettleRefreshFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU (mode == 0))))
    (hStSet : StackStep sClk sSet 56)
    (hMetaSet : SvmMetaEq sClk sSet)
    (k : Ptr → UInt64 → UInt64 → SolanaM Unit)
    (hPeel : ((do
      let specs := txAccSpecs c metas signers
      let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
      let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
      let lp := Program.legPtrAt fData slotIdxU
      let side := sClk.readU8 (lp + LegOff.side)
      let progId := afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size
      let n := UInt64.ofNat specs.length
      let mktArr ← stackAlloc 8
      storeU64 mktArr 0 (accPtr ACC_MEM_LO specs 1)
      let (trailStart, trailCnt) ← if mode == 1 then do
          SolanaM.require (n >= 9) Err.notEnoughAccountKeys
          let lpTmp ← AccountView.nextCursor (accPtr ACC_MEM_LO specs 6)
          let loTmp ← AccountView.nextCursor lpTmp
          let tc := if n > 9 then n - 9 else 0
          let ts ← if tc > 0 then AccountView.nextCursor loTmp else pure (0 : UInt64)
          pure (ts, tc)
        else do
          let tc := if n > 7 then n - 7 else 0
          let ts ← if tc > 0 then AccountView.nextCursor (accPtr ACC_MEM_LO specs 6) else pure (0 : UInt64)
          pure (ts, tc)
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 progId; storeU64 freshCtx 8 mktArr; storeU64 freshCtx 16 1
      storeU64 freshCtx 24 trailStart; storeU64 freshCtx 32 trailCnt
      Program.checkAllLegsFreshLoop fData freshCtx curSlot 0 false
      let availCap ← checkedAdd64 freeCap legLock
      let eq ← checkedAdd64 availCap posPnl
      SolanaM.require (shortfall > 0 || eq < legMm) PErr.positionHealthy
      SolanaM.require (mode == 1 || shortfall > 0) PErr.invalidParams
      let markP ← loadU64 mData MktOff.markPrice
      let adlSide ← loadU64 mData (if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)
      let closeEff ← Math.mulDiv64 rawClose adlSide ADL_ONE
      let notional ← Math.mulDiv64Ceil closeEff markP POS_SCALE
      let maxFee ← Math.mulDiv64 notional (← loadU64 mData MktOff.liqFeeBps) BPS_DEN
      let liqFee := if maxFee < availCap then maxFee else availCap
      if remRaw > 0 then
        let minMm ← loadU64 mData MktOff.minMm
        let mmBps ← loadU64 mData MktOff.mmBps
        let remEff ← Math.mulDiv64 remRaw adlSide ADL_ONE
        let remMm ← Program.computeMarginWithFloor remEff markP mmBps minMm
        let postAvail := availCap - liqFee
        let postEq ← checkedAdd64 postAvail posPnl
        SolanaM.require (remEff > 0 && postAvail > 0 && postEq >= remMm && remMm >= minMm) PErr.invalidParams
      k freshCtx availCap liqFee) : SolanaM Unit) sSet = .ok () sPost) :
    ∃ (sPreFee : SvmState) (freshCtx availCap liqFee : UInt64),
      AccMemUnchanged sSet sPreFee ∧ StackRoom sPreFee 3500 ∧ SvmMetaEq sClk sPreFee ∧
      availCap.toNat = freeCap.toNat + legLock.toNat ∧
      (0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat + posPnl.toNat < legMm.toNat) ∧
      (0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat < legMm.toNat) ∧
      (mode = 1 ∨ 0 < shortfall.toNat) ∧
      liqFee.toNat ≤ availCap.toNat ∧
      (let side := acctLegSide vAcct1 slotIdxU.toNat
       let adlSide := if side == SIDE_LONG then acctMktAdlLong mAcct1 else acctMktAdlShort mAcct1
       let closeEff := floorMulDiv rawClose.toNat adlSide.toNat ADL_ONE.toNat
       let effNotional := ceilMulDiv closeEff (acctMktMarkPrice mAcct1).toNat POS_SCALE.toNat
       let maxFee := floorMulDiv effNotional (acctMktLiqFeeBps mAcct1).toNat BPS_DEN.toNat
       liqFee.toNat = min maxFee (freeCap.toNat + legLock.toNat)) ∧
      k freshCtx availCap liqFee sPreFee = .ok () sPost := by
  let specs := txAccSpecs c metas signers
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
  let lp := Program.legPtrAt fData slotIdxU
  let side := sClk.readU8 (lp + LegOff.side)
  have hStackWrite : ∀ (base off w : UInt64) (sz : Nat),
      base.toNat + sz ≤ STACK_MEM_HI.toNat → off.toNat + w.toNat ≤ sz → 0 < w.toNat →
      ∀ x : UInt64, inSpan (base + off) w x → x.toNat < STACK_MEM_HI.toNat := by
    intro base off w sz hSub hFit _ x hx
    have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
    have hAdd : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    unfold inSpan at hx; rw [hAdd] at hx; omega
  have hStackStore64 : ∀ (base off v : UInt64) (sz : Nat) (st : SvmState),
      base.toNat + sz ≤ STACK_MEM_HI.toNat → off.toNat + 8 ≤ sz →
      AccMemUnchanged st (st.writeU64 (base + off) v) := by
    intro base off v sz st hSub hFit x hx
    have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
    have hNW : (base + off).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega)]; omega
    exact mem_writeU64_outside_span st (base + off) x v hNW fun hin => hx (hStackWrite base off 8 sz hSub hFit (by decide) x hin)
  have h8u : (8 : UInt64).toNat = 8 := rfl; have h40u : (40 : UInt64).toNat = 40 := rfl
  have hAlign8  : ((8  : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 8  := by decide
  have hAlign40 : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨mktArr, sM1, hAl1, hPeel⟩
  rw [stackAlloc_ok_iff] at hAl1; rcases hAl1 with ⟨hMAEq, hsM1⟩; rw [hAlign8] at hMAEq
  have hGeSet8 : (8 : UInt64).toNat ≤ sSet.stackSp.toNat := by have := hSpSet.1; omega
  have hMA8 : mktArr.toNat + 8 ≤ STACK_MEM_HI.toNat := by
    rw [hMAEq, u64_sub_toNat_noWrap hGeSet8, h8u]; have := hSpSet.1; have := hSpSet.2; omega
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨_, sM2, hStM, hPeel⟩; rw [storeU64_ok_iff] at hStM
  have hAccM2 : AccMemUnchanged sSet sM2 := fun x hx => by
    rw [hStM]; exact (hStackStore64 mktArr 0 _ 8 sM1 hMA8 (by decide) x hx).trans (by rw [hsM1])
  have hStM2 : StackStep sSet sM2 8 := by
    have hSp : sM2.stackSp = sSet.stackSp - 8 := by rw [hStM, hsM1]; simp only [writeU64_stackSp]; exact hMAEq
    exact ⟨by rw [hSp, u64_sub_toNat_noWrap hGeSet8, h8u]; exact Nat.le_refl _,
           by rw [hSp, u64_sub_toNat_noWrap hGeSet8, h8u]; omega⟩
  have hMetaM2 : SvmMetaEq sSet sM2 := by rw [hStM, hsM1]; exact ⟨rfl, rfl, rfl⟩
  have hSpM2 : StackRoom sM2 3836 := hStM2.room_after (need := 3836) hSpSet
  let progId : Ptr := afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size
  let n : UInt64 := UInt64.ofNat specs.length
  have hTrailElim : ∀ (k0 : Ptr × UInt64 → SolanaM Unit),
      ((do let p ← if mode == 1 then do
               SolanaM.require (n >= 9) Err.notEnoughAccountKeys
               let lpTmp ← AccountView.nextCursor (accPtr ACC_MEM_LO specs 6)
               let loTmp ← AccountView.nextCursor lpTmp
               let tc := if n > 9 then n - 9 else 0
               let ts ← if tc > 0 then AccountView.nextCursor loTmp else pure (0 : UInt64)
               pure (ts, tc)
             else do
               let tc := if n > 7 then n - 7 else 0
               let ts ← if tc > 0 then AccountView.nextCursor (accPtr ACC_MEM_LO specs 6) else pure (0 : UInt64)
               pure (ts, tc)
           k0 p) : SolanaM Unit) sM2 = .ok () sPost →
      ∃ trailStart trailCnt : UInt64, k0 (trailStart, trailCnt) sM2 = .ok () sPost := fun k0 h0 => by
    dsimp only at h0
    rcases ite_sol_cases h0 with ha | hb
    · rcases bind_require_ok ha with ⟨_, ha⟩
      rcases bind_pureM_ok (PureM.nextCursor _) ha with ⟨_, _, ha⟩
      rcases bind_pureM_ok (PureM.nextCursor _) ha with ⟨_, _, ha⟩
      rcases ite_sol_cases ha with hc | hd
      · rcases bind_pureM_ok (PureM.nextCursor _) hc with ⟨ts, _, hc⟩
        rw [bind_ok_iff] at hc; rcases hc with ⟨⟨ts', tc'⟩, _, hP, hk⟩; rw [pure_ok_iff] at hP; cases hP.2; exact ⟨ts', tc', hk⟩
      · rw [bind_ok_iff] at hd; rcases hd with ⟨_, _, hP0, hd⟩; rw [pure_ok_iff] at hP0; cases hP0.2
        rw [bind_ok_iff] at hd; rcases hd with ⟨⟨ts', tc'⟩, _, hP, hk⟩; rw [pure_ok_iff] at hP; cases hP.2; exact ⟨ts', tc', hk⟩
    · rcases ite_sol_cases hb with hc | hd
      · rcases bind_pureM_ok (PureM.nextCursor _) hc with ⟨ts, _, hc⟩
        rw [bind_ok_iff] at hc; rcases hc with ⟨⟨ts', tc'⟩, _, hP, hk⟩; rw [pure_ok_iff] at hP; cases hP.2; exact ⟨ts', tc', hk⟩
      · rw [bind_ok_iff] at hd; rcases hd with ⟨_, _, hP0, hd⟩; rw [pure_ok_iff] at hP0; cases hP0.2
        rw [bind_ok_iff] at hd; rcases hd with ⟨⟨ts', tc'⟩, _, hP, hk⟩; rw [pure_ok_iff] at hP; cases hP.2; exact ⟨ts', tc', hk⟩
  rcases hTrailElim _ hPeel with ⟨trailStart, trailCnt, hPeel⟩
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨freshCtx, sF0, hAl2, hPeel⟩
  rw [stackAlloc_ok_iff] at hAl2; rcases hAl2 with ⟨hFEq, hsF0⟩; rw [hAlign40] at hFEq
  have hGeM2_40 : (40 : UInt64).toNat ≤ sM2.stackSp.toNat := by have := hSpM2.1; omega
  have hF40 : freshCtx.toNat + 40 ≤ STACK_MEM_HI.toNat := by
    rw [hFEq, u64_sub_toNat_noWrap hGeM2_40, h40u]; have := hSpM2.1; have := hSpM2.2; omega
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨_, sF1, hStF0, hPeel⟩; rw [storeU64_ok_iff] at hStF0
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨_, sF2, hStF1, hPeel⟩; rw [storeU64_ok_iff] at hStF1
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨_, sF3, hStF2, hPeel⟩; rw [storeU64_ok_iff] at hStF2
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨_, sF4, hStF3, hPeel⟩; rw [storeU64_ok_iff] at hStF3
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨_, sF5, hStF4, hPeel⟩; rw [storeU64_ok_iff] at hStF4
  have hAccF5 : AccMemUnchanged sM2 sF5 := by
    have ha0 : AccMemUnchanged sM2 sF1 := fun x hx => by rw [hStF0]; exact (hStackStore64 freshCtx 0 progId 40 sF0 hF40 (by decide) x hx).trans (by rw [hsF0])
    have ha1 : AccMemUnchanged sF1 sF2 := by rw [hStF1]; exact hStackStore64 freshCtx 8 mktArr 40 sF1 hF40 (by decide)
    have ha2 : AccMemUnchanged sF2 sF3 := by rw [hStF2]; exact hStackStore64 freshCtx 16 1 40 sF2 hF40 (by decide)
    have ha3 : AccMemUnchanged sF3 sF4 := by rw [hStF3]; exact hStackStore64 freshCtx 24 trailStart 40 sF3 hF40 (by decide)
    have ha4 : AccMemUnchanged sF4 sF5 := by rw [hStF4]; exact hStackStore64 freshCtx 32 trailCnt 40 sF4 hF40 (by decide)
    exact (((ha0.trans ha1).trans ha2).trans ha3).trans ha4
  have hStF5 : StackStep sM2 sF5 40 := by
    have hSp : sF5.stackSp = sM2.stackSp - 40 := by
      rw [hStF4, hStF3, hStF2, hStF1, hStF0, hsF0]; simp only [writeU64_stackSp]; exact hFEq
    exact ⟨by rw [hSp, u64_sub_toNat_noWrap hGeM2_40, h40u]; exact Nat.le_refl _,
           by rw [hSp, u64_sub_toNat_noWrap hGeM2_40, h40u]; omega⟩
  have hMetaF5 : SvmMetaEq sM2 sF5 := by rw [hStF4, hStF3, hStF2, hStF1, hStF0, hsF0]; exact ⟨rfl, rfl, rfl⟩
  have hSpF5 : StackRoom sF5 3796 := hStF5.room_after (need := 3796) hSpM2
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨_, sFr, hFr, hPeel⟩
  have h192 : (MAX_LEGS - 0).toNat * 24 = 192 := by decide
  have ⟨hAccFr, hStFr0⟩ := kernel_checkAllLegsFreshLoop_spec fData freshCtx curSlot 0 false sF5 sFr
    (by rw [h192]; exact hSpF5.mono (by omega)) hFr
  have hStFr : StackStep sF5 sFr 192 := by rw [h192] at hStFr0; exact hStFr0
  have hMetaFr := checkAllLegsFreshLoop_meta fData freshCtx curSlot 0 false sF5 () sFr hFr
  have hSpFr : StackRoom sFr 3604 := hStFr.room_after (need := 3604) hSpF5
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hPeel with ⟨availCap, hAv, hPeel⟩
  have hAvNat : availCap.toNat = freeCap.toNat + legLock.toNat := by
    have := (checkedAdd64_ok_iff _ _ _ _ _).mp hAv; rw [this.2.1]; exact u64_add_toNat_noWrap this.1
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hPeel with ⟨eq, hEqA, hPeel⟩
  have hEqNat : eq.toNat = freeCap.toNat + legLock.toNat + posPnl.toNat := by
    have := (checkedAdd64_ok_iff _ _ _ _ _).mp hEqA; rw [this.2.1, u64_add_toNat_noWrap this.1, hAvNat]
  rcases bind_require_ok hPeel with ⟨hTrigB, hPeel⟩
  have hTrig : 0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat + posPnl.toNat < legMm.toNat := by
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hTrigB
    rw [← hEqNat]
    exact hTrigB.elim (fun ha => Or.inl (UInt64.lt_iff_toNat_lt.mp ha))
      (fun hb => Or.inr (UInt64.lt_iff_toNat_lt.mp hb))
  have hTrigAvail : 0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat < legMm.toNat :=
    hTrig.elim Or.inl (fun hb => Or.inr (by omega))
  rcases bind_require_ok hPeel with ⟨hS1aB, hPeel⟩
  have hS1a : mode = 1 ∨ 0 < shortfall.toNat := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hS1aB
    exact hS1aB.elim Or.inl (fun hb => Or.inr (UInt64.lt_iff_toNat_lt.mp hb))
  have hPeel := bind_loadU64_ok hPeel; have hPeel := bind_loadU64_ok hPeel
  let markP := sFr.readU64 (mData + MktOff.markPrice)
  let adlSide := sFr.readU64 (mData + if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨closeEff, sM3, hCE, hPeel⟩
  have hCEs := Math.mulDiv64_ok_spec rawClose adlSide ADL_ONE closeEff sFr sM3 (by have := hSpFr.1; omega) hCE
  have hMetaM3 := mulDiv64_meta _ _ _ _ _ _ hCE
  have hAccM3 : AccMemUnchanged sFr sM3 := fun x hx => hCEs.2.2.2 x (Or.inr (UInt64.le_iff_toNat_le.mpr (by have := hSpFr.2; omega)))
  have hStM3 : StackStep sFr sM3 8 := StackStep.of_mulDiv (hSpFr.mono (by omega)) hCEs.2.2.1
  have hSpM3 : StackRoom sM3 3596 := hStM3.room_after (need := 3596) hSpFr
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨notional, sM4, hNot, hPeel⟩
  have hNots := Math.mulDiv64Ceil_ok_spec closeEff markP POS_SCALE notional sM3 sM4 (by have := hSpM3.1; omega) hNot
  have hMetaM4 := mulDiv64Ceil_meta _ _ _ _ _ _ hNot
  have hAccM4 : AccMemUnchanged sM3 sM4 := fun x hx => hNots.2.2.2 x (Or.inr (UInt64.le_iff_toNat_le.mpr (by have := hSpM3.2; omega)))
  have hStM4 : StackStep sM3 sM4 8 := StackStep.of_mulDiv (hSpM3.mono (by omega)) hNots.2.2.1
  have hSpM4 : StackRoom sM4 3588 := hStM4.room_after (need := 3588) hSpM3
  have hPeel := bind_loadU64_ok hPeel
  let liqFeeBps := sM4.readU64 (mData + MktOff.liqFeeBps)
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨maxFee, sM5, hMF_mul, hPeel⟩
  have hMFs := Math.mulDiv64_ok_spec notional liqFeeBps BPS_DEN maxFee sM4 sM5 (by have := hSpM4.1; omega) hMF_mul
  have hMetaM5 := mulDiv64_meta _ _ _ _ _ _ hMF_mul
  have hAccM5 : AccMemUnchanged sM4 sM5 := fun x hx => hMFs.2.2.2 x (Or.inr (UInt64.le_iff_toNat_le.mpr (by have := hSpM4.2; omega)))
  have hStM5 : StackStep sM4 sM5 8 := StackStep.of_mulDiv (hSpM4.mono (by omega)) hMFs.2.2.1
  have hSpM5 : StackRoom sM5 3580 := hStM5.room_after (need := 3580) hSpM4
  let liqFee := if maxFee < availCap then maxFee else availCap
  have hRemElim : ∀ (k0 : SolanaM Unit),
      ((do if remRaw > 0 then
             let minMm ← loadU64 mData MktOff.minMm
             let mmBps ← loadU64 mData MktOff.mmBps
             let remEff ← Math.mulDiv64 remRaw adlSide ADL_ONE
             let remMm ← Program.computeMarginWithFloor remEff markP mmBps minMm
             let postAvail := availCap - liqFee
             let postEq ← checkedAdd64 postAvail posPnl
             SolanaM.require (remEff > 0 && postAvail > 0 && postEq >= remMm && remMm >= minMm) PErr.invalidParams
           k0) : SolanaM Unit) sM5 = .ok () sPost →
      ∃ sPreFee : SvmState,
        AccMemUnchanged sM5 sPreFee ∧ StackStep sM5 sPreFee 24 ∧ SvmMetaEq sM5 sPreFee ∧
        k0 sPreFee = .ok () sPost := fun k0 h0 => by
    dsimp only at h0
    rcases ite_sol_cases h0 with ha | hb
    · have ha := bind_loadU64_ok ha; have ha := bind_loadU64_ok ha
      rw [bind_ok_iff] at ha; rcases ha with ⟨remEff, sR1, hRE, ha⟩
      have hREs := Math.mulDiv64_ok_spec remRaw adlSide ADL_ONE remEff sM5 sR1 (by have := hSpM5.1; omega) hRE
      have hAccR1 : AccMemUnchanged sM5 sR1 := fun x hx => hREs.2.2.2 x (Or.inr (UInt64.le_iff_toNat_le.mpr (by have := hSpM5.2; omega)))
      have hStR1 : StackStep sM5 sR1 8 := StackStep.of_mulDiv (hSpM5.mono (by omega)) hREs.2.2.1
      have hSpR1 : StackRoom sR1 3572 := hStR1.room_after (need := 3572) hSpM5
      rw [bind_ok_iff] at ha; rcases ha with ⟨remMm, sR2, hRM, ha⟩
      have ⟨_, hAccR2, hStR2⟩ := computeMarginWithFloor_spec remEff markP _ _ remMm sR1 sR2 (hSpR1.mono (by omega)) hRM
      rcases bind_pureM_ok (PureM.checkedAdd64 _ _) ha with ⟨_, _, ha⟩
      rcases bind_require_ok ha with ⟨_, ha⟩
      exact ⟨sR2, hAccR1.trans hAccR2, stackStep_mono (hStR1.trans hStR2) (by omega),
        (mulDiv64_meta _ _ _ _ _ _ hRE).trans (computeMarginWithFloor_meta _ _ _ _ _ _ _ hRM), ha⟩
    · exact ⟨sM5, AccMemUnchanged.refl _, StackStep.refl _ _, SvmMetaEq.refl _, hb⟩
  rcases hRemElim _ hPeel with ⟨sPreFee, hRemAcc, hRemSt, hRemMeta, hPeel⟩
  have hAccSetPreFee : AccMemUnchanged sSet sPreFee :=
    (((((hAccM2.trans hAccF5).trans hAccFr).trans hAccM3).trans hAccM4).trans hAccM5).trans hRemAcc
  have hStPreFee : StackRoom sPreFee 3500 := by
    have h1 := ((((((hStSet.trans hStM2).trans hStF5).trans hStFr).trans hStM3).trans hStM4).trans hStM5).trans hRemSt
    exact h1.room_after (need := 3500) (hSpCk.mono (by omega))
  have hMetaPreFee : SvmMetaEq sClk sPreFee :=
    ((((((hMetaSet.trans hMetaM2).trans hMetaF5).trans hMetaFr).trans hMetaM3).trans hMetaM4).trans hMetaM5).trans hRemMeta
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hMktPreEq : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → mktOffOutsideSettle o = true →
      sClk.readU64 (mData + o) = byteArrayReadU64 mAcct1.data o.toNat →
      ∀ (st : SvmState), AccMemUnchanged sSet st → st.readU64 (mData + o) = byteArrayReadU64 mAcct1.data o.toNat := by
    intro o ho hOut hCk st hAcc
    have hEqSet : sSet.readU64 (mData + o) = sClk.readU64 (mData + o) :=
      settleRefresh_mkt_readU64_eq hdV hmV hfV hSlotLt hDM hMF hSetSpec hOut
    have hEqSt : st.readU64 (mData + o) = sSet.readU64 (mData + o) :=
      readU64_eq_of_mem_agree (hmV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1 fun x hx =>
        hAcc x (fun h => by have := hmV.1; have := hmV.inSpan_sub (w := 8) ho ⟨hx.1, by rw [h8n]; exact hx.2⟩; unfold inSpan at this; omega)
    rw [hEqSt, hEqSet, hCk]
  have hMktClkRd : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      sClk.readU64 (mData + o) = byteArrayReadU64 mAcct1.data o.toNat := fun o ho => by
    have hPre := slot_rdU64 (progId := df.percProgId) hB h1 hnd1 hm1 o (by rw [hmLive.2.1]; exact ho)
    have hEq := readU64_eq_of_mem_agree (hmV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1 fun x hx =>
      hClkAcc x (by have := hAccM1; have := hmV.inSpan_sub (w := 8) ho ⟨hx.1, by rw [h8n]; exact hx.2⟩; unfold inSpan at this; omega)
    exact hEq.trans hPre
  have hMarkEq : markP = acctMktMarkPrice mAcct1 :=
    hMktPreEq MktOff.markPrice (by decide) (by decide) (hMktClkRd MktOff.markPrice (by decide)) sFr (hAccM2.trans hAccF5 |>.trans hAccFr)
  have hAdlEq : adlSide = (if side == SIDE_LONG then acctMktAdlLong mAcct1 else acctMktAdlShort mAcct1) := by
    dsimp only [adlSide]
    by_cases hSL : (side == SIDE_LONG) = true
    · simp only [hSL, ↓reduceIte]
      exact hMktPreEq MktOff.adlLong (by decide) (by decide) (hMktClkRd MktOff.adlLong (by decide)) sFr (hAccM2.trans hAccF5 |>.trans hAccFr)
    · simp only [hSL, Bool.false_eq_true, ↓reduceIte]
      exact hMktPreEq MktOff.adlShort (by decide) (by decide) (hMktClkRd MktOff.adlShort (by decide)) sFr (hAccM2.trans hAccF5 |>.trans hAccFr)
  have hFeeBpsEq : liqFeeBps = acctMktLiqFeeBps mAcct1 :=
    hMktPreEq MktOff.liqFeeBps (by decide) (by decide) (hMktClkRd MktOff.liqFeeBps (by decide)) sM4
      (((((hAccM2.trans hAccF5).trans hAccFr).trans hAccM3).trans hAccM4))
  have hFeeFormula : liqFee.toNat = min (floorMulDiv (ceilMulDiv (floorMulDiv rawClose.toNat
      (if acctLegSide vAcct1 slotIdxU.toNat == SIDE_LONG then (acctMktAdlLong mAcct1).toNat else (acctMktAdlShort mAcct1).toNat) ADL_ONE.toNat)
      (acctMktMarkPrice mAcct1).toNat POS_SCALE.toNat) (acctMktLiqFeeBps mAcct1).toNat BPS_DEN.toNat) (freeCap.toNat + legLock.toNat) := by
    have hMin : liqFee.toNat = min maxFee.toNat availCap.toNat := u64_min_ite_toNat maxFee availCap
    unfold floorMulDiv ceilMulDiv ceilDiv
    rw [hMin, hAvNat, hMFs.2.1, hNots.2.1, hCEs.2.1, hMarkEq, hFeeBpsEq, hAdlEq, hLegSideV]
    split <;> rfl
  have hFeeFormula' : (let side := acctLegSide vAcct1 slotIdxU.toNat
      let adlSide := if side == SIDE_LONG then acctMktAdlLong mAcct1 else acctMktAdlShort mAcct1
      let closeEff := floorMulDiv rawClose.toNat adlSide.toNat ADL_ONE.toNat
      let effNotional := ceilMulDiv closeEff (acctMktMarkPrice mAcct1).toNat POS_SCALE.toNat
      let maxFee := floorMulDiv effNotional (acctMktLiqFeeBps mAcct1).toNat BPS_DEN.toNat
      liqFee.toNat = min maxFee (freeCap.toNat + legLock.toNat)) := by
    dsimp only
    by_cases hs : (acctLegSide vAcct1 slotIdxU.toNat == SIDE_LONG) = true
    · simpa [hs] using hFeeFormula
    · simpa [hs] using hFeeFormula
  have hFeeLe : liqFee.toNat ≤ availCap.toNat := by
    dsimp only [liqFee]; rw [u64_min_ite_toNat]; exact Nat.min_le_right _ _
  exact ⟨sPreFee, freshCtx, availCap, liqFee, hAccSetPreFee, hStPreFee, hMetaPreFee,
    hAvNat, hTrig, hTrigAvail, hS1a, hFeeLe, hFeeFormula', hPeel⟩

private def op12PostPreFeeM
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (mode : UInt8) (slotIdxU curSlot rawClose freeCap legLock shortfall liqFee freshCtx mid : UInt64)
    (side : UInt8) : SolanaM Unit := do
  let specs := txAccSpecs c metas signers
  if liqFee > 0 then do
    let feeFree := if liqFee < freeCap then liqFee else freeCap
    let feeLock := liqFee - feeFree
    if feeFree > 0 then storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) PflOff.capital (freeCap - feeFree)
    if feeLock > 0 then do
      storeU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU) LegOff.lockedMm (legLock - feeLock)
      Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) PflOff.totalLockedMm feeLock
    Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.totalCapital liqFee
    Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.vaultBalance liqFee
    let dec ← loadU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.decimals
    let bump ← loadU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.vaultBump
    CPI.tokenTransferCheckedSigned
      (accPtr ACC_MEM_LO specs 6) (accPtr ACC_MEM_LO specs 5) (accPtr ACC_MEM_LO specs 4)
      (accPtr ACC_MEM_LO specs 3) (accPtr ACC_MEM_LO specs 5)
      liqFee dec TAG_DEX_VAULT (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0)) bump
  if mode == 1 then do
    SolanaM.require (shortfall == 0) PErr.insufficientMargin
    SolanaM.require (UInt64.ofNat specs.length >= 9) Err.notEnoughAccountKeys
    let liqPfl ← AccountView.nextCursor (accPtr ACC_MEM_LO specs 6)
    let liqOwner ← AccountView.nextCursor liqPfl
    Program.requireNonDup liqPfl; Program.requireNonDup liqOwner
    Program.requireSigner liqOwner; Program.requireWritable liqPfl
    Program.requireKeyNe (AccountView.keyPtr (accPtr ACC_MEM_LO specs 2)) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
    Program.checkOwnedMagic liqPfl (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) PflOff.size MAGIC_PORTFOLIO
    let lData := AccountView.dataPtr liqPfl
    Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0)) (lData + PflOff.dex) PErr.dexMismatch
    Program.requireKeyEq (AccountView.keyPtr liqOwner) (lData + PflOff.owner) PErr.ownerMismatch
    let oiSide ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
      (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)
    SolanaM.require (oiSide > 0) PErr.adlHaircutActive
    let liqSlot ← Program.findOrAllocLegSlot lData (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)) mid
    let liqLp := Program.legPtrAt lData liqSlot
    let liqSide ← loadU8 liqLp LegOff.side
    SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
    let _ ← Program.settleAndRefreshLeg (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) lData liqSlot curSlot false
    Program.creditLegRaw (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) lData liqSlot side rawClose curSlot
    Program.requirePortfolioIm lData freshCtx curSlot
  else
    if (← loadU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.status) == STATUS_WINDDOWN then
      if side == SIDE_LONG then
        Program.closeSingleLegSide (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.oiLong MktOff.rawBasisLong MktOff.adlLong rawClose true
      else
        Program.closeSingleLegSide (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.oiShort MktOff.rawBasisShort MktOff.adlShort rawClose true
    else do
      let oiL ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.oiLong
      let oiS ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.oiShort
      let rL ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.rawBasisLong
      let rS ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.rawBasisShort
      let minOi := if oiL < oiS then oiL else oiS
      let oiSide := if side == SIDE_LONG then oiL else oiS
      let rawSide := if side == SIDE_LONG then rL else rS
      let effProp ← Program.proportionalOiForRawU64 rawClose oiSide rawSide
      let mut eff := if effProp < minOi then effProp else minOi
      let rL' ← checkedSub64 rL (if side == SIDE_LONG then rawClose else 0)
      let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
      if eff < minOi then
        let remOi := minOi - eff
        if (rL' > 0 && (← Program.deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← Program.deriveAdlU64 remOi rS') == 0) then
          eff := minOi
      let oiL' := oiL - eff
      let oiS' := oiS - eff
      SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
      storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.oiLong oiL'
      storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.oiShort oiS'
      storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.rawBasisLong rL'
      storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.rawBasisShort rS'
      storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.adlLong (← Program.deriveAdlU64 oiL' rL')
      storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
  Program.debitLegRaw (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU rawClose curSlot
  Program.freeLegIfEmpty (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU

private theorem op12_leg_pre_reads
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hB : AgaveTxBounds c metas signers ix)
    (h1 : 1 < metas.length) (h2 : 2 < metas.length)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (mAcct1 vAcct1 : ChainAcct)
    (hm1 : c.accts (metas[1]'h1).key = some mAcct1) (hv1 : c.accts (metas[2]'h2).key = some vAcct1)
    (hmLive : isLiveMktAcct df.percProgId mAcct1) (hvLive : isLivePflAcct df.percProgId vAcct1)
    (hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)))
    (hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)))
    (slotIdxU : UInt64) (hSlotLt : slotIdxU.toNat < MAX_LEGS.toNat)
    (sClk : SvmState)
    (hClkAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hFind : Program.findLegLoop (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
      (sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId)) 0 sClk = .ok slotIdxU sClk)
    (hLegMktKey : Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
      (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.market)
      PErr.marketMismatch sClk = .ok () sClk) :
    let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
    let lp := Program.legPtrAt fData slotIdxU
    acctLegActive vAcct1 slotIdxU.toNat ≠ 0 ∧
    acctLegMarket vAcct1 slotIdxU.toNat = (metas[1]'h1).key ∧
    acctLegMarketId vAcct1 slotIdxU.toNat = acctMktMarketId mAcct1 ∧
    acctLegSide vAcct1 slotIdxU.toNat = sClk.readU8 (lp + LegOff.side) ∧
    acctLegRawBasis vAcct1 slotIdxU.toNat = sClk.readU64 (lp + LegOff.rawBasis) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hInfo1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hInfo2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hOr1 : c.acctOrEmpty (metas[1]'h1).key = mAcct1 := by unfold Chain.acctOrEmpty; rw [hm1]
  have hOr2 : c.acctOrEmpty (metas[2]'h2).key = vAcct1 := by unfold Chain.acctOrEmpty; rw [hv1]
  have hOr1Sz : (c.acctOrEmpty (metas[1]'h1).key).data.size = MktOff.size.toNat := by rw [hOr1]; exact hmLive.2.1
  have hOr2Sz : (c.acctOrEmpty (metas[2]'h2).key).data.size = PflOff.size.toNat := by rw [hOr2]; exact hvLive.2.1
  have h10k' : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h976 : PflOff.size.toNat = 976 := rfl
  have h144 : PflOff.headerSize.toNat = 144 := rfl
  have h104 : PflOff.legStride.toNat = 104 := rfl
  have hMax : MAX_LEGS.toNat = 8 := rfl
  have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hDP1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hInfo1.2.1; rw [hOr1Sz, h10k'] at this; omega)
  have hDP2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := hInfo2.2.1; rw [hOr2Sz, h10k'] at this; omega)
  have hM1Lo := hmV.1; have hF2Lo := hfV.1
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have hLpNat := legPtrAt_toNat hfV hSlotLt
  have hActCk := (findLegLoop_found_active (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) _ 0 hFind hSlotLt).2.1
  have ⟨hLegActPre, hLegMktPre⟩ := slot_leg_active_and_market (mKey := (metas[1]'h1).key) hB h2 hnd2 hv1 hvLive.2.1 hfV hSlotLt
    (by have hLp0 : (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.active).toNat =
            (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU).toNat := by rw [show LegOff.active = 0 from rfl, u64_add_0]
        change sPre.mem _ ≠ 0
        rw [← hClkAcc _ (by rw [show LegOff.active = 0 from rfl, u64_add_0]; rw [hLpNat, hDP2]; exact Nat.le_trans hInfo2.1 (by omega))]
        exact hActCk)
    (by have hK1 : readPubkey sClk (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) = (metas[1]'h1).key := by
          have hK := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) ABI.accKeyOffset 8
            (by have h := hInfo1.2.1; rw [h10k'] at h; omega) rfl
          rw [← hInfo1.2.2.2.1]
          exact readPubkey_eq_of_mem_agree (by unfold AccountView.keyPtr; rw [hK]; have := hInfo1.2.1; rw [hOr1Sz, h10k'] at this; omega)
            fun x hx => hClkAcc x (by unfold inSpanNat AccountView.keyPtr at hx; rw [hK] at hx; have := hInfo1.1; omega)
        have hLpM := (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
        have hEqM := ((prog_requireKeyEq_ok_iff _ _ _ sClk sClk).mp hLegMktKey).1
        have hRdL : readPubkey sPre (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.market) =
            readPubkey sClk (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.market) :=
          readPubkey_eq_of_mem_agree hLpM fun x hx =>
            (hClkAcc x (by have hIn := hLpV.inSpan_sub (off := LegOff.market) (w := 32) (by decide) ⟨hx.1, by have : (32 : UInt64).toNat = 32 := rfl; exact hx.2⟩
                           have := hLpV.1; unfold inSpan at hIn; omega)).symm
        rw [hRdL, ← hEqM, hK1])
  have hLegMidPre : acctLegMarketId vAcct1 slotIdxU.toNat = acctMktMarketId mAcct1 := by
    have hMidCk := (findLegLoop_found_active (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) _ 0 hFind hSlotLt).2.2
    have hRdL : ∀ (o : UInt64), o.toNat + 8 ≤ PflOff.legStride.toNat →
        sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + o) =
          sPre.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + o) := fun o ho =>
      readU64_eq_of_mem_agree (hLpV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1 fun x hx =>
        hClkAcc x (by have := hLpV.inSpan_sub (off := o) (w := 8) ho ⟨hx.1, by have : (8 : UInt64).toNat = 8 := rfl; exact hx.2⟩; unfold inSpan at this; omega)
    have hRdM : sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId) =
        sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId) :=
      readU64_eq_of_mem_agree (hmV.off_noWrap (off := MktOff.marketId) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
        hClkAcc x (by have := hmV.inSpan_sub (off := MktOff.marketId) (w := 8) (by decide) ⟨hx.1, by have : (8 : UInt64).toNat = 8 := rfl; exact hx.2⟩; unfold inSpan at this; omega)
    rw [hRdL LegOff.marketId (by decide), hRdM] at hMidCk
    have hMS := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h1 hnd1 (off := MktOff.marketId.toNat) (by rw [hOr1Sz]; decide)
    rw [hOr1, UInt64.ofNat_toNat] at hMS
    have hOffEq : Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.marketId =
        AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + UInt64.ofNat (legOffNat slotIdxU.toNat + LegOff.marketId.toNat) := by
      apply UInt64.toNat_inj.mp
      have h8 : LegOff.marketId.toNat = 8 := rfl
      have hLegOff : legOffNat slotIdxU.toNat = 144 + slotIdxU.toNat * 104 := rfl
      rw [u64_add_toNat_noWrap (by have := hLpV.2; omega), u64_add_ofNat_toNat_noWrap (by have := hfV.2; omega), hLpNat, hLegOff, h8]; omega
    have hMId8 : LegOff.marketId.toNat = 8 := rfl
    have hPS := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h2 hnd2
      (off := legOffNat slotIdxU.toNat + LegOff.marketId.toNat) (by rw [hOr2Sz, h976]; have : legOffNat slotIdxU.toNat = 144 + slotIdxU.toNat * 104 := rfl; omega)
    rw [hOr2] at hPS
    unfold acctLegMarketId acctMktMarketId; rw [← hPS, ← hMS, ← hOffEq]; exact hMidCk
  have hLegPreRd :
      acctLegSide vAcct1 slotIdxU.toNat = sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.side) ∧
      acctLegRawBasis vAcct1 slotIdxU.toNat = sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis) := by
    have hSd1 : LegOff.side.toNat = 1 := rfl
    have hRb48 : LegOff.rawBasis.toNat = 48 := rfl
    have hOffEq : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.legStride.toNat →
        Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + o =
          AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + UInt64.ofNat (legOffNat slotIdxU.toNat + o.toNat) := fun o ho => by
      apply UInt64.toNat_inj.mp
      have hLegOff : legOffNat slotIdxU.toNat = 144 + slotIdxU.toNat * 104 := rfl
      rw [u64_add_toNat_noWrap (by have := hLpV.2; omega), u64_add_ofNat_toNat_noWrap (by have := hfV.2; omega), hLpNat, hLegOff]; omega
    have hSideS : acctLegSide vAcct1 slotIdxU.toNat = sPre.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.side) := by
      have hPS := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h2 hnd2
        (off := legOffNat slotIdxU.toNat + LegOff.side.toNat) (by rw [hOr2Sz, h976]; have : legOffNat slotIdxU.toNat = 144 + slotIdxU.toNat * 104 := rfl; omega)
      rw [hOr2] at hPS; unfold acctLegSide; rw [← hPS, hOffEq LegOff.side (by decide)]
    have hRawS : acctLegRawBasis vAcct1 slotIdxU.toNat = sPre.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis) := by
      have hPS := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h2 hnd2
        (off := legOffNat slotIdxU.toNat + LegOff.rawBasis.toNat) (by rw [hOr2Sz, h976]; have : legOffNat slotIdxU.toNat = 144 + slotIdxU.toNat * 104 := rfl; omega)
      rw [hOr2] at hPS; unfold acctLegRawBasis; rw [← hPS, hOffEq LegOff.rawBasis (by decide)]
    have hSideEq : sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.side) =
        sPre.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.side) :=
      hClkAcc _ (by have := (hLpV.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).1; omega)
    have hRawEq : sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis) =
        sPre.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis) :=
      readU64_eq_of_mem_agree (hLpV.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
        hClkAcc x (by have := (hLpV.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).1; unfold inSpanNat at hx; omega)
    exact ⟨hSideS.trans hSideEq.symm, hRawS.trans hRawEq.symm⟩
  exact ⟨hLegActPre, hLegMktPre, hLegMidPre, hLegPreRd.1, hLegPreRd.2⟩

private theorem op12_after_pre_fee_step
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hB : AgaveTxBounds c metas signers ix)
    (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length)
    (h3 : 3 < metas.length) (h5 : 5 < metas.length) (h6 : 6 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false)
    (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false)
    (hnd6 : ((txAccSpecs c metas signers)[6]'(by rw [txAccSpecs_length]; exact h6)).isDup = false)
    (hWrt0 : metaIsWritable metas (metas[0]'h0).key = true)
    (hWrt2 : metaIsWritable metas (metas[2]'h2).key = true)
    (dAcct1 mAcct1 vAcct1 : ChainAcct)
    (hd1 : c.accts (metas[0]'h0).key = some dAcct1)
    (hm1 : c.accts (metas[1]'h1).key = some mAcct1)
    (hv1 : c.accts (metas[2]'h2).key = some vAcct1)
    (hdSz : dAcct1.data.size = DexOff.size.toNat)
    (hmSz : mAcct1.data.size = MktOff.size.toNat)
    (hvSz : vAcct1.data.size = PflOff.size.toNat)
    (hNe35Key : (metas[3]'h3).key ≠ (metas[5]'h5).key)
    (hTokKey6 : accKey (serializeTx c metas signers ix df.percProgId)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) = splTokenProgId)
    (mode : UInt8) (hMode01 : mode = 0 ∨ mode = 1)
    (slotIdxU curSlot rawB rawClose shortfall freeCap legLock liqFee freshCtx : UInt64)
    (side : UInt8)
    (hSlotLt : slotIdxU.toNat < MAX_LEGS.toNat) (hLeRaw : rawClose.toNat ≤ rawB.toNat)
    (sClk sSet sPreFee sPost : SvmState)
    (hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)))
    (hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)))
    (hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)))
    (hSpCk : StackRoom sClk 3900)
    (hSpPreFee : StackRoom sPreFee 3500)
    (hMetaPreFee : SvmMetaEq (serializeTx c metas signers ix df.percProgId) sPreFee)
    (hClkAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hAccSetPreFee : AccMemUnchanged sSet sPreFee)
    (hSet : Program.settleAndRefreshLeg (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU curSlot (mode == 0) sClk = .ok shortfall sSet)
    (hSetSpec1 : memEqOutside sSet.mem sClk.mem
      (MemStackOr (SettleRefreshFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU (mode == 0))))
    (hFeeLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (hRawEqV1 : acctLegRawBasis vAcct1 slotIdxU.toNat = rawB)
    (hRawClkEq : sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis) = rawB)
    (hFreeSetEq : freeCap = sSet.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital))
    (hLockSetEq : legLock = sSet.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.lockedMm))
    (hPostPreFee : op12PostPreFeeM c metas signers ix mode slotIdxU curSlot rawClose freeCap legLock shortfall liqFee freshCtx
      (sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId)) side sPreFee = .ok () sPost) :
    let cPost := commitTx c metas signers sPost
    let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
    let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
    ∃ vAcct2 : ChainAcct,
      (mode = 1 → shortfall = 0) ∧
      cPost.accts (metas[2]'h2).key = some vAcct2 ∧
      acctPflTotalCap vAcct2 + liqFee.toNat =
        (sSet.readU64 (fData + PflOff.capital)).toNat + (sSet.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (acctLegRawBasis vAcct2 slotIdxU.toNat).toNat =
        (if rawClose.toNat = (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat then 0
         else (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat - rawClose.toNat) ∧
      (0 < liqFee.toNat →
        ∃ lt1 vp1 lt2 vp2 : ChainAcct,
          c.accts (metas[3]'h3).key = some lt1 ∧ c.accts (metas[5]'h5).key = some vp1 ∧
          cPost.accts (metas[3]'h3).key = some lt2 ∧ cPost.accts (metas[5]'h5).key = some vp2 ∧
          lt1.owner = splTokenProgId ∧ vp1.owner = splTokenProgId ∧
          lt1.data.size = SPL_TOKEN_SIZE.toNat ∧ vp1.data.size = SPL_TOKEN_SIZE.toNat ∧
          (byteArrayReadU64 lt2.data 64).toNat = (byteArrayReadU64 lt1.data 64).toNat + liqFee.toNat ∧
          (byteArrayReadU64 vp2.data 64).toNat + liqFee.toNat = (byteArrayReadU64 vp1.data 64).toNat) ∧
      (mode = 0 →
        ∃ dAcct2 : ChainAcct,
          cPost.accts (metas[0]'h0).key = some dAcct2 ∧
          (acctDexTotalCapital dAcct2).toNat + liqFee.toNat = (sSet.readU64 (dData + DexOff.totalCapital)).toNat ∧
          (acctDexVaultBalance dAcct2).toNat + liqFee.toNat = (sSet.readU64 (dData + DexOff.vaultBalance)).toNat) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
  let lp := Program.legPtrAt fData slotIdxU
  have hInfo0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hInfo1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hInfo2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hOr0 : (c.acctOrEmpty (metas[0]'h0).key).data.size = DexOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hd1]; exact hdSz
  have hOr1 : (c.acctOrEmpty (metas[1]'h1).key).data.size = MktOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hm1]; exact hmSz
  have hOr2 : (c.acctOrEmpty (metas[2]'h2).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hv1]; exact hvSz
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have hNW_F := fun o ho => (hfV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  have hNW_L := fun o ho => (hLpV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  have hMax10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPreFeeAgreeAll : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      sPreFee.mem x = sSet.mem x := fun x hx =>
    hAccSetPreFee x (fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) hx)))
  have hPreFeeAgreeNonSettle : ∀ (j : Nat) (hj : j < metas.length)
      (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ 0 → j ≠ 1 → j ≠ 2 →
      ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x → sPreFee.mem x = sPre.mem x := by
    intro j hj hndj hne0 hne1 hne2 x hx
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
    have hD0 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 hj hne0.symm hnd0 hndj
    have hD1' := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 hj hne1.symm hnd1 hndj
    have hD2' := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h2 hj hne2.symm hnd2 hndj
    have hDP0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have h := hInfo0.2.1; rw [hMax10k] at h; omega)
    have hDP1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have h := hInfo1.2.1; rw [hMax10k] at h; omega)
    have hDP2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have h := hInfo2.2.1; rw [hMax10k] at h; omega)
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by have := hIj.1; unfold inSpanNat at hx; omega
    have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := fun h =>
      Nat.not_le_of_gt h (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) hxLo)
    rw [hPreFeeAgreeAll x hxLo, hSetSpec1 x (fun h => h.elim hxSt fun hS => by
      rcases settleRefreshFootprint_sub hdV hmV hfV hSlotLt hS with h | h | h
      · unfold inSpan at h; unfold inSpanNat at hx; rw [hOr0] at hD0; rw [hDP0] at h; omega
      · unfold inSpan at h; unfold inSpanNat at hx; rw [hOr1] at hD1'; rw [hDP1] at h; omega
      · unfold inSpan at h; unfold inSpanNat at hx; rw [hOr2] at hD2'; rw [hDP2] at h; omega),
      hClkAcc x hxLo]
  have hFreePre : freeCap = sPreFee.readU64 (fData + PflOff.capital) := by
    rw [hFreeSetEq]
    have hDP2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := hInfo2.2.1; rw [hMax10k] at this; omega)
    exact (readU64_eq_of_mem_agree (hNW_F PflOff.capital (by decide)) fun x hx =>
      hPreFeeAgreeAll x (by have := hInfo2.1; have := hfV.inSpan_sub (w := 8) (by decide) ⟨hx.1, by rw [h8n]; exact hx.2⟩; unfold inSpan at this; omega)).symm
  have hLockPre : legLock = sPreFee.readU64 (lp + LegOff.lockedMm) := by
    rw [hLockSetEq]
    have hDP2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := hInfo2.2.1; rw [hMax10k] at this; omega)
    exact (readU64_eq_of_mem_agree (hNW_L LegOff.lockedMm (by decide)) fun x hx =>
      hPreFeeAgreeAll x (by have := hInfo2.1; have := legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (w := 8) (by decide) ⟨hx.1, by rw [h8n]; exact hx.2⟩); unfold inSpan at this; omega)).symm
  unfold op12PostPreFeeM at hPostPreFee
  rcases op12_fee_blk_step df c metas signers ix hB h0 h2 h3 h5 h6 hnd0 hnd2 hnd3 hnd5 hnd6
      hOr0 hOr2 hNe35Key hTokKey6 slotIdxU freeCap legLock liqFee hSlotLt sSet sPreFee sPost
      hSpPreFee hMetaPreFee hPreFeeAgreeAll hPreFeeAgreeNonSettle hFreePre hLockPre hFeeLe _ hPostPreFee with
    ⟨sFee, hSpFee, hFeeCapEq, hFeeDC, hFeeVB, hFeeFrame, hFeeSpl, hTail⟩
  rcases op12_tail_step df c metas signers ix hB h0 h1 h2 h3 h5 h6 hnd0 hnd1 hnd2 hnd3 hnd5 hnd6
      hOr0 hOr1 hOr2 mode hMode01 slotIdxU curSlot rawB rawClose shortfall liqFee freshCtx side hSlotLt
      sClk sSet sPreFee sFee sPost (hSpCk.mono (by omega)) hClkAcc hSet hPreFeeAgreeAll hSpFee hFeeFrame hFeeSpl hRawClkEq hTail with
    ⟨sMid, hMidCapEq, hMidRaw, hMidDex, hMidSpl, hMidHdr2, hMidDL2, hSpMid, hMidSf, hTail⟩
  rcases op12_post_commit_step df c metas signers ix hB h0 h1 h2 h3 h5 hnd0 hnd1 hnd2 hnd3 hnd5
      hWrt0 hWrt2 dAcct1 mAcct1 vAcct1 hd1 hm1 hv1 hdSz hmSz hvSz
      mode slotIdxU curSlot rawB rawClose shortfall liqFee hSlotLt hLeRaw
      sClk sSet sPreFee sFee sMid sPost (hSpCk.mono (by omega)) hClkAcc hSet hPreFeeAgreeAll
      hPreFeeAgreeNonSettle hFeeCapEq hFeeDC hFeeVB hFeeFrame hFeeSpl hRawEqV1
      hMidCapEq hMidRaw hMidDex hMidSpl hMidHdr2 hMidDL2 hSpMid hTail with
    ⟨vAcct2, hC2V, hV2Cap, hV2Raw, hTokPost, hDexPost⟩
  exact ⟨vAcct2, hMidSf, hC2V, hV2Cap, hV2Raw, hTokPost, hDexPost⟩

private def op12FromSettleM (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (mode : UInt8) (reqQty slotIdxU curSlot : UInt64) (sClk : SvmState) : SolanaM Unit := do
  let specs := txAccSpecs c metas signers
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
  let lp := Program.legPtrAt fData slotIdxU
  let rawB := sClk.readU64 (lp + LegOff.rawBasis)
  let side := sClk.readU8 (lp + LegOff.side)
  let shortfall ← Program.settleAndRefreshLeg dData mData fData slotIdxU curSlot (mode == 0)
  let freeCap ← loadU64 fData PflOff.capital
  let legLock ← loadU64 lp LegOff.lockedMm
  let legMm ← loadU64 lp LegOff.cachedMm
  let posPnl ← loadU64 lp LegOff.posPnl
  let rawClose := if (decide (shortfall > 0) || freeCap == 0 && legLock == 0 || reqQty == 0 || decide (reqQty ≥ rawB)) = true then rawB else reqQty
  let remRaw := rawB - rawClose
  let mktArr ← stackAlloc 8
  storeU64 mktArr 0 (accPtr ACC_MEM_LO specs 1)
  let n := UInt64.ofNat specs.length
  let (trailStart, trailCnt) ← if mode == 1 then do
      SolanaM.require (n >= 9) Err.notEnoughAccountKeys
      let lpTmp ← AccountView.nextCursor (accPtr ACC_MEM_LO specs 6)
      let loTmp ← AccountView.nextCursor lpTmp
      let tc := if n > 9 then n - 9 else 0
      let ts ← if tc > 0 then AccountView.nextCursor loTmp else pure (0 : UInt64)
      pure (ts, tc)
    else do
      let tc := if n > 7 then n - 7 else 0
      let ts ← if tc > 0 then AccountView.nextCursor (accPtr ACC_MEM_LO specs 6) else pure (0 : UInt64)
      pure (ts, tc)
  let freshCtx ← stackAlloc 40
  storeU64 freshCtx 0 (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size)
  storeU64 freshCtx 8 mktArr; storeU64 freshCtx 16 1
  storeU64 freshCtx 24 trailStart; storeU64 freshCtx 32 trailCnt
  Program.checkAllLegsFreshLoop fData freshCtx curSlot 0 false
  let availCap ← checkedAdd64 freeCap legLock
  let eq ← checkedAdd64 availCap posPnl
  SolanaM.require (shortfall > 0 || eq < legMm) PErr.positionHealthy
  SolanaM.require (mode == 1 || shortfall > 0) PErr.invalidParams
  let markP ← loadU64 mData MktOff.markPrice
  let adlSide ← loadU64 mData (if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)
  let closeEff ← Math.mulDiv64 rawClose adlSide ADL_ONE
  let notional ← Math.mulDiv64Ceil closeEff markP POS_SCALE
  let maxFee ← Math.mulDiv64 notional (← loadU64 mData MktOff.liqFeeBps) BPS_DEN
  let liqFee := if maxFee < availCap then maxFee else availCap
  if remRaw > 0 then
    let minMm ← loadU64 mData MktOff.minMm
    let mmBps ← loadU64 mData MktOff.mmBps
    let remEff ← Math.mulDiv64 remRaw adlSide ADL_ONE
    let remMm ← Program.computeMarginWithFloor remEff markP mmBps minMm
    let postAvail := availCap - liqFee
    let postEq ← checkedAdd64 postAvail posPnl
    SolanaM.require (remEff > 0 && postAvail > 0 && postEq >= remMm && remMm >= minMm) PErr.invalidParams
  op12PostPreFeeM c metas signers ix mode slotIdxU curSlot rawClose freeCap legLock shortfall liqFee freshCtx
    (sClk.readU64 (mData + MktOff.marketId)) side

private theorem op12_rawClose_nat_aux (shortfall freeCap legLock reqQty rawB : UInt64) :
    (if (decide (shortfall > 0) || freeCap == 0 && legLock == 0 || reqQty == 0 || decide (reqQty ≥ rawB)) = true
     then rawB else reqQty).toNat =
    (if 0 < shortfall.toNat ∨ (freeCap.toNat = 0 ∧ legLock.toNat = 0) ∨ reqQty.toNat = 0 ∨ rawB.toNat ≤ reqQty.toNat
     then rawB.toNat else reqQty.toNat) := by
  have hCondIff : (decide (shortfall > 0) || freeCap == 0 && legLock == 0 || reqQty == 0 || decide (reqQty ≥ rawB)) = true ↔
      (0 < shortfall.toNat ∨ (freeCap.toNat = 0 ∧ legLock.toNat = 0) ∨ reqQty.toNat = 0 ∨ rawB.toNat ≤ reqQty.toNat) := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro (((h1 | ⟨h2a, h2b⟩) | h3) | h4)
      · exact Or.inl (UInt64.lt_iff_toNat_lt.mp h1)
      · exact Or.inr (Or.inl ⟨congrArg UInt64.toNat h2a, congrArg UInt64.toNat h2b⟩)
      · exact Or.inr (Or.inr (Or.inl (congrArg UInt64.toNat h3)))
      · exact Or.inr (Or.inr (Or.inr (UInt64.le_iff_toNat_le.mp h4)))
    · rintro (h1 | ⟨h2a, h2b⟩ | h3 | h4)
      · exact Or.inl (Or.inl (Or.inl (UInt64.lt_iff_toNat_lt.mpr h1)))
      · exact Or.inl (Or.inl (Or.inr ⟨UInt64.toNat_inj.mp h2a, UInt64.toNat_inj.mp h2b⟩))
      · exact Or.inl (Or.inr (UInt64.toNat_inj.mp h3))
      · exact Or.inr (UInt64.le_iff_toNat_le.mpr h4)
  split
  · next hT => rw [ite_eq_left (hCondIff.mp hT)]
  · next hF => rw [ite_eq_right (fun h => hF (hCondIff.mpr h))]

private def op12AfterSettleM (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (mode : UInt8) (slotIdxU curSlot rawClose remRaw shortfall freeCap legLock legMm posPnl mktId : UInt64)
    (side : UInt8) : SolanaM Unit := do
  let specs := txAccSpecs c metas signers
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
  let mktArr ← stackAlloc 8
  storeU64 mktArr 0 (accPtr ACC_MEM_LO specs 1)
  let n := UInt64.ofNat specs.length
  let (trailStart, trailCnt) ← if mode == 1 then do
      SolanaM.require (n >= 9) Err.notEnoughAccountKeys
      let lpTmp ← AccountView.nextCursor (accPtr ACC_MEM_LO specs 6)
      let loTmp ← AccountView.nextCursor lpTmp
      let tc := if n > 9 then n - 9 else 0
      let ts ← if tc > 0 then AccountView.nextCursor loTmp else pure (0 : UInt64)
      pure (ts, tc)
    else do
      let tc := if n > 7 then n - 7 else 0
      let ts ← if tc > 0 then AccountView.nextCursor (accPtr ACC_MEM_LO specs 6) else pure (0 : UInt64)
      pure (ts, tc)
  let freshCtx ← stackAlloc 40
  storeU64 freshCtx 0 (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size)
  storeU64 freshCtx 8 mktArr; storeU64 freshCtx 16 1
  storeU64 freshCtx 24 trailStart; storeU64 freshCtx 32 trailCnt
  Program.checkAllLegsFreshLoop fData freshCtx curSlot 0 false
  let availCap ← checkedAdd64 freeCap legLock
  let eq ← checkedAdd64 availCap posPnl
  SolanaM.require (shortfall > 0 || eq < legMm) PErr.positionHealthy
  SolanaM.require (mode == 1 || shortfall > 0) PErr.invalidParams
  let markP ← loadU64 mData MktOff.markPrice
  let adlSide ← loadU64 mData (if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)
  let closeEff ← Math.mulDiv64 rawClose adlSide ADL_ONE
  let notional ← Math.mulDiv64Ceil closeEff markP POS_SCALE
  let maxFee ← Math.mulDiv64 notional (← loadU64 mData MktOff.liqFeeBps) BPS_DEN
  let liqFee := if maxFee < availCap then maxFee else availCap
  if remRaw > 0 then
    let minMm ← loadU64 mData MktOff.minMm
    let mmBps ← loadU64 mData MktOff.mmBps
    let remEff ← Math.mulDiv64 remRaw adlSide ADL_ONE
    let remMm ← Program.computeMarginWithFloor remEff markP mmBps minMm
    let postAvail := availCap - liqFee
    let postEq ← checkedAdd64 postAvail posPnl
    SolanaM.require (remEff > 0 && postAvail > 0 && postEq >= remMm && remMm >= minMm) PErr.invalidParams
  op12PostPreFeeM c metas signers ix mode slotIdxU curSlot rawClose freeCap legLock shortfall liqFee freshCtx
    mktId side

private theorem op12_only_settle_step
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (mode : UInt8) (reqQty slotIdxU curSlot : UInt64)
    (hSlotLt : slotIdxU.toNat < MAX_LEGS.toNat) (sClk sPost : SvmState)
    (hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)))
    (hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)))
    (hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)))
    (hDM : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size)
    (hDF : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size)
    (hMF : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size)
    (hSpCk : StackRoom sClk 3900)
    (hRawPos : 0 < (sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis)).toNat)
    (hFromSettle : op12FromSettleM c metas signers ix mode reqQty slotIdxU curSlot sClk sClk = .ok () sPost) :
    let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
    let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
    let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
    let lp := Program.legPtrAt fData slotIdxU
    ∃ (sSet : SvmState) (shortfall freeCap legLock legMm posPnl rawClose : UInt64),
      Program.settleAndRefreshLeg dData mData fData slotIdxU curSlot (mode == 0) sClk = .ok shortfall sSet ∧
      memEqOutside sSet.mem sClk.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdxU (mode == 0))) ∧
      StackStep sClk sSet 56 ∧
      StackRoom sSet 3844 ∧
      SvmMetaEq sClk sSet ∧
      freeCap = sSet.readU64 (fData + PflOff.capital) ∧
      legLock = sSet.readU64 (lp + LegOff.lockedMm) ∧
      legMm = sSet.readU64 (lp + LegOff.cachedMm) ∧
      posPnl = sSet.readU64 (lp + LegOff.posPnl) ∧
      rawClose.toNat =
        (if 0 < shortfall.toNat ∨ (freeCap.toNat = 0 ∧ legLock.toNat = 0) ∨
            reqQty.toNat = 0 ∨ (sClk.readU64 (lp + LegOff.rawBasis)).toNat ≤ reqQty.toNat
         then (sClk.readU64 (lp + LegOff.rawBasis)).toNat else reqQty.toNat) ∧
      0 < rawClose.toNat ∧ rawClose.toNat ≤ (sClk.readU64 (lp + LegOff.rawBasis)).toNat ∧
      op12AfterSettleM c metas signers ix mode slotIdxU curSlot rawClose
        (sClk.readU64 (lp + LegOff.rawBasis) - rawClose) shortfall freeCap legLock legMm posPnl
        (sClk.readU64 (mData + MktOff.marketId)) (sClk.readU8 (lp + LegOff.side)) sSet = .ok () sPost := by
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
  let lp := Program.legPtrAt fData slotIdxU
  unfold op12FromSettleM at hFromSettle
  rw [bind_ok_iff] at hFromSettle; rcases hFromSettle with ⟨shortfall, sSet, hSet, hPeel⟩
  have hSetSpec := kernel_settleAndRefreshLeg_spec dData mData fData slotIdxU curSlot shortfall (mode == 0)
    sClk sSet hdV hmV hfV hSlotLt hDM hDF hMF (hSpCk.mono (by omega)) hSet
  have hMetaSet := settleAndRefreshLeg_meta dData mData fData slotIdxU curSlot (mode == 0) sClk shortfall sSet hSet
  have hSpSet : StackRoom sSet 3844 := hSetSpec.2.1.room_after (need := 3844) hSpCk
  have hPeel := bind_loadU64_ok hPeel
  have hPeel := bind_loadU64_ok hPeel
  have hPeel := bind_loadU64_ok hPeel
  have hPeel := bind_loadU64_ok hPeel
  let freeCap := sSet.readU64 (fData + PflOff.capital)
  let legLock := sSet.readU64 (lp + LegOff.lockedMm)
  let legMm   := sSet.readU64 (lp + LegOff.cachedMm)
  let posPnl  := sSet.readU64 (lp + LegOff.posPnl)
  let rawB    := sClk.readU64 (lp + LegOff.rawBasis)
  let rawClose := if (decide (shortfall > 0) || freeCap == 0 && legLock == 0 || reqQty == 0 || decide (reqQty ≥ rawB)) = true then rawB else reqQty
  have hRawCloseNat : rawClose.toNat =
      (if 0 < shortfall.toNat ∨ (freeCap.toNat = 0 ∧ legLock.toNat = 0) ∨ reqQty.toNat = 0 ∨ rawB.toNat ≤ reqQty.toNat
       then rawB.toNat else reqQty.toNat) :=
    op12_rawClose_nat_aux shortfall freeCap legLock reqQty rawB
  have hRawClosePos : 0 < rawClose.toNat ∧ rawClose.toNat ≤ rawB.toNat := by
    rw [hRawCloseNat]; split
    · exact ⟨hRawPos, Nat.le_refl _⟩
    · next hF =>
      have hReqNz : reqQty.toNat ≠ 0 := fun h => hF (Or.inr (Or.inr (Or.inl h)))
      have hReqLt : reqQty.toNat < rawB.toNat := Nat.lt_of_not_ge fun h => hF (Or.inr (Or.inr (Or.inr h)))
      exact ⟨Nat.pos_of_ne_zero hReqNz, Nat.le_of_lt hReqLt⟩
  exact ⟨sSet, shortfall, freeCap, legLock, legMm, posPnl, rawClose,
    hSet, hSetSpec.1, hSetSpec.2.1, hSpSet, hMetaSet, rfl, rfl, rfl, rfl,
    hRawCloseNat, hRawClosePos.1, hRawClosePos.2, hPeel⟩

private theorem op12_settle_to_pre_fee_step
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hB : AgaveTxBounds c metas signers ix)
    (h1 : 1 < metas.length)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (mAcct1 vAcct1 : ChainAcct)
    (hm1 : c.accts (metas[1]'h1).key = some mAcct1)
    (hmLive : isLiveMktAcct df.percProgId mAcct1)
    (mode : UInt8) (reqQty slotIdxU curSlot : UInt64)
    (hSlotLt : slotIdxU.toNat < MAX_LEGS.toNat) (sClk sPost : SvmState)
    (hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)))
    (hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)))
    (hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)))
    (hDM : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size)
    (hDF : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size)
    (hMF : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size)
    (hAccM1 : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)).toNat)
    (hSpCk : StackRoom sClk 3900)
    (hClkAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hRawPos : 0 < (sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis)).toNat)
    (hLegSidePre : acctLegSide vAcct1 slotIdxU.toNat =
      sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.side))
    (hFromSettle : op12FromSettleM c metas signers ix mode reqQty slotIdxU curSlot sClk sClk = .ok () sPost) :
    let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
    let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
    let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
    let lp := Program.legPtrAt fData slotIdxU
    ∃ (sSet sPreFee : SvmState)
      (shortfall freeCap legLock legMm posPnl rawClose freshCtx liqFee : UInt64),
      Program.settleAndRefreshLeg dData mData fData slotIdxU curSlot (mode == 0) sClk = .ok shortfall sSet ∧
      memEqOutside sSet.mem sClk.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdxU (mode == 0))) ∧
      AccMemUnchanged sSet sPreFee ∧
      StackRoom sPreFee 3500 ∧
      SvmMetaEq sClk sPreFee ∧
      freeCap = sSet.readU64 (fData + PflOff.capital) ∧
      legLock = sSet.readU64 (lp + LegOff.lockedMm) ∧
      legMm = sSet.readU64 (lp + LegOff.cachedMm) ∧
      posPnl = sSet.readU64 (lp + LegOff.posPnl) ∧
      (0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat + posPnl.toNat < legMm.toNat) ∧
      (0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat < legMm.toNat) ∧
      (mode = 0 → 0 < shortfall.toNat) ∧
      liqFee.toNat ≤ freeCap.toNat + legLock.toNat ∧
      rawClose.toNat =
        (if 0 < shortfall.toNat ∨ (freeCap.toNat = 0 ∧ legLock.toNat = 0) ∨
            reqQty.toNat = 0 ∨ (sClk.readU64 (lp + LegOff.rawBasis)).toNat ≤ reqQty.toNat
         then (sClk.readU64 (lp + LegOff.rawBasis)).toNat else reqQty.toNat) ∧
      0 < rawClose.toNat ∧ rawClose.toNat ≤ (sClk.readU64 (lp + LegOff.rawBasis)).toNat ∧
      (let side := acctLegSide vAcct1 slotIdxU.toNat
       let adlSide := if side == SIDE_LONG then acctMktAdlLong mAcct1 else acctMktAdlShort mAcct1
       let closeEff := floorMulDiv rawClose.toNat adlSide.toNat ADL_ONE.toNat
       let effNotional := ceilMulDiv closeEff (acctMktMarkPrice mAcct1).toNat POS_SCALE.toNat
       let maxFee := floorMulDiv effNotional (acctMktLiqFeeBps mAcct1).toNat BPS_DEN.toNat
       liqFee.toNat = min maxFee (freeCap.toNat + legLock.toNat)) ∧
      op12PostPreFeeM c metas signers ix mode slotIdxU curSlot rawClose freeCap legLock shortfall liqFee freshCtx
        (sClk.readU64 (mData + MktOff.marketId)) (sClk.readU8 (lp + LegOff.side)) sPreFee = .ok () sPost := by
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
  let lp := Program.legPtrAt fData slotIdxU
  obtain ⟨sSet, shortfall, freeCap, legLock, legMm, posPnl, rawClose,
      hSet, hSetMem, hStSet, hSpSet, hMetaSet, hFC, hLL, hLM, hPP, hRawCloseNat, hRawClosePos1, hRawClosePos2, hPeel⟩ :=
    op12_only_settle_step c metas signers ix mode reqQty slotIdxU curSlot hSlotLt sClk sPost
      hdV hmV hfV hDM hDF hMF hSpCk hRawPos hFromSettle
  unfold op12AfterSettleM at hPeel
  have ⟨sPreFee, freshCtx, availCap, liqFee, hAccSetPreFee, hStPreFee, hMetaPreFee,
      hAvNat, hTrig, hTrigAvail, hS1a, hFeeLeCap, hFeeFormula', hPeel⟩ :=
    op12_pre_fee_step df c metas signers ix hB h1 hnd1 mAcct1 vAcct1 hm1 hmLive
      hdV hmV hfV hDM hMF mode slotIdxU curSlot rawClose (sClk.readU64 (lp + LegOff.rawBasis) - rawClose)
      shortfall freeCap legLock legMm posPnl
      hSlotLt sClk sSet sPost hAccM1 hLegSidePre hSpCk hSpSet hClkAcc hSetMem hStSet hMetaSet
      (fun freshCtx _availCap liqFee =>
        op12PostPreFeeM c metas signers ix mode slotIdxU curSlot rawClose freeCap legLock shortfall liqFee freshCtx
          (sClk.readU64 (mData + MktOff.marketId)) (sClk.readU8 (lp + LegOff.side)))
      hPeel
  have hFeeLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat := by rw [← hAvNat]; exact hFeeLeCap
  have hMode0Pos : mode = 0 → 0 < shortfall.toNat :=
    fun hm => hS1a.elim (fun h1'' => absurd (hm.symm.trans h1'') (by decide)) (fun hPos => hPos)
  exact ⟨sSet, sPreFee, shortfall, freeCap, legLock, legMm, posPnl, rawClose, freshCtx, liqFee,
    hSet, hSetMem, hAccSetPreFee, hStPreFee, hMetaPreFee, hFC, hLL, hLM, hPP,
    hTrig, hTrigAvail, hMode0Pos, hFeeLe, hRawCloseNat, hRawClosePos1, hRawClosePos2, hFeeFormula', hPeel⟩

private theorem op12_from_settle_step
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hB : AgaveTxBounds c metas signers ix)
    (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length)
    (h3 : 3 < metas.length) (h5 : 5 < metas.length) (h6 : 6 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false)
    (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false)
    (hnd6 : ((txAccSpecs c metas signers)[6]'(by rw [txAccSpecs_length]; exact h6)).isDup = false)
    (hWrt0 : metaIsWritable metas (metas[0]'h0).key = true)
    (hWrt2 : metaIsWritable metas (metas[2]'h2).key = true)
    (dAcct1 mAcct1 vAcct1 : ChainAcct)
    (hd1 : c.accts (metas[0]'h0).key = some dAcct1)
    (hm1 : c.accts (metas[1]'h1).key = some mAcct1)
    (hv1 : c.accts (metas[2]'h2).key = some vAcct1)
    (hdSz : dAcct1.data.size = DexOff.size.toNat)
    (hmLive : isLiveMktAcct df.percProgId mAcct1)
    (hvLive : isLivePflAcct df.percProgId vAcct1)
    (hNe35Key : (metas[3]'h3).key ≠ (metas[5]'h5).key)
    (hTokKey6 : accKey (serializeTx c metas signers ix df.percProgId)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) = splTokenProgId)
    (mode : UInt8) (hMode01 : mode = 0 ∨ mode = 1) (reqQty slotIdxU curSlot : UInt64)
    (hSlotLt : slotIdxU.toNat < MAX_LEGS.toNat) (sClk sPost : SvmState)
    (hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)))
    (hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)))
    (hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)))
    (hDM : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size)
    (hDF : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size)
    (hMF : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size)
    (hAccM1 : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)).toNat)
    (hSpCk : StackRoom sClk 3900) (hMetaCk : SvmMetaEq (serializeTx c metas signers ix df.percProgId) sClk)
    (hClkAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hRawPos : 0 < (sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis)).toNat)
    (hLegSidePre : acctLegSide vAcct1 slotIdxU.toNat =
      sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.side))
    (hLegRawPre : acctLegRawBasis vAcct1 slotIdxU.toNat =
      sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis))
    (hFromSettle : op12FromSettleM c metas signers ix mode reqQty slotIdxU curSlot sClk sClk = .ok () sPost) :
    let cPost := commitTx c metas signers sPost
    let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
    let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
    let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
    let lp := Program.legPtrAt fData slotIdxU
    ∃ (vAcct2 : ChainAcct) (sSet : SvmState)
      (shortfall freeCap legLock legMm posPnl rawClose liqFee : UInt64),
      Program.settleAndRefreshLeg dData mData fData slotIdxU curSlot (mode == 0) sClk = .ok shortfall sSet ∧
      cPost.accts (metas[2]'h2).key = some vAcct2 ∧
      freeCap = sSet.readU64 (fData + PflOff.capital) ∧
      legLock = sSet.readU64 (lp + LegOff.lockedMm) ∧
      legMm = sSet.readU64 (lp + LegOff.cachedMm) ∧
      posPnl = sSet.readU64 (lp + LegOff.posPnl) ∧
      (0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat + posPnl.toNat < legMm.toNat) ∧
      (0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat < legMm.toNat) ∧
      (mode = 0 → 0 < shortfall.toNat) ∧
      (mode = 1 → shortfall = 0) ∧
      rawClose.toNat =
        (if 0 < shortfall.toNat ∨ (freeCap.toNat = 0 ∧ legLock.toNat = 0) ∨
            reqQty.toNat = 0 ∨ (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat ≤ reqQty.toNat
         then (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat else reqQty.toNat) ∧
      0 < rawClose.toNat ∧ rawClose.toNat ≤ (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat ∧
      (let side := acctLegSide vAcct1 slotIdxU.toNat
       let adlSide := if side == SIDE_LONG then acctMktAdlLong mAcct1 else acctMktAdlShort mAcct1
       let closeEff := floorMulDiv rawClose.toNat adlSide.toNat ADL_ONE.toNat
       let effNotional := ceilMulDiv closeEff (acctMktMarkPrice mAcct1).toNat POS_SCALE.toNat
       let maxFee := floorMulDiv effNotional (acctMktLiqFeeBps mAcct1).toNat BPS_DEN.toNat
       liqFee.toNat = min maxFee (freeCap.toNat + legLock.toNat)) ∧
      acctPflTotalCap vAcct2 + liqFee.toNat =
        (sSet.readU64 (fData + PflOff.capital)).toNat + (sSet.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (acctLegRawBasis vAcct2 slotIdxU.toNat).toNat =
        (if rawClose.toNat = (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat then 0
         else (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat - rawClose.toNat) ∧
      (0 < liqFee.toNat →
        ∃ lt1 vp1 lt2 vp2 : ChainAcct,
          c.accts (metas[3]'h3).key = some lt1 ∧ c.accts (metas[5]'h5).key = some vp1 ∧
          cPost.accts (metas[3]'h3).key = some lt2 ∧ cPost.accts (metas[5]'h5).key = some vp2 ∧
          lt1.owner = splTokenProgId ∧ vp1.owner = splTokenProgId ∧
          lt1.data.size = SPL_TOKEN_SIZE.toNat ∧ vp1.data.size = SPL_TOKEN_SIZE.toNat ∧
          (byteArrayReadU64 lt2.data 64).toNat = (byteArrayReadU64 lt1.data 64).toNat + liqFee.toNat ∧
          (byteArrayReadU64 vp2.data 64).toNat + liqFee.toNat = (byteArrayReadU64 vp1.data 64).toNat) ∧
      (mode = 0 →
        ∃ dAcct2 : ChainAcct,
          cPost.accts (metas[0]'h0).key = some dAcct2 ∧
          (acctDexTotalCapital dAcct2).toNat + liqFee.toNat = (sSet.readU64 (dData + DexOff.totalCapital)).toNat ∧
          (acctDexVaultBalance dAcct2).toNat + liqFee.toNat = (sSet.readU64 (dData + DexOff.vaultBalance)).toNat) := by
  obtain ⟨sSet, sPreFee, shortfall, freeCap, legLock, legMm, posPnl, rawClose, freshCtx, liqFee,
      hSet, hSetMemOut, hAccSetPreFee, hStPreFee, hMetaPreFee, hFC, hLL, hLM, hPP,
      hTrig, hTrigAvail, hMode0Pos, hFeeLe, hRawCloseNat, hRawClosePos1, hRawCloseLeClk, hFeeFormula', hPeel⟩ :=
    op12_settle_to_pre_fee_step df c metas signers ix hB h1 hnd1 mAcct1 vAcct1 hm1 hmLive
      mode reqQty slotIdxU curSlot hSlotLt sClk sPost hdV hmV hfV hDM hDF hMF hAccM1
      hSpCk hClkAcc hRawPos hLegSidePre hFromSettle
  have hRawCloseLeRawB : rawClose.toNat ≤ (sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis)).toNat :=
    hRawCloseLeClk
  obtain ⟨vAcct2, hMidSf, hC2V, hV2Cap, hV2Raw, hTokPost, hDexPost⟩ :=
    op12_after_pre_fee_step df c metas signers ix hB h0 h1 h2 h3 h5 h6 hnd0 hnd1 hnd2 hnd3 hnd5 hnd6
      hWrt0 hWrt2 dAcct1 mAcct1 vAcct1 hd1 hm1 hv1 hdSz hmLive.2.1 hvLive.2.1 hNe35Key hTokKey6
      mode hMode01 slotIdxU curSlot (sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis))
      rawClose shortfall freeCap legLock liqFee freshCtx
      (sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.side))
      hSlotLt hRawCloseLeRawB sClk sSet sPreFee sPost hdV hmV hfV (hSpCk.mono (by omega)) hStPreFee
      (hMetaCk.trans hMetaPreFee) hClkAcc hAccSetPreFee hSet hSetMemOut hFeeLe hLegRawPre rfl hFC hLL hPeel
  have hRawCloseNat' : rawClose.toNat =
      (if 0 < shortfall.toNat ∨ (freeCap.toNat = 0 ∧ legLock.toNat = 0) ∨
          reqQty.toNat = 0 ∨ (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat ≤ reqQty.toNat
       then (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat else reqQty.toNat) := by
    rw [hRawCloseNat, hLegRawPre]
  have hRawCloseLeV : rawClose.toNat ≤ (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat := by
    rw [hLegRawPre]; exact hRawCloseLeClk
  exact ⟨vAcct2, sSet, shortfall, freeCap, legLock, legMm, posPnl, rawClose, liqFee,
    hSet, hC2V, hFC, hLL, hLM, hPP, hTrig, hTrigAvail, hMode0Pos, hMidSf,
    hRawCloseNat', hRawClosePos1, hRawCloseLeV, hFeeFormula', hV2Cap, hV2Raw, hTokPost, hDexPost⟩

private def op12PostSetupM (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (mode : UInt8) (reqQty : UInt64) : SolanaM Unit := do
  let specs := txAccSpecs c metas signers
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
  SolanaM.require ((← loadU8 mData MktOff.status) == STATUS_ACTIVE) PErr.invalidStatus
  let curSlot ← Program.getClockSlot
  Program.checkOracleFresh mData curSlot
  let mktId ← loadU64 mData MktOff.marketId
  let slotIdx ← Program.findLegLoop fData mktId 0
  SolanaM.require (slotIdx < MAX_LEGS) PErr.legNotFound
  let lp := Program.legPtrAt fData slotIdx
  Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)) (lp + LegOff.market) PErr.marketMismatch
  let side ← loadU8 lp LegOff.side
  let rawB ← loadU64 lp LegOff.rawBasis
  SolanaM.require (side != SIDE_FLAT && rawB > 0) PErr.invalidSide
  let shortfall ← Program.settleAndRefreshLeg dData mData fData slotIdx curSlot (mode == 0)
  let freeCap ← loadU64 fData PflOff.capital
  let legLock ← loadU64 lp LegOff.lockedMm
  let legMm ← loadU64 lp LegOff.cachedMm
  let posPnl ← loadU64 lp LegOff.posPnl
  let rawClose := if (decide (shortfall > 0) || freeCap == 0 && legLock == 0 || reqQty == 0 || decide (reqQty ≥ rawB)) = true then rawB else reqQty
  let remRaw := rawB - rawClose
  let mktArr ← stackAlloc 8
  storeU64 mktArr 0 (accPtr ACC_MEM_LO specs 1)
  let n := UInt64.ofNat specs.length
  let (trailStart, trailCnt) ← if mode == 1 then do
      SolanaM.require (n >= 9) Err.notEnoughAccountKeys
      let lpTmp ← AccountView.nextCursor (accPtr ACC_MEM_LO specs 6)
      let loTmp ← AccountView.nextCursor lpTmp
      let tc := if n > 9 then n - 9 else 0
      let ts ← if tc > 0 then AccountView.nextCursor loTmp else pure (0 : UInt64)
      pure (ts, tc)
    else do
      let tc := if n > 7 then n - 7 else 0
      let ts ← if tc > 0 then AccountView.nextCursor (accPtr ACC_MEM_LO specs 6) else pure (0 : UInt64)
      pure (ts, tc)
  let freshCtx ← stackAlloc 40
  storeU64 freshCtx 0 (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size)
  storeU64 freshCtx 8 mktArr; storeU64 freshCtx 16 1
  storeU64 freshCtx 24 trailStart; storeU64 freshCtx 32 trailCnt
  Program.checkAllLegsFreshLoop fData freshCtx curSlot 0 false
  let availCap ← checkedAdd64 freeCap legLock
  let eq ← checkedAdd64 availCap posPnl
  SolanaM.require (shortfall > 0 || eq < legMm) PErr.positionHealthy
  SolanaM.require (mode == 1 || shortfall > 0) PErr.invalidParams
  let markP ← loadU64 mData MktOff.markPrice
  let adlSide ← loadU64 mData (if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)
  let closeEff ← Math.mulDiv64 rawClose adlSide ADL_ONE
  let notional ← Math.mulDiv64Ceil closeEff markP POS_SCALE
  let maxFee ← Math.mulDiv64 notional (← loadU64 mData MktOff.liqFeeBps) BPS_DEN
  let liqFee := if maxFee < availCap then maxFee else availCap
  if remRaw > 0 then
    let minMm ← loadU64 mData MktOff.minMm
    let mmBps ← loadU64 mData MktOff.mmBps
    let remEff ← Math.mulDiv64 remRaw adlSide ADL_ONE
    let remMm ← Program.computeMarginWithFloor remEff markP mmBps minMm
    let postAvail := availCap - liqFee
    let postEq ← checkedAdd64 postAvail posPnl
    SolanaM.require (remEff > 0 && postAvail > 0 && postEq >= remMm && remMm >= minMm) PErr.invalidParams
  op12PostPreFeeM c metas signers ix mode slotIdx curSlot rawClose freeCap legLock shortfall liqFee freshCtx
    mktId side

private theorem op12_setup_step
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleLiquidate ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    let mode : UInt8 := if 2 ≤ ix.size then byteArrayRead ix 1 else 0
    let reqQty : UInt64 := if 10 ≤ ix.size then byteArrayReadU64 ix 2 else 0
    7 ≤ metas.length ∧ (mode = 0 ∨ mode = 1) ∧
    ∀ (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length)
      (h3 : 3 < metas.length) (h5 : 5 < metas.length) (h6 : 6 < metas.length),
      ∃ (dAcct1 mAcct1 vAcct1 : ChainAcct),
        ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false ∧
        ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false ∧
        ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false ∧
        ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false ∧
        ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false ∧
        ((txAccSpecs c metas signers)[6]'(by rw [txAccSpecs_length]; exact h6)).isDup = false ∧
        metaIsWritable metas (metas[0]'h0).key = true ∧
        metaIsWritable metas (metas[2]'h2).key = true ∧
        c.accts (metas[0]'h0).key = some dAcct1 ∧
        c.accts (metas[1]'h1).key = some mAcct1 ∧
        c.accts (metas[2]'h2).key = some vAcct1 ∧
        isLiveDexAcct df.percProgId dAcct1 ∧
        isLiveMktAcct df.percProgId mAcct1 ∧
        isLivePflAcct df.percProgId vAcct1 ∧
        (metas[0]'h0).key ≠ (metas[1]'h1).key ∧
        (metas[0]'h0).key ≠ (metas[2]'h2).key ∧
        (metas[1]'h1).key ≠ (metas[2]'h2).key ∧
        (metas[3]'h3).key ≠ (metas[5]'h5).key ∧
        accKey (serializeTx c metas signers ix df.percProgId)
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) = splTokenProgId ∧
        acctMktDex mAcct1 = (metas[0]'h0).key ∧
        acctPflDex vAcct1 = (metas[0]'h0).key ∧
        DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) ∧
        MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) ∧
        PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) ∧
        spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size ∧
        spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size ∧
        spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size ∧
        ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)).toNat ∧
        op12PostSetupM c metas signers ix mode reqQty (serializeTx c metas signers ix df.percProgId) = .ok () sPost := by
  intro mode reqQty
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := hB.valid_input df.percProgId
  have hSpPre : StackRoom sPre 4096 := ⟨by change (4096 : Nat) ≤ STACK_MEM_HI.toNat; decide, Nat.le_refl _⟩
  have hPeel := hCall; unfold Program.handleLiquidate at hPeel
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨⟨n, dex, ixS, progId⟩, sP, hP0, hPeel⟩
  have hP0' := hP0; rw [hv.parseIxOnly_valid] at hP0'
  rcases Prod.mk.inj (SvmStep.ok.inj hP0').1 with ⟨rfl, rfl, rfl, rfl⟩
  cases (SvmStep.ok.inj hP0').2
  have ⟨hN7B, hPeel⟩ := bind_require_ok hPeel
  have hLen7 : 7 ≤ metas.length := by
    have hGe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hN7B)
    have hSz64 : UInt64.size = 2 ^ 64 := rfl
    rw [UInt64.toNat_ofNat_of_lt' (by rw [txAccSpecs_length]; have := hB.1; omega), txAccSpecs_length] at hGe
    exact hGe
  have h0 : 0 < metas.length := by omega
  have h1 : 1 < metas.length := by omega
  have h2 : 2 < metas.length := by omega
  have h3 : 3 < metas.length := by omega
  have h4 : 4 < metas.length := by omega
  have h5 : 5 < metas.length := by omega
  have h6 : 6 < metas.length := by omega
  rcases bind_pureM_ok (PureM.nextCursor _) hPeel with ⟨mkt, hN1, hPeel⟩
  rw [hv.nextCursor_at (k := 0) (by rw [txAccSpecs_length]; omega)] at hN1; cases hN1
  rcases bind_pureM_ok (PureM.nextCursor _) hPeel with ⟨pfl, hN2, hPeel⟩
  rw [hv.nextCursor_at (k := 1) (by rw [txAccSpecs_length]; omega)] at hN2; cases hN2
  rcases bind_pureM_ok (PureM.nextCursor _) hPeel with ⟨liqTok, hN3, hPeel⟩
  rw [hv.nextCursor_at (k := 2) (by rw [txAccSpecs_length]; omega)] at hN3; cases hN3
  rcases bind_pureM_ok (PureM.nextCursor _) hPeel with ⟨mint, hN4, hPeel⟩
  rw [hv.nextCursor_at (k := 3) (by rw [txAccSpecs_length]; omega)] at hN4; cases hN4
  rcases bind_pureM_ok (PureM.nextCursor _) hPeel with ⟨vaultPda, hN5, hPeel⟩
  rw [hv.nextCursor_at (k := 4) (by rw [txAccSpecs_length]; omega)] at hN5; cases hN5
  rcases bind_pureM_ok (PureM.nextCursor _) hPeel with ⟨tokProg, hN6, hPeel⟩
  rw [hv.nextCursor_at (k := 5) (by rw [txAccSpecs_length]; omega)] at hN6; cases hN6
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hPeel with ⟨_, hNd0, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hPeel with ⟨_, hNd1, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hPeel with ⟨_, hNd2, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hPeel with ⟨_, hNd3, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hPeel with ⟨_, hNd4, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hPeel with ⟨_, hNd5, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hPeel with ⟨_, hNd6, hPeel⟩
  have hnd0 := nonDup_of_requireNonDup hB h0 hNd0
  have hnd1 := nonDup_of_requireNonDup hB h1 hNd1
  have hnd2 := nonDup_of_requireNonDup hB h2 hNd2
  have hnd3 := nonDup_of_requireNonDup hB h3 hNd3
  have hnd4 := nonDup_of_requireNonDup hB h4 hNd4
  have hnd5 := nonDup_of_requireNonDup hB h5 hNd5
  have hnd6 := nonDup_of_requireNonDup hB h6 hNd6
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨modeP, sM, hM, hPeel⟩
  rcases loadOptU8_ok _ _ _ _ _ _ hM with ⟨hsM, hModeEq⟩; subst sM
  have ⟨hModeLeB, hPeel⟩ := bind_require_ok hPeel
  have hMode01 : modeP = 0 ∨ modeP = 1 := by
    have hLe : modeP.toNat ≤ 1 := by exact UInt8.le_iff_toNat_le.mp (of_decide_eq_true hModeLeB)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hLe with h | h
    · exact Or.inl (UInt8.toNat_inj.mp h)
    · exact Or.inr (UInt8.toNat_inj.mp h)
  have hIxLt64 : ix.size < UInt64.size := by
    have hB2 := hB.2.2; change ix.size < 2 ^ 64
    have : 0 ≤ ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 := Nat.zero_le _
    omega
  have hIxU : (UInt64.ofNat ix.size).toNat = ix.size := UInt64.toNat_ofNat_of_lt' hIxLt64
  have hModeP_eq : modeP = mode := by
    rw [hModeEq]; dsimp only [mode]
    by_cases h2le : 2 ≤ ix.size
    · have ht : UInt64.ofNat ix.size > 1 := UInt64.lt_iff_toNat_lt.mpr (by rw [hIxU]; exact Nat.lt_of_lt_of_le (by decide) h2le)
      simp only [h2le, ht, ↓reduceIte]
      rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl]
      exact serializeTx_ix_readU8 c metas signers ix df.percProgId hB 1 (by omega)
    · have hf : ¬ UInt64.ofNat ix.size > 1 := fun h => h2le (by
        have h' := UInt64.lt_iff_toNat_lt.mp h; rw [hIxU] at h'
        have : (1 : UInt64).toNat = 1 := rfl; omega)
      simp only [h2le, hf, ↓reduceIte]
  subst hModeP_eq
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨reqQtyP, sQ, hQ, hPeel⟩
  rcases loadOptU64_ok _ _ _ _ _ _ hQ with ⟨hsQ, hReqEq⟩; subst sQ
  have hReqP_eq : reqQtyP = reqQty := by
    rw [hReqEq]; dsimp only [reqQty]
    by_cases h10le : 10 ≤ ix.size
    · have ht : UInt64.ofNat ix.size ≥ 2 + 8 := UInt64.le_iff_toNat_le.mpr (by rw [hIxU]; exact h10le)
      simp only [h10le, ht, ↓reduceIte]
      exact serializeTx_ix_readU64 c metas signers ix df.percProgId hB 2 h10le
    · have hf : ¬ UInt64.ofNat ix.size ≥ 2 + 8 := fun h => h10le (by
        have h' := UInt64.le_iff_toNat_le.mp h; rw [hIxU] at h'
        have : (2 + 8 : UInt64).toNat = 10 := rfl; omega)
      simp only [h10le, hf, ↓reduceIte]
  subst hReqP_eq
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hPeel with ⟨_, hWr0, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hPeel with ⟨_, hWr1, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hPeel with ⟨_, hWr2, hPeel⟩
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hWr0).1
  have hWrt1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff ..).mp hWr1).1
  have hWrt2 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h2 hnd2 ((prog_requireWritable_ok_iff ..).mp hWr2).1
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hPeel with ⟨_, hChk0, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hPeel with ⟨_, hChk1, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hPeel with ⟨_, hChk2, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hPeel with ⟨_, hDexM, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hPeel with ⟨_, hDexP, hPeel⟩
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨_, sDv, hDv, hPeel⟩
  have ⟨hsDv, hTokKey6⟩ : sDv = sPre ∧ accKey sPre (accPtr ACC_MEM_LO specs 6) = splTokenProgId := by
    unfold Program.checkDexVaultAndMint at hDv
    rcases bind_pureM_ok (PureM.rawLoadU8 _) hDv with ⟨_, _, hDv⟩
    rcases bind_pureM_ok (PureM.require _ _) hDv with ⟨_, _, hDv⟩
    rcases bind_pureM_ok (PureM.rawLoadU8 _) hDv with ⟨_, _, hDv⟩
    rcases bind_pureM_ok (PureM.require _ _) hDv with ⟨_, _, hDv⟩
    rcases bind_pureM_ok (PureM.rawLoadU8 _) hDv with ⟨_, _, hDv⟩
    rcases bind_pureM_ok (PureM.require _ _) hDv with ⟨_, _, hDv⟩
    rw [bind_ok_iff] at hDv; rcases hDv with ⟨_, sTp, hTp, hDv⟩
    unfold Program.checkTokenProg at hTp
    have hTp := bind_loadU64_ok hTp; have ⟨hW0, hTp⟩ := bind_require_ok hTp
    have hTp := bind_loadU64_ok hTp; have ⟨hW1, hTp⟩ := bind_require_ok hTp
    have hTp := bind_loadU64_ok hTp; have ⟨hW2, hTp⟩ := bind_require_ok hTp
    have hTp := bind_loadU64_ok hTp; rw [require_ok_iff] at hTp; rcases hTp with ⟨hW3, hsTp⟩
    subst hsTp
    rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hDv with ⟨_, _, hDv⟩
    have hEqV := ((prog_requireKeyEq_ok_iff _ _ _ sPre sDv).mp hDv).2
    refine ⟨hEqV, ?_⟩
    unfold accKey readPubkey splTokenProgId
    rw [beq_iff_eq] at hW0 hW1 hW2 hW3
    rw [u64_add_0] at hW0; rw [hW0, hW1, hW2, hW3]; rfl
  subst hsDv
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hPeel with ⟨_, hNe35, hPeel⟩
  have hNe35Key : (metas[3]'h3).key ≠ (metas[5]'h5).key :=
    txAccSpecs_nonDup_key_ne c metas signers h3 h5 (by omega) hnd3 hnd5
  have hNe01Key : (metas[0]'h0).key ≠ (metas[1]'h1).key :=
    txAccSpecs_nonDup_key_ne c metas signers h0 h1 (by omega) hnd0 hnd1
  have hNe02Key : (metas[0]'h0).key ≠ (metas[2]'h2).key :=
    txAccSpecs_nonDup_key_ne c metas signers h0 h2 (by omega) hnd0 hnd2
  have hNe12Key : (metas[1]'h1).key ≠ (metas[2]'h2).key :=
    txAccSpecs_nonDup_key_ne c metas signers h1 h2 (by omega) hnd1 hnd2
  obtain ⟨dAcct1, hd1, hdOwn, hdSz, hdMag, hdSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hChk0
  obtain ⟨mAcct1, hm1, hmLive, hmDexRaw, hmSpan, _, _, _⟩ := Spec.requireMktAcct_ok rfl hB h0 h1 hnd0 hnd1 hChk1 hDexM
  obtain ⟨vAcct1, hv1, hvLive, hvDexRaw, hvSpan, _, _, _⟩ := Spec.requirePflAcct_ok rfl hB h0 h2 hnd0 hnd2 hChk2 hDexP
  have hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) := ⟨hdSpan.1, hdSpan.2⟩
  have hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) := ⟨hmSpan.1, hmSpan.2⟩
  have hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) := ⟨hvSpan.1, hvSpan.2⟩
  have hOr0 : c.acctOrEmpty (metas[0]'h0).key = dAcct1 := by unfold Chain.acctOrEmpty; rw [hd1]
  have hOr1 : c.acctOrEmpty (metas[1]'h1).key = mAcct1 := by unfold Chain.acctOrEmpty; rw [hm1]
  have hOr2 : c.acctOrEmpty (metas[2]'h2).key = vAcct1 := by unfold Chain.acctOrEmpty; rw [hv1]
  have hInfo0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hInfo1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have h10k' : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hAccM1 : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat := by
    dsimp only [specs]; rw [dataPtr_toNat_of_lt (by have := hInfo1.2.1; rw [h10k'] at this; omega)]; have := hInfo1.1; omega
  have hMktDex : acctMktDex mAcct1 = (metas[0]'h0).key := by
    have hK0 := hInfo0.2.2.2.1
    have hEq := ((prog_requireKeyEq_ok_iff _ _ _ sPre sPre).mp hDexM).1
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h1 hnd1 (off := MktOff.dex.toNat) (by rw [hOr1, hmLive.2.1]; decide)
    rw [hOr1] at hR; unfold acctMktDex; rw [← hR]; exact hEq.symm.trans hK0
  have hPflDex : acctPflDex vAcct1 = (metas[0]'h0).key := by
    have hK0 := hInfo0.2.2.2.1
    have hEq := ((prog_requireKeyEq_ok_iff _ _ _ sPre sPre).mp hDexP).1
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h2 hnd2 (off := PflOff.dex.toNat) (by rw [hOr2, hvLive.2.1]; decide)
    rw [hOr2] at hR; unfold acctPflDex; rw [← hR]; exact hEq.symm.trans hK0
  have hDM : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.size :=
    slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr0, hdSz]; exact Nat.le_refl _) (by rw [hOr1, hmLive.2.1]; exact Nat.le_refl _)
  have hDF : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) PflOff.size :=
    slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h2 (by omega) hnd0 hnd2 (by rw [hOr0, hdSz]; exact Nat.le_refl _) (by rw [hOr2, hvLive.2.1]; exact Nat.le_refl _)
  have hMF : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) PflOff.size :=
    slot_dataPtr_disjoint (progId := df.percProgId) hB h1 h2 (by omega) hnd1 hnd2 (by rw [hOr1, hmLive.2.1]; exact Nat.le_refl _) (by rw [hOr2, hvLive.2.1]; exact Nat.le_refl _)
  have hPostSetup : op12PostSetupM c metas signers ix mode reqQty sPre = .ok () sPost := hPeel
  exact ⟨hLen7, hMode01, fun _ _ _ _ _ _ =>
    ⟨dAcct1, mAcct1, vAcct1,
      hnd0, hnd1, hnd2, hnd3, hnd5, hnd6,
      hWrt0, hWrt2, hd1, hm1, hv1,
      ⟨hdOwn, hdSz, hdMag⟩, hmLive, hvLive,
      hNe01Key, hNe02Key, hNe12Key, hNe35Key, hTokKey6,
      hMktDex, hPflDex, hdV, hmV, hfV,
      hDM, hDF, hMF, hAccM1, hPostSetup⟩⟩

private theorem op12_parse_to_open_step
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix)
    (h1 : 1 < metas.length) (h2 : 2 < metas.length)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (mAcct1 vAcct1 : ChainAcct)
    (hm1 : c.accts (metas[1]'h1).key = some mAcct1)
    (hv1 : c.accts (metas[2]'h2).key = some vAcct1)
    (hmLive : isLiveMktAcct df.percProgId mAcct1)
    (hvLive : isLivePflAcct df.percProgId vAcct1)
    (hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)))
    (hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)))
    (mode : UInt8) (reqQty : UInt64)
    (hPostSetup : op12PostSetupM c metas signers ix mode reqQty (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ∃ (slotIdxU curSlot : UInt64) (sClk : SvmState),
      acctMktStatus mAcct1 = STATUS_ACTIVE ∧
      slotIdxU.toNat < MAX_LEGS.toNat ∧
      StackRoom sClk 3900 ∧
      SvmMetaEq (serializeTx c metas signers ix df.percProgId) sClk ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
      acctLegActive vAcct1 slotIdxU.toNat ≠ 0 ∧
      acctLegMarket vAcct1 slotIdxU.toNat = (metas[1]'h1).key ∧
      acctLegMarketId vAcct1 slotIdxU.toNat = acctMktMarketId mAcct1 ∧
      acctLegSide vAcct1 slotIdxU.toNat =
        sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.side) ∧
      acctLegRawBasis vAcct1 slotIdxU.toNat =
        sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis) ∧
      sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.side) ≠ SIDE_FLAT ∧
      0 < (sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis)).toNat ∧
      op12FromSettleM c metas signers ix mode reqQty slotIdxU curSlot sClk sClk = .ok () sPost := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hSpPre : StackRoom sPre 4096 := ⟨by change (4096 : Nat) ≤ STACK_MEM_HI.toNat; decide, Nat.le_refl _⟩
  have hOr1 : c.acctOrEmpty (metas[1]'h1).key = mAcct1 := by unfold Chain.acctOrEmpty; rw [hm1]
  have hPeel := hPostSetup; unfold op12PostSetupM at hPeel
  have hPeel := bind_loadU8_ok hPeel
  have ⟨hStActB, hPeel⟩ := bind_require_ok hPeel
  have hStAct : acctMktStatus mAcct1 = STATUS_ACTIVE := by
    have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h1 hnd1 (off := MktOff.status.toNat) (by rw [hOr1, hmLive.2.1]; decide)
    rw [hOr1] at hR; unfold acctMktStatus; rw [← hR]; exact beq_iff_eq.mp hStActB
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨curSlot, sClk, hClk, hPeel⟩
  have ⟨_, hAccCk, hStCk⟩ := getClockSlot_step curSlot sPre sClk (hSpPre.mono (by omega)) hClk
  have hMetaCk := getClockSlot_meta hClk
  have hSpCk : StackRoom sClk 3900 := hStCk.room_after (need := 3900) (hSpPre.mono (by omega))
  have hChkOrPure : PureM (Program.checkOracleFresh (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) curSlot) := by
    unfold Program.checkOracleFresh
    exact PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ => PureM.require _ _
  rcases bind_pureM_ok hChkOrPure hPeel with ⟨_, _, hPeel⟩
  have hPeel := bind_loadU64_ok hPeel
  rcases bind_pureM_ok (findLegLoop_pure _ _ _) hPeel with ⟨slotIdxU, hFind, hPeel⟩
  have ⟨hSlotLtB, hPeel⟩ := bind_require_ok hPeel
  have hSlotLt : slotIdxU.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlotLtB)
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hPeel with ⟨_, hLegMktKey, hPeel⟩
  have hPeel := bind_loadU8_ok hPeel
  have hPeel := bind_loadU64_ok hPeel
  have ⟨hOpenB, hPeel⟩ := bind_require_ok hPeel
  have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hClkAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = sPre.mem x :=
    fun x hx => hAccCk x fun hlt => Nat.not_le_of_gt hlt (Nat.le_trans hStLo hx)
  have hSideRaw : sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.side) ≠ SIDE_FLAT ∧
      0 < (sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.rawBasis)).toNat := by
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hOpenB
    exact ⟨hOpenB.1, UInt64.lt_iff_toNat_lt.mp hOpenB.2⟩
  have ⟨hLegActPre, hLegMktPre, hLegMidPre, hLegSidePre, hLegRawPre⟩ :=
    op12_leg_pre_reads df c metas signers ix hB h1 h2 hnd1 hnd2 mAcct1 vAcct1 hm1 hv1 hmLive hvLive
      hmV hfV slotIdxU hSlotLt sClk hClkAcc hFind hLegMktKey
  exact ⟨slotIdxU, curSlot, sClk, hStAct, hSlotLt, hSpCk, hMetaCk, hClkAcc,
    hLegActPre, hLegMktPre, hLegMidPre, hLegSidePre, hLegRawPre, hSideRaw.1, hSideRaw.2, hPeel⟩

/-- **Proof A, Rules 2 & 3 (`proofA_op12_chain_exact_trigger_and_flat_fee`)**:
    Non-vacuous compiled chain-state theorem directly on
    `Program.handleLiquidate ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost`
    and `cPost := commitTx c metas signers sPost`:
    1. Pins `dAcct1` (`metas[0]`), `mAcct1` (`metas[1]`), `vAcct1` (`metas[2]`), and victim leg
       `slotIdx < 8` (`acctLegActive ≠ 0 ∧ acctLegMarket = metas[1].key ∧ side ≠ SIDE_FLAT ∧ rawB > 0`),
    2. **Rule 2 (Unhealthy trigger on settled `sSet`):**
       `0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat + posPnl.toNat < legMm.toNat`
       (and therefore `0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat < legMm.toNat`),
       plus `mode = 0 → 0 < shortfall.toNat` and `mode = 1 → shortfall = 0`,
    3. **Rule 3 (Exact Cut 9b flat liquidation fee & `cPost` delta):**
       `liqFee.toNat = min (floorMulDiv (ceilMulDiv (floorMulDiv rawClose adlSide ADL_ONE) markP POS_SCALE) liqFeeBps BPS_DEN) (freeCap + legLock)`,
       victim `cPost` total capital debits exact `liqFee`, `rawBasis` drops by `rawClose`,
       when `0 < liqFee` SPL transfer moves exact `liqFee` from `vaultPda` (`metas[5]`) to `liqTok` (`metas[3]`),
       and in `mode = 0` DEX `totalCapital` & `vaultBalance` drop by exact `liqFee` from `sSet`. -/
theorem proofA_op12_chain_exact_trigger_and_flat_fee
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleLiquidate ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    let mode : UInt8 := if 2 ≤ ix.size then byteArrayRead ix 1 else 0
    let reqQty : UInt64 := if 10 ≤ ix.size then byteArrayReadU64 ix 2 else 0
    let cPost := commitTx c metas signers sPost
    7 ≤ metas.length ∧ (mode = 0 ∨ mode = 1) ∧
    ∀ (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length)
      (h3 : 3 < metas.length) (h5 : 5 < metas.length),
      (metas[0]'h0).key ≠ (metas[1]'h1).key ∧
      (metas[0]'h0).key ≠ (metas[2]'h2).key ∧
      (metas[1]'h1).key ≠ (metas[2]'h2).key ∧
      (metas[3]'h3).key ≠ (metas[5]'h5).key ∧
      ∃ (dAcct1 mAcct1 vAcct1 vAcct2 : ChainAcct) (slotIdx : Nat)
        (curSlot : UInt64) (sClk sSet : SvmState)
        (shortfall freeCap legLock legMm posPnl rawClose liqFee : UInt64),
        let specs := txAccSpecs c metas signers
        let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
        let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
        let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
        let lp := Program.legPtrAt fData (UInt64.ofNat slotIdx)
        c.accts (metas[0]'h0).key = some dAcct1 ∧
        c.accts (metas[1]'h1).key = some mAcct1 ∧
        c.accts (metas[2]'h2).key = some vAcct1 ∧
        cPost.accts (metas[2]'h2).key = some vAcct2 ∧
        isLiveDexAcct df.percProgId dAcct1 ∧
        isLiveMktAcct df.percProgId mAcct1 ∧
        isLivePflAcct df.percProgId vAcct1 ∧
        acctMktDex mAcct1 = (metas[0]'h0).key ∧
        acctPflDex vAcct1 = (metas[0]'h0).key ∧
        acctMktStatus mAcct1 = STATUS_ACTIVE ∧
        slotIdx < MAX_LEGS.toNat ∧
        acctLegActive vAcct1 slotIdx ≠ 0 ∧
        acctLegMarket vAcct1 slotIdx = (metas[1]'h1).key ∧
        acctLegMarketId vAcct1 slotIdx = acctMktMarketId mAcct1 ∧
        acctLegSide vAcct1 slotIdx ≠ SIDE_FLAT ∧
        0 < (acctLegRawBasis vAcct1 slotIdx).toNat ∧
        StackRoom sClk 56 ∧
        (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
        Program.settleAndRefreshLeg dData mData fData (UInt64.ofNat slotIdx) curSlot (mode == 0) sClk = .ok shortfall sSet ∧
        freeCap = sSet.readU64 (fData + PflOff.capital) ∧
        legLock = sSet.readU64 (lp + LegOff.lockedMm) ∧
        legMm = sSet.readU64 (lp + LegOff.cachedMm) ∧
        posPnl = sSet.readU64 (lp + LegOff.posPnl) ∧
        (0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat + posPnl.toNat < legMm.toNat) ∧
        (0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat < legMm.toNat) ∧
        (mode = 0 → 0 < shortfall.toNat) ∧
        (mode = 1 → shortfall = 0) ∧
        rawClose.toNat =
          (if 0 < shortfall.toNat ∨ (freeCap.toNat = 0 ∧ legLock.toNat = 0) ∨
              reqQty.toNat = 0 ∨ (acctLegRawBasis vAcct1 slotIdx).toNat ≤ reqQty.toNat
           then (acctLegRawBasis vAcct1 slotIdx).toNat else reqQty.toNat) ∧
        0 < rawClose.toNat ∧ rawClose.toNat ≤ (acctLegRawBasis vAcct1 slotIdx).toNat ∧
        (let side := acctLegSide vAcct1 slotIdx
         let adlSide := if side == SIDE_LONG then acctMktAdlLong mAcct1 else acctMktAdlShort mAcct1
         let closeEff := floorMulDiv rawClose.toNat adlSide.toNat ADL_ONE.toNat
         let effNotional := ceilMulDiv closeEff (acctMktMarkPrice mAcct1).toNat POS_SCALE.toNat
         let maxFee := floorMulDiv effNotional (acctMktLiqFeeBps mAcct1).toNat BPS_DEN.toNat
         liqFee.toNat = min maxFee (freeCap.toNat + legLock.toNat)) ∧
        acctPflTotalCap vAcct2 + liqFee.toNat =
          (sSet.readU64 (fData + PflOff.capital)).toNat + (sSet.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
        (acctLegRawBasis vAcct2 slotIdx).toNat =
          (if rawClose.toNat = (acctLegRawBasis vAcct1 slotIdx).toNat then 0
           else (acctLegRawBasis vAcct1 slotIdx).toNat - rawClose.toNat) ∧
        (0 < liqFee.toNat →
          ∃ lt1 vp1 lt2 vp2 : ChainAcct,
            c.accts (metas[3]'h3).key = some lt1 ∧ c.accts (metas[5]'h5).key = some vp1 ∧
            cPost.accts (metas[3]'h3).key = some lt2 ∧ cPost.accts (metas[5]'h5).key = some vp2 ∧
            lt1.owner = splTokenProgId ∧ vp1.owner = splTokenProgId ∧
            lt1.data.size = SPL_TOKEN_SIZE.toNat ∧ vp1.data.size = SPL_TOKEN_SIZE.toNat ∧
            (byteArrayReadU64 lt2.data 64).toNat = (byteArrayReadU64 lt1.data 64).toNat + liqFee.toNat ∧
            (byteArrayReadU64 vp2.data 64).toNat + liqFee.toNat = (byteArrayReadU64 vp1.data 64).toNat) ∧
        (mode = 0 →
          ∃ dAcct2 : ChainAcct,
            cPost.accts (metas[0]'h0).key = some dAcct2 ∧
            (acctDexTotalCapital dAcct2).toNat + liqFee.toNat = (sSet.readU64 (dData + DexOff.totalCapital)).toNat ∧
            (acctDexVaultBalance dAcct2).toNat + liqFee.toNat = (sSet.readU64 (dData + DexOff.vaultBalance)).toNat) := by
  intro mode reqQty cPost
  obtain ⟨hLen7, hMode01, hBody⟩ := op12_setup_step df c metas signers ix sPost hB hCall
  refine ⟨hLen7, hMode01, fun h0 h1 h2 h3 h5 => ?_⟩
  have h6 : 6 < metas.length := by omega
  obtain ⟨dAcct1, mAcct1, vAcct1,
      hnd0, hnd1, hnd2, hnd3, hnd5, hnd6,
      hWrt0, hWrt2, hd1, hm1, hv1, hdLive, hmLive, hvLive,
      hNe01Key, hNe02Key, hNe12Key, hNe35Key, hTokKey6,
      hMktDex, hPflDex, hdV, hmV, hfV,
      hDM, hDF, hMF, hAccM1, hPostSetup⟩ := hBody h0 h1 h2 h3 h5 h6
  obtain ⟨slotIdxU, curSlot, sClk, hStAct, hSlotLt, hSpCk, hMetaCk, hClkAcc,
      hLegActPre, hLegMktPre, hLegMidPre, hLegSidePre, hLegRawPre,
      hSideNe, hRawPos, hPeel⟩ :=
    op12_parse_to_open_step df c metas signers ix sPost hB h1 h2 hnd1 hnd2 mAcct1 vAcct1
      hm1 hv1 hmLive hvLive hmV hfV mode reqQty hPostSetup
  obtain ⟨vAcct2, sSet, shortfall, freeCap, legLock, legMm, posPnl, rawClose, liqFee,
      hSet, hC2V, hFC, hLL, hLM, hPP, hTrig, hTrigAvail, hMode0Pos, hMidSf',
      hRawCloseNat', hRawClosePos1, hRawCloseLeV, hFeeFormula', hV2Cap, hV2Raw, hTokPost, hDexPost⟩ :=
    op12_from_settle_step df c metas signers ix hB h0 h1 h2 h3 h5 h6 hnd0 hnd1 hnd2 hnd3 hnd5 hnd6
      hWrt0 hWrt2 dAcct1 mAcct1 vAcct1 hd1 hm1 hv1 hdLive.2.1 hmLive hvLive hNe35Key hTokKey6
      mode hMode01 reqQty slotIdxU curSlot hSlotLt sClk sPost hdV hmV hfV hDM hDF hMF hAccM1
      hSpCk hMetaCk hClkAcc hRawPos hLegSidePre hLegRawPre hPeel
  have hSetChain : Program.settleAndRefreshLeg (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
      (UInt64.ofNat slotIdxU.toNat) curSlot (mode == 0) sClk = .ok shortfall sSet := by
    rw [UInt64.ofNat_toNat]; exact hSet
  have hLL' : legLock = sSet.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
      (UInt64.ofNat slotIdxU.toNat) + LegOff.lockedMm) := by rw [UInt64.ofNat_toNat]; exact hLL
  have hLM' : legMm = sSet.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
      (UInt64.ofNat slotIdxU.toNat) + LegOff.cachedMm) := by rw [UInt64.ofNat_toNat]; exact hLM
  have hPP' : posPnl = sSet.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
      (UInt64.ofNat slotIdxU.toNat) + LegOff.posPnl) := by rw [UInt64.ofNat_toNat]; exact hPP
  have hSideV : acctLegSide vAcct1 slotIdxU.toNat ≠ SIDE_FLAT := by rw [hLegSidePre]; exact hSideNe
  have hRawV : 0 < (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat := by rw [hLegRawPre]; exact hRawPos
  exact ⟨hNe01Key, hNe02Key, hNe12Key, hNe35Key,
    dAcct1, mAcct1, vAcct1, vAcct2, slotIdxU.toNat, curSlot, sClk, sSet,
    shortfall, freeCap, legLock, legMm, posPnl, rawClose, liqFee,
    hd1, hm1, hv1, hC2V,
    hdLive, hmLive, hvLive,
    hMktDex, hPflDex, hStAct, hSlotLt, hLegActPre, hLegMktPre, hLegMidPre, hSideV, hRawV,
    hSpCk.mono (by omega), hClkAcc, hSetChain, hFC, hLL', hLM', hPP', hTrig, hTrigAvail,
    hMode0Pos, hMidSf', hRawCloseNat', hRawClosePos1, hRawCloseLeV,
    hFeeFormula', hV2Cap, hV2Raw, hTokPost, hDexPost⟩

/-- **Proof A, Rule 2 Non-Vacuous Contrapositive (`proofA_op12_chain_healthy_cannot_liquidate`)**:
    Suppose `Program.handleLiquidate` succeeds on `(c, metas, signers, ix)` with market `metas[1]` = `mAcct1`
    and victim portfolio `metas[2]` = `vAcct1`. If EVERY open active leg `slotIdx < 8` of `vAcct1` on
    `mAcct1` can absorb its own settlement loss `loss` and still meet `mmReq` out of
    `freeCap + legLock + posPnl` (`loss ≤ preAvail ∧ mmReq ≤ preAvail - loss`), then `False`!
    (Directly non-vacuous: cannot be proved without `hCall`!) -/
theorem proofA_op12_chain_healthy_cannot_liquidate
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleLiquidate ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost)
    (h1 : 1 < metas.length) (h2 : 2 < metas.length)
    (mAcct1 vAcct1 : ChainAcct)
    (hm1 : c.accts (metas[1]'h1).key = some mAcct1)
    (hv1 : c.accts (metas[2]'h2).key = some vAcct1)
    (hHealthy : ∀ slotIdx : Nat, slotIdx < MAX_LEGS.toNat →
      acctLegActive vAcct1 slotIdx ≠ 0 →
      acctLegMarket vAcct1 slotIdx = (metas[1]'h1).key →
      acctLegMarketId vAcct1 slotIdx = acctMktMarketId mAcct1 →
      acctLegSide vAcct1 slotIdx ≠ SIDE_FLAT →
      0 < (acctLegRawBasis vAcct1 slotIdx).toNat →
      let side := acctLegSide vAcct1 slotIdx
      let rawB := (acctLegRawBasis vAcct1 slotIdx).toNat
      let adlSide := if side == SIDE_LONG then acctMktAdlLong mAcct1 else acctMktAdlShort mAcct1
      let effQty := floorMulDiv rawB adlSide.toNat ADL_ONE.toNat
      let mmReq := marginWithFloorActiveNat side rawB effQty
        (acctMktMarkPrice mAcct1).toNat (acctMktMmBps mAcct1).toNat (acctMktMinMm mAcct1).toNat
      let loss := acctLegSettleLoss mAcct1 vAcct1 slotIdx
      let preAvail := (acctPflCapital vAcct1).toNat + (acctLegLockedMm vAcct1 slotIdx).toNat + (acctLegPosPnl vAcct1 slotIdx).toNat
      loss ≤ preAvail ∧ mmReq ≤ preAvail - loss) : False := by
  have hMain := proofA_op12_chain_exact_trigger_and_flat_fee df c metas signers ix sPost hB hCall
  have hLen7 : 7 ≤ metas.length := hMain.1
  have h0 : 0 < metas.length := by omega
  have h3 : 3 < metas.length := by omega
  have h5 : 5 < metas.length := by omega
  obtain ⟨hNe01, hNe02, hNe12, _, dAcct1, mAcct1', vAcct1', _, slotIdx, curSlot, sClk, sSet,
    shortfall, freeCap, legLock, legMm, posPnl, _, _, hd1, hm1', hv1', _,
    hdLive, hmLive, hvLive, _, _, _, hSlotLt, hAct, hMkt, hMid, hSideNe, hRawPos,
    hSpClk, hClkAcc, hSet, hFC, hLL, hLM, hPP, hTrig, _⟩ := hMain.2.2 h0 h1 h2 h3 h5
  have hmEq : mAcct1' = mAcct1 := Option.some.inj (hm1'.symm.trans hm1)
  have hvEq : vAcct1' = vAcct1 := Option.some.inj (hv1'.symm.trans hv1)
  cases hmEq; cases hvEq
  have hH := hHealthy slotIdx hSlotLt hAct hMkt hMid hSideNe hRawPos
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
  let slotIdxU := UInt64.ofNat slotIdx
  let lp := Program.legPtrAt fData slotIdxU
  have hv := hB.valid_input df.percProgId
  have hP0 := hCall; unfold Program.handleLiquidate at hP0
  rw [bind_ok_iff] at hP0; rcases hP0 with ⟨⟨_, _, _, _⟩, _, hP, hP0⟩
  rw [hv.parseIxOnly_valid] at hP; cases hP; have ⟨_, hP0⟩ := bind_require_ok hP0
  rcases bind_pureM_ok (PureM.nextCursor _) hP0 with ⟨_, hN1, hP0⟩
  rw [hv.nextCursor_at (k := 0) (by rw [txAccSpecs_length]; exact h0)] at hN1; cases hN1
  rcases bind_pureM_ok (PureM.nextCursor _) hP0 with ⟨_, hN2, hP0⟩
  rw [hv.nextCursor_at (k := 1) (by rw [txAccSpecs_length]; exact h1)] at hN2; cases hN2
  rcases bind_pureM_ok (PureM.nextCursor _) hP0 with ⟨_, _, hP0⟩
  rcases bind_pureM_ok (PureM.nextCursor _) hP0 with ⟨_, _, hP0⟩
  rcases bind_pureM_ok (PureM.nextCursor _) hP0 with ⟨_, _, hP0⟩
  rcases bind_pureM_ok (PureM.nextCursor _) hP0 with ⟨_, _, hP0⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hP0 with ⟨_, hNd0, hP0⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hP0 with ⟨_, hNd1, hP0⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hP0 with ⟨_, hNd2, _⟩
  have hnd0 := nonDup_of_requireNonDup hB h0 hNd0
  have hnd1 := nonDup_of_requireNonDup hB h1 hNd1
  have hnd2 := nonDup_of_requireNonDup hB h2 hNd2
  have hOr0 : (c.acctOrEmpty (metas[0]'h0).key).data.size = DexOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hd1]; exact hdLive.2.1
  have hOr1 : (c.acctOrEmpty (metas[1]'h1).key).data.size = MktOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hm1]; exact hmLive.2.1
  have hOr2 : (c.acctOrEmpty (metas[2]'h2).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hv1]; exact hvLive.2.1
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDexSz : DexOff.size.toNat = 136 := rfl
  have hMktSz : MktOff.size.toNat = 464 := rfl
  have hPflSz : PflOff.size.toNat = 976 := rfl
  have hDP0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI0.2.1; rw [h10k] at this; omega)
  have hDP1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; rw [h10k] at this; omega)
  have hDP2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := hI2.2.1; rw [h10k] at this; omega)
  have hdV : DexPtrValid dData := ⟨by dsimp only [dData, specs]; rw [hDP0]; have := hI0.1; omega,
    by dsimp only [dData, specs]; rw [hDP0]; have h := hI0.2.1; rw [hOr0] at h; exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h⟩
  have hmV : MktPtrValid mData := ⟨by dsimp only [mData, specs]; rw [hDP1]; have := hI1.1; omega,
    by dsimp only [mData, specs]; rw [hDP1]; have h := hI1.2.1; rw [hOr1] at h; exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h⟩
  have hfV : PflPtrValid fData := ⟨by dsimp only [fData, specs]; rw [hDP2]; have := hI2.1; omega,
    by dsimp only [fData, specs]; rw [hDP2]; have h := hI2.2.1; rw [hOr2] at h; exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h⟩
  have hDisjDM := slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h1 (by decide) hnd0 hnd1 (by rw [hOr0]; exact Nat.le_refl _) (by rw [hOr1]; exact Nat.le_refl _)
  have hDisjDF := slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h2 (by decide) hnd0 hnd2 (by rw [hOr0]; exact Nat.le_refl _) (by rw [hOr2]; exact Nat.le_refl _)
  have hDisjMF := slot_dataPtr_disjoint (progId := df.percProgId) hB h1 h2 (by decide) hnd1 hnd2 (by rw [hOr1]; exact Nat.le_refl _) (by rw [hOr2]; exact Nat.le_refl _)
  have hAccM : ACC_MEM_LO.toNat ≤ mData.toNat := by dsimp only [mData, specs]; rw [hDP1]; have := hI1.1; omega
  have hAccF : ACC_MEM_LO.toNat ≤ fData.toNat := by dsimp only [fData, specs]; rw [hDP2]; have := hI2.1; omega
  have hMax8 : MAX_LEGS.toNat = 8 := rfl
  have hLegS : PflOff.legStride.toNat = 104 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hSz64 : UInt64.size = 2 ^ 64 := rfl
  have hSlotToN : slotIdxU.toNat = slotIdx := UInt64.toNat_ofNat_of_lt' (by rw [hSz64]; omega)
  have hSlotULt : slotIdxU.toNat < MAX_LEGS.toNat := by rw [hSlotToN]; exact hSlotLt
  have hLb := settleAndRefreshLeg_health_lower_bound dData mData fData slotIdxU curSlot shortfall _ sClk sSet
    hdV hmV hfV hSlotULt hDisjDM hDisjDF hDisjMF hSpClk hSet
  have hLpV := legPtrAt_spanValid hfV hSlotULt
  have hLpNat := legPtrAt_toNat hfV hSlotULt
  have hLegOff : legOffNat slotIdx = 144 + slotIdx * 104 := rfl
  have hClkMkt64 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      sClk.readU64 (mData + o) = byteArrayReadU64 mAcct1.data o.toNat := fun o ho =>
    (readU64_eq_of_mem_agree (hmV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1 fun x hx =>
      hClkAcc x (by have := hmV.inSpan_sub (w := 8) ho ⟨hx.1, by rw [h8n]; exact hx.2⟩; unfold inSpan at this; omega)).trans
      (slot_rdU64 hB h1 hnd1 hm1 o (by rw [hmLive.2.1]; exact ho))
  have hClkPfl64 : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat →
      sClk.readU64 (fData + o) = byteArrayReadU64 vAcct1.data o.toNat := fun o ho =>
    (readU64_eq_of_mem_agree (hfV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1 fun x hx =>
      hClkAcc x (by have := hfV.inSpan_sub (w := 8) ho ⟨hx.1, by rw [h8n]; exact hx.2⟩; unfold inSpan at this; omega)).trans
      (slot_rdU64 hB h2 hnd2 hv1 o (by rw [hvLive.2.1]; exact ho))
  have hLegPtrEq : ∀ (o : UInt64), o.toNat + 8 ≤ PflOff.legStride.toNat →
      lp + o = fData + UInt64.ofNat (legOffNat slotIdx + o.toNat) := fun o ho => by
    apply UInt64.toNat_inj.mp
    rw [u64_add_toNat_noWrap (by dsimp only [lp]; have := hLpV.2; omega),
      u64_add_ofNat_toNat_noWrap (by have := hfV.2; omega), hLpNat, hSlotToN]
    omega
  have hClkLeg64 : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.legStride.toNat →
      sClk.readU64 (lp + o) = byteArrayReadU64 vAcct1.data (legOffNat slotIdx + o.toNat) := fun o ho => by
    refine (readU64_eq_of_mem_agree (hLpV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1 fun x hx =>
      hClkAcc x (by
        have := legPtrAt_inSpan_pfl hfV hSlotULt (hLpV.inSpan_sub (w := 8) ho ⟨hx.1, by rw [h8n]; exact hx.2⟩)
        unfold inSpan at this; omega)).trans ?_
    rw [hLegPtrEq o ho]
    have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h2 hnd2
      (off := legOffNat slotIdx + o.toNat) (by rw [hOr2]; omega)
    rw [show Chain.acctOrEmpty c (metas[2]'h2).key = vAcct1 from by unfold Chain.acctOrEmpty; rw [hv1]] at hR
    dsimp only [fData, specs]; exact hR
  have hClkLegSide : sClk.readU8 (lp + LegOff.side) = acctLegSide vAcct1 slotIdx := by
    have h1n : (1 : UInt64).toNat = 1 := rfl
    have hS1 : LegOff.side.toNat = 1 := rfl
    have hIn : inSpan (lp + LegOff.side) 1 (lp + LegOff.side) := ⟨Nat.le_refl _, by rw [h1n]; omega⟩
    have hMem := hClkAcc (lp + LegOff.side) (by
      have := legPtrAt_inSpan_pfl hfV hSlotULt (hLpV.inSpan_sub (w := 1) (by decide) hIn)
      unfold inSpan at this; omega)
    have hPtr : lp + LegOff.side = fData + UInt64.ofNat (legOffNat slotIdx + LegOff.side.toNat) := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_toNat_noWrap (by dsimp only [lp]; have := hLpV.2; omega),
        u64_add_ofNat_toNat_noWrap (by have := hfV.2; omega), hLpNat, hSlotToN]
      omega
    have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h2 hnd2
      (off := legOffNat slotIdx + LegOff.side.toNat) (by rw [hOr2]; omega)
    rw [show Chain.acctOrEmpty c (metas[2]'h2).key = vAcct1 from by unfold Chain.acctOrEmpty; rw [hv1]] at hR
    change sClk.mem _ = _; rw [hMem, hPtr]; dsimp only [fData, specs]; exact hR
  have hSideEq : sClk.readU8 (lp + LegOff.side) = acctLegSide vAcct1 slotIdx := hClkLegSide
  have hRawEq : sClk.readU64 (lp + LegOff.rawBasis) = acctLegRawBasis vAcct1 slotIdx := hClkLeg64 LegOff.rawBasis (by decide)
  have hEkEq : sClk.readU64 (lp + LegOff.entryK) = acctLegEntryK vAcct1 slotIdx := hClkLeg64 LegOff.entryK (by decide)
  have hCapEq : sClk.readU64 (fData + PflOff.capital) = acctPflCapital vAcct1 := hClkPfl64 PflOff.capital (by decide)
  have hLockEq : sClk.readU64 (lp + LegOff.lockedMm) = acctLegLockedMm vAcct1 slotIdx := hClkLeg64 LegOff.lockedMm (by decide)
  have hPnlEq : sClk.readU64 (lp + LegOff.posPnl) = acctLegPosPnl vAcct1 slotIdx := hClkLeg64 LegOff.posPnl (by decide)
  have hKlEq : sClk.readU64 (mData + MktOff.kLong) = acctMktKLong mAcct1 := hClkMkt64 MktOff.kLong (by decide)
  have hKsEq : sClk.readU64 (mData + MktOff.kShort) = acctMktKShort mAcct1 := hClkMkt64 MktOff.kShort (by decide)
  have hAlEq : sClk.readU64 (mData + MktOff.adlLong) = acctMktAdlLong mAcct1 := hClkMkt64 MktOff.adlLong (by decide)
  have hAsEq : sClk.readU64 (mData + MktOff.adlShort) = acctMktAdlShort mAcct1 := hClkMkt64 MktOff.adlShort (by decide)
  have hMpEq : sClk.readU64 (mData + MktOff.markPrice) = acctMktMarkPrice mAcct1 := hClkMkt64 MktOff.markPrice (by decide)
  have hMmEq : sClk.readU64 (mData + MktOff.mmBps) = acctMktMmBps mAcct1 := hClkMkt64 MktOff.mmBps (by decide)
  have hMinEq : sClk.readU64 (mData + MktOff.minMm) = acctMktMinMm mAcct1 := hClkMkt64 MktOff.minMm (by decide)
  have hSideNz : (sClk.readU8 (lp + LegOff.side) == SIDE_FLAT || sClk.readU64 (lp + LegOff.rawBasis) == 0) = false := by
    rw [hSideEq, hRawEq, Bool.or_eq_false_iff]
    exact ⟨beq_false_of_ne hSideNe, beq_false_of_ne (UInt64.pos_iff_ne_zero.mp (UInt64.lt_iff_toNat_lt.mpr hRawPos))⟩
  have hLossEq : (if sClk.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧ 0 < (sClk.readU64 (lp + LegOff.rawBasis)).toNat ∧
        (sClk.readU64 (mData + if sClk.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat < (sClk.readU64 (lp + LegOff.entryK)).toNat
      then mulDivCeilSatNat (sClk.readU64 (lp + LegOff.rawBasis)).toNat
        ((sClk.readU64 (lp + LegOff.entryK)).toNat - (sClk.readU64 (mData + if sClk.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat)
        (POS_SCALE * K_SCALE).toNat else 0) = acctLegSettleLoss mAcct1 vAcct1 slotIdx := by
    unfold acctLegSettleLoss; dsimp only
    rw [hSideEq, hRawEq, hEkEq]
    by_cases hSL : acctLegSide vAcct1 slotIdx = SIDE_LONG
    · have hSLB : (acctLegSide vAcct1 slotIdx == SIDE_LONG) = true := beq_iff_eq.mpr hSL
      rw [hSLB]; simp only [↓reduceIte, hKlEq, hSL, hAct, hMid, hRawPos, ne_eq, not_false_eq_true, true_and]
    · have hSLB : (acctLegSide vAcct1 slotIdx == SIDE_LONG) = false := beq_false_of_ne hSL
      rw [hSLB]; simp only [Bool.false_eq_true, ↓reduceIte, hKsEq, hSL, hAct, hMid, hRawPos, ne_eq, not_false_eq_true, true_and]
  have hMmEqNat : (sSet.readU64 (lp + LegOff.cachedMm)).toNat =
      marginWithFloorActiveNat (acctLegSide vAcct1 slotIdx) (acctLegRawBasis vAcct1 slotIdx).toNat
        (floorMulDiv (acctLegRawBasis vAcct1 slotIdx).toNat
          (if acctLegSide vAcct1 slotIdx == SIDE_LONG then acctMktAdlLong mAcct1 else acctMktAdlShort mAcct1).toNat ADL_ONE.toNat)
        (acctMktMarkPrice mAcct1).toNat (acctMktMmBps mAcct1).toNat (acctMktMinMm mAcct1).toNat := by
    rw [hLb.1, hSideNz]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hSideEq, hRawEq, hMpEq, hMmEq, hMinEq]
    by_cases hSL : (acctLegSide vAcct1 slotIdx == SIDE_LONG) = true
    · simp only [hSL, ↓reduceIte, hAlEq]
    · simp only [hSL, Bool.false_eq_true, ↓reduceIte, hAsEq]
  dsimp only at hLb hH
  rw [hCapEq, hLockEq, hPnlEq, hLossEq] at hLb
  have ⟨hSf0, hPostGe⟩ := hLb.2 hH.1
  rw [← hFC, ← hLL, ← hPP] at hPostGe
  rw [← hMmEqNat, ← hLM] at hH
  rcases hTrig with hSfPos | hLt
  · rw [hSf0] at hSfPos; exact absurd hSfPos (by decide)
  · omega


end Percolator.Verify.ProofA_ExactRules
