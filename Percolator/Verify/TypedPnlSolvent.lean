import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedAdlSafety
import Percolator.Verify.PureChainInvariants

namespace Percolator.Verify.TypedPnlSolvent

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition
open TypedAdlSafety (winnerGainKNat loserLossKNat ceilDivN)

abbrev D_PNL : Nat := POS_SCALE.toNat * K_SCALE.toNat

private theorem denominator_pos : (0 : Int) < D_PNL := by decide

/-- Enumerate the active slots on this market in the listed live DEX portfolios.
The chain predicate below requires the portfolio keys to be a duplicate-free cover. -/
noncomputable def marketLegs (prog dex key : Pubkey) (db : AccountDb) (keys : List Pubkey) :
    List Leg := by
  classical
  exact keys.flatMap fun pk =>
    match db.accts pk with
    | none => []
    | some p =>
      if IsPflAcct prog p ∧ (pflOf p).dex = dex then
        ((List.range MAX_LEGS.toNat).map (legOf p)).filter
          (fun l => l.active != 0 && l.market == key)
      else []

def sideRaw (side : UInt8) (legs : List Leg) : Nat :=
  PureChainInvariants.sumBy (fun l => l.rawBasis.toNat) (legs.filter (·.side == side))

/-- Positive terms are unrealized losses and negative terms are unrealized gains. -/
def legUnreal (k : Nat) (l : Leg) : Int :=
  (l.rawBasis.toNat : Int) * ((l.entryK.toNat : Int) - k)

def sideUnreal (side : UInt8) (k : Nat) (legs : List Leg) : Int :=
  ((legs.filter (·.side == side)).map (legUnreal k)).sum

def unrealLong (m : Market) (legs : List Leg) : Int := sideUnreal SIDE_LONG m.kLong.toNat legs
def unrealShort (m : Market) (legs : List Leg) : Int := sideUnreal SIDE_SHORT m.kShort.toNat legs

structure MarketPnlSolvent (m : Market) (legs : List Leg) : Prop where
  balanced : m.oiLong = m.oiShort
  long_le_raw : m.oiLong.toNat ≤ m.rawBasisLong.toNat
  short_le_raw : m.oiShort.toNat ≤ m.rawBasisShort.toNat
  long_raw : m.rawBasisLong.toNat = sideRaw SIDE_LONG legs
  short_raw : m.rawBasisShort.toNat = sideRaw SIDE_SHORT legs
  long_adl : m.rawBasisLong.toNat * m.adlLong.toNat ≤ m.oiLong.toNat * ADL_ONE.toNat
  short_adl : m.rawBasisShort.toNat * m.adlShort.toNat ≤ m.oiShort.toNat * ADL_ONE.toNat
  solvent : (m.realizedPool.toNat : Int) * D_PNL + unrealLong m legs + unrealShort m legs ≥
    ((m.totalPosPnl.toNat : Int) + m.insFronted.toNat) * D_PNL

/-- The market snapshot and all its leg totals use the typed account codecs. -/
def TypedMktPnlSolventInv (prog dex : Pubkey) (db : AccountDb) (key : Pubkey)
    (keys : List Pubkey) : Prop :=
  keys.Nodup ∧
  (∀ pk p, db.accts pk = some p → IsPflAcct prog p → (pflOf p).dex = dex → pk ∈ keys) ∧
  ∀ a, db.accts key = some a → IsMktAcct prog a → (mktOf a).dex = dex →
    (mktOf a).status = STATUS_ACTIVE →
    MarketPnlSolvent (mktOf a) (marketLegs prog dex key db keys)

private theorem sum_legUnreal_shift (legs : List Leg) (k k' : Nat) :
    (legs.map (legUnreal k')).sum =
      (legs.map (legUnreal k)).sum +
        (((legs.map (fun l => l.rawBasis.toNat)).sum : Nat) : Int) * ((k : Int) - k') := by
  induction legs with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons, List.sum_cons, Int.natCast_add, Int.add_mul, legUnreal] at *
    rw [ih]
    simp only [Int.mul_sub]
    omega

private theorem sideUnreal_shift (side : UInt8) (legs : List Leg) (k k' : Nat) :
    sideUnreal side k' legs = sideUnreal side k legs + (sideRaw side legs : Int) * ((k : Int) - k') :=
  sum_legUnreal_shift _ _ _

private theorem sideUnreal_settled (side : UInt8) (legs : List Leg) (k : Nat)
    (h : ∀ l ∈ legs, l.side = side → l.entryK.toNat = k) :
    sideUnreal side k legs = 0 := by
  unfold sideUnreal
  have zero : ∀ xs : List Leg, (∀ l ∈ xs, legUnreal k l = 0) →
      (xs.map (legUnreal k)).sum = 0 := by
    intro xs
    induction xs with
    | nil => simp
    | cons l ls ih =>
      intro hall
      simp [hall l (by simp), ih (fun a ha => hall a (by simp [ha]))]
  apply zero
  intro l hl
  obtain ⟨hm, hs⟩ := List.mem_filter.mp hl
  simp [legUnreal, h l hm (beq_iff_eq.mp hs)]

private theorem fronted_le_insurance {insurance fronted bps : Nat} (hbps : bps ≤ 5000)
    (hcap : fronted * 10000 ≤ (insurance + fronted) * bps) : fronted ≤ insurance := by
  have h := Nat.le_trans hcap (Nat.mul_le_mul_left (insurance + fronted) hbps)
  rw [Nat.add_mul] at h
  omega

/-- The two-times insurance bound uses the preexisting combined-NAV bound.
Once every directional leg is settled, claims are bounded by the realized pool. -/
theorem typed_bounty_not_claimable_maxFront5000 {m : Market} {legs : List Leg} {I0 SN S0 : Nat}
    (h : MarketPnlSolvent m legs) (hg : MktGlobalInv m)
    (hbps : m.maxFrontBps.toNat ≤ 5000)
    (hnav : I0 * SN ≤ (m.insurance.toNat + m.insFronted.toNat) * S0)
    (hcap : m.insFronted.toNat * 10000 ≤
      (m.insurance.toNat + m.insFronted.toNat) * m.maxFrontBps.toNat) :
    I0 * SN ≤ 2 * m.insurance.toNat * S0 ∧
    (0 < m.insFronted.toNat → m.realizedPool = 0 ∧
      ((m.totalPosPnl.toNat : Int) + m.insFronted.toNat) * D_PNL ≤
        unrealLong m legs + unrealShort m legs) ∧
    ((∀ l ∈ legs, l.side = SIDE_LONG → l.entryK = m.kLong) →
     (∀ l ∈ legs, l.side = SIDE_SHORT → l.entryK = m.kShort) →
      m.insFronted = 0 ∧ m.totalPosPnl.toNat ≤ m.realizedPool.toNat) := by
  have hmutex := hg.2.2.2.1
  have hfront := fronted_le_insurance hbps hcap
  refine ⟨Nat.le_trans hnav (Nat.mul_le_mul_right S0 (by omega)), ?_, ?_⟩
  · intro hf
    have hz : m.realizedPool = 0 := hmutex.resolve_right (by
      intro e
      simp [e] at hf)
    have hs := h.solvent
    rw [hz] at hs
    exact ⟨hz, by simpa using hs⟩
  · intro hl hr
    have hs := h.solvent
    have hL := sideUnreal_settled SIDE_LONG legs m.kLong.toNat
      (fun l hm hd => congrArg UInt64.toNat (hl l hm hd))
    have hR := sideUnreal_settled SIDE_SHORT legs m.kShort.toNat
      (fun l hm hd => congrArg UInt64.toNat (hr l hm hd))
    unfold unrealLong unrealShort at hs
    rw [hL, hR, Int.add_zero, Int.add_zero] at hs
    have hm := Int.le_of_mul_le_mul_right hs denominator_pos
    have hf : m.insFronted = 0 := by
      rcases hmutex with hz | hz
      · simp [hz] at hm
        exact UInt64.toNat_inj.mp (by change _ = (0 : Nat); omega)
      · exact hz
    exact ⟨hf, by omega⟩

/-- With an empty realized pool, settling every directional leg also excludes positive claims. -/
theorem settled_zero_of_empty_pool {m : Market} {legs : List Leg}
    (h : MarketPnlSolvent m legs) (hp : m.realizedPool = 0)
    (hl : ∀ l ∈ legs, l.side = SIDE_LONG → l.entryK = m.kLong)
    (hs : ∀ l ∈ legs, l.side = SIDE_SHORT → l.entryK = m.kShort) :
    m.insFronted = 0 ∧ m.totalPosPnl = 0 := by
  have hc := h.solvent
  unfold unrealLong unrealShort at hc
  rw [sideUnreal_settled _ _ _ (fun l hm hd => congrArg UInt64.toNat (hl l hm hd)),
    sideUnreal_settled _ _ _ (fun l hm hd => congrArg UInt64.toNat (hs l hm hd)),
    Int.add_zero, Int.add_zero] at hc
  have hb := Int.le_of_mul_le_mul_right hc denominator_pos
  simp [hp] at hb
  exact ⟨UInt64.toNat_inj.mp (by change _ = (0 : Nat); omega), UInt64.toNat_inj.mp (by change _ = (0 : Nat); omega)⟩

private def emptyMarket : Market := Market.readBytes ByteArray.empty
private def emptyLeg : Leg := Leg.readBytes ByteArray.empty

/-- A fully settled market can hold an outstanding claim backed by the realized pool. -/
theorem settled_positive_pnl_counterexample :
    ∃ m legs, MarketPnlSolvent m legs ∧ MktGlobalInv m ∧
      m.maxFrontBps.toNat ≤ 5000 ∧
      m.insFronted.toNat * 10000 ≤
        (m.insurance.toNat + m.insFronted.toNat) * m.maxFrontBps.toNat ∧
      (∀ l ∈ legs, l.side = SIDE_LONG → l.entryK = m.kLong) ∧
      (∀ l ∈ legs, l.side = SIDE_SHORT → l.entryK = m.kShort) ∧ m.totalPosPnl ≠ 0 := by
  let m := { emptyMarket with realizedPool := 1, totalPosPnl := 1 }
  let l := { emptyLeg with active := 1, posPnl := 1 }
  refine ⟨m, [l], ⟨rfl, by decide, by decide, rfl, rfl, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, Or.inr rfl, fun _ => rfl, fun _ => by decide⟩,
    by decide, by decide, ?_, ?_, by decide⟩
  all_goals
    intro a ha _
    have e := List.mem_singleton.mp ha
    subst a
    rfl


/-! Oracle economics. The two raw totals may differ after ADL, so the rounding
bounds are compared after multiplying each leg-side index move by its own raw total. -/

private theorem oracle_rounding (oi rawW rawL deltaK : Nat)
    (hw : oi ≤ rawW) (hl : oi ≤ rawL) :
    rawW * winnerGainKNat oi rawW deltaK ≤ rawL * loserLossKNat oi rawL deltaK := by
  calc
    rawW * winnerGainKNat oi rawW deltaK ≤ oi * deltaK := by
      unfold winnerGainKNat
      split
      · rename_i h
        rcases h with hz | he
        · simp [hz]
        · simp [Nat.le_antisymm hw he]
      · rw [Nat.mul_comm rawW]
        exact Nat.div_mul_le_self _ _
    _ ≤ rawL * loserLossKNat oi rawL deltaK := by
      unfold loserLossKNat
      split
      · rename_i hz
        have : oi = 0 := by omega
        simp [this]
      · rw [Nat.mul_comm rawL]
        exact TypedAdlSafety.le_ceilDivN_mul (by omega)

private def moveK (m : Market) (winLong : Bool) (gain loss : UInt64) : Market :=
  if winLong then { m with kLong := m.kLong + gain, kShort := m.kShort - loss }
  else { m with kShort := m.kShort + gain, kLong := m.kLong - loss }

private theorem moveK_preserves {m : Market} {legs : List Leg} (h : MarketPnlSolvent m legs)
    {winLong : Bool} {gain loss : UInt64}
    (hg : (if winLong then m.kLong else m.kShort).toNat + gain.toNat < 2 ^ 64)
    (hl : loss.toNat ≤ (if winLong then m.kShort else m.kLong).toNat)
    (hf : (if winLong then m.rawBasisLong else m.rawBasisShort).toNat * gain.toNat ≤
          (if winLong then m.rawBasisShort else m.rawBasisLong).toNat * loss.toNat) :
    MarketPnlSolvent (moveK m winLong gain loss) legs := by
  have hs := h.solvent
  unfold unrealLong unrealShort at hs
  have hf' := Int.ofNat_le.mpr hf
  simp only [Int.natCast_mul] at hf'
  cases winLong <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at hg hl hf' <;>
    refine ⟨h.balanced, h.long_le_raw, h.short_le_raw, h.long_raw, h.short_raw,
      h.long_adl, h.short_adl, ?_⟩ <;>
    simp only [unrealLong, unrealShort, moveK, Bool.false_eq_true, ↓reduceIte] <;>
    rw [sideUnreal_shift SIDE_LONG legs m.kLong.toNat,
        sideUnreal_shift SIDE_SHORT legs m.kShort.toNat, ← h.long_raw, ← h.short_raw] <;>
    rw [u64_add_toNat hg, u64_sub_toNat hl, Int.natCast_add, Int.ofNat_sub hl] <;>
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg] <;>
    omega

private def sidePayName : Lean.Name :=
  Lean.mkPrivateNameCore `Percolator.Core.SimpleOps `Percolator.Core.SimpleOps.applySidePay

open Lean in
local elab "coreSidePay" : term => pure (mkConst sidePayName)

open Lean Elab Tactic in
local elab "unfoldSidePayAt " h:ident : tactic => withMainContext do
  let g ← getMainGoal
  replaceMainGoal [← Meta.unfoldLocalDecl g (← getFVarId h) sidePayName]

private theorem read_after_math {s t : SvmState} {p : Ptr} (hp : SpanValid p Market.size)
    (hs : StepOK s t 8) : Market.read t p = Market.read s p :=
  Market.read_eq_of_memStackOr hp hs.2.1 (fun _ _ => id)

private theorem winnerStep {oi raw delta gain : UInt64} {s t : SvmState} (sp : StackRoom s 8)
    (h : Core.SimpleOps.winnerGainK oi raw delta s = .ok gain t) :
    gain.toNat = winnerGainKNat oi.toNat raw.toNat delta.toNat ∧ StepOK s t 8 := by
  refine ⟨TypedAdlSafety.winnerGainK_toNat _ _ _ _
    ((TypedAdlSafety.winnerGainK_core_refines _ _ _ _ s sp.1).mp ⟨t, h⟩), ?_⟩
  unfold Core.SimpleOps.winnerGainK at h
  split at h
  · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact StepOK.refl _ _
  · exact (mulDiv64_step sp h).2.2

private theorem loserStep {oi raw delta loss : UInt64} {s t : SvmState} (sp : StackRoom s 8)
    (h : (if raw == 0 then pure delta else mulDiv64Ceil oi delta raw) s = .ok loss t) :
    loss.toNat = loserLossKNat oi.toNat raw.toNat delta.toNat ∧ StepOK s t 8 := by
  by_cases hz : raw = 0
  · subst raw
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨rfl, StepOK.refl _ _⟩
  · have hb : (raw == 0) = false := by simpa using hz
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨hpos, hval, hstep⟩ := mulDiv64Ceil_step sp h
    refine ⟨?_, hstep⟩
    simpa [loserLossKNat, ceilDivN, Nat.ne_of_gt hpos] using hval


local macro "peel " run:ident " into " val:rcasesPat ", " st:rcasesPat ", " eq:rcasesPat : tactic =>
  `(tactic| obtain ⟨$val:rcasesPat, $st:rcasesPat, $eq:rcasesPat, $run:ident⟩ :=
    (bind_ok_iff _ _ _ _ _).mp $run:ident)

set_option hygiene false in
local macro "readMarket " spec:ident : tactic =>
  `(tactic| (
    peel run into v, _, hv
    obtain ⟨rfl, rfl⟩ := ($spec _ _ _ _).mp hv))

private theorem bindIte {α β : Type} (c : Prop) [Decidable c]
    (a b : SolanaM α) (k : α → SolanaM β) :
    ((if c then a else b) >>= k) = (if c then a >>= k else b >>= k) := by
  by_cases h : c <;> simp [h]

private theorem sidePay_readback {p : Ptr} {s t : SvmState} {winLong : Bool} {delta : UInt64}
    (hp : SpanValid p Market.size) (sp : StackRoom s 16)
    (run : coreSidePay p winLong delta s = .ok () t) :
    t = s ∨ ∃ gain loss : UInt64,
      let m := Market.read s p
      let oiW := if winLong then m.oiLong else m.oiShort
      let rawW := if winLong then m.rawBasisLong else m.rawBasisShort
      let oiL := if winLong then m.oiShort else m.oiLong
      let rawL := if winLong then m.rawBasisShort else m.rawBasisLong
      let dK := delta.toNat * K_SCALE.toNat
      Market.read t p = moveK m winLong gain loss ∧
      gain.toNat = winnerGainKNat oiW.toNat rawW.toNat dK ∧
      loss.toNat = loserLossKNat oiL.toNat rawL.toNat dK ∧
      (if winLong then m.kLong else m.kShort).toNat + gain.toNat < 2 ^ 64 ∧
      loss.toNat ≤ (if winLong then m.kShort else m.kLong).toNat := by
  unfoldSidePayAt run
  by_cases hz : (delta == 0) = true
  · simp only [hz, ↓reduceIte] at run
    exact Or.inl ((pure_ok_iff _ _ _ _).mp run).2
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at run
    right
    cases winLong <;> simp only [Bool.false_eq_true, ↓reduceIte] at run ⊢
    · readMarket Market.get_oiShort_ok_iff
      readMarket Market.get_rawBasisShort_ok_iff
      readMarket Market.get_oiLong_ok_iff
      readMarket Market.get_rawBasisLong_ok_iff
      peel run into dK, _, hMul
      obtain ⟨_, _, hD, rfl⟩ := (checkedMul64_ok_iff _ _ _ _ _).mp hMul
      peel run into gain, _, hGain
      obtain ⟨hg, gs⟩ := winnerStep (sp.mono (by decide)) hGain
      peel run into _, _, hAdd
      obtain ⟨ha, _, _, hbound, _⟩ := Market.read_after_add_kShort _ _ _ _ _ hp hAdd
      have asp := ((addU64AtErr_ok_iff _ _ _ _ _ _ _).mp hAdd).2.2.2
      rw [← bindIte] at run
      peel run into loss, _, hLoss
      obtain ⟨hl, ls⟩ := loserStep (by rw [asp]; exact gs.1.room_after sp) hLoss
      peel run into _, _, hSub
      obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp run
      obtain ⟨hb, _, _, hle, _⟩ := Market.read_after_sub_kLong _ _ _ _ _ _ hp hSub
      rw [read_after_math hp ls, ha, read_after_math hp gs] at hb hle
      rw [read_after_math hp gs] at hbound
      exact ⟨gain, loss, hb, hD ▸ hg, hD ▸ hl, hbound, hle⟩
    · readMarket Market.get_oiLong_ok_iff
      readMarket Market.get_rawBasisLong_ok_iff
      readMarket Market.get_oiShort_ok_iff
      readMarket Market.get_rawBasisShort_ok_iff
      peel run into dK, _, hMul
      obtain ⟨_, _, hD, rfl⟩ := (checkedMul64_ok_iff _ _ _ _ _).mp hMul
      peel run into gain, _, hGain
      obtain ⟨hg, gs⟩ := winnerStep (sp.mono (by decide)) hGain
      peel run into _, _, hAdd
      obtain ⟨ha, _, _, hbound, _⟩ := Market.read_after_add_kLong _ _ _ _ _ hp hAdd
      have asp := ((addU64AtErr_ok_iff _ _ _ _ _ _ _).mp hAdd).2.2.2
      rw [← bindIte] at run
      peel run into loss, _, hLoss
      obtain ⟨hl, ls⟩ := loserStep (by rw [asp]; exact gs.1.room_after sp) hLoss
      peel run into _, _, hSub
      obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp run
      obtain ⟨hb, _, _, hle, _⟩ := Market.read_after_sub_kShort _ _ _ _ _ _ hp hSub
      rw [read_after_math hp ls, ha, read_after_math hp gs] at hb hle
      rw [read_after_math hp gs] at hbound
      exact ⟨gain, loss, hb, hD ▸ hg, hD ▸ hl, hbound, hle⟩

/-- Each price or funding payment in Op 4 preserves solvency against the framed legs. -/
theorem op4_oracle_update_preserves_pnlSolvent {p : Ptr} {s t : SvmState}
    {winLong : Bool} {delta : UInt64} {legs : List Leg}
    (hp : SpanValid p Market.size) (sp : StackRoom s 16)
    (run : coreSidePay p winLong delta s = .ok () t)
    (h : MarketPnlSolvent (Market.read s p) legs) :
    MarketPnlSolvent (Market.read t p) legs := by
  rcases sidePay_readback hp sp run with rfl | ⟨gain, loss, heq, hg, hl, hHi, hLo⟩
  · exact h
  rw [heq]
  apply moveK_preserves h hHi hLo
  cases winLong <;> simp only [Bool.false_eq_true, ↓reduceIte] at hg hl ⊢
  · rw [hg, hl, ← h.balanced]
    exact oracle_rounding _ _ _ _ (h.balanced ▸ h.short_le_raw) h.long_le_raw
  · rw [hg, hl, h.balanced]
    exact oracle_rounding _ _ _ _ (h.balanced ▸ h.long_le_raw) h.short_le_raw


/-- Op 4's accounting suffix includes both payments and the final typed stores.
A zero delta represents a skipped payment. -/
theorem oracle_price_and_funding_preserve_pnlSolvent {p : Ptr} {s a b c t : SvmState}
    {priceLong fundingLong : Bool} {priceDelta fundingDelta price slot : UInt64} {legs : List Leg}
    (hp : SpanValid p Market.size) (sp : StackRoom s 16) (sa : StackRoom a 16)
    (pricePay : coreSidePay p priceLong priceDelta s = .ok () a)
    (fundingPay : coreSidePay p fundingLong fundingDelta a = .ok () b)
    (setPrice : Market.set_markPrice p price b = .ok () c)
    (setSlot : Market.set_lastOracleSlot p slot c = .ok () t)
    (h : MarketPnlSolvent (Market.read s p) legs) : MarketPnlSolvent (Market.read t p) legs := by
  have hf := op4_oracle_update_preserves_pnlSolvent hp sa fundingPay
    (op4_oracle_update_preserves_pnlSolvent hp sp pricePay h)
  rw [(Market.read_after_set_lastOracleSlot _ _ _ _ hp setSlot).1,
    (Market.read_after_set_markPrice _ _ _ _ hp setPrice).1]
  exact ⟨hf.balanced, hf.long_le_raw, hf.short_le_raw, hf.long_raw, hf.short_raw,
    hf.long_adl, hf.short_adl, hf.solvent⟩

def poolNet (m : Market) : Int :=
  (m.realizedPool.toNat : Int) - m.totalPosPnl.toNat - m.insFronted.toNat

private theorem solvent_iff (m : Market) (legs : List Leg) :
    (m.realizedPool.toNat : Int) * D_PNL + unrealLong m legs + unrealShort m legs ≥
        ((m.totalPosPnl.toNat : Int) + m.insFronted.toNat) * D_PNL ↔
      0 ≤ poolNet m * D_PNL + (unrealLong m legs + unrealShort m legs) := by
  unfold poolNet
  simp only [Int.sub_mul, Int.add_mul]
  omega

private theorem unreal_append (side : UInt8) (k : Nat) (xs ys : List Leg) :
    sideUnreal side k (xs ++ ys) = sideUnreal side k xs + sideUnreal side k ys := by
  simp [sideUnreal, List.sum_append]

private theorem sideRaw_append (side : UInt8) (xs ys : List Leg) :
    sideRaw side (xs ++ ys) = sideRaw side xs + sideRaw side ys := by
  simp [sideRaw, PureChainInvariants.sumBy, List.sum_append]

private theorem replace_solvent {m m' : Market} {xs ys old new : List Leg}
    (h : MarketPnlSolvent m (xs ++ old ++ ys))
    (hkL : m'.kLong = m.kLong) (hkS : m'.kShort = m.kShort)
    (delta : (poolNet m' - poolNet m) * D_PNL +
      (unrealLong m' new + unrealShort m' new) ≥ unrealLong m old + unrealShort m old) :
    0 ≤ poolNet m' * D_PNL +
      (unrealLong m' (xs ++ new ++ ys) + unrealShort m' (xs ++ new ++ ys)) := by
  have hpre := (solvent_iff _ _).mp h.solvent
  simp only [unrealLong, unrealShort, hkL, hkS, unreal_append, Int.sub_mul] at hpre delta ⊢
  omega

private theorem settled_unreal {m : Market} {ls : List Leg}
    (hs : ∀ l ∈ ls, l.entryK.toNat = TypedChainComposition.kSideOf m l.side) :
    unrealLong m ls = 0 ∧ unrealShort m ls = 0 := by
  constructor
  · apply sideUnreal_settled
    intro l hm he
    simpa [TypedChainComposition.kSideOf, he] using hs l hm
  · apply sideUnreal_settled
    intro l hm he
    have hn : (SIDE_SHORT == SIDE_LONG) = false := rfl
    simpa [TypedChainComposition.kSideOf, he, hn] using hs l hm

/-- Discharge the product bound for an active leg from the chain keeper invariant. -/
theorem settle_noSatLoss {w : TypedWorld} {db : AccountDb} {mk pk : Pubkey}
    {m p : ChainAcct} {j : Nat}
    (noSat : TypedNoSatLoss w db)
    (hm : db.accts mk = some m) (ml : IsMktAcct w.progId m) (md : (mktOf m).dex = w.dexKey)
    (ma : (mktOf m).status = STATUS_ACTIVE)
    (hp : db.accts pk = some p) (pl : IsPflAcct w.progId p) (pd : (pflOf p).dex = w.dexKey)
    (hj : j < MAX_LEGS.toNat) (ha : (legOf p j).active ≠ 0) (hk : (legOf p j).market = mk)
    (hs : (legOf p j).side ≠ SIDE_FLAT) (hr : 0 < (legOf p j).rawBasis.toNat)
    (hl : TypedChainComposition.kSideOf (mktOf m) (legOf p j).side < (legOf p j).entryK.toNat) :
    (legOf p j).rawBasis.toNat *
        ((legOf p j).entryK.toNat - TypedChainComposition.kSideOf (mktOf m) (legOf p j).side) ≤
      (UInt64.size - 1) * D_PNL :=
  noSat mk m hm ml md ma pk p j hp pl pd hj ha hk hs hr hl

/-- The saturated loss call covers the exact loss under the keeper bound. -/
theorem settle_loss_covers_exact {raw diff loss : UInt64} {s t : SvmState}
    (sp : StackRoom s 8)
    (noSat : raw.toNat * diff.toNat ≤ (UInt64.size - 1) * D_PNL)
    (run : mulDiv64CeilSat raw diff (POS_SCALE * K_SCALE) s = .ok loss t) :
    raw.toNat * diff.toNat ≤ loss.toNat * D_PNL := by
  have hd : 0 < D_PNL := by decide
  obtain ⟨hv, _⟩ := mulDiv64CeilSat_spec (by decide) sp run
  change loss.toNat = min (2 ^ 64 - 1)
    ((raw.toNat * diff.toNat + D_PNL - 1) / D_PNL) at hv
  have hc := TypedAdlSafety.ceilDivN_le_of_le_mul hd noSat
  change (raw.toNat * diff.toNat + D_PNL - 1) / D_PNL ≤ 2 ^ 64 - 1 at hc
  rw [hv, Nat.min_eq_right hc]
  exact TypedAdlSafety.le_ceilDivN_mul hd

/-- The saturated gain call credits at most the exact gain. -/
theorem settle_gain_le_exact {raw diff gain : UInt64} {s t : SvmState}
    (sp : StackRoom s 8)
    (run : mulDiv64Sat raw diff (POS_SCALE * K_SCALE) s = .ok gain t) :
    gain.toNat * D_PNL ≤ raw.toNat * diff.toNat := by
  obtain ⟨hv, _⟩ := mulDiv64Sat_spec (by decide) sp run
  change gain.toNat = min (2 ^ 64 - 1) (raw.toNat * diff.toNat / D_PNL) at hv
  rw [hv]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right ..)) (Nat.div_mul_le_self ..)

structure PositionFieldsUnchanged (m m' : Market) : Prop where
  oiLong : m'.oiLong = m.oiLong
  oiShort : m'.oiShort = m.oiShort
  rawLong : m'.rawBasisLong = m.rawBasisLong
  rawShort : m'.rawBasisShort = m.rawBasisShort
  adlLong : m'.adlLong = m.adlLong
  adlShort : m'.adlShort = m.adlShort
  kLong : m'.kLong = m.kLong
  kShort : m'.kShort = m.kShort

/-- Accounting preservation for a settled row given the postings and loss coverage.
Paid amounts include burned claims, capital debits, and any collected buffer charge. -/
theorem kernel_settle_preserves_pnlSolvent {m m' : Market} {xs ys : List Leg} {l l' : Leg}
    (h : MarketPnlSolvent m (xs ++ [l] ++ ys)) (fields : PositionFieldsUnchanged m m')
    (side : l'.side = l.side) (raw : l'.rawBasis = l.rawBasis)
    (entry : l'.entryK.toNat = TypedChainComposition.kSideOf m' l'.side) {credited paid : Nat}
    (posting : poolNet m' - poolNet m = (paid : Int) - credited)
    (coverage : ((paid : Int) - credited) * D_PNL ≥ unrealLong m [l] + unrealShort m [l]) :
    MarketPnlSolvent m' (xs ++ [l'] ++ ys) := by
  have settled := settled_unreal (m := m') (ls := [l']) (by simpa using entry)
  have sameRaw (s : UInt8) : sideRaw s [l'] = sideRaw s [l] := by
    simp only [sideRaw, PureChainInvariants.sumBy, List.filter_cons, List.filter_nil, side]
    split <;> simp [raw]
  refine ⟨by simpa [fields.oiLong, fields.oiShort] using h.balanced,
    by simpa [fields.oiLong, fields.rawLong] using h.long_le_raw,
    by simpa [fields.oiShort, fields.rawShort] using h.short_le_raw,
    ?_, ?_, by simpa [fields.rawLong, fields.adlLong, fields.oiLong] using h.long_adl,
    by simpa [fields.rawShort, fields.adlShort, fields.oiShort] using h.short_adl,
    (solvent_iff _ _).mpr ?_⟩
  · simpa only [fields.rawLong, sideRaw_append, sameRaw] using h.long_raw
  · simpa only [fields.rawShort, sideRaw_append, sameRaw] using h.short_raw
  · apply replace_solvent h fields.kLong fields.kShort
    simpa [posting, settled.1, settled.2] using coverage

/-- Deriving ADL preserves the raw-weighted ADL bound. -/
theorem deriveAdl_respects_raw {oi raw adl : UInt64} {s t : SvmState}
    (sp : StackRoom s 8) (hoi : oi.toNat ≤ raw.toNat)
    (run : deriveAdlU64 oi raw s = .ok adl t) :
    raw.toNat * adl.toNat ≤ oi.toNat * ADL_ONE.toNat := by
  rw [(deriveAdlU64_spec sp run).1]
  split
  · rename_i h
    rcases h with rfl | he
    · simp
    · have eq := Nat.le_antisymm hoi (UInt64.le_iff_toNat_le.mp he)
      simp [eq, c_adl_one]
  · rw [Nat.mul_comm raw.toNat, Nat.mul_comm oi.toNat, c_adl_one]
    exact Nat.div_mul_le_self _ _

/-- Opening's raw mint covers the effective quantity, including after ADL. -/
theorem trade_open_raw_covers_qty {qty oi raw add : UInt64} {s t : SvmState}
    (sp : StackRoom s 8) (run : postAdlRawAddU64 qty oi raw s = .ok add t) :
    qty.toNat ≤ add.toNat := by
  rw [(postAdlRawAddU64_spec sp run).1]
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · exact Nat.le_max_left _ _

/-- Open, reduce and transfer edit legs at the current K. The typed post-state
records supply the common OI, exact leg totals and the ADL bounds. Transfers
can reuse the bounds from their unchanged market position fields. -/
theorem kernel_trade_preserves_pnlSolvent {m m' : Market} {xs ys old new : List Leg}
    (h : MarketPnlSolvent m (xs ++ old ++ ys))
    (hkL : m'.kLong = m.kLong) (hkS : m'.kShort = m.kShort)
    (sameNet : poolNet m' = poolNet m)
    (oldSettled : ∀ l ∈ old, l.entryK.toNat = TypedChainComposition.kSideOf m l.side)
    (newSettled : ∀ l ∈ new, l.entryK.toNat = TypedChainComposition.kSideOf m' l.side)
    (balance : m'.oiLong = m'.oiShort)
    (rawL : m'.rawBasisLong.toNat = sideRaw SIDE_LONG (xs ++ new ++ ys))
    (rawS : m'.rawBasisShort.toNat = sideRaw SIDE_SHORT (xs ++ new ++ ys))
    (oiL : m'.oiLong.toNat ≤ m'.rawBasisLong.toNat)
    (oiS : m'.oiShort.toNat ≤ m'.rawBasisShort.toNat)
    (adlL : m'.rawBasisLong.toNat * m'.adlLong.toNat ≤ m'.oiLong.toNat * ADL_ONE.toNat)
    (adlS : m'.rawBasisShort.toNat * m'.adlShort.toNat ≤ m'.oiShort.toNat * ADL_ONE.toNat) :
    MarketPnlSolvent m' (xs ++ new ++ ys) := by
  obtain ⟨ol, os⟩ := settled_unreal oldSettled
  obtain ⟨nl, ns⟩ := settled_unreal newSettled
  refine ⟨balance, oiL, oiS, rawL, rawS, adlL, adlS, (solvent_iff _ _).mpr ?_⟩
  apply replace_solvent h hkL hkS
  simp [sameNet, ol, os, nl, ns]

/-- The paired active liquidation branch snaps both sides to zero OI when either
post-reduction side falls below the ADL floor. -/
theorem liquidation_dust_snap (remaining rawL rawS adlL adlS : UInt64) :
    let belowFloor := (rawL > 0 && adlL < ADL_MIN) || (rawS > 0 && adlS < ADL_MIN)
    let oi := if remaining > 0 && belowFloor then 0 else remaining
    oi = 0 ∨ (rawL > 0 → ADL_MIN ≤ adlL) ∧ (rawS > 0 → ADL_MIN ≤ adlS) := by
  dsimp only
  split
  · exact Or.inl rfl
  · rename_i h
    by_cases hpos : remaining > 0
    · right
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hpos, true_and,
        not_or, not_and, UInt64.not_lt] at h
      exact h
    · exact Or.inl (u64_eq_zero_of_not_pos hpos)

/-- An active liquidation or clear removes a settled row. The common OI
hypothesis includes a dead-side clear and the bilateral dust snap. -/
theorem kernel_liq_and_clear_preserves_pnlSolvent {m m' : Market} {xs ys : List Leg} {l : Leg}
    (h : MarketPnlSolvent m (xs ++ [l] ++ ys))
    (hkL : m'.kLong = m.kLong) (hkS : m'.kShort = m.kShort)
    (sameNet : poolNet m' = poolNet m) (settled : l.entryK.toNat = TypedChainComposition.kSideOf m l.side)
    (balance : m'.oiLong = m'.oiShort)
    (rawL : m'.rawBasisLong.toNat = sideRaw SIDE_LONG (xs ++ ys))
    (rawS : m'.rawBasisShort.toNat = sideRaw SIDE_SHORT (xs ++ ys))
    (oiL : m'.oiLong.toNat ≤ m'.rawBasisLong.toNat)
    (oiS : m'.oiShort.toNat ≤ m'.rawBasisShort.toNat)
    {sL tL sS tS : SvmState} (spL : StackRoom sL 8) (spS : StackRoom sS 8)
    (adlL : deriveAdlU64 m'.oiLong m'.rawBasisLong sL = .ok m'.adlLong tL)
    (adlS : deriveAdlU64 m'.oiShort m'.rawBasisShort sS = .ok m'.adlShort tS) :
    MarketPnlSolvent m' (xs ++ ys) := by
  simpa using kernel_trade_preserves_pnlSolvent (new := []) h hkL hkS sameNet
    (by simpa using settled) (by simp) balance (by simpa using rawL) (by simpa using rawS)
    oiL oiS (deriveAdl_respects_raw spL oiL adlL) (deriveAdl_respects_raw spS oiS adlS)


/-! These executions use typed setters to build the input. The short leg has one
unit of unrealized loss and no capital, margin, or buffer to pay it. The long
leg carries a one-unit claim. -/

private def witnessDex : Ptr := ACC_MEM_LO
private def witnessMarket : Ptr := witnessDex + 1024
private def witnessShort : Ptr := witnessMarket + 1024
private def witnessLong : Ptr := witnessShort + 1024

private def witnessInit (status : UInt8) : SolanaM Unit := do
  Market.set_status witnessMarket status
  Market.set_oiLong witnessMarket POS_SCALE
  Market.set_oiShort witnessMarket POS_SCALE
  Market.set_rawBasisLong witnessMarket POS_SCALE
  Market.set_rawBasisShort witnessMarket POS_SCALE
  Market.set_adlLong witnessMarket ADL_ONE
  Market.set_adlShort witnessMarket ADL_ONE
  Market.set_totalPosPnl witnessMarket 1
  let short := legPtrAt witnessShort 0
  Leg.set_active short 1
  Leg.set_side short SIDE_SHORT
  Leg.set_rawBasis short POS_SCALE
  Leg.set_entryK short K_SCALE
  let long := legPtrAt witnessLong 0
  Leg.set_active long 1
  Leg.set_side long SIDE_LONG
  Leg.set_rawBasis long POS_SCALE
  Leg.set_posPnl long 1

private def witnessState (status : UInt8) : SvmState :=
  match witnessInit status { mem := fun _ => 0 } with
  | .ok _ s | .err _ s => s

private def witnessPre : SvmState := witnessState STATUS_ACTIVE

private def witnessLegs (s : SvmState) : List Leg :=
  [Leg.read s (legPtrAt witnessLong 0), Leg.read s (legPtrAt witnessShort 0)]

private theorem witness_solvent : MarketPnlSolvent (Market.read witnessPre witnessMarket)
    (witnessLegs witnessPre) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private def witnessSettle :=
  settleAndRefreshLeg witnessDex witnessMarket witnessShort 0 1 true witnessPre

set_option maxRecDepth 4096 in
private theorem witness_settle_readback :
    match witnessSettle with
    | .ok sf t =>
      let m := Market.read t witnessMarket
      sf = 1 ∧ m.status = STATUS_WINDDOWN ∧
        ¬ ((m.realizedPool.toNat : Int) * D_PNL + unrealLong m (witnessLegs t) +
          unrealShort m (witnessLegs t) ≥ ((m.totalPosPnl.toNat : Int) + m.insFronted.toNat) * D_PNL)
    | .err _ _ => False := by
  change 1 = (1 : UInt64) ∧ STATUS_WINDDOWN = STATUS_WINDDOWN ∧
    ¬ ((0 : Int) * D_PNL + 0 + 0 ≥ (1 + 0) * D_PNL)
  decide

set_option maxRecDepth 4096 in
/-- A successful bankrupt settlement can consume unrealized loss backing and
enter wind-down, even though the loss amount fits without saturation. -/
theorem uncovered_settlement_counterexample :
    ∃ d m p s t long : UInt64, ∃ pre post : SvmState,
      MarketPnlSolvent (Market.read pre m)
        [Leg.read pre (legPtrAt long 0), Leg.read pre (legPtrAt p 0)] ∧
      settleAndRefreshLeg d m p s t true pre = .ok 1 post ∧
      (Market.read post m).status = STATUS_WINDDOWN ∧
      (Leg.read pre (legPtrAt p 0)).rawBasis.toNat *
          ((Leg.read pre (legPtrAt p 0)).entryK.toNat - (Market.read pre m).kShort.toNat) ≤
        (UInt64.size - 1) * D_PNL ∧
      ¬ MarketPnlSolvent (Market.read post m)
        [Leg.read post (legPtrAt long 0), Leg.read post (legPtrAt p 0)] := by
  generalize hrun : witnessSettle = result
  have observed := witness_settle_readback
  rw [hrun] at observed
  cases result with
  | err e t => exact False.elim observed
  | ok sf t =>
    obtain ⟨rfl, status, violated⟩ := observed
    exact ⟨witnessDex, witnessMarket, witnessShort, 0, 1, witnessLong, witnessPre, t,
      witness_solvent, hrun, status, by decide, fun h => violated h.solvent⟩

private def witnessClose :=
  closeSingleLegSide witnessMarket Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff
    POS_SCALE true (witnessState STATUS_WINDDOWN)

private theorem witness_close_readback :
    match witnessClose with
    | .ok _ t => (Market.read t witnessMarket).oiLong ≠ (Market.read t witnessMarket).oiShort
    | .err _ _ => False := by
  change (0 : UInt64) ≠ POS_SCALE
  decide

/-- A wind-down close can break OI equality through Core's single-side close. -/
theorem winddown_close_counterexample :
    ∃ m : Ptr, ∃ s t : SvmState, ∃ ls : List Leg,
      MarketPnlSolvent (Market.read s m) ls ∧ (Market.read s m).status = STATUS_WINDDOWN ∧
      closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff POS_SCALE
        true s = .ok () t ∧
      (Market.read t m).oiLong ≠ (Market.read t m).oiShort := by
  have observed := witness_close_readback
  cases hrun : witnessClose with
  | err e t => simp [hrun] at observed
  | ok u t =>
    cases u
    rw [hrun] at observed
    let pre := witnessState STATUS_WINDDOWN
    have h : MarketPnlSolvent (Market.read pre witnessMarket) (witnessLegs pre) :=
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    exact ⟨witnessMarket, pre, t, witnessLegs pre, h, by decide, hrun, observed⟩


/-- Repaying fronted insurance or crediting the realized pool has the same
effect on the market's net settled position. -/
theorem loser_payment_poolNet {d m p lp : Ptr} {s t : SvmState} {pay : UInt64}
    (f : Frame d m p lp) (run : creditMarketFromLoser d m pay s = .ok () t) :
    poolNet (Market.read t m) = poolNet (Market.read s m) + pay.toNat := by
  obtain ⟨_, mt, ctx, _, he, _, _⟩ :=
    creditMarketFromLoser_spec f pay s t rfl rfl rfl rfl run
  have bound := (creditMarketFromLoser_bounds f pay s t rfl rfl rfl rfl run).1
  let pre := Market.read s m
  let repay := minU pay pre.insFronted
  have minEq : repay.toNat = min pay.toNat pre.insFronted.toNat := minU_toNat _ _
  have hpay : repay.toNat ≤ pay.toNat := by omega
  have hfront : repay.toNat ≤ pre.insFronted.toNat := by omega
  change mt = { pre with
    insFronted := pre.insFronted - repay
    insurance := pre.insurance + repay
    cumRepaid := pre.cumRepaid + repay
    realizedPool := pre.realizedPool + (pay - repay) } at he
  have hrem := u64_sub_toNat hpay
  have hadd : pre.realizedPool.toNat + (pay - repay).toNat < 2 ^ 64 := by
    rw [hrem]
    exact bound
  rw [ctx.rm, he]
  change ((pre.realizedPool + (pay - repay)).toNat : Int) - pre.totalPosPnl.toNat -
      (pre.insFronted - repay).toNat = poolNet pre + pay.toNat
  rw [u64_add_toNat hadd, hrem, u64_sub_toNat hfront]
  unfold poolNet
  omega

/-- The winner's realization preserves net settled PnL. The headroom premise
is sufficient for the fronted amount, which is at most the realized claim. -/
theorem winner_realization_poolNet {d m p lp : Ptr} {s t : SvmState} {pos ret : UInt64}
    (f : Frame d m p lp) (sp : StackRoom s 8)
    (room : (Market.read s m).insFronted.toNat + pos.toNat < 2 ^ 64)
    (run : realizeWinnerPnl d m p pos s = .ok ret t) :
    poolNet (Market.read t m) = poolNet (Market.read s m) := by
  rcases realizeWinnerPnl_spec f pos ret s t rfl rfl rfl rfl sp run with
    ⟨_, ctx⟩ | ⟨_, hpos, _, mt, _, ctx, _, _, _, _, paid⟩
  · rw [ctx.rm]
  rw [ctx.rm]
  let pre := Market.read s m
  change pos.toNat ≤ pre.totalPosPnl.toNat at hpos
  change pre.insFronted.toNat + pos.toNat < 2 ^ 64 at room
  rcases paid with ⟨hpool, _, he, _⟩ | ⟨_, he, _⟩
  · change pre.totalPosPnl.toNat ≤ pre.realizedPool.toNat at hpool
    have hR : pos.toNat ≤ pre.realizedPool.toNat := by omega
    rw [he]
    change ((pre.realizedPool - pos).toNat : Int) - (pre.totalPosPnl - pos).toNat -
      pre.insFronted.toNat = poolNet pre
    rw [u64_sub_toNat hR, u64_sub_toNat hpos]
    unfold poolNet
    omega
  · let fromPool := minU pos pre.realizedPool
    have minEq : fromPool.toNat = min pos.toNat pre.realizedPool.toNat := minU_toNat _ _
    have hR : fromPool.toNat ≤ pre.realizedPool.toNat := by omega
    have hP : fromPool.toNat ≤ pos.toNat := by omega
    have hrest := u64_sub_toNat hP
    have hF : pre.insFronted.toNat + (pos - fromPool).toNat < 2 ^ 64 := by
      rw [hrest]
      omega
    rw [he]
    change ((pre.realizedPool - fromPool).toNat : Int) - (pre.totalPosPnl - pos).toNat -
      (pre.insFronted + (pos - fromPool)).toNat = poolNet pre
    rw [u64_sub_toNat hR, u64_sub_toNat hpos, u64_add_toNat hF, hrest]
    unfold poolNet
    omega

/-- Package the covered settlement result with the verified kernel frame.
The posting and coverage premises describe the net paid and credited amounts
for the selected row. -/
theorem settleAndRefreshLeg_preserves_of_covered_posting {d m p : Ptr} {idx slot rr : UInt64}
    {s t : SvmState} {ab : Bool} {xs ys : List Leg} {paid credited : Nat}
    (pf : PFrame d m p) (hi : idx.toNat < 8) (sp : StackRoom s (40 + 8 + 8))
    (sf : ∀ pp ls sa sb x, settleFirewallLoss d m p (legPtrAt p idx) pp ls ab sa = .ok x sb →
      sb.stackSp = sa.stackSp)
    (rwinner : ∀ pp sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp sa = .ok x sb → StackStep sa sb 8)
    (run : settleAndRefreshLeg d m p idx slot ab s = .ok rr t)
    (h : MarketPnlSolvent (Market.read s m) (xs ++ [Leg.read s (legPtrAt p idx)] ++ ys))
    (fields : PositionFieldsUnchanged (Market.read s m) (Market.read t m))
    (side : (Leg.read t (legPtrAt p idx)).side = (Leg.read s (legPtrAt p idx)).side)
    (raw : (Leg.read t (legPtrAt p idx)).rawBasis = (Leg.read s (legPtrAt p idx)).rawBasis)
    (entry : (Leg.read t (legPtrAt p idx)).entryK.toNat =
      TypedChainComposition.kSideOf (Market.read t m) (Leg.read t (legPtrAt p idx)).side)
    (posting : poolNet (Market.read t m) - poolNet (Market.read s m) = (paid : Int) - credited)
    (coverage : ((paid : Int) - credited) * D_PNL ≥
      unrealLong (Market.read s m) [Leg.read s (legPtrAt p idx)] +
      unrealShort (Market.read s m) [Leg.read s (legPtrAt p idx)]) :
    MarketPnlSolvent (Market.read t m) (xs ++ [Leg.read t (legPtrAt p idx)] ++ ys) ∧
    bucketSum (Dex.read t d) = bucketSum (Dex.read s d) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ idx → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  obtain ⟨⟨_, _, _, _, _, _, ctx, buckets, _⟩, _, other⟩ :=
    settleAndRefreshLeg_spec pf hi slot ab s t rr rfl rfl rfl rfl sp sf rwinner run
  exact ⟨kernel_settle_preserves_pnlSolvent h fields side raw entry posting coverage,
    ctx.rd ▸ buckets, other⟩


/-- Core's active single-side clear changes the selected raw total and ADL only.
The generated field names select the typed side in the Core API. -/
theorem active_closeLong_readback {p rawClose : UInt64} {s t : SvmState}
    (hp : SpanValid p Market.size) (sp : StackRoom s 8)
    (run : closeSingleLegSide p Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff
      rawClose false s = .ok () t) :
    let m := Market.read s p
    m.oiLong = 0 ∧ rawClose.toNat ≤ m.rawBasisLong.toNat ∧
    ∃ adl, Market.read t p = { m with rawBasisLong := m.rawBasisLong - rawClose, adlLong := adl } ∧
      (m.rawBasisLong - rawClose).toNat * adl.toNat = 0 := by
  unfold closeSingleLegSide at run
  readMarket Market.get_oiLong_ok_iff
  readMarket Market.get_rawBasisLong_ok_iff
  simp only [Bool.not_false, ↓reduceIte] at run
  peel run into _, _, requireZero
  obtain ⟨hz, rfl⟩ := (require_ok_iff _ _ _ _ _).mp requireZero
  have hoi := beq_iff_eq.mp hz
  peel run into raw, _, sub
  obtain ⟨hle, rfl, _, rfl⟩ := (checkedSub64_ok_iff _ _ _ _ _ _).mp sub
  peel run into _, middle, setRaw
  obtain ⟨hraw, _⟩ := Market.read_after_set_rawBasisLong _ _ _ _ hp setRaw
  have hsp : StackRoom middle 8 := by
    unfold StackRoom at sp ⊢
    rw [storeU64_sp setRaw]
    exact sp
  peel run into adl, _, derive
  have step := (deriveAdlU64_spec hsp derive).2.2
  obtain ⟨hAdl, _⟩ := Market.read_after_set_adlLong _ _ _ _ hp run
  have hbound := deriveAdl_respects_raw hsp (by rw [hoi]; exact Nat.zero_le _) derive
  refine ⟨hoi, hle, adl, ?_, ?_⟩
  · rw [hAdl, read_after_math hp step, hraw]
  · rw [hoi] at hbound
    exact Nat.eq_zero_of_le_zero hbound


/-- A successful Core bilateral reduction checks both post-reduction bounds and
executes both derived ADL calls before committing the reduced positions. -/
theorem bilateralReduceCore_checked_sides {m p q : Ptr} {i j qty redL redS slot : UInt64}
    {s t : SvmState} {requirePosRemEff : Bool} (sp : StackRoom s 16)
    (run : bilateralReduceCore m p q i j qty redL redS slot requirePosRemEff s = .ok () t) :
    let pre := Market.read s m
    let oiL := pre.oiLong - qty
    let oiS := pre.oiShort - qty
    let rawL := pre.rawBasisLong - redL
    let rawS := pre.rawBasisShort - redS
    (pre.oiLong = pre.oiShort → oiL = oiS) ∧
    oiL.toNat ≤ rawL.toNat ∧ oiS.toNat ≤ rawS.toNat ∧
    ∃ (a b : UInt64) (sa sb : SvmState),
      deriveAdlU64 oiL rawL s = .ok a sa ∧ deriveAdlU64 oiS rawS sa = .ok b sb ∧
      rawL.toNat * a.toNat ≤ oiL.toNat * ADL_ONE.toNat ∧
      rawS.toNat * b.toNat ≤ oiS.toNat * ADL_ONE.toNat := by
  unfold bilateralReduceCore at run
  readMarket Market.get_oiLong_ok_iff
  readMarket Market.get_oiShort_ok_iff
  readMarket Market.get_rawBasisLong_ok_iff
  readMarket Market.get_rawBasisShort_ok_iff
  peel run into _, _, ensureInput
  obtain ⟨_, rfl⟩ := (require_ok_iff _ _ _ _ _).mp ensureInput
  readMarket Leg.get_rawBasis_ok_iff
  readMarket Leg.get_rawBasis_ok_iff
  peel run into _, _, ensureLegs
  obtain ⟨_, rfl⟩ := (require_ok_iff _ _ _ _ _).mp ensureLegs
  dsimp only at run
  peel run into _, _, ensureBounds
  obtain ⟨bounds, rfl⟩ := (require_ok_iff _ _ _ _ _).mp ensureBounds
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le] at bounds
  peel run into a, sa, deriveL
  peel run into b, sb, deriveS
  have spL := sp.mono (by decide : 8 ≤ 16)
  have spS := (deriveAdlU64_spec spL deriveL).2.2.1.room_after sp
  exact ⟨fun he => congrArg (· - qty) he, bounds.1, bounds.2, a, b, sa, sb, deriveL, deriveS,
    deriveAdl_respects_raw spL bounds.1 deriveL, deriveAdl_respects_raw spS bounds.2 deriveS⟩

/-- The bounty bounds for a live active market in the typed account database. -/
theorem typed_chain_bounty_not_claimable_maxFront5000
    {prog dex key : Pubkey} {db : AccountDb} {keys : List Pubkey} {a : ChainAcct}
    {I0 SN S0 : Nat} (h : TypedMktPnlSolventInv prog dex db key keys)
    (ha : db.accts key = some a) (live : IsMktAcct prog a) (sameDex : (mktOf a).dex = dex)
    (active : (mktOf a).status = STATUS_ACTIVE) :
    let m := mktOf a
    let legs := marketLegs prog dex key db keys
    MktGlobalInv m → m.maxFrontBps.toNat ≤ 5000 →
    I0 * SN ≤ (m.insurance.toNat + m.insFronted.toNat) * S0 →
    m.insFronted.toNat * 10000 ≤ (m.insurance.toNat + m.insFronted.toNat) * m.maxFrontBps.toNat →
    I0 * SN ≤ 2 * m.insurance.toNat * S0 ∧
      (0 < m.insFronted.toNat → m.realizedPool = 0 ∧
        ((m.totalPosPnl.toNat : Int) + m.insFronted.toNat) * D_PNL ≤
          unrealLong m legs + unrealShort m legs) ∧
      ((∀ l ∈ legs, l.side = SIDE_LONG → l.entryK = m.kLong) →
       (∀ l ∈ legs, l.side = SIDE_SHORT → l.entryK = m.kShort) →
        m.insFronted = 0 ∧ m.totalPosPnl.toNat ≤ m.realizedPool.toNat) :=
  typed_bounty_not_claimable_maxFront5000 (h.2.2 a ha live sameDex active)

/-- At equal side ratios the oracle's per-raw rounding gap is at most one K unit. -/
theorem oracle_rounding_gap (oi raw deltaK : Nat) (hraw : 0 < raw) (hoi : oi ≤ raw) :
    winnerGainKNat oi raw deltaK ≤ loserLossKNat oi raw deltaK ∧
      loserLossKNat oi raw deltaK ≤ winnerGainKNat oi raw deltaK + 1 :=
  TypedAdlSafety.gain_le_loss_le_gain_add_one oi raw deltaK hraw hoi

end Percolator.Verify.TypedPnlSolvent
