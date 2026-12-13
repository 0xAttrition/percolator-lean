import Percolator.Verify.TypedWindDownDrainStepPnl
import Percolator.Verify.TypedWindDownZeroPnlResolve

/-!
# Post-Drain Claimant Extraction & `ClaimReady` Derivation (Issue #135 Follow-Up)

Inductively lifts per-step `deadPostAdl_claimant` / `nonLosing_anyOi_claimant` readbacks across
any `FullDrainTrace`, proving:
1. `ResolveHeadroom` is preserved to the drained state (yielding `ZeroPnlResolveOk` when
   `totalPosPnl = 0`).
2. When `totalPosPnl ≠ 0`, `ClaimReady` holds constructively for `claimTemplates c₁ es` —
   every drained leg (including zero-OI dead post-ADL legs with `posPnl + winGain > 0`) has a
   valid `COk` claimant account summing to `(mktOf m₁).totalPosPnl`.
-/

namespace Percolator.Verify.TypedWindDownDrainClaimants

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify Percolator Percolator.Core.Kernels.Specs
open TypedChainComposition TypedChainSums
open TypedWindDownAndLiveness TypedWindDownTrace TypedOutageExit TypedWindDownComplete TypedWindDownMulti
open TypedGeneralLiveness TypedWindDownLosingLeg TypedWindDownLosingComplete TypedWindDownClearClaim
open TypedOiLeRawBase TypedWindDownZeroOiMath TypedWindDownZeroOiDrain TypedWindDownPlan
open TypedWindDownReachableAux TypedWindDownBookBase TypedWindDownBookStep TypedWindDownBookEntry
open TypedWindDownDrainPnlMath TypedWindDownDrainStepPnl TypedWindDownZeroPnlSweep

/-- Post-drain claimant templates: open-book legs holding positive `posPnl` after drain. -/
def claimTemplates (c : AccountDb) (es : List OpenEntry) : List Jb :=
  (es.map OpenEntry.j).filter fun j => decide (0 < (rebuild c j).leg.posPnl.toNat)

/-- Advances `ReachableWindDownBook` across a single `FullStep` on the head entry `e`. -/
theorem book_step {w : TypedWorld} {mk : Pubkey} {c c₂ : AccountDb} {d m d₂ m₂ : ChainAcct}
    {e : OpenEntry} {es : List OpenEntry}
    (pre : FullPre (worldPr w) w.dexKey mk c d m e.toStep)
    (step : FullStep (worldPr w) w.dexKey mk c d m e.toStep c₂ d₂ m₂)
    (book : ReachableWindDownBook w mk c d m (e :: es)) :
    ReachableWindDownBook w mk c₂ d₂ m₂ es ∧ StepEffects w.dexKey mk c c₂ d m d₂ m₂ e := by
  have hRaw : e.j.leg.rawBasis.toNat ≤
      (if e.j.leg.side = SIDE_LONG then (mktOf m).rawBasisLong else (mktOf m).rawBasisShort).toNat := by
    by_cases hs : e.j.leg.side = SIDE_LONG
    · simp only [hs, ↓reduceIte]
      rw [book.rawL]
      simp only [sumLong, List.map_cons, List.sum_cons, hs, ↓reduceIte]
      exact Nat.le_add_right ..
    · simp only [hs, ↓reduceIte]
      rw [book.rawS]
      simp only [sumShort, List.map_cons, List.sum_cons, hs, ↓reduceIte]
      exact Nat.le_add_right ..
  have hLegs : 0 < (mktOf m).activeLegs.toNat := by
    rw [book.legs]
    exact Nat.succ_pos _
  have hPnl : e.j.leg.posPnl.toNat ≤ (mktOf m).totalPosPnl.toNat := by
    have h0 : e.j.leg.posPnl.toNat ≤ sumPosPnl (e :: es) := by
      simp only [sumPosPnl, List.map_cons, List.sum_cons]
      exact Nat.le_add_right ..
    exact Nat.le_trans h0 book.pnl
  have eff := fullStep_effects pre step hRaw hLegs hPnl book.headroom
  have hnd1 := List.nodup_cons.mp book.distinct
  have hnd2 := List.nodup_cons.mp hnd1.2
  have hnd3 := List.nodup_cons.mp hnd2.2
  have hpw := List.pairwise_cons.mp book.disjoint
  have hdist : (w.dexKey :: mk :: es.map (·.j.key)).Nodup :=
    List.nodup_cons.mpr ⟨fun h => by
      simp only [List.mem_cons] at h
      rcases h with rfl | h'
      · exact hnd1.1 (List.mem_cons_self ..)
      · exact hnd1.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h')),
      List.nodup_cons.mpr ⟨fun h => hnd2.1 (List.mem_cons_of_mem _ h), hnd3.2⟩⟩
  have hInEq : sumInflow (mktOf m₂) es = sumInflow (mktOf m) es := sumInflow_congr eff.static es
  have hInCons : sumInflow (mktOf m) (e :: es) = e.inflowCap (mktOf m) + sumInflow (mktOf m) es := by
    simp only [sumInflow, List.map_cons, List.sum_cons]
  refine ⟨⟨hdist, hpw.2, ?_, ?_, ?_, ?_, ?_, ?_⟩, eff⟩
  · rw [eff.rawL, book.rawL]
    simp only [sumLong, List.map_cons, List.sum_cons]
    omega
  · rw [eff.rawS, book.rawS]
    simp only [sumShort, List.map_cons, List.sum_cons]
    omega
  · rw [eff.legs, book.legs]
    simp only [List.length_cons]
    omega
  · have hp := book.pnl
    simp only [sumPosPnl, List.map_cons, List.sum_cons] at hp ⊢
    have hlo := eff.pnlLo
    omega
  · have hi := eff.ins
    have hti := eff.tins
    have hpo := eff.pool
    have hre := eff.res
    have b1 := book.headroom.ins
    have b2 := book.headroom.tins
    have b3 := book.headroom.pool
    have b4 := book.headroom.res
    exact ⟨by omega, by omega, by omega, by omega⟩
  · intro e₂ he₂
    have hmem : e₂.j.key ∈ es.map (·.j.key) := List.mem_map_of_mem he₂
    have hneD : e₂.j.key ≠ w.dexKey := fun h =>
      hnd1.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h ▸ hmem)))
    have hneM : e₂.j.key ≠ mk := fun h => hnd2.1 (List.mem_cons_of_mem _ (h ▸ hmem))
    exact entryOk_step eff hneD hneM (hpw.1 e₂ he₂) (book.entries e₂ (List.mem_cons_of_mem _ he₂))

private theorem portfolio_not_in_auxKeys {w : TypedWorld} {mk k : Pubkey} {c : AccountDb}
    {m f : ChainAcct} {e : OpenEntry}
    (hp : PortfolioAt w.progId w.dexKey c k f) (hok : EntryOk w mk c m e) : k ∉ e.auxKeys := by
  have hSzNe : portfolioLayout.totalSize.toNat ≠ Market.size.toNat := by decide
  cases e with
  | deadPostAdl _ | notLosing _ | solventLoss _ => simp [OpenEntry.auxKeys]
  | bankrupt j bs sols tr =>
    intro hmem
    simp only [OpenEntry.auxKeys, List.mem_append, List.mem_map] at hmem
    rcases hmem with ⟨b, hb, rfl⟩ | ⟨s, hs, rfl⟩
    · have h1 := hok.2.2.2.2.2.hb b hb
      have heq : f = b.macct := Option.some.inj (hp.1.symm.trans h1.1)
      exact hSzNe (hp.2.1.2.1.symm.trans ((congrArg (fun a => a.data.size) heq).trans h1.2.1.size))
    · have h1 : c.accts s.mkt = some s.macct ∧ MAcc w.progId w.dexKey s.macct := by
        have hsol := hok.2.2.2.2.2.hsol.1
        clear hok
        generalize j.hdr = H at hsol
        induction sols generalizing H with
        | nil => cases hs
        | cons s' ss ih =>
          rcases List.mem_cons.mp hs with rfl | hs'
          · exact ⟨hsol.1.hm, hsol.1.ma⟩
          · exact ih hs' _ hsol.2
      have heq : f = s.macct := Option.some.inj (hp.1.symm.trans h1.1)
      exact hSzNe (hp.2.1.2.1.symm.trans ((congrArg (fun a => a.data.size) heq).trans h1.2.size))

private theorem cok_transport {pid dk mk : Pubkey} {M₁ M₂ : Market} {j : Jb}
    (hSt : StepStatic M₁ M₂) (hcok : COk pid dk mk (resolvedM M₁) j)
    (hCap : j.hdr.capital.toNat + M₂.realizedPool.toNat < 2 ^ 64) :
    COk pid dk mk (resolvedM M₂) j := by
  have hmid : (resolvedM M₂).marketId = (resolvedM M₁).marketId := by
    rw [resolvedM_marketId, resolvedM_marketId]
    exact hSt.1
  have hfirst : ∀ i < j.idx.toNat, (portfolioLayout.readSlotBytes j.acct.data i).active = 0 ∨
      (portfolioLayout.readSlotBytes j.acct.data i).marketId ≠ (resolvedM M₂).marketId := by
    intro i hi
    rw [hmid]
    exact hcok.first i hi
  have htar : j.leg.active ≠ 0 ∧ j.leg.marketId = (resolvedM M₂).marketId ∧ j.leg.market = mk ∧
      j.leg.side = SIDE_FLAT ∧ j.leg.rawBasis = 0 ∧ 0 < j.leg.posPnl.toNat := by
    rw [hmid]
    exact hcok.target
  exact ⟨hcok.own, hcok.size, hcok.magic, hcok.linked, hcok.idxLt, hfirst, htar, hCap⟩

private theorem filter_pos_sum {α : Type} (f : α → Nat) (xs : List α) :
    ((xs.filter fun a => decide (0 < f a)).map f).sum = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases h : 0 < f x
    · simp only [decide_eq_true h, ↓reduceIte, List.map_cons, List.sum_cons, ih]
    · have h0 : f x = 0 := Nat.eq_zero_of_not_pos h
      rw [h0]
      simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih]

private theorem drainTrace_ind {w : TypedWorld} {mk : Pubkey} (es : List OpenEntry)
    {c c₁ : AccountDb} {d m d₁ m₁ : ChainAcct}
    (gi : GenesisInv w c) (en : WdEnv w.progId w.dexKey mk c d m)
    (book : ReachableWindDownBook w mk c d m es) (hr : ResolveHeadroom (dexOf d) (mktOf m) es)
    (dtr : FullDrainTrace (worldPr w) w.dexKey mk (es.map OpenEntry.toStep) c d m c₁ d₁ m₁) :
    GenesisInv w c₁ ∧ WdEnv w.progId w.dexKey mk c₁ d₁ m₁ ∧
    StepStatic (mktOf m) (mktOf m₁) ∧ ResolveHeadroom (dexOf d₁) (mktOf m₁) [] ∧
    (∀ k f, PortfolioAt w.progId w.dexKey c k f → k ≠ w.dexKey → k ≠ mk → k ∉ es.map (·.j.key) →
      c₁.accts k = some f) ∧
    (mktOf m₁).totalPosPnl.toNat + sumPosPnl es =
      (mktOf m).totalPosPnl.toNat + (es.map fun e => (rebuild c₁ e.j).leg.posPnl.toNat).sum ∧
    (∀ e ∈ es, ∃ f, c₁.accts e.j.key = some f ∧
      (0 < (rebuild c₁ e.j).leg.posPnl.toNat →
        COk w.progId w.dexKey mk (resolvedM (mktOf m₁)) (rebuild c₁ e.j))) := by
  induction es generalizing c d m with
  | nil =>
    cases dtr
    exact ⟨gi, en, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hr,
      fun _ _ hp _ _ _ => hp.1, by simp [sumPosPnl], fun _ h => by cases h⟩
  | cons e rest ih =>
    cases dtr with
    | cons step restTr =>
      have pre := entry_to_fullPre gi en book
      have hm : MarketAt w.progId w.dexKey c mk m := ⟨en.hm, ⟨en.om, en.sm, en.mmagic⟩, en.mdex⟩
      have gi' := genesisInv_step gi step
      have inv' := full_step_invariant pre step (oiLeRaw_of_genesisInv gi hm)
      obtain ⟨book', eff⟩ := book_step pre step book
      obtain ⟨spnl, hr'⟩ := fullStep_pnl_and_headroom gi en book pre step hr
      obtain ⟨f, hf, hPat, hBal, hCok⟩ := spnl.acct
      obtain ⟨gi₁, en₁, hSt', hr₁, hFr', hSum', hClms'⟩ := ih gi' inv'.1 book' hr' restTr
      have hnd1 := List.nodup_cons.mp book.distinct
      have hnd2 := List.nodup_cons.mp hnd1.2
      have hnd3 := List.nodup_cons.mp hnd2.2
      have hneD : e.j.key ≠ w.dexKey := fun h => hnd1.1 (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self ..))
      have hneM : e.j.key ≠ mk := fun h => hnd2.1 (h ▸ List.mem_cons_self ..)
      have hf₁ : c₁.accts e.j.key = some f := hFr' e.j.key f hPat hneD hneM hnd3.1
      have hReb : rebuild c₁ e.j = { e.j with acct := f } := by simp [rebuild, hf₁]
      refine ⟨gi₁, en₁, eff.static.trans hSt', hr₁, ?_, ?_, ?_⟩
      · intro k f₀ hp₀ hkD hkM hkNot
        have hNotAux := portfolio_not_in_auxKeys hp₀ (book.entries e (List.mem_cons_self ..))
        have hkE : k ≠ e.j.key := fun h => hkNot (h ▸ List.mem_cons_self ..)
        have hEq := eff.frame k hkD hkM hkE hNotAux
        exact hFr' k f₀ ⟨hEq.trans hp₀.1, hp₀.2⟩ hkD hkM fun h => hkNot (List.mem_cons_of_mem _ h)
      · simp only [sumPosPnl, List.map_cons, List.sum_cons] at hSum' ⊢
        rw [hReb]
        change _ = _ + ((portfolioLayout.readSlotBytes f.data e.j.idx.toNat).posPnl.toNat + _)
        omega
      · intro e₂ he₂
        rcases List.mem_cons.mp he₂ with rfl | he₂'
        · refine ⟨f, hf₁, fun hpos => ?_⟩
          rw [hReb] at hpos ⊢
          have hCred₁ := credit_le_totalCapital_of_genesisInv gi₁ en₁.hd ⟨hf₁, hPat.2⟩
          have hCap₁ : f.data.size = portfolioLayout.totalSize.toNat ∧
              (pflOf f).capital.toNat + (mktOf m₁).realizedPool.toNat < 2 ^ 64 := by
            have hcp := hr₁.capPool
            simp only [sumInflow, List.map_nil, List.sum_nil, Nat.add_zero] at hcp
            exact ⟨hPat.2.1.2.1, by omega⟩
          exact cok_transport hSt' (hCok hpos) hCap₁.2
        · exact hClms' e₂ he₂'

/-- Derives BOTH `ZeroPnlResolveOk` (for `totalPosPnl = 0`) AND `ClaimReady` (for `totalPosPnl ≠ 0`)
    directly from any `FullDrainTrace`, wiring `deadPostAdl_claimant` & `nonLosing_anyOi_claimant`
    end-to-end with zero post-drain oracle hypotheses. -/
theorem drainTrace_claimReady_and_zeroPnl {w : TypedWorld} {mk : Pubkey} (es : List OpenEntry)
    {c c₁ : AccountDb} {d m d₁ m₁ : ChainAcct}
    (gi : GenesisInv w c) (en : WdEnv w.progId w.dexKey mk c d m)
    (book : ReachableWindDownBook w mk c d m es)
    (hExactPnl : (mktOf m).totalPosPnl.toNat = sumPosPnl es)
    (hr : ResolveHeadroom (dexOf d) (mktOf m) es)
    (dtr : FullDrainTrace (worldPr w) w.dexKey mk (es.map OpenEntry.toStep) c d m c₁ d₁ m₁) :
    ZeroPnlResolveOk (dexOf d₁) (mktOf m₁) ∧
    ((mktOf m₁).totalPosPnl ≠ 0 →
      ClaimReady (worldPr w) w.dexKey mk (claimTemplates c₁ es) c₁ d₁ m₁) := by
  obtain ⟨_, _, _, hr₁, _, hSum, hClms⟩ := drainTrace_ind es gi en book hr dtr
  have hcp := hr₁.capPool
  have hip := hr₁.insPool
  have htip := hr₁.tinsPool
  simp only [sumInflow, List.map_nil, List.sum_nil, Nat.add_zero] at hcp hip htip
  refine ⟨Or.inl ⟨hr₁.insAuth, hr₁.bufAuth, hr₁.poolLe, hip, htip⟩, fun hPnlNz => ?_⟩
  have hKeyEq : ((claimTemplates c₁ es).map (rebuild c₁)).map Jb.key =
      (claimTemplates c₁ es).map Jb.key := by
    rw [List.map_map]
    exact List.map_congr_left fun _ _ => rfl
  have hSub : ((claimTemplates c₁ es).map Jb.key).Sublist (es.map (·.j.key)) := by
    have h1 := List.filter_sublist (l := es.map OpenEntry.j)
      (p := fun j => decide (0 < (rebuild c₁ j).leg.posPnl.toNat))
    have h2 : (List.map OpenEntry.j es).map Jb.key = es.map (·.j.key) := by
      rw [List.map_map]
      rfl
    rw [← h2]
    exact h1.map Jb.key
  have hDist : (w.dexKey :: mk :: ((claimTemplates c₁ es).map (rebuild c₁)).map Jb.key).Nodup := by
    rw [hKeyEq]
    exact book.distinct.sublist (List.Sublist.cons_cons w.dexKey (List.Sublist.cons_cons mk hSub))
  have hAccts : ∀ j ∈ claimTemplates c₁ es, ∃ f, c₁.accts j.key = some f := by
    intro j hj
    have hmem := (List.mem_filter.mp hj).1
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨f, hf, _⟩ := hClms e he
    exact ⟨f, hf⟩
  have hClaims : ∀ j ∈ (claimTemplates c₁ es).map (rebuild c₁),
      COk w.progId w.dexKey mk (resolvedM (mktOf m₁)) j := by
    intro j hj
    obtain ⟨j₀, hj₀, rfl⟩ := List.mem_map.mp hj
    obtain ⟨hmem, hposB⟩ := List.mem_filter.mp hj₀
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨f, hf, hcok⟩ := hClms e he
    exact hcok (of_decide_eq_true hposB)
  have hFull : (((claimTemplates c₁ es).map (rebuild c₁)).map (·.leg.posPnl.toNat)).sum =
      (mktOf m₁).totalPosPnl.toNat := by
    rw [List.map_map]
    change (((es.map OpenEntry.j).filter fun j => decide (0 < (rebuild c₁ j).leg.posPnl.toNat)).map
      fun j => (rebuild c₁ j).leg.posPnl.toNat).sum = _
    rw [filter_pos_sum (fun j => (rebuild c₁ j).leg.posPnl.toNat) (es.map OpenEntry.j), List.map_map]
    change (es.map fun e => (rebuild c₁ e.j).leg.posPnl.toNat).sum = _
    omega
  exact ⟨hAccts, hDist, hClaims, hPnlNz, hr₁.poolLe, hcp, hFull, hr₁.insAuth, hr₁.bufAuth, hip, htip⟩

#print axioms book_step
#print axioms drainTrace_claimReady_and_zeroPnl

end Percolator.Verify.TypedWindDownDrainClaimants

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownDrainClaimants."
