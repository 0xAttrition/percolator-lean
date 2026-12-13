import Percolator.Verify.TypedWindDownBookStep

/-! Per-entry predicates, frame preservation, and `FullPre` synthesis from `GenesisInv` (Issue #135 Part 3). -/

namespace Percolator.Verify.TypedWindDownBookEntry

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify Percolator Percolator.Core.Kernels.Specs
open TypedChainComposition TypedChainSums
open TypedWindDownAndLiveness TypedWindDownTrace TypedOutageExit TypedWindDownComplete TypedWindDownMulti
open TypedGeneralLiveness TypedWindDownLosingLeg TypedWindDownLosingComplete TypedWindDownClearClaim
open TypedOiLeRawBase TypedWindDownZeroOiMath TypedWindDownZeroOiDrain TypedWindDownPlan
open TypedWindDownReachableAux TypedWindDownBookBase TypedWindDownBookStep

def trailKeys : OpenEntry → List Pubkey
  | .bankrupt _ _ _ tr => tr
  | _ => []
def StepDisjoint (e₁ e₂ : OpenEntry) : Prop :=
  e₂.j.key ≠ e₁.j.key ∧ e₂.j.key ∉ e₁.auxKeys ∧
  ∀ k ∈ trailKeys e₂, k ≠ e₁.j.key ∧ k ∉ e₁.auxKeys
structure BankruptSibs (w : TypedWorld) (mk : Pubkey) (c : AccountDb) (m : ChainAcct)
    (j : Jb) (bs : List Pb) (sols : List RefreshSol) (tr : List Pubkey) : Prop where
  ndTrail : (w.dexKey :: mk :: j.key :: tr).Nodup
  ndRef : (bs.map Pb.mkt ++ sols.map RefreshSol.mkt).Nodup
  hidx : (j.idx.toNat :: (bs.map (·.idx.toNat) ++ sols.map (·.idx.toNat))).Nodup
  hb : ∀ b ∈ bs, c.accts b.mkt = some b.macct ∧ MAcc w.progId w.dexKey b.macct ∧
    Pk b.mkt (mktOf b.macct) j.hdr (VW j.acct) b.idx ∧ b.mkt ∈ tr
  hsol : SolAllFit w.progId w.dexKey c j.acct sols j.hdr ∧ ∀ s ∈ sols, s.mkt ∈ tr
  trLen : tr.length ≤ 8
  hTr : ∀ k ∈ tr, TrailMktInfo w.progId c k
  hSibPre : ∀ i : Nat, i < 8 → i ≠ j.idx.toNat →
    let li := portfolioLayout.readSlotBytes j.acct.data i
    li.active ≠ 0 → li.side ≠ SIDE_FLAT → 0 < li.rawBasis.toNat ∧
    ((∃ b ∈ bs, b.idx.toNat = i) ∨ (∃ s ∈ sols, s.idx.toNat = i) ∨
      SiblingFresh c mk tr (foldSolH j.acct j.hdr sols) li)
  hBsCap : ∀ b ∈ bs,
    let Lb := portfolioLayout.readSlotBytes j.acct.data b.idx.toNat
    let Mb := mktOf b.macct
    kSideOf Lb Mb < Lb.entryK ∧
    Lb.posPnl.toNat + (foldSolH j.acct j.hdr sols).capital.toNat + Lb.lockedMm.toNat < (lossOf Lb Mb).toNat
  hSolFits : ∀ s ∈ sols,
    let Ls := portfolioLayout.readSlotBytes j.acct.data s.idx.toNat
    let Ms := mktOf s.macct
    (effNat Ls Ms * Ms.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
    marginReqNat (effNat Ls Ms) Ms.markPrice.toNat Ms.mmBps.toNat +
      adlDustNat (effNat Ls Ms) (if Ls.side = SIDE_LONG then Ms.oiLong else Ms.oiShort).toNat
        (if Ls.side = SIDE_LONG then Ms.rawBasisLong else Ms.rawBasisShort).toNat < 2 ^ 64
  losing : kSideOf j.leg (mktOf m) < j.leg.entryK
  bankrupt : 0 < (shortfallOf j.leg (mktOf m) (foldSolH j.acct j.hdr sols)).toNat
  pnlLeLoss : j.leg.posPnl.toNat ≤ (lossOf j.leg (mktOf m)).toNat
  lockPost : j.leg.lockedMm.toNat ≤ (foldSolH j.acct j.hdr sols).totalLockedMm.toNat
  rmfPost : RawMarginFits j.leg (mktOf m) (foldSolH j.acct j.hdr sols)

/-- Static per-entry validity on a wind-down market (all global bounds derive from `GenesisInv`). -/
def EntryOk (w : TypedWorld) (mk : Pubkey) (c : AccountDb) (m : ChainAcct) (e : OpenEntry) : Prop :=
  PortfolioAt w.progId w.dexKey c e.j.key e.j.acct ∧ e.j.idx.toNat < 8 ∧
  (∀ i < e.j.idx.toNat, (portfolioLayout.readSlotBytes e.j.acct.data i).active = 0 ∨
    (portfolioLayout.readSlotBytes e.j.acct.data i).marketId ≠ (mktOf m).marketId) ∧
  (e.j.leg.active ≠ 0 ∧ e.j.leg.marketId = (mktOf m).marketId ∧ e.j.leg.market = mk ∧
    e.j.leg.side ≠ SIDE_FLAT ∧ 0 < e.j.leg.rawBasis.toNat) ∧
  RawMarginFits e.j.leg (mktOf m) e.j.hdr ∧
  match e with
  | .deadPostAdl j => j.leg.entryK ≤ kSideOf j.leg (mktOf m) ∧
      (if j.leg.side = SIDE_LONG then (mktOf m).oiLong else (mktOf m).oiShort) = 0
  | .notLosing j => j.leg.entryK ≤ kSideOf j.leg (mktOf m)
  | .solventLoss j => kSideOf j.leg (mktOf m) < j.leg.entryK ∧ shortfallOf j.leg (mktOf m) j.hdr = 0
  | .bankrupt j bs sols tr => BankruptSibs w mk c m j bs sols tr

/-- Open-leg book description for ANY genesis-reachable `STATUS_WINDDOWN` market. -/
structure ReachableWindDownBook (w : TypedWorld) (mk : Pubkey) (c : AccountDb)
    (d m : ChainAcct) (es : List OpenEntry) : Prop where
  distinct : (w.dexKey :: mk :: es.map (·.j.key)).Nodup
  disjoint : es.Pairwise StepDisjoint
  rawL : (mktOf m).rawBasisLong.toNat = sumLong es
  rawS : (mktOf m).rawBasisShort.toNat = sumShort es
  legs : (mktOf m).activeLegs.toNat = es.length
  pnl : sumPosPnl es ≤ (mktOf m).totalPosPnl.toNat
  headroom : BookHeadroom (dexOf d) (mktOf m) es
  entries : ∀ e ∈ es, EntryOk w mk c m e

/-- Solvent sibling refreshes conserve portfolio total credit (`capital + totalLockedMm`). -/
theorem foldSolH_conserves_credit {pid dk : Pubkey} {c : Chain} {f : ChainAcct}
    (sols : List RefreshSol) (H : PortfolioHeader) (hsol : SolAllFit pid dk c f sols H) :
    (foldSolH f H sols).capital.toNat + (foldSolH f H sols).totalLockedMm.toNat =
      H.capital.toNat + H.totalLockedMm.toNat := by
  induction sols generalizing H with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨hok, hrest⟩ := hsol
    have hrb := lockRebal_bounds (newMm := UInt64.ofNat (newMarginNat
      (portfolioLayout.readSlotBytes f.data s.idx.toNat) (mktOf s.macct) (mktOf s.macct).mmBps))
      hok.fits.2.2.2.2.2.2.2.1 hok.fits.2.2.2.2.2.2.2.2
    exact (ih _ hrest).trans hrb.2

private theorem solAllFit_frame {pid dk : Pubkey} {c c₂ : Chain} {f : ChainAcct}
    {sols : List RefreshSol} {H : PortfolioHeader}
    (hsol : SolAllFit pid dk c f sols H) (hfr : ∀ s ∈ sols, c₂.accts s.mkt = c.accts s.mkt) :
    SolAllFit pid dk c₂ f sols H := by
  induction sols generalizing H with
  | nil => trivial
  | cons s ss ih =>
    obtain ⟨hok, hrest⟩ := hsol
    exact ⟨⟨(hfr s (List.mem_cons_self ..)).trans hok.hm, hok.ma, hok.wind, hok.lt, hok.first,
      hok.target, hok.notLosing, hok.fits⟩,
      ih hrest fun s' hs' => hfr s' (List.mem_cons_of_mem _ hs')⟩

private theorem rawMarginFits_congr {A B : Market} {L : Leg} {H : PortfolioHeader}
    (h : StepStatic A B) (hf : RawMarginFits L A H) : RawMarginFits L B H := by
  unfold RawMarginFits rawMarginCap at hf ⊢
  rw [h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1]
  exact hf
private theorem kSideOf_congr {A B : Market} {L : Leg} (h : StepStatic A B) :
    kSideOf L B = kSideOf L A := by
  unfold TypedGeneralLiveness.kSideOf
  rw [h.2.1, h.2.2.1]
private theorem lossOf_congr {A B : Market} {L : Leg} (h : StepStatic A B) :
    lossOf L B = lossOf L A := by
  unfold lossOf
  rw [kSideOf_congr h]
private theorem shortfallOf_congr {A B : Market} {L : Leg} {H : PortfolioHeader} (h : StepStatic A B) :
    shortfallOf L B H = shortfallOf L A H := by
  unfold shortfallOf
  rw [lossOf_congr h]

theorem entryOk_step {w : TypedWorld} {mk : Pubkey} {c c₂ : AccountDb} {d m d₂ m₂ : ChainAcct}
    {e₁ e₂ : OpenEntry} (eff : StepEffects w.dexKey mk c c₂ d m d₂ m₂ e₁)
    (hneD : e₂.j.key ≠ w.dexKey) (hneM : e₂.j.key ≠ mk)
    (hdj : StepDisjoint e₁ e₂) (hok : EntryOk w mk c m e₂) :
    EntryOk w mk c₂ m₂ e₂ := by
  obtain ⟨hp, hilt, hfirst, htar, hrmf, hcls⟩ := hok
  have hpk : c₂.accts e₂.j.key = c.accts e₂.j.key := eff.frame e₂.j.key hneD hneM hdj.1 hdj.2.1
  refine ⟨⟨hpk.trans hp.1, hp.2⟩, hilt, ?_, ?_, rawMarginFits_congr eff.static hrmf, ?_⟩
  · intro i hi
    rw [eff.static.1]
    exact hfirst i hi
  · rw [eff.static.1]
    exact htar
  · cases e₂ with
    | deadPostAdl j =>
      dsimp only at hcls ⊢
      refine ⟨(kSideOf_congr eff.static).symm ▸ hcls.1, ?_⟩
      by_cases hs : j.leg.side = SIDE_LONG
      · simp only [hs, ↓reduceIte] at hcls ⊢
        exact eff.zeroOi.1 hcls.2
      · simp only [hs, ↓reduceIte] at hcls ⊢
        exact eff.zeroOi.2 hcls.2
    | notLosing j =>
      dsimp only at hcls ⊢
      exact (kSideOf_congr eff.static).symm ▸ hcls
    | solventLoss j =>
      dsimp only at hcls ⊢
      exact ⟨(kSideOf_congr eff.static).symm ▸ hcls.1, (shortfallOf_congr eff.static).trans hcls.2⟩
    | bankrupt j bs sols tr =>
      dsimp only at hcls ⊢
      have htrNe : ∀ k ∈ tr, k ≠ w.dexKey ∧ k ≠ mk := by
        intro k hk
        have nd1 := List.nodup_cons.mp hcls.ndTrail
        have nd2 := List.nodup_cons.mp nd1.2
        exact ⟨fun h => nd1.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h ▸ hk))),
          fun h => nd2.1 (List.mem_cons_of_mem _ (h ▸ hk))⟩
      have htrEq : ∀ k ∈ tr, c₂.accts k = c.accts k := fun k hk =>
        eff.frame k (htrNe k hk).1 (htrNe k hk).2 (hdj.2.2 k hk).1 (hdj.2.2 k hk).2
      refine ⟨hcls.ndTrail, hcls.ndRef, hcls.hidx, ?_, ?_, hcls.trLen, ?_, ?_, hcls.hBsCap, hcls.hSolFits,
        (kSideOf_congr eff.static).symm ▸ hcls.losing,
        (shortfallOf_congr eff.static).symm ▸ hcls.bankrupt,
        (lossOf_congr eff.static).symm ▸ hcls.pnlLeLoss, hcls.lockPost,
        rawMarginFits_congr eff.static hcls.rmfPost⟩
      · intro b hb
        have h := hcls.hb b hb
        exact ⟨(htrEq b.mkt h.2.2.2).trans h.1, h.2⟩
      · exact ⟨solAllFit_frame hcls.hsol.1 fun s hs => htrEq s.mkt (hcls.hsol.2 s hs), hcls.hsol.2⟩
      · intro k hk
        obtain ⟨a, ha⟩ := (hcls.hTr k hk).acct
        exact ⟨a, (htrEq k hk).trans ha.1, ha.2⟩
      · intro i hi hne
        dsimp only
        intro hact hside
        have h := hcls.hSibPre i hi hne hact hside
        refine ⟨h.1, ?_⟩
        rcases h.2 with h1 | h2 | hsf
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · refine Or.inr (Or.inr ⟨hsf.idxTr, hsf.neMkt, hsf.stamped.trans eff.slotEq.symm, ?_⟩)
          intro m' hm'
          obtain ⟨r, hr⟩ := hsf.idxTr
          have hmem : (portfolioLayout.readSlotBytes j.acct.data i).market ∈ tr := hr ▸ List.getElem_mem r.isLt
          have h1 : c.accts (portfolioLayout.readSlotBytes j.acct.data i).market = some m' :=
            (htrEq _ hmem).symm.trans hm'
          rw [eff.slotEq]
          exact hsf.kind m' h1

/-- Synthesizes `FullPre` for the head entry `e` of a `ReachableWindDownBook`, deriving all
    global bounds (`lockFits`, `capFits`, `debit`, `bufCharge`, `RawOi`, `OiLeRawMkt`, `ClearFitsAny`)
    directly from `GenesisInv`. -/
theorem entry_to_fullPre {w : TypedWorld} {mk : Pubkey} {c : AccountDb} {d m : ChainAcct}
    {e : OpenEntry} {es : List OpenEntry}
    (gi : GenesisInv w c) (en : WdEnv w.progId w.dexKey mk c d m)
    (book : ReachableWindDownBook w mk c d m (e :: es)) :
    FullPre (worldPr w) w.dexKey mk c d m e.toStep := by
  have hm : MarketAt w.progId w.dexKey c mk m := ⟨en.hm, ⟨en.om, en.sm, en.mmagic⟩, en.mdex⟩
  have hOi := oiLeRaw_of_genesisInv gi hm
  obtain ⟨hp, hilt, hfirst, htar, hrmf, hcls⟩ := book.entries e (List.mem_cons_self ..)
  have hdist : [w.dexKey, mk, e.j.key].Nodup := by
    have nd1 := List.nodup_cons.mp book.distinct
    have nd2 := List.nodup_cons.mp nd1.2
    refine List.nodup_cons.mpr ⟨fun h => ?_,
      List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | h'
      · exact nd1.1 (List.mem_cons_self ..)
      · exact nd1.1 (List.mem_cons_of_mem _ (h' ▸ List.mem_cons_self ..))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact nd2.1 (h ▸ List.mem_cons_self ..)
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
  have hIn : e.inflowCap (mktOf m) ≤ sumInflow (mktOf m) (e :: es) := by
    simp only [sumInflow, List.map_cons, List.sum_cons]
    exact Nat.le_add_right ..
  have hLock := lockFits_of_genesisInv gi hp hilt htar.1
  have hCap := capFits_of_genesisInv gi en.hd hp
  have hmf := hrmf.toMarginFits hOi
  cases e with
  | deadPostAdl j =>
    exact ⟨en, hdist, hp.1, hp.2.1.1, hp.2.1.2.1, hp.2.1.2.2, hp.2.2, hilt, hfirst, htar,
      hcls.2, hcls.1, hRaw, hLegs,
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_max_left ..) _) hrmf.2.1,
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_max_left ..) _) hrmf.2.2, hLock, hCap⟩
  | notLosing j =>
    exact ⟨en, hdist, hp.1, hp.2.1.1, hp.2.1.2.1, hp.2.1.2.2, hp.2.2, hilt, hfirst, htar,
      hcls, hRaw, hLegs, hmf, hLock, hCap⟩
  | solventLoss j =>
    have hsp : SPre (worldPr w) w.dexKey mk c d m j :=
      ⟨en, hdist, hp.1, hp.2.1.1, hp.2.1.2.1, hp.2.1.2.2, hp.2.2, hilt, hfirst, htar, hcls.1, hcls.2,
        Nat.le_trans (minU_le_right_nat' _ _) hPnl, Nat.le_trans (minU_le_right_nat' _ _) hLock,
        capDeb_le_totalCapital_of_genesisInv gi en.hd hp hilt htar.1,
        Nat.lt_of_le_of_lt (Nat.add_le_add_left hIn _) book.headroom.ins,
        Nat.lt_of_le_of_lt (Nat.add_le_add_left hIn _) book.headroom.tins,
        Nat.lt_of_le_of_lt (Nat.add_le_add_left hIn _) book.headroom.pool,
        Nat.lt_of_le_of_lt (Nat.add_le_add_left hIn _) book.headroom.res,
        ⟨hmf.1, hmf.2.1, hmf.2.2.1, hmf.2.2.2.1, hmf.2.2.2.2.1, hmf.2.2.2.2.2.1, hmf.2.2.2.2.2.2, hLock, hCap⟩⟩
    exact ⟨hsp, clearFitsAny_of_rawMarginFits hsp hOi hRaw hLegs hrmf⟩
  | bankrupt j bs sols tr =>
    have hCredEq := foldSolH_conserves_credit sols j.hdr hcls.hsol.1
    have hCredLe : j.hdr.capital.toNat + j.hdr.totalLockedMm.toNat ≤ (dexOf d).totalCapital.toNat :=
      credit_le_totalCapital_of_genesisInv gi en.hd hp
    have hCap1 : (foldSolH j.acct j.hdr sols).capital.toNat +
        (foldSolH j.acct j.hdr sols).totalLockedMm.toNat < 2 ^ 64 := hCredEq ▸ hCap
    have hDebCap : ((foldSolH j.acct j.hdr sols).capital + j.leg.lockedMm).toNat ≤ (dexOf d).totalCapital.toNat := by
      have hlp := hcls.lockPost
      rw [u64_add_toNat (by omega)]
      omega
    have hBufLe := bufCharge_le_totalBuffer_of_genesisInv (L := j.leg) (H := foldSolH j.acct j.hdr sols) gi en.hd hm
    have hBufSf : (bufChargeOf j.leg (mktOf m) (foldSolH j.acct j.hdr sols)).toNat ≤
        (shortfallOf j.leg (mktOf m) (foldSolH j.acct j.hdr sols)).toNat := minU_le_left_nat _ _
    have hmf1 := hcls.rmfPost.toMarginFits hOi
    dsimp only [OpenEntry.inflowCap] at hIn
    have hSum : (bufChargeOf j.leg (mktOf m) (foldSolH j.acct j.hdr sols)).toNat +
        ((foldSolH j.acct j.hdr sols).capital + j.leg.lockedMm).toNat ≤
        sumInflow (mktOf m) (.bankrupt j bs sols tr :: es) := by omega
    have hBd : ∀ x, x + sumInflow (mktOf m) (.bankrupt j bs sols tr :: es) < 2 ^ 64 →
        x + (bufChargeOf j.leg (mktOf m) (foldSolH j.acct j.hdr sols)).toNat +
          ((foldSolH j.acct j.hdr sols).capital + j.leg.lockedMm).toNat < 2 ^ 64 := fun x hx => by
      rw [Nat.add_assoc]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hSum x) hx
    exact ⟨en, hcls.ndTrail, hcls.ndRef, hp.1, hcls.hidx, hcls.hb, hcls.hsol, hp.2.1.1, hp.2.1.2.1, hp.2.1.2.2,
      hp.2.2, hilt, hfirst, htar, hcls.trLen, hcls.hTr, hcls.hSibPre, hcls.hBsCap, hcls.hSolFits,
      ⟨hcls.losing, hcls.bankrupt, hRaw, hLegs, hPnl, hcls.lockPost, hCap1, ⟨hcls.pnlLeLoss, hDebCap⟩, hBufLe,
        hBd _ book.headroom.ins, hBd _ book.headroom.tins, hBd _ book.headroom.pool, hBd _ book.headroom.res,
        hmf1.1, hmf1.2.1, hmf1.2.2.1, hmf1.2.2.2.1,
        hmf1.2.2.2.2.1, hmf1.2.2.2.2.2.1, hmf1.2.2.2.2.2.2⟩⟩

#print axioms foldSolH_conserves_credit
#print axioms entryOk_step
#print axioms entry_to_fullPre

end Percolator.Verify.TypedWindDownBookEntry

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownBookEntry."
