import Percolator.Verify.TypedOpenStepReadback

namespace Percolator.Verify.TypedOpenStepDmpHelpers
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedOpenEquityKernels
open Percolator.Verify.TypedOpenSettleEquity Percolator.Verify.TypedLiqMode1Helpers2
open Percolator.Verify.TypedOpenStepTradeM01 Percolator.Verify.TypedOpenStepReadback
open Percolator.Verify.TypedOpenStepMatcherLoop

theorem dmp_non_target_stutter
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {cpi : VerifyCpiHandler} (u : DMPCtx c metas signers ix w.progId)
    (cert : TxCert (u.b.sPreCpi cpi) post (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2))
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (hNe : pKey ≠ u.b.key 2) :
    (commitTx c metas signers post).accts pKey = some pre := by
  have frame : MemStackOr u.b.sPre post (u.b.inDirtyDataSlots [0, 1, 2]) :=
    cert.1.weaken fun _ hit => dmp_foot_dirty u hit
  obtain ⟨old, oldLookup, live, _⟩ := hOpen
  cases Option.some.inj (oldLookup.symm.trans lookup)
  have ne0 : pKey ≠ u.b.key 0 := fun eq => by
    have same := Option.some.inj ((eq ▸ lookup).symm.trans u.hD)
    exact (by decide : Dex.size.toNat ≠ portfolioLayout.totalSize.toNat) (u.szD.symm.trans (same ▸ live.2.1))
  have ne1 : pKey ≠ u.b.key 1 := fun eq => by
    have same := Option.some.inj ((eq ▸ lookup).symm.trans u.hM)
    exact (by decide : Market.size.toNat ≠ portfolioLayout.totalSize.toNat) (u.szM.symm.trans (same ▸ live.2.1))
  have unchanged := u.b.commitTx_untouched_of_memStackOr rfl
    (frame.weaken (fun _ => u.b.inDirtyDataSlots_sub_inDirtySlots))
    (fun i _ same _ => by
      have casesI : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases casesI with rfl | rfl | rfl
      · exact ne0 same.symm
      · exact ne1 same.symm
      · exact hNe same.symm) (fun missing => by simp [lookup] at missing)
  exact unchanged.trans lookup

theorem dmp_target_readback
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {cpi : VerifyCpiHandler} (u : DMPCtx c metas signers ix w.progId)
    (cert : TxCert (u.b.sPreCpi cpi) post (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2))
    (lookup : c.accts pKey = some pre) (hTgt : pKey = u.b.key 2) :
    ∃ after : ChainAcct,
      (commitTx c metas signers post).accts pKey = some after ∧
      u.b.acct 2 = pre ∧
      mktOf (u.b.acct 1) = Market.read u.b.sPre (u.b.dataPtr 1) ∧
      portfolioEquity pre = portfolioEquityState u.b.sPre (u.b.dataPtr 2) ∧
      (∀ j < 8, legOf pre j = Leg.read u.b.sPre (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j))) ∧
      (∀ j < 8, legEquity pre j = legEquityState u.b.sPre (u.b.dataPtr 2) (UInt64.ofNat j)) ∧
      (PortfolioInactiveZeroPnl pre ↔ InactiveLegsZeroPnl u.b.sPre (u.b.dataPtr 2)) ∧
      portfolioEquity after = portfolioEquityState post (u.b.dataPtr 2) ∧
      (∀ j < 8, legEquity after j = legEquityState post (u.b.dataPtr 2) (UInt64.ofNat j)) ∧
      (PortfolioInactiveZeroPnl after ↔ InactiveLegsZeroPnl post (u.b.dataPtr 2)) := by
  have hPreEq : u.b.acct 2 = pre := AgaveAuto.acctOrEmpty_eq_of_lookup (hTgt ▸ lookup)
  have hFitP : PflOff.size.toNat ≤ (u.b.acct 2).data.size := by
    rw [dmp_acct_eq u.b u.hP, u.szP]
    exact Nat.le_refl _
  have hFitM : Market.size.toNat ≤ (u.b.acct 1).data.size := by
    rw [dmp_acct_eq u.b u.hM, u.szM]
    exact Nat.le_refl _
  have frame : MemStackOr u.b.sPre post (u.b.inDirtyDataSlots [0, 1, 2]) :=
    cert.1.weaken fun _ hit => dmp_foot_dirty u hit
  have hHdr := u.b.hdr_unchanged_of_inDirtyDataSlots frame (u.hnd 2)
  obtain ⟨after, hLk, _, _, _, _, hEqPost, hLegEqPost, hCleanPost⟩ :=
    commit_portfolio_read u.b (u.hnd 2) u.wP hFitP hHdr
  obtain ⟨_, hLegsPre, hEqPre, hLegEqPre, hCleanPre⟩ := pre_portfolio_read u.b (u.hnd 2) hFitP
  rw [hPreEq] at hLegsPre hEqPre hLegEqPre hCleanPre
  exact ⟨after, hTgt ▸ hLk, hPreEq, pre_market_read u.b (u.hnd 1) hFitM,
    hEqPre, hLegsPre, hLegEqPre, hCleanPre, hEqPost, hLegEqPost, hCleanPost⟩

theorem leg_meta_write_pres {p i off sz : Ptr} {s t : SvmState}
    (vp : SpanValid p PflOff.size) (hi : i.toNat < 8) (hFit : off.toNat + sz.toNat ≤ Leg.size.toNat)
    (hMem : MemStackOr s t (inFieldSpans (legPtrAt p i) [⟨off, sz⟩]))
    (hAct : off.toNat + sz.toNat ≤ Leg.activeOff.toNat ∨ Leg.activeOff.toNat + 1 ≤ off.toNat)
    (hLock : off.toNat + sz.toNat ≤ Leg.lockedMmOff.toNat ∨ Leg.lockedMmOff.toNat + 8 ≤ off.toNat)
    (hPnl : off.toNat + sz.toNat ≤ Leg.posPnlOff.toNat ∨ Leg.posPnlOff.toNat + 8 ≤ off.toNat)
    (hSide : off.toNat + sz.toNat ≤ Leg.sideOff.toNat ∨ Leg.sideOff.toNat + 1 ≤ off.toNat)
    (hRaw : off.toNat + sz.toNat ≤ Leg.rawBasisOff.toNat ∨ Leg.rawBasisOff.toNat + 8 ≤ off.toNat) :
    portfolioEquityState t p = portfolioEquityState s p ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState t p j = legEquityState s p j) ∧
    (InactiveLegsZeroPnl s p → InactiveLegsZeroPnl t p) := by
  have hElem := Specs.legLayout.elemPtr_toNat vp hi
  rw [legLayout_ptr] at hElem
  have hVLegI : SpanValid (legPtrAt p i) Leg.size := by
    rw [← legLayout_ptr]
    exact Specs.legLayout.elemSpan_valid vp hi
  have hAddI := (hVLegI.field_noWrap hFit).1
  have hHdrV : SpanValid p PortfolioHeader.size :=
    ⟨vp.1, Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (by decide : PortfolioHeader.size.toNat ≤ PflOff.size.toNat) p.toNat) vp.2⟩
  have hHdr : PortfolioHeader.read t p = PortfolioHeader.read s p := by
    apply PortfolioHeader.read_eq_of_memStackOr hHdrV hMem
    intro x hx hIn
    rcases hIn with ⟨f, hf, hFx⟩
    cases List.mem_singleton.mp hf
    have h1 := hx.1
    have h2 := hx.2
    have h3 : (legPtrAt p i + off).toNat ≤ x.toNat := hFx.1
    have : Specs.legLayout.hdrSize = PortfolioHeader.size.toNat := rfl
    omega
  have hFields : ∀ j : UInt64, j.toNat < 8 →
      (Leg.read t (legPtrAt p j)).active = (Leg.read s (legPtrAt p j)).active ∧
      (Leg.read t (legPtrAt p j)).lockedMm = (Leg.read s (legPtrAt p j)).lockedMm ∧
      (Leg.read t (legPtrAt p j)).posPnl = (Leg.read s (legPtrAt p j)).posPnl ∧
      (Leg.read t (legPtrAt p j)).side = (Leg.read s (legPtrAt p j)).side ∧
      (Leg.read t (legPtrAt p j)).rawBasis = (Leg.read s (legPtrAt p j)).rawBasis := by
    intro j hj
    have hElemJ := Specs.legLayout.elemPtr_toNat vp hj
    rw [legLayout_ptr] at hElemJ
    have hVLegJ : SpanValid (legPtrAt p j) Leg.size := by
      rw [← legLayout_ptr]
      exact Specs.legLayout.elemSpan_valid vp hj
    have hDisj (fo : UInt64) (fs : Nat) (hF : fo.toNat + fs ≤ Leg.size.toNat)
        (hSep : off.toNat + sz.toNat ≤ fo.toNat ∨ fo.toNat + fs ≤ off.toNat) :
        ∀ x, inSpanNat (legPtrAt p j + fo) fs x → t.mem x = s.mem x := by
      intro x hx
      have hAddJ := (hVLegJ.field_noWrap hF).1
      apply hMem x
      rintro (hStk | ⟨f, hf, hFx⟩)
      · have := hVLegJ.1
        have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
        have := hx.1
        omega
      · cases List.mem_singleton.mp hf
        have h1 := hx.1
        have h2 := hx.2
        have h3 : (legPtrAt p i + off).toNat ≤ x.toNat := hFx.1
        have h4 : x.toNat < (legPtrAt p i + off).toNat + sz.toNat := hFx.2
        by_cases hji : j = i
        · subst hji
          omega
        · have hNe : j.toNat ≠ i.toNat := fun e => hji (UInt64.toNat_inj.mp e)
          have hL104 : Specs.legLayout.stride = 104 := rfl
          have hLSz : Leg.size.toNat = 104 := rfl
          rw [hL104] at hElem hElemJ
          omega
    have hNwL := hVLegJ.field_noWrap (by decide : Leg.lockedMmOff.toNat + 8 ≤ Leg.size.toNat)
    have hNwP := hVLegJ.field_noWrap (by decide : Leg.posPnlOff.toNat + 8 ≤ Leg.size.toNat)
    have hNwR := hVLegJ.field_noWrap (by decide : Leg.rawBasisOff.toNat + 8 ≤ Leg.size.toNat)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change t.mem (legPtrAt p j + Leg.activeOff) = s.mem (legPtrAt p j + Leg.activeOff)
      exact hDisj Leg.activeOff 1 (by decide) hAct _ ⟨Nat.le_refl _, by omega⟩
    · exact readU64_eq_of_mem_agree hNwL.2.1 (hDisj Leg.lockedMmOff 8 (by decide) hLock)
    · exact readU64_eq_of_mem_agree hNwP.2.1 (hDisj Leg.posPnlOff 8 (by decide) hPnl)
    · change t.mem (legPtrAt p j + Leg.sideOff) = s.mem (legPtrAt p j + Leg.sideOff)
      exact hDisj Leg.sideOff 1 (by decide) hSide _ ⟨Nat.le_refl _, by omega⟩
    · exact readU64_eq_of_mem_agree hNwR.2.1 (hDisj Leg.rawBasisOff 8 (by decide) hRaw)
  have hSum : sumPosPnl t p = sumPosPnl s p := by
    unfold sumPosPnl Specs.legSum
    refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
    have hjLt := List.mem_range.mp hj
    exact congrArg UInt64.toNat (hFields (UInt64.ofNat j) (Specs.ofNat_lt8 hjLt)).2.2.1
  refine ⟨?_, fun j hj => ?_, fun hC => ⟨fun j hj ha => ?_, fun j hj ha hr => ?_⟩⟩
  · unfold portfolioEquityState
    rw [hHdr, hSum]
  · unfold legEquityState
    rw [hHdr, (hFields j hj).2.1, (hFields j hj).2.2.1]
  · rw [(hFields j hj).1] at ha
    rw [(hFields j hj).2.2.1]
    exact hC.1 j hj ha
  · rw [(hFields j hj).1] at ha
    rw [(hFields j hj).2.2.2.2] at hr
    rw [(hFields j hj).2.2.2.1]
    exact hC.2 j hj ha hr

theorem leg_writeU8_memStackOr {p i off : Ptr} {v : UInt8} {s : SvmState}
    (_vp : SpanValid p PflOff.size) (_hi : i.toNat < 8) (_hOff : off.toNat + 1 ≤ Leg.size.toNat) :
    MemStackOr s (s.writeU8 (legPtrAt p i + off) v) (inFieldSpans (legPtrAt p i) [⟨off, 1⟩]) := by
  intro x hx
  have hNe : x ≠ legPtrAt p i + off := fun hEq => hx (Or.inr ⟨⟨off, 1⟩, List.mem_singleton_self _, by
    subst hEq
    refine ⟨Nat.le_refl _, ?_⟩
    have : (1 : UInt64).toNat = 1 := rfl
    dsimp only
    omega⟩)
  simp [SvmState.writeU8, hNe]

theorem leg_writeU64_memStackOr {p i off : Ptr} {v : UInt64} {s : SvmState}
    (vp : SpanValid p PflOff.size) (hi : i.toNat < 8) (hOff : off.toNat + 8 ≤ Leg.size.toNat) :
    MemStackOr s (s.writeU64 (legPtrAt p i + off) v) (inFieldSpans (legPtrAt p i) [⟨off, 8⟩]) := by
  have hVLeg : SpanValid (legPtrAt p i) Leg.size := by
    rw [← legLayout_ptr]
    exact Specs.legLayout.elemSpan_valid vp hi
  exact (storeU64_at_spec hVLeg hOff ((storeU64_ok_iff ..).mpr rfl)).2

theorem leg_set_flat_zero_pres {p i : Ptr} {s u t : SvmState}
    (vp : SpanValid p PflOff.size) (hi : i.toNat < 8)
    (hS : Leg.set_side (legPtrAt p i) SIDE_FLAT s = .ok () u)
    (hR : Leg.set_rawBasis (legPtrAt p i) 0 u = .ok () t) :
    portfolioEquityState t p = portfolioEquityState s p ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState t p j = legEquityState s p j) ∧
    (InactiveLegsZeroPnl s p → InactiveLegsZeroPnl t p) := by
  have hu : u = s.writeU8 (legPtrAt p i + Leg.sideOff) SIDE_FLAT := (storeU8_ok_iff ..).mp hS
  have ht : t = u.writeU64 (legPtrAt p i + Leg.rawBasisOff) 0 := (storeU64_ok_iff ..).mp hR
  have hVLegI : SpanValid (legPtrAt p i) Leg.size := by
    rw [← legLayout_ptr]
    exact Specs.legLayout.elemSpan_valid vp hi
  have hElem := Specs.legLayout.elemPtr_toNat vp hi
  rw [legLayout_ptr] at hElem
  have hMem : MemStackOr s t (inFieldSpans (legPtrAt p i) [⟨Leg.sideOff, 1⟩, ⟨Leg.rawBasisOff, 8⟩]) := by
    have hM1 : MemStackOr s u (inFieldSpans (legPtrAt p i) [⟨Leg.sideOff, 1⟩, ⟨Leg.rawBasisOff, 8⟩]) := by
      refine (hu ▸ leg_writeU8_memStackOr vp hi (by decide)).weaken ?_
      rintro _ ⟨f, hf, hFx⟩
      cases List.mem_singleton.mp hf
      exact ⟨_, List.mem_cons_self, hFx⟩
    have hM2 : MemStackOr u t (inFieldSpans (legPtrAt p i) [⟨Leg.sideOff, 1⟩, ⟨Leg.rawBasisOff, 8⟩]) := by
      refine (ht ▸ leg_writeU64_memStackOr vp hi (by decide)).weaken ?_
      rintro _ ⟨f, hf, hFx⟩
      cases List.mem_singleton.mp hf
      exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hFx⟩
    exact hM1.trans_same hM2
  have hHdrV : SpanValid p PortfolioHeader.size :=
    ⟨vp.1, Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (by decide : PortfolioHeader.size.toNat ≤ PflOff.size.toNat) p.toNat) vp.2⟩
  have hAddS := (hVLegI.field_noWrap (by decide : Leg.sideOff.toNat + 1 ≤ Leg.size.toNat)).1
  have hAddR := (hVLegI.field_noWrap (by decide : Leg.rawBasisOff.toNat + 8 ≤ Leg.size.toNat)).1
  have hHdr : PortfolioHeader.read t p = PortfolioHeader.read s p := by
    apply PortfolioHeader.read_eq_of_memStackOr hHdrV hMem
    intro x hx ⟨f, hf, hFx⟩
    have h1 := hx.1
    have h2 := hx.2
    have : Specs.legLayout.hdrSize = PortfolioHeader.size.toNat := rfl
    rcases List.mem_cons.mp hf with rfl | hf2
    · have h3 : (legPtrAt p i + Leg.sideOff).toNat ≤ x.toNat := hFx.1
      omega
    · cases List.mem_singleton.mp hf2
      have h3 : (legPtrAt p i + Leg.rawBasisOff).toNat ≤ x.toNat := hFx.1
      omega
  have hOther : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
    intro j hj hne
    have hVLegJ : SpanValid (legPtrAt p j) Leg.size := by
      rw [← legLayout_ptr]
      exact Specs.legLayout.elemSpan_valid vp hj
    have hElemJ := Specs.legLayout.elemPtr_toNat vp hj
    rw [legLayout_ptr] at hElemJ
    apply Leg.read_eq_of_memStackOr hVLegJ hMem
    intro x hx ⟨f, hf, hFx⟩
    have hNe : j.toNat ≠ i.toNat := fun e => hne (UInt64.toNat_inj.mp e)
    have hL104 : Specs.legLayout.stride = 104 := rfl
    have hLSz : Leg.size.toNat = 104 := rfl
    have h1 := hx.1
    have h2 := hx.2
    rw [hL104] at hElem hElemJ
    rcases List.mem_cons.mp hf with rfl | hf2
    · have h3 : (legPtrAt p i + Leg.sideOff).toNat ≤ x.toNat := hFx.1
      have h4 : x.toNat < (legPtrAt p i + Leg.sideOff).toNat + (1 : UInt64).toNat := hFx.2
      have : Leg.sideOff.toNat + 1 ≤ 104 := by decide
      have : (1 : UInt64).toNat = 1 := rfl
      omega
    · cases List.mem_singleton.mp hf2
      have h3 : (legPtrAt p i + Leg.rawBasisOff).toNat ≤ x.toNat := hFx.1
      have h4 : x.toNat < (legPtrAt p i + Leg.rawBasisOff).toNat + (8 : UInt64).toNat := hFx.2
      have : Leg.rawBasisOff.toNat + 8 ≤ 104 := by decide
      have : (8 : UInt64).toNat = 8 := rfl
      omega
  have hDisjI (fo : UInt64) (fs : Nat) (hF : fo.toNat + fs ≤ Leg.size.toNat)
      (hSepS : Leg.sideOff.toNat + 1 ≤ fo.toNat ∨ fo.toNat + fs ≤ Leg.sideOff.toNat)
      (hSepR : Leg.rawBasisOff.toNat + 8 ≤ fo.toNat ∨ fo.toNat + fs ≤ Leg.rawBasisOff.toNat) :
      ∀ x, inSpanNat (legPtrAt p i + fo) fs x → t.mem x = s.mem x := by
    intro x hx
    have hAddF := (hVLegI.field_noWrap hF).1
    apply hMem x
    rintro (hStk | ⟨f, hf, hFx⟩)
    · have := hVLegI.1
      have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
      have := hx.1
      omega
    · have h1 := hx.1
      have h2 := hx.2
      rcases List.mem_cons.mp hf with rfl | hf2
      · have h3 : (legPtrAt p i + Leg.sideOff).toNat ≤ x.toNat := hFx.1
        have h4 : x.toNat < (legPtrAt p i + Leg.sideOff).toNat + (1 : UInt64).toNat := hFx.2
        have : (1 : UInt64).toNat = 1 := rfl
        omega
      · cases List.mem_singleton.mp hf2
        have h3 : (legPtrAt p i + Leg.rawBasisOff).toNat ≤ x.toNat := hFx.1
        have h4 : x.toNat < (legPtrAt p i + Leg.rawBasisOff).toNat + (8 : UInt64).toNat := hFx.2
        have : (8 : UInt64).toNat = 8 := rfl
        omega
  have hActI : (Leg.read t (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active := by
    change t.mem (legPtrAt p i + Leg.activeOff) = s.mem (legPtrAt p i + Leg.activeOff)
    exact hDisjI Leg.activeOff 1 (by decide) (by decide) (by decide) _ ⟨Nat.le_refl _, by omega⟩
  have hLockI : (Leg.read t (legPtrAt p i)).lockedMm = (Leg.read s (legPtrAt p i)).lockedMm :=
    readU64_eq_of_mem_agree (hVLegI.field_noWrap (by decide : Leg.lockedMmOff.toNat + 8 ≤ Leg.size.toNat)).2.1
      (hDisjI Leg.lockedMmOff 8 (by decide) (by decide) (by decide))
  have hPnlI : (Leg.read t (legPtrAt p i)).posPnl = (Leg.read s (legPtrAt p i)).posPnl :=
    readU64_eq_of_mem_agree (hVLegI.field_noWrap (by decide : Leg.posPnlOff.toNat + 8 ≤ Leg.size.toNat)).2.1
      (hDisjI Leg.posPnlOff 8 (by decide) (by decide) (by decide))
  have hSideI : (Leg.read t (legPtrAt p i)).side = SIDE_FLAT := by
    have hM2 := ht ▸ leg_writeU64_memStackOr vp hi (by decide : Leg.rawBasisOff.toNat + 8 ≤ Leg.size.toNat)
    have hEq2 : t.mem (legPtrAt p i + Leg.sideOff) = u.mem (legPtrAt p i + Leg.sideOff) := by
      apply hM2 (legPtrAt p i + Leg.sideOff)
      rintro (hStk | ⟨f, hf, hFx⟩)
      · have := hVLegI.1
        have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
        omega
      · cases List.mem_singleton.mp hf
        have h3 : (legPtrAt p i + Leg.rawBasisOff).toNat ≤ (legPtrAt p i + Leg.sideOff).toNat := hFx.1
        have h4 : (legPtrAt p i + Leg.sideOff).toNat < (legPtrAt p i + Leg.rawBasisOff).toNat + (8 : UInt64).toNat :=
          hFx.2
        have : Leg.sideOff.toNat + 1 ≤ Leg.rawBasisOff.toNat ∨ Leg.rawBasisOff.toNat + 8 ≤ Leg.sideOff.toNat :=
          by decide
        have : (8 : UInt64).toNat = 8 := rfl
        omega
    change t.mem (legPtrAt p i + Leg.sideOff) = SIDE_FLAT
    rw [hEq2, hu]
    simp [SvmState.writeU8]
  have hSum := TypedOpenSettleHelpers.sumPosPnl_of_other_eq hi hOther
  rw [hPnlI] at hSum
  refine ⟨?_, fun j hj => ?_, fun hC => ⟨fun j hj ha => ?_, fun j hj ha hr => ?_⟩⟩
  · unfold portfolioEquityState
    rw [hHdr]
    omega
  · by_cases hji : j = i
    · subst hji
      unfold legEquityState
      rw [hHdr, hLockI, hPnlI]
    · unfold legEquityState
      rw [hHdr, hOther j hj hji]
  · by_cases hji : j = i
    · subst hji
      rw [hActI] at ha
      rw [hPnlI]
      exact hC.1 j hj ha
    · rw [hOther j hj hji] at ha ⊢
      exact hC.1 j hj ha
  · by_cases hji : j = i
    · subst hji
      exact hSideI
    · rw [hOther j hj hji] at ha hr ⊢
      exact hC.2 j hj ha hr

theorem subU64_mem {base sz off d err r : UInt64} {s t : SvmState}
    (vb : SpanValid base sz) (hOff : off.toNat + 8 ≤ sz.toNat)
    (h : subU64At base off d err s = .ok r t) : MemStackOr s t (inFieldSpans base [⟨off, 8⟩]) := by
  obtain ⟨_, _, _, hSt⟩ := (subU64At_ok_iff ..).mp h
  exact (storeU64_at_spec vb hOff ((storeU64_ok_iff ..).mpr hSt)).2

theorem addU64_mem {base sz off d r : UInt64} {s t : SvmState}
    (vb : SpanValid base sz) (hOff : off.toNat + 8 ≤ sz.toNat)
    (h : addU64At base off d s = .ok r t) : MemStackOr s t (inFieldSpans base [⟨off, 8⟩]) := by
  obtain ⟨_, _, _, hSt⟩ := (addU64At_ok_iff ..).mp h
  exact (storeU64_at_spec vb hOff ((storeU64_ok_iff ..).mpr hSt)).2

theorem resolvedClaimCredit_equity {d m p pay pnl : Ptr} {s t : SvmState}
    (pf : PFrame d m p) (run : ResolvedClaimCreditStep d m p pay pnl s = .ok () t) :
    portfolioEquityState t p = portfolioEquityState s p + pay.toNat ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState t p j = legEquityState s p j + pay.toNat) ∧
    (InactiveLegsZeroPnl s p → InactiveLegsZeroPnl t p) := by
  have hTail : ∀ {s1 : SvmState},
      ((if pnl > 0 then Market.sub_totalPosPnl m pnl >>= fun _ => pure () else pure ()) s1 = .ok () t) →
      portfolioEquityState t p = portfolioEquityState s1 p ∧
      (∀ j : UInt64, j.toNat < 8 → legEquityState t p j = legEquityState s1 p j) ∧
      (InactiveLegsZeroPnl s1 p → InactiveLegsZeroPnl t p) := by
    intro s1 h2
    by_cases hPos : pnl > 0
    · rw [ite_eq_left hPos] at h2
      obtain ⟨_, u, hSub, hP⟩ := (bind_ok_iff ..).mp h2
      obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hP
      have hWm := subU64_mem pf.vm (by decide : Market.totalPosPnlOff.toNat + 8 ≤ Market.size.toNat) hSub
      have hEm := equity_eq_of_memStackOr pf.vp (i := 0) (by decide) hWm
        (fun x hx hIn => not_inSpan_of_spansDisjoint pf.mp hx (inFieldSpans_inSpan pf.vm (by decide) hIn))
      refine ⟨hEm.2.2.1, fun j hj => ?_, fun hc => hc.of_legs_eq hEm.2.1⟩
      unfold legEquityState
      rw [hEm.1, hEm.2.1 j hj]
    · rw [ite_eq_right hPos] at h2
      obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h2
      exact ⟨rfl, fun _ _ => rfl, id⟩
  unfold ResolvedClaimCreditStep at run
  by_cases hPos : pay > 0
  · rw [ite_eq_left hPos] at run
    obtain ⟨_, u1, hSub1, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨_, u2, hSub2, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨_, u3, hAddP, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨_, s1, hAddD, h2⟩ := (bind_ok_iff ..).mp run
    have hW1 := subU64_mem pf.vm (by decide : Market.realizedPoolOff.toNat + 8 ≤ Market.size.toNat) hSub1
    have hW2 := subU64_mem pf.vd (by decide : Dex.totalResidualOff.toNat + 8 ≤ Dex.size.toNat) hSub2
    have hW4 := addU64_mem pf.vd (by decide : Dex.totalCapitalOff.toNat + 8 ≤ Dex.size.toNat) hAddD
    have hE1 := equity_eq_of_memStackOr pf.vp (i := 0) (by decide) hW1
      (fun x hx hIn => not_inSpan_of_spansDisjoint pf.mp hx (inFieldSpans_inSpan pf.vm (by decide) hIn))
    have hE2 := equity_eq_of_memStackOr pf.vp (i := 0) (by decide) hW2
      (fun x hx hIn => not_inSpan_of_spansDisjoint pf.dp hx (inFieldSpans_inSpan pf.vd (by decide) hIn))
    have hE4 := equity_eq_of_memStackOr pf.vp (i := 0) (by decide) hW4
      (fun x hx hIn => not_inSpan_of_spansDisjoint pf.dp hx (inFieldSpans_inSpan pf.vd (by decide) hIn))
    have hAddEq := TypedOpenStepSpread.add_capital_equity pf.vp hAddP
    have hAddLegs := add_capital_legs_eq pf.vp hAddP
    have hSum3 : sumPosPnl u3 p = sumPosPnl u2 p := by
      unfold sumPosPnl Specs.legSum
      exact congrArg List.sum (List.map_congr_left fun j hj =>
        congrArg (fun l => l.posPnl.toNat) (hAddLegs _ (Specs.ofNat_lt8 (List.mem_range.mp hj))))
    have hTot3 : (PortfolioHeader.read u3 p).totalLockedMm = (PortfolioHeader.read u2 p).totalLockedMm := by
      have hWa := addU64_mem pf.vp (by decide : PortfolioHeader.capitalOff.toNat + 8 ≤ PflOff.size.toNat)
        (by simpa only [PortfolioHeader.add_capital, addU64AtErr, beq_self_eq_true, ↓reduceIte] using hAddP)
      have hNwT := pf.vp.field_noWrap (by decide : PortfolioHeader.totalLockedMmOff.toNat + 8 ≤ PflOff.size.toNat)
      have hNwC := pf.vp.field_noWrap (by decide : PortfolioHeader.capitalOff.toNat + 8 ≤ PflOff.size.toNat)
      exact readU64_eq_of_mem_agree hNwT.2.1 fun x hx => by
        apply hWa x
        rintro (hStk | ⟨f, hf, hFx⟩)
        · have : STACK_MEM_HI.toNat ≤ p.toNat ∧
              (p + PortfolioHeader.totalLockedMmOff).toNat = p.toNat + PortfolioHeader.totalLockedMmOff.toNat ∧
              (p + PortfolioHeader.totalLockedMmOff).toNat ≤ x.toNat := ⟨pf.vp.1, hNwT.1, hx.1⟩
          omega
        · cases List.mem_singleton.mp hf
          have : (p + PortfolioHeader.capitalOff).toNat ≤ x.toNat ∧
              PortfolioHeader.totalLockedMmOff.toNat + 8 ≤ PortfolioHeader.capitalOff.toNat ∧
              (p + PortfolioHeader.totalLockedMmOff).toNat = p.toNat + PortfolioHeader.totalLockedMmOff.toNat ∧
              (p + PortfolioHeader.capitalOff).toNat = p.toNat + PortfolioHeader.capitalOff.toNat ∧
              x.toNat < (p + PortfolioHeader.totalLockedMmOff).toNat + 8 := ⟨hFx.1, by decide, hNwT.1, hNwC.1, hx.2⟩
          omega
    have hCap3 : (PortfolioHeader.read u3 p).capital.toNat = (PortfolioHeader.read u2 p).capital.toNat + pay.toNat := by
      have hEq := hAddEq.1
      unfold portfolioEquityState at hEq
      rw [hTot3, hSum3] at hEq
      omega
    obtain ⟨hT1, hT2, hT3⟩ := hTail h2
    refine ⟨by rw [hT1, hE4.2.2.1, hAddEq.1, hE2.2.2.1, hE1.2.2.1], fun j hj => ?_,
      fun hc => hT3 ((((hc.of_legs_eq hE1.2.1).of_legs_eq hE2.2.1).of_legs_eq hAddLegs).of_legs_eq hE4.2.1)⟩
    rw [hT2 j hj]
    unfold legEquityState
    rw [hE4.1, hE4.2.1 j hj, hAddLegs j hj, hE2.2.1 j hj, hE1.2.1 j hj]
    have hCap2 := congrArg (fun h : PortfolioHeader => h.capital.toNat) (hE2.1.trans hE1.1)
    omega
  · rw [ite_eq_right hPos] at run
    have hZ : pay.toNat = 0 := by
      have : ¬ (0 < pay.toNat) := fun hlt => hPos (UInt64.lt_iff_toNat_lt.mpr hlt)
      omega
    simpa only [hZ, Nat.add_zero] using hTail run

theorem freeLegIfEmpty_preserves_clean {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (run : freeLegIfEmpty p i s = .ok () t) :
    InactiveLegsZeroPnl s p → InactiveLegsZeroPnl t p := by
  obtain ⟨_, hClear, hKeep, hOther, _, _, _⟩ := freeLegIfEmpty_spec pf i hi s t run
  intro hc
  refine ⟨fun j hj ha => ?_, fun j hj ha hr => ?_⟩
  · by_cases hji : j = i
    · subst hji
      by_cases cond : (Leg.read s (legPtrAt p j)).active ≠ 0 ∧ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT ∧
          (Leg.read s (legPtrAt p j)).rawBasis = 0 ∧ (Leg.read s (legPtrAt p j)).posPnl = 0 ∧
          (Leg.read s (legPtrAt p j)).lockedMm = 0
      · rw [hClear cond]
        rfl
      · rw [hKeep cond] at ha ⊢
        exact hc.1 j hj ha
    · rw [hOther j hj hji] at ha ⊢
      exact hc.1 j hj ha
  · by_cases hji : j = i
    · subst hji
      by_cases cond : (Leg.read s (legPtrAt p j)).active ≠ 0 ∧ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT ∧
          (Leg.read s (legPtrAt p j)).rawBasis = 0 ∧ (Leg.read s (legPtrAt p j)).posPnl = 0 ∧
          (Leg.read s (legPtrAt p j)).lockedMm = 0
      · rw [hClear cond] at ha
        exact absurd rfl ha
      · rw [hKeep cond] at ha hr ⊢
        exact hc.2 j hj ha hr
    · rw [hOther j hj hji] at ha hr ⊢
      exact hc.2 j hj ha hr
#print axioms dmp_non_target_stutter
#print axioms dmp_target_readback
#print axioms leg_meta_write_pres
#print axioms resolvedClaimCredit_equity
#print axioms freeLegIfEmpty_preserves_clean
end Percolator.Verify.TypedOpenStepDmpHelpers
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepDmpHelpers."
