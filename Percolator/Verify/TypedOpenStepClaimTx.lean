import Percolator.Verify.TypedOpenStepDmpHelpers

namespace Percolator.Verify.TypedOpenStepClaimTx
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedOpenEquityKernels
open Percolator.Verify.TypedOpenSettleHelpers Percolator.Verify.TypedLiqMode1Helpers2
open Percolator.Verify.TypedOpenStepTradeM01 Percolator.Verify.TypedOpenStepReadback
open Percolator.Verify.TypedOpenStepMatcherLoop Percolator.Verify.TypedOpenStepDmpHelpers

private theorem leg_set_posPnl_zero_equity {p i : Ptr} {s t : SvmState}
    (vp : SpanValid p PflOff.size) (hi : i.toNat < 8)
    (h : Leg.set_posPnl (legPtrAt p i) 0 s = .ok () t) :
    portfolioEquityState t p + (Leg.read s (legPtrAt p i)).posPnl.toNat = portfolioEquityState s p ∧
    legEquityState t p i + (Leg.read s (legPtrAt p i)).posPnl.toNat = legEquityState s p i ∧
    (InactiveLegsZeroPnl s p → InactiveLegsZeroPnl t p) := by
  have hSt : t = s.writeU64 (legPtrAt p i + Leg.posPnlOff) 0 := (storeU64_ok_iff ..).mp h
  have hMem : MemStackOr s t (inFieldSpans (legPtrAt p i) [⟨Leg.posPnlOff, 8⟩]) :=
    hSt ▸ leg_writeU64_memStackOr vp hi (by decide)
  have hVLegI : SpanValid (legPtrAt p i) Leg.size := by
    rw [← legLayout_ptr]
    exact Specs.legLayout.elemSpan_valid vp hi
  have hElemI := Specs.legLayout.elemPtr_toNat vp hi
  rw [legLayout_ptr] at hElemI
  have hNwP := hVLegI.field_noWrap (by decide : Leg.posPnlOff.toNat + 8 ≤ Leg.size.toNat)
  have hHdrV : SpanValid p PortfolioHeader.size :=
    ⟨vp.1, Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (by decide : PortfolioHeader.size.toNat ≤ PflOff.size.toNat) p.toNat) vp.2⟩
  have hHdr : PortfolioHeader.read t p = PortfolioHeader.read s p := by
    apply PortfolioHeader.read_eq_of_memStackOr hHdrV hMem
    intro x hx ⟨f, hf, hFx⟩
    cases List.mem_singleton.mp hf
    have := hx.1
    have := hx.2
    have h3 : (legPtrAt p i + Leg.posPnlOff).toNat ≤ x.toNat := hFx.1
    have h4 : x.toNat < (legPtrAt p i + Leg.posPnlOff).toNat + (8 : UInt64).toNat := hFx.2
    have := hNwP.1
    have : Specs.legLayout.hdrSize = 144 := rfl
    have : PortfolioHeader.size.toNat = 144 := rfl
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
    cases List.mem_singleton.mp hf
    have hNeN : j.toNat ≠ i.toNat := fun e => hne (UInt64.toNat_inj.mp e)
    have := hx.1
    have := hx.2
    have h3 : (legPtrAt p i + Leg.posPnlOff).toNat ≤ x.toNat := hFx.1
    have h4 : x.toNat < (legPtrAt p i + Leg.posPnlOff).toNat + (8 : UInt64).toNat := hFx.2
    have := hNwP.1
    have hL104 : Specs.legLayout.stride = 104 := rfl
    have : Leg.size.toNat = 104 := rfl
    have : Leg.posPnlOff.toNat + 8 ≤ Leg.size.toNat := by decide
    have : (8 : UInt64).toNat = 8 := rfl
    rw [hL104] at hElemI hElemJ
    omega
  have hPnl0 : (Leg.read t (legPtrAt p i)).posPnl = 0 := by
    change t.readU64 (legPtrAt p i + Leg.posPnlOff) = 0
    rw [hSt]
    exact SvmState.readU64_writeU64_same s (legPtrAt p i + Leg.posPnlOff) 0
  have hLockI : (Leg.read t (legPtrAt p i)).lockedMm = (Leg.read s (legPtrAt p i)).lockedMm := by
    have hNwL := hVLegI.field_noWrap (by decide : Leg.lockedMmOff.toNat + 8 ≤ Leg.size.toNat)
    exact readU64_eq_of_mem_agree hNwL.2.1 fun x hx => by
      apply hMem x
      rintro (hStk | ⟨f, hf, hFx⟩)
      · have := hVLegI.1
        have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
        have := hNwL.1
        have := hx.1
        omega
      · cases List.mem_singleton.mp hf
        have := hNwL.1
        have := hNwP.1
        have := hx.1
        have := hx.2
        have h3 : (legPtrAt p i + Leg.posPnlOff).toNat ≤ x.toNat := hFx.1
        have h4 : x.toNat < (legPtrAt p i + Leg.posPnlOff).toNat + (8 : UInt64).toNat := hFx.2
        have : Leg.posPnlOff.toNat + 8 ≤ Leg.lockedMmOff.toNat ∨
            Leg.lockedMmOff.toNat + 8 ≤ Leg.posPnlOff.toNat := by decide
        have : (8 : UInt64).toNat = 8 := rfl
        omega
  have hSideI : (Leg.read t (legPtrAt p i)).side = (Leg.read s (legPtrAt p i)).side := by
    have hNwS := hVLegI.field_noWrap (by decide : Leg.sideOff.toNat + 1 ≤ Leg.size.toNat)
    change t.mem (legPtrAt p i + Leg.sideOff) = s.mem (legPtrAt p i + Leg.sideOff)
    apply hMem (legPtrAt p i + Leg.sideOff)
    rintro (hStk | ⟨f, hf, hFx⟩)
    · have := hVLegI.1
      have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
      have := hNwS.1
      omega
    · cases List.mem_singleton.mp hf
      have := hNwS.1
      have := hNwP.1
      have h3 : (legPtrAt p i + Leg.posPnlOff).toNat ≤ (legPtrAt p i + Leg.sideOff).toNat := hFx.1
      have h4 : (legPtrAt p i + Leg.sideOff).toNat < (legPtrAt p i + Leg.posPnlOff).toNat + (8 : UInt64).toNat :=
        hFx.2
      have : Leg.posPnlOff.toNat + 8 ≤ Leg.sideOff.toNat ∨ Leg.sideOff.toNat + 1 ≤ Leg.posPnlOff.toNat := by decide
      have : (8 : UInt64).toNat = 8 := rfl
      omega
  have hRawI : (Leg.read t (legPtrAt p i)).rawBasis = (Leg.read s (legPtrAt p i)).rawBasis := by
    have hNwR := hVLegI.field_noWrap (by decide : Leg.rawBasisOff.toNat + 8 ≤ Leg.size.toNat)
    exact readU64_eq_of_mem_agree hNwR.2.1 fun x hx => by
      apply hMem x
      rintro (hStk | ⟨f, hf, hFx⟩)
      · have := hVLegI.1
        have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
        have := hNwR.1
        have := hx.1
        omega
      · cases List.mem_singleton.mp hf
        have := hNwR.1
        have := hNwP.1
        have := hx.1
        have := hx.2
        have h3 : (legPtrAt p i + Leg.posPnlOff).toNat ≤ x.toNat := hFx.1
        have h4 : x.toNat < (legPtrAt p i + Leg.posPnlOff).toNat + (8 : UInt64).toNat := hFx.2
        have : Leg.posPnlOff.toNat + 8 ≤ Leg.rawBasisOff.toNat ∨
            Leg.rawBasisOff.toNat + 8 ≤ Leg.posPnlOff.toNat := by decide
        have : (8 : UInt64).toNat = 8 := rfl
        omega
  have hActI : (Leg.read t (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active := by
    have hNwA := hVLegI.field_noWrap (by decide : Leg.activeOff.toNat + 1 ≤ Leg.size.toNat)
    change t.mem (legPtrAt p i + Leg.activeOff) = s.mem (legPtrAt p i + Leg.activeOff)
    apply hMem (legPtrAt p i + Leg.activeOff)
    rintro (hStk | ⟨f, hf, hFx⟩)
    · have := hVLegI.1
      have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
      have := hNwA.1
      omega
    · cases List.mem_singleton.mp hf
      have := hNwA.1
      have := hNwP.1
      have h3 : (legPtrAt p i + Leg.posPnlOff).toNat ≤ (legPtrAt p i + Leg.activeOff).toNat := hFx.1
      have h4 : (legPtrAt p i + Leg.activeOff).toNat < (legPtrAt p i + Leg.posPnlOff).toNat + (8 : UInt64).toNat :=
        hFx.2
      have : Leg.posPnlOff.toNat + 8 ≤ Leg.activeOff.toNat ∨
          Leg.activeOff.toNat + 1 ≤ Leg.posPnlOff.toNat := by decide
      have : (8 : UInt64).toNat = 8 := rfl
      omega
  have hSum := sumPosPnl_of_other_eq hi hOther
  rw [hPnl0] at hSum
  refine ⟨?_, ?_, fun hc => ⟨fun j hj ha => ?_, fun j hj ha hr => ?_⟩⟩
  · unfold portfolioEquityState
    rw [hHdr]
    have : (0 : UInt64).toNat = 0 := rfl
    omega
  · unfold legEquityState
    rw [hHdr, hLockI, hPnl0]
    have : (0 : UInt64).toNat = 0 := rfl
    omega
  · by_cases hji : j = i
    · subst hji
      exact hPnl0
    · rw [hOther j hj hji] at ha ⊢
      exact hc.1 j hj ha
  · by_cases hji : j = i
    · subst hji
      rw [hActI] at ha
      rw [hRawI] at hr
      rw [hSideI]
      exact hc.2 j hj ha hr
    · rw [hOther j hj hji] at ha hr ⊢
      exact hc.2 j hj ha hr

theorem handleClaimResolved_step_equity
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {cpi : VerifyCpiHandler}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (bounds : AgaveTxBounds c metas signers ix)
    (run : handleClaimResolved ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
    ∃ after : ChainAcct, (commitTx c metas signers post).accts pKey = some after ∧
      (after = pre ∨
        ∃ (hM3 : 3 ≤ metas.length) (i : Nat) (_ : i < 8),
          pKey = (metas.get ⟨2, by omega⟩).key ∧
          let mkt := mktOf (c.acctOrEmpty (metas.get ⟨1, by omega⟩).key)
          let pay := TypedTradeAndLiqSpecs.resolvedPayout mkt (legOf pre i)
          mkt.status = STATUS_RESOLVED ∧
          portfolioEquity after + (legOf pre i).posPnl.toNat = portfolioEquity pre + pay ∧
          legEquity after i + (legOf pre i).posPnl.toNat = legEquity pre i + pay ∧
          (PortfolioInactiveZeroPnl pre → PortfolioInactiveZeroPnl after)) := by
  obtain ⟨u, cert⟩ := handleClaimResolved_cert w bounds run
  by_cases hTgt : pKey = u.b.key 2
  · obtain ⟨after, hLk, _, hMktPre, hEqPre, hLegsPre, hLegEqPre, hCleanPre,
      hEqPost, hLegEqPost, hCleanPost⟩ := dmp_target_readback u cert lookup hTgt
    have hRun := run
    unfold handleClaimResolved at hRun
    obtain ⟨⟨dex, mkt, pfl, slice, prog⟩, parsed, parse, h⟩ := (bind_ok_iff ..).mp hRun
    dsimp only at h
    obtain ⟨_, s1, check, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, s2, md, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, s3, pd, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨u', e1, e2, e3, e4, e5, e6, e7, e8⟩ := dmp_prefix cpi bounds parse check md pd
    subst dex mkt pfl prog parsed s1 s2 s3
    have pf := u'.pf
    have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId cpi
      (k := 2048) (by decide)
    obtain ⟨st, sSt, hStLd, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨rfl, rfl⟩ := (loadU8_ok_iff ..).mp hStLd
    obtain ⟨hStEqB, h⟩ := SvmPeel.bind_require_ok h
    obtain ⟨mid, _, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨slotIdx, sFind, hFind, h⟩ := (bind_ok_iff ..).mp h
    have hSFind : sFind = serializeTxWithCpi c metas signers ix w.progId cpi := (findLegLoop_spec (h := hFind)).1
    subst sFind
    obtain ⟨hIdxB, h⟩ := SvmPeel.bind_require_ok h
    have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIdxB)
    svm_symexec h
    obtain ⟨pay, beforePay, payout, h⟩ := KernelSpecs.do_if_val_jp_ok h
    have factored : (ResolvedClaimCreditStep (AccountView.dataPtr (u'.b.slotPtr 0))
        (AccountView.dataPtr (u'.b.slotPtr 1)) (AccountView.dataPtr (u'.b.slotPtr 2)) pay
        ((serializeTxWithCpi c metas signers ix w.progId cpi).readU64
          (legPtrAt (AccountView.dataPtr (u'.b.slotPtr 2)) slotIdx + Leg.posPnlOff)) >>= fun _ => do
        Leg.set_posPnl (legPtrAt (AccountView.dataPtr (u'.b.slotPtr 2)) slotIdx) 0
        freeLegIfEmpty (AccountView.dataPtr (u'.b.slotPtr 2)) slotIdx
        sweepResolvedDust (AccountView.dataPtr (u'.b.slotPtr 0))
          (AccountView.dataPtr (u'.b.slotPtr 1))) beforePay = .ok () post := by
      by_cases paid : pay > 0
      all_goals by_cases pos : ((serializeTxWithCpi c metas signers ix w.progId cpi).readU64
        (legPtrAt (AccountView.dataPtr (u'.b.slotPtr 2)) slotIdx + Leg.posPnlOff) > 0)
      all_goals simpa only [ResolvedClaimCreditStep, paid, pos, ↓reduceIte, bind_assoc, pure_bind] using h
    obtain ⟨_, beforeZero, credit, h⟩ := (bind_ok_iff ..).mp factored
    obtain ⟨_, afterZero, zero, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, afterFree, free, sweep⟩ := (bind_ok_iff ..).mp h
    have hPreMem : MemStackOr u.b.sPre (serializeTxWithCpi c metas signers ix w.progId cpi) (fun _ => False) :=
      fun x _ => congrFun (serializeTxWithCpi_mem c metas signers ix w.progId cpi) x
    have hPayInfo : MemStackOr (serializeTxWithCpi c metas signers ix w.progId cpi) beforePay (fun _ => False) ∧
        pay.toNat = TypedTradeAndLiqSpecs.resolvedPayout
          (Market.read (serializeTxWithCpi c metas signers ix w.progId cpi) (u'.b.dataPtr 1))
          (Leg.read (serializeTxWithCpi c metas signers ix w.progId cpi) (legPtrAt (u'.b.dataPtr 2) slotIdx)) := by
      split at payout
      · rename_i hZ
        obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp payout
        refine ⟨MemStackOr.refl _ _, ?_⟩
        rcases (Bool.or_eq_true ..).mp hZ with hDen | hPnl
        · have hD0 : (Market.read (serializeTxWithCpi c metas signers ix w.progId cpi)
              (u'.b.dataPtr 1)).resolvedDen = 0 :=
            beq_iff_eq.mp hDen
          simp only [TypedTradeAndLiqSpecs.resolvedPayout, hD0, UInt64.toNat_zero, Nat.div_zero]
        · have hP0 : (Leg.read (serializeTxWithCpi c metas signers ix w.progId cpi)
              (legPtrAt (u'.b.dataPtr 2) slotIdx)).posPnl = 0 :=
            beq_iff_eq.mp hPnl
          simp only [TypedTradeAndLiqSpecs.resolvedPayout, hP0, UInt64.toNat_zero, Nat.zero_mul, Nat.zero_div]
      · have hM := mulDiv64_step (room.mono (by omega)) payout
        exact ⟨hM.2.2.2.1, hM.2.1⟩
    have hBefToPre := hPreMem.trans_same hPayInfo.1
    have hEBef := equity_eq_of_memStackOr pf.vp hi hBefToPre (fun _ _ b => b)
    have hECr := resolvedClaimCredit_equity pf credit
    have hEZ := leg_set_posPnl_zero_equity pf.vp hi zero
    have hEFr := freeLegIfEmpty_equity pf hi free
    have hESw := equity_eq_of_memStackOr pf.vp hi (sweepResolvedDust_frame pf sweep)
      (fun x hx hIn => hIn.elim
        (fun hD => not_inSpan_of_spansDisjoint pf.dp hx (inFieldSpans_inSpan pf.vd (by decide) hD))
        (fun hM => not_inSpan_of_spansDisjoint pf.mp hx (inFieldSpans_inSpan pf.vm (by decide) hM)))
    have hMPreCpi := Market.read_eq_of_memStackOr pf.vm hPreMem (fun _ _ b => b)
    have hPPreCpi := equity_eq_of_memStackOr pf.vp hi hPreMem (fun _ _ b => b)
    have hU1 : u'.b.dataPtr 1 = u.b.dataPtr 1 := rfl
    have hU2 : u'.b.dataPtr 2 = u.b.dataPtr 2 := rfl
    have hIdxOf : UInt64.ofNat slotIdx.toNat = slotIdx := UInt64.ofNat_toNat
    have hLeg0 : legOf pre slotIdx.toNat =
        Leg.read (serializeTxWithCpi c metas signers ix w.progId cpi) (legPtrAt (u'.b.dataPtr 2) slotIdx) := by
      rw [hLegsPre slotIdx.toNat hi, hIdxOf, ← hU2, hPPreCpi.2.1 slotIdx hi]
    have hPayEq : pay.toNat = TypedTradeAndLiqSpecs.resolvedPayout (mktOf (u.b.acct 1)) (legOf pre slotIdx.toNat) := by
      rw [hPayInfo.2, hMPreCpi, hU1, ← hMktPre, hLeg0]
    have hPnlBef : (Leg.read beforeZero (legPtrAt (u'.b.dataPtr 2) slotIdx)).posPnl =
        (legOf pre slotIdx.toNat).posPnl := by
      have hCrLegs : ∀ j : UInt64, j.toNat < 8 →
          Leg.read beforeZero (legPtrAt (u'.b.dataPtr 2) j) = Leg.read beforePay (legPtrAt (u'.b.dataPtr 2) j) := by
        intro j hj
        unfold ResolvedClaimCreditStep at credit
        let sCpi := serializeTxWithCpi c metas signers ix w.progId cpi
        have hSubL : ∀ {s1 : SvmState},
            ((if sCpi.readU64 (legPtrAt (u'.b.dataPtr 2) slotIdx + Leg.posPnlOff) > 0
              then Market.sub_totalPosPnl (u'.b.dataPtr 1)
                (sCpi.readU64 (legPtrAt (u'.b.dataPtr 2) slotIdx + Leg.posPnlOff)) >>= fun _ => pure ()
              else pure ()) s1 = .ok () beforeZero) →
            Leg.read beforeZero (legPtrAt (u'.b.dataPtr 2) j) = Leg.read s1 (legPtrAt (u'.b.dataPtr 2) j) := by
          intro s1 h2
          by_cases hp : sCpi.readU64 (legPtrAt (u'.b.dataPtr 2) slotIdx + Leg.posPnlOff) > 0
          · rw [ite_eq_left hp] at h2
            obtain ⟨_, u0, hSub, hP⟩ := (bind_ok_iff ..).mp h2
            obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hP
            exact (equity_eq_of_memStackOr pf.vp hj (subU64_mem pf.vm (by decide) hSub)
              (fun x hx hIn => not_inSpan_of_spansDisjoint pf.mp hx
                (inFieldSpans_inSpan pf.vm (by decide) hIn))).2.1 j hj
          · rw [ite_eq_right hp] at h2
            obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h2
            rfl
        by_cases hp : pay > 0
        · rw [ite_eq_left hp] at credit
          obtain ⟨_, v1, h1, credit⟩ := (bind_ok_iff ..).mp credit
          obtain ⟨_, v2, h2, credit⟩ := (bind_ok_iff ..).mp credit
          obtain ⟨_, v3, h3, credit⟩ := (bind_ok_iff ..).mp credit
          obtain ⟨_, v4, h4, hTail⟩ := (bind_ok_iff ..).mp credit
          have l1 := (equity_eq_of_memStackOr pf.vp hj (subU64_mem pf.vm (by decide) h1)
            (fun x hx hIn => not_inSpan_of_spansDisjoint pf.mp hx (inFieldSpans_inSpan pf.vm (by decide) hIn))).2.1 j hj
          have l2 := (equity_eq_of_memStackOr pf.vp hj (subU64_mem pf.vd (by decide) h2)
            (fun x hx hIn => not_inSpan_of_spansDisjoint pf.dp hx (inFieldSpans_inSpan pf.vd (by decide) hIn))).2.1 j hj
          have l3 := add_capital_legs_eq pf.vp h3 j hj
          have l4 := (equity_eq_of_memStackOr pf.vp hj (addU64_mem pf.vd (by decide) h4)
            (fun x hx hIn => not_inSpan_of_spansDisjoint pf.dp hx (inFieldSpans_inSpan pf.vd (by decide) hIn))).2.1 j hj
          exact (hSubL hTail).trans (l4.trans (l3.trans (l2.trans l1)))
        · rw [ite_eq_right hp] at credit
          exact hSubL credit
      rw [hCrLegs slotIdx hi, hEBef.2.1 slotIdx hi, hU2, ← hIdxOf, ← hLegsPre slotIdx.toNat hi, hIdxOf]
    have hStatus : (mktOf (u.b.acct 1)).status = STATUS_RESOLVED := by
      rw [hMktPre, ← hU1, ← hMPreCpi]
      exact beq_iff_eq.mp hStEqB
    have hFrClean := freeLegIfEmpty_preserves_clean pf hi free
    have hMkt1Eq : c.acctOrEmpty (metas.get ⟨1, Nat.lt_of_lt_of_le (by decide) u.b.hLen⟩).key = u.b.acct 1 := rfl
    refine ⟨after, hLk, Or.inr ⟨u.b.hLen, slotIdx.toNat, hi, hTgt, hStatus, ?_, ?_, fun hc => ?_⟩⟩
    · rw [hEqPost, ← hU2, hESw.2.2.1, hEFr.1, hMkt1Eq, ← hPayEq, hEqPre, ← hU2, ← hEBef.2.2.1, ← hECr.1, ← hPnlBef]
      exact hEZ.1
    · rw [hLegEqPost slotIdx.toNat hi, hIdxOf, ← hU2, hESw.2.2.2, hEFr.2.1, hMkt1Eq, ← hPayEq,
        hLegEqPre slotIdx.toNat hi, hIdxOf, ← hU2, ← hEBef.2.2.2, ← hECr.2.1 slotIdx hi, ← hPnlBef]
      exact hEZ.2.1
    · exact hCleanPost.mpr (hU2 ▸
        (hFrClean (hEZ.2.2 (hECr.2.2 ((hCleanPre.mp hc).of_legs_eq (hU2 ▸ hEBef.2.1))))).of_legs_eq hESw.2.1)
  · exact ⟨pre, dmp_non_target_stutter u cert hOpen lookup hTgt, Or.inl rfl⟩

#print axioms handleClaimResolved_step_equity
end Percolator.Verify.TypedOpenStepClaimTx

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepClaimTx."
