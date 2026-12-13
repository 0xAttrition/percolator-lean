import Percolator.Verify.TypedRewardDbBurnInv

/-!
Branch-level execution lemmas for `op2` (`handleSubmitBid`): fresh receipt initialization,
`tokenTransferChecked` under `defaultCpiHandler`, and the final bid-credit stores.
-/
namespace Percolator.Verify.TypedRewardDbOp2Tail

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.SvmPeel
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedRewardCompiledTrace
open Percolator.Verify.TypedRewardFullTrace
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbCpiInv

private theorem pubkeyCopy_read2 {dst src : Ptr} {s t : SvmState}
    (hDisj : spansDisjoint dst 32 src 32)
    (hd : dst.toNat + 32 ≤ 2 ^ 64) (hs : src.toNat + 32 ≤ 2 ^ 64)
    (run : pubkeyCopy dst src s = .ok () t) :
    readPubkey t dst = readPubkey s src := by
  have heq := (pubkeyCopy_ok_iff dst src s t hDisj hd hs).mp run
  rw [heq]
  exact readPubkey_writePubkey_same s dst (readPubkey s src) hd

private theorem zeroWords_meta (k : Nat) :
    ∀ (n p o : UInt64) (x y : SvmState), n.toNat = k →
      CPI.zeroWords p o n x = .ok () y →
      y.cpiHandler = x.cpiHandler ∧ y.callerSlotPrivileges = x.callerSlotPrivileges := by
  induction k with
  | zero =>
    intro n p o x y hn h
    have h0 : n = 0 := UInt64.toNat_inj.mp (by
      rw [hn]
      rfl)
    unfold CPI.zeroWords at h
    rw [h0] at h
    cases h
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro n p o x y hn h
    have hne : (n == 0) = false := by
      cases hq : (n == 0) with
      | false => rfl
      | true =>
        have h0 : n = 0 := eq_of_beq hq
        rw [h0] at hn
        have h0n : (0 : UInt64).toNat = 0 := rfl
        omega
    unfold CPI.zeroWords at h
    split at h
    · rename_i htr
      rw [hne] at htr
      exact absurd htr (by decide)
    · obtain ⟨_, m, hs, hrest⟩ := (bind_ok_iff ..).mp h
      unfold storeU64 rawStoreU64 at hs
      cases hs
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hsub : (n - 1).toNat = k := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
        omega
      exact ih (n - 1) p (o + 8) (x.writeU64 (p + o) 0) y hsub hrest

/-- Fresh receipt initialization writes only `rc.dataPtr + [0..120)` and establishes all binding
fields and `amount = 0`. -/
theorem freshReceipt_spec {cfg ep rc bidder : AccountView} {epId : UInt64} {s t : SvmState}
    (rcV : SpanValid rc.dataPtr 120)
    (ckV : SpanValid cfg.keyPtr 32) (ekV : SpanValid ep.keyPtr 32)
    (dCK : spansDisjoint rc.dataPtr 120 cfg.keyPtr 32)
    (dEK : spansDisjoint rc.dataPtr 120 ep.keyPtr 32)
    (run : (do
      zeroWords rc.dataPtr 0 (BidOff.size >>> 3)
      storeU32 rc.dataPtr BidOff.magic MAGIC_BID
      pubkeyCopy (rc.dataPtr + BidOff.cfg) cfg.keyPtr
      pubkeyCopy (rc.dataPtr + BidOff.epochAcc) ep.keyPtr
      pubkeyCopy (rc.dataPtr + BidOff.bidder) bidder.keyPtr
      storeU64 rc.dataPtr BidOff.epochId epId) s = .ok () t) :
    MemStackOr s t (inSpan rc.dataPtr 120) ∧
    StackStep s t 0 ∧
    (t.cpiHandler = s.cpiHandler ∧ t.callerSlotPrivileges = s.callerSlotPrivileges) ∧
    t.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_BID ∧
    readPubkey t (rc.dataPtr + BidOff.cfg) = readPubkey s cfg.keyPtr ∧
    readPubkey t (rc.dataPtr + BidOff.epochAcc) = readPubkey s ep.keyPtr ∧
    t.readU64 (rc.dataPtr + BidOff.epochId) = epId ∧
    t.readU64 (rc.dataPtr + BidOff.amount) = 0 := by
  svm_symexec run
  have hZero := congrArg BidReceiptWords.amount (BidReceiptWords.zeroWords_read rc.dataPtr rcV hzero)
  have hAmt : t.readU64 (rc.dataPtr + BidOff.amount) = 0 := by
    have hEq : t.readU64 (rc.dataPtr + BidOff.amount) = s₁.readU64 (rc.dataPtr + BidOff.amount) := by
      svm_pres_close
    exact hEq.trans hZero
  have hCfg1 : readPubkey s₃ (rc.dataPtr + BidOff.cfg) = readPubkey s₂ cfg.keyPtr := by
    have h1 := rcV.field_noWrap (off := BidOff.cfg) (w := 32) (by decide)
    apply pubkeyCopy_read2 _ h1.2.1 (Nat.le_of_lt ckV.2) hcopy
    unfold spansDisjoint at dCK ⊢
    have h120 : (120 : UInt64).toNat = 120 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h8 : (BidOff.cfg : UInt64).toNat = 8 := rfl
    rw [h1.1, h8]
    omega
  have hCfg0 : readPubkey s₂ cfg.keyPtr = readPubkey s cfg.keyPtr := by svm_pres_close
  have hCfgT : readPubkey t (rc.dataPtr + BidOff.cfg) = readPubkey s₃ (rc.dataPtr + BidOff.cfg) := by
    svm_pres_close
  have hEp1 : readPubkey s₄ (rc.dataPtr + BidOff.epochAcc) = readPubkey s₃ ep.keyPtr := by
    have h1 := rcV.field_noWrap (off := BidOff.epochAcc) (w := 32) (by decide)
    apply pubkeyCopy_read2 _ h1.2.1 (Nat.le_of_lt ekV.2) hcopy_1
    unfold spansDisjoint at dEK ⊢
    have h120 : (120 : UInt64).toNat = 120 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h40 : (BidOff.epochAcc : UInt64).toNat = 40 := rfl
    rw [h1.1, h40]
    omega
  have hEp0 : readPubkey s₃ ep.keyPtr = readPubkey s ep.keyPtr := by svm_pres_close
  have hEpT : readPubkey t (rc.dataPtr + BidOff.epochAcc) =
      readPubkey s₄ (rc.dataPtr + BidOff.epochAcc) := by svm_pres_close
  have hHd : t.cpiHandler = s.cpiHandler ∧ t.callerSlotPrivileges = s.callerSlotPrivileges := by
    have hz := zeroWords_meta _ _ _ _ _ _ rfl hzero
    have hc (a b : Ptr) (x y : SvmState) (h : pubkeyCopy a b x = .ok () y) :
        y.cpiHandler = x.cpiHandler ∧ y.callerSlotPrivileges = x.callerSlotPrivileges := by
      unfold pubkeyCopy rawLoadU64 rawStoreU64 at h
      cases h
      exact ⟨rfl, rfl⟩
    have e3 := hc _ _ _ _ hcopy
    have e4 := hc _ _ _ _ hcopy_1
    have e5 := hc _ _ _ _ hcopy_2
    have e2 : s₂.cpiHandler = s₁.cpiHandler ∧ s₂.callerSlotPrivileges = s₁.callerSlotPrivileges := by
      subst s₂
      exact ⟨rfl, rfl⟩
    have e6 : t.cpiHandler = s₅.cpiHandler ∧ t.callerSlotPrivileges = s₅.callerSlotPrivileges := by
      subst t
      exact ⟨rfl, rfl⟩
    exact ⟨e6.1.trans (e5.1.trans (e4.1.trans (e3.1.trans (e2.1.trans hz.1)))),
      e6.2.trans (e5.2.trans (e4.2.trans (e3.2.trans (e2.2.trans hz.2))))⟩
  refine ⟨by svm_pres_close, by svm_pres_close, hHd, by svm_pres_close,
    hCfgT.trans (hCfg1.trans hCfg0), hEpT.trans (hEp1.trans hEp0), by svm_pres_close, hAmt⟩

/-- Bid credit tail: executes the SPL transfer (excluding Token-2022 under `defaultCpiHandler`)
and writes `ep.totalBids` and `rc.amount` with the exact received escrow delta. -/
theorem bidCreditTail_default_ok {progId : Pubkey}
    {cfg ep rc bidder src esc mint tok : AccountView} {amount epId : UInt64} {s t : SvmState}
    (room : StackRoom s 377)
    (hHand : s.cpiHandler = defaultCpiHandler)
    (hTokId : accKey s tok = splTokenProgId ∨ accKey s tok = splToken2022ProgId)
    (hTokLo : ACC_MEM_LO.toNat ≤ tok.toNat) (hTokNW : tok.toNat + 88 < 2 ^ 64)
    (hSrcLo : ACC_MEM_LO.toNat ≤ src.toNat)
    (hSrcNW : src.toNat + 88 + (s.readU64 (src + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hEscLo : ACC_MEM_LO.toNat ≤ esc.toNat)
    (hEscNW : esc.toNat + 88 + (s.readU64 (esc + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64)
    (hBidLo : ACC_MEM_LO.toNat ≤ bidder.toNat) (hBidNW : bidder.toNat + 88 < 2 ^ 64)
    (hDistinct : accKey s src ≠ accKey s esc)
    (hSlotsDisj : spansDisjoint src 253 esc 253)
    (hEpLo : ACC_MEM_LO.toNat ≤ ep.dataPtr.toNat)
    (hRcLo : ACC_MEM_LO.toNat ≤ rc.dataPtr.toNat)
    (epV : SpanValid ep.dataPtr 112) (rcV : SpanValid rc.dataPtr 120)
    (dEpRc : spansDisjoint ep.dataPtr 112 rc.dataPtr 120)
    (dEpEsc : spansDisjoint ep.dataPtr 112 (esc.dataPtr + 64) 8)
    (dRcEsc : spansDisjoint rc.dataPtr 120 (esc.dataPtr + 64) 8)
    (dEpXfer : ∀ x, inSpanNat (ep.dataPtr + EpochOff.totalBids) 8 x →
      ¬ SplTokenSpecs.SplTransferFootprintGen src esc x)
    (dRcXfer : ∀ x, inSpanNat (rc.dataPtr + BidOff.amount) 8 x →
      ¬ SplTokenSpecs.SplTransferFootprintGen src esc x)
    (run : bidCreditTail cfg ep rc bidder src esc mint tok amount epId s = .ok () t) :
    accOwner s src = splTokenProgId ∧
    (splOwner s src = accKey s bidder ∨ s.readU32 (src.dataPtr + 72) = 1) ∧
    SplTokenSpecs.accCallerWritable s esc = true ∧
    s.readU64 (src + ABI.accDataLenOffset) = 165 ∧
    s.readU64 (esc + ABI.accDataLenOffset) = 165 ∧
    (splBalance s esc).toNat < (splBalance t esc).toNat ∧
    (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat =
      (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
        ((splBalance t esc).toNat - (splBalance s esc).toNat) ∧
    (t.readU64 (rc.dataPtr + BidOff.amount)).toNat =
      (s.readU64 (rc.dataPtr + BidOff.amount)).toNat +
        ((splBalance t esc).toNat - (splBalance s esc).toNat) ∧
    (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ SplTokenSpecs.SplTransferFootprintGen src esc x →
      ¬ inSpan (ep.dataPtr + EpochOff.totalBids) 8 x →
      ¬ inSpan (rc.dataPtr + BidOff.amount) 8 x →
      t.mem x = s.mem x) := by
  obtain ⟨z, rec, newTot, newRec, hXfer, hRecSub, hRecPos, hTotNat, hAmtNat, _, hTMem⟩ :=
    bidCreditTail_spec run
  have hHiAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hMems : ∀ a ∈ [src, mint, esc, bidder], WireAuto.CpiBufAuto.inAccMem a 88 := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  rcases hTokId with hSpl | h22
  · have hPol := defaultCpiHandler_satisfies_cpiPolicyAgave progId
    have hSpLo : 376 ≤ s.stackSp.toNat := by
      have := room.1
      omega
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hAuthSrc, _, _, _, _, _, _, _, _, _, _,
      hEscWrt, _, hXMem, _, hSrcOwn, _, hSrcLen, hEscLen, _, _⟩ :=
      SplTokenSpecs.tokenTransferChecked_general_ok hPol hHand hSpLo
        room.2 hTokLo hTokNW hSpl hSrcLo hSrcNW hEscLo hEscNW hMintLo hMintNW hBidLo hBidNW
        hDistinct hSlotsDisj hXfer
    have hEpFld := epV.field_noWrap (off := EpochOff.totalBids) (w := 8) (by decide)
    have hRcFld := rcV.field_noWrap (off := BidOff.amount) (w := 8) (by decide)
    have hTailMem : ∀ x : Ptr, ¬ inSpan (ep.dataPtr + EpochOff.totalBids) 8 x →
        ¬ inSpan (rc.dataPtr + BidOff.amount) 8 x → t.mem x = z.mem x := by
      intro x h1 h2
      rw [congrFun hTMem x, mem_writeU64_outside_span _ _ _ _ hRcFld.2.1 h2,
        mem_writeU64_outside_span _ _ _ _ hEpFld.2.1 h1]
    have h88e : (esc + 88).toNat = esc.toNat + 88 := by
      have : (88 : UInt64).toNat = 88 := rfl
      rw [u64_add_toNat_noWrap (by omega), this]
    have h64e : (esc.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 := by
      have : (64 : UInt64).toNat = 64 := rfl
      change ((esc + 88) + 64).toNat + 8 ≤ 2 ^ 64
      rw [u64_add_toNat_noWrap (by omega), h88e, this]
      omega
    have hEscUnch : splBalance t esc = splBalance z esc := by
      apply readU64_eq_of_mem_agree h64e
      intro x hx
      unfold inSpanNat at hx
      apply hTailMem x
      · intro hin
        unfold inSpan at hin
        unfold spansDisjoint at dEpEsc
        have h112 : (112 : UInt64).toNat = 112 := rfl
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have h64 : (EpochOff.totalBids : UInt64).toNat = 64 := rfl
        rw [hEpFld.1, h64] at hin
        omega
      · intro hin
        unfold inSpan at hin
        unfold spansDisjoint at dRcEsc
        have h120 : (120 : UInt64).toNat = 120 := rfl
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have h112 : (BidOff.amount : UInt64).toNat = 112 := rfl
        rw [hRcFld.1, h112] at hin
        omega
    have hDisjER : spansDisjoint (rc.dataPtr + BidOff.amount) 8
        (ep.dataPtr + EpochOff.totalBids) 8 := by
      unfold spansDisjoint at dEpRc ⊢
      have h112 : (112 : UInt64).toNat = 112 := rfl
      have h120 : (120 : UInt64).toNat = 120 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have h64 : (EpochOff.totalBids : UInt64).toNat = 64 := rfl
      have h112b : (BidOff.amount : UInt64).toNat = 112 := rfl
      rw [hEpFld.1, hRcFld.1, h64, h112b]
      omega
    have hTotEq : t.readU64 (ep.dataPtr + EpochOff.totalBids) = newTot := by
      rw [readU64_eq_of_mem_eq (fun _ _ => congrFun hTMem _),
        readU64_writeU64_disjoint_span _ _ _ _ hRcFld.2.1 hEpFld.2.1 hDisjER,
        SvmState.readU64_writeU64_same]
    have hAmtEq : t.readU64 (rc.dataPtr + BidOff.amount) = newRec := by
      rw [readU64_eq_of_mem_eq (fun _ _ => congrFun hTMem _), SvmState.readU64_writeU64_same]
    have hEpPre : z.readU64 (ep.dataPtr + EpochOff.totalBids) =
        s.readU64 (ep.dataPtr + EpochOff.totalBids) := by
      apply readU64_eq_of_mem_agree hEpFld.2.1
      intro x hx
      apply hXMem x _ (dEpXfer x hx)
      unfold inSpanNat at hx
      rw [hEpFld.1] at hx
      omega
    have hRcPre : z.readU64 (rc.dataPtr + BidOff.amount) =
        s.readU64 (rc.dataPtr + BidOff.amount) := by
      apply readU64_eq_of_mem_agree hRcFld.2.1
      intro x hx
      apply hXMem x _ (dRcXfer x hx)
      unfold inSpanNat at hx
      rw [hRcFld.1] at hx
      omega
    refine ⟨hSrcOwn, hAuthSrc, hEscWrt, hSrcLen, hEscLen, ?_, ?_, ?_, ?_⟩
    · rw [hEscUnch]
      omega
    · rw [hTotEq, hTotNat, hEpPre, hEscUnch, hRecSub]
    · rw [hAmtEq, hAmtNat, hRcPre, hEscUnch, hRecSub]
    · intro x hx hNx hNe hNr
      exact (hTailMem x hNe hNr).trans (hXMem x hx hNx)
  · exact False.elim (tokenTransferChecked_not_2022 room hTokLo hTokNW hMems hHand h22 hXfer)

end Percolator.Verify.TypedRewardDbOp2Tail

#print axioms Percolator.Verify.TypedRewardDbOp2Tail.freshReceipt_spec
#print axioms Percolator.Verify.TypedRewardDbOp2Tail.bidCreditTail_default_ok
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbOp2Tail."
