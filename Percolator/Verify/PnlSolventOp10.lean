/-
  Percolator.Verify.PnlSolventOp10
  Chain-Level P&L-Solvency & Leg-Coherence Preservation for Compiled `Op 10` (`Program.handleRefreshLeg`).
  Handles both branches (`optFlag == 2` bankrupt probe and `optFlag == 0` settle + `freeLegIfEmpty`).
  Strictly pure Lean 4 Core (`[propext, Classical.choice, Quot.sound]`, 0 warnings).
-/
import Percolator.Verify.PnlSolventKernels

namespace Percolator.Verify.PnlSolventOp10

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.ChainPnlSolvent Percolator.Verify.PnlSolventKernels
open Percolator.Verify.ProofC_WindDownLiveness hiding legSideRawBasis isLiveDexPflBool isLiveDexPflBool_eq_true_iff svmLegSideRaw

/-! ### 1. Compact SVM & Slot Coherence Helpers -/

private abbrev opData (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (j : Nat) : Ptr :=
  AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)

private abbrev Leg5Eq (fData : Ptr) (s s' : SvmState) (j : Nat) : Prop :=
  let lp := Program.legPtrAt fData (UInt64.ofNat j)
  s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧ s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
  readPubkey s' (lp + LegOff.market) = readPubkey s (lp + LegOff.market) ∧
  s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧ s'.readU64 (lp + LegOff.entryK) = s.readU64 (lp + LegOff.entryK)

private theorem ofNat_lt8 {j : Nat} (hj : j < 8) : (UInt64.ofNat j).toNat < 8 := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj

private theorem fSpan_disj {a b wa wb : UInt64} (h : a.toNat + wa.toNat ≤ b.toNat ∨ b.toNat + wb.toNat ≤ a.toNat) :
    ({ off := a, size := wa } : FieldSpan).disjoint { off := b, size := wb } = true := by
  simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq]
  change a.toNat + wa.toNat ≤ b.toNat ∨ b.toNat + wb.toNat ≤ a.toNat; exact h

private theorem raw_step_1 {s s' r r' u u' : Nat} (h0 : r = s) (hSum : s' + u = s + u') (hD : r' + u = r + u') : r' = s' := by omega

private theorem slack_step_1 {a a' b b' p p' qPos qNeg qPos' qNeg' uL uL' uS uS' : Int}
    (h0 : qPos + a + b ≥ qNeg) (hq : qPos - qNeg = p) (hq' : qPos' - qNeg' = p')
    (hu : a' - uL' = a - uL) (hv : b' - uS' = b - uS) (hs : p' + uL' + uS' ≥ p + uL + uS) : qPos' + a' + b' ≥ qNeg' := by omega

private theorem leg5_of_mem_fields {fData : Ptr} {s s' : SvmState} (hf : PflPtrValid fData) {j : Nat} (hj : j < 8)
    (hMem : ∀ o w : UInt64, o.toNat + w.toNat ≤ 64 → (o.toNat + w.toNat ≤ 2 ∨ (16 ≤ o.toNat ∧ o.toNat + w.toNat ≤ 64)) →
      ∀ x, inSpan (Program.legPtrAt fData (UInt64.ofNat j) + o) w x → s'.mem x = s.mem x) : Leg5Eq fData s s' j := by
  have hLpV := legPtrAt_spanValid hf (ofNat_lt8 hj)
  have hIn1 : ∀ {o : UInt64}, o.toNat + 1 ≤ PflOff.legStride.toNat →
      inSpan (Program.legPtrAt fData (UInt64.ofNat j) + o) 1 (Program.legPtrAt fData (UInt64.ofNat j) + o) := fun {o} ho =>
    ⟨Nat.le_refl _, by have := (hLpV.off_noWrap (off := o) (w := 1) ho (by decide)).2.1; rw [show (1 : UInt64).toNat = 1 from rfl]; omega⟩
  exact ⟨hMem LegOff.active 1 (by decide) (Or.inl (by decide)) _ (hIn1 (by decide)),
    hMem LegOff.side 1 (by decide) (Or.inl (by decide)) _ (hIn1 (by decide)),
    readPubkey_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1 (hMem LegOff.market 32 (by decide) (Or.inr ⟨by decide, by decide⟩)),
    readU64_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1 (hMem LegOff.rawBasis 8 (by decide) (Or.inr ⟨by decide, by decide⟩)),
    readU64_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.entryK) (w := 8) (by decide) (by decide)).2.1 (hMem LegOff.entryK 8 (by decide) (Or.inr ⟨by decide, by decide⟩))⟩

private theorem freeLegIfEmpty_preserves_pnl {fData slotIdx : Ptr} {s s' : SvmState} (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hFree : Program.freeLegIfEmpty fData slotIdx s = .ok () s') :
    (∀ mktK sd, svmPflSideRaw mktK sd fData s' = svmPflSideRaw mktK sd fData s) ∧
    (∀ mktK sd kSide, svmPflSideUnreal mktK sd kSide fData s' = svmPflSideUnreal mktK sd kSide fData s) ∧
    (∀ mktK, SvmPflMktCoherent mktK fData s → SvmPflMktCoherent mktK fData s') := by
  have hSpec := kernel_freeLegIfEmpty_spec fData slotIdx s s' hf hIdx hFree; have hSt := kernel_freeLegIfEmpty_state fData slotIdx s s' hf hIdx hFree; have hU : UInt64.ofNat slotIdx.toNat = slotIdx := UInt64.ofNat_toNat
  have hOth : ∀ j < 8, j ≠ slotIdx.toNat → Leg5Eq fData s s' j := fun j hj hne => leg5_of_mem_fields hf hj fun _ _ how _ x hx => hSpec.1 x fun hfIn =>
    not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hf (ofNat_lt8 hj) hIdx (fun e => hne (by rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]))).symm ((legPtrAt_spanValid hf (ofNat_lt8 hj)).inSpan_sub (by have : PflOff.legStride.toNat = 104 := rfl; omega) hx) hfIn
  rcases hSt with rfl | ⟨hFl, hRw0, hAct0⟩
  · exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ h => h⟩
  · refine ⟨fun mktK sd => sumN_congr _ _ 8 fun j hj => ?_, fun mktK sd kSide => svmPflSideUnreal_congr fun j hj => ?_, fun mktK hCoh j hj hAct hMkt => ?_⟩
    · by_cases hjs : j = slotIdx.toNat; · subst hjs; unfold svmLegSideRaw ProofC_WindDownLiveness.svmLegSideRaw; dsimp only; rw [hU, hAct0, hRw0]; simp [hFl]
      · obtain ⟨h1, h2, h3, h4, _⟩ := hOth j hj hjs; unfold svmLegSideRaw ProofC_WindDownLiveness.svmLegSideRaw; dsimp only; rw [h1, h2, h3, h4]
    · by_cases hjs : j = slotIdx.toNat; · subst hjs; unfold svmLegSideUnreal; dsimp only; rw [hU, hAct0, hRw0]; simp [hFl]
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hOth j hj hjs; unfold svmLegSideUnreal; dsimp only; rw [h1, h2, h3, h4, h5]
    · by_cases hjs : j = slotIdx.toNat; · subst hjs; rw [hU, hAct0] at hAct; exact absurd rfl hAct
      · obtain ⟨h1, h2, h3, h4, _⟩ := hOth j hj hjs; rw [h2, h4]; exact hCoh j hj (by rwa [← h1]) (by rwa [← h3])

private theorem txSlot_legOff_eq' {fData : Ptr} (hf : PflPtrValid fData) {j : Nat} (hj : j < 8) {o : UInt64} (ho : o.toNat < 104) :
    Program.legPtrAt fData (UInt64.ofNat j) + o = fData + UInt64.ofNat (legOffNat j + o.toNat) := by
  have hHdrP : PflOff.headerSize.toNat = 144 := rfl; have hStrP : PflOff.legStride.toNat = 104 := rfl
  have hSzP : PflOff.size.toNat = 976 := rfl; have hf2 : fData.toNat + 976 < 2 ^ 64 := by have := hf.2; rw [hSzP] at this; exact this
  apply UInt64.toNat_inj.mp
  have hLpE : (Program.legPtrAt fData (UInt64.ofNat j)).toNat = fData.toNat + 144 + j * 104 := by
    unfold Program.legPtrAt
    have hm1 : (UInt64.ofNat j * PflOff.legStride).toNat = j * 104 := by rw [UInt64.toNat_mul, UInt64.toNat_ofNat', hStrP, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [u64_add_toNat_noWrap (by rw [u64_add_toNat_noWrap (by rw [hHdrP]; omega), hm1, hHdrP]; omega), u64_add_toNat_noWrap (by rw [hHdrP]; omega), hm1, hHdrP]
  rw [u64_add_toNat_noWrap (by omega), hLpE, u64_add_ofNat_toNat_noWrap (by unfold legOffNat; rw [hHdrP, hStrP]; omega)]; unfold legOffNat; rw [hHdrP, hStrP]; omega

private theorem svm_coh_pre {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length) (hNDj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {p : ChainAcct} (hGet : c.accts (metas[j]'hj).key = some p) (hLiveP : isLivePflAcct df.percProgId p) (hDexP : acctPflDex p = df.dexKey)
    {s : SvmState} (hAgree : ∀ x, inSpan (opData c metas signers j) PflOff.size x → s.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    {mktKey : Pubkey} (hCoh : ChainMktLegCoherent df c mktKey) : SvmPflMktCoherent mktKey (opData c metas signers j) s := by
  let fData := opData c metas signers j; have hf := txSlot_spanValid df.percProgId hB hj hNDj hGet (sz := PflOff.size) hLiveP.2.1
  have hHdrP : PflOff.headerSize.toNat = 144 := rfl; have hStrP : PflOff.legStride.toNat = 104 := rfl; have hSzP : PflOff.size.toNat = 976 := rfl
  have hf2 : fData.toNat + 976 < 2 ^ 64 := by have := hf.2; rw [hSzP] at this; exact this
  have hMod : ∀ n, n < 976 → (UInt64.ofNat n).toNat = n := fun n hn => by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hAgrOff : ∀ (off : Nat) (w : UInt64), off + w.toNat ≤ 976 → 0 < w.toNat → ∀ x, inSpan (fData + UInt64.ofNat off) w x → s.mem x = (serializeTx c metas signers ix df.percProgId).mem x :=
    fun off w hFit _ x hx => hAgree x (hf.inSpan_sub (off := UInt64.ofNat off) (w := w) (by rw [hMod off (by omega), hSzP]; exact hFit) hx)
  have hRd8 : ∀ idx < 8, ∀ o : UInt64, o.toNat < 104 → s.readU8 (Program.legPtrAt fData (UInt64.ofNat idx) + o) = byteArrayRead p.data (legOffNat idx + o.toNat) := fun idx hi o ho => by
    have hFit : legOffNat idx + o.toNat < 976 := by unfold legOffNat; rw [hHdrP, hStrP]; omega
    rw [txSlot_legOff_eq' hf hi ho]; change s.mem _ = _; rw [hAgrOff _ 1 (by change _ + 1 ≤ 976; omega) (by decide) _ ⟨Nat.le_refl _, by rw [u64_add_ofNat_toNat_noWrap (by omega), show (1 : UInt64).toNat = 1 from rfl]; omega⟩]
    have hS := serializeTx_slot_readU8_at c metas signers ix df.percProgId hB hj hNDj hGet (UInt64.ofNat (legOffNat idx + o.toNat)) (by rw [hLiveP.2.1, hMod _ hFit]; exact hFit); rwa [hMod _ hFit] at hS
  have hRd64 : ∀ idx < 8, ∀ o : UInt64, o.toNat + 8 ≤ 104 → s.readU64 (Program.legPtrAt fData (UInt64.ofNat idx) + o) = byteArrayReadU64 p.data (legOffNat idx + o.toNat) := fun idx hi o ho => by
    have hFit : legOffNat idx + o.toNat + 8 ≤ 976 := by unfold legOffNat; rw [hHdrP, hStrP]; omega
    rw [txSlot_legOff_eq' hf hi (by omega), readU64_eq_of_memEqRange (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega) (hAgrOff _ 8 (by change _ + 8 ≤ 976; omega) (by decide))]
    have hS := serializeTx_slot_readU64_at c metas signers ix df.percProgId hB hj hNDj hGet (UInt64.ofNat (legOffNat idx + o.toNat)) (by rw [hLiveP.2.1, hMod _ (by omega)]; exact hFit); rwa [hMod _ (by omega)] at hS
  have hRdPk : ∀ idx < 8, readPubkey s (Program.legPtrAt fData (UInt64.ofNat idx) + LegOff.market) = acctLegMarket p idx := fun idx hi => by
    have hMO : LegOff.market.toNat = 16 := rfl; have hFit : legOffNat idx + LegOff.market.toNat + 32 ≤ 976 := by unfold legOffNat; rw [hHdrP, hStrP, hMO]; omega
    rw [txSlot_legOff_eq' hf hi (by decide), readPubkey_eq_of_memEqRange (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega) (hAgrOff _ 32 (by change _ + 32 ≤ 976; omega) (by decide))]
    have hS := serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB hj hNDj hGet (UInt64.ofNat (legOffNat idx + LegOff.market.toNat)) (by rw [hLiveP.2.1, hMod _ (by omega)]; exact hFit); rwa [hMod _ (by omega)] at hS
  intro idx hi; dsimp only; intro hAct hMkt; rw [hRd8 idx hi LegOff.active (by decide)] at hAct; rw [hRdPk idx hi] at hMkt
  rw [hRd8 idx hi LegOff.side (by decide), hRd64 idx hi LegOff.rawBasis (by decide)]; exact hCoh (metas[j]'hj).key p idx hGet hLiveP hDexP hi hAct hMkt

private theorem coh_mkt_post {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length) (hND : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {p p' : ChainAcct} (hGet : c.accts (metas[j]'hj).key = some p) (hLive : isLivePflAcct df.percProgId p) {sPost : SvmState}
    (hByte' : ∀ i < p.data.size, byteArrayRead p'.data i = sPost.mem (opData c metas signers j + UInt64.ofNat i))
    (hU64' : ∀ off, off + 8 ≤ p.data.size → byteArrayReadU64 p'.data off = sPost.readU64 (opData c metas signers j + UInt64.ofNat off))
    (hPk' : ∀ off, off + 32 ≤ p.data.size → byteArrayReadPubkey p'.data off = readPubkey sPost (opData c metas signers j + UInt64.ofNat off))
    {mktKey : Pubkey} (hSvmCoh : SvmPflMktCoherent mktKey (opData c metas signers j) sPost)
    {slotIdx : Nat} (hi : slotIdx < MAX_LEGS.toNat) (hAct : acctLegActive p' slotIdx ≠ 0) (hMkt : acctLegMarket p' slotIdx = mktKey) :
    ((acctLegSide p' slotIdx = SIDE_FLAT ∧ acctLegRawBasis p' slotIdx = 0) ∨ ((acctLegSide p' slotIdx = SIDE_LONG ∨ acctLegSide p' slotIdx = SIDE_SHORT) ∧ 0 < (acctLegRawBasis p' slotIdx).toNat)) := by
  have hi8 : slotIdx < 8 := hi; have hf := txSlot_spanValid df.percProgId hB hj hND hGet (sz := PflOff.size) hLive.2.1
  have hHdrP : PflOff.headerSize.toNat = 144 := rfl; have hStrP : PflOff.legStride.toNat = 104 := rfl; have hSzP : p.data.size = 976 := hLive.2.1; have hMO : LegOff.market.toNat = 16 := rfl; let fData := opData c metas signers j
  have hA : acctLegActive p' slotIdx = sPost.readU8 (Program.legPtrAt fData (UInt64.ofNat slotIdx) + LegOff.active) := by unfold acctLegActive; have : LegOff.active.toNat = 0 := rfl; rw [hByte' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP]; omega), txSlot_legOff_eq' hf hi8 (by decide)]; rfl
  have hS : acctLegSide p' slotIdx = sPost.readU8 (Program.legPtrAt fData (UInt64.ofNat slotIdx) + LegOff.side) := by unfold acctLegSide; have : LegOff.side.toNat = 1 := rfl; rw [hByte' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP]; change _ + 1 < _; omega), txSlot_legOff_eq' hf hi8 (by decide)]; rfl
  have hM : acctLegMarket p' slotIdx = readPubkey sPost (Program.legPtrAt fData (UInt64.ofNat slotIdx) + LegOff.market) := by unfold acctLegMarket; rw [hPk' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP, hMO]; omega), txSlot_legOff_eq' hf hi8 (by decide)]
  have hR : acctLegRawBasis p' slotIdx = sPost.readU64 (Program.legPtrAt fData (UInt64.ofNat slotIdx) + LegOff.rawBasis) := by unfold acctLegRawBasis; rw [hU64' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP]; change _ + 48 + 8 ≤ _; omega), txSlot_legOff_eq' hf hi8 (by decide)]
  rw [hS, hR]; exact hSvmCoh slotIdx hi8 (by rwa [← hA]) (by rwa [← hM])

/-! ### 2. Parsed Op 10 Execution & Clean/Dirty Account Lifting -/

private theorem op10_settleFoot_sub {dData mData fData slotIdx x : Ptr} (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (h : SettleRefreshFootprint dData mData fData slotIdx false x) : inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan fData PflOff.size x :=
  h.elim (fun h => Or.inl (hd.inSpan_sub (by decide) h)) <| fun h => h.elim (fun h => Or.inr (Or.inl (hm.inSpan_sub (by decide) h))) <|
    fun h => h.elim (fun h => Or.inr (Or.inl (hm.inSpan_sub (by decide) h))) <| fun h => h.elim (fun h => Or.inr (Or.inl (hm.inSpan_sub (by decide) h))) <|
    fun h => h.elim (fun h => Or.inr (Or.inl (hm.inSpan_sub (by decide) h))) <| fun h => h.elim (fun h => Or.inl (hd.inSpan_sub (by decide) h)) <|
    fun h => h.elim (fun h => Or.inl (hd.inSpan_sub (by decide) h)) <| fun h => h.elim (fun h => Or.inr (Or.inl (hm.inSpan_sub (by decide) h))) <|
    fun h => h.elim (fun h => Or.inr (Or.inl (hm.inSpan_sub (by decide) h))) <| fun h => h.elim
      (fun ⟨_, hB⟩ => hB.elim (fun h => Or.inl (hd.inSpan_sub (by decide) h)) <| fun h => h.elim (fun h => Or.inr (Or.inl (hm.inSpan_sub (by decide) h))) <|
        fun h => h.elim (fun h => Or.inr (Or.inl (hm.inSpan_sub (by decide) h))) (fun h => Or.inr (Or.inl (hm.inSpan_sub (by decide) h))))
      (fun hSy => Or.inr (Or.inr (PflMutableFootprint.subset_pfl hf (syncLegFootprint_sub_pflMut hf hIdx hSy))))

private structure Op10Prop (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (d mOp pOp : ChainAcct) (curSlot slotIdx : UInt64) (sClk : SvmState) : Prop where
  h0 : 0 < metas.length
  h1 : 1 < metas.length
  h2 : 2 < metas.length
  hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false
  hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false
  hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false
  hWrt0 : metaIsWritable metas (metas[0]'h0).key = true
  hWrt1 : metaIsWritable metas (metas[1]'h1).key = true
  hWrt2 : metaIsWritable metas (metas[2]'h2).key = true
  hDGet : c.accts (metas[0]'h0).key = some d
  hMGet : c.accts (metas[1]'h1).key = some mOp
  hPGet : c.accts (metas[2]'h2).key = some pOp
  hLiveD : isLiveDexAcct df.percProgId d
  hLiveMOp : isLiveMktAcct df.percProgId mOp
  hLivePOp : isLivePflAcct df.percProgId pOp
  hDexM : acctMktDex mOp = (metas[0]'h0).key
  hDexP : acctPflDex pOp = (metas[0]'h0).key
  hdV : DexPtrValid (opData c metas signers 0)
  hmV : MktPtrValid (opData c metas signers 1)
  hfV : PflPtrValid (opData c metas signers 2)
  hDisjDM : spansDisjoint (opData c metas signers 0) DexOff.size (opData c metas signers 1) MktOff.size
  hDisjDF : spansDisjoint (opData c metas signers 0) DexOff.size (opData c metas signers 2) PflOff.size
  hDisjMF : spansDisjoint (opData c metas signers 1) MktOff.size (opData c metas signers 2) PflOff.size
  hSlotN : slotIdx.toNat < 8
  hSpClk : StackRoom sClk 56
  hClkAcc : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = (serializeTx c metas signers ix df.percProgId).mem x
  hSlotAct : sClk.readU8 (Program.legPtrAt (opData c metas signers 2) slotIdx + LegOff.active) ≠ 0
  hSlotMkt : readPubkey sClk (Program.legPtrAt (opData c metas signers 2) slotIdx + LegOff.market) = (metas[1]'h1).key
  hMemOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SettleRefreshFootprint (opData c metas signers 0) (opData c metas signers 1) (opData c metas signers 2) slotIdx false x →
    ¬ FreeLegFootprint (opData c metas signers 2) slotIdx x → ¬ inSpan (Program.legPtrAt (opData c metas signers 2) slotIdx + LegOff.bankruptMark) 1 x →
    ¬ inSpan (Program.legPtrAt (opData c metas signers 2) slotIdx + LegOff.lastRefreshSlot) 8 x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x
  hBranch :
    ((∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sPost.readU64 (opData c metas signers 1 + o) = sClk.readU64 (opData c metas signers 1 + o)) ∧
     sPost.readU8 (opData c metas signers 1 + MktOff.status) = sClk.readU8 (opData c metas signers 1 + MktOff.status) ∧ ∀ j < 8, Leg5Eq (opData c metas signers 2) sClk sPost j) ∨
    (∃ sf sSet, Program.settleAndRefreshLeg (opData c metas signers 0) (opData c metas signers 1) (opData c metas signers 2) slotIdx curSlot false sClk = .ok sf sSet ∧
      Program.freeLegIfEmpty (opData c metas signers 2) slotIdx sSet = .ok () sPost)

private theorem op10_parse_and_run {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleRefreshLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    ∃ d mOp pOp curSlot slotIdx sClk, Op10Prop df c metas signers ix sPost d mOp pOp curSlot slotIdx sClk := by
  let sPre := serializeTx c metas signers ix df.percProgId; let s0 := serializeTxWithCpi c metas signers ix df.percProgId hCpi
  have hS0Mem : s0.mem = sPre.mem := serializeTxWithCpi_mem ..; have hS0Sp : s0.stackSp = STACK_MEM_HI := (serializeTx_resets_runtime c metas signers ix df.percProgId).1
  have hv0 := serializeTxWithCpi_valid_input_of_bounds c metas signers ix df.percProgId hCpi hB
  have hRun := hOk; unfold Program.handleRefreshLeg at hRun
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, _, hParse, hRun⟩; rw [hv0.parseIxOnly_valid] at hParse; cases hParse
  have ⟨hNGe3, hRun⟩ := bind_require_ok hRun
  have h3 : 3 ≤ metas.length := by
    have hGe3N := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hNGe3); have hLen : metas.length ≤ MAX_TX_ACCOUNTS := hB.1; have hM : MAX_TX_ACCOUNTS < 2 ^ 64 := by decide
    rw [txAccSpecs_length, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hGe3N; exact hGe3N
  have h0 : 0 < metas.length := by omega
  have h1 : 1 < metas.length := by omega
  have h2 : 2 < metas.length := by omega
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, _, hNC1, hRun⟩; rw [hv0.nextCursor_at (k := 0) (by rw [txAccSpecs_length]; exact h0)] at hNC1; cases hNC1
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, _, hNC2, hRun⟩; rw [hv0.nextCursor_at (k := 1) (by rw [txAccSpecs_length]; exact h1)] at hNC2; cases hNC2
  rw [show (0 : Nat) + 1 = 1 from rfl, show (1 : Nat) + 1 = 2 from rfl] at hRun
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun with ⟨_, hND0, hRun⟩; rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun with ⟨_, hND1, hRun⟩; rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun with ⟨_, hND2, hRun⟩
  have hnd0 := slot_isDup_false_of_nonDup hv0 (by rw [txAccSpecs_length]; exact h0) ((prog_requireNonDup_ok_iff ..).mp hND0).1
  have hnd1 := slot_isDup_false_of_nonDup hv0 (by rw [txAccSpecs_length]; exact h1) ((prog_requireNonDup_ok_iff ..).mp hND1).1
  have hnd2 := slot_isDup_false_of_nonDup hv0 (by rw [txAccSpecs_length]; exact h2) ((prog_requireNonDup_ok_iff ..).mp hND2).1
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW0, hRun⟩; rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW1, hRun⟩; rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW2, hRun⟩
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 (by rw [← hS0Mem]; exact ((prog_requireWritable_ok_iff ..).mp hW0).1)
  have hWrt1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 (by rw [← hS0Mem]; exact ((prog_requireWritable_ok_iff ..).mp hW1).1)
  have hWrt2 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h2 hnd2 (by rw [← hS0Mem]; exact ((prog_requireWritable_ok_iff ..).mp hW2).1)
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hChk0, hRun⟩; rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hChk1, hRun⟩; rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hChk2, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, hReqDM, hRun⟩; rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, hReqDP, hRun⟩
  obtain ⟨d, hDGet, hLiveD, (hdV : DexPtrValid _), _, _, _⟩ := requireDexAcct_ok hS0Mem hB h0 hnd0 hChk0
  obtain ⟨mOp, hMGet, hLiveMOp, hDexM, (hmV : MktPtrValid _), _, _, hKey1⟩ := requireMktAcct_ok hS0Mem hB h0 h1 hnd0 hnd1 hChk1 hReqDM
  obtain ⟨pOp, hPGet, hLivePOp, hDexP, (hfV : PflPtrValid _), _, _, _⟩ := requirePflAcct_ok hS0Mem hB h0 h2 hnd0 hnd2 hChk2 hReqDP
  let dData := opData c metas signers 0; let mData := opData c metas signers 1; let fData := opData c metas signers 2
  have hRun := (bind_require_ok (bind_loadU8_ok hRun)).2; rw [bind_ok_iff] at hRun; rcases hRun with ⟨curSlot, sClk, hClk, hRun⟩
  have hSp0 : StackRoom s0 96 := ⟨by rw [hS0Sp]; decide, by rw [hS0Sp]; exact Nat.le_refl _⟩
  have ⟨_, hAccClk, hStClk⟩ := getClockSlot_step curSlot s0 sClk (hSp0.mono (by decide)) hClk
  have hClkAcc : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = sPre.mem x := fun x hx =>
    (hAccClk x (by have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
                   omega)).trans (congrFun hS0Mem x)
  have hRun := bind_loadU64_ok hRun; rcases bind_pureM_ok (findLegLoop_pure _ _ _) hRun with ⟨slotIdx, hFind, hRun⟩
  have ⟨hSlotLt, hRun⟩ := bind_require_ok hRun; have hSlotN : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlotLt)
  have hSlotAct : sClk.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0 := (findLegLoop_found fData _ 0 slotIdx sClk sClk hFind hSlotN).2.1
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, hLegMkt, hRun⟩
  have hSlotMkt : readPubkey sClk (Program.legPtrAt fData slotIdx + LegOff.market) = (metas[1]'h1).key := by
    have hEq := ((prog_requireKeyEq_ok_iff ..).mp hLegMkt).1; have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
    have hK1Clk : readPubkey sClk (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) = readPubkey s0 (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) :=
      readPubkey_eq_of_memEqRange (by have := hI1.2.1; have : ABI.accKeyOffset.toNat = 8 := rfl; unfold AccountView.keyPtr; rw [u64_add_toNat_noWrap (by omega)]; omega)
        fun x hx => (hClkAcc x (by have := hI1.1; have : ABI.accKeyOffset.toNat = 8 := rfl; have hx' := hx; unfold AccountView.keyPtr inSpan at hx'; rw [u64_add_toNat_noWrap (by have := hI1.2.1; omega)] at hx'; omega)).trans (congrFun hS0Mem x).symm
    exact hEq.symm.trans (hK1Clk.trans hKey1)
  have hSpClk : StackRoom sClk 56 := hStClk.room_after (need := 56) hSp0
  have hSzLe : ∀ {k} {a : ChainAcct} {sz : UInt64}, c.accts k = some a → a.data.size = sz.toNat → sz.toNat ≤ (c.acctOrEmpty k).data.size := fun hg hs => by unfold Chain.acctOrEmpty; rw [hg, hs]; exact Nat.le_refl _
  have hDisjDM := txSlot_disj_data_any df.percProgId hB h0 h1 (by decide) hnd0 hnd1 (li := DexOff.size) (lj := MktOff.size) (hSzLe hDGet hLiveD.2.1) (hSzLe hMGet hLiveMOp.2.1)
  have hDisjDF := txSlot_disj_data_any df.percProgId hB h0 h2 (by decide) hnd0 hnd2 (li := DexOff.size) (lj := PflOff.size) (hSzLe hDGet hLiveD.2.1) (hSzLe hPGet hLivePOp.2.1)
  have hDisjMF := txSlot_disj_data_any df.percProgId hB h1 h2 (by decide) hnd1 hnd2 (li := MktOff.size) (lj := PflOff.size) (hSzLe hMGet hLiveMOp.2.1) (hSzLe hPGet hLivePOp.2.1)
  have hOptCase : ∃ optFlag : UInt8, (if (optFlag == 2) = true then let lp := Program.legPtrAt fData slotIdx
        do let side ← loadU8 lp LegOff.side; let rawB ← loadU64 lp LegOff.rawBasis; SolanaM.require (side != SIDE_FLAT && decide (rawB > 0)) PErr.positionHealthy
           let kSide ← loadU64 mData (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort); let entryK ← loadU64 lp LegOff.entryK; SolanaM.require (decide (entryK > kSide)) PErr.positionHealthy
           let loss ← Program.mulDiv64CeilSat rawB (entryK - kSide) (POS_SCALE * K_SCALE)
           let availTot ← checkedAdd64 (← checkedAdd64 (← loadU64 lp LegOff.posPnl) (← loadU64 fData PflOff.capital)) (← loadU64 lp LegOff.lockedMm)
           SolanaM.require (decide (loss > availTot)) PErr.positionHealthy; storeU8 lp LegOff.bankruptMark 1; storeU64 lp LegOff.lastRefreshSlot curSlot
      else do SolanaM.require (optFlag == 0) PErr.invalidParams; let _ ← Program.settleAndRefreshLeg dData mData fData slotIdx curSlot false; Program.freeLegIfEmpty fData slotIdx) sClk = .ok () sPost := by
    by_cases hIx2 : UInt64.ofNat ix.size ≥ 2
    · simp only [hIx2, ↓reduceIte] at hRun; rw [bind_ok_iff] at hRun; rcases hRun with ⟨optFlag, sOpt, hOpt, hRun⟩; rw [loadU8_ok_iff] at hOpt; rcases hOpt with ⟨_, hOpt⟩; subst sOpt; exact ⟨optFlag, hRun⟩
    · simp only [hIx2, ↓reduceIte] at hRun; exact ⟨0, hRun⟩
  rcases hOptCase with ⟨optFlag, hRun⟩
  have hMemAndBranch :
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SettleRefreshFootprint dData mData fData slotIdx false x → ¬ FreeLegFootprint fData slotIdx x →
        ¬ inSpan (Program.legPtrAt fData slotIdx + LegOff.bankruptMark) 1 x → ¬ inSpan (Program.legPtrAt fData slotIdx + LegOff.lastRefreshSlot) 8 x → sPost.mem x = sPre.mem x) ∧
      (((∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sPost.readU64 (mData + o) = sClk.readU64 (mData + o)) ∧
         sPost.readU8 (mData + MktOff.status) = sClk.readU8 (mData + MktOff.status) ∧ ∀ j < 8, Leg5Eq fData sClk sPost j) ∨
       (∃ sf sSet, Program.settleAndRefreshLeg dData mData fData slotIdx curSlot false sClk = .ok sf sSet ∧ Program.freeLegIfEmpty fData slotIdx sSet = .ok () sPost)) := by
    by_cases hProbe : (optFlag == 2) = true
    · simp only [hProbe, ↓reduceIte] at hRun
      have hRun := bind_loadU8_ok hRun; have hRun := bind_loadU64_ok hRun; have hRun := (bind_require_ok hRun).2; have hRun := bind_loadU64_ok hRun; have hRun := bind_loadU64_ok hRun; have hRun := (bind_require_ok hRun).2
      rw [bind_ok_iff] at hRun; rcases hRun with ⟨loss, sM, hMul, hRun⟩
      have ⟨_, hAccMul, _⟩ := mulDiv64CeilSat_spec _ _ (POS_SCALE * K_SCALE) loss sClk sM (hSpClk.mono (by omega)) (by decide) hMul
      have hRun := bind_loadU64_ok hRun; have hRun := bind_loadU64_ok hRun; rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hRun with ⟨_, _, hRun⟩; have hRun := bind_loadU64_ok hRun; rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hRun with ⟨_, _, hRun⟩
      have hRun := (bind_require_ok hRun).2; rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, sW1, hW1, hW2⟩; rw [storeU8_ok_iff] at hW1; subst hW1; rw [storeU64_ok_iff] at hW2; subst sPost
      let lp := Program.legPtrAt fData slotIdx; have hLpV := legPtrAt_spanValid hfV hSlotN; have hLrsNW := (hLpV.off_noWrap (off := LegOff.lastRefreshSlot) (w := 8) (by decide) (by decide)).2.1; have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
      have hMUnch : ∀ o w : UInt64, o.toNat + w.toNat ≤ MktOff.size.toNat → ∀ x, inSpan (mData + o) w x → ((sM.writeU8 (lp + LegOff.bankruptMark) 1).writeU64 (lp + LegOff.lastRefreshSlot) curSlot).mem x = sClk.mem x := fun o w how x hx => by
        have hb1 : ¬ inSpan (lp + LegOff.bankruptMark) 1 x := fun hb => not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hfV hSlotN (hLpV.inSpan_sub (by decide) hb)) (hmV.inSpan_sub how hx)
        have hb2 : ¬ inSpan (lp + LegOff.lastRefreshSlot) 8 x := fun hl => not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hfV hSlotN (hLpV.inSpan_sub (by decide) hl)) (hmV.inSpan_sub how hx)
        have hxLo := Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB h1 hnd1) (hmV.inSpan_sub how hx).1
        rw [mem_writeU64_outside_span _ _ x _ hLrsNW hb2, mem_writeU8_outside sM (lp + LegOff.bankruptMark) x 1 hb1, hAccMul x (by omega)]
      have hLegUnch : ∀ j < 8, Leg5Eq fData sClk ((sM.writeU8 (lp + LegOff.bankruptMark) 1).writeU64 (lp + LegOff.lastRefreshSlot) curSlot) j := fun j hj => leg5_of_mem_fields hfV hj fun o w how hsep x hx => by
        have hjU := ofNat_lt8 hj; have hLjV := legPtrAt_spanValid hfV hjU; have hStrN : PflOff.legStride.toNat = 104 := rfl
        have hNotW : ¬ inSpan (lp + LegOff.bankruptMark) 1 x ∧ ¬ inSpan (lp + LegOff.lastRefreshSlot) 8 x := by
          by_cases hjs : j = slotIdx.toNat
          · subst hjs; rw [UInt64.ofNat_toNat] at hx; have hFitO : o.toNat + w.toNat ≤ PflOff.legStride.toNat := by rw [hStrN]; omega
            have cBm : LegOff.bankruptMark.toNat = 2 := rfl; have cLrs : LegOff.lastRefreshSlot.toNat = 88 := rfl; have h1n : (1 : UInt64).toNat = 1 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
            exact ⟨spanValid_field_disj hLpV hFitO (by decide) (fSpan_disj (by rcases hsep with _ | ⟨_, _⟩ <;> omega)) hx, spanValid_field_disj hLpV hFitO (by decide) (fSpan_disj (by rcases hsep with _ | ⟨_, _⟩ <;> omega)) hx⟩
          · have hDj := legPtrAt_disj_slots hfV hjU hSlotN (fun e => hjs (by rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])); have hInJ := hLjV.inSpan_sub (by rw [hStrN]; omega) hx
            exact ⟨fun hb => not_inSpan_of_spansDisjoint hDj (hLpV.inSpan_sub (by decide) hb) hInJ, fun hl => not_inSpan_of_spansDisjoint hDj (hLpV.inSpan_sub (by decide) hl) hInJ⟩
        have hxLo := Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB h2 hnd2) (legPtrAt_inSpan_pfl hfV hjU (hLjV.inSpan_sub (by rw [hStrN]; omega) hx)).1
        rw [mem_writeU64_outside_span _ _ x _ hLrsNW hNotW.2, mem_writeU8_outside sM (lp + LegOff.bankruptMark) x 1 hNotW.1, hAccMul x (by omega)]
      refine ⟨fun x hx _ _ hnb hnl => by rw [mem_writeU64_outside_span _ _ x _ hLrsNW hnl, mem_writeU8_outside sM (lp + LegOff.bankruptMark) x 1 hnb, hAccMul x (by omega), hClkAcc x hx],
        Or.inl ⟨fun o ho => readU64_eq_of_memEqRange (hmV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1 (hMUnch o 8 ho),
          hMUnch MktOff.status 1 (by decide) _ ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; have := (hmV.off_noWrap (off := MktOff.status) (w := 1) (by decide) (by decide)).2.1; omega⟩, hLegUnch⟩⟩
    · simp only [hProbe, Bool.false_eq_true, ↓reduceIte] at hRun
      have hRun := (bind_require_ok hRun).2; rw [bind_ok_iff] at hRun; rcases hRun with ⟨sf, sSet, hSet, hFree⟩
      have hSetMem := (kernel_settleAndRefreshLeg_spec dData mData fData slotIdx curSlot sf false sClk sSet hdV hmV hfV hSlotN hDisjDM hDisjDF hDisjMF hSpClk hSet).1
      have hFreeSpec := kernel_freeLegIfEmpty_spec fData slotIdx sSet sPost hfV hSlotN hFree; have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
      exact ⟨fun x hx hns hnf _ _ => by rw [hFreeSpec.1 x hnf, hSetMem x fun hm2 => hm2.elim (fun hlt => by omega) hns, hClkAcc x hx], Or.inr ⟨sf, sSet, hSet, hFree⟩⟩
  exact ⟨d, mOp, pOp, curSlot, slotIdx, sClk, h0, h1, h2, hnd0, hnd1, hnd2, hWrt0, hWrt1, hWrt2, hDGet, hMGet, hPGet,
    hLiveD, hLiveMOp, hLivePOp, hDexM, hDexP, hdV, hmV, hfV, hDisjDM, hDisjDF, hDisjMF, hSlotN, hSpClk, hClkAcc, hSlotAct, hSlotMkt, hMemAndBranch.1, hMemAndBranch.2⟩

private structure Op10ChainFacts (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) (d mOp pOp : ChainAcct) (mktKey : Pubkey) (pflKeys : List Pubkey)
    (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length) (mOp' pOp' : ChainAcct) : Prop where
  hMOp' : (commitTx c metas signers sPost).accts (metas[1]'h1).key = some mOp'
  hPOp' : (commitTx c metas signers sPost).accts (metas[2]'h2).key = some pOp'
  hPSz' : pOp'.data.size = pOp.data.size
  hMByte' : ∀ i < mOp.data.size, byteArrayRead mOp'.data i = sPost.mem (opData c metas signers 1 + UInt64.ofNat i)
  hMU64' : ∀ off, off + 8 ≤ mOp.data.size → byteArrayReadU64 mOp'.data off = sPost.readU64 (opData c metas signers 1 + UInt64.ofNat off)
  hPByte' : ∀ i < pOp.data.size, byteArrayRead pOp'.data i = sPost.mem (opData c metas signers 2 + UInt64.ofNat i)
  hPU64' : ∀ off, off + 8 ≤ pOp.data.size → byteArrayReadU64 pOp'.data off = sPost.readU64 (opData c metas signers 2 + UInt64.ofNat off)
  hPPk' : ∀ off, off + 32 ≤ pOp.data.size → byteArrayReadPubkey pOp'.data off = readPubkey sPost (opData c metas signers 2 + UInt64.ofNat off)
  hMOp'Live : isLiveMktAcct df.percProgId mOp'
  hMOp'Dex : acctMktDex mOp' = acctMktDex mOp
  hPOp'Live : isLivePflAcct df.percProgId pOp'
  hPOp'Dex : acctPflDex pOp' = acctPflDex pOp
  hCover' : ∀ pKey p, (commitTx c metas signers sPost).accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys
  hNonPflBack : ∀ k p, k ≠ (metas[2]'h2).key → (commitTx c metas signers sPost).accts k = some p → isLivePflAcct df.percProgId p → c.accts k = some p
  hNonMktBack : ∀ k m, k ≠ (metas[1]'h1).key → (commitTx c metas signers sPost).accts k = some m → isLiveMktAcct df.percProgId m → c.accts k = some m
  hOthPfl : ∀ k, k ≠ (metas[2]'h2).key → ∀ i < MAX_LEGS.toNat,
    legSideRawBasis df (commitTx c metas signers sPost) mktKey SIDE_LONG k i = legSideRawBasis df c mktKey SIDE_LONG k i ∧
    legSideRawBasis df (commitTx c metas signers sPost) mktKey SIDE_SHORT k i = legSideRawBasis df c mktKey SIDE_SHORT k i ∧
    legSideEntryK df (commitTx c metas signers sPost) mktKey SIDE_LONG k i = legSideEntryK df c mktKey SIDE_LONG k i ∧
    legSideEntryK df (commitTx c metas signers sPost) mktKey SIDE_SHORT k i = legSideEntryK df c mktKey SIDE_SHORT k i

private theorem op10_commit_facts {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {sPost : SvmState} {d mOp pOp : ChainAcct} {curSlot slotIdx : UInt64} {sClk : SvmState}
    {mktKey : Pubkey} {pflKeys : List Pubkey} (hB : AgaveTxBounds c metas signers ix)
    (e : Op10Prop df c metas signers ix sPost d mOp pOp curSlot slotIdx sClk)
    (hCover : ∀ pKey p, c.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys) :
    ∃ mOp' pOp', Op10ChainFacts df c metas signers ix sPost d mOp pOp mktKey pflKeys e.h0 e.h1 e.h2 mOp' pOp' := by
  let c' := commitTx c metas signers sPost; let dKey := (metas[0]'e.h0).key; let mOpKey := (metas[1]'e.h1).key; let pOpKey := (metas[2]'e.h2).key
  let dData := opData c metas signers 0; let mData := opData c metas signers 1; let fData := opData c metas signers 2
  have hdV : DexPtrValid dData := e.hdV; have hmV : MktPtrValid mData := e.hmV; have hfV : PflPtrValid fData := e.hfV
  have hPostOutAcc : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpan dData DexOff.size x → ¬ inSpan mData MktOff.size x → ¬ inSpan fData PflOff.size x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hx hnd hnm hnf =>
    e.hMemOut x hx (fun hSF => by rcases op10_settleFoot_sub hdV hmV hfV e.hSlotN hSF with h | h | h; exact hnd h; exact hnm h; exact hnf h)
      (fun hF => hnf (legPtrAt_inSpan_pfl hfV e.hSlotN hF))
      (fun hBm => hnf (legPtrAt_inSpan_pfl hfV e.hSlotN ((legPtrAt_spanValid hfV e.hSlotN).inSpan_sub (by decide) hBm)))
      (fun hLr => hnf (legPtrAt_inSpan_pfl hfV e.hSlotN ((legPtrAt_spanValid hfV e.hSlotN).inSpan_sub (by decide) hLr)))
  have hNotFootM : ∀ o len : UInt64, o.toNat + len.toNat ≤ 176 → FieldSpan.disjoint ⟨o, len⟩ ⟨MktOff.status, 1⟩ = true → ∀ x, inSpan (mData + o) len x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun o len ho hDjS x hx => by
    have hmFit : o.toNat + len.toNat ≤ MktOff.size.toNat := by have : MktOff.size.toNat = 464 := rfl; omega
    have hxm := hmV.inSpan_sub hmFit hx; have djM : ∀ {f w : UInt64}, 176 ≤ f.toNat → f.toNat + w.toNat ≤ MktOff.size.toNat → ¬ inSpan (mData + f) w x := fun hf hw => spanValid_field_disj hmV hmFit hw (fSpan_disj (Or.inl (by omega))) hx
    have djD : ∀ {f w : UInt64}, f.toNat + w.toNat ≤ DexOff.size.toNat → ¬ inSpan (dData + f) w x := fun hf => spanValid_disj_other_acct hmV hdV hmFit hf e.hDisjDM.symm hx
    have hNotSF : ¬ SettleRefreshFootprint dData mData fData slotIdx false x := fun hSF =>
      hSF.elim (djD (by decide)) <| fun h => h.elim (djM (by decide) (by decide)) <| fun h => h.elim (djM (by decide) (by decide)) <| fun h => h.elim (djM (by decide) (by decide)) <| fun h => h.elim (djM (by decide) (by decide)) <| fun h => h.elim (djD (by decide)) <| fun h => h.elim (djD (by decide)) <| fun h => h.elim (djM (by decide) (by decide)) <| fun h => h.elim (djM (by decide) (by decide)) <| fun h => h.elim (fun ⟨_, hB⟩ => hB.elim (djD (by decide)) <| fun h => h.elim (djM (by decide) (by decide)) <| fun h => h.elim (djM (by decide) (by decide)) (spanValid_field_disj hmV hmFit (by decide) hDjS hx)) (fun hSy => not_inSpan_of_spansDisjoint e.hDisjMF (PflMutableFootprint.subset_pfl hfV (syncLegFootprint_sub_pflMut hfV e.hSlotN hSy)) hxm)
    exact e.hMemOut x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB e.h1 e.hnd1) hxm.1) hNotSF (fun hF => not_inSpan_of_spansDisjoint e.hDisjMF (legPtrAt_inSpan_pfl hfV e.hSlotN hF) hxm) (fun hBm => not_inSpan_of_spansDisjoint e.hDisjMF (legPtrAt_inSpan_pfl hfV e.hSlotN ((legPtrAt_spanValid hfV e.hSlotN).inSpan_sub (by decide) hBm)) hxm) (fun hLr => not_inSpan_of_spansDisjoint e.hDisjMF (legPtrAt_inSpan_pfl hfV e.hSlotN ((legPtrAt_spanValid hfV e.hSlotN).inSpan_sub (by decide) hLr)) hxm)
  have hNotFootP : ∀ o len : UInt64, o.toNat + len.toNat ≤ 88 → FieldSpan.disjoint ⟨o, len⟩ ⟨PflOff.totalLockedMm, 8⟩ = true → ∀ x, inSpan (fData + o) len x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun o len ho hDjL x hx => by
    have hfFit : o.toNat + len.toNat ≤ PflOff.size.toNat := by have : PflOff.size.toNat = 976 := rfl; omega
    have hxf := hfV.inSpan_sub hfFit hx; have hHdrD : SpanValid fData PflOff.headerSize := ⟨hfV.1, by have := hfV.2; have : PflOff.size.toNat = 976 := rfl; have : PflOff.headerSize.toNat = 144 := rfl; omega⟩
    have hDisjH := legPtrAt_disj_hdr hfV e.hSlotN; have hInH : inSpan fData PflOff.headerSize x := hHdrD.inSpan_sub (by have : PflOff.headerSize.toNat = 144 := rfl; omega) hx
    have djP : ∀ {f : UInt64}, 88 ≤ f.toNat → f.toNat + 8 ≤ PflOff.size.toNat → ¬ inSpan (fData + f) 8 x := fun hf hw => spanValid_field_disj hfV hfFit hw (fSpan_disj (Or.inl (by omega))) hx
    have djD : ∀ {f w : UInt64}, f.toNat + w.toNat ≤ DexOff.size.toNat → ¬ inSpan (dData + f) w x := fun hf => spanValid_disj_other_acct hfV hdV hfFit hf e.hDisjDF.symm hx
    have djM : ∀ {f w : UInt64}, f.toNat + w.toNat ≤ MktOff.size.toNat → ¬ inSpan (mData + f) w x := fun hf => spanValid_disj_other_acct hfV hmV hfFit hf e.hDisjMF.symm hx
    have hNotSF : ¬ SettleRefreshFootprint dData mData fData slotIdx false x := fun hSF =>
      hSF.elim (djD (by decide)) <| fun h => h.elim (djM (by decide)) <| fun h => h.elim (djM (by decide)) <| fun h => h.elim (djM (by decide)) <| fun h => h.elim (djM (by decide)) <| fun h => h.elim (djD (by decide)) <| fun h => h.elim (djD (by decide)) <| fun h => h.elim (djM (by decide)) <| fun h => h.elim (djM (by decide)) <| fun h => h.elim (fun ⟨hF, _⟩ => by cases hF) <| fun h => h.elim (djP (by decide) (by decide)) <| fun h => h.elim (spanValid_field_disj hfV hfFit (by decide) hDjL hx) <| fun h => h.elim (djP (by decide) (by decide)) <| fun h => h.elim (djP (by decide) (by decide)) (fun h => not_inSpan_of_spansDisjoint hDisjH h hInH)
    exact e.hMemOut x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB e.h2 e.hnd2) hxf.1) hNotSF (fun hF => not_inSpan_of_spansDisjoint hDisjH hF hInH) (fun hBm => not_inSpan_of_spansDisjoint hDisjH ((legPtrAt_spanValid hfV e.hSlotN).inSpan_sub (by decide) hBm) hInH) (fun hLr => not_inSpan_of_spansDisjoint hDisjH ((legPtrAt_spanValid hfV e.hSlotN).inSpan_sub (by decide) hLr) hInH)
  have hNotWrt : ∀ {j : Nat} (hj : j < metas.length) (hNDj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
      {x : UInt64}, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun {j} hj hNDj {x} hx => by
    have hD0 := inSlotOwnerDataLen_disj_data_span c metas signers ix hB e.h0 hj e.hnd0 hNDj 0 DexOff.size (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [e.hDGet, e.hLiveD.2.1]; decide) hx
    have hD1 := inSlotOwnerDataLen_disj_data_span c metas signers ix hB e.h1 hj e.hnd1 hNDj 0 MktOff.size (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [e.hMGet, e.hLiveMOp.2.1]; decide) hx
    have hD2 := inSlotOwnerDataLen_disj_data_span c metas signers ix hB e.h2 hj e.hnd2 hNDj 0 PflOff.size (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [e.hPGet, e.hLivePOp.2.1]; decide) hx
    have hIJ := serializeTx_slot_info c metas signers ix df.percProgId hB hj hNDj
    have h40 : ABI.accOwnerOffset.toNat = 40 := rfl; have h80 : ABI.accDataLenOffset.toNat = 80 := rfl; have h40' : (40 : UInt64).toNat = 40 := rfl; have h80' : (80 : UInt64).toNat = 80 := rfl
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by rcases hx with h | h <;> (have h1 := h.1; rw [u64_add_toNat_noWrap (by have := hIJ.2.1; omega)] at h1; omega)
    exact hPostOutAcc x hxLo (by rw [← u64_add_0 dData]; exact hD0) (by rw [← u64_add_0 mData]; exact hD1) (by rw [← u64_add_0 fData]; exact hD2)
  have ⟨hCleanKeep, hCleanPre⟩ := commitTx_clean_accts_of_mem_outside (df := df) (sPost := sPost) hB
    (fun k => k = dKey ∨ k = mOpKey ∨ k = pOpKey) fun j hj hNDK hnd x hx => by
      have hne0 : j ≠ 0 := fun h => hNDK (Or.inl (by subst h; rfl)); have hne1 : j ≠ 1 := fun h => hNDK (Or.inr (Or.inl (by subst h; rfl))); have hne2 : j ≠ 2 := fun h => hNDK (Or.inr (Or.inr (by subst h; rfl)))
      have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd; have h40n : (40 : UInt64).toNat = 40 := rfl
      have hP40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 := u64_add_toNat_noWrap (by have := hI.2.1; omega)
      have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; omega
      have hInFull : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
        unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hP40] at hx; have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
      have hDisjK : ∀ {idx} (hidx : idx < metas.length) (hne : idx ≠ j) (hndIdx : ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hidx)).isDup = false) {len : UInt64},
          len.toNat ≤ (c.acctOrEmpty (metas[idx]'hidx).key).data.size → ¬ inSpan (opData c metas signers idx) len x := fun {idx} hidx hne hndIdx {len} hfit hIn => by
        have hII := serializeTx_slot_info c metas signers ix df.percProgId hB hidx hndIdx; have hDJ := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hidx hj hne hndIdx hnd
        have hDI := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (by have := hII.2.1; omega)
        have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; have hAO : ABI.accDataOffset.toNat = 88 := rfl
        have hX1 := hIn.1; have hX2 := hIn.2; dsimp only [opData] at hX1 hX2; unfold inSlotFull inSpanNat at hInFull; rcases hDJ with h1 | h2 <;> omega
      exact hPostOutAcc x hxLo (hDisjK e.h0 hne0.symm e.hnd0 (by unfold Chain.acctOrEmpty; rw [e.hDGet, e.hLiveD.2.1]; decide))
        (hDisjK e.h1 hne1.symm e.hnd1 (by unfold Chain.acctOrEmpty; rw [e.hMGet, e.hLiveMOp.2.1]; decide)) (hDisjK e.h2 hne2.symm e.hnd2 (by unfold Chain.acctOrEmpty; rw [e.hPGet, e.hLivePOp.2.1]; decide))
  obtain ⟨d', hD', _, hDSz', _, _, _, _, _, _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId sPost dKey d hB e.hDGet 0 e.h0 rfl e.hnd0 e.hWrt0 (fun x hx => hNotWrt e.h0 e.hnd0 (Or.inl hx)) (fun x hx => hNotWrt e.h0 e.hnd0 (Or.inr hx))
  obtain ⟨mOp', hMOp', hMOwn', hMSz', _, hMByte', _, hMU32', hMU64', hMPk'⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId sPost mOpKey mOp hB e.hMGet 1 e.h1 rfl e.hnd1 e.hWrt1 (fun x hx => hNotWrt e.h1 e.hnd1 (Or.inl hx)) (fun x hx => hNotWrt e.h1 e.hnd1 (Or.inr hx))
  obtain ⟨pOp', hPOp', hPOwn', hPSz', _, hPByte', _, hPU32', hPU64', hPPk'⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId sPost pOpKey pOp hB e.hPGet 2 e.h2 rfl e.hnd2 e.hWrt2 (fun x hx => hNotWrt e.h2 e.hnd2 (Or.inl hx)) (fun x hx => hNotWrt e.h2 e.hnd2 (Or.inr hx))
  have hMOp'Live : isLiveMktAcct df.percProgId mOp' := ⟨hMOwn'.trans e.hLiveMOp.1, hMSz'.trans e.hLiveMOp.2.1, by
    unfold acctMagic; rw [hMU32' 0 (by rw [e.hLiveMOp.2.1]; decide)]
    exact (readU32_eq_of_memEqRange (hmV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 (hNotFootM 0 4 (by decide) (by decide))).trans ((serializeTx_slot_readU32_at c metas signers ix df.percProgId hB e.h1 e.hnd1 e.hMGet 0 (by rw [e.hLiveMOp.2.1]; decide)).trans e.hLiveMOp.2.2)⟩
  have hMOp'Dex : acctMktDex mOp' = acctMktDex mOp := by
    unfold acctMktDex; rw [hMPk' MktOff.dex.toNat (by rw [e.hLiveMOp.2.1]; decide), UInt64.ofNat_toNat]
    exact (readPubkey_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1 (hNotFootM MktOff.dex 32 (by decide) (by decide))).trans (serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB e.h1 e.hnd1 e.hMGet MktOff.dex (by rw [e.hLiveMOp.2.1]; decide))
  have hPOp'Live : isLivePflAcct df.percProgId pOp' := ⟨hPOwn'.trans e.hLivePOp.1, hPSz'.trans e.hLivePOp.2.1, by
    unfold acctMagic; rw [hPU32' 0 (by rw [e.hLivePOp.2.1]; decide)]
    exact (readU32_eq_of_memEqRange (hfV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 (hNotFootP 0 4 (by decide) (by decide))).trans ((serializeTx_slot_readU32_at c metas signers ix df.percProgId hB e.h2 e.hnd2 e.hPGet 0 (by rw [e.hLivePOp.2.1]; decide)).trans e.hLivePOp.2.2)⟩
  have hPOp'Dex : acctPflDex pOp' = acctPflDex pOp := by
    unfold acctPflDex; rw [hPPk' PflOff.dex.toNat (by rw [e.hLivePOp.2.1]; decide), UInt64.ofNat_toNat]
    exact (readPubkey_eq_of_memEqRange (hfV.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1 (hNotFootP PflOff.dex 32 (by decide) (by decide))).trans (serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB e.h2 e.hnd2 e.hPGet PflOff.dex (by rw [e.hLivePOp.2.1]; decide))
  have hSzD : DexOff.size.toNat = 136 := rfl; have hSzM : MktOff.size.toNat = 464 := rfl; have hSzP : PflOff.size.toNat = 976 := rfl
  refine ⟨mOp', pOp', hMOp', hPOp', hPSz', hMByte', hMU64', hPByte', hPU64', hPPk', hMOp'Live, hMOp'Dex, hPOp'Live, hPOp'Dex, ?_, ?_, ?_, ?_⟩
  · intro pKey p hP' hLP' hDP'
    by_cases hP : pKey = pOpKey; · subst hP; rw [hPOp'] at hP'; cases hP'; exact hCover pOpKey pOp e.hPGet e.hLivePOp (hPOp'Dex.symm.trans hDP')
    by_cases hD : pKey = dKey; · exfalso; subst hD; rw [hD'] at hP'; cases hP'; have := hDSz'.trans e.hLiveD.2.1; have := hLP'.2.1; omega
    by_cases hM : pKey = mOpKey; · exfalso; subst hM; rw [hMOp'] at hP'; cases hP'; have := hMOp'Live.2.1; have := hLP'.2.1; omega
    · exact hCover pKey p (hCleanPre pKey p (fun h => by rcases h with rfl | rfl | rfl; exact hD rfl; exact hM rfl; exact hP rfl) hP' (by rw [hLP'.2.1]; decide)) hLP' hDP'
  · intro k p hkP hP' hLP'
    by_cases hD : k = dKey; · exfalso; subst hD; rw [hD'] at hP'; cases hP'; have := hDSz'.trans e.hLiveD.2.1; have := hLP'.2.1; omega
    by_cases hM : k = mOpKey; · exfalso; subst hM; rw [hMOp'] at hP'; cases hP'; have := hMOp'Live.2.1; have := hLP'.2.1; omega
    exact hCleanPre k p (fun h => by rcases h with rfl | rfl | rfl; exact hD rfl; exact hM rfl; exact hkP rfl) hP' (by rw [hLP'.2.1]; decide)
  · intro k m hkM hM' hLM'
    by_cases hD : k = dKey; · exfalso; subst hD; rw [hD'] at hM'; cases hM'; have := hDSz'.trans e.hLiveD.2.1; have := hLM'.2.1; omega
    by_cases hP : k = pOpKey; · exfalso; subst hP; rw [hPOp'] at hM'; cases hM'; have := hPOp'Live.2.1; have := hLM'.2.1; omega
    exact hCleanPre k m (fun h => by rcases h with rfl | rfl | rfl; exact hD rfl; exact hkM rfl; exact hP rfl) hM' (by rw [hLM'.2.1]; decide)
  · intro k hkP _ _
    by_cases hD : k = dKey
    · subst hD; have hNL : isLiveDexPflBool df d = false := Bool.eq_false_iff.mpr fun h => by have := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; have := e.hLiveD.2.1; omega
      have hNL' : isLiveDexPflBool df d' = false := Bool.eq_false_iff.mpr fun h => by have := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; have := hDSz'.trans e.hLiveD.2.1; omega
      unfold legSideRawBasis legSideEntryK; rw [e.hDGet, hD']; dsimp only; rw [hNL, hNL']; simp
    by_cases hM : k = mOpKey
    · subst hM; have hNL : isLiveDexPflBool df mOp = false := Bool.eq_false_iff.mpr fun h => by have := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; have := e.hLiveMOp.2.1; omega
      have hNL' : isLiveDexPflBool df mOp' = false := Bool.eq_false_iff.mpr fun h => by have := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; have := hMOp'Live.2.1; omega
      unfold legSideRawBasis legSideEntryK; rw [e.hMGet, hMOp']; dsimp only; rw [hNL, hNL']; simp
    have hClean : ¬ (k = dKey ∨ k = mOpKey ∨ k = pOpKey) := by rintro (rfl | rfl | rfl) <;> contradiction
    cases hPre : c.accts k with
    | some a => unfold legSideRawBasis legSideEntryK; rw [hPre, hCleanKeep k a hClean hPre]; exact ⟨rfl, rfl, rfl, rfl⟩
    | none =>
      cases hPost : c'.accts k with
      | none => unfold legSideRawBasis legSideEntryK; rw [hPre, hPost]; exact ⟨rfl, rfl, rfl, rfl⟩
      | some a' =>
        have hSz0 : a'.data.size = 0 := by by_cases hnz : a'.data.size = 0; exact hnz; exfalso; have := hCleanPre k a' hClean hPost (Nat.pos_of_ne_zero hnz); rw [hPre] at this; cases this
        have hNL' : isLiveDexPflBool df a' = false := Bool.eq_false_iff.mpr fun h => by have := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; omega
        unfold legSideRawBasis legSideEntryK; rw [hPre, hPost]; dsimp only; rw [hNL']; simp

private theorem op10_lift_to_chain {df : DeploymentFacts} {c c' : Chain} {mktKey pOpKey : Pubkey} {pflKeys : List Pubkey}
    {fData : Ptr} {sClk sPost : SvmState} {mPre m' : ChainAcct} (hNd : pflKeys.Nodup) (hMemPOp : pOpKey ∈ pflKeys)
    (hCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hOthPfl : ∀ k, k ≠ pOpKey → ∀ i < MAX_LEGS.toNat, legSideRawBasis df c' mktKey SIDE_LONG k i = legSideRawBasis df c mktKey SIDE_LONG k i ∧
      legSideRawBasis df c' mktKey SIDE_SHORT k i = legSideRawBasis df c mktKey SIDE_SHORT k i ∧ legSideEntryK df c' mktKey SIDE_LONG k i = legSideEntryK df c mktKey SIDE_LONG k i ∧
      legSideEntryK df c' mktKey SIDE_SHORT k i = legSideEntryK df c mktKey SIDE_SHORT k i)
    (hPreUnClk : (∀ mktK sd kSide, svmPflSideUnreal mktK sd kSide fData sClk = sumListInt (legSideUnrealInt df c mktK sd kSide pOpKey) (List.range MAX_LEGS.toNat)) ∧
      ∀ mktK sd, svmPflSideRaw mktK sd fData sClk = sumN (legSideRawBasis df c mktK sd pOpKey) MAX_LEGS.toNat)
    (hPostUn : (∀ mktK sd kSide, sumListInt (legSideUnrealInt df c' mktK sd kSide pOpKey) (List.range MAX_LEGS.toNat) = svmPflSideUnreal mktK sd kSide fData sPost) ∧
      ∀ mktK sd, sumN (legSideRawBasis df c' mktK sd pOpKey) MAX_LEGS.toNat = svmPflSideRaw mktK sd fData sPost)
    (hPreInv : (acctMktOiLong mPre).toNat = (acctMktOiShort mPre).toNat ∧ (acctMktRawBasisLong mPre).toNat = sumChainLegs (legSideRawBasis df c mktKey SIDE_LONG) MAX_LEGS.toNat pflKeys ∧
      (acctMktRawBasisShort mPre).toNat = sumChainLegs (legSideRawBasis df c mktKey SIDE_SHORT) MAX_LEGS.toNat pflKeys ∧
      (acctMktOiLong mPre).toNat ≤ (acctMktRawBasisLong mPre).toNat ∧ (acctMktOiShort mPre).toNat ≤ (acctMktRawBasisShort mPre).toNat ∧
      (acctMktRawBasisLong mPre).toNat * (acctMktAdlLong mPre).toNat ≤ (acctMktOiLong mPre).toNat * ADL_ONE.toNat ∧
      (acctMktRawBasisShort mPre).toNat * (acctMktAdlShort mPre).toNat ≤ (acctMktOiShort mPre).toNat * ADL_ONE.toNat ∧
      ((acctMktRealizedPool mPre).toNat : Int) * D_PNL + sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_LONG (acctMktKLong mPre).toNat) MAX_LEGS.toNat pflKeys +
        sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_SHORT (acctMktKShort mPre).toNat) MAX_LEGS.toNat pflKeys ≥ (((acctMktTotalPosPnl mPre).toNat : Int) + (acctMktInsFronted mPre).toNat) * D_PNL)
    (hUniq : ∀ mOther, c'.accts mktKey = some mOther → mOther = m') (hOiEq' : (acctMktOiLong m').toNat = (acctMktOiShort m').toNat)
    (hOiL' : (acctMktOiLong m').toNat ≤ (acctMktRawBasisLong m').toNat) (hOiS' : (acctMktOiShort m').toNat ≤ (acctMktRawBasisShort m').toNat)
    (hAdlL' : (acctMktRawBasisLong m').toNat * (acctMktAdlLong m').toNat ≤ (acctMktOiLong m').toNat * ADL_ONE.toNat)
    (hAdlS' : (acctMktRawBasisShort m').toNat * (acctMktAdlShort m').toNat ≤ (acctMktOiShort m').toNat * ADL_ONE.toNat)
    (hRL' : (acctMktRawBasisLong m').toNat + svmPflSideRaw mktKey SIDE_LONG fData sClk = (acctMktRawBasisLong mPre).toNat + svmPflSideRaw mktKey SIDE_LONG fData sPost)
    (hRS' : (acctMktRawBasisShort m').toNat + svmPflSideRaw mktKey SIDE_SHORT fData sClk = (acctMktRawBasisShort mPre).toNat + svmPflSideRaw mktKey SIDE_SHORT fData sPost)
    (hKL' : acctMktKLong m' = acctMktKLong mPre) (hKS' : acctMktKShort m' = acctMktKShort mPre)
    (hSlk' : ((acctMktRealizedPool m').toNat : Int) * D_PNL - (((acctMktTotalPosPnl m').toNat : Int) + (acctMktInsFronted m').toNat) * D_PNL +
        svmPflSideUnreal mktKey SIDE_LONG (acctMktKLong m').toNat fData sPost + svmPflSideUnreal mktKey SIDE_SHORT (acctMktKShort m').toNat fData sPost ≥
      ((acctMktRealizedPool mPre).toNat : Int) * D_PNL - (((acctMktTotalPosPnl mPre).toNat : Int) + (acctMktInsFronted mPre).toNat) * D_PNL +
        svmPflSideUnreal mktKey SIDE_LONG (acctMktKLong mPre).toNat fData sClk + svmPflSideUnreal mktKey SIDE_SHORT (acctMktKShort mPre).toNat fData sClk) :
    ChainMktPnlSolventInv df c' mktKey pflKeys := by
  refine ⟨hNd, hCover', fun m'' hM'' _ _ _ => ?_⟩
  rw [hUniq m'' hM'']; obtain ⟨_, hSumL0, hSumS0, _, _, _, _, hSolv0⟩ := hPreInv
  have hSL := sumChainLegs_update_one_key (legSideRawBasis df c mktKey SIDE_LONG) (legSideRawBasis df c' mktKey SIDE_LONG) MAX_LEGS.toNat pflKeys pOpKey hNd hMemPOp fun k _ hkP i hi => (hOthPfl k hkP i hi).1
  have hSS := sumChainLegs_update_one_key (legSideRawBasis df c mktKey SIDE_SHORT) (legSideRawBasis df c' mktKey SIDE_SHORT) MAX_LEGS.toNat pflKeys pOpKey hNd hMemPOp fun k _ hkP i hi => (hOthPfl k hkP i hi).2.1
  change _ + sumN (legSideRawBasis df c mktKey SIDE_LONG pOpKey) MAX_LEGS.toNat = _ + sumN (legSideRawBasis df c' mktKey SIDE_LONG pOpKey) MAX_LEGS.toNat at hSL
  change _ + sumN (legSideRawBasis df c mktKey SIDE_SHORT pOpKey) MAX_LEGS.toNat = _ + sumN (legSideRawBasis df c' mktKey SIDE_SHORT pOpKey) MAX_LEGS.toNat at hSS
  rw [← hPreUnClk.2 mktKey SIDE_LONG, hPostUn.2 mktKey SIDE_LONG] at hSL; rw [← hPreUnClk.2 mktKey SIDE_SHORT, hPostUn.2 mktKey SIDE_SHORT] at hSS
  have hUnUp : ∀ (sd : UInt8) (kSide : Nat), (sd = SIDE_LONG ∨ sd = SIDE_SHORT) →
      sumChainLegsInt (legSideUnrealInt df c' mktKey sd kSide) MAX_LEGS.toNat pflKeys - svmPflSideUnreal mktKey sd kSide fData sPost =
      sumChainLegsInt (legSideUnrealInt df c mktKey sd kSide) MAX_LEGS.toNat pflKeys - svmPflSideUnreal mktKey sd kSide fData sClk := fun sd kSide hSd => by
    have hUp := sumListInt_update_one (fun k => sumListInt (legSideUnrealInt df c mktKey sd kSide k) (List.range MAX_LEGS.toNat))
      (fun k => sumListInt (legSideUnrealInt df c' mktKey sd kSide k) (List.range MAX_LEGS.toNat)) pflKeys pOpKey hNd hMemPOp fun k _ hkP => sumListInt_congr _ _ _ fun i hi => by
        rw [legSideUnrealInt_eq_mul, legSideUnrealInt_eq_mul]; have ho := hOthPfl k hkP i (List.mem_range.mp hi)
        rcases hSd with rfl | rfl
        · rw [ho.1, ho.2.2.1]
        · rw [ho.2.1, ho.2.2.2]
    change sumChainLegsInt (legSideUnrealInt df c' mktKey sd kSide) MAX_LEGS.toNat pflKeys = sumChainLegsInt (legSideUnrealInt df c mktKey sd kSide) MAX_LEGS.toNat pflKeys -
      sumListInt (legSideUnrealInt df c mktKey sd kSide pOpKey) (List.range MAX_LEGS.toNat) + sumListInt (legSideUnrealInt df c' mktKey sd kSide pOpKey) (List.range MAX_LEGS.toNat) at hUp
    rw [← hPreUnClk.1 mktKey sd kSide, hPostUn.1 mktKey sd kSide] at hUp; omega
  have hUnL := hUnUp SIDE_LONG (acctMktKLong mPre).toNat (Or.inl rfl); have hUnS := hUnUp SIDE_SHORT (acctMktKShort mPre).toNat (Or.inr rfl)
  rw [congrArg UInt64.toNat hKL', congrArg UInt64.toNat hKS']; rw [hKL', hKS'] at hSlk'
  exact ⟨hOiEq', raw_step_1 hSumL0 hSL hRL', raw_step_1 hSumS0 hSS hRS', hOiL', hOiS', hAdlL', hAdlS', slack_step_1 hSolv0 rfl rfl hUnL hUnS hSlk'⟩

/-! ### 3. Public Op 10 Preservation Theorem -/

/-- **Uniform Chain-Level P&L-Solvency & Leg-Coherence Preservation (`op10_refreshLeg_preserves_pnlSolvent`)**:
    Compiled `Op 10` (`Program.handleRefreshLeg`) preserves `ChainMktPnlSolventInv` and `ChainMktLegCoherent`
    for every live market `mktKey` of deployment `df` across both `optFlag == 2` (`probeBankrupt`)
    and `optFlag == 0` (`settleAndRefreshLeg` + `freeLegIfEmpty`). -/
theorem op10_refreshLeg_preserves_pnlSolvent
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}
    {mktKey : Pubkey} {pflKeys : List Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleRefreshLeg ACC_MEM_LO
             (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost)
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hCoh : ChainMktLegCoherent df c mktKey)
    (hNoSat : ChainMktNoSatLoss df c mktKey) :
    ∃ pflKeys',
      ChainMktPnlSolventInv df (commitTx c metas signers sPost) mktKey pflKeys' ∧
      ChainMktLegCoherent df (commitTx c metas signers sPost) mktKey := by
  obtain ⟨d, mOp, pOp, curSlot, slotIdx, sClk, e⟩ := op10_parse_and_run hB hOk
  obtain ⟨mOp', pOp', cf⟩ := op10_commit_facts (mktKey := mktKey) hB e hInv.2.1
  let c' := commitTx c metas signers sPost; let dKey := (metas[0]'e.h0).key; let mOpKey := (metas[1]'e.h1).key; let pOpKey := (metas[2]'e.h2).key
  let dData := opData c metas signers 0; let mData := opData c metas signers 1; let fData := opData c metas signers 2
  have hdV : DexPtrValid dData := e.hdV; have hmV : MktPtrValid mData := e.hmV; have hfV : PflPtrValid fData := e.hfV
  have hPreClk : ∀ x, inSpan fData PflOff.size x → sClk.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hx => e.hClkAcc x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB e.h2 e.hnd2) hx.1)
  have hPreMClk : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sClk.readU64 (mData + o) = byteArrayReadU64 mOp.data o.toNat := fun o ho =>
    (readU64_eq_of_memEqRange (hmV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1 fun x hx => e.hClkAcc x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB e.h1 e.hnd1) (hmV.inSpan_sub ho hx).1)).trans
      (serializeTx_slot_readU64_at c metas signers ix df.percProgId hB e.h1 e.hnd1 e.hMGet o (by rw [e.hLiveMOp.2.1]; exact ho))
  have hPreMStClk : sClk.readU8 (mData + MktOff.status) = acctMktStatus mOp := by
    have hNw := (hmV.off_noWrap (off := MktOff.status) (w := 1) (by decide) (by decide)).2.1; have h1n : (1 : UInt64).toNat = 1 := rfl; change sClk.mem (mData + MktOff.status) = byteArrayRead mOp.data MktOff.status.toNat
    rw [e.hClkAcc _ (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB e.h1 e.hnd1) (hmV.inSpan_sub (off := MktOff.status) (w := 1) (by decide) ⟨Nat.le_refl _, by omega⟩).1)]
    exact serializeTx_slot_readU8_at c metas signers ix df.percProgId hB e.h1 e.hnd1 e.hMGet MktOff.status (by rw [e.hLiveMOp.2.1]; decide)
  have hPostM64 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → byteArrayReadU64 mOp'.data o.toNat = sPost.readU64 (mData + o) := fun o ho => by have h := cf.hMU64' o.toNat (by rw [e.hLiveMOp.2.1]; exact ho); rwa [UInt64.ofNat_toNat] at h
  have hPostMSt : acctMktStatus mOp' = sPost.readU8 (mData + MktOff.status) := by unfold acctMktStatus; have h := cf.hMByte' MktOff.status.toNat (by rw [e.hLiveMOp.2.1]; decide); rwa [UInt64.ofNat_toNat] at h
  refine ⟨pflKeys, ?_⟩
  by_cases hDex : dKey = df.dexKey
  · have hDexP : acctPflDex pOp = df.dexKey := e.hDexP.trans hDex; have hDexP' : acctPflDex pOp' = df.dexKey := cf.hPOp'Dex.trans hDexP
    have hDexM : acctMktDex mOp = df.dexKey := e.hDexM.trans hDex; have hMemPOp : pOpKey ∈ pflKeys := hInv.2.1 pOpKey pOp e.hPGet e.hLivePOp hDexP
    have hPreUnClk := txSlot_pfl_unreal_pre hB e.h2 e.hnd2 e.hPGet e.hLivePOp hDexP hPreClk
    have hPostUn := commitTx_pfl_unreal_post hB e.h2 e.hnd2 e.hPGet e.hLivePOp cf.hPOp' cf.hPSz' cf.hPByte' cf.hPU64' cf.hPPk' cf.hPOp'Live hDexP'
    have hSvmCohPre : SvmPflMktCoherent mktKey fData sClk := svm_coh_pre hB e.h2 e.hnd2 e.hPGet e.hLivePOp hDexP hPreClk hCoh
    have hCohPostOfSvm : SvmPflMktCoherent mktKey fData sPost → ChainMktLegCoherent df c' mktKey := fun hSC pK p i hP' hLP' hDP' hi hAct hMkt => by
      by_cases hP : pK = pOpKey; · subst hP; rw [cf.hPOp'] at hP'; cases hP'; exact coh_mkt_post hB e.h2 e.hnd2 e.hPGet e.hLivePOp cf.hPByte' cf.hPU64' cf.hPPk' hSC hi hAct hMkt
      · exact hCoh pK p i (cf.hNonPflBack pK p hP hP' hLP') hLP' hDP' hi hAct hMkt
    have hCohOfLeg5 : (∀ j < 8, Leg5Eq fData sClk sPost j) → (∀ sd, svmPflSideRaw mktKey sd fData sPost = svmPflSideRaw mktKey sd fData sClk) ∧
        (∀ sd kSide, svmPflSideUnreal mktKey sd kSide fData sPost = svmPflSideUnreal mktKey sd kSide fData sClk) ∧ SvmPflMktCoherent mktKey fData sPost := fun hL5 =>
      ⟨fun sd => sumN_congr _ _ 8 fun j hj => by obtain ⟨h1, h2, h3, h4, _⟩ := hL5 j hj; unfold svmLegSideRaw ProofC_WindDownLiveness.svmLegSideRaw; dsimp only; rw [h1, h2, h3, h4],
       fun sd kSide => svmPflSideUnreal_congr fun j hj => by obtain ⟨h1, h2, h3, h4, h5⟩ := hL5 j hj; unfold svmLegSideUnreal; dsimp only; rw [h1, h2, h3, h4, h5],
       fun j hj hA hM => by obtain ⟨h1, h2, h3, h4, _⟩ := hL5 j hj; rw [h2, h4]; exact hSvmCohPre j hj (by rwa [← h1]) (by rwa [← h3])⟩
    by_cases hMktEq : mOpKey = mktKey
    · have hMGetT : c.accts mktKey = some mOp := hMktEq ▸ e.hMGet; have hMOp'T : c'.accts mktKey = some mOp' := hMktEq ▸ cf.hMOp'
      by_cases hStAct' : acctMktStatus mOp' = STATUS_ACTIVE
      · rcases e.hBranch with ⟨hM64, hMSt, hLeg5⟩ | ⟨sf, sSet, hSet, hFree⟩
        · have hMFieldEq : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → byteArrayReadU64 mOp'.data o.toNat = byteArrayReadU64 mOp.data o.toNat := fun o ho => (hPostM64 o ho).trans ((hM64 o ho).trans (hPreMClk o ho))
          have hStPre : acctMktStatus mOp = STATUS_ACTIVE := by rw [← hPreMStClk, ← hMSt, ← hPostMSt]; exact hStAct'
          obtain ⟨hRawEq, hUnEq, hCohPost⟩ := hCohOfLeg5 hLeg5; have hPreInv := hInv.2.2 mOp hMGetT e.hLiveMOp hDexM hStPre
          refine ⟨op10_lift_to_chain hInv.1 hMemPOp cf.hCover' cf.hOthPfl ⟨hPreUnClk.2.2.2.1, hPreUnClk.2.2.2.2⟩ ⟨hPostUn.2.2.2.1, hPostUn.2.2.2.2⟩
            hPreInv (fun mO h => by rw [hMOp'T] at h; cases h; rfl)
            (by unfold acctMktOiLong acctMktOiShort; rw [hMFieldEq MktOff.oiLong (by decide), hMFieldEq MktOff.oiShort (by decide)]; exact hPreInv.1)
            (by unfold acctMktOiLong acctMktRawBasisLong; rw [hMFieldEq MktOff.oiLong (by decide), hMFieldEq MktOff.rawBasisLong (by decide)]; exact hPreInv.2.2.2.1)
            (by unfold acctMktOiShort acctMktRawBasisShort; rw [hMFieldEq MktOff.oiShort (by decide), hMFieldEq MktOff.rawBasisShort (by decide)]; exact hPreInv.2.2.2.2.1)
            (by unfold acctMktRawBasisLong acctMktAdlLong acctMktOiLong; rw [hMFieldEq MktOff.rawBasisLong (by decide), hMFieldEq MktOff.adlLong (by decide), hMFieldEq MktOff.oiLong (by decide)]; exact hPreInv.2.2.2.2.2.1)
            (by unfold acctMktRawBasisShort acctMktAdlShort acctMktOiShort; rw [hMFieldEq MktOff.rawBasisShort (by decide), hMFieldEq MktOff.adlShort (by decide), hMFieldEq MktOff.oiShort (by decide)]; exact hPreInv.2.2.2.2.2.2.1)
            (by unfold acctMktRawBasisLong; rw [hMFieldEq MktOff.rawBasisLong (by decide), hRawEq SIDE_LONG]) (by unfold acctMktRawBasisShort; rw [hMFieldEq MktOff.rawBasisShort (by decide), hRawEq SIDE_SHORT])
            (by unfold acctMktKLong; exact hMFieldEq MktOff.kLong (by decide)) (by unfold acctMktKShort; exact hMFieldEq MktOff.kShort (by decide))
            (by unfold acctMktRealizedPool acctMktTotalPosPnl acctMktInsFronted acctMktKLong acctMktKShort; rw [hMFieldEq MktOff.realizedPool (by decide), hMFieldEq MktOff.totalPosPnl (by decide), hMFieldEq MktOff.insFronted (by decide), hUnEq SIDE_LONG _, hUnEq SIDE_SHORT _, hMFieldEq MktOff.kLong (by decide), hMFieldEq MktOff.kShort (by decide)]; exact Int.le_refl _),
            hCohPostOfSvm hCohPost⟩
        · have hFreeSpec := kernel_freeLegIfEmpty_spec fData slotIdx sSet sPost hfV e.hSlotN hFree
          have hFreeM64 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sPost.readU64 (mData + o) = sSet.readU64 (mData + o) := fun o ho =>
            readU64_eq_of_memEqRange (hmV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1 fun x hx => hFreeSpec.1 x fun hfIn => not_inSpan_of_spansDisjoint e.hDisjMF (legPtrAt_inSpan_pfl hfV e.hSlotN hfIn) (hmV.inSpan_sub ho hx)
          have hSetSt : sSet.readU8 (mData + MktOff.status) = STATUS_ACTIVE := by
            have h1n : (1 : UInt64).toNat = 1 := rfl; have hNw := (hmV.off_noWrap (off := MktOff.status) (w := 1) (by decide) (by decide)).2.1
            have hEq : sPost.mem (mData + MktOff.status) = sSet.mem (mData + MktOff.status) := hFreeSpec.1 _ fun hfIn => not_inSpan_of_spansDisjoint e.hDisjMF (legPtrAt_inSpan_pfl hfV e.hSlotN hfIn) (hmV.inSpan_sub (off := MktOff.status) (w := 1) (by decide) ⟨Nat.le_refl _, by omega⟩)
            change sSet.mem (mData + MktOff.status) = STATUS_ACTIVE; rw [← hEq]; exact hPostMSt.symm.trans hStAct'
          have hSpecSet := kernel_settleAndRefreshLeg_spec dData mData fData slotIdx curSlot sf false sClk sSet hdV hmV hfV e.hSlotN e.hDisjDM e.hDisjDF e.hDisjMF e.hSpClk hSet
          have hClkSt : sClk.readU8 (mData + MktOff.status) = STATUS_ACTIVE := by
            obtain ⟨_, _, _, _, _, _, _, _, _, hAllowF, hStDisj, _⟩ := hSpecSet; rcases hStDisj with hEq | ⟨hSf, _⟩
            · rw [← hEq, hSetSt]
            · exact absurd (hAllowF rfl) hSf
          have hStPre : acctMktStatus mOp = STATUS_ACTIVE := hPreMStClk.symm.trans hClkSt
          have hSvmNoSat := txSlot_noSatLoss_pre hB e.h1 e.h2 e.hnd1 e.hnd2 hMktEq hMGetT e.hLiveMOp hDexM hStPre e.hPGet e.hLivePOp hDexP (fun x hx => e.hClkAcc x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB e.h1 e.hnd1) hx.1)) hPreClk hNoSat
          have hSetSolv := settleAndRefreshLeg_preserves_svmPnlSolvent dData mData fData slotIdx curSlot sf false mktKey sClk sSet hdV hmV hfV e.hSlotN e.hDisjDM e.hDisjDF e.hDisjMF e.hSpClk hSvmCohPre e.hSlotAct (e.hSlotMkt.trans hMktEq) hSetSt (hSvmNoSat slotIdx.toNat e.hSlotN) hSet
          have hFreePnl := freeLegIfEmpty_preserves_pnl hfV e.hSlotN hFree; have hPreInv := hInv.2.2 mOp hMGetT e.hLiveMOp hDexM hStPre
          have hM'Eq : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → byteArrayReadU64 mOp'.data o.toNat = sSet.readU64 (mData + o) := fun o ho => (hPostM64 o ho).trans (hFreeM64 o ho)
          have hKL' : acctMktKLong mOp' = acctMktKLong mOp := by unfold acctMktKLong; rw [hM'Eq MktOff.kLong (by decide), hSetSolv.2.2.1, hPreMClk MktOff.kLong (by decide)]
          have hKS' : acctMktKShort mOp' = acctMktKShort mOp := by unfold acctMktKShort; rw [hM'Eq MktOff.kShort (by decide), hSetSolv.2.2.2.1, hPreMClk MktOff.kShort (by decide)]
          have hKLClk : (acctMktKLong mOp).toNat = (sClk.readU64 (mData + MktOff.kLong)).toNat := by unfold acctMktKLong; rw [hPreMClk MktOff.kLong (by decide)]
          have hKSClk : (acctMktKShort mOp).toNat = (sClk.readU64 (mData + MktOff.kShort)).toNat := by unfold acctMktKShort; rw [hPreMClk MktOff.kShort (by decide)]
          have hKLSet : (acctMktKLong mOp').toNat = (sSet.readU64 (mData + MktOff.kLong)).toNat := by rw [hKL', hKLClk, hSetSolv.2.2.1]
          have hKSSet : (acctMktKShort mOp').toNat = (sSet.readU64 (mData + MktOff.kShort)).toNat := by rw [hKS', hKSClk, hSetSolv.2.2.2.1]
          have hPoolPost : ((acctMktRealizedPool mOp').toNat : Int) * D_PNL - (((acctMktTotalPosPnl mOp').toNat : Int) + (acctMktInsFronted mOp').toNat) * D_PNL = svmMktPoolNetInt mData sSet := by
            unfold acctMktRealizedPool acctMktTotalPosPnl acctMktInsFronted svmMktPoolNetInt; rw [hM'Eq MktOff.realizedPool (by decide), hM'Eq MktOff.totalPosPnl (by decide), hM'Eq MktOff.insFronted (by decide)]
          have hPoolPre : ((acctMktRealizedPool mOp).toNat : Int) * D_PNL - (((acctMktTotalPosPnl mOp).toNat : Int) + (acctMktInsFronted mOp).toNat) * D_PNL = svmMktPoolNetInt mData sClk := by
            unfold acctMktRealizedPool acctMktTotalPosPnl acctMktInsFronted svmMktPoolNetInt; rw [hPreMClk MktOff.realizedPool (by decide), hPreMClk MktOff.totalPosPnl (by decide), hPreMClk MktOff.insFronted (by decide)]
          refine ⟨op10_lift_to_chain hInv.1 hMemPOp cf.hCover' cf.hOthPfl ⟨hPreUnClk.2.2.2.1, hPreUnClk.2.2.2.2⟩ ⟨hPostUn.2.2.2.1, hPostUn.2.2.2.2⟩
            hPreInv (fun mO h => by rw [hMOp'T] at h; cases h; rfl)
            (by unfold acctMktOiLong acctMktOiShort; rw [hM'Eq MktOff.oiLong (by decide), hM'Eq MktOff.oiShort (by decide), hSetSolv.2.2.2.2.1, hSetSolv.2.2.2.2.2.1, hPreMClk MktOff.oiLong (by decide), hPreMClk MktOff.oiShort (by decide)]; exact hPreInv.1)
            (by unfold acctMktOiLong acctMktRawBasisLong; rw [hM'Eq MktOff.oiLong (by decide), hM'Eq MktOff.rawBasisLong (by decide), hSetSolv.2.2.2.2.1, hSetSolv.2.2.2.2.2.2.1, hPreMClk MktOff.oiLong (by decide), hPreMClk MktOff.rawBasisLong (by decide)]; exact hPreInv.2.2.2.1)
            (by unfold acctMktOiShort acctMktRawBasisShort; rw [hM'Eq MktOff.oiShort (by decide), hM'Eq MktOff.rawBasisShort (by decide), hSetSolv.2.2.2.2.2.1, hSetSolv.2.2.2.2.2.2.2.1, hPreMClk MktOff.oiShort (by decide), hPreMClk MktOff.rawBasisShort (by decide)]; exact hPreInv.2.2.2.2.1)
            (by unfold acctMktRawBasisLong acctMktAdlLong acctMktOiLong; rw [hM'Eq MktOff.rawBasisLong (by decide), hM'Eq MktOff.adlLong (by decide), hM'Eq MktOff.oiLong (by decide), hSetSolv.2.2.2.2.2.2.1, hSetSolv.2.2.2.2.2.2.2.2.1, hSetSolv.2.2.2.2.1, hPreMClk MktOff.rawBasisLong (by decide), hPreMClk MktOff.adlLong (by decide), hPreMClk MktOff.oiLong (by decide)]; exact hPreInv.2.2.2.2.2.1)
            (by unfold acctMktRawBasisShort acctMktAdlShort acctMktOiShort; rw [hM'Eq MktOff.rawBasisShort (by decide), hM'Eq MktOff.adlShort (by decide), hM'Eq MktOff.oiShort (by decide), hSetSolv.2.2.2.2.2.2.2.1, hSetSolv.2.2.2.2.2.2.2.2.2.1, hSetSolv.2.2.2.2.2.1, hPreMClk MktOff.rawBasisShort (by decide), hPreMClk MktOff.adlShort (by decide), hPreMClk MktOff.oiShort (by decide)]; exact hPreInv.2.2.2.2.2.2.1)
            (by unfold acctMktRawBasisLong; rw [hM'Eq MktOff.rawBasisLong (by decide), hSetSolv.2.2.2.2.2.2.1, hPreMClk MktOff.rawBasisLong (by decide), hFreePnl.1 mktKey SIDE_LONG, hSetSolv.2.2.2.2.2.2.2.2.2.2.2.2.1 mktKey SIDE_LONG])
            (by unfold acctMktRawBasisShort; rw [hM'Eq MktOff.rawBasisShort (by decide), hSetSolv.2.2.2.2.2.2.2.1, hPreMClk MktOff.rawBasisShort (by decide), hFreePnl.1 mktKey SIDE_SHORT, hSetSolv.2.2.2.2.2.2.2.2.2.2.2.2.1 mktKey SIDE_SHORT])
            hKL' hKS' (by rw [hPoolPost, hPoolPre, hFreePnl.2.1, hFreePnl.2.1, hKLSet, hKSSet, hKLClk, hKSClk]; exact hSetSolv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
            hCohPostOfSvm (hFreePnl.2.2 mktKey (hSetSolv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 mktKey hSvmCohPre))⟩
      · refine ⟨pnlSolventInv_of_not_active_post hInv.1 cf.hCover' (fun m' hM' _ _ => by rw [hMOp'T] at hM'; cases hM'; exact hStAct'), hCohPostOfSvm ?_⟩
        rcases e.hBranch with ⟨_, _, hLeg5⟩ | ⟨sf, sSet, hSet, hFree⟩
        · exact (hCohOfLeg5 hLeg5).2.2
        · exact (freeLegIfEmpty_preserves_pnl hfV e.hSlotN hFree).2.2 mktKey ((settleAndRefreshLeg_preserves_svm_side hdV hmV hfV e.hSlotN e.hDisjDM e.hDisjDF e.hDisjMF e.hSpClk hSet).2.2.2.2.2.2.2.2.2 mktKey hSvmCohPre)
    · have hFramePfl : (∀ sd, svmPflSideRaw mktKey sd fData sPost = svmPflSideRaw mktKey sd fData sClk) ∧
          (∀ sd kSide, svmPflSideUnreal mktKey sd kSide fData sPost = svmPflSideUnreal mktKey sd kSide fData sClk) ∧ SvmPflMktCoherent mktKey fData sPost := by
        rcases e.hBranch with ⟨_, _, hLeg5⟩ | ⟨sf, sSet, hSet, hFree⟩
        · exact hCohOfLeg5 hLeg5
        · have hSetFr := settleAndRefreshLeg_otherMkt_frame dData mData fData slotIdx curSlot sf false mktKey sClk sSet hdV hmV hfV e.hSlotN e.hDisjDM e.hDisjDF e.hDisjMF e.hSpClk (Or.inr (by rw [e.hSlotMkt]; exact hMktEq)) hSet
          have hFreeFr := freeLegIfEmpty_preserves_pnl hfV e.hSlotN hFree
          exact ⟨fun sd => (hFreeFr.1 mktKey sd).trans (hSetFr.1 sd), fun sd kSide => (hFreeFr.2.1 mktKey sd kSide).trans (hSetFr.2.1 sd kSide), hFreeFr.2.2 mktKey (hSetFr.2.2.1 hSvmCohPre)⟩
      refine ⟨⟨hInv.1, cf.hCover', fun m' hM' hLM' hDM' hSt' => ?_⟩, hCohPostOfSvm hFramePfl.2.2⟩
      have hMPre : c.accts mktKey = some m' := cf.hNonMktBack mktKey m' (fun h => hMktEq h.symm) hM' hLM'; have hPreInv := hInv.2.2 m' hMPre hLM' hDM' hSt'
      exact (op10_lift_to_chain hInv.1 hMemPOp cf.hCover' cf.hOthPfl ⟨hPreUnClk.2.2.2.1, hPreUnClk.2.2.2.2⟩ ⟨hPostUn.2.2.2.1, hPostUn.2.2.2.2⟩ hPreInv (fun _ h => by rw [hM'] at h; cases h; rfl) hPreInv.1 hPreInv.2.2.2.1 hPreInv.2.2.2.2.1 hPreInv.2.2.2.2.2.1 hPreInv.2.2.2.2.2.2.1 (by rw [hFramePfl.1 SIDE_LONG]) (by rw [hFramePfl.1 SIDE_SHORT]) rfl rfl (by rw [hFramePfl.2.1 SIDE_LONG, hFramePfl.2.1 SIDE_SHORT]; exact Int.le_refl _)).2.2 m' hM' hLM' hDM' hSt'
  · refine ⟨pnlSolventInv_preserved_by_frame hInv cf.hCover' (fun k _ i hi => ?_) (fun m' hM' hmL hmD hmA => ?_), fun pK p i hP' hLP' hDP' hi hAct hMkt => ?_⟩
    · by_cases hP : k = pOpKey
      · subst hP; have hDexP0 : acctPflDex pOp = dKey := e.hDexP
        have hNL : isLiveDexPflBool df pOp = false := Bool.eq_false_iff.mpr fun h => hDex (hDexP0 ▸ (isLiveDexPflBool_eq_true_iff.mp h).2)
        have hNL' : isLiveDexPflBool df pOp' = false := Bool.eq_false_iff.mpr fun h => hDex (hDexP0 ▸ cf.hPOp'Dex ▸ (isLiveDexPflBool_eq_true_iff.mp h).2)
        unfold legSideRawBasis legSideEntryK; rw [e.hPGet, cf.hPOp']; dsimp only; rw [hNL, hNL']; simp
      · exact cf.hOthPfl k hP i hi
    · have hkM : mktKey ≠ mOpKey := fun h => hDex (by subst h; rw [cf.hMOp'] at hM'; cases hM'; exact e.hDexM.symm.trans (cf.hMOp'Dex.symm.trans hmD))
      exact ⟨m', cf.hNonMktBack mktKey m' hkM hM' hmL, hmL, hmD, hmA, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have hkP : pK ≠ pOpKey := fun h => hDex (by subst h; rw [cf.hPOp'] at hP'; cases hP'; exact e.hDexP.symm.trans (cf.hPOp'Dex.symm.trans hDP'))
      exact hCoh pK p i (cf.hNonPflBack pK p hkP hP' hLP') hLP' hDP' hi hAct hMkt

end Percolator.Verify.PnlSolventOp10
