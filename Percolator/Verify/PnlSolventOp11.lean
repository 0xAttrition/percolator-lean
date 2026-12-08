/-
  Percolator.Verify.PnlSolventOp11
  Uniform Chain-Level P&L-Solvency & Leg-Coherence Preservation for Compiled `Op 11`
  (`Program.handleTrade`, modes `0..4`) across `AgaveTxBounds` (`op11_trade_preserves_pnlSolvent`).

  Strictly pure Lean 4 Core (`[propext, Classical.choice, Quot.sound]`):
  0 `sorry`, 0 custom `axiom`, 0 `bv_decide`, 0 `native_decide`,
  0 `maxHeartbeats` bumps, 0 warnings (`-DwarningAsError=true`).
-/
import Percolator.Verify.PnlSolventDispatchC
import Percolator.Verify.PnlSolventKernels
import Percolator.Verify.ProofC_WindDownLiveness

namespace Percolator.Verify.PnlSolventOp11

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.ChainPnlSolvent
open Percolator.Verify.PnlSolventKernels
open Percolator.Verify.PnlSolventDispatchC
open Percolator.Verify.ProofC_WindDownLiveness hiding legSideRawBasis isLiveDexPflBool isLiveDexPflBool_eq_true_iff svmLegSideRaw

/-! ### Section 1: Compact Footprint, Commit, & Leg-Coherence Helpers -/

private theorem tradeCoreFootprint_sub_spans {dData mData fLData fSData x : Ptr}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (h : TradeCoreFootprint dData mData fLData fSData x) :
    inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨
    inSpan fLData PflOff.size x ∨ inSpan fSData PflOff.size x := by
  have fD : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ DexOff.size.toNat → inSpan (dData + o) w x →
      inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan fLData PflOff.size x ∨ inSpan fSData PflOff.size x :=
    fun hw h => Or.inl (hd.inSpan_sub hw h)
  have fM : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ MktOff.size.toNat → inSpan (mData + o) w x →
      inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan fLData PflOff.size x ∨ inSpan fSData PflOff.size x :=
    fun hw h => Or.inr (Or.inl (hm.inSpan_sub hw h))
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  { exact fD (by decide) h }; { exact fM (by decide) h }; { exact fM (by decide) h }; { exact fD (by decide) h }
  { exact fD (by decide) h }; { exact fD (by decide) h }; { exact fM (by decide) h }; { exact fM (by decide) h }
  { exact fM (by decide) h }; { exact fM (by decide) h }; { exact fM (by decide) h }; { exact fM (by decide) h }
  { exact fM (by decide) h }; { exact fM (by decide) h }; { exact fM (by decide) h }; { exact fM (by decide) h }
  { exact fM (by decide) h }; { exact fM (by decide) h }
  { exact Or.inr (Or.inr (Or.inl (h.subset_pfl hfL))) }; exact Or.inr (Or.inr (Or.inr (h.subset_pfl hfS)))

private theorem tradeCoreFootprint_preserves_hdr_fields
    {dData mData fLData fSData : Ptr}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size) (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size) (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size) :
    (∀ x, inSpan (mData + 0) 4 x → ¬ TradeCoreFootprint dData mData fLData fSData x) ∧
    (∀ x, inSpan (mData + MktOff.dex) 32 x → ¬ TradeCoreFootprint dData mData fLData fSData x) ∧
    (∀ x, inSpan (fLData + 0) 4 x → ¬ TradeCoreFootprint dData mData fLData fSData x) ∧
    (∀ x, inSpan (fLData + PflOff.dex) 32 x → ¬ TradeCoreFootprint dData mData fLData fSData x) ∧
    (∀ x, inSpan (fSData + 0) 4 x → ¬ TradeCoreFootprint dData mData fLData fSData x) ∧
    (∀ x, inSpan (fSData + PflOff.dex) 32 x → ¬ TradeCoreFootprint dData mData fLData fSData x) := by
  have hMSz : MktOff.size.toNat = 464 := rfl; have hFSz : PflOff.size.toNat = 976 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hm2 : mData.toNat + 464 < 2 ^ 64 := by have := hm.2; rw [hMSz] at this; exact this
  have hPflNo : ∀ (fX : Ptr), PflPtrValid fX → ∀ o len : UInt64,
      (o.toNat + len.toNat ≤ 16 ∨ (24 ≤ o.toNat ∧ o.toNat + len.toNat ≤ 88)) →
      ∀ x, inSpan (fX + o) len x → ¬ PflMutableFootprint fX x := fun fX hfX o len ho x hx hpm => by
    have hf2 : fX.toNat + 976 < 2 ^ 64 := by have := hfX.2; rw [hFSz] at this; exact this
    have hxb := inSpan_add_bounds (by rcases ho with h1 | h2 <;> omega) hx
    have c1 : PflOff.capital.toNat = 88 := rfl; have c2 : PflOff.totalLockedMm.toNat = 16 := rfl
    have c3 : PflOff.totalMm.toNat = 96 := rfl; have c4 : PflOff.totalIm.toNat = 104 := rfl
    have c5 : PflOff.headerSize.toNat = 144 := rfl; have c6 : (PflOff.size - PflOff.headerSize).toNat = 832 := rfl
    rcases hpm with h|h|h|h|h
    { have := inSpan_add_bounds (by omega) h; rcases ho with h1 | h2 <;> omega }
    { have := inSpan_add_bounds (by omega) h; rcases ho with h1 | h2 <;> omega }
    { have := inSpan_add_bounds (by omega) h; rcases ho with h1 | h2 <;> omega }
    { have := inSpan_add_bounds (by omega) h; rcases ho with h1 | h2 <;> omega }
    have := inSpan_add_bounds (by omega) h; rcases ho with h1 | h2 <;> omega
  have hMNo : ∀ (o len : UInt64), o.toNat + len.toNat ≤ 176 →
      ∀ x, inSpan (mData + o) len x → ¬ TradeCoreFootprint dData mData fLData fSData x := fun o len ho x hx ht => by
    have hxm := hm.inSpan_sub (by rw [hMSz]; omega) hx; have hxb := inSpan_add_bounds (by omega) hx
    have m1 : MktOff.insurance.toNat = 184 := rfl; have m2 : MktOff.insFronted.toNat = 360 := rfl
    have m3 : MktOff.realizedPool.toNat = 176 := rfl; have m4 : MktOff.totalPosPnl.toNat = 192 := rfl
    have m5 : MktOff.oiLong.toNat = 208 := rfl; have m6 : MktOff.oiShort.toNat = 216 := rfl
    have m7 : MktOff.rawBasisLong.toNat = 224 := rfl; have m8 : MktOff.rawBasisShort.toNat = 232 := rfl
    have m9 : MktOff.adlLong.toNat = 240 := rfl; have m10 : MktOff.adlShort.toNat = 248 := rfl
    have m11 : MktOff.activeLegs.toNat = 288 := rfl; have m12 : MktOff.rewardAccrued.toNat = 304 := rfl
    have m13 : MktOff.cumFronted.toNat = 440 := rfl; have m14 : MktOff.cumRepaid.toNat = 448 := rfl
    rcases ht with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    { exact not_inSpan_of_spansDisjoint hDM.symm (hd.inSpan_sub (by decide) h) hxm }
    { have := inSpan_add_bounds (by omega) h; omega }; { have := inSpan_add_bounds (by omega) h; omega }
    { exact not_inSpan_of_spansDisjoint hDM.symm (hd.inSpan_sub (by decide) h) hxm }
    { exact not_inSpan_of_spansDisjoint hDM.symm (hd.inSpan_sub (by decide) h) hxm }
    { exact not_inSpan_of_spansDisjoint hDM.symm (hd.inSpan_sub (by decide) h) hxm }
    { have := inSpan_add_bounds (by omega) h; omega }; { have := inSpan_add_bounds (by omega) h; omega }
    { have := inSpan_add_bounds (by omega) h; omega }; { have := inSpan_add_bounds (by omega) h; omega }
    { have := inSpan_add_bounds (by omega) h; omega }; { have := inSpan_add_bounds (by omega) h; omega }
    { have := inSpan_add_bounds (by omega) h; omega }; { have := inSpan_add_bounds (by omega) h; omega }
    { have := inSpan_add_bounds (by omega) h; omega }; { have := inSpan_add_bounds (by omega) h; omega }
    { have := inSpan_add_bounds (by omega) h; omega }; { have := inSpan_add_bounds (by omega) h; omega }
    { exact not_inSpan_of_spansDisjoint hMFL (h.subset_pfl hfL) hxm }
    exact not_inSpan_of_spansDisjoint hMFS (h.subset_pfl hfS) hxm
  have hPNo : ∀ (fA fB : Ptr) (hfA : PflPtrValid fA) (hfB : PflPtrValid fB)
      (hDFA : spansDisjoint dData DexOff.size fA PflOff.size) (hMFA : spansDisjoint mData MktOff.size fA PflOff.size)
      (hAB : spansDisjoint fA PflOff.size fB PflOff.size)
      (o len : UInt64) (_ : o.toNat + len.toNat ≤ 16 ∨ (24 ≤ o.toNat ∧ o.toNat + len.toNat ≤ 88)),
      ∀ x, inSpan (fA + o) len x → ¬ TradeCoreFootprint dData mData fA fB x := fun fA fB hfA hfB hDFA hMFA hAB o len ho x hx ht => by
    have hxf := hfA.inSpan_sub (by rw [hFSz]; rcases ho with h1 | h2 <;> omega) hx
    rcases ht with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    { exact not_inSpan_of_spansDisjoint hDFA.symm (hd.inSpan_sub (by decide) h) hxf }
    { exact not_inSpan_of_spansDisjoint hMFA.symm (hm.inSpan_sub (by decide) h) hxf }
    { exact not_inSpan_of_spansDisjoint hMFA.symm (hm.inSpan_sub (by decide) h) hxf }
    { exact not_inSpan_of_spansDisjoint hDFA.symm (hd.inSpan_sub (by decide) h) hxf }
    { exact not_inSpan_of_spansDisjoint hDFA.symm (hd.inSpan_sub (by decide) h) hxf }
    { exact not_inSpan_of_spansDisjoint hDFA.symm (hd.inSpan_sub (by decide) h) hxf }
    { exact not_inSpan_of_spansDisjoint hMFA.symm (hm.inSpan_sub (by decide) h) hxf }; { exact not_inSpan_of_spansDisjoint hMFA.symm (hm.inSpan_sub (by decide) h) hxf }
    { exact not_inSpan_of_spansDisjoint hMFA.symm (hm.inSpan_sub (by decide) h) hxf }; { exact not_inSpan_of_spansDisjoint hMFA.symm (hm.inSpan_sub (by decide) h) hxf }
    { exact not_inSpan_of_spansDisjoint hMFA.symm (hm.inSpan_sub (by decide) h) hxf }; { exact not_inSpan_of_spansDisjoint hMFA.symm (hm.inSpan_sub (by decide) h) hxf }
    { exact not_inSpan_of_spansDisjoint hMFA.symm (hm.inSpan_sub (by decide) h) hxf }; { exact not_inSpan_of_spansDisjoint hMFA.symm (hm.inSpan_sub (by decide) h) hxf }
    { exact not_inSpan_of_spansDisjoint hMFA.symm (hm.inSpan_sub (by decide) h) hxf }; { exact not_inSpan_of_spansDisjoint hMFA.symm (hm.inSpan_sub (by decide) h) hxf }
    { exact not_inSpan_of_spansDisjoint hMFA.symm (hm.inSpan_sub (by decide) h) hxf }; { exact not_inSpan_of_spansDisjoint hMFA.symm (hm.inSpan_sub (by decide) h) hxf }
    { exact hPflNo fA hfA o len ho x hx h }
    exact not_inSpan_of_spansDisjoint hAB (h.subset_pfl hfB) hxf
  exact ⟨hMNo 0 4 (by decide), hMNo MktOff.dex 32 (by decide),
    hPNo fLData fSData hfL hfS hDFL hMFL hLS 0 4 (Or.inl (by decide)),
    hPNo fLData fSData hfL hfS hDFL hMFL hLS PflOff.dex 32 (Or.inr ⟨by decide, by decide⟩),
    fun x hx ht => hPNo fSData fLData hfS hfL hDFS hMFS hLS.symm 0 4 (Or.inl (by decide)) x hx ht.symm_pfl,
    fun x hx ht => hPNo fSData fLData hfS hfL hDFS hMFS hLS.symm PflOff.dex 32 (Or.inr ⟨by decide, by decide⟩) x hx ht.symm_pfl⟩

private theorem txSlot_legOff_eq {fData : Ptr} (hf : PflPtrValid fData) {j : Nat} (hj : j < 8) {o : UInt64} (ho : o.toNat < 104) :
    Program.legPtrAt fData (UInt64.ofNat j) + o = fData + UInt64.ofNat (legOffNat j + o.toNat) := by
  have hHdrP : PflOff.headerSize.toNat = 144 := rfl; have hStrP : PflOff.legStride.toNat = 104 := rfl
  have hSzP : PflOff.size.toNat = 976 := rfl; have hf2 : fData.toNat + 976 < 2 ^ 64 := by have := hf.2; rw [hSzP] at this; exact this
  apply UInt64.toNat_inj.mp
  have hLpE : (Program.legPtrAt fData (UInt64.ofNat j)).toNat = fData.toNat + 144 + j * 104 := by
    unfold Program.legPtrAt
    have hm1 : (UInt64.ofNat j * PflOff.legStride).toNat = j * 104 := by
      rw [UInt64.toNat_mul, UInt64.toNat_ofNat', hStrP, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [u64_add_toNat_noWrap (by rw [u64_add_toNat_noWrap (by rw [hHdrP]; omega), hm1, hHdrP]; omega),
      u64_add_toNat_noWrap (by rw [hHdrP]; omega), hm1, hHdrP]
  rw [u64_add_toNat_noWrap (by omega), hLpE, u64_add_ofNat_toNat_noWrap (by unfold legOffNat; rw [hHdrP, hStrP]; omega)]
  unfold legOffNat; rw [hHdrP, hStrP]; omega

private theorem svm_coh_of_pre
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hND : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {p : ChainAcct} (hGet : c.accts (metas[j]'hj).key = some p) (hLive : isLivePflAcct df.percProgId p)
    (hDex : acctPflDex p = df.dexKey) {s : SvmState}
    (hAgree : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    {mktKey : Pubkey} (hCoh : ChainMktLegCoherent df c mktKey) :
    SvmPflMktCoherent mktKey (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) s := by
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
  have hf := txSlot_spanValid df.percProgId hB hj hND hGet (sz := PflOff.size) hLive.2.1
  have hHdrP : PflOff.headerSize.toNat = 144 := rfl; have hStrP : PflOff.legStride.toNat = 104 := rfl
  have hSzP : PflOff.size.toNat = 976 := rfl
  have hf2 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + 976 < 2 ^ 64 := by
    have := hf.2; rw [hSzP] at this; exact this
  have hLo : ACC_MEM_LO.toNat ≤ fData.toNat := txSlot_dataPtr_ge_accLo df.percProgId hB hj hND
  have hAgr : ∀ x, inSpan fData PflOff.size x → s.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hx =>
    hAgree x (Nat.le_trans hLo hx.1)
  have hRd8 : ∀ idx < 8, ∀ o : UInt64, o.toNat < 104 →
      s.readU8 (Program.legPtrAt fData (UInt64.ofNat idx) + o) = byteArrayRead p.data (legOffNat idx + o.toNat) := fun idx hi o ho => by
    have hFit : legOffNat idx + o.toNat < 976 := by unfold legOffNat; rw [hHdrP, hStrP]; omega
    rw [txSlot_legOff_eq hf hi ho]
    have hNWu : (fData + UInt64.ofNat (legOffNat idx + o.toNat)).toNat = fData.toNat + (legOffNat idx + o.toNat) :=
      u64_add_ofNat_toNat_noWrap (by dsimp only [fData]; omega)
    change s.mem _ = _
    rw [hAgr _ ⟨by rw [hNWu]; dsimp only [fData]; omega, by rw [hNWu, hSzP]; dsimp only [fData]; omega⟩]
    have hS := serializeTx_slot_readU8_at c metas signers ix df.percProgId hB hj hND hGet (UInt64.ofNat (legOffNat idx + o.toNat))
      (by rw [hLive.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hFit)
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hS
  have hRd64 : ∀ idx < 8, ∀ o : UInt64, o.toNat + 8 ≤ 104 →
      s.readU64 (Program.legPtrAt fData (UInt64.ofNat idx) + o) = byteArrayReadU64 p.data (legOffNat idx + o.toNat) := fun idx hi o ho => by
    have hFit : legOffNat idx + o.toNat + 8 ≤ 976 := by unfold legOffNat; rw [hHdrP, hStrP]; omega
    rw [txSlot_legOff_eq hf hi (by omega), readU64_eq_of_memEqRange (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega) fun x hx =>
      hAgr x (hf.inSpan_sub (off := UInt64.ofNat (legOffNat idx + o.toNat)) (w := 8)
        (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hSzP]; exact hFit) hx)]
    have hS := serializeTx_slot_readU64_at c metas signers ix df.percProgId hB hj hND hGet (UInt64.ofNat (legOffNat idx + o.toNat))
      (by rw [hLive.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hFit)
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hS
  have hRdPk : ∀ idx < 8, readPubkey s (Program.legPtrAt fData (UInt64.ofNat idx) + LegOff.market) = acctLegMarket p idx := fun idx hi => by
    have hMO : LegOff.market.toNat = 16 := rfl
    have hFit : legOffNat idx + LegOff.market.toNat + 32 ≤ 976 := by unfold legOffNat; rw [hHdrP, hStrP, hMO]; omega
    rw [txSlot_legOff_eq hf hi (by decide), readPubkey_eq_of_memEqRange (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega) fun x hx =>
      hAgr x (hf.inSpan_sub (off := UInt64.ofNat (legOffNat idx + LegOff.market.toNat)) (w := 32)
        (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hSzP]; exact hFit) hx)]
    have hS := serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB hj hND hGet (UInt64.ofNat (legOffNat idx + LegOff.market.toNat))
      (by rw [hLive.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hFit)
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hS
  intro idx hi; dsimp only; intro hAct hMkt
  rw [hRd8 idx hi LegOff.active (by decide)] at hAct
  rw [hRdPk idx hi] at hMkt
  rw [hRd8 idx hi LegOff.side (by decide), hRd64 idx hi LegOff.rawBasis (by decide)]
  exact hCoh (metas[j]'hj).key p idx hGet hLive hDex hi hAct hMkt

private theorem svm_coh_to_commitTx
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hND : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {p p' : ChainAcct} (hGet : c.accts (metas[j]'hj).key = some p) (hLive : isLivePflAcct df.percProgId p)
    {sPost : SvmState}
    (hByte' : ∀ i < p.data.size, byteArrayRead p'.data i = sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i))
    (hU64' : ∀ off, off + 8 ≤ p.data.size → byteArrayReadU64 p'.data off = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off))
    (hPk' : ∀ off, off + 32 ≤ p.data.size → byteArrayReadPubkey p'.data off = readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off))
    {mktKey : Pubkey} (hSvmCoh : SvmPflMktCoherent mktKey (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) sPost)
    {slotIdx : Nat} (hi : slotIdx < MAX_LEGS.toNat) (hAct : acctLegActive p' slotIdx ≠ 0) (hMkt : acctLegMarket p' slotIdx = mktKey) :
    ((acctLegSide p' slotIdx = SIDE_FLAT ∧ acctLegRawBasis p' slotIdx = 0) ∨
     ((acctLegSide p' slotIdx = SIDE_LONG ∨ acctLegSide p' slotIdx = SIDE_SHORT) ∧ 0 < (acctLegRawBasis p' slotIdx).toNat)) := by
  have hi8 : slotIdx < 8 := hi; have hf := txSlot_spanValid df.percProgId hB hj hND hGet (sz := PflOff.size) hLive.2.1
  have hHdrP : PflOff.headerSize.toNat = 144 := rfl; have hStrP : PflOff.legStride.toNat = 104 := rfl
  have hSzP : p.data.size = 976 := hLive.2.1; have hMO : LegOff.market.toNat = 16 := rfl
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
  have hA : acctLegActive p' slotIdx = sPost.readU8 (Program.legPtrAt fData (UInt64.ofNat slotIdx) + LegOff.active) := by
    unfold acctLegActive; have : LegOff.active.toNat = 0 := rfl
    rw [hByte' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP]; omega), txSlot_legOff_eq hf hi8 (by decide)]; rfl
  have hS : acctLegSide p' slotIdx = sPost.readU8 (Program.legPtrAt fData (UInt64.ofNat slotIdx) + LegOff.side) := by
    unfold acctLegSide; have : LegOff.side.toNat = 1 := rfl
    rw [hByte' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP]; change _ + 1 < _; omega), txSlot_legOff_eq hf hi8 (by decide)]; rfl
  have hM : acctLegMarket p' slotIdx = readPubkey sPost (Program.legPtrAt fData (UInt64.ofNat slotIdx) + LegOff.market) := by
    unfold acctLegMarket; rw [hPk' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP, hMO]; omega), txSlot_legOff_eq hf hi8 (by decide)]
  have hR : acctLegRawBasis p' slotIdx = sPost.readU64 (Program.legPtrAt fData (UInt64.ofNat slotIdx) + LegOff.rawBasis) := by
    unfold acctLegRawBasis; rw [hU64' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP]; change _ + 48 + 8 ≤ _; omega), txSlot_legOff_eq hf hi8 (by decide)]
  rw [hS, hR]; exact hSvmCoh slotIdx hi8 (by rwa [← hA]) (by rwa [← hM])

private theorem legSide_eq_of_nonPfl
    {df : DeploymentFacts} {c c' : Chain} {k : Pubkey}
    (hBack : ∀ a', c'.accts k = some a' → isLivePflAcct df.percProgId a' → acctPflDex a' = df.dexKey → c.accts k = some a')
    (hKeep : ∀ a, c.accts k = some a → isLivePflAcct df.percProgId a → acctPflDex a = df.dexKey → c'.accts k = some a)
    (mktK : Pubkey) (sd : UInt8) (idx : Nat) :
    legSideRawBasis df c' mktK sd k idx = legSideRawBasis df c mktK sd k idx ∧
    legSideEntryK df c' mktK sd k idx = legSideEntryK df c mktK sd k idx := by
  by_cases hL : ∃ a, c.accts k = some a ∧ isLivePflAcct df.percProgId a ∧ acctPflDex a = df.dexKey
  · rcases hL with ⟨a, ha, haL, haD⟩; unfold legSideRawBasis legSideEntryK; rw [ha, hKeep a ha haL haD]; exact ⟨rfl, rfl⟩
  · have hNL : ∀ a, c.accts k = some a → isLiveDexPflBool df a = false := fun a ha =>
      Bool.eq_false_iff.mpr fun hT => let hP := isLiveDexPflBool_eq_true_iff.mp hT; hL ⟨a, ha, hP.1, hP.2⟩
    have hNL' : ∀ a', c'.accts k = some a' → isLiveDexPflBool df a' = false := fun a' ha' =>
      Bool.eq_false_iff.mpr fun hT => let hP := isLiveDexPflBool_eq_true_iff.mp hT; hL ⟨a', hBack a' ha' hP.1 hP.2, hP.1, hP.2⟩
    cases ha1 : c.accts k <;> cases ha2 : c'.accts k <;> unfold legSideRawBasis legSideEntryK <;> rw [ha1, ha2]
    · exact ⟨rfl, rfl⟩
    · dsimp only; rw [hNL' _ ha2]; simp
    · dsimp only; rw [hNL _ ha1]; simp
    · dsimp only; rw [hNL _ ha1, hNL' _ ha2]; simp

/-! ### Section 2: `Op 11` Stack Setup, `TrailSafe`, & `FreshCtxSafe` -/

private theorem step_stackAlloc_ex {sz spNew : UInt64} {rest : Ptr → SolanaM Unit} {sCur sPost : SvmState}
    (hAlign : (sz + 7) &&& 0xFFFFFFFFFFFFFFF8 = sz) (hSpEq : sCur.stackSp - sz = spNew)
    (h : (stackAlloc sz >>= rest) sCur = .ok () sPost) :
    ∃ sNxt : SvmState, sNxt.stackSp = spNew ∧ sNxt.mem = sCur.mem ∧ rest spNew sNxt = .ok () sPost := by
  rw [bind_ok_iff] at h; rcases h with ⟨p, sNxt, hA, hR⟩
  rw [stackAlloc_ok_iff, hAlign] at hA; rcases hA with ⟨hp, hs⟩
  have hpN : p = spNew := hp.trans hSpEq; have hSpN : sNxt.stackSp = spNew := by rw [hs]; exact hpN
  have hMem : sNxt.mem = sCur.mem := by rw [hs]
  rw [hpN] at hR; exact ⟨sNxt, hSpN, hMem, hR⟩

private theorem step_storeU64_band {base off v lo hi sp : UInt64} {rest : Unit → SolanaM Unit} {sCur sInit sPost : SvmState}
    (hSp : sCur.stackSp = sp) (hLo : lo.toNat ≤ base.toNat) (hHi : base.toNat + off.toNat + 8 ≤ hi.toNat)
    (hOut : ∀ x : UInt64, (x.toNat < lo.toNat ∨ hi.toNat ≤ x.toNat) → sCur.mem x = sInit.mem x)
    (h : (storeU64 base off v >>= rest) sCur = .ok () sPost) :
    ∃ sNxt : SvmState, sNxt.stackSp = sp ∧
      (∀ x : UInt64, (x.toNat < lo.toNat ∨ hi.toNat ≤ x.toNat) → sNxt.mem x = sInit.mem x) ∧
      sNxt.readU64 (base + off) = v ∧
      (∀ (q : Ptr), q.toNat + 8 ≤ base.toNat + off.toNat → sNxt.readU64 q = sCur.readU64 q) ∧
      rest () sNxt = .ok () sPost := by
  rw [bind_ok_iff] at h; rcases h with ⟨_, sNxt, hW, hR⟩; rw [storeU64_ok_iff] at hW
  have hHiLt : hi.toNat < 2 ^ 64 := hi.toNat_lt
  have hNW : (base + off).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega)]; omega
  have hNot : ∀ x, (x.toNat < lo.toNat ∨ hi.toNat ≤ x.toNat) → ¬ inSpan (base + off) 8 x := fun x hx hin => by
    have h1 := hin.1; have h2 := hin.2; rw [u64_add_toNat_noWrap (by omega)] at h1 h2
    have h8 : (8 : UInt64).toNat = 8 := rfl; rcases hx with hlt | hge <;> omega
  refine ⟨sNxt, by rw [hW]; exact hSp,
    fun x hx => by rw [hW]; exact (mem_writeU64_outside_span sCur _ x v hNW (hNot x hx)).trans (hOut x hx),
    by rw [hW]; exact SvmState.readU64_writeU64_same sCur _ v, fun q hq => by
      have hqNW : q.toNat + 8 ≤ 2 ^ 64 := by omega
      rw [hW]; exact readU64_eq_of_memEqRange hqNW fun x hx => mem_writeU64_outside_span sCur _ x v hNW fun hin => by
        have h1 := hin.1; have h2 := hx.2; rw [u64_add_toNat_noWrap (by omega)] at h1; have h8 : (8 : UInt64).toNat = 8 := rfl; omega, hR⟩

private theorem op11_stack_prep
    (mkt progId trailStart trailCnt mktKeyPtr mode64 qty execPrice : UInt64)
    {k : Ptr → SolanaM Unit} {s sPost : SvmState} (hSp : s.stackSp = STACK_MEM_HI)
    (hPrep : (do
        let mktArr ← stackAlloc 8
        storeU64 mktArr 0 mkt
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 progId; storeU64 freshCtx 8 mktArr; storeU64 freshCtx 16 1
        storeU64 freshCtx 24 trailStart; storeU64 freshCtx 32 trailCnt
        let args ← stackAlloc 40
        storeU64 args 0 mktKeyPtr; storeU64 args 8 mode64; storeU8 args 9 1
        storeU64 args 16 qty; storeU64 args 24 execPrice; storeU64 args 32 freshCtx
        k args) s = .ok () sPost) :
    ∃ (sMid : SvmState),
      sMid.stackSp = STACK_MEM_HI - 88 ∧ StackRoom sMid 2232 ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sMid.mem x = s.mem x) ∧
      sMid.readU64 ((STACK_MEM_HI - 88) + 0) = mktKeyPtr ∧
      sMid.readU64 ((STACK_MEM_HI - 88) + 32) = STACK_MEM_HI - 48 ∧
      sMid.readU64 ((STACK_MEM_HI - 48) + 0) = progId ∧
      sMid.readU64 ((STACK_MEM_HI - 48) + 8) = STACK_MEM_HI - 8 ∧
      sMid.readU64 ((STACK_MEM_HI - 48) + 16) = 1 ∧
      sMid.readU64 ((STACK_MEM_HI - 48) + 24) = trailStart ∧
      sMid.readU64 ((STACK_MEM_HI - 48) + 32) = trailCnt ∧
      sMid.readU64 ((STACK_MEM_HI - 8) + 0) = mkt ∧
      k (STACK_MEM_HI - 88) sMid = .ok () sPost := by
  have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  obtain ⟨s1, hSp1, hM1, hPrep⟩ := step_stackAlloc_ex (spNew := STACK_MEM_HI - 8) (by decide) (by rw [hSp]) hPrep
  obtain ⟨s2, hSp2, hOut2, hMkt0, _, hPrep⟩ := step_storeU64_band (lo := STACK_MEM_HI - 8) (hi := STACK_MEM_HI)
    hSp1 (Nat.le_refl _) (by decide) (fun x _ => congrFun hM1 x) hPrep
  obtain ⟨s3, hSp3, hM3, hPrep⟩ := step_stackAlloc_ex (spNew := STACK_MEM_HI - 48) (by decide) (by rw [hSp2]; decide) hPrep
  have hOut3 : ∀ x : UInt64, (x.toNat < (STACK_MEM_HI - 48).toNat ∨ (STACK_MEM_HI - 8).toNat ≤ x.toNat) → s3.mem x = s2.mem x := fun x _ => congrFun hM3 x
  obtain ⟨s4, hSp4, hOut4, hF0_4, _, hPrep⟩ := step_storeU64_band hSp3 (Nat.le_refl _) (by decide) hOut3 hPrep
  obtain ⟨s5, hSp5, hOut5, hF8_5, hF0_5, hPrep⟩ := step_storeU64_band hSp4 (Nat.le_refl _) (by decide) hOut4 hPrep
  obtain ⟨s6, hSp6, hOut6, hF16_6, hF08_6, hPrep⟩ := step_storeU64_band hSp5 (Nat.le_refl _) (by decide) hOut5 hPrep
  obtain ⟨s7, hSp7, hOut7, hF24_7, hF016_7, hPrep⟩ := step_storeU64_band hSp6 (Nat.le_refl _) (by decide) hOut6 hPrep
  obtain ⟨s8, hSp8, hOut8, hF32_8, hF024_8, hPrep⟩ := step_storeU64_band hSp7 (Nat.le_refl _) (by decide) hOut7 hPrep
  have hS8_F0 : s8.readU64 (STACK_MEM_HI - 48 + 0) = progId :=
    (hF024_8 _ (by decide)).trans ((hF016_7 _ (by decide)).trans ((hF08_6 _ (by decide)).trans ((hF0_5 _ (by decide)).trans hF0_4)))
  have hS8_F8 : s8.readU64 (STACK_MEM_HI - 48 + 8) = STACK_MEM_HI - 8 :=
    (hF024_8 _ (by decide)).trans ((hF016_7 _ (by decide)).trans ((hF08_6 _ (by decide)).trans hF8_5))
  have hS8_F16 : s8.readU64 (STACK_MEM_HI - 48 + 16) = 1 :=
    (hF024_8 _ (by decide)).trans ((hF016_7 _ (by decide)).trans hF16_6)
  have hS8_F24 : s8.readU64 (STACK_MEM_HI - 48 + 24) = trailStart := (hF024_8 _ (by decide)).trans hF24_7
  have hS8_Mkt : s8.readU64 (STACK_MEM_HI - 8 + 0) = mkt := by
    have hZ8 : (STACK_MEM_HI - 8 + 0).toNat = (STACK_MEM_HI - 8).toNat := by decide
    exact (readU64_eq_of_memEqRange (by decide) fun x hx => hOut8 x (Or.inr (by unfold inSpan at hx; have := hx.1; omega))).trans hMkt0
  obtain ⟨s9, hSp9, hM9, hPrep⟩ := step_stackAlloc_ex (spNew := STACK_MEM_HI - 88) (by decide) (by rw [hSp8]; decide) hPrep
  have hOut9 : ∀ x : UInt64, (x.toNat < (STACK_MEM_HI - 88).toNat ∨ (STACK_MEM_HI - 48).toNat ≤ x.toNat) → s9.mem x = s8.mem x := fun x _ => congrFun hM9 x
  obtain ⟨s10, hSp10, hOut10, hA0_10, _, hPrep⟩ := step_storeU64_band hSp9 (Nat.le_refl _) (by decide) hOut9 hPrep
  obtain ⟨s11, hSp11, hOut11, _, hA0_11, hPrep⟩ := step_storeU64_band hSp10 (Nat.le_refl _) (by decide) hOut10 hPrep
  rw [bind_ok_iff] at hPrep; rcases hPrep with ⟨_, s12, hW12, hPrep⟩; rw [storeU8_ok_iff] at hW12
  have hSp12 : s12.stackSp = STACK_MEM_HI - 88 := by rw [hW12]; exact hSp11
  have hOut12 : ∀ x : UInt64, (x.toNat < (STACK_MEM_HI - 88).toNat ∨ (STACK_MEM_HI - 48).toNat ≤ x.toNat) → s12.mem x = s8.mem x := fun x hx => by
    rw [hW12]; exact (mem_writeU8_ne s11 _ x 1 fun he => by subst he; revert hx; decide).trans (hOut11 x hx)
  have hA0_12 : s12.readU64 (STACK_MEM_HI - 88 + 0) = mktKeyPtr := by
    rw [hW12]; exact (readU64_eq_of_memEqRange (by decide) fun x hx => mem_writeU8_ne s11 _ x 1 fun he => by
      subst he; unfold inSpan at hx; revert hx; decide).trans ((hA0_11 _ (by decide)).trans hA0_10)
  obtain ⟨s13, hSp13, hOut13, _, hA0_13, hPrep⟩ := step_storeU64_band hSp12 (Nat.le_refl _) (by decide) hOut12 hPrep
  obtain ⟨s14, hSp14, hOut14, _, hA0_14, hPrep⟩ := step_storeU64_band hSp13 (Nat.le_refl _) (by decide) hOut13 hPrep
  obtain ⟨s15, hSp15, hOut15, hA32_15, hA0_15, hPrep⟩ := step_storeU64_band hSp14 (Nat.le_refl _) (by decide) hOut14 hPrep
  have hKeepGe48 : ∀ p : Ptr, (STACK_MEM_HI - 48).toNat ≤ p.toNat → p.toNat + 8 ≤ STACK_MEM_HI.toNat →
      s15.readU64 p = s8.readU64 p := fun p hp1 hp2 =>
    readU64_eq_of_memEqRange (Nat.le_trans hp2 (Nat.le_of_lt hHiLt)) fun x hx => hOut15 x (Or.inr (Nat.le_trans hp1 hx.1))
  have h48Acc : (STACK_MEM_HI - 48).toNat ≤ ACC_MEM_LO.toNat := by decide
  have h8Acc : (STACK_MEM_HI - 8).toNat ≤ ACC_MEM_LO.toNat := by decide
  have hHiAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  refine ⟨s15, hSp15, ⟨by rw [hSp15]; decide, by rw [hSp15]; decide⟩,
    fun x hx => (hOut15 x (Or.inr (Nat.le_trans h48Acc hx))).trans ((hOut8 x (Or.inr (Nat.le_trans h8Acc hx))).trans (hOut2 x (Or.inr (Nat.le_trans hHiAcc hx)))),
    (hA0_15 _ (by decide)).trans ((hA0_14 _ (by decide)).trans ((hA0_13 _ (by decide)).trans hA0_12)), hA32_15,
    (hKeepGe48 _ (by decide) (by decide)).trans hS8_F0, (hKeepGe48 _ (by decide) (by decide)).trans hS8_F8,
    (hKeepGe48 _ (by decide) (by decide)).trans hS8_F16, (hKeepGe48 _ (by decide) (by decide)).trans hS8_F24,
    (hKeepGe48 _ (by decide) (by decide)).trans hF32_8, (hKeepGe48 _ (by decide) (by decide)).trans hS8_Mkt, hPrep⟩

private theorem op11_trailSafe
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c metas signers ix) {dData mData fLData fSData : Ptr}
    {s : SvmState} (hMem : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = (serializeTx c metas signers ix pid).mem x)
    (hDisjData : ∀ (idx : Nat) (hi : idx < metas.length), 6 ≤ idx →
      ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hi)).isDup = true ∧
        (∀ x, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) 8 x → ¬ DataSpan dData mData fLData fSData x) ∨
      ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hi)).isDup = false ∧
        (∀ x, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) 88 x → ¬ DataSpan dData mData fLData fSData x) ∧
        (s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx + ABI.accDataLenOffset) = MktOff.size →
         ∀ x, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx + ABI.accDataOffset) MktOff.size x →
          ¬ inSpan fLData PflOff.size x ∧ ¬ inSpan fSData PflOff.size x))
    (hLen6 : 6 ≤ metas.length) :
    TrailSafe (STACK_MEM_HI - 48) dData mData fLData fSData s
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) (UInt64.ofNat (metas.length - 6)) := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix pid hCpi hB
  have hS0 : ∀ x, (serializeTxWithCpi c metas signers ix pid hCpi).mem x = (serializeTx c metas signers ix pid).mem x := fun _ => rfl
  have hSL : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hSep : (STACK_MEM_HI - 48).toNat ≤ ACC_MEM_LO.toNat := by decide
  have h1n : (1 : UInt64).toNat = 1 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
  have h88n : (88 : UInt64).toNat = 88 := rfl; have h80n : ABI.accDataLenOffset.toNat = 80 := rfl
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; have hAO : ABI.accDataOffset.toNat = 88 := rfl
  suffices ∀ rem idx, 6 ≤ idx → idx + rem = metas.length → idx ≤ metas.length →
      TrailSafe (STACK_MEM_HI - 48) dData mData fLData fSData s
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (UInt64.ofNat rem) from
    this (metas.length - 6) 6 (Nat.le_refl _) (Nat.add_sub_of_le hLen6) hLen6
  intro rem; induction rem with
  | zero =>
    intro idx _ _ _; have hZ : ¬ ((0 : UInt64) > 0) := by decide
    unfold TrailSafe; simp only [show (UInt64.ofNat 0) = 0 from rfl, hZ, ↓reduceDIte]
  | succ r ih =>
    intro idx hGe6 hSum hIdxLe
    have hLt : idx < metas.length := by omega
    have hLtS : idx < (txAccSpecs c metas signers).length := by rw [hSL]; exact hLt
    have hLt64 : r + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) hv.lenLt64
    have hPos : UInt64.ofNat (r + 1) > 0 :=
      UInt64.lt_iff_toNat_lt.mpr (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt64, show (0 : UInt64).toNat = 0 from rfl]; omega)
    let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx
    have hp := hv.accPtr_toNat (Nat.le_of_lt hLtS)
    have hNoW := hv.noWrap; unfold totalAccsBytes at hNoW
    have hTot := accOffsetNat_add_stride_le_total hLtS; unfold totalAccsBytes at hTot
    have hLoP : ACC_MEM_LO.toNat ≤ p.toNat := by have := hv.aboveAccLo; rw [show p = accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx from rfl, hp]; omega
    have hV := hv.slotsValid idx hLtS
    have hEqU8 : s.readU8 p = (serializeTxWithCpi c metas signers ix pid hCpi).readU8 p := by
      unfold SvmState.readU8; exact (hMem p hLoP).trans (hS0 p).symm
    have hNC := hv.nextCursor_at hLtS; rw [nextCursor_ok_iff] at hNC
    have hNxtRec : (if s.readU8 p == ABI.nonDupMarker then
        p + ((s.readU64 (p + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&& ABI.align8Mask) else p + 8) =
        accPtr ACC_MEM_LO (txAccSpecs c metas signers) (idx + 1) := by
      rw [hEqU8]
      cases hD : ((txAccSpecs c metas signers)[idx]'hLtS).isDup
      · have hV' := hV; unfold ValidAccSlot at hV'; simp only [hD, Bool.false_eq_true, ↓reduceIte] at hV'
        have hBnd := accStride_bounds ((txAccSpecs c metas signers)[idx]'hLtS).dataLen hV'.2.2.2.2.2.2.2.2
        have hSt : ((txAccSpecs c metas signers)[idx]'hLtS).stride = (((txAccSpecs c metas signers)[idx]'hLtS).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
          unfold SerializedAccSpec.stride; simp [hD]
        rw [hSt] at hTot
        have h88 : p.toNat + 88 ≤ 2 ^ 64 := by dsimp only [p]; rw [hp]; omega
        have hnw : (p + ABI.accDataLenOffset).toNat = p.toNat + 80 := u64_add_toNat_noWrap (by omega)
        have hDL : s.readU64 (p + ABI.accDataLenOffset) = (serializeTxWithCpi c metas signers ix pid hCpi).readU64 (p + ABI.accDataLenOffset) :=
          readU64_eq_of_memEqRange (by rw [hnw]; omega) fun x hx =>
            (hMem x (by unfold inSpan at hx; rw [hnw] at hx; omega)).trans (hS0 x).symm
        rw [hDL]; exact hNC.2.symm
      · have hV' := hV; unfold ValidAccSlot at hV'; simp only [hD, ↓reduceIte] at hV'
        have hB1 : ((serializeTxWithCpi c metas signers ix pid hCpi).readU8 p == ABI.nonDupMarker) = false := by
          dsimp only [p]; rw [hV'.1]; exact beq_false_of_ne hV'.2
        have hN2 := hNC.2; dsimp only [p] at hB1 ⊢; simp only [hB1, Bool.false_eq_true, ↓reduceIte] at hN2 ⊢; exact hN2.symm
    have hSub : UInt64.ofNat (r + 1) - 1 = UInt64.ofNat r := UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt64]; omega)),
          UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), h1n]; omega)
    unfold TrailSafe; simp only [hPos, ↓reduceDIte]
    refine ⟨Nat.le_trans hSep hLoP, by rw [hp]; omega, fun x hx => ?_, fun hNdM => ?_, ?_⟩
    · rcases hDisjData idx hLt hGe6 with ⟨_, hDp⟩ | ⟨_, h88p, _⟩
      · exact hDp x hx
      · exact h88p x (by unfold inSpan at hx ⊢; omega)
    · cases hD : ((txAccSpecs c metas signers)[idx]'hLtS).isDup
      · have hV' := hV; unfold ValidAccSlot at hV'; simp only [hD, Bool.false_eq_true, ↓reduceIte] at hV'
        have hBnd := accStride_bounds ((txAccSpecs c metas signers)[idx]'hLtS).dataLen hV'.2.2.2.2.2.2.2.2
        have hSt : ((txAccSpecs c metas signers)[idx]'hLtS).stride = (((txAccSpecs c metas signers)[idx]'hLtS).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
          unfold SerializedAccSpec.stride; simp [hD]
        rw [hSt] at hTot
        have h88 : p.toNat + 88 ≤ 2 ^ 64 := by dsimp only [p]; rw [hp]; omega
        have h88d : ∀ x, inSpan p 88 x → ¬ DataSpan dData mData fLData fSData x := by
          rcases hDisjData idx hLt hGe6 with ⟨hT, _⟩ | ⟨_, h88p, _⟩
          · simp [hD] at hT
          · exact h88p
        refine ⟨h88, h88d, fun hLenM => ?_⟩
        have hLenM' := hLenM
        have hnw : (p + ABI.accDataLenOffset).toNat = p.toNat + 80 := u64_add_toNat_noWrap (by omega)
        have hDL : s.readU64 (p + ABI.accDataLenOffset) = (serializeTxWithCpi c metas signers ix pid hCpi).readU64 (p + ABI.accDataLenOffset) :=
          readU64_eq_of_memEqRange (by rw [hnw]; omega) fun x hx =>
            (hMem x (by unfold inSpan at hx; rw [hnw] at hx; omega)).trans (hS0 x).symm
        rw [hDL, hV'.2.2.2.2.2.2.2.1] at hLenM
        have hMSz : MktOff.size.toNat = 464 := rfl
        have hDLVal : ((txAccSpecs c metas signers)[idx]'hLtS).dataLen.toNat = 464 := by rw [hLenM]; exact hMSz
        refine ⟨by rw [hp, hMSz]; omega, ?_⟩
        rcases hDisjData idx hLt hGe6 with ⟨hT, _⟩ | ⟨_, _, hPair⟩
        · simp [hD] at hT
        · exact hPair hLenM'
      · have hV' := hV; unfold ValidAccSlot at hV'; simp only [hD, ↓reduceIte] at hV'
        rw [hEqU8, hV'.1] at hNdM; exact absurd hNdM hV'.2
    · rw [hNxtRec, hSub]; exact ih (idx + 1) (by omega) (by omega) (by omega)

private theorem slot_stride_bounds_of_nonDup {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix)
    {idx : Nat} (hi : idx < metas.length)
    (hnd : ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hi)).isDup = false) :
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx).toNat + 88 ∧
    88 + (c.acctOrEmpty (metas[idx]'hi).key).data.size + ABI.maxPermittedDataIncrease.toNat + 8 ≤
      ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hi)).stride.toNat := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi hB
  have hSL : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
  have hV := hv.slotsValid idx (by rw [hSL]; exact hi); unfold ValidAccSlot at hV; simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hV
  have hB' := accStride_bounds (txAccSpecs c metas signers)[idx].dataLen hV.2.2.2.2.2.2.2.2
  have hS : (txAccSpecs c metas signers)[idx].stride = ((txAccSpecs c metas signers)[idx].dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    unfold SerializedAccSpec.stride; simp [hnd]
  have hMod : (UInt64.ofNat (c.acctOrEmpty (metas[idx]'hi).key).data.size).toNat = (c.acctOrEmpty (metas[idx]'hi).key).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hB.2.1 (metas[idx]'hi) (List.getElem_mem hi)))]
  have hDL : (txAccSpecs c metas signers)[idx].dataLen = UInt64.ofNat (c.acctOrEmpty (metas[idx]'hi).key).data.size := by
    rw [← hV.2.2.2.2.2.2.2.1]; change (serializeTxWithCpi _ _ _ _ _ _).readU64 _ = _; rw [← hI.2.2.2.2.2.2.1]; rfl
  have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (by have := hI.2.1; omega)
  rw [hS]; exact ⟨hDP, by rw [← hMod, ← hDL]; exact hB'.1⟩

private theorem slotsDisjoint_data_of_ne {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix)
    {idx1 idx2 : Nat} (h1 : idx1 < metas.length) (h2 : idx2 < metas.length) (hne : idx1 ≠ idx2)
    (hnd1 : ((txAccSpecs c metas signers)[idx1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    {sz1 : UInt64} (hFit1 : sz1.toNat ≤ (c.acctOrEmpty (metas[idx1]'h1).key).data.size) :
    let specs := txAccSpecs c metas signers
    ∀ x, inSpan (accPtr ACC_MEM_LO specs idx2) (specs[idx2]'(by rw [txAccSpecs_length]; exact h2)).stride x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx1)) sz1 x := fun x hx hIn => by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi hB
  have hSL : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hDJ := hv.slots_disjoint (i := idx1) (j := idx2) (by rw [hSL]; exact h1) (by rw [hSL]; exact h2) hne
  have ⟨hDP1, hB1Lo⟩ := slot_stride_bounds_of_nonDup (progId := progId) (hCpi := hCpi) hB h1 hnd1
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  unfold inSpan at hx hIn; rcases hDJ with h | h <;> omega

private theorem op11_freshCtxSafe
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix) (h6 : 6 ≤ metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    (hnd4 : ((txAccSpecs c metas signers)[4]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    {d mOp pL pS : ChainAcct}
    (hDGet : c.accts (metas[0]'(by omega)).key = some d) (hLiveD : isLiveDexAcct df.percProgId d)
    (hMGet : c.accts (metas[1]'(by omega)).key = some mOp) (hLiveMOp : isLiveMktAcct df.percProgId mOp)
    (hLGet : c.accts (metas[2]'(by omega)).key = some pL) (hLiveL : isLivePflAcct df.percProgId pL)
    (hSGet : c.accts (metas[4]'(by omega)).key = some pS) (hLiveS : isLivePflAcct df.percProgId pS)
    {sMid : SvmState}
    (hMem : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sMid.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hF0 : sMid.readU64 ((STACK_MEM_HI - 48) + 0) = afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size)
    (hF8 : sMid.readU64 ((STACK_MEM_HI - 48) + 8) = STACK_MEM_HI - 8)
    (hF16 : sMid.readU64 ((STACK_MEM_HI - 48) + 16) = 1)
    (hF24 : sMid.readU64 ((STACK_MEM_HI - 48) + 24) = if UInt64.ofNat metas.length > 6 then accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6 else 0)
    (hF32 : sMid.readU64 ((STACK_MEM_HI - 48) + 32) = if UInt64.ofNat metas.length > 6 then UInt64.ofNat metas.length - 6 else 0)
    (hMkt0 : sMid.readU64 ((STACK_MEM_HI - 8) + 0) = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) :
    FreshCtxSafe (STACK_MEM_HI - 48)
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)) sMid (STACK_MEM_HI - 48) := by
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
  let fLData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
  let fSData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)
  have hDSzN : DexOff.size.toNat = 136 := rfl; have hMSzN : MktOff.size.toNat = 464 := rfl; have hFSzN : PflOff.size.toNat = 976 := rfl
  have hSL : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix df.percProgId hCpi hB
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; have hAO : ABI.accDataOffset.toNat = 88 := rfl
  have h1n : (1 : UInt64).toNat = 1 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
  have h32n : (32 : UInt64).toNat = 32 := rfl; have h88n : (88 : UInt64).toNat = 88 := rfl
  have hDataLo : ∀ x, DataSpan dData mData fLData fSData x → ACC_MEM_LO.toNat ≤ x.toNat := fun x hx => by
    have h0 := txSlot_dataPtr_ge_accLo df.percProgId hB (j := 0) (by omega) hnd0
    have h1 := txSlot_dataPtr_ge_accLo df.percProgId hB (j := 1) (by omega) hnd1
    have h2 := txSlot_dataPtr_ge_accLo df.percProgId hB (j := 2) (by omega) hnd2
    have h4 := txSlot_dataPtr_ge_accLo df.percProgId hB (j := 4) (by omega) hnd4
    rcases hx with h | h | h | h <;> exact Nat.le_trans (by first | exact h0 | exact h1 | exact h2 | exact h4) h.1
  have hSep48 : (STACK_MEM_HI - 48).toNat ≤ STACK_MEM_HI.toNat := by decide
  have hSepHi : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hB3 := hB.2.2; unfold totalAccsBytes at hB3
  have hAfterNat : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat =
      ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length :=
    hv.accPtr_toNat (Nat.le_refl (txAccSpecs c metas signers).length)
  have hIxMod : (UInt64.ofNat ix.size).toNat = ix.size := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hPidNat : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size).toNat =
      ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length + 8 + ix.size := by
    have hIxNat : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat =
        ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length + 8 := by
      rw [u64_add_toNat_noWrap (by rw [hAfterNat]; omega), hAfterNat, h8n]
    rw [u64_add_toNat_noWrap (by rw [hIxNat, hIxMod]; omega), hIxNat, hIxMod]
  have hSlotNotData : ∀ (idx : Nat) (hi : idx < metas.length) (hne0 : idx ≠ 0) (hne1 : idx ≠ 1) (hne2 : idx ≠ 2) (hne4 : idx ≠ 4)
      (x : UInt64), inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx)
        ((txAccSpecs c metas signers)[idx]'(by rw [hSL]; exact hi)).stride x → ¬ DataSpan dData mData fLData fSData x := fun idx hi hne0 hne1 hne2 hne4 x hx hD => by
    rcases hD with h | h | h | h
    · exact slotsDisjoint_data_of_ne (progId := df.percProgId) (hCpi := hCpi) hB (by omega) hi hne0.symm hnd0 (by unfold Chain.acctOrEmpty; rw [hDGet, hLiveD.2.1]; decide) x hx h
    · exact slotsDisjoint_data_of_ne (progId := df.percProgId) (hCpi := hCpi) hB (by omega) hi hne1.symm hnd1 (by unfold Chain.acctOrEmpty; rw [hMGet, hLiveMOp.2.1]; decide) x hx h
    · exact slotsDisjoint_data_of_ne (progId := df.percProgId) (hCpi := hCpi) hB (by omega) hi hne2.symm hnd2 (by unfold Chain.acctOrEmpty; rw [hLGet, hLiveL.2.1]; decide) x hx h
    · exact slotsDisjoint_data_of_ne (progId := df.percProgId) (hCpi := hCpi) hB (by omega) hi hne4.symm hnd4 (by unfold Chain.acctOrEmpty; rw [hSGet, hLiveS.2.1]; decide) x hx h
  have hPairDisj : ∀ (idx : Nat) (hi : idx < metas.length) (hne2 : idx ≠ 2) (hne4 : idx ≠ 4)
      (hnd : ((txAccSpecs c metas signers)[idx]'(by rw [hSL]; exact hi)).isDup = false)
      (hFit : MktOff.size.toNat ≤ (c.acctOrEmpty (metas[idx]'hi).key).data.size) (x : UInt64),
      inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx + ABI.accDataOffset) MktOff.size x →
      ¬ inSpan fLData PflOff.size x ∧ ¬ inSpan fSData PflOff.size x := fun idx hi hne2 hne4 hnd hFit x hx => by
    have ⟨hDP, hBLo⟩ := slot_stride_bounds_of_nonDup (progId := df.percProgId) (hCpi := hCpi) hB hi hnd
    have hMSz : MktOff.size.toNat = 464 := rfl
    have hxS : inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) ((txAccSpecs c metas signers)[idx]'(by rw [hSL]; exact hi)).stride x := by
      have hx' : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx)) MktOff.size x := hx
      unfold inSpan at hx' ⊢; omega
    exact ⟨slotsDisjoint_data_of_ne (progId := df.percProgId) (hCpi := hCpi) hB (by omega) hi hne2.symm hnd2 (by unfold Chain.acctOrEmpty; rw [hLGet, hLiveL.2.1]; decide) x hxS,
           slotsDisjoint_data_of_ne (progId := df.percProgId) (hCpi := hCpi) hB (by omega) hi hne4.symm hnd4 (by unfold Chain.acctOrEmpty; rw [hSGet, hLiveS.2.1]; decide) x hxS⟩
  have hF40 : (STACK_MEM_HI - 48).toNat + (40 : UInt64).toNat ≤ ACC_MEM_LO.toNat := by decide
  have hM8 : (STACK_MEM_HI - 8).toNat + (UInt64.ofNat (1 * 8)).toNat ≤ ACC_MEM_LO.toNat := by decide
  right
  refine ⟨by decide, by decide, fun x hx hD => by have := hDataLo x hD; unfold inSpan at hx; omega, ?_⟩
  rw [hF0, hF8, hF16, hF24, hF32]
  refine ⟨by rw [hPidNat]; omega, by rw [hPidNat]; omega, fun x hx hD => ?_, fun _ => ?_, fun hTC => ?_⟩
  · have hPidDisj : ∀ {j0} (hj0 : j0 < metas.length) (hnd0 : ((txAccSpecs c metas signers)[j0]'(by rw [hSL]; exact hj0)).isDup = false)
        {sz0 : UInt64} (_ : sz0.toNat ≤ (c.acctOrEmpty (metas[j0]'hj0).key).data.size),
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j0)) sz0 x := fun {j0} hj0 hnd0 {sz0} hfit hIn => by
      have hTot := accOffsetNat_add_stride_le_total (k := j0) (by rw [hSL]; exact hj0); unfold totalAccsBytes at hTot
      have hpj := hv.accPtr_toNat (k := j0) (by rw [hSL]; exact Nat.le_of_lt hj0)
      have ⟨hDP, hBLo⟩ := slot_stride_bounds_of_nonDup (progId := df.percProgId) (hCpi := hCpi) hB hj0 hnd0
      unfold inSpan at hx hIn; rw [hPidNat] at hx; omega
    rcases hD with h | h | h | h
    · exact hPidDisj (by omega) hnd0 (by unfold Chain.acctOrEmpty; rw [hDGet, hLiveD.2.1]; decide) h
    · exact hPidDisj (by omega) hnd1 (by unfold Chain.acctOrEmpty; rw [hMGet, hLiveMOp.2.1]; decide) h
    · exact hPidDisj (by omega) hnd2 (by unfold Chain.acctOrEmpty; rw [hLGet, hLiveL.2.1]; decide) h
    · exact hPidDisj (by omega) hnd4 (by unfold Chain.acctOrEmpty; rw [hSGet, hLiveS.2.1]; decide) h
  · refine ⟨by decide, by rw [h1n]; decide, by rw [h1n]; decide,
      fun x hx hD => by have := hDataLo x hD; unfold inSpan at hx; rw [h1n] at hx; omega, fun i hi => ?_⟩
    rw [h1n] at hi
    have hi0 : i = 0 := by omega
    subst hi0; simp only [Nat.zero_mul, show (UInt64.ofNat 0 : UInt64) = 0 from rfl]; rw [hMkt0]
    have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 1) (by omega) hnd1
    have hOr1 : (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = 464 := by unfold Chain.acctOrEmpty; rw [hMGet, hLiveMOp.2.1]; rfl
    have hI1' := hI1.2.1; rw [hOr1] at hI1'
    have hMSz : MktOff.size.toNat = 464 := rfl
    have ⟨hDP1, hB1Lo⟩ := slot_stride_bounds_of_nonDup (progId := df.percProgId) (hCpi := hCpi) hB (by omega) hnd1
    have h88 : ∀ x, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) 88 x → ¬ DataSpan dData mData fLData fSData x := fun x hx hD => by
      have hxS : inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) ((txAccSpecs c metas signers)[1]'(by rw [hSL]; omega)).stride x := by
        unfold inSpan at hx ⊢; omega
      rcases hD with h | h | h | h
      · exact slotsDisjoint_data_of_ne (progId := df.percProgId) (hCpi := hCpi) hB (by omega) (by omega) (by decide) hnd0 (by unfold Chain.acctOrEmpty; rw [hDGet, hLiveD.2.1]; decide) x hxS h
      · unfold inSpan at hx h; rw [hDP1] at h; omega
      · exact slotsDisjoint_data_of_ne (progId := df.percProgId) (hCpi := hCpi) hB (by omega) (by omega) (by decide) hnd2 (by unfold Chain.acctOrEmpty; rw [hLGet, hLiveL.2.1]; decide) x hxS h
      · exact slotsDisjoint_data_of_ne (progId := df.percProgId) (hCpi := hCpi) hB (by omega) (by omega) (by decide) hnd4 (by unfold Chain.acctOrEmpty; rw [hSGet, hLiveS.2.1]; decide) x hxS h
    refine ⟨by have := hI1.1; omega, by omega, h88, fun _ => ⟨by omega, hPairDisj 1 (by omega) (by decide) (by decide) hnd1 (by rw [hOr1]; exact Nat.le_refl _)⟩⟩
  · by_cases hGt : UInt64.ofNat metas.length > 6
    · simp only [hGt, ↓reduceIte]
      have hLen64 : metas.length < 2 ^ 64 := Nat.lt_of_le_of_lt hB.1 (by decide)
      have h6n : (6 : UInt64).toNat = 6 := rfl
      have hSubEq : UInt64.ofNat metas.length - 6 = UInt64.ofNat (metas.length - 6) := UInt64.toNat_inj.mp (by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLen64, h6n]; omega)),
            UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLen64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), h6n])
      rw [hSubEq]
      refine op11_trailSafe (hCpi := hCpi) hB hMem (fun idx hi hGe6 => ?_) h6
      cases hD : ((txAccSpecs c metas signers)[idx]'(by rw [hSL]; exact hi)).isDup
      · right
        have ⟨_, hBLo⟩ := slot_stride_bounds_of_nonDup (progId := df.percProgId) (hCpi := hCpi) hB hi hD
        refine ⟨rfl, fun x hx => hSlotNotData idx hi (by omega) (by omega) (by omega) (by omega) x (by unfold inSpan at hx ⊢; omega),
          fun hLenM => ?_⟩
        have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hi hD
        have hpI := hv.accPtr_toNat (k := idx) (by rw [hSL]; exact Nat.le_of_lt hi)
        have hLo80 : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx + ABI.accDataLenOffset).toNat := by
          have := hv.aboveAccLo
          rw [u64_add_toNat_noWrap (by have := hI.2.1; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega), hpI]
          have : ABI.accDataLenOffset.toNat = 80 := rfl; omega
        have hLenEq : sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx + ABI.accDataLenOffset) =
            UInt64.ofNat (c.acctOrEmpty (metas[idx]'hi).key).data.size := by
          have hNW : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx + ABI.accDataLenOffset).toNat + 8 ≤ 2 ^ 64 := by
            have := hI.2.1; have : ABI.accDataLenOffset.toNat = 80 := rfl
            rw [u64_add_toNat_noWrap (by omega)]; omega
          exact (readU64_eq_of_memEqRange hNW fun x hx => hMem x (Nat.le_trans hLo80 hx.1)).trans hI.2.2.2.2.2.2.1
        rw [hLenEq] at hLenM
        have hMSz : MktOff.size.toNat = 464 := rfl
        have hSzM : (c.acctOrEmpty (metas[idx]'hi).key).data.size = 464 := by
          have h1 := congrArg UInt64.toNat hLenM
          rw [hMSz, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hB.2.1 (metas[idx]'hi) (List.getElem_mem hi)))] at h1
          exact h1
        exact hPairDisj idx hi (by omega) (by omega) hD (by rw [hSzM]; exact Nat.le_refl _)
      · left
        have hSt : ((txAccSpecs c metas signers)[idx]'(by rw [hSL]; exact hi)).stride = 8 := by unfold SerializedAccSpec.stride; simp [hD]
        exact ⟨rfl, fun x hx => hSlotNotData idx hi (by omega) (by omega) (by omega) (by omega) x (by rw [hSt]; exact hx)⟩
    · exfalso; simp only [hGt, ↓reduceIte] at hTC; exact (by decide : ¬ (0 : UInt64) > 0) hTC

/-! ### Section 3: Modular `Op 11` Setup, Case Lemmas, & Uniform Preservation Theorem -/

private structure Op11Env (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState) (hCpi : VerifyCpiHandler) : Type where
  h6 : 6 ≤ metas.length
  h0 : 0 < metas.length
  h1 : 1 < metas.length
  h2 : 2 < metas.length
  h4 : 4 < metas.length
  hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false
  hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false
  hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false
  hnd4 : ((txAccSpecs c metas signers)[4]'(by rw [txAccSpecs_length]; exact h4)).isDup = false
  d : ChainAcct
  mOp : ChainAcct
  pL : ChainAcct
  pS : ChainAcct
  hDGet : c.accts (metas[0]'h0).key = some d
  hLiveD : isLiveDexAcct df.percProgId d
  hMGet : c.accts (metas[1]'h1).key = some mOp
  hLiveMOp : isLiveMktAcct df.percProgId mOp
  hDexMOpEq : acctMktDex mOp = (metas[0]'h0).key
  hLGet : c.accts (metas[2]'h2).key = some pL
  hLiveL : isLivePflAcct df.percProgId pL
  hDexLEq : acctPflDex pL = (metas[0]'h0).key
  hSGet : c.accts (metas[4]'h4).key = some pS
  hLiveS : isLivePflAcct df.percProgId pS
  hDexSEq : acctPflDex pS = (metas[0]'h0).key
  hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
  hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
  hfL : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
  hfS : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4))
  hDisjDM : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size
  hDisjDL : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size
  hDisjDS : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)) PflOff.size
  hDisjML : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size
  hDisjMS : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)) PflOff.size
  hDisjLS : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)) PflOff.size
  sMid : SvmState
  isNetted : Bool
  hMidSp : sMid.stackSp = STACK_MEM_HI - 88
  hMidRoom : StackRoom sMid 2232
  hMidAcc : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sMid.mem x = (serializeTx c metas signers ix df.percProgId).mem x
  hMidMktPtr : sMid.readU64 ((STACK_MEM_HI - 88) + 0) = AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
  hFresh : sMid.readU64 ((STACK_MEM_HI - 88) + 32) ≠ 0 → FreshCtxSafe (STACK_MEM_HI - 48)
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4))
    sMid (sMid.readU64 ((STACK_MEM_HI - 88) + 32))
  hTrade : if isNetted then
      Program.tradeNettedCore
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)) (STACK_MEM_HI - 88) sMid = .ok () sPost
    else
      Program.tradeCore
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)) (STACK_MEM_HI - 88) sMid = .ok () sPost
  hStatusEq : sPost.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.status) =
    sMid.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.status)
  hCleanKeep : ∀ k a, ¬ (k = (metas[0]'h0).key ∨ k = (metas[1]'h1).key ∨ k = (metas[2]'h2).key ∨ k = (metas[4]'h4).key) →
    c.accts k = some a → (commitTx c metas signers sPost).accts k = some a
  hCleanPre : ∀ k a', ¬ (k = (metas[0]'h0).key ∨ k = (metas[1]'h1).key ∨ k = (metas[2]'h2).key ∨ k = (metas[4]'h4).key) →
    (commitTx c metas signers sPost).accts k = some a' → 0 < a'.data.size → c.accts k = some a'
  d' : ChainAcct
  mOp' : ChainAcct
  pL' : ChainAcct
  pS' : ChainAcct
  hD' : (commitTx c metas signers sPost).accts (metas[0]'h0).key = some d'
  hDSz' : d'.data.size = d.data.size
  hMOp' : (commitTx c metas signers sPost).accts (metas[1]'h1).key = some mOp'
  hMSz' : mOp'.data.size = mOp.data.size
  hMByte' : ∀ i < mOp.data.size, byteArrayRead mOp'.data i = sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + UInt64.ofNat i)
  hMU64' : ∀ off, off + 8 ≤ mOp.data.size → byteArrayReadU64 mOp'.data off = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + UInt64.ofNat off)
  hMOp'Live : isLiveMktAcct df.percProgId mOp'
  hMOp'Dex : acctMktDex mOp' = (metas[0]'h0).key
  hPL' : (commitTx c metas signers sPost).accts (metas[2]'h2).key = some pL'
  hLSz' : pL'.data.size = pL.data.size
  hLByte' : ∀ i < pL.data.size, byteArrayRead pL'.data i = sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + UInt64.ofNat i)
  hLU64' : ∀ off, off + 8 ≤ pL.data.size → byteArrayReadU64 pL'.data off = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + UInt64.ofNat off)
  hLPk' : ∀ off, off + 32 ≤ pL.data.size → byteArrayReadPubkey pL'.data off = readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + UInt64.ofNat off)
  hPL'Live : isLivePflAcct df.percProgId pL'
  hPL'Dex : acctPflDex pL' = (metas[0]'h0).key
  hPS' : (commitTx c metas signers sPost).accts (metas[4]'h4).key = some pS'
  hSSz' : pS'.data.size = pS.data.size
  hSByte' : ∀ i < pS.data.size, byteArrayRead pS'.data i = sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) + UInt64.ofNat i)
  hSU64' : ∀ off, off + 8 ≤ pS.data.size → byteArrayReadU64 pS'.data off = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) + UInt64.ofNat off)
  hSPk' : ∀ off, off + 32 ≤ pS.data.size → byteArrayReadPubkey pS'.data off = readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) + UInt64.ofNat off)
  hPS'Live : isLivePflAcct df.percProgId pS'
  hPS'Dex : acctPflDex pS' = (metas[0]'h0).key

private theorem op11_slot_live_hdr
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hND : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {a a' : ChainAcct} (hGet : c.accts (metas[j]'hj).key = some a) {sz dexOff : UInt64} {dexKey : Pubkey}
    (hSz : a.data.size = sz.toNat) (hV : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) sz)
    (hMag : acctMagic a = PERCOLATOR_MAGIC) (hDex : byteArrayReadPubkey a.data dexOff.toNat = dexKey)
    (hDexFit : dexOff.toNat + 32 ≤ sz.toNat) (hSzFit4 : 4 ≤ sz.toNat)
    {sPost : SvmState}
    (hU32' : ∀ off, off + 4 ≤ a.data.size → byteArrayReadU32 a'.data off = sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off))
    (hPk' : ∀ off, off + 32 ≤ a.data.size → byteArrayReadPubkey a'.data off = readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off))
    (hPost0 : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 0) 4 x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hPostD : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + dexOff) 32 x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) :
    acctMagic a' = PERCOLATOR_MAGIC ∧ byteArrayReadPubkey a'.data dexOff.toNat = dexKey := by
  refine ⟨?_, ?_⟩
  · unfold acctMagic; rw [hU32' 0 (by rw [hSz]; exact hSzFit4)]
    exact (readU32_eq_of_memEqRange (hV.off_noWrap (off := 0) (w := 4) hSzFit4 (by decide)).2.1
      fun x hx => hPost0 x (by simpa [u64_add_0] using hx)).trans
      ((serializeTx_slot_readU32_at c metas signers ix df.percProgId hB hj hND hGet 0 (by rw [hSz]; exact hSzFit4)).trans hMag)
  · rw [hPk' dexOff.toNat (by rw [hSz]; exact hDexFit), UInt64.ofNat_toNat]
    exact (readPubkey_eq_of_memEqRange (hV.off_noWrap (off := dexOff) (w := 32) hDexFit (by decide)).2.1 hPostD).trans
      ((serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB hj hND hGet dexOff (by rw [hSz]; exact hDexFit)).trans hDex)

private theorem op11_setup
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleTrade ACC_MEM_LO
             (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    Nonempty (Op11Env df c metas signers ix sPost hCpi) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let s0 := serializeTxWithCpi c metas signers ix df.percProgId hCpi
  have hS0Mem : ∀ x, s0.mem x = sPre.mem x := fun _ => rfl
  have hS0Sp : s0.stackSp = STACK_MEM_HI := (serializeTx_resets_runtime c metas signers ix df.percProgId).1
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  have hv0 : ValidSerializedInput s0 ACC_MEM_LO (txAccSpecs c metas signers) (UInt64.ofNat ix.size) :=
    @validSerializedInput_of_mem_eq sPre s0 _ _ _ (funext hS0Mem) hv
  have hRun' : Program.handleTrade ACC_MEM_LO s0 = .ok () sPost := hOk
  unfold Program.handleTrade at hRun'
  rw [bind_ok_iff] at hRun'; rcases hRun' with ⟨⟨dex, mkt, pflL, ownerL, pflS, ownerSRaw, ixSl, pidPtr⟩, s1, hParse, hRun'⟩
  obtain ⟨hs1Eq, hLen6, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl⟩ := hv0.parse6_ok hParse
  rw [hs1Eq] at hRun'
  have h6 : 6 ≤ metas.length := by rwa [txAccSpecs_length] at hLen6
  have h0 : 0 < metas.length := by omega
  have h1 : 1 < metas.length := by omega
  have h2 : 2 < metas.length := by omega
  have h3 : 3 < metas.length := by omega
  have h4 : 4 < metas.length := by omega
  have h5 : 5 < metas.length := by omega
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun' with ⟨_, hND0, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun' with ⟨_, hND1, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun' with ⟨_, hND2, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun' with ⟨_, _, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun' with ⟨_, hND4, hRun'⟩
  have hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false := slot_isDup_false_of_nonDup hv0 (by rw [txAccSpecs_length]; exact h0) ((prog_requireNonDup_ok_iff ..).mp hND0).1
  have hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false := slot_isDup_false_of_nonDup hv0 (by rw [txAccSpecs_length]; exact h1) ((prog_requireNonDup_ok_iff ..).mp hND1).1
  have hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false := slot_isDup_false_of_nonDup hv0 (by rw [txAccSpecs_length]; exact h2) ((prog_requireNonDup_ok_iff ..).mp hND2).1
  have hnd4 : ((txAccSpecs c metas signers)[4]'(by rw [txAccSpecs_length]; exact h4)).isDup = false := slot_isDup_false_of_nonDup hv0 (by rw [txAccSpecs_length]; exact h4) ((prog_requireNonDup_ok_iff ..).mp hND4).1
  rw [bind_ok_iff] at hRun'; rcases hRun' with ⟨ownerS, sRes, hRes, hRun'⟩
  obtain ⟨hsResEq, _, _, _, _, _, _⟩ := resolveDup_txAccSpecs_ok hB (funext hS0Mem) h5 h3 hRes
  rw [hsResEq] at hRun'
  have ⟨_, hRun'⟩ := bind_require_ok hRun'
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hRun' with ⟨_, _, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hRun' with ⟨_, _, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun' with ⟨_, hW0, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun' with ⟨_, hW1, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun' with ⟨_, hW2, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun' with ⟨_, hW4, hRun'⟩
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 (by rw [← hS0Mem]; exact ((prog_requireWritable_ok_iff ..).mp hW0).1)
  have hWrt1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 (by rw [← hS0Mem]; exact ((prog_requireWritable_ok_iff ..).mp hW1).1)
  have hWrt2 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h2 hnd2 (by rw [← hS0Mem]; exact ((prog_requireWritable_ok_iff ..).mp hW2).1)
  have hWrt4 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h4 hnd4 (by rw [← hS0Mem]; exact ((prog_requireWritable_ok_iff ..).mp hW4).1)
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hRun' with ⟨_, _, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun' with ⟨_, hChk0, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun' with ⟨_, hChk1, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun' with ⟨_, hChk2, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun' with ⟨_, hChk4, hRun'⟩
  have hPidS0 : readPubkey s0 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) = df.percProgId :=
    serializeTx_pidPtr_agree hB (fun x _ => hS0Mem x)
  have ⟨d, hDGet, hDOwn, hDSz, hDMag⟩ := slot_checkOwnedMagic_of_mem_eq hB h0 hnd0 (by decide) (fun x _ => hS0Mem x) hChk0 hPidS0
  have ⟨mOp, hMGet, hMOwn, hMSz, hMMag⟩ := slot_checkOwnedMagic_of_mem_eq hB h1 hnd1 (by decide) (fun x _ => hS0Mem x) hChk1 hPidS0
  have ⟨pL, hLGet, hLOwn, hLSz, hLMag⟩ := slot_checkOwnedMagic_of_mem_eq hB h2 hnd2 (by decide) (fun x _ => hS0Mem x) hChk2 hPidS0
  have ⟨pS, hSGet, hSOwn, hSSz, hSMag⟩ := slot_checkOwnedMagic_of_mem_eq hB h4 hnd4 (by decide) (fun x _ => hS0Mem x) hChk4 hPidS0
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun' with ⟨_, hReqM, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun' with ⟨_, hReqL, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun' with ⟨_, hReqS, hRun'⟩
  have hDexMOpEq : acctMktDex mOp = (metas[0]'h0).key := slot_mktDex_eq_of_requireKeyEq hB h0 h1 hnd0 hnd1 hMGet hMSz (fun x _ => hS0Mem x) hReqM
  have hDexLEq : acctPflDex pL = (metas[0]'h0).key := slot_pflDex_eq_of_requireKeyEq hB h0 h2 hnd0 hnd2 hLGet hLSz (fun x _ => hS0Mem x) hReqL
  have hDexSEq : acctPflDex pS = (metas[0]'h0).key := slot_pflDex_eq_of_requireKeyEq hB h0 h4 hnd0 hnd4 hSGet hSSz (fun x _ => hS0Mem x) hReqS
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun' with ⟨_, _, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun' with ⟨_, _, hRun'⟩
  have hRun' := bind_loadU8_ok hRun'; have hRun' := bind_loadU64_ok hRun'
  have hExecCase : ∃ execPrice : UInt64,
      (do SolanaM.require (decide (execPrice ≤ MAX_PRICE)) PErr.invalidParams
          let nAccs ← numAccounts ACC_MEM_LO
          let trailCnt := if nAccs > 6 then nAccs - 6 else 0
          let trailStart ← if trailCnt > 0 then AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) else pure 0
          let mktArr ← stackAlloc 8
          storeU64 mktArr 0 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
          let freshCtx ← stackAlloc 40
          storeU64 freshCtx 0 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size)
          storeU64 freshCtx 8 mktArr; storeU64 freshCtx 16 1
          storeU64 freshCtx 24 trailStart; storeU64 freshCtx 32 trailCnt
          let args ← stackAlloc 40
          storeU64 args 0 (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
          storeU64 args 8 (s0.readU8 (ixSl.ptr + 1)).toUInt64; storeU8 args 9 1
          storeU64 args 16 (s0.readU64 (ixSl.ptr + 2)); storeU64 args 24 execPrice; storeU64 args 32 freshCtx
          if (s0.readU8 (ixSl.ptr + 1) == 4) = true then
            Program.tradeNettedCore
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)) args
          else
            Program.tradeCore
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)) args) s0 = .ok () sPost := by
    by_cases h18 : ixSl.len ≥ 18
    · simp only [h18, ↓reduceIte] at hRun'; exact ⟨_, bind_loadU64_ok hRun'⟩
    · simp only [h18, ↓reduceIte] at hRun'; rw [bind_ok_iff] at hRun'; rcases hRun' with ⟨_, _, hP, hR⟩
      rw [pure_ok_iff] at hP; rcases hP with ⟨rfl, rfl⟩; exact ⟨0, hR⟩
  rcases hExecCase with ⟨execPrice, hRun'⟩
  have ⟨_, hRun'⟩ := bind_require_ok hRun'
  rcases bind_pureM_ok (PureM.numAccounts _) hRun' with ⟨nAccs, hNA, hRun'⟩
  have hNAEq : nAccs = UInt64.ofNat metas.length := by
    have h1 := hv0.numAccsEq; rw [txAccSpecs_length] at h1; unfold Input.numAccounts rawLoadU64 at hNA; cases hNA; exact h1
  rw [hNAEq] at hRun'
  have hTrailCase : (do
      let mktArr ← stackAlloc 8
      storeU64 mktArr 0 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size)
      storeU64 freshCtx 8 mktArr; storeU64 freshCtx 16 1
      storeU64 freshCtx 24 (if UInt64.ofNat metas.length > 6 then accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6 else 0)
      storeU64 freshCtx 32 (if UInt64.ofNat metas.length > 6 then UInt64.ofNat metas.length - 6 else 0)
      let args ← stackAlloc 40
      storeU64 args 0 (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
      storeU64 args 8 (s0.readU8 (ixSl.ptr + 1)).toUInt64; storeU8 args 9 1
      storeU64 args 16 (s0.readU64 (ixSl.ptr + 2)); storeU64 args 24 execPrice; storeU64 args 32 freshCtx
      if (s0.readU8 (ixSl.ptr + 1) == 4) = true then
        Program.tradeNettedCore
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)) args
      else
        Program.tradeCore
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)) args) s0 = .ok () sPost := by
    dsimp only at hRun'
    by_cases hGt6 : UInt64.ofNat metas.length > 6
    · have hLen64 : metas.length < 2 ^ 64 := Nat.lt_of_le_of_lt hB.1 (by decide)
      have h6n : (6 : UInt64).toNat = 6 := rfl
      have hTcPos : UInt64.ofNat metas.length - 6 > 0 := by
        have hGtN : 6 < metas.length := by
          have h1' := UInt64.lt_iff_toNat_lt.mp hGt6; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLen64] at h1'; exact h1'
        have hSub : (UInt64.ofNat metas.length - 6).toNat = metas.length - 6 := by
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLen64, h6n]; omega)),
              UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLen64, h6n]
        exact UInt64.lt_iff_toNat_lt.mpr (by rw [hSub, show (0 : UInt64).toNat = 0 from rfl]; omega)
      simp only [hGt6, ↓reduceIte] at hRun' ⊢; simp only [hTcPos, ↓reduceIte] at hRun'
      rw [bind_ok_iff] at hRun'; rcases hRun' with ⟨ts, _, hNxt, hR⟩
      rw [hv0.nextCursor_at (k := 5) (by rw [txAccSpecs_length]; omega)] at hNxt; cases hNxt; exact hR
    · have hTcZero : ¬ ((0 : UInt64) > 0) := by decide
      simp only [hGt6, ↓reduceIte] at hRun' ⊢; simp only [hTcZero, ↓reduceIte] at hRun'
      rw [bind_ok_iff] at hRun'; rcases hRun' with ⟨_, _, hP, hR⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨rfl, rfl⟩; exact hR
  obtain ⟨sMid, hMidSp, hMidRoom, hMidAcc0, hMidMktPtr, hMidArgs32, hMidF0, hMidF8, hMidF16, hMidF24, hMidF32, hMidMkt0, hTrade⟩ :=
    op11_stack_prep _ _ _ _ _ _ _ _ hS0Sp hTrailCase
  let args := STACK_MEM_HI - 88
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
  let fLData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
  let fSData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)
  have hDSzN : DexOff.size.toNat = 136 := rfl; have hMSzN : MktOff.size.toNat = 464 := rfl; have hFSzN : PflOff.size.toNat = 976 := rfl
  have hMidAcc : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sMid.mem x = sPre.mem x := fun x hx => (hMidAcc0 x hx).trans (hS0Mem x)
  have hdV := txSlot_spanValid df.percProgId hB h0 hnd0 hDGet (sz := DexOff.size) hDSz
  have hmV := txSlot_spanValid df.percProgId hB h1 hnd1 hMGet (sz := MktOff.size) hMSz
  have hfL := txSlot_spanValid df.percProgId hB h2 hnd2 hLGet (sz := PflOff.size) hLSz
  have hfS := txSlot_spanValid df.percProgId hB h4 hnd4 hSGet (sz := PflOff.size) hSSz
  have mkDisj : ∀ {i j} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
      (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
      (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
      {si sj : UInt64} {ai aj : ChainAcct} (hGi : c.accts (metas[i]'hi).key = some ai) (hSi : ai.data.size = si.toNat)
      (hGj : c.accts (metas[j]'hj).key = some aj) (hSj : aj.data.size = sj.toNat),
      spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) si
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) sj :=
    fun {i j} hi hj hne hndi hndj {si sj ai aj} hGi hSi hGj hSj =>
    txSlot_disj_data_any df.percProgId hB hi hj hne hndi hndj (li := si) (lj := sj)
      (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hGi, hSi]; exact Nat.le_refl _)
      (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hGj, hSj]; exact Nat.le_refl _)
  have hDisjDM := mkDisj h0 h1 (by decide) hnd0 hnd1 hDGet hDSz hMGet hMSz
  have hDisjDL := mkDisj h0 h2 (by decide) hnd0 hnd2 hDGet hDSz hLGet hLSz
  have hDisjDS := mkDisj h0 h4 (by decide) hnd0 hnd4 hDGet hDSz hSGet hSSz
  have hDisjML := mkDisj h1 h2 (by decide) hnd1 hnd2 hMGet hMSz hLGet hLSz
  have hDisjMS := mkDisj h1 h4 (by decide) hnd1 hnd4 hMGet hMSz hSGet hSSz
  have hDisjLS := mkDisj h2 h4 (by decide) hnd2 hnd4 hLGet hLSz hSGet hSSz
  have hCoreSpec : memEqOutside sPost.mem sMid.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)) ∧
      StackStep sMid sPost 2232 ∧ sPost.readU8 (mData + MktOff.status) = sMid.readU8 (mData + MktOff.status) := by
    by_cases hM4 : (s0.readU8 (ixSl.ptr + 1) == 4) = true
    · simp only [hM4, ↓reduceIte] at hTrade
      have hK := kernel_tradeNettedCore_spec dData mData fLData fSData args sMid sPost
        hdV hmV hfL hfS hDisjDM hDisjDL hDisjDS hDisjML hDisjMS hDisjLS hMidRoom hTrade
      exact ⟨hK.core.memOut, hK.cf.1, hK.core.statusEq⟩
    · simp only [hM4, Bool.false_eq_true, ↓reduceIte] at hTrade
      have hK := kernel_tradeCore_spec dData mData fLData fSData args sMid sPost
        hdV hmV hfL hfS hDisjDM hDisjDL hDisjDS hDisjML hDisjMS hDisjLS (hMidRoom.mono (by decide)) hTrade
      exact ⟨hK.core.memOut, stackStep_mono hK.cf.1 (by decide), hK.core.statusEq⟩
  have hPostOutAcc : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ TradeCoreFootprint dData mData fLData fSData x → sPost.mem x = sPre.mem x := fun x hx hnf =>
    have hHiA : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    (hCoreSpec.1 x fun hm2 => hm2.elim (fun hlt => by have := hCoreSpec.2.1.2; rw [hMidSp] at this; omega) hnf).trans (hMidAcc x hx)
  have hNotWrtCore : ∀ {j : Nat} (hj : j < metas.length) (hNDj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
      {x : UInt64}, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) x → sPost.mem x = sPre.mem x := fun {j} hj hNDj x hx => by
    have hD0 := inSlotOwnerDataLen_disj_data_span c metas signers ix hB h0 hj hnd0 hNDj 0 DexOff.size (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hDGet, hDSz]; decide) hx
    have hD1 := inSlotOwnerDataLen_disj_data_span c metas signers ix hB h1 hj hnd1 hNDj 0 MktOff.size (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hMGet, hMSz]; decide) hx
    have hD2 := inSlotOwnerDataLen_disj_data_span c metas signers ix hB h2 hj hnd2 hNDj 0 PflOff.size (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hLGet, hLSz]; decide) hx
    have hD4 := inSlotOwnerDataLen_disj_data_span c metas signers ix hB h4 hj hnd4 hNDj 0 PflOff.size (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hSGet, hSSz]; decide) hx
    have hIJ := serializeTx_slot_info c metas signers ix df.percProgId hB hj hNDj
    have h40 : ABI.accOwnerOffset.toNat = 40 := rfl; have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have h40' : (40 : UInt64).toNat = 40 := rfl; have h80' : (80 : UInt64).toNat = 80 := rfl
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by rcases hx with h | h <;> (have h1' := h.1; rw [u64_add_toNat_noWrap (by have := hIJ.2.1; omega)] at h1'; omega)
    exact hPostOutAcc x hxLo fun htf => by
      rcases tradeCoreFootprint_sub_spans hdV hmV hfL hfS htf with h | h | h | h
      · exact hD0 (by rw [u64_add_0]; exact h)
      · exact hD1 (by rw [u64_add_0]; exact h)
      · exact hD2 (by rw [u64_add_0]; exact h)
      · exact hD4 (by rw [u64_add_0]; exact h)
  let k0 := (metas[0]'h0).key; let k1 := (metas[1]'h1).key; let k2 := (metas[2]'h2).key; let k4 := (metas[4]'h4).key
  obtain ⟨hCleanKeep, hCleanPre⟩ := commitTx_clean_accts_of_mem_outside (df := df) (sPost := sPost) hB
    (fun k => k = k0 ∨ k = k1 ∨ k = k2 ∨ k = k4) fun j hj hNDK hnd x hx => by
      have hne0 : j ≠ 0 := fun e => hNDK (Or.inl (by subst e; rfl))
      have hne1 : j ≠ 1 := fun e => hNDK (Or.inr (Or.inl (by subst e; rfl)))
      have hne2 : j ≠ 2 := fun e => hNDK (Or.inr (Or.inr (Or.inl (by subst e; rfl))))
      have hne4 : j ≠ 4 := fun e => hNDK (Or.inr (Or.inr (Or.inr (by subst e; rfl))))
      have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
      have hP40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 :=
        u64_add_toNat_noWrap (by have := hI.2.1; have : (40 : UInt64).toNat = 40 := rfl; omega)
      have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; omega
      have hInFull : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
        unfold inSlotFull inSpanNat; unfold inSpanNat at hx; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; rw [hP40] at hx; omega
      exact hPostOutAcc x hxLo fun htf => by
        have hDisjK : ∀ {idx} (hidx : idx < metas.length) (hne : idx ≠ j)
            (hndIdx : ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hidx)).isDup = false)
            {len : UInt64}, len.toNat ≤ (c.acctOrEmpty (metas[idx]'hidx).key).data.size →
            ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx)) len x := fun {idx} hidx hne hndIdx {len} hfit hIn => by
          have hII := serializeTx_slot_info c metas signers ix df.percProgId hB hidx hndIdx
          have hDJ := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hidx hj hne hndIdx hnd
          have hDI := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (by have := hII.2.1; omega)
          have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; have hAO : ABI.accDataOffset.toNat = 88 := rfl
          unfold inSlotFull inSpanNat at hInFull; rcases hDJ with h1' | h2' <;> have := hIn.1 <;> have := hIn.2 <;> omega
        rcases tradeCoreFootprint_sub_spans hdV hmV hfL hfS htf with h | h | h | h
        · exact hDisjK h0 hne0.symm hnd0 (by unfold Chain.acctOrEmpty; rw [hDGet, hDSz]; decide) h
        · exact hDisjK h1 hne1.symm hnd1 (by unfold Chain.acctOrEmpty; rw [hMGet, hMSz]; decide) h
        · exact hDisjK h2 hne2.symm hnd2 (by unfold Chain.acctOrEmpty; rw [hLGet, hLSz]; decide) h
        · exact hDisjK h4 hne4.symm hnd4 (by unfold Chain.acctOrEmpty; rw [hSGet, hSSz]; decide) h
  obtain ⟨d', hD', _, hDSz', _, _, _, _, _, _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId sPost k0 d hB hDGet 0 h0 rfl hnd0 hWrt0
    (fun x hx => hNotWrtCore h0 hnd0 (Or.inl hx)) (fun x hx => hNotWrtCore h0 hnd0 (Or.inr hx))
  obtain ⟨mOp', hMOp', hMOwn', hMSz', _, hMByte', _, hMU32', hMU64', hMPk'⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId sPost k1 mOp hB hMGet 1 h1 rfl hnd1 hWrt1
    (fun x hx => hNotWrtCore h1 hnd1 (Or.inl hx)) (fun x hx => hNotWrtCore h1 hnd1 (Or.inr hx))
  obtain ⟨pL', hPL', hLOwn', hLSz', _, hLByte', _, hLU32', hLU64', hLPk'⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId sPost k2 pL hB hLGet 2 h2 rfl hnd2 hWrt2
    (fun x hx => hNotWrtCore h2 hnd2 (Or.inl hx)) (fun x hx => hNotWrtCore h2 hnd2 (Or.inr hx))
  obtain ⟨pS', hPS', hSOwn', hSSz', _, hSByte', _, hSU32', hSU64', hSPk'⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId sPost k4 pS hB hSGet 4 h4 rfl hnd4 hWrt4
    (fun x hx => hNotWrtCore h4 hnd4 (Or.inl hx)) (fun x hx => hNotWrtCore h4 hnd4 (Or.inr hx))
  have ⟨hNoM0, hNoMD, hNoL0, hNoLD, hNoS0, hNoSD⟩ :=
    tradeCoreFootprint_preserves_hdr_fields hdV hmV hfL hfS hDisjDM hDisjDL hDisjDS hDisjML hDisjMS hDisjLS
  have hMOp'Hdr := op11_slot_live_hdr (df := df) hB h1 hnd1 hMGet hMSz hmV hMMag hDexMOpEq (by decide) (by decide) hMU32' hMPk'
    (fun x hx => hPostOutAcc x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB h1 hnd1) (hmV.inSpan_sub (by decide) hx).1) (hNoM0 x (by simpa [u64_add_0] using hx)))
    (fun x hx => hPostOutAcc x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB h1 hnd1) (hmV.inSpan_sub (by decide) hx).1) (hNoMD x hx))
  have hPL'Hdr := op11_slot_live_hdr (df := df) hB h2 hnd2 hLGet hLSz hfL hLMag hDexLEq (by decide) (by decide) hLU32' hLPk'
    (fun x hx => hPostOutAcc x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB h2 hnd2) (hfL.inSpan_sub (by decide) hx).1) (hNoL0 x (by simpa [u64_add_0] using hx)))
    (fun x hx => hPostOutAcc x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB h2 hnd2) (hfL.inSpan_sub (by decide) hx).1) (hNoLD x hx))
  have hPS'Hdr := op11_slot_live_hdr (df := df) hB h4 hnd4 hSGet hSSz hfS hSMag hDexSEq (by decide) (by decide) hSU32' hSPk'
    (fun x hx => hPostOutAcc x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB h4 hnd4) (hfS.inSpan_sub (by decide) hx).1) (hNoS0 x (by simpa [u64_add_0] using hx)))
    (fun x hx => hPostOutAcc x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB h4 hnd4) (hfS.inSpan_sub (by decide) hx).1) (hNoSD x hx))
  have hFresh : sMid.readU64 ((STACK_MEM_HI - 88) + 32) ≠ 0 → FreshCtxSafe (STACK_MEM_HI - 48) dData mData fLData fSData sMid (sMid.readU64 ((STACK_MEM_HI - 88) + 32)) := fun _ => by
    rw [hMidArgs32]
    exact op11_freshCtxSafe (hCpi := hCpi) hB h6 hnd0 hnd1 hnd2 hnd4 hDGet ⟨hDOwn, hDSz, hDMag⟩ hMGet ⟨hMOwn, hMSz, hMMag⟩
      hLGet ⟨hLOwn, hLSz, hLMag⟩ hSGet ⟨hSOwn, hSSz, hSMag⟩ hMidAcc hMidF0 hMidF8 hMidF16 hMidF24 hMidF32 hMidMkt0
  exact ⟨⟨h6, h0, h1, h2, h4, hnd0, hnd1, hnd2, hnd4, d, mOp, pL, pS, hDGet, ⟨hDOwn, hDSz, hDMag⟩,
    hMGet, ⟨hMOwn, hMSz, hMMag⟩, hDexMOpEq, hLGet, ⟨hLOwn, hLSz, hLMag⟩, hDexLEq,
    hSGet, ⟨hSOwn, hSSz, hSMag⟩, hDexSEq, hdV, hmV, hfL, hfS,
    hDisjDM, hDisjDL, hDisjDS, hDisjML, hDisjMS, hDisjLS,
    sMid, (s0.readU8 (ixSl.ptr + 1) == 4), hMidSp, hMidRoom, hMidAcc, hMidMktPtr, hFresh,
    by by_cases hM4 : (s0.readU8 (ixSl.ptr + 1) == 4) = true
       · simp only [hM4, ↓reduceIte] at hTrade ⊢; exact hTrade
       · simp only [hM4, Bool.false_eq_true, ↓reduceIte] at hTrade ⊢; exact hTrade,
    hCoreSpec.2.2, hCleanKeep, hCleanPre,
    d', mOp', pL', pS', hD', hDSz', hMOp', hMSz', hMByte', hMU64', ⟨hMOwn'.trans hMOwn, hMSz'.trans hMSz, hMOp'Hdr.1⟩, hMOp'Hdr.2,
    hPL', hLSz', hLByte', hLU64', hLPk', ⟨hLOwn'.trans hLOwn, hLSz'.trans hLSz, hPL'Hdr.1⟩, hPL'Hdr.2,
    hPS', hSSz', hSByte', hSU64', hSPk', ⟨hSOwn'.trans hSOwn, hSSz'.trans hSSz, hPS'Hdr.1⟩, hPS'Hdr.2⟩⟩

private theorem op11_env_getOC
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c metas signers ix) (E : Op11Env df c metas signers ix sPost hCpi) :
    let fLData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
    let fSData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)
    let k1 := (metas[1]'E.h1).key
    OtherPubkeyCohPres k1 fLData E.sMid sPost ∧ OtherPubkeyCohPres k1 fSData E.sMid sPost ∧
    (E.sMid.readU64 ((STACK_MEM_HI - 88) + 0)).toNat + 32 ≤ 2 ^ 64 ∧
    STACK_MEM_HI.toNat ≤ (E.sMid.readU64 ((STACK_MEM_HI - 88) + 0)).toNat ∧
    spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size (E.sMid.readU64 ((STACK_MEM_HI - 88) + 0)) 32 ∧
    spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size (E.sMid.readU64 ((STACK_MEM_HI - 88) + 0)) 32 ∧
    spansDisjoint fLData PflOff.size (E.sMid.readU64 ((STACK_MEM_HI - 88) + 0)) 32 ∧
    spansDisjoint fSData PflOff.size (E.sMid.readU64 ((STACK_MEM_HI - 88) + 0)) 32 ∧
    readPubkey E.sMid (E.sMid.readU64 ((STACK_MEM_HI - 88) + 0)) = k1 := by
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB E.h1 E.hnd1
  have hAKO : ABI.accKeyOffset.toNat = 8 := rfl; have hAO : ABI.accDataOffset.toNat = 88 := rfl
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; have h32n : (32 : UInt64).toNat = 32 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl; have hHiLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hK8 : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat + 8 := by
    unfold AccountView.keyPtr; exact u64_add_toNat_noWrap (by have := hI1.2.1; omega)
  have hKP1Lo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)).toNat := by rw [hK8]; have := hI1.1; omega
  have hKP1NW : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)).toNat + 32 ≤ 2 ^ 64 := by rw [hK8]; have := hI1.2.1; omega
  have hKP1Hi : STACK_MEM_HI.toNat ≤ (E.sMid.readU64 ((STACK_MEM_HI - 88) + 0)).toNat := by rw [E.hMidMktPtr]; omega
  have hKP1NW' : (E.sMid.readU64 ((STACK_MEM_HI - 88) + 0)).toNat + 32 ≤ 2 ^ 64 := by rw [E.hMidMktPtr]; exact hKP1NW
  have hMktK : readPubkey E.sMid (E.sMid.readU64 ((STACK_MEM_HI - 88) + 0)) = (metas[1]'E.h1).key := by
    rw [E.hMidMktPtr]; exact (readPubkey_eq_of_memEqRange hKP1NW fun x hx => E.hMidAcc x (Nat.le_trans hKP1Lo hx.1)).trans hI1.2.2.2.1
  have hDisjKPOth : ∀ {j : Nat} (hj : j < metas.length) (hne : j ≠ 1) (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
      {sz : UInt64} {a : ChainAcct} (hG : c.accts (metas[j]'hj).key = some a) (hS : a.data.size = sz.toNat),
      spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) sz (E.sMid.readU64 ((STACK_MEM_HI - 88) + 0)) 32 := fun {j} hj hne hndj {sz} {a} hG hS => by
    rw [E.hMidMktPtr]; have hIJ := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
    have hDJ := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj E.h1 hne hndj E.hnd1
    have hDJD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIJ.2.1; omega)
    have hFit : sz.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size := by unfold Chain.acctOrEmpty; rw [hG, hS]; exact Nat.le_refl _
    have hI12 := hI1.2.1
    unfold spansDisjoint; rcases hDJ with h1' | h2'
    · left; omega
    · right; omega
  have hDisjKPM : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size (E.sMid.readU64 ((STACK_MEM_HI - 88) + 0)) 32 := by
    rw [E.hMidMktPtr]; unfold spansDisjoint; right
    have hD88 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; omega)
    omega
  have hDisjMKD := hDisjKPOth E.h0 (by decide) E.hnd0 E.hDGet E.hLiveD.2.1
  have hDisjMKL := hDisjKPOth E.h2 (by decide) E.hnd2 E.hLGet E.hLiveL.2.1
  have hDisjMKS := hDisjKPOth E.h4 (by decide) E.hnd4 E.hSGet E.hLiveS.2.1
  have hOC : OtherPubkeyCohPres (metas[1]'E.h1).key (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) E.sMid sPost ∧
      OtherPubkeyCohPres (metas[1]'E.h1).key (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)) E.sMid sPost := by
    have hTr := E.hTrade
    cases hNet : E.isNetted
    · simp only [hNet, Bool.false_eq_true, ↓reduceIte] at hTr
      have hNeed : tradeCoreStackNeed (E.sMid.readU8 ((STACK_MEM_HI - 88) + 8)) ≤ 2232 := by unfold tradeCoreStackNeed; split <;> omega
      exact otherPubkeyCohPres_tradeCore _ E.hdV E.hmV E.hfL E.hfS E.hDisjDM E.hDisjDL E.hDisjDS E.hDisjML E.hDisjMS E.hDisjLS
        hKP1NW' hKP1Hi hDisjMKL hDisjMKS hMktK (E.hMidRoom.mono hNeed) hTr
    · simp only [hNet, ↓reduceIte] at hTr
      exact otherPubkeyCohPres_tradeNettedCore _ E.hdV E.hmV E.hfL E.hfS E.hDisjDM E.hDisjDL E.hDisjDS E.hDisjML E.hDisjMS E.hDisjLS
        hKP1NW' hKP1Hi hDisjMKD hDisjKPM hDisjMKL hDisjMKS hMktK E.hMidRoom hTr
  exact ⟨hOC.1, hOC.2, hKP1NW', hKP1Hi, hDisjMKD, hDisjKPM, hDisjMKL, hDisjMKS, hMktK⟩

private theorem helper_raw_eq {m0 m1 fL0 fS0 fL1 fS1 c0 c1 : Nat}
    (h0 : m0 = c0) (h1 : m1 + fL0 + fS0 = m0 + fL1 + fS1) (h2 : c1 + fL0 + fS0 = c0 + fL1 + fS1) : m1 = c1 := by omega

private theorem helper_solv_ge {p0 p1 t0 t1 uL0 uL1 uS0 uS1 pn0 pn1 fL0 fS0 fL1 fS1 gL0 gS0 gL1 gS1 : Int}
    (h0 : p0 + uL0 + uS0 ≥ t0) (hP0 : p0 - t0 = pn0) (hP1 : p1 - t1 = pn1)
    (hUL : uL1 - (fL1 + fS1) = uL0 - (fL0 + fS0)) (hUS : uS1 - (gL1 + gS1) = uS0 - (gL0 + gS0))
    (hSlk : pn1 + fL1 + fS1 + gL1 + gS1 ≥ pn0 + fL0 + fS0 + gL0 + gS0) : p1 + uL1 + uS1 ≥ t1 := by omega

private theorem op11_nonPfl_bridge
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}
    {mktKey : Pubkey} {pflKeys : List Pubkey}
    (E : Op11Env df c metas signers ix sPost hCpi) (hDex : (metas[0]'E.h0).key = df.dexKey)
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys) :
    let c' := commitTx c metas signers sPost
    let k2 := (metas[2]'E.h2).key; let k4 := (metas[4]'E.h4).key
    (∀ k a', c'.accts k = some a' → k ≠ k2 → k ≠ k4 → isLivePflAcct df.percProgId a' → c.accts k = some a') ∧
    (∀ k a, c.accts k = some a → k ≠ k2 → k ≠ k4 → isLivePflAcct df.percProgId a → c'.accts k = some a) ∧
    (∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys) := by
  let c' := commitTx c metas signers sPost
  let k0 := (metas[0]'E.h0).key; let k1 := (metas[1]'E.h1).key; let k2 := (metas[2]'E.h2).key; let k4 := (metas[4]'E.h4).key
  have hDSzN : DexOff.size.toNat = 136 := rfl; have hMSzN : MktOff.size.toNat = 464 := rfl; have hFSzN : PflOff.size.toNat = 976 := rfl
  have hBack : ∀ k a', c'.accts k = some a' → k ≠ k2 → k ≠ k4 → isLivePflAcct df.percProgId a' → c.accts k = some a' := fun k a' hN hk2 hk4 ha' => by
    by_cases hk0 : k = k0
    · subst hk0; rw [E.hD'] at hN; cases hN; have := E.hDSz'.trans E.hLiveD.2.1; have := ha'.2.1; omega
    by_cases hk1 : k = k1
    · subst hk1; rw [E.hMOp'] at hN; cases hN; have := E.hMSz'.trans E.hLiveMOp.2.1; have := ha'.2.1; omega
    · exact E.hCleanPre k a' (by rintro (rfl | rfl | rfl | rfl) <;> contradiction) hN (by rw [ha'.2.1]; decide)
  have hKeep : ∀ k a, c.accts k = some a → k ≠ k2 → k ≠ k4 → isLivePflAcct df.percProgId a → c'.accts k = some a := fun k a hC hk2 hk4 ha => by
    by_cases hk0 : k = k0
    · subst hk0; rw [E.hDGet] at hC; cases hC; have := ha.2.1; have := E.hLiveD.2.1; omega
    by_cases hk1 : k = k1
    · subst hk1; rw [E.hMGet] at hC; cases hC; have := ha.2.1; have := E.hLiveMOp.2.1; omega
    · exact E.hCleanKeep k a (by rintro (rfl | rfl | rfl | rfl) <;> contradiction) hC
  refine ⟨hBack, hKeep, fun pKey p hP' hLP' hDP' => ?_⟩
  by_cases hk2 : pKey = k2
  · subst hk2; exact hInv.2.1 k2 E.pL E.hLGet E.hLiveL (E.hDexLEq.trans hDex)
  by_cases hk4 : pKey = k4
  · subst hk4; exact hInv.2.1 k4 E.pS E.hSGet E.hLiveS (E.hDexSEq.trans hDex)
  · exact hInv.2.1 pKey p (hBack pKey p hP' hk2 hk4 hLP') hLP' hDP'

private theorem op11_case_active
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}
    {mktKey : Pubkey} {pflKeys : List Pubkey}
    (hB : AgaveTxBounds c metas signers ix) (E : Op11Env df c metas signers ix sPost hCpi)
    (hDex : (metas[0]'E.h0).key = df.dexKey) (hMktEq : (metas[1]'E.h1).key = mktKey)
    (hAct : acctMktStatus E.mOp = STATUS_ACTIVE)
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hCoh : ChainMktLegCoherent df c mktKey)
    (hNoSat : ChainMktNoSatLoss df c mktKey) :
    ∃ pflKeys',
      ChainMktPnlSolventInv df (commitTx c metas signers sPost) mktKey pflKeys' ∧
      ChainMktLegCoherent df (commitTx c metas signers sPost) mktKey := by
  let c' := commitTx c metas signers sPost
  let k2 := (metas[2]'E.h2).key; let k4 := (metas[4]'E.h4).key
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
  let fLData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
  let fSData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)
  obtain ⟨hNonPflBack, hNonPflKeep, hCover'⟩ := op11_nonPfl_bridge E hDex hInv
  have hDexM : acctMktDex E.mOp = df.dexKey := E.hDexMOpEq.trans hDex
  have hDexL : acctPflDex E.pL = df.dexKey := E.hDexLEq.trans hDex
  have hDexS : acctPflDex E.pS = df.dexKey := E.hDexSEq.trans hDex
  have hMSzN : MktOff.size.toNat = 464 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
  have hMPreRd : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat → E.sMid.readU64 (mData + off) = byteArrayReadU64 E.mOp.data off.toNat := fun off ho => by
    have hM2 : mData.toNat + 464 < 2 ^ 64 := by have := E.hmV.2; rw [hMSzN] at this; exact this
    have hNW : (mData + off).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega)]; omega
    exact (readU64_eq_of_memEqRange hNW fun x hx =>
      E.hMidAcc x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB E.h1 E.hnd1)
        (E.hmV.inSpan_sub (by rw [hMSzN, h8n]; exact ho) hx).1)).trans
      (serializeTx_slot_readU64_at c metas signers ix df.percProgId hB E.h1 E.hnd1 E.hMGet off (by rw [E.hLiveMOp.2.1]; exact ho))
  have hMPostRd : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat → byteArrayReadU64 E.mOp'.data off.toNat = sPost.readU64 (mData + off) := fun off ho => by
    have h := E.hMU64' off.toNat (by rw [E.hLiveMOp.2.1]; exact ho); rwa [UInt64.ofNat_toNat] at h
  have hMStMid : E.sMid.readU8 (mData + MktOff.status) = STATUS_ACTIVE := by
    have hLoM := txSlot_dataPtr_ge_accLo df.percProgId hB E.h1 E.hnd1
    have hIn := E.hmV.inSpan_sub (off := MktOff.status) (w := 1) (by decide) ⟨Nat.le_refl _, by rw [show (1 : UInt64).toNat = 1 from rfl]; have := (E.hmV.off_noWrap (off := MktOff.status) (w := 1) (by decide) (by decide)).2.1; omega⟩
    change E.sMid.mem _ = _; rw [E.hMidAcc _ (Nat.le_trans hLoM hIn.1)]
    exact (serializeTx_slot_readU8_at c metas signers ix df.percProgId hB E.h1 E.hnd1 E.hMGet MktOff.status (by rw [E.hLiveMOp.2.1]; decide)).trans hAct
  have hMGet' : c.accts mktKey = some E.mOp := hMktEq ▸ E.hMGet
  have hNSL := txSlot_noSatLoss_pre hB E.h1 E.h2 E.hnd1 E.hnd2 hMktEq hMGet' E.hLiveMOp hDexM hAct E.hLGet E.hLiveL hDexL
    (fun x hx => E.hMidAcc x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB E.h1 E.hnd1) hx.1))
    (fun x hx => E.hMidAcc x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB E.h2 E.hnd2) hx.1)) hNoSat
  have hNSS := txSlot_noSatLoss_pre hB E.h1 E.h4 E.hnd1 E.hnd4 hMktEq hMGet' E.hLiveMOp hDexM hAct E.hSGet E.hLiveS hDexS
    (fun x hx => E.hMidAcc x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB E.h1 E.hnd1) hx.1))
    (fun x hx => E.hMidAcc x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB E.h4 E.hnd4) hx.1)) hNoSat
  obtain ⟨hOiEq0, hSumL0, hSumS0, hOiL0, hOiS0, hAdlL0, hAdlS0, hSolv0⟩ := hInv.2.2 E.mOp hMGet' E.hLiveMOp hDexM hAct
  have hFresh := E.hFresh
  have hArgs1 : E.sMid.stackSp.toNat ≤ (STACK_MEM_HI - 88).toNat := by rw [E.hMidSp]; exact Nat.le_refl _
  have hArgs2 : (STACK_MEM_HI - 88).toNat + 40 ≤ STACK_MEM_HI.toNat := by decide
  have hFHi : E.sMid.stackSp.toNat ≤ (STACK_MEM_HI - 48).toNat := by rw [E.hMidSp]; decide
  have hCohL_mid : SvmPflMktCoherent mktKey fLData E.sMid := svm_coh_of_pre hB E.h2 E.hnd2 E.hLGet E.hLiveL hDexL E.hMidAcc hCoh
  have hCohS_mid : SvmPflMktCoherent mktKey fSData E.sMid := svm_coh_of_pre hB E.h4 E.hnd4 E.hSGet E.hLiveS hDexS E.hMidAcc hCoh
  obtain ⟨_, _, hKP1NW', hKP1Hi, hDisjMKD, hDisjKPM, hDisjMKL, hDisjMKS, hMktK⟩ := op11_env_getOC hB E
  rw [hMktEq] at hMktK
  have hDelta : sPost.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∧
      sPost.readU64 (mData + MktOff.kLong) = E.sMid.readU64 (mData + MktOff.kLong) ∧
      sPost.readU64 (mData + MktOff.kShort) = E.sMid.readU64 (mData + MktOff.kShort) ∧
      (sPost.readU64 (mData + MktOff.oiLong)).toNat = (sPost.readU64 (mData + MktOff.oiShort)).toNat ∧
      (sPost.readU64 (mData + MktOff.oiLong)).toNat ≤ (sPost.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
      (sPost.readU64 (mData + MktOff.oiShort)).toNat ≤ (sPost.readU64 (mData + MktOff.rawBasisShort)).toNat ∧
      (sPost.readU64 (mData + MktOff.rawBasisLong)).toNat * (sPost.readU64 (mData + MktOff.adlLong)).toNat ≤ (sPost.readU64 (mData + MktOff.oiLong)).toNat * ADL_ONE.toNat ∧
      (sPost.readU64 (mData + MktOff.rawBasisShort)).toNat * (sPost.readU64 (mData + MktOff.adlShort)).toNat ≤ (sPost.readU64 (mData + MktOff.oiShort)).toNat * ADL_ONE.toNat ∧
      (sPost.readU64 (mData + MktOff.rawBasisLong)).toNat + svmPflSideRaw mktKey SIDE_LONG fLData E.sMid + svmPflSideRaw mktKey SIDE_LONG fSData E.sMid =
        (E.sMid.readU64 (mData + MktOff.rawBasisLong)).toNat + svmPflSideRaw mktKey SIDE_LONG fLData sPost + svmPflSideRaw mktKey SIDE_LONG fSData sPost ∧
      (sPost.readU64 (mData + MktOff.rawBasisShort)).toNat + svmPflSideRaw mktKey SIDE_SHORT fLData E.sMid + svmPflSideRaw mktKey SIDE_SHORT fSData E.sMid =
        (E.sMid.readU64 (mData + MktOff.rawBasisShort)).toNat + svmPflSideRaw mktKey SIDE_SHORT fLData sPost + svmPflSideRaw mktKey SIDE_SHORT fSData sPost ∧
      svmMktPoolNetInt mData sPost + svmPflSideUnreal mktKey SIDE_LONG (sPost.readU64 (mData + MktOff.kLong)).toNat fLData sPost +
        svmPflSideUnreal mktKey SIDE_LONG (sPost.readU64 (mData + MktOff.kLong)).toNat fSData sPost +
        svmPflSideUnreal mktKey SIDE_SHORT (sPost.readU64 (mData + MktOff.kShort)).toNat fLData sPost +
        svmPflSideUnreal mktKey SIDE_SHORT (sPost.readU64 (mData + MktOff.kShort)).toNat fSData sPost ≥
      svmMktPoolNetInt mData E.sMid + svmPflSideUnreal mktKey SIDE_LONG (E.sMid.readU64 (mData + MktOff.kLong)).toNat fLData E.sMid +
        svmPflSideUnreal mktKey SIDE_LONG (E.sMid.readU64 (mData + MktOff.kLong)).toNat fSData E.sMid +
        svmPflSideUnreal mktKey SIDE_SHORT (E.sMid.readU64 (mData + MktOff.kShort)).toNat fLData E.sMid +
        svmPflSideUnreal mktKey SIDE_SHORT (E.sMid.readU64 (mData + MktOff.kShort)).toNat fSData E.sMid ∧
      SvmPflMktCoherent mktKey fLData sPost ∧ SvmPflMktCoherent mktKey fSData sPost := by
    have hTr := E.hTrade
    cases hNet : E.isNetted
    · simp only [hNet, Bool.false_eq_true, ↓reduceIte] at hTr
      obtain ⟨_, _, hSt, hKL, hKS, _, hOi, hOL, hOS, hAL, hAS, hRL, hRS, hPool, hCL, hCS, _⟩ :=
        tradeCore_preserves_svmPnlSolvent_singleCoh _ mData fLData fSData (STACK_MEM_HI - 88) mktKey (STACK_MEM_HI - 48) E.sMid sPost
          E.hdV E.hmV E.hfL E.hfS E.hDisjDM E.hDisjDL E.hDisjDS E.hDisjML E.hDisjMS E.hDisjLS hKP1NW' hKP1Hi hDisjMKD hDisjKPM hDisjMKL hDisjMKS
          hArgs1 hArgs2 hFHi hFresh hMktK hMStMid (by rw [hMPreRd MktOff.oiLong (by decide), hMPreRd MktOff.oiShort (by decide)]; exact hOiEq0)
          (by rw [hMPreRd MktOff.oiLong (by decide), hMPreRd MktOff.rawBasisLong (by decide)]; exact hOiL0)
          (by rw [hMPreRd MktOff.oiShort (by decide), hMPreRd MktOff.rawBasisShort (by decide)]; exact hOiS0)
          (by rw [hMPreRd MktOff.rawBasisLong (by decide), hMPreRd MktOff.adlLong (by decide), hMPreRd MktOff.oiLong (by decide)]; exact hAdlL0)
          (by rw [hMPreRd MktOff.rawBasisShort (by decide), hMPreRd MktOff.adlShort (by decide), hMPreRd MktOff.oiShort (by decide)]; exact hAdlS0)
          hCohL_mid hCohS_mid hNSL hNSS (E.hMidRoom.mono (by decide)) hTr
      exact ⟨hSt, hKL, hKS, hOi, hOL, hOS, hAL, hAS, hRL, hRS, hPool, hCL, hCS⟩
    · simp only [hNet, ↓reduceIte] at hTr
      obtain ⟨_, _, hSt, hKL, hKS, _, hOi, hOL, hOS, hAL, hAS, hRL, hRS, hPool, hCL, hCS, _⟩ :=
        tradeNettedCore_preserves_svmPnlSolvent_singleCoh _ mData fLData fSData (STACK_MEM_HI - 88) mktKey (STACK_MEM_HI - 48) E.sMid sPost
          E.hdV E.hmV E.hfL E.hfS E.hDisjDM E.hDisjDL E.hDisjDS E.hDisjML E.hDisjMS E.hDisjLS hKP1NW' hKP1Hi hDisjMKD hDisjKPM hDisjMKL hDisjMKS
          hArgs1 hArgs2 hFHi hFresh hMktK hMStMid (by rw [hMPreRd MktOff.oiLong (by decide), hMPreRd MktOff.oiShort (by decide)]; exact hOiEq0)
          (by rw [hMPreRd MktOff.oiLong (by decide), hMPreRd MktOff.rawBasisLong (by decide)]; exact hOiL0)
          (by rw [hMPreRd MktOff.oiShort (by decide), hMPreRd MktOff.rawBasisShort (by decide)]; exact hOiS0)
          (by rw [hMPreRd MktOff.rawBasisLong (by decide), hMPreRd MktOff.adlLong (by decide), hMPreRd MktOff.oiLong (by decide)]; exact hAdlL0)
          (by rw [hMPreRd MktOff.rawBasisShort (by decide), hMPreRd MktOff.adlShort (by decide), hMPreRd MktOff.oiShort (by decide)]; exact hAdlS0)
          hCohL_mid hCohS_mid hNSL hNSS E.hMidRoom hTr
      exact ⟨hSt, hKL, hKS, hOi, hOL, hOS, hAL, hAS, hRL, hRS, hPool, hCL, hCS⟩
  have hNe24 : k2 ≠ k4 := txAccSpecs_nonDup_key_ne c metas signers E.h2 E.h4 (by decide) E.hnd2 E.hnd4
  have hPre2 := txSlot_pfl_unreal_pre hB E.h2 E.hnd2 E.hLGet E.hLiveL hDexL fun x hx => E.hMidAcc x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB E.h2 E.hnd2) hx.1)
  have hPre4 := txSlot_pfl_unreal_pre hB E.h4 E.hnd4 E.hSGet E.hLiveS hDexS fun x hx => E.hMidAcc x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB E.h4 E.hnd4) hx.1)
  have hPost2 := commitTx_pfl_unreal_post hB E.h2 E.hnd2 E.hLGet E.hLiveL E.hPL' E.hLSz' E.hLByte' E.hLU64' E.hLPk' E.hPL'Live (E.hPL'Dex.trans hDex)
  have hPost4 := commitTx_pfl_unreal_post hB E.h4 E.hnd4 E.hSGet E.hLiveS E.hPS' E.hSSz' E.hSByte' E.hSU64' E.hSPk' E.hPS'Live (E.hPS'Dex.trans hDex)
  have hOthPfl : ∀ k ∈ pflKeys, k ≠ k2 → k ≠ k4 → ∀ sd idx, idx < MAX_LEGS.toNat →
      legSideRawBasis df c' mktKey sd k idx = legSideRawBasis df c mktKey sd k idx ∧
      legSideEntryK df c' mktKey sd k idx = legSideEntryK df c mktKey sd k idx := fun k _ hk2 hk4 sd idx _ =>
    legSide_eq_of_nonPfl (df := df) (fun a' ha' haL _ => hNonPflBack k a' ha' hk2 hk4 haL) (fun a ha haL _ => hNonPflKeep k a ha hk2 hk4 haL) mktKey sd idx
  have hSumRaw : ∀ sd, sumChainLegs (legSideRawBasis df c' mktKey sd) MAX_LEGS.toNat pflKeys +
        svmPflSideRaw mktKey sd fLData E.sMid + svmPflSideRaw mktKey sd fSData E.sMid =
      sumChainLegs (legSideRawBasis df c mktKey sd) MAX_LEGS.toNat pflKeys +
        svmPflSideRaw mktKey sd fLData sPost + svmPflSideRaw mktKey sd fSData sPost := fun sd => by
    have hS' := sumChainLegs_update_two_distinct_keys (legSideRawBasis df c mktKey sd) (legSideRawBasis df c' mktKey sd)
      MAX_LEGS.toNat pflKeys k2 k4 hInv.1 (hInv.2.1 k2 E.pL E.hLGet E.hLiveL hDexL) (hInv.2.1 k4 E.pS E.hSGet E.hLiveS hDexS) hNe24
      fun k hk hk2 hk4 idx hi => (hOthPfl k hk hk2 hk4 sd idx hi).1
    change _ + sumN (legSideRawBasis df c mktKey sd k2) MAX_LEGS.toNat + sumN (legSideRawBasis df c mktKey sd k4) MAX_LEGS.toNat =
      _ + sumN (legSideRawBasis df c' mktKey sd k2) MAX_LEGS.toNat + sumN (legSideRawBasis df c' mktKey sd k4) MAX_LEGS.toNat at hS'
    dsimp only [fLData, fSData, k2, k4] at hS' ⊢
    rw [← hPre2.2.2.2.2 mktKey sd, ← hPre4.2.2.2.2 mktKey sd, hPost2.2.2.2.2 mktKey sd, hPost4.2.2.2.2 mktKey sd] at hS'; exact hS'
  have hUnUp : ∀ sd kSide, sumChainLegsInt (legSideUnrealInt df c' mktKey sd kSide) MAX_LEGS.toNat pflKeys -
        (svmPflSideUnreal mktKey sd kSide fLData sPost + svmPflSideUnreal mktKey sd kSide fSData sPost) =
      sumChainLegsInt (legSideUnrealInt df c mktKey sd kSide) MAX_LEGS.toNat pflKeys -
        (svmPflSideUnreal mktKey sd kSide fLData E.sMid + svmPflSideUnreal mktKey sd kSide fSData E.sMid) := fun sd kSide => by
    let fRow : Pubkey → Int := fun k => sumListInt (legSideUnrealInt df c mktKey sd kSide k) (List.range MAX_LEGS.toNat)
    let gRow : Pubkey → Int := fun k => sumListInt (legSideUnrealInt df c' mktKey sd kSide k) (List.range MAX_LEGS.toNat)
    let midRow : Pubkey → Int := fun k => if k = k2 then gRow k2 else fRow k
    have h1' := sumListInt_update_one fRow midRow pflKeys k2 hInv.1 (hInv.2.1 k2 E.pL E.hLGet E.hLiveL hDexL) fun k _ hk => by simp [midRow, hk]
    have h2' := sumListInt_update_one midRow gRow pflKeys k4 hInv.1 (hInv.2.1 k4 E.pS E.hSGet E.hLiveS hDexS) fun k hk hk4 => by
      by_cases hk2 : k = k2; · subst hk2; simp [midRow]
      · simp only [midRow, hk2, ↓reduceIte]; exact sumListInt_congr _ _ (List.range MAX_LEGS.toNat) fun idx hIdx => by
          have ho := hOthPfl k hk hk2 hk4 sd idx (List.mem_range.mp hIdx); rw [legSideUnrealInt_eq_mul, legSideUnrealInt_eq_mul, ho.1, ho.2]
    have hMid1 : midRow k2 = gRow k2 := by simp [midRow]
    have hMid2 : midRow k4 = fRow k4 := by simp [midRow, hNe24.symm]
    change sumListInt gRow pflKeys - (svmPflSideUnreal mktKey sd kSide fLData sPost + svmPflSideUnreal mktKey sd kSide fSData sPost) =
      sumListInt fRow pflKeys - (svmPflSideUnreal mktKey sd kSide fLData E.sMid + svmPflSideUnreal mktKey sd kSide fSData E.sMid)
    dsimp only [fRow, gRow, k2, k4, fLData, fSData] at h1' h2' hMid1 hMid2 ⊢
    rw [← hPre2.2.2.2.1 mktKey sd kSide] at h1'; rw [hPost2.2.2.2.1 mktKey sd kSide] at hMid1
    rw [← hPre4.2.2.2.1 mktKey sd kSide] at hMid2; rw [hPost4.2.2.2.1 mktKey sd kSide] at h2'; omega
  have hKLEq : acctMktKLong E.mOp' = acctMktKLong E.mOp := by unfold acctMktKLong; rw [hMPostRd MktOff.kLong (by decide), ← hMPreRd MktOff.kLong (by decide)]; exact hDelta.2.1
  have hKSEq : acctMktKShort E.mOp' = acctMktKShort E.mOp := by unfold acctMktKShort; rw [hMPostRd MktOff.kShort (by decide), ← hMPreRd MktOff.kShort (by decide)]; exact hDelta.2.2.1
  have hKLPost : (acctMktKLong E.mOp').toNat = (sPost.readU64 (mData + MktOff.kLong)).toNat := by unfold acctMktKLong; rw [hMPostRd MktOff.kLong (by decide)]
  have hKLPre : (acctMktKLong E.mOp).toNat = (E.sMid.readU64 (mData + MktOff.kLong)).toNat := by unfold acctMktKLong; rw [hMPreRd MktOff.kLong (by decide)]
  have hKSPost : (acctMktKShort E.mOp').toNat = (sPost.readU64 (mData + MktOff.kShort)).toNat := by unfold acctMktKShort; rw [hMPostRd MktOff.kShort (by decide)]
  have hKSPre : (acctMktKShort E.mOp).toNat = (E.sMid.readU64 (mData + MktOff.kShort)).toNat := by unfold acctMktKShort; rw [hMPreRd MktOff.kShort (by decide)]
  have hPoolPre : ((acctMktRealizedPool E.mOp).toNat : Int) * D_PNL - (((acctMktTotalPosPnl E.mOp).toNat : Int) + (acctMktInsFronted E.mOp).toNat) * D_PNL = svmMktPoolNetInt mData E.sMid := by
    unfold acctMktRealizedPool acctMktTotalPosPnl acctMktInsFronted svmMktPoolNetInt
    rw [hMPreRd MktOff.realizedPool (by decide), hMPreRd MktOff.totalPosPnl (by decide), hMPreRd MktOff.insFronted (by decide)]
  have hPoolPost : ((acctMktRealizedPool E.mOp').toNat : Int) * D_PNL - (((acctMktTotalPosPnl E.mOp').toNat : Int) + (acctMktInsFronted E.mOp').toNat) * D_PNL = svmMktPoolNetInt mData sPost := by
    unfold acctMktRealizedPool acctMktTotalPosPnl acctMktInsFronted svmMktPoolNetInt
    rw [hMPostRd MktOff.realizedPool (by decide), hMPostRd MktOff.totalPosPnl (by decide), hMPostRd MktOff.insFronted (by decide)]
  refine ⟨pflKeys, ⟨hInv.1, hCover', fun m' hM' _ _ _ => ?_⟩, fun pK p slotIdx hP' hLP' hDP' hi8 hActP hMktP => ?_⟩
  · have hMOp'm : c'.accts mktKey = some E.mOp' := hMktEq ▸ E.hMOp'
    rw [hMOp'm] at hM'; cases hM'
    have hSumL' := hDelta.2.2.2.2.2.2.2.2.1; have hSumS' := hDelta.2.2.2.2.2.2.2.2.2.1
    have hSL := hSumRaw SIDE_LONG; have hSS := hSumRaw SIDE_SHORT
    have hUL := hUnUp SIDE_LONG (acctMktKLong E.mOp).toNat; have hUS := hUnUp SIDE_SHORT (acctMktKShort E.mOp).toNat
    have hSlk := hDelta.2.2.2.2.2.2.2.2.2.2.1; rw [← hKLPost, ← hKLPre, ← hKSPost, ← hKSPre, hKLEq, hKSEq] at hSlk
    dsimp only [c'] at hSL hSS hUL hUS
    dsimp only [fLData, fSData] at hSumL' hSumS' hSlk
    refine ⟨by unfold acctMktOiLong acctMktOiShort; rw [hMPostRd MktOff.oiLong (by decide), hMPostRd MktOff.oiShort (by decide)]; exact hDelta.2.2.2.1,
      by unfold acctMktRawBasisLong at hSumL0 ⊢; rw [hMPostRd MktOff.rawBasisLong (by decide)]; rw [hMPreRd MktOff.rawBasisLong (by decide)] at hSumL'; exact helper_raw_eq hSumL0 hSumL' hSL,
      by unfold acctMktRawBasisShort at hSumS0 ⊢; rw [hMPostRd MktOff.rawBasisShort (by decide)]; rw [hMPreRd MktOff.rawBasisShort (by decide)] at hSumS'; exact helper_raw_eq hSumS0 hSumS' hSS,
      by unfold acctMktOiLong acctMktRawBasisLong; rw [hMPostRd MktOff.oiLong (by decide), hMPostRd MktOff.rawBasisLong (by decide)]; exact hDelta.2.2.2.2.1,
      by unfold acctMktOiShort acctMktRawBasisShort; rw [hMPostRd MktOff.oiShort (by decide), hMPostRd MktOff.rawBasisShort (by decide)]; exact hDelta.2.2.2.2.2.1,
      by unfold acctMktRawBasisLong acctMktAdlLong acctMktOiLong; rw [hMPostRd MktOff.rawBasisLong (by decide), hMPostRd MktOff.adlLong (by decide), hMPostRd MktOff.oiLong (by decide)]; exact hDelta.2.2.2.2.2.2.1,
      by unfold acctMktRawBasisShort acctMktAdlShort acctMktOiShort; rw [hMPostRd MktOff.rawBasisShort (by decide), hMPostRd MktOff.adlShort (by decide), hMPostRd MktOff.oiShort (by decide)]; exact hDelta.2.2.2.2.2.2.2.1,
      by rw [hKLEq, hKSEq]; exact helper_solv_ge hSolv0 hPoolPre hPoolPost hUL hUS hSlk⟩
  · by_cases hk2 : pK = k2
    · subst hk2; rw [E.hPL'] at hP'; cases hP'
      exact svm_coh_to_commitTx hB E.h2 E.hnd2 E.hLGet E.hLiveL E.hLByte' E.hLU64' E.hLPk' hDelta.2.2.2.2.2.2.2.2.2.2.2.1 hi8 hActP hMktP
    by_cases hk4 : pK = k4
    · subst hk4; rw [E.hPS'] at hP'; cases hP'
      exact svm_coh_to_commitTx hB E.h4 E.hnd4 E.hSGet E.hLiveS E.hSByte' E.hSU64' E.hSPk' hDelta.2.2.2.2.2.2.2.2.2.2.2.2 hi8 hActP hMktP
    · exact hCoh pK p slotIdx (hNonPflBack pK p hP' hk2 hk4 hLP') hLP' hDP' hi8 hActP hMktP

private theorem op11_case_inactive_or_other_mkt
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}
    {mktKey : Pubkey} {pflKeys : List Pubkey}
    (hB : AgaveTxBounds c metas signers ix) (E : Op11Env df c metas signers ix sPost hCpi)
    (hDex : (metas[0]'E.h0).key = df.dexKey)
    (hNotAct : (metas[1]'E.h1).key = mktKey ∧ acctMktStatus E.mOp ≠ STATUS_ACTIVE ∨ (metas[1]'E.h1).key ≠ mktKey)
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys) (hCoh : ChainMktLegCoherent df c mktKey) :
    ∃ pflKeys',
      ChainMktPnlSolventInv df (commitTx c metas signers sPost) mktKey pflKeys' ∧
      ChainMktLegCoherent df (commitTx c metas signers sPost) mktKey := by
  let c' := commitTx c metas signers sPost
  let k0 := (metas[0]'E.h0).key; let k1 := (metas[1]'E.h1).key; let k2 := (metas[2]'E.h2).key; let k4 := (metas[4]'E.h4).key
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
  let fLData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
  let fSData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)
  have hDSzN : DexOff.size.toNat = 136 := rfl; have hMSzN : MktOff.size.toNat = 464 := rfl; have hFSzN : PflOff.size.toNat = 976 := rfl
  obtain ⟨hNonPflBack, hNonPflKeep, hCover'⟩ := op11_nonPfl_bridge E hDex hInv
  have hCohL_mid : SvmPflMktCoherent mktKey fLData E.sMid := svm_coh_of_pre hB E.h2 E.hnd2 E.hLGet E.hLiveL (E.hDexLEq.trans hDex) E.hMidAcc hCoh
  have hCohS_mid : SvmPflMktCoherent mktKey fSData E.sMid := svm_coh_of_pre hB E.h4 E.hnd4 E.hSGet E.hLiveS (E.hDexSEq.trans hDex) E.hMidAcc hCoh
  obtain ⟨hOCL, hOCS, _⟩ := op11_env_getOC hB E
  rcases hNotAct with ⟨hMktEq, hInact⟩ | hMktNe
  · have hNotActPost : acctMktStatus E.mOp' ≠ STATUS_ACTIVE := by
      have hStPre : E.sMid.readU8 (mData + MktOff.status) = acctMktStatus E.mOp := by
        have hLoM := txSlot_dataPtr_ge_accLo df.percProgId hB E.h1 E.hnd1
        have hIn := E.hmV.inSpan_sub (off := MktOff.status) (w := 1) (by decide) ⟨Nat.le_refl _, by rw [show (1 : UInt64).toNat = 1 from rfl]; have := (E.hmV.off_noWrap (off := MktOff.status) (w := 1) (by decide) (by decide)).2.1; omega⟩
        change E.sMid.mem _ = _; rw [E.hMidAcc _ (Nat.le_trans hLoM hIn.1)]
        exact serializeTx_slot_readU8_at c metas signers ix df.percProgId hB E.h1 E.hnd1 E.hMGet MktOff.status (by rw [E.hLiveMOp.2.1]; decide)
      have hStPost : acctMktStatus E.mOp' = sPost.readU8 (mData + MktOff.status) := by
        unfold acctMktStatus; rw [E.hMByte' MktOff.status.toNat (by rw [E.hLiveMOp.2.1]; decide)]; rfl
      rw [hStPost, E.hStatusEq, hStPre]; exact hInact
    have hInv' := pnlSolventInv_preserved_by_non_active_transition hInv hCover' fun m' hM' _ _ hAct' => by
      have hM'k : c'.accts k1 = some m' := by dsimp only [k1]; rwa [hMktEq]
      rw [E.hMOp'] at hM'k; cases hM'k; exact hNotActPost hAct'
    rw [← hMktEq] at hCohL_mid hCohS_mid
    refine ⟨pflKeys, hInv', fun pK p slotIdx hP' hLP' hDP' hi8 hActP hMktP => ?_⟩
    by_cases hk2 : pK = k2
    · subst hk2; rw [E.hPL'] at hP'; cases hP'
      exact svm_coh_to_commitTx hB E.h2 E.hnd2 E.hLGet E.hLiveL E.hLByte' E.hLU64' E.hLPk' (by rw [← hMktEq]; exact hOCL.preserves_coh hCohL_mid) hi8 hActP hMktP
    by_cases hk4 : pK = k4
    · subst hk4; rw [E.hPS'] at hP'; cases hP'
      exact svm_coh_to_commitTx hB E.h4 E.hnd4 E.hSGet E.hLiveS E.hSByte' E.hSU64' E.hSPk' (by rw [← hMktEq]; exact hOCS.preserves_coh hCohS_mid) hi8 hActP hMktP
    · exact hCoh pK p slotIdx (hNonPflBack pK p hP' hk2 hk4 hLP') hLP' hDP' hi8 hActP hMktP
  · have hMktSame : ∀ m', c'.accts mktKey = some m' → isLiveMktAcct df.percProgId m' → acctMktDex m' = df.dexKey → c.accts mktKey = some m' := fun m' hM' hmL _ => by
      by_cases hk0 : mktKey = k0
      · subst hk0; rw [E.hD'] at hM'; cases hM'; have := E.hDSz'.trans E.hLiveD.2.1; have := hmL.2.1; omega
      by_cases hk1 : mktKey = k1
      · exact absurd hk1.symm hMktNe
      by_cases hk2 : mktKey = k2
      · subst hk2; rw [E.hPL'] at hM'; cases hM'; have := E.hLSz'.trans E.hLiveL.2.1; have := hmL.2.1; omega
      by_cases hk4 : mktKey = k4
      · subst hk4; rw [E.hPS'] at hM'; cases hM'; have := E.hSSz'.trans E.hLiveS.2.1; have := hmL.2.1; omega
      · exact E.hCleanPre mktKey m' (by rintro (rfl | rfl | rfl | rfl) <;> contradiction) hM' (by rw [hmL.2.1]; decide)
    have hPre2 := txSlot_pfl_unreal_pre hB E.h2 E.hnd2 E.hLGet E.hLiveL (E.hDexLEq.trans hDex) fun x hx => E.hMidAcc x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB E.h2 E.hnd2) hx.1)
    have hPre4 := txSlot_pfl_unreal_pre hB E.h4 E.hnd4 E.hSGet E.hLiveS (E.hDexSEq.trans hDex) fun x hx => E.hMidAcc x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB E.h4 E.hnd4) hx.1)
    have hPost2 := commitTx_pfl_unreal_post hB E.h2 E.hnd2 E.hLGet E.hLiveL E.hPL' E.hLSz' E.hLByte' E.hLU64' E.hLPk' E.hPL'Live (E.hPL'Dex.trans hDex)
    have hPost4 := commitTx_pfl_unreal_post hB E.h4 E.hnd4 E.hSGet E.hLiveS E.hPS' E.hSSz' E.hSByte' E.hSU64' E.hSPk' E.hPS'Live (E.hPS'Dex.trans hDex)
    have hSlotEqOth : ∀ {fData} (hOC : OtherPubkeyCohPres k1 fData E.sMid sPost) sd idx, idx < 8 →
        svmLegSideRaw mktKey sd fData sPost idx = svmLegSideRaw mktKey sd fData E.sMid idx ∧
        svmLegSideEntryK mktKey sd fData sPost idx = svmLegSideEntryK mktKey sd fData E.sMid idx := fun {fData} hOC sd idx hi => by
      let lp := Program.legPtrAt fData (UInt64.ofNat idx)
      by_cases hPre : E.sMid.readU8 (lp + LegOff.active) ≠ 0 ∧ readPubkey E.sMid (lp + LegOff.market) = mktKey
      · obtain ⟨hA, hS, hM, hR, hE⟩ := hOC.preserves_legs_for_other_mkt hMktNe.symm idx hi (Or.inl hPre)
        exact ⟨by unfold svmLegSideRaw ProofC_WindDownLiveness.svmLegSideRaw; dsimp only; rw [hA, hS, hM, hR],
               by unfold svmLegSideEntryK; dsimp only; rw [hA, hS, hM, hE]⟩
      · by_cases hPost : sPost.readU8 (lp + LegOff.active) ≠ 0 ∧ readPubkey sPost (lp + LegOff.market) = mktKey
        · obtain ⟨hA, hS, hM, hR, hE⟩ := hOC.preserves_legs_for_other_mkt hMktNe.symm idx hi (Or.inr hPost)
          exact ⟨by unfold svmLegSideRaw ProofC_WindDownLiveness.svmLegSideRaw; dsimp only; rw [hA, hS, hM, hR],
                 by unfold svmLegSideEntryK; dsimp only; rw [hA, hS, hM, hE]⟩
        · have hZ : ∀ {st : SvmState}, ¬ (st.readU8 (lp + LegOff.active) ≠ 0 ∧ readPubkey st (lp + LegOff.market) = mktKey) →
              svmLegSideRaw mktKey sd fData st idx = 0 ∧ svmLegSideEntryK mktKey sd fData st idx = 0 := fun {st} hN => by
            by_cases hA : st.readU8 (lp + LegOff.active) = 0
            · exact ⟨by unfold svmLegSideRaw ProofC_WindDownLiveness.svmLegSideRaw; dsimp only; simp [lp, hA], by unfold svmLegSideEntryK; dsimp only; simp [lp, hA]⟩
            · have hNe : readPubkey st (lp + LegOff.market) ≠ mktKey := fun hm => hN ⟨hA, hm⟩
              exact ⟨by unfold svmLegSideRaw ProofC_WindDownLiveness.svmLegSideRaw; dsimp only; simp [lp, beq_false_of_ne hNe],
                     by unfold svmLegSideEntryK; dsimp only; simp [lp, beq_false_of_ne hNe]⟩
          have z1 := hZ hPre; have z2 := hZ hPost; exact ⟨z2.1.trans z1.1.symm, z2.2.trans z1.2.symm⟩
    have hInv' := pnlSolventInv_preserved_by_frame hInv hCover' (fun k _ idx hi8 => by
      by_cases hk2 : k = k2
      · subst hk2; dsimp only [k2, fLData]
        rw [hPost2.1 mktKey SIDE_LONG idx hi8, hPost2.1 mktKey SIDE_SHORT idx hi8, hPost2.2.1 mktKey SIDE_LONG idx hi8, hPost2.2.1 mktKey SIDE_SHORT idx hi8,
          ← hPre2.1 mktKey SIDE_LONG idx hi8, ← hPre2.1 mktKey SIDE_SHORT idx hi8, ← hPre2.2.1 mktKey SIDE_LONG idx hi8, ← hPre2.2.1 mktKey SIDE_SHORT idx hi8]
        exact ⟨(hSlotEqOth hOCL SIDE_LONG idx hi8).1, (hSlotEqOth hOCL SIDE_SHORT idx hi8).1,
               (hSlotEqOth hOCL SIDE_LONG idx hi8).2, (hSlotEqOth hOCL SIDE_SHORT idx hi8).2⟩
      by_cases hk4 : k = k4
      · subst hk4; dsimp only [k4, fSData]
        rw [hPost4.1 mktKey SIDE_LONG idx hi8, hPost4.1 mktKey SIDE_SHORT idx hi8, hPost4.2.1 mktKey SIDE_LONG idx hi8, hPost4.2.1 mktKey SIDE_SHORT idx hi8,
          ← hPre4.1 mktKey SIDE_LONG idx hi8, ← hPre4.1 mktKey SIDE_SHORT idx hi8, ← hPre4.2.1 mktKey SIDE_LONG idx hi8, ← hPre4.2.1 mktKey SIDE_SHORT idx hi8]
        exact ⟨(hSlotEqOth hOCS SIDE_LONG idx hi8).1, (hSlotEqOth hOCS SIDE_SHORT idx hi8).1,
               (hSlotEqOth hOCS SIDE_LONG idx hi8).2, (hSlotEqOth hOCS SIDE_SHORT idx hi8).2⟩
      · have eL := legSide_eq_of_nonPfl (df := df) (fun a' ha' haL _ => hNonPflBack k a' ha' hk2 hk4 haL) (fun a ha haL _ => hNonPflKeep k a ha hk2 hk4 haL) mktKey SIDE_LONG idx
        have eS := legSide_eq_of_nonPfl (df := df) (fun a' ha' haL _ => hNonPflBack k a' ha' hk2 hk4 haL) (fun a ha haL _ => hNonPflKeep k a ha hk2 hk4 haL) mktKey SIDE_SHORT idx
        exact ⟨eL.1, eS.1, eL.2, eS.2⟩)
      fun m' hm' hmL hmD hmSt => ⟨m', hMktSame m' hm' hmL hmD, hmL, hmD, hmSt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hCohOth : ∀ {fData} (hOC : OtherPubkeyCohPres k1 fData E.sMid sPost) (hCohM : SvmPflMktCoherent mktKey fData E.sMid),
        SvmPflMktCoherent mktKey fData sPost := fun {fData} hOC hCohM slotIdx hi8 hActP hMktP => by
      obtain ⟨hA, hS, hM, hR, _⟩ := hOC.preserves_legs_for_other_mkt hMktNe.symm slotIdx hi8 (Or.inr ⟨hActP, hMktP⟩)
      rw [hS, hR]; exact hCohM slotIdx hi8 (by rwa [← hA]) (by rwa [← hM])
    refine ⟨pflKeys, hInv', fun pK p slotIdx hP' hLP' hDP' hi8 hActP hMktP => ?_⟩
    by_cases hk2 : pK = k2
    · subst hk2; rw [E.hPL'] at hP'; cases hP'
      exact svm_coh_to_commitTx hB E.h2 E.hnd2 E.hLGet E.hLiveL E.hLByte' E.hLU64' E.hLPk' (hCohOth hOCL hCohL_mid) hi8 hActP hMktP
    by_cases hk4 : pK = k4
    · subst hk4; rw [E.hPS'] at hP'; cases hP'
      exact svm_coh_to_commitTx hB E.h4 E.hnd4 E.hSGet E.hLiveS E.hSByte' E.hSU64' E.hSPk' (hCohOth hOCS hCohS_mid) hi8 hActP hMktP
    · exact hCoh pK p slotIdx (hNonPflBack pK p hP' hk2 hk4 hLP') hLP' hDP' hi8 hActP hMktP

private theorem op11_case_other_dex
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}
    {mktKey : Pubkey} {pflKeys : List Pubkey}
    (E : Op11Env df c metas signers ix sPost hCpi)
    (hDex : (metas[0]'E.h0).key ≠ df.dexKey)
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys) (hCoh : ChainMktLegCoherent df c mktKey) :
    ∃ pflKeys',
      ChainMktPnlSolventInv df (commitTx c metas signers sPost) mktKey pflKeys' ∧
      ChainMktLegCoherent df (commitTx c metas signers sPost) mktKey := by
  let c' := commitTx c metas signers sPost
  let k0 := (metas[0]'E.h0).key; let k1 := (metas[1]'E.h1).key; let k2 := (metas[2]'E.h2).key; let k4 := (metas[4]'E.h4).key
  have hDSzN : DexOff.size.toNat = 136 := rfl; have hMSzN : MktOff.size.toNat = 464 := rfl; have hFSzN : PflOff.size.toNat = 976 := rfl
  have hBackA : ∀ k a', c'.accts k = some a' →
      ((isLiveMktAcct df.percProgId a' ∧ acctMktDex a' = df.dexKey) ∨
       (isLivePflAcct df.percProgId a' ∧ acctPflDex a' = df.dexKey)) → c.accts k = some a' := fun k a' hN hL => by
    by_cases hk0 : k = k0
    · subst hk0; rw [E.hD'] at hN; cases hN; rcases hL with ⟨hm, _⟩ | ⟨hp, _⟩
      · have := E.hDSz'.trans E.hLiveD.2.1; have := hm.2.1; omega
      · have := E.hDSz'.trans E.hLiveD.2.1; have := hp.2.1; omega
    by_cases hk1 : k = k1
    · subst hk1; rw [E.hMOp'] at hN; cases hN; rcases hL with ⟨_, hD⟩ | ⟨hp, _⟩
      · exact False.elim (hDex (E.hMOp'Dex.symm.trans hD))
      · have := E.hMSz'.trans E.hLiveMOp.2.1; have := hp.2.1; omega
    by_cases hk2 : k = k2
    · subst hk2; rw [E.hPL'] at hN; cases hN; rcases hL with ⟨hm, _⟩ | ⟨_, hD⟩
      · have := E.hLSz'.trans E.hLiveL.2.1; have := hm.2.1; omega
      · exact False.elim (hDex (E.hPL'Dex.symm.trans hD))
    by_cases hk4 : k = k4
    · subst hk4; rw [E.hPS'] at hN; cases hN; rcases hL with ⟨hm, _⟩ | ⟨_, hD⟩
      · have := E.hSSz'.trans E.hLiveS.2.1; have := hm.2.1; omega
      · exact False.elim (hDex (E.hPS'Dex.symm.trans hD))
    · exact E.hCleanPre k a' (by rintro (rfl | rfl | rfl | rfl) <;> contradiction) hN (by rcases hL with ⟨hm, _⟩ | ⟨hp, _⟩; rw [hm.2.1]; decide; rw [hp.2.1]; decide)
  have hKeepA : ∀ k a, c.accts k = some a →
      ((isLiveMktAcct df.percProgId a ∧ acctMktDex a = df.dexKey) ∨
       (isLivePflAcct df.percProgId a ∧ acctPflDex a = df.dexKey)) → c'.accts k = some a := fun k a hI hL => by
    by_cases hk0 : k = k0
    · subst hk0; rw [E.hDGet] at hI; cases hI; rcases hL with ⟨hm, _⟩ | ⟨hp, _⟩
      · have := hm.2.1; have := E.hLiveD.2.1; omega
      · have := hp.2.1; have := E.hLiveD.2.1; omega
    by_cases hk1 : k = k1
    · subst hk1; rw [E.hMGet] at hI; cases hI; rcases hL with ⟨_, hD⟩ | ⟨hp, _⟩
      · exact False.elim (hDex (E.hDexMOpEq.symm.trans hD))
      · have := hp.2.1; have := E.hLiveMOp.2.1; omega
    by_cases hk2 : k = k2
    · subst hk2; rw [E.hLGet] at hI; cases hI; rcases hL with ⟨hm, _⟩ | ⟨_, hD⟩
      · have := hm.2.1; have := E.hLiveL.2.1; omega
      · exact False.elim (hDex (E.hDexLEq.symm.trans hD))
    by_cases hk4 : k = k4
    · subst hk4; rw [E.hSGet] at hI; cases hI; rcases hL with ⟨hm, _⟩ | ⟨_, hD⟩
      · have := hm.2.1; have := E.hLiveS.2.1; omega
      · exact False.elim (hDex (E.hDexSEq.symm.trans hD))
    · exact E.hCleanKeep k a (by rintro (rfl | rfl | rfl | rfl) <;> contradiction) hI
  have hCoverA : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys := fun pKey p hp hpL hpD =>
    hInv.2.1 pKey p (hBackA pKey p hp (Or.inr ⟨hpL, hpD⟩)) hpL hpD
  have hInv' := pnlSolventInv_preserved_by_frame hInv hCoverA (fun pK _ idx _ =>
    let eL := legSide_eq_of_nonPfl (df := df) (fun a' ha' hpL hpD => hBackA pK a' ha' (Or.inr ⟨hpL, hpD⟩))
      (fun a ha hpL hpD => hKeepA pK a ha (Or.inr ⟨hpL, hpD⟩)) mktKey SIDE_LONG idx
    let eS := legSide_eq_of_nonPfl (df := df) (fun a' ha' hpL hpD => hBackA pK a' ha' (Or.inr ⟨hpL, hpD⟩))
      (fun a ha hpL hpD => hKeepA pK a ha (Or.inr ⟨hpL, hpD⟩)) mktKey SIDE_SHORT idx
    ⟨eL.1, eS.1, eL.2, eS.2⟩)
    fun m' hm' hmL hmD hmA => ⟨m', hBackA mktKey m' hm' (Or.inl ⟨hmL, hmD⟩), hmL, hmD, hmA, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨pflKeys, hInv', fun pK p slotIdx hp hpL hpD hi8 hActP hMktP =>
    hCoh pK p slotIdx (hBackA pK p hp (Or.inr ⟨hpL, hpD⟩)) hpL hpD hi8 hActP hMktP⟩

/-- **Uniform P&L-Solvency Preservation (`op11_trade_preserves_pnlSolvent`)**:
    For compiled `Op 11` (`Program.handleTrade`, modes `0..4`) executed under `AgaveTxBounds`,
    both `ChainMktPnlSolventInv` and `ChainMktLegCoherent` are preserved for every live market
    `mktKey` of deployment `df`. -/
theorem op11_trade_preserves_pnlSolvent
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}
    {mktKey : Pubkey} {pflKeys : List Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleTrade ACC_MEM_LO
             (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost)
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hCoh : ChainMktLegCoherent df c mktKey)
    (hNoSat : ChainMktNoSatLoss df c mktKey) :
    ∃ pflKeys',
      ChainMktPnlSolventInv df (commitTx c metas signers sPost) mktKey pflKeys' ∧
      ChainMktLegCoherent df (commitTx c metas signers sPost) mktKey := by
  obtain ⟨E⟩ := op11_setup hB hOk
  by_cases hDex : (metas[0]'E.h0).key = df.dexKey
  · by_cases hMkt : (metas[1]'E.h1).key = mktKey
    · by_cases hAct : acctMktStatus E.mOp = STATUS_ACTIVE
      · exact op11_case_active hB E hDex hMkt hAct hInv hCoh hNoSat
      · exact op11_case_inactive_or_other_mkt hB E hDex (Or.inl ⟨hMkt, hAct⟩) hInv hCoh
    · exact op11_case_inactive_or_other_mkt hB E hDex (Or.inr hMkt) hInv hCoh
  · exact op11_case_other_dex E hDex hInv hCoh

end Percolator.Verify.PnlSolventOp11
