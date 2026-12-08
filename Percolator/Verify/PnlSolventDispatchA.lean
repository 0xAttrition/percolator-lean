/-
  Percolator.Verify.PnlSolventDispatchA
  Compiled-handler `ChainMktPnlSolventInv` + `ChainMktLegCoherent` preservation for all 16
  non-trade/non-settle opcodes, `Op 2 CreateMarket` genesis establishment (with
  `ChainMktCreationRules`), `Op 4 UpdateOracle` (`applySidePay` 0/1/2-step k-shift),
  plus `externalTx_preserves_pnlSolvent` and `slotTick_preserves_pnlSolvent`.

  Strictly pure Lean 4 kernel (`[propext, Classical.choice, Quot.sound]` only):
  0 `sorry`, 0 custom `axiom`, 0 `bv_decide`, 0 `native_decide`, 0 heartbeat bumps, 0 warnings.
-/
import Percolator.Verify.PnlSolventKernels
import Percolator.Verify.HandlerFramesA
import Percolator.Verify.HandlerFramesB
import Percolator.Verify.HandlerFramesC
import Percolator.Verify.ProofA_ExactRules

namespace Percolator.Verify.PnlSolventDispatchA

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.ChainPnlSolvent
open Percolator.Verify.PnlSolventKernels
open Percolator.Verify.KeeperTraceAlgebra
open Percolator.Verify.ProofC_WindDownLiveness hiding legSideRawBasis isLiveDexPflBool isLiveDexPflBool_eq_true_iff

/-! ===========================================================================
    SECTION 1: SHARED FRAME, READBACK & LEG-COHERENCE INFRASTRUCTURE
    =========================================================================== -/

private theorem stackRoom_serializeTx (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) {n : Nat} (hn : n ≤ STACK_MEM_HI.toNat) :
    StackRoom (serializeTx c metas signers ix progId) n := ⟨hn, Nat.le_refl _⟩
private theorem stack_le_accLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide

/-- Two `ChainAcct`s agree on `owner` and `data` (ignoring `lamports` and `executable`). -/
def AcctSameData (a1 a2 : ChainAcct) : Prop := a1.owner = a2.owner ∧ a1.data = a2.data

private abbrev LegSidesEq (df : DeploymentFacts) (c c' : Chain) (mktKey pk : Pubkey) (i : Nat) : Prop :=
  legSideRawBasis df c' mktKey SIDE_LONG pk i = legSideRawBasis df c mktKey SIDE_LONG pk i ∧
  legSideRawBasis df c' mktKey SIDE_SHORT pk i = legSideRawBasis df c mktKey SIDE_SHORT pk i ∧
  legSideEntryK df c' mktKey SIDE_LONG pk i = legSideEntryK df c mktKey SIDE_LONG pk i ∧
  legSideEntryK df c' mktKey SIDE_SHORT pk i = legSideEntryK df c mktKey SIDE_SHORT pk i

private abbrev MktFieldsSame (m m' : ChainAcct) : Prop :=
  acctMktOiLong m' = acctMktOiLong m ∧ acctMktOiShort m' = acctMktOiShort m ∧ acctMktRawBasisLong m' = acctMktRawBasisLong m ∧
  acctMktRawBasisShort m' = acctMktRawBasisShort m ∧ acctMktAdlLong m' = acctMktAdlLong m ∧ acctMktAdlShort m' = acctMktAdlShort m ∧
  acctMktKLong m' = acctMktKLong m ∧ acctMktKShort m' = acctMktKShort m ∧ acctMktRealizedPool m' = acctMktRealizedPool m ∧
  acctMktTotalPosPnl m' = acctMktTotalPosPnl m ∧ acctMktInsFronted m' = acctMktInsFronted m

private abbrev SlotsCleanOutside (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) (sPost : SvmState) (Dirty : Pubkey → Prop) : Prop :=
  ∀ (j : Nat) (hj : j < metas.length), ¬ Dirty (metas[j]'hj).key → ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
    ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x → sPost.mem x = (serializeTx c metas signers ix progId).mem x

private abbrev SlotPostRead (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (sPost : SvmState) (j : Nat) (hj : j < metas.length) (aPre : ChainAcct) (W : UInt64 → Prop) : Prop :=
  ∃ aPost, (commitTx c metas signers sPost).accts (metas[j]'hj).key = some aPost ∧ aPost.owner = aPre.owner ∧ aPost.data.size = aPre.data.size ∧
    (∀ t < aPre.data.size, ¬ W (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat t) → byteArrayRead aPost.data t = byteArrayRead aPre.data t) ∧
    (∀ t < aPre.data.size, byteArrayRead aPost.data t = sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat t)) ∧
    (∀ o : Nat, o + 4 ≤ aPre.data.size → byteArrayReadU32 aPost.data o = sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat o)) ∧
    (∀ o : Nat, o + 8 ≤ aPre.data.size → byteArrayReadU64 aPost.data o = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat o))

private abbrev SameOutside (c c' : Chain) (Dirty : Pubkey → Prop) : Prop :=
  ∀ k, ¬ Dirty k → (∀ a, c.accts k = some a → ∃ a', c'.accts k = some a' ∧ AcctSameData a' a) ∧
    (∀ a', c'.accts k = some a' → 0 < a'.data.size → ∃ a, c.accts k = some a ∧ AcctSameData a' a)

private theorem acctSameData_livePfl {progId : Pubkey} {a1 a2 : ChainAcct} (h : AcctSameData a1 a2) : isLivePflAcct progId a1 ↔ isLivePflAcct progId a2 := by
  simp [isLivePflAcct, acctMagic, h.1, h.2]

private theorem legSide_eq_of_acctSameData {df : DeploymentFacts} {c c' : Chain} {mktKey pKey : Pubkey} {a1 a2 : ChainAcct}
    (h1 : c.accts pKey = some a1) (h2 : c'.accts pKey = some a2) (hSame : AcctSameData a2 a1) (i : Nat) : LegSidesEq df c c' mktKey pKey i := by
  simp [LegSidesEq, legSideRawBasis, legSideEntryK, isLiveDexPflBool, acctMagic, acctPflDex, acctLegActive, acctLegMarket, acctLegSide, acctLegRawBasis, acctLegEntryK, h1, h2, hSame.1, hSame.2]

private theorem dirty_nonLive_legSide_eq {df : DeploymentFacts} {c c' : Chain} {mktKey pKey : Pubkey}
    (hF1 : ∀ a, c.accts pKey = some a → ¬ isLivePflAcct df.percProgId a) (hF2 : ∀ a', c'.accts pKey = some a' → ¬ isLivePflAcct df.percProgId a') (i : Nat) :
    LegSidesEq df c c' mktKey pKey i := by
  have hb1 : ∀ a, c.accts pKey = some a → isLiveDexPflBool df a = false := fun a ha => Bool.eq_false_iff.mpr fun hT => hF1 a ha (isLiveDexPflBool_eq_true_iff.mp hT).1
  have hb2 : ∀ a', c'.accts pKey = some a' → isLiveDexPflBool df a' = false := fun a' ha' => Bool.eq_false_iff.mpr fun hT => hF2 a' ha' (isLiveDexPflBool_eq_true_iff.mp hT).1
  cases h1 : c.accts pKey <;> cases h2 : c'.accts pKey <;> simp [LegSidesEq, legSideRawBasis, legSideEntryK, h1, h2, hb1, hb2]

private theorem clean_legSide_eq {df : DeploymentFacts} {c c' : Chain} {mktKey pKey : Pubkey}
    (h1 : ∀ a, c.accts pKey = some a → ∃ a', c'.accts pKey = some a' ∧ AcctSameData a' a)
    (h2 : ∀ a', c'.accts pKey = some a' → 0 < a'.data.size → ∃ a, c.accts pKey = some a ∧ AcctSameData a' a) (i : Nat) : LegSidesEq df c c' mktKey pKey i := by
  cases ha : c.accts pKey with
  | some a => obtain ⟨a', ha', hS⟩ := h1 a ha; exact legSide_eq_of_acctSameData ha ha' hS i
  | none => exact dirty_nonLive_legSide_eq (fun a h => by rw [ha] at h; cases h) (fun a' hA' hL => by obtain ⟨a, hA, _⟩ := h2 a' hA' (by rw [hL.2.1]; decide); rw [ha] at hA; cases hA) i

private theorem mkt_sameData_fields {df : DeploymentFacts} {c : Chain} {mktKey : Pubkey} {m m' : ChainAcct} (hM : c.accts mktKey = some m) (hS : AcctSameData m' m)
    (hLM' : isLiveMktAcct df.percProgId m') (hDM' : acctMktDex m' = df.dexKey) (hAct' : acctMktStatus m' = STATUS_ACTIVE) :
    ∃ m0, c.accts mktKey = some m0 ∧ isLiveMktAcct df.percProgId m0 ∧ acctMktDex m0 = df.dexKey ∧ acctMktStatus m0 = STATUS_ACTIVE ∧ MktFieldsSame m0 m' :=
  have hD := hS.2
  ⟨m, hM, by simpa [isLiveMktAcct, acctMagic, hS.1, hD] using hLM', by simpa [acctMktDex, hD] using hDM', by simpa [acctMktStatus, hD] using hAct',
    by simp [MktFieldsSame, acctMktOiLong, acctMktOiShort, acctMktRawBasisLong, acctMktRawBasisShort, acctMktAdlLong, acctMktAdlShort, acctMktKLong, acctMktKShort, acctMktRealizedPool, acctMktTotalPosPnl, acctMktInsFronted, hD]⟩

/-- Any transition `c → c'` keeping every live `df` Market at `mktKey` and every live `df`
    Portfolio owner/data-identical in both directions preserves `ChainMktPnlSolventInv` and
    `ChainMktLegCoherent`. -/
theorem unchanged_df_accounts_preserves_pnlSolvent
    {df : DeploymentFacts} {c c' : Chain} {mktKey : Pubkey} {pflKeys : List Pubkey}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys) (hCoh : ChainMktLegCoherent df c mktKey)
    (hKeepP : ∀ k a, c.accts k = some a → isLivePflAcct df.percProgId a → acctPflDex a = df.dexKey → ∃ a', c'.accts k = some a' ∧ AcctSameData a' a)
    (hBackP : ∀ k a', c'.accts k = some a' → isLivePflAcct df.percProgId a' → acctPflDex a' = df.dexKey → ∃ a, c.accts k = some a ∧ AcctSameData a' a)
    (hBackM : ∀ m', c'.accts mktKey = some m' → isLiveMktAcct df.percProgId m' → acctMktDex m' = df.dexKey → acctMktStatus m' = STATUS_ACTIVE → ∃ m, c.accts mktKey = some m ∧ AcctSameData m' m) :
    ChainMktPnlSolventInv df c' mktKey pflKeys ∧ ChainMktLegCoherent df c' mktKey := by
  have hCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys := fun pKey p hP' hLP' hDP' => by
    obtain ⟨a, hA, hS⟩ := hBackP pKey p hP' hLP' hDP'; exact hInv.2.1 pKey a hA ((acctSameData_livePfl hS).mp hLP') (by simp [acctPflDex, ← hS.2]; exact hDP')
  refine ⟨pnlSolventInv_preserved_by_frame hInv hCover' (fun pKey _ i _ => by
      by_cases hC : ∃ a, c.accts pKey = some a ∧ isLivePflAcct df.percProgId a ∧ acctPflDex a = df.dexKey
      · obtain ⟨a, hA, hLA, hDA⟩ := hC; obtain ⟨a', hA', hS⟩ := hKeepP pKey a hA hLA hDA; exact legSide_eq_of_acctSameData hA hA' hS i
      · have hNL : ∀ a, c.accts pKey = some a → isLiveDexPflBool df a = false := fun a hA => Bool.eq_false_iff.mpr fun hT => let hP := isLiveDexPflBool_eq_true_iff.mp hT; hC ⟨a, hA, hP.1, hP.2⟩
        have hNL' : ∀ a', c'.accts pKey = some a' → isLiveDexPflBool df a' = false := fun a' hA' => Bool.eq_false_iff.mpr fun hT => by
          let hP := isLiveDexPflBool_eq_true_iff.mp hT; obtain ⟨a, hA, hS⟩ := hBackP pKey a' hA' hP.1 hP.2; exact hC ⟨a, hA, (acctSameData_livePfl hS).mp hP.1, by simp [acctPflDex, ← hS.2]; exact hP.2⟩
        cases hPre : c.accts pKey <;> cases hPost : c'.accts pKey <;> simp [legSideRawBasis, legSideEntryK, hPre, hPost, hNL, hNL'])
      (fun m' hM' hLM' hDM' hAct' => by obtain ⟨m, hM, hS⟩ := hBackM m' hM' hLM' hDM' hAct'; exact mkt_sameData_fields hM hS hLM' hDM' hAct'),
    fun pKey p slotIdx hP' hLP' hDP' hi hAct hMkt => by
      obtain ⟨a, hA, hS⟩ := hBackP pKey p hP' hLP' hDP'
      simpa [acctLegSide, acctLegRawBasis, hS.2] using hCoh pKey a slotIdx hA ((acctSameData_livePfl hS).mp hLP')
        (by simp [acctPflDex, ← hS.2]; exact hDP') hi (by simpa [acctLegActive, hS.2] using hAct) (by simpa [acctLegMarket, hS.2] using hMkt)⟩


/-- **External Program Transaction Preservation**: any transaction targeting an external program
    (so every live `df` Market and live `df` Portfolio is unchanged) preserves both invariants. -/
theorem externalTx_preserves_pnlSolvent
    {df : DeploymentFacts} {c c' : Chain} {mktKey : Pubkey} {pflKeys : List Pubkey}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys) (hCoh : ChainMktLegCoherent df c mktKey)
    (hDfKeep : ∀ k a, c.accts k = some a → a.owner = df.percProgId → c'.accts k = some a)
    (hDfBack : ∀ k a', c'.accts k = some a' → a'.owner = df.percProgId → c.accts k = some a') :
    ChainMktPnlSolventInv df c' mktKey pflKeys ∧ ChainMktLegCoherent df c' mktKey :=
  unchanged_df_accounts_preserves_pnlSolvent hInv hCoh (fun k a hA hL _ => ⟨a, hDfKeep k a hA hL.1, rfl, rfl⟩)
    (fun k a' hA' hL' _ => ⟨a', hDfBack k a' hA' hL'.1, rfl, rfl⟩) (fun m' hM' hLM' _ _ => ⟨m', hDfBack mktKey m' hM' hLM'.1, rfl, rfl⟩)

/-- **Slot Tick Preservation**: advancing `c.slot` without changing `c.accts` preserves both invariants. -/
theorem slotTick_preserves_pnlSolvent
    {df : DeploymentFacts} {c : Chain} {slot' : UInt64} {mktKey : Pubkey} {pflKeys : List Pubkey}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys) (hCoh : ChainMktLegCoherent df c mktKey) :
    ChainMktPnlSolventInv df { c with slot := slot' } mktKey pflKeys ∧ ChainMktLegCoherent df { c with slot := slot' } mktKey :=
  unchanged_df_accounts_preserves_pnlSolvent hInv hCoh (fun _ a h _ _ => ⟨a, h, rfl, rfl⟩) (fun _ a' h _ _ => ⟨a', h, rfl, rfl⟩) (fun m' h _ _ _ => ⟨m', h, rfl, rfl⟩)

private theorem commitTx_owner_data_unchanged_of_mem_outside
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix) {k : Pubkey}
    (hClean : ∀ (j : Nat) (hj : j < metas.length), ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false → (metas[j]'hj).key = k →
      (∀ x : UInt64, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) x → sPost.mem x = (serializeTx c metas signers ix progId).mem x) ∧
      (∀ x : UInt64, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty k).data.size x → sPost.mem x = (serializeTx c metas signers ix progId).mem x)) :
    (∀ a, c.accts k = some a → ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ AcctSameData a' a) ∧
    (∀ a', (commitTx c metas signers sPost).accts k = some a' → 0 < a'.data.size → ∃ a, c.accts k = some a ∧ AcctSameData a' a) := by
  have hKeep : ∀ a, c.accts k = some a → ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ AcctSameData a' a := fun a hOld => by
    by_cases hWrt : metaIsWritable metas k = true
    · obtain ⟨j, hj, hkj, hnd, _⟩ := commitTx_writable_slot c metas signers sPost hWrt; have ⟨hMeta, hData⟩ := hClean j hj hnd hkj
      have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
      have hOrk : (c.acctOrEmpty k).data.size = a.data.size := by unfold Chain.acctOrEmpty; rw [hOld]
      have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd; have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hI.2.1; omega)
      obtain ⟨a', hPost, hOwn', hSz', _, hByte', _, _, _, _⟩ := commitTx_writable_slot_read c metas signers ix progId sPost k a hB hOld j hj hkj hnd hWrt (fun x hx => hMeta x (Or.inl hx)) (fun x hx => hMeta x (Or.inr hx))
      refine ⟨a', hPost, hOwn', ByteArray.ext (Array.ext hSz' fun i hi1 _ => by
        have hi : i < a.data.size := hSz' ▸ hi1
        have hAi := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (k := i) (by rw [hDP]; rw [← hOr] at hi; have := hI.2.1; omega)
        have hb1 : byteArrayRead a'.data i = a'.data.data[i] := by unfold byteArrayRead; simp only [show i < a'.data.size from hi1, ↓reduceDIte]; rfl
        have hb2 : byteArrayRead a.data i = a.data.data[i] := by unfold byteArrayRead; simp only [hi, ↓reduceDIte]; rfl
        rw [← hb1, ← hb2, hByte' i hi, hData _ (by rw [hOrk]; exact ⟨by rw [hAi]; omega, by rw [hAi]; omega⟩)]
        have hPre := hI.2.2.2.2.2.2.2.2.2 i (by rw [hOr]; exact hi); rwa [hOr] at hPre)⟩
    · exact ⟨a, by rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt), hOld], rfl, rfl⟩
  refine ⟨hKeep, fun a' hPost _ => ?_⟩
  cases hPre : c.accts k with
  | some a => obtain ⟨a'', hPost', hSame⟩ := hKeep a hPre; rw [hPost'] at hPost; cases hPost; exact ⟨a, rfl, hSame⟩
  | none => have := commitTx_none_implies_dataLen_zero_of_header_preserved c metas signers ix progId sPost hB hPre hPost fun j hj hkj hnd x hx => (hClean j hj hnd hkj).1 x (Or.inr hx); omega

private theorem zeroWordsLoop_mem_zero (base off nWords : UInt64) (s s' : SvmState) (hOffNW : off.toNat + nWords.toNat * 8 < 2 ^ 64)
    (hNW : base.toNat + off.toNat + nWords.toNat * 8 < 2 ^ 64) (hok : Program.zeroWordsLoop base off nWords s = .ok () s') : ∀ i < nWords.toNat * 8, s'.mem (base + off + UInt64.ofNat i) = 0 := by
  suffices ∀ n : Nat, ∀ (o nw : UInt64) (st st' : SvmState), nw.toNat = n → o.toNat + nw.toNat * 8 < 2 ^ 64 → base.toNat + o.toNat + nw.toNat * 8 < 2 ^ 64 →
      Program.zeroWordsLoop base o nw st = .ok () st' → ∀ i < nw.toNat * 8, st'.mem (base + o + UInt64.ofNat i) = 0 from this nWords.toNat off nWords s s' rfl hOffNW hNW hok
  intro n; induction n with
  | zero => intro o nw _ _ hnw _ _ _ i hi; rw [hnw] at hi; omega
  | succ k ih =>
    intro o nw st st' hnw hOffNW' hNW' h i hi
    have hne : ¬ (nw == 0) = true := fun hb => by have h0 := beq_iff_eq.mp hb; subst h0; simp at hnw
    unfold Program.zeroWordsLoop at h; simp only [hne] at h
    rcases (bind_ok_iff _ _ () st st').mp h with ⟨u1, s1, hst, hrec⟩; have hs1 := (storeU64_ok_iff base o 0 u1 st s1).mp hst
    have h1 : (1 : UInt64).toNat = 1 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
    have hSub : (nw - 1).toNat = k := by rw [u64_sub_toNat_noWrap (by omega), h1]; omega
    have hboN : (base + o).toNat = base.toNat + o.toNat := u64_add_toNat_noWrap (by rw [hnw] at hNW'; omega)
    have ho8N : (o + 8).toNat = o.toNat + 8 := u64_add_toNat_noWrap (by rw [h8]; rw [hnw] at hOffNW'; omega)
    have hbo8 : (base + (o + 8)).toNat = (base + o).toNat + 8 := by rw [← u64_add_assoc, u64_add_toNat_noWrap (by rw [hboN, h8]; rw [hnw] at hNW'; omega), h8]
    by_cases hi8 : i < 8
    · have hOutRec := zeroWordsLoop_writesWithin base (o + 8) (nw - 1) (by rw [hbo8, hSub, hboN]; rw [hnw] at hNW'; omega) (by omega) s1 () st' hrec
      have hAi : (base + o + UInt64.ofNat i).toNat = (base + o).toNat + i := u64_add_ofNat_toNat_noWrap (by rw [hboN]; rw [hnw] at hNW'; omega)
      rw [hOutRec _ (fun hin => by unfold inSpanNat at hin; rw [hbo8, hAi] at hin; omega), hs1]
      exact LeanSVM.CPI.mem_writeU64_zero_inside st (base + o) _ (by rw [hboN]; rw [hnw] at hNW'; omega) (by rw [hAi]; omega) (by rw [hAi]; omega)
    · have hRec := ih (o + 8) (nw - 1) s1 st' hSub (by rw [ho8N, hSub]; rw [hnw] at hOffNW'; omega) (by rw [ho8N, hSub]; rw [hnw] at hNW'; omega) hrec (i - 8) (by rw [hSub]; rw [hnw] at hi; omega)
      rwa [show base + (o + 8) + UInt64.ofNat (i - 8) = base + o + UInt64.ofNat i from UInt64.toNat_inj.mp (by
        rw [u64_add_ofNat_toNat_noWrap (by rw [hbo8, hboN]; rw [hnw] at hNW' hi; omega), u64_add_ofNat_toNat_noWrap (by rw [hboN]; rw [hnw] at hNW' hi; omega), hbo8]; omega)] at hRec

private theorem inSpan_sub_inSlotFull {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    {j : Nat} (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {off w : UInt64} {sz : Nat} (hSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = sz) (hFit : off.toNat + w.toNat ≤ sz) {x : UInt64}
    (hx : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) w x) : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd; have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hI.2.1; omega)
  have hOff := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (b := off) (by rw [hDP]; have := hI.2.1; omega)
  unfold inSpan at hx; unfold inSlotFull inSpanNat; rw [hSz]; rw [hOff, hDP] at hx; exact ⟨by omega, by omega⟩

private theorem mem_outside_dirty_of_disj {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} (hB : AgaveTxBounds c metas signers ix)
    {Dirty : Pubkey → Prop} {sPost : SvmState} (hOut : SlotsCleanOutside c metas signers ix df.percProgId sPost Dirty) :
    (∀ k a, ¬ Dirty k → c.accts k = some a → (commitTx c metas signers sPost).accts k = some a) ∧
    (∀ k p, ¬ Dirty k → (commitTx c metas signers sPost).accts k = some p → 0 < p.data.size → c.accts k = some p) :=
  commitTx_clean_accts_of_mem_outside (df := df) hB Dirty fun j hj hND hnd x hx => hOut j hj hND hnd x (by
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
    have hP40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 := by
      have : (40 : UInt64).toNat = 40 := rfl; rw [u64_add_toNat_noWrap (by have := hI.2.1; omega), this]
    unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [hP40] at hx; exact ⟨by omega, by omega⟩)

private theorem mkt_unchanged_fields_of_bytes {m1 m2 : ChainAcct} (hOwn : m2.owner = m1.owner) (hSz : m2.data.size = m1.data.size)
    (hByte : ∀ i : Nat, i < MktOff.size.toNat → ¬ (184 ≤ i ∧ i < 192) ∧ ¬ (304 ≤ i ∧ i < 312) ∧ ¬ (400 ≤ i ∧ i < 408) → byteArrayRead m2.data i = byteArrayRead m1.data i) :
    isLiveMktAcct progId m2 = isLiveMktAcct progId m1 ∧ acctMktDex m2 = acctMktDex m1 ∧ acctMktStatus m2 = acctMktStatus m1 ∧ MktFieldsSame m1 m2 := by
  have hS : MktOff.size.toNat = 464 := rfl
  have hBU64 : ∀ off, off + 8 ≤ 464 → (off + 8 ≤ 184 ∨ (192 ≤ off ∧ off + 8 ≤ 304) ∨ (312 ≤ off ∧ off + 8 ≤ 400)) → byteArrayReadU64 m2.data off = byteArrayReadU64 m1.data off :=
    fun off ho hOut => Spec.byteArrayReadU64_eq_of_bytes fun j hj => hByte (off + j) (by omega)
      ⟨by rcases hOut with h | ⟨h, _⟩ | ⟨h, _⟩ <;> omega, by rcases hOut with h | ⟨h, _⟩ | ⟨h, _⟩ <;> omega, by rcases hOut with h | ⟨h, _⟩ | ⟨h, _⟩ <;> omega⟩
  refine ⟨by have hM0 : byteArrayReadU32 m2.data 0 = byteArrayReadU32 m1.data 0 := Spec.byteArrayReadU32_eq_of_bytes fun j hj => by simpa using hByte j (by omega) ⟨by omega, by omega, by omega⟩
             simp [isLiveMktAcct, acctMagic, hOwn, hSz, hM0],
    Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => hByte (16 + j) (by omega) ⟨by omega, by omega, by omega⟩, hByte 4 (by decide) ⟨by omega, by omega, by omega⟩,
    hBU64 208 (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)), hBU64 216 (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)),
    hBU64 224 (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)), hBU64 232 (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)),
    hBU64 240 (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)), hBU64 248 (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)),
    hBU64 256 (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)), hBU64 264 (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)),
    hBU64 176 (by omega) (Or.inl (by omega)), hBU64 192 (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)), hBU64 360 (by omega) (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩

private theorem slotsClean_toSameOutside {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} (hB : AgaveTxBounds c metas signers ix)
    {Dirty : Pubkey → Prop} {sPost : SvmState} (hOut : SlotsCleanOutside c metas signers ix df.percProgId sPost Dirty) :
    SameOutside c (commitTx c metas signers sPost) Dirty :=
  have ⟨h1, h2⟩ := mem_outside_dirty_of_disj (df := df) hB hOut
  fun k hND => ⟨fun a ha => ⟨a, h1 k a hND ha, rfl, rfl⟩, fun a' ha' hp => ⟨a', h2 k a' hND ha' hp, rfl, rfl⟩⟩

private theorem dirty_preserves_pnlSolvent {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {mktKey : Pubkey} {pflKeys : List Pubkey} {sPost : SvmState}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys) (hCoh : ChainMktLegCoherent df c mktKey) (Dirty : Pubkey → Prop)
    (hSame : SameOutside c (commitTx c metas signers sPost) Dirty)
    (hDPfl : ∀ pKey p, Dirty pKey → (commitTx c metas signers sPost).accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hDLeg : ∀ pKey ∈ pflKeys, Dirty pKey → ∀ i < MAX_LEGS.toNat, LegSidesEq df c (commitTx c metas signers sPost) mktKey pKey i)
    (hDMkt : Dirty mktKey → ∀ m', (commitTx c metas signers sPost).accts mktKey = some m' → isLiveMktAcct df.percProgId m' → acctMktDex m' = df.dexKey → acctMktStatus m' = STATUS_ACTIVE →
      ∃ m, c.accts mktKey = some m ∧ isLiveMktAcct df.percProgId m ∧ acctMktDex m = df.dexKey ∧ acctMktStatus m = STATUS_ACTIVE ∧ MktFieldsSame m m')
    (hDCoh : ∀ pKey p i, Dirty pKey → (commitTx c metas signers sPost).accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → i < MAX_LEGS.toNat → acctLegActive p i ≠ 0 → acctLegMarket p i = mktKey →
      (acctLegSide p i = SIDE_FLAT ∧ acctLegRawBasis p i = 0) ∨ ((acctLegSide p i = SIDE_LONG ∨ acctLegSide p i = SIDE_SHORT) ∧ 0 < (acctLegRawBasis p i).toNat)) :
    ∃ pflKeys', ChainMktPnlSolventInv df (commitTx c metas signers sPost) mktKey pflKeys' ∧ ChainMktLegCoherent df (commitTx c metas signers sPost) mktKey :=
  ⟨pflKeys, pnlSolventInv_preserved_by_frame hInv
    (fun pk p hP hLP hDP => by by_cases hk : Dirty pk; exact hDPfl pk p hk hP hLP hDP; obtain ⟨a, hA, hS⟩ := (hSame pk hk).2 p hP (by rw [hLP.2.1]; decide); exact hInv.2.1 pk a hA ((acctSameData_livePfl hS).mp hLP) (by simp [acctPflDex, ← hS.2]; exact hDP))
    (fun pk hk i hi => by by_cases hd : Dirty pk; exact hDLeg pk hk hd i hi; exact clean_legSide_eq (hSame pk hd).1 (hSame pk hd).2 i)
    (fun m' hM' hLM' hDM' hAct' => by by_cases hd : Dirty mktKey; exact hDMkt hd m' hM' hLM' hDM' hAct'; obtain ⟨m, hM, hS⟩ := (hSame mktKey hd).2 m' hM' (by rw [hLM'.2.1]; decide); exact mkt_sameData_fields hM hS hLM' hDM' hAct'),
    fun pk p i hP hLP hDP hi hAct hMkt => by
      by_cases hd : Dirty pk; exact hDCoh pk p i hd hP hLP hDP hi hAct hMkt
      obtain ⟨a, hA, hS⟩ := (hSame pk hd).2 p hP (by rw [hLP.2.1]; decide)
      simpa [acctLegSide, acctLegRawBasis, hS.2] using hCoh pk a i hA ((acctSameData_livePfl hS).mp hLP) (by simp [acctPflDex, ← hS.2]; exact hDP) hi (by simpa [acctLegActive, hS.2] using hAct) (by simpa [acctLegMarket, hS.2] using hMkt)⟩

private theorem dirty_noLive_preserves_pnlSolvent {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {mktKey : Pubkey} {pflKeys : List Pubkey} {sPost : SvmState}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys) (hCoh : ChainMktLegCoherent df c mktKey) (Dirty : Pubkey → Prop)
    (hSame : SameOutside c (commitTx c metas signers sPost) Dirty) (hPre : ∀ k a, Dirty k → c.accts k = some a → ¬ isLivePflAcct df.percProgId a)
    (hPost : ∀ k a', Dirty k → (commitTx c metas signers sPost).accts k = some a' → ¬ isLivePflAcct df.percProgId a' ∧ (k = mktKey → isLiveMktAcct df.percProgId a' → acctMktDex a' = df.dexKey → acctMktStatus a' ≠ STATUS_ACTIVE)) :
    ∃ pflKeys', ChainMktPnlSolventInv df (commitTx c metas signers sPost) mktKey pflKeys' ∧ ChainMktLegCoherent df (commitTx c metas signers sPost) mktKey :=
  dirty_preserves_pnlSolvent hInv hCoh Dirty hSame (fun _ p hk hP hLP _ => absurd hLP (hPost _ p hk hP).1)
    (fun _ _ hd _ _ => dirty_nonLive_legSide_eq (fun a ha => hPre _ a hd ha) (fun a' hA' => (hPost _ a' hd hA').1) _)
    (fun hd m' hM' hLM' hDM' hAct' => absurd hAct' ((hPost mktKey m' hd hM').2 rfl hLM' hDM')) (fun _ p _ hd hP hLP _ _ _ _ => absurd hLP (hPost _ p hd hP).1)

private theorem dirty_onePfl_preserves_pnlSolvent {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {mktKey k1 : Pubkey} {pflKeys : List Pubkey} {sPost : SvmState} {fPre fPost : ChainAcct}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys) (hCoh : ChainMktLegCoherent df c mktKey) (hB : AgaveTxBounds c metas signers ix) (Dirty : Pubkey → Prop)
    (hClean : SlotsCleanOutside c metas signers ix df.percProgId sPost Dirty) (hk1D : Dirty k1) (hfPre : c.accts k1 = some fPre) (hfPost : (commitTx c metas signers sPost).accts k1 = some fPost)
    (hfLive : isLivePflAcct df.percProgId fPre) (hOwn' : fPost.owner = fPre.owner) (hSz' : fPost.data.size = fPre.data.size) (hMagic' : acctMagic fPost = acctMagic fPre) (hDex' : acctPflDex fPost = acctPflDex fPre)
    (hDPre : ∀ k a, Dirty k → k ≠ k1 → c.accts k = some a → ¬ isLivePflAcct df.percProgId a)
    (hDPost : ∀ k a', Dirty k → k ≠ k1 → (commitTx c metas signers sPost).accts k = some a' → (isLiveMktAcct df.percProgId a' → acctMktDex a' = df.dexKey → acctMktStatus a' ≠ STATUS_ACTIVE) ∧ ¬ isLivePflAcct df.percProgId a')
    (hLegs : ∀ idx < MAX_LEGS.toNat, (acctLegActive fPost idx = acctLegActive fPre idx ∧ acctLegSide fPost idx = acctLegSide fPre idx ∧ acctLegMarket fPost idx = acctLegMarket fPre idx ∧
      acctLegRawBasis fPost idx = acctLegRawBasis fPre idx ∧ acctLegEntryK fPost idx = acctLegEntryK fPre idx) ∨ (acctLegSide fPre idx = SIDE_FLAT ∧ acctLegActive fPost idx = 0)) :
    ∃ pflKeys', ChainMktPnlSolventInv df (commitTx c metas signers sPost) mktKey pflKeys' ∧ ChainMktLegCoherent df (commitTx c metas signers sPost) mktKey := by
  have hBool : isLiveDexPflBool df fPost = isLiveDexPflBool df fPre := by unfold isLiveDexPflBool; rw [hOwn', hSz', hfLive.2.1, hMagic', hDex']
  refine dirty_preserves_pnlSolvent hInv hCoh Dirty (slotsClean_toSameOutside hB hClean)
    (fun pKey p hk hP hLP hDP => if h1 : pKey = k1 then by subst h1; rw [hfPost] at hP; cases hP; exact hInv.2.1 pKey fPre hfPre hfLive (by rw [← hDex']; exact hDP) else absurd hLP (hDPost pKey p hk h1 hP).2)
    (fun pKey _ hd i hi => if h1 : pKey = k1 then by
        subst h1; rcases hLegs i hi with ⟨hA, hS, hM, hR, hE⟩ | ⟨hSF, hA0⟩
        · simp [LegSidesEq, legSideRawBasis, legSideEntryK, hfPre, hfPost, hBool, hA, hS, hM, hR, hE]
        · have hF1 : ∀ sd, sd = SIDE_LONG ∨ sd = SIDE_SHORT → (acctLegSide fPre i == sd) = false := fun sd hsd => by rw [hSF]; rcases hsd with rfl | rfl <;> decide
          simp [LegSidesEq, legSideRawBasis, legSideEntryK, hfPre, hfPost, hA0, hF1 SIDE_LONG (Or.inl rfl), hF1 SIDE_SHORT (Or.inr rfl)]
      else dirty_nonLive_legSide_eq (fun a ha => hDPre pKey a hd h1 ha) (fun a' ha' => (hDPost pKey a' hd h1 ha').2) i)
    (fun hd m' hM' hLM' hDM' hAct' => if h1 : mktKey = k1 then by subst h1; rw [hfPost] at hM'; cases hM'; exact absurd (by have := hLM'.2.1; rw [hSz', hfLive.2.1] at this; exact this) (by decide) else absurd hAct' ((hDPost mktKey m' hd h1 hM').1 hLM' hDM'))
    (fun pKey p i hd hP hLP hDP hi hAct hMkt => if h1 : pKey = k1 then by
        subst h1; rw [hfPost] at hP; cases hP; rcases hLegs i hi with ⟨hA, hS, hM, hR, _⟩ | ⟨_, hA0⟩
        · simpa [hS, hR] using hCoh pKey fPre i hfPre hfLive (by rw [← hDex']; exact hDP) hi (by rwa [← hA]) (by rwa [← hM])
        · exact absurd hA0 hAct
      else absurd hLP (hDPost pKey p hd h1 hP).2)

private theorem dirty_oneMkt_preserves_pnlSolvent {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {mktKey k1 : Pubkey} {pflKeys : List Pubkey} {sPost : SvmState} {mPre mPost : ChainAcct}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys) (hCoh : ChainMktLegCoherent df c mktKey) (hB : AgaveTxBounds c metas signers ix) (Dirty : Pubkey → Prop)
    (hClean : SlotsCleanOutside c metas signers ix df.percProgId sPost Dirty) (hk1D : Dirty k1) (hmPre : c.accts k1 = some mPre) (hmPost : (commitTx c metas signers sPost).accts k1 = some mPost)
    (hmLive : isLiveMktAcct df.percProgId mPre) (hOwn' : mPost.owner = mPre.owner) (hSz' : mPost.data.size = mPre.data.size)
    (hByte : ∀ i < MktOff.size.toNat, ¬ (184 ≤ i ∧ i < 192) ∧ ¬ (304 ≤ i ∧ i < 312) ∧ ¬ (400 ≤ i ∧ i < 408) → byteArrayRead mPost.data i = byteArrayRead mPre.data i)
    (hDPre : ∀ k a, Dirty k → k ≠ k1 → c.accts k = some a → ¬ isLivePflAcct df.percProgId a)
    (hDPost : ∀ k a', Dirty k → k ≠ k1 → (commitTx c metas signers sPost).accts k = some a' → ¬ isLiveMktAcct df.percProgId a' ∧ ¬ isLivePflAcct df.percProgId a') :
    ∃ pflKeys', ChainMktPnlSolventInv df (commitTx c metas signers sPost) mktKey pflKeys' ∧ ChainMktLegCoherent df (commitTx c metas signers sPost) mktKey := by
  have hFields := mkt_unchanged_fields_of_bytes (progId := df.percProgId) hOwn' hSz' hByte
  have hNotPfl1 : ¬ isLivePflAcct df.percProgId mPre ∧ ¬ isLivePflAcct df.percProgId mPost :=
    ⟨fun h => by have := h.2.1; rw [hmLive.2.1] at this; exact absurd this (by decide), fun h => by have := h.2.1; rw [hSz', hmLive.2.1] at this; exact absurd this (by decide)⟩
  refine dirty_preserves_pnlSolvent hInv hCoh Dirty (slotsClean_toSameOutside hB hClean)
    (fun pKey p hk hP hLP _ => if h1 : pKey = k1 then absurd (by subst h1; rw [hmPost] at hP; cases hP; exact hLP) hNotPfl1.2 else absurd hLP (hDPost pKey p hk h1 hP).2)
    (fun pKey _ hd _ _ => if h1 : pKey = k1 then by subst h1; exact dirty_nonLive_legSide_eq (fun a ha => by rw [hmPre] at ha; cases ha; exact hNotPfl1.1) (fun a' ha' => by rw [hmPost] at ha'; cases ha'; exact hNotPfl1.2) _
      else dirty_nonLive_legSide_eq (fun a ha => hDPre pKey a hd h1 ha) (fun a' ha' => (hDPost pKey a' hd h1 ha').2) _)
    (fun hd m' hM' hLM' hDM' hAct' => if h1 : mktKey = k1 then by subst h1; rw [hmPost] at hM'; cases hM'; obtain ⟨hL, hDx, hSt, hF⟩ := hFields; exact ⟨mPre, hmPre, hL ▸ hLM', hDx ▸ hDM', hSt ▸ hAct', hF⟩
      else absurd hLM' (hDPost mktKey m' hd h1 hM').1)
    (fun pKey p _ hd hP hLP _ _ _ _ => if h1 : pKey = k1 then absurd (by subst h1; rw [hmPost] at hP; cases hP; exact hLP) hNotPfl1.2 else absurd hLP (hDPost pKey p hd h1 hP).2)

private theorem ptr_add {b : UInt64} (c : UInt64) (n : Nat) (h : b.toNat + n < 2 ^ 64) (hc : c.toNat = n := by decide) : (b + c).toNat = b.toNat + n := by rw [u64_add_toNat_noWrap (by omega), hc]
private theorem serializeTxWithCpi_readU8 (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) (p : Ptr) :
    (serializeTxWithCpi c metas signers ix progId hCpi).readU8 p = (serializeTx c metas signers ix progId).readU8 p := by simp [SvmState.readU8, serializeTxWithCpi_mem]
private theorem serializeTxWithCpi_readU64 (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) (p : Ptr) :
    (serializeTxWithCpi c metas signers ix progId hCpi).readU64 p = (serializeTx c metas signers ix progId).readU64 p := by simp [SvmState.readU64, SvmState.readU32, serializeTxWithCpi_mem]
private theorem serializeTxWithCpi_readPubkey (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) (p : Ptr) :
    readPubkey (serializeTxWithCpi c metas signers ix progId hCpi) p = readPubkey (serializeTx c metas signers ix progId) p := by simp [readPubkey, SvmState.readU64, SvmState.readU32, serializeTxWithCpi_mem]
private theorem ofNat_lt8 {j : Nat} (hj : j < 8) : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
private theorem readU64_eq_of_mem_agree {s1 s2 : SvmState} {p : UInt64} (hp : p.toNat + 8 ≤ 2 ^ 64) (h : ∀ x : UInt64, inSpanNat p 8 x → s1.mem x = s2.mem x) : s1.readU64 p = s2.readU64 p :=
  readU64_eq_of_memEqRange hp fun x hx => h x ⟨hx.1, hx.2⟩
private theorem readU32_eq_of_mem_agree {s1 s2 : SvmState} {p : UInt64} (hp : p.toNat + 4 ≤ 2 ^ 64) (h : ∀ x : UInt64, inSpanNat p 4 x → s1.mem x = s2.mem x) : s1.readU32 p = s2.readU32 p :=
  readU32_eq_of_memEqRange hp fun x hx => h x ⟨hx.1, hx.2⟩
private theorem readPubkey_eq_of_mem_agree {s1 s2 : SvmState} {p : UInt64} (hp : p.toNat + 32 ≤ 2 ^ 64) (h : ∀ x : UInt64, inSpanNat p 32 x → s1.mem x = s2.mem x) : readPubkey s1 p = readPubkey s2 p :=
  readPubkey_eq_of_memEqRange hp fun x hx => h x ⟨hx.1, hx.2⟩
private theorem lamports_inSlotFull {p : Ptr} {sz : Nat} {x : UInt64} (hNW : p.toNat + 88 + sz + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64) (hx : inSpan (p + 72) 8 x) : inSlotFull p sz x := by
  have h72 := ptr_add (b := p) 72 72 (by omega); unfold inSpan at hx; rw [h72] at hx; have : (8 : UInt64).toNat = 8 := rfl; unfold inSlotFull inSpanNat; omega

private theorem dataSize_eq_of_slot_readU64 {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) {sz : UInt64}
    (hLen : (serializeTxWithCpi c metas signers ix progId hCpi).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = sz) : (c.acctOrEmpty (metas[j]'hj).key).data.size = sz.toNat := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd; rw [serializeTxWithCpi_readU64, hI.2.2.2.2.2.2.1] at hLen
  have hLt := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hB.2.1 (metas[j]'hj) (List.getElem_mem hj)); have hMod := congrArg UInt64.toNat hLen; rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at hMod

private theorem liveKind_of_slot_check {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {exactLen : UInt64} {magic : UInt32} (hLenGe4 : 4 ≤ exactLen.toNat) (hOwn : accOwner (serializeTxWithCpi c metas signers ix progId hCpi) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = progId)
    (hLen : (serializeTxWithCpi c metas signers ix progId hCpi).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = exactLen)
    (hMag : (serializeTxWithCpi c metas signers ix progId hCpi).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 0) = magic) :
    ∃ a, c.accts (metas[j]'hj).key = some a ∧ a.owner = progId ∧ a.data.size = exactLen.toNat ∧ acctMagic a = magic := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd; have hSz := dataSize_eq_of_slot_readU64 hB hj hnd hLen
  cases hSome : c.accts (metas[j]'hj).key with
  | none => exfalso; have hZ : (c.acctOrEmpty (metas[j]'hj).key).data.size = 0 := by { unfold Chain.acctOrEmpty; rw [hSome]; rfl }; omega
  | some a =>
    have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hSome]
    have hSzA : a.data.size = exactLen.toNat := by rw [← hOr]; exact hSz
    have hR := serializeTx_slot_readU32 c metas signers ix progId hB hj hnd (off := 0) (by rw [hOr, hSzA]; omega)
    rw [hOr, show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at hR; simp only [SvmState.readU32, serializeTxWithCpi_mem] at hMag; rw [u64_add_0] at hMag
    exact ⟨a, rfl, by unfold accOwner at hOwn; rw [serializeTxWithCpi_readPubkey, hI.2.2.2.2.1, hOr] at hOwn; exact hOwn, hSzA, hR.symm.trans hMag⟩

private theorem slots_data_disjoint {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix) {i j : Nat}
    (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j) (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) {lenI lenJ : UInt64} (hSzI : (c.acctOrEmpty (metas[i]'hi).key).data.size = lenI.toNat) (hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = lenJ.toNat) :
    spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) lenI (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) lenJ :=
  txSlot_disj_data_any progId hB hi hj hne hndi hndj (li := lenI) (lj := lenJ) (Nat.le_of_eq hSzI.symm) (Nat.le_of_eq hSzJ.symm)

private theorem slot_hdr_self_disj {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix) {j : Nat}
    (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) {x : UInt64} (hx : inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) x) :
    ACC_MEM_LO.toNat ≤ x.toNat ∧ ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset) 8 x ∧
    ∀ (off w : UInt64), off.toNat ≤ 10240 → ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) w x := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd; have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h40 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 40 40 (by have := hI.2.1; omega)
  have h72 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) ABI.accLamportsOffset 72 (by have := hI.2.1; omega)
  have h80 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 80 80 (by have := hI.2.1; omega)
  have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hI.2.1; omega)
  have : (32 : UInt64).toNat = 32 := rfl; have : (8 : UInt64).toNat = 8 := rfl
  refine ⟨by rcases hx with h | h <;> unfold inSpanNat at h <;> (first | rw [h40] at h | rw [h80] at h) <;> have := hI.1 <;> omega,
    fun hin => by unfold inSpan at hin; rw [h72] at hin; rcases hx with h | h <;> unfold inSpanNat at h <;> (first | rw [h40] at h | rw [h80] at h) <;> omega,
    fun off w hoff hin => by have hOff := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (b := off) (by rw [hDP]; have := hI.2.1; omega)
                             unfold inSpan at hin; rw [hOff, hDP] at hin; rcases hx with h | h <;> unfold inSpanNat at h <;> (first | rw [h40] at h | rw [h80] at h) <;> omega⟩

private theorem slot_ne_full_disj {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix) {j q : Nat}
    (hj : j < metas.length) (hq : q < metas.length) (hne : j ≠ q) (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hndq : ((txAccSpecs c metas signers)[q]'(by rw [txAccSpecs_length]; exact hq)).isDup = false) {x : UInt64}
    (hx : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x) :
    ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) q) (c.acctOrEmpty (metas[q]'hq).key).data.size x ∧ ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) q + ABI.accLamportsOffset) 8 x ∧
    ∀ (off w : UInt64), off.toNat + w.toNat ≤ (c.acctOrEmpty (metas[q]'hq).key).data.size → ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) q) + off) w x :=
  have hIq := serializeTx_slot_info c metas signers ix progId hB hq hndq
  have hNotQ : ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) q) (c.acctOrEmpty (metas[q]'hq).key).data.size x := fun hqF => inSlotFull_disjoint_of_ne c metas signers ix progId hB hj hq hne hndj hndq hqF hx
  ⟨hNotQ, fun hl => hNotQ (lamports_inSlotFull hIq.2.1 hl), fun _ _ hFit hin => hNotQ (inSpan_sub_inSlotFull (progId := progId) hB hq hndq rfl hFit hin)⟩

private theorem slot_clean_of_out {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {sPost : SvmState} {W : UInt64 → Prop}
    (hB : AgaveTxBounds c metas signers ix) {Dirty : Pubkey → Prop}
    (hOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x → sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    (hSubW : ∀ x, W x → ∃ (d : Nat) (hd : d < metas.length), Dirty (metas[d]'hd).key ∧ ((txAccSpecs c metas signers)[d]'(by rw [txAccSpecs_length]; exact hd)).isDup = false ∧
      inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) d) (c.acctOrEmpty (metas[d]'hd).key).data.size x) :
    SlotsCleanOutside c metas signers ix progId sPost Dirty := fun j hj hND hndj x hx =>
  hOut x (Nat.le_trans (serializeTx_slot_info c metas signers ix progId hB hj hndj).1 hx.1) fun hw => by
    obtain ⟨d, hd, hD, hndd, hdF⟩ := hSubW x hw; exact inSlotFull_disjoint_of_ne c metas signers ix progId hB hj hd (fun h => hND (h ▸ hD)) hndj hndd hdF hx

private theorem slot_hdr_not_in_slot (progId : Pubkey) {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} (hB : AgaveTxBounds c metas signers ix)
    {a b : Nat} (ha : a < metas.length) (hnda : ((txAccSpecs c metas signers)[a]'(by rw [txAccSpecs_length]; exact ha)).isDup = false)
    (hb : b < metas.length) (hndb : ((txAccSpecs c metas signers)[b]'(by rw [txAccSpecs_length]; exact hb)).isDup = false) {off w : UInt64} {sz : Nat}
    (hoff : off.toNat ≤ 10240) (hSz : (c.acctOrEmpty (metas[b]'hb).key).data.size = sz) (hFit : off.toNat + w.toNat ≤ sz)
    {x : UInt64} (hx : inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) a) x) : ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) b) + off) w x :=
  if hab : a = b then by subst hab; exact (slot_hdr_self_disj (progId := progId) hB ha hnda hx).2.2 off w hoff
  else (slot_ne_full_disj (progId := progId) hB ha hb hab hnda hndb (inSlotHeaderOrData_sub_inSlotFull (serializeTx_slot_info c metas signers ix progId hB ha hnda).2.1 (inSlotOwnerDataLen_sub_inSlotHeaderOrData hx))).2.2 off w (by rw [hSz]; exact hFit)

private theorem slot_read_of_outside {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {sPost : SvmState} {W : UInt64 → Prop}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length) (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) {k : Pubkey}
    (hkj : (metas[j]'hj).key = k) (hWrt : metaIsWritable metas k = true) {aPre : ChainAcct} (hPre : c.accts k = some aPre)
    (hOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x → sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    (hNotHdr : ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) x → ¬ W x) : SlotPostRead c metas signers sPost j hj aPre W := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hndj; have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hI.2.1; omega)
  have hHdr : ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) x → sPost.mem x = (serializeTx c metas signers ix progId).mem x :=
    fun x hx => hOut x (slot_hdr_self_disj (progId := progId) hB hj hndj hx).1 (hNotHdr x hx)
  obtain ⟨aPost, hPost, hOwn', hSz', _, hByte', _, hU32', hU64', _⟩ := commitTx_writable_slot_read c metas signers ix progId sPost k aPre hB hPre j hj hkj hndj hWrt (fun x hx => hHdr x (Or.inl hx)) (fun x hx => hHdr x (Or.inr hx))
  refine ⟨aPost, hkj ▸ hPost, hOwn', hSz', fun i hi hNW => ?_, hByte', hU32', hU64'⟩
  have hOr : c.acctOrEmpty (metas[j]'hj).key = aPre := by unfold Chain.acctOrEmpty; rw [hkj, hPre]
  have hAi := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (k := i) (by have := hI.2.1; rw [hDP, hOr] at *; omega)
  rw [hByte' i hi, hOut _ (by rw [hAi, hDP]; have := hI.1; omega) hNW]; have hPreB := serializeTx_slot_readU8 c metas signers ix progId hB hj hndj i (by rw [hOr]; exact hi); rwa [hOr] at hPreB

private theorem pfl_legSlot_eq_of_lt64 {fPost fPre : ChainAcct} {i : Nat} (h : ∀ o < 64, byteArrayRead fPost.data (legOffNat i + o) = byteArrayRead fPre.data (legOffNat i + o)) :
    acctLegActive fPost i = acctLegActive fPre i ∧ acctLegSide fPost i = acctLegSide fPre i ∧ acctLegMarket fPost i = acctLegMarket fPre i ∧
    acctLegRawBasis fPost i = acctLegRawBasis fPre i ∧ acctLegEntryK fPost i = acctLegEntryK fPre i := by
  unfold acctLegActive acctLegSide acctLegMarket acctLegRawBasis acctLegEntryK
  rw [show LegOff.active.toNat = 0 from rfl, show LegOff.side.toNat = 1 from rfl, show LegOff.market.toNat = 16 from rfl, show LegOff.rawBasis.toNat = 48 from rfl, show LegOff.entryK.toNat = 56 from rfl]
  exact ⟨h 0 (by omega), h 1 (by omega), Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => by rw [Nat.add_assoc]; exact h (16 + j) (by omega),
    Spec.byteArrayReadU64_eq_of_bytes fun j hj => by rw [Nat.add_assoc]; exact h (48 + j) (by omega), Spec.byteArrayReadU64_eq_of_bytes fun j hj => by rw [Nat.add_assoc]; exact h (56 + j) (by omega)⟩

private theorem writesWithin_if_jp {R : UInt64 → Prop} {c : Prop} [Decidable c] {m : SolanaM Unit} {jp : Unit → SolanaM Unit}
    (hm : WritesWithin R m) (hjp : WritesWithin R (jp ())) : WritesWithin R (if c then (do let r ← m; jp r) else jp ()) :=
  WritesWithin.ite c (fun _ => WritesWithin.bind hm fun _ => hjp) (fun _ => hjp)

private theorem slot_hdrOrData_disj_lam {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix) {j q : Nat}
    (hj : j < metas.length) (hq : q < metas.length) (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hndq : ((txAccSpecs c metas signers)[q]'(by rw [txAccSpecs_length]; exact hq)).isDup = false) {x : UInt64}
    (hx : inSlotHeaderOrData (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x) : ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) q + ABI.accLamportsOffset) 8 x := by
  have hIj := serializeTx_slot_info c metas signers ix progId hB hj hndj
  by_cases hjq : j = q
  · subst hjq; rcases hx with hx1 | hx2 | hx3
    · exact (slot_hdr_self_disj (progId := progId) hB hj hndj (Or.inl hx1)).2.1
    · exact (slot_hdr_self_disj (progId := progId) hB hj hndj (Or.inr hx2)).2.1
    · intro hin; have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega)
      have h72 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) ABI.accLamportsOffset 72 (by have := hIj.2.1; omega)
      unfold inSpanNat at hx3; unfold inSpan at hin; rw [hPD] at hx3; rw [h72] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega
  · exact (slot_ne_full_disj (progId := progId) hB hj hq hjq hndj hndq (inSlotHeaderOrData_sub_inSlotFull hIj.2.1 hx)).2.1

private theorem dirty1_data_slot_frame {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix) {i : Nat}
    (hi : i < metas.length) (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false) (hWrt : metaIsWritable metas (metas[i]'hi).key = true) {aPre : ChainAcct}
    (hPre : c.accts (metas[i]'hi).key = some aPre) {off w : UInt64} (hoff : off.toNat ≤ 10240) (hFit : off.toNat + w.toNat ≤ aPre.data.size)
    (hOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) + off) w x → sPost.mem x = (serializeTx c metas signers ix progId).mem x) :
    SlotsCleanOutside c metas signers ix progId sPost (· = (metas[i]'hi).key) ∧ SlotPostRead c metas signers sPost i hi aPre (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) + off) w) :=
  ⟨slot_clean_of_out hB hOut fun _ hx => ⟨i, hi, rfl, hndi, inSpan_sub_inSlotFull (progId := progId) hB hi hndi (by unfold Chain.acctOrEmpty; rw [hPre]) hFit hx⟩,
   slot_read_of_outside hB hi hndi rfl hWrt hPre hOut fun x hx => (slot_hdr_self_disj (progId := progId) hB hi hndi hx).2.2 off w hoff⟩

private theorem dirty2_data_slot_frame {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix) {i0 i1 : Nat}
    (hi0 : i0 < metas.length) (hi1 : i1 < metas.length) (_hne : i0 ≠ i1) (hnd0 : ((txAccSpecs c metas signers)[i0]'(by rw [txAccSpecs_length]; exact hi0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[i1]'(by rw [txAccSpecs_length]; exact hi1)).isDup = false) (hW0 : metaIsWritable metas (metas[i0]'hi0).key = true) (hW1 : metaIsWritable metas (metas[i1]'hi1).key = true)
    {a0Pre a1Pre : ChainAcct} (h0Pre : c.accts (metas[i0]'hi0).key = some a0Pre) (h1Pre : c.accts (metas[i1]'hi1).key = some a1Pre) {off0 w0 off1 w1 : UInt64}
    (hoff0 : off0.toNat ≤ 10240) (hFit0 : off0.toNat + w0.toNat ≤ a0Pre.data.size) (hoff1 : off1.toNat ≤ 10240) (hFit1 : off1.toNat + w1.toNat ≤ a1Pre.data.size)
    (hOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i0) + off0) w0 x ∨ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i1) + off1) w1 x) → sPost.mem x = (serializeTx c metas signers ix progId).mem x) :
    SlotsCleanOutside c metas signers ix progId sPost (fun k => k = (metas[i0]'hi0).key ∨ k = (metas[i1]'hi1).key) ∧
    SlotPostRead c metas signers sPost i0 hi0 a0Pre (fun x => inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i0) + off0) w0 x ∨ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i1) + off1) w1 x) ∧
    SlotPostRead c metas signers sPost i1 hi1 a1Pre (fun x => inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i0) + off0) w0 x ∨ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i1) + off1) w1 x) :=
  have hOr0 : (c.acctOrEmpty (metas[i0]'hi0).key).data.size = a0Pre.data.size := by unfold Chain.acctOrEmpty; rw [h0Pre]
  have hOr1 : (c.acctOrEmpty (metas[i1]'hi1).key).data.size = a1Pre.data.size := by unfold Chain.acctOrEmpty; rw [h1Pre]
  ⟨slot_clean_of_out hB hOut fun _ hw => hw.elim (fun h => ⟨i0, hi0, Or.inl rfl, hnd0, inSpan_sub_inSlotFull (progId := progId) hB hi0 hnd0 hOr0 hFit0 h⟩) (fun h => ⟨i1, hi1, Or.inr rfl, hnd1, inSpan_sub_inSlotFull (progId := progId) hB hi1 hnd1 hOr1 hFit1 h⟩),
   slot_read_of_outside hB hi0 hnd0 rfl hW0 h0Pre hOut fun _ hx hw => hw.elim (slot_hdr_not_in_slot progId hB hi0 hnd0 hi0 hnd0 hoff0 hOr0 hFit0 hx) (slot_hdr_not_in_slot progId hB hi0 hnd0 hi1 hnd1 hoff1 hOr1 hFit1 hx),
   slot_read_of_outside hB hi1 hnd1 rfl hW1 h1Pre hOut fun _ hx hw => hw.elim (slot_hdr_not_in_slot progId hB hi1 hnd1 hi0 hnd0 hoff0 hOr0 hFit0 hx) (slot_hdr_not_in_slot progId hB hi1 hnd1 hi1 hnd1 hoff1 hOr1 hFit1 hx)⟩

private theorem not_livePfl_of_sz {progId : Pubkey} {a : ChainAcct} (h : a.data.size ≠ PflOff.size.toNat) : ¬ isLivePflAcct progId a := fun hp => h hp.2.1
private theorem not_liveMkt_of_sz {progId : Pubkey} {a : ChainAcct} (h : a.data.size ≠ MktOff.size.toNat) : ¬ isLiveMktAcct progId a := fun hm => h hm.2.1
private theorem not_live_of_sz {progId : Pubkey} {a : ChainAcct} (hp : a.data.size ≠ 976) (hm : a.data.size ≠ 464) : ¬ isLivePflAcct progId a ∧ ¬ isLiveMktAcct progId a :=
  ⟨not_livePfl_of_sz hp, not_liveMkt_of_sz hm⟩

private theorem legPtrAt_add_eq {fData : Ptr} (hfV : PflPtrValid fData) {i : Nat} (hi : i < 8) {off : Nat} (ho : off < 104) :
    Program.legPtrAt fData (UInt64.ofNat i) + UInt64.ofNat off = fData + UInt64.ofNat (legOffNat i + off) := UInt64.toNat_inj.mp <| by
  have hSz : PflOff.size.toNat = 976 := rfl; have hLS : PflOff.legStride.toNat = 104 := rfl; have hHS : PflOff.headerSize.toNat = 144 := rfl
  have hL : legOffNat i = 144 + i * 104 := rfl; have hiU := ofNat_lt8 hi; have hLp := legPtrAt_toNat hfV hiU
  have h1 := u64_add_ofNat_toNat_noWrap (a := Program.legPtrAt fData (UInt64.ofNat i)) (k := off) (by rw [hLp, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; have := hfV.2; omega)
  have h2 := u64_add_ofNat_toNat_noWrap (a := fData) (k := legOffNat i + off) (by rw [hL]; have := hfV.2; have : i * 104 ≤ 7 * 104 := Nat.mul_le_mul_right 104 (by omega); omega)
  rw [h1, h2, hLp, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hL]; omega

private def StatePres (R : UInt64 → Prop) (m : SolanaM Unit) : Prop :=
  ∀ s s', m s = .ok () s' → s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧ memEqOutside s'.mem s.mem R
private theorem statePres_weaken {R1 R2 : UInt64 → Prop} {m : SolanaM Unit} (hSub : ∀ x, R1 x → R2 x) (h : StatePres R1 m) : StatePres R2 m :=
  fun s s' hm => let r := h s s' hm; ⟨r.1, r.2.1, memEqOutside_weaken r.2.2 hSub⟩
private theorem statePres_bind {R : UInt64 → Prop} {m1 m2 : SolanaM Unit} (h1 : StatePres R m1) (h2 : StatePres R m2) : StatePres R (m1 >>= fun _ => m2) :=
  fun s s' hm => by rcases (bind_ok_iff ..).mp hm with ⟨⟨⟩, s1, hA, hB⟩; exact ⟨(h2 s1 s' hB).1.trans (h1 s s1 hA).1, (h2 s1 s' hB).2.1.trans (h1 s s1 hA).2.1, memEqOutside_trans (h2 s1 s' hB).2.2 (h1 s s1 hA).2.2⟩
private theorem statePres_storeU8 (p o : UInt64) (v : UInt8) : StatePres (inSpan (p + o) 1) (storeU8 p o v) := fun _ _ h => by
  rw [storeU8_ok_iff] at h; subst h; exact ⟨rfl, rfl, fun x hx => mem_writeU8_outside _ _ x _ hx⟩
private theorem statePres_storeU16 (p o : UInt64) (v : UInt16) (hNW : (p + o).toNat + 2 ≤ 2 ^ 64) : StatePres (inSpan (p + o) 2) (storeU16 p o v) := fun _ _ h => by
  rw [storeU16_ok_iff] at h; subst h; exact ⟨rfl, rfl, fun x hx => mem_writeU16_outside _ _ x _ hNW hx⟩
private theorem statePres_storeU32 (p o : UInt64) (v : UInt32) (hNW : (p + o).toNat + 4 ≤ 2 ^ 64) : StatePres (inSpan (p + o) 4) (storeU32 p o v) := fun _ _ h => by
  rw [storeU32_ok_iff] at h; subst h; exact ⟨rfl, rfl, fun x hx => mem_writeU32_outside _ _ x _ hNW hx⟩
private theorem statePres_storeU64 (p o v : UInt64) (hNW : (p + o).toNat + 8 ≤ 2 ^ 64) : StatePres (inSpan (p + o) 8) (storeU64 p o v) := fun _ _ h => by
  rw [storeU64_ok_iff] at h; subst h; exact ⟨rfl, rfl, fun x hx => mem_writeU64_outside_span _ _ x _ hNW hx⟩
private theorem statePres_writeMeta (p : Ptr) (a : AccountView) (w sg : UInt8) (hNW : p.toNat + 16 ≤ 2 ^ 64) : StatePres (inSpanNat p 10) (CPI.writeMeta p a w sg) := fun s s' h => by
  have r := writeMeta_ok_spec p a w sg s s' hNW h; exact ⟨r.1, r.2.1, r.2.2.2.2.2.2.2⟩
private theorem statePres_writeInfo (p : Ptr) (a : AccountView) (hNW : p.toNat + 56 ≤ 2 ^ 64) : StatePres (inSpanNat p 51) (CPI.writeAccountInfo p a) := fun s s' h => by
  have r := writeAccountInfo_ok_spec p a s s' hNW h; exact ⟨r.1, r.2.1, r.2.2.2.2.2.2.2.2.2.2.2⟩
private theorem statePres_writeIx (p pk mp nm dp dl : UInt64) (hNW : p.toNat + 40 ≤ 2 ^ 64) : StatePres (inSpanNat p 40) (CPI.writeInstruction p pk mp nm dp dl) := fun s s' h => by
  have r := writeInstruction_ok_spec p pk mp nm dp dl s s' hNW h; exact ⟨r.1, r.2.1, r.2.2.2.2.2.2.2.2.2⟩
private theorem statePres_pubkeyCopy (dst src : Ptr) (hNW : dst.toNat + 32 ≤ 2 ^ 64) : StatePres (inSpanNat dst 32) (LeanSVM.pubkeyCopy dst src) := fun s s' h => by
  let P := fun {α : Type} (m : SolanaM α) => ∀ s a s', m s = .ok a s' → s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler
  have hB : ∀ {α β} {m : SolanaM α} {f : α → SolanaM β}, P m → (∀ a, P (f a)) → P (m >>= f) := fun hm hf s b s' hm' => by
    rcases (bind_ok_iff ..).mp hm' with ⟨a, s1, h1, h2⟩; exact ⟨(hf a s1 b s' h2).1.trans (hm s a s1 h1).1, (hf a s1 b s' h2).2.trans (hm s a s1 h1).2⟩
  have hL : ∀ p, P (rawLoadU64 p) := fun p s v s' hv => by rw [rawLoadU64_ok_iff] at hv; rw [hv.2]; exact ⟨rfl, rfl⟩
  have hR : ∀ p v, P (rawStoreU64 p v) := fun p v s _ s' hs => by rw [rawStoreU64_ok_iff] at hs; subst hs; exact ⟨rfl, rfl⟩
  have hSp : P (LeanSVM.pubkeyCopy dst src) := by
    unfold LeanSVM.pubkeyCopy; exact hB (hL _) fun _ => hB (hR _ _) fun _ => hB (hL _) fun _ => hB (hR _ _) fun _ => hB (hL _) fun _ => hB (hR _ _) fun _ => hB (hL _) fun _ => hR _ _
  exact ⟨(hSp s () s' h).1, (hSp s () s' h).2, WritesWithin.pubkeyCopy dst src hNW s () s' h⟩

private theorem decodeInfo_of_tail {R : UInt64 → Prop} {tail : SolanaM Unit} {s0 sI0 sI1 sPrep : SvmState} {ptr : Ptr} {acc : AccountView}
    (hNW : ptr.toNat + 56 ≤ 2 ^ 64) (hAccLo : ACC_MEM_LO.toNat ≤ acc.toNat) (hAccNW : acc.toNat + 88 < 2 ^ 64)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sI0.mem x = s0.mem x) (hW : CPI.writeAccountInfo ptr acc sI0 = .ok () sI1)
    (hTailW : StatePres R tail) (hTail : tail sI1 = .ok () sPrep) (hDisj : ∀ x, inSpanNat ptr 51 x → ¬ R x) :
    ({ infoPtr := ptr, keyPtr := memReadU64 sPrep.mem ptr, lamportsPtr := memReadU64 sPrep.mem (ptr + 8), dataLen := memReadU64 sPrep.mem (ptr + 16),
       dataPtr := memReadU64 sPrep.mem (ptr + 24), ownerPtr := memReadU64 sPrep.mem (ptr + 32), isSigner := sPrep.mem (ptr + 48) != 0, isWritable := sPrep.mem (ptr + 49) != 0 } : CpiAccountInfo) =
    { infoPtr := ptr, keyPtr := AccountView.keyPtr acc, lamportsPtr := acc + ABI.accLamportsOffset, dataLen := s0.readU64 (acc + ABI.accDataLenOffset),
      dataPtr := AccountView.dataPtr acc, ownerPtr := AccountView.ownerPtr acc, isSigner := s0.mem (acc + ABI.accIsSignerOffset) != 0, isWritable := s0.mem (acc + ABI.accIsWritableOffset) != 0 } := by
  have hS := writeAccountInfo_ok_spec ptr acc sI0 sI1 hNW hW
  have hEq : ∀ x, inSpanNat ptr 51 x → sPrep.mem x = sI1.mem x := fun x hx => (hTailW sI1 sPrep hTail).2.2 x (hDisj x hx)
  have hR64 : ∀ off : UInt64, off.toNat + 8 ≤ 51 → memReadU64 sPrep.mem (ptr + off) = sI1.readU64 (ptr + off) := fun off ho => by
    have hO := u64_add_toNat_noWrap (a := ptr) (b := off) (by omega); rw [memReadU64_eq_readU64]
    exact readU64_eq_of_memEqRange (by omega) fun x hx => hEq x ⟨by unfold inSpan at hx; omega, by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega⟩
  have hR8 : ∀ off : UInt64, off.toNat < 51 → sPrep.mem (ptr + off) = sI1.mem (ptr + off) := fun off ho =>
    hEq _ ⟨by rw [u64_add_toNat_noWrap (by omega)]; omega, by rw [u64_add_toNat_noWrap (by omega)]; omega⟩
  have h80 := ptr_add (b := acc) ABI.accDataLenOffset 80 (by omega); have := ptr_add (b := acc) ABI.accIsSignerOffset 1 (by omega); have := ptr_add (b := acc) ABI.accIsWritableOffset 2 (by omega)
  have hA80 : sI0.readU64 (acc + ABI.accDataLenOffset) = s0.readU64 (acc + ABI.accDataLenOffset) :=
    readU64_eq_of_memEqRange (by rw [h80]; omega) fun x hx => hAbv x (by unfold inSpan at hx; rw [h80] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
  rw [show memReadU64 sPrep.mem ptr = sI1.readU64 ptr from by simpa [u64_add_0] using hR64 0 (by decide),
      hR64 8 (by decide), hR64 16 (by decide), hR64 24 (by decide), hR64 32 (by decide), hR8 48 (by decide), hR8 49 (by decide),
      hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1, hA80, hS.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.1,
      hS.2.2.2.2.2.2.2.2.2.1, hAbv _ (by omega), hS.2.2.2.2.2.2.2.2.2.2.1, hAbv _ (by omega)]

/-! ===========================================================================
    SECTION 2: SPL TRANSFER FRAME & OPS 6, 7, 8, 9, 24, 25, 21
    =========================================================================== -/

private def mirrorExecTransferChecked (tokProg : AccountView) (accs4Ptr : Ptr) (amount : UInt64) (decimals : UInt8) (signersPtr : Ptr) : SolanaM Unit := do
  let source ← loadU64 accs4Ptr 0; let mint ← loadU64 accs4Ptr 8; let dest ← loadU64 accs4Ptr 16; let authority ← loadU64 accs4Ptr 24
  let buf ← stackAlloc 344; let metas := buf + 40; let infos := buf + 104; let data := buf + 328
  storeU8 data 0 12; storeU64 data 1 amount; storeU8 data 9 decimals
  CPI.writeMeta metas source 1 0; CPI.writeMeta (metas + 16) mint 0 0; CPI.writeMeta (metas + 32) dest 1 0; CPI.writeMeta (metas + 48) authority 0 1
  CPI.writeAccountInfo infos source; CPI.writeAccountInfo (infos + 56) mint; CPI.writeAccountInfo (infos + 112) dest; CPI.writeAccountInfo (infos + 168) authority
  CPI.writeInstruction buf (AccountView.keyPtr tokProg) metas 4 data 10
  let rc ← sysInvokeSignedC buf infos 4 signersPtr (if signersPtr == 0 then 0 else 1); SolanaM.require (rc == 0) rc

private theorem mirrorExecTransferChecked_any_frame
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg source mint dest authority : AccountView} {accs4Ptr signersPtr : Ptr} {amount : UInt64} {decimals : UInt8} {s0 sPost : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 344 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAcc0 : s0.readU64 accs4Ptr = source) (hAcc1 : s0.readU64 (accs4Ptr + 8) = mint) (hAcc2 : s0.readU64 (accs4Ptr + 16) = dest) (hAcc3 : s0.readU64 (accs4Ptr + 24) = authority)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64) (hTokId : accKey s0 tokProg = splTokenProgId)
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat) (hSrcNW : source.toNat + 88 + 10240 < 2 ^ 64) (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 88 + 10240 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64) (hAuthLo : ACC_MEM_LO.toNat ≤ authority.toNat) (hAuthNW : authority.toNat + 88 < 2 ^ 64)
    (hOk : mirrorExecTransferChecked tokProg accs4Ptr amount decimals signersPtr s0 = .ok () sPost) :
    sPost.stackSp = s0.stackSp - 344 ∧ sPost.cpiHandler = s0.cpiHandler ∧ s0.readU64 (source + ABI.accDataLenOffset) = 165 ∧ s0.readU64 (dest + ABI.accDataLenOffset) = 165 ∧
    accOwner s0 source = splTokenProgId ∧ accOwner s0 dest = splTokenProgId ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpan (AccountView.dataPtr source + 64) 65 x → ¬ inSpan (AccountView.dataPtr dest + 64) 8 x →
      ¬ inSpan (source + ABI.accLamportsOffset) 8 x → ¬ inSpan (dest + ABI.accLamportsOffset) 8 x → sPost.mem x = s0.mem x) := by
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hSrcDP := dataPtr_toNat_of_lt (a := source) (by omega); have hDstDP := dataPtr_toNat_of_lt (a := dest) (by omega); have h64Nat : (64 : UInt64).toNat = 64 := rfl
  have hSrcDNW : (AccountView.dataPtr source + 64).toNat + 65 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by rw [hSrcDP, h64Nat]; omega), hSrcDP, h64Nat]; omega
  have hDstDNW : (AccountView.dataPtr dest + 64).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by rw [hDstDP, h64Nat]; omega), hDstDP, h64Nat]; omega
  have hSrcLNW : (source + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := by have : ABI.accLamportsOffset.toNat = 72 := rfl; rw [u64_add_toNat_noWrap (by omega)]; omega
  have hDstLNW : (dest + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := by have : ABI.accLamportsOffset.toNat = 72 := rfl; rw [u64_add_toNat_noWrap (by omega)]; omega
  unfold mirrorExecTransferChecked at hOk; have hOk := bind_loadU64_ok hOk; have hOk := bind_loadU64_ok hOk; have hOk := bind_loadU64_ok hOk; have hOk := bind_loadU64_ok hOk
  rw [u64_add_0, hAcc0, hAcc1, hAcc2, hAcc3] at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨b, s1, hAlloc, hOk⟩; rw [stackAlloc_ok_iff] at hAlloc; rcases hAlloc with ⟨hBufEq', hs1Eq⟩
  have hBufEq : b = s0.stackSp - 344 := by rw [hBufEq']; rfl
  have hBufNW : b.toNat + 344 ≤ STACK_MEM_HI.toNat := by rw [hBufEq, u64_sub_toNat_noWrap (by have : (344 : UInt64).toNat = 344 := rfl; omega)]; have : (344 : UInt64).toNat = 344 := rfl; omega
  have hP : ∀ (c : UInt64) (n : Nat), c.toNat = n → n ≤ 344 → (b + c).toNat = b.toNat + n := fun c n hc hn => by rw [u64_add_toNat_noWrap (by omega), hc]
  simp only [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, show (40 : UInt64) + 32 = 72 from rfl, show (40 : UInt64) + 48 = 88 from rfl,
    show (104 : UInt64) + 56 = 160 from rfl, show (104 : UInt64) + 112 = 216 from rfl, show (104 : UInt64) + 168 = 272 from rfl] at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sD0, hD0, hOk⟩; rw [storeU8_ok_iff] at hD0
  have h328 := hP 328 328 rfl (by decide); have h329 := hP 329 329 rfl (by decide); have h337 := hP 337 337 rfl (by decide)
  let Inv : SvmState → Prop := fun st => st.stackSp = b ∧ st.cpiHandler = hCpi ∧ st.mem (b + 328) = 12 ∧ ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → st.mem x = s0.mem x
  have hInvD0 : Inv sD0 := ⟨by rw [hD0, hs1Eq]; rfl, by rw [hD0, hs1Eq, hHand]; rfl, by rw [hD0, u64_add_0]; exact mem_writeU8_same _ _ _,
    fun x hx => by rw [hD0, hs1Eq, u64_add_0]; exact mem_writeU8_ne _ _ x _ fun h => by have := congrArg UInt64.toNat h; rw [h328] at this; omega⟩
  have hAdv : ∀ {st st' : SvmState} {R : UInt64 → Prop} {m : SolanaM Unit}, (∀ x, (x = b + 328 ∨ ACC_MEM_LO.toNat ≤ x.toNat) → ¬ R x) → StatePres R m → Inv st → m st = .ok () st' → Inv st' :=
    fun hD hp hI hm => let r := hp _ _ hm; ⟨r.1.trans hI.1, r.2.1.trans hI.2.1, (r.2.2 _ (hD _ (Or.inl rfl))).trans hI.2.2.1, fun x hx => (r.2.2 x (hD x (Or.inr hx))).trans (hI.2.2.2 x hx)⟩
  have hSpanOut : ∀ {c : UInt64} (n len : Nat), c.toNat = n → n + len ≤ 344 → ¬ (n ≤ 328 ∧ 328 < n + len) → ∀ x, (x = b + 328 ∨ ACC_MEM_LO.toNat ≤ x.toNat) → ¬ inSpanNat (b + c) len x :=
    fun n len hc hle hN x hx hin => by unfold inSpanNat at hin; rw [hP _ n hc (by omega)] at hin; rcases hx with rfl | hx; rw [h328] at hin; omega; omega
  let R_mid : UInt64 → Prop := fun x => (b.toNat + 40 ≤ x.toNat ∧ x.toNat < b.toNat + 98) ∨ (b.toNat + 329 ≤ x.toNat ∧ x.toNat < b.toNat + 338)
  have hMidPres : StatePres R_mid (do
      storeU64 (b + 328) 1 amount; storeU8 (b + 328) 9 decimals; CPI.writeMeta (b + 40) source 1 0; CPI.writeMeta (b + 56) mint 0 0; CPI.writeMeta (b + 72) dest 1 0; CPI.writeMeta (b + 88) authority 0 1) :=
    have hWm : ∀ (c : UInt64) (n : Nat) (acc : AccountView) (w sg : UInt8), c.toNat = n → 40 ≤ n → n + 10 ≤ 98 → StatePres R_mid (CPI.writeMeta (b + c) acc w sg) := fun c n acc w sg hc _ _ =>
      statePres_weaken (fun x hx => Or.inl (by unfold inSpanNat at hx; rw [hP c n hc (by omega)] at hx; omega)) (statePres_writeMeta (b + c) acc w sg (by rw [hP c n hc (by omega)]; omega))
    statePres_bind (statePres_weaken (fun x hx => Or.inr (by rw [show b + 328 + 1 = b + 329 by rw [u64_add_assoc]; rfl] at hx; unfold inSpan at hx; rw [h329] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega))
      (statePres_storeU64 (b + 328) 1 amount (by rw [u64_add_assoc, show (b + (328 + 1)).toNat = b.toNat + 329 from h329]; omega))) <|
    statePres_bind (statePres_weaken (fun x hx => Or.inr (by rw [show b + 328 + 9 = b + 337 by rw [u64_add_assoc]; rfl] at hx; unfold inSpan at hx; rw [h337] at hx; have : (1 : UInt64).toNat = 1 := rfl; omega))
      (statePres_storeU8 (b + 328) 9 decimals)) <|
    statePres_bind (hWm 40 40 source 1 0 rfl (by decide) (by decide)) <| statePres_bind (hWm 56 56 mint 0 0 rfl (by decide) (by decide)) <| statePres_bind (hWm 72 72 dest 1 0 rfl (by decide) (by decide)) (hWm 88 88 authority 0 1 rfl (by decide) (by decide))
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s2, hS2, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, s3, hS3, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, s4, hS4, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s5, hS5, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, s6, hS6, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, sM3, hSM3, hOk⟩
  have hInvM3 : Inv sM3 := hAdv (fun x hx h => by dsimp only [R_mid] at h; rcases hx with rfl | hx; rw [h328] at h; rcases h with h | h <;> omega; rcases h with h | h <;> omega)
    hMidPres hInvD0 ((bind_ok_iff ..).mpr ⟨_, s2, hS2, (bind_ok_iff ..).mpr ⟨_, s3, hS3, (bind_ok_iff ..).mpr ⟨_, s4, hS4, (bind_ok_iff ..).mpr ⟨_, s5, hS5, (bind_ok_iff ..).mpr ⟨_, s6, hS6, hSM3⟩⟩⟩⟩⟩)
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sI0, hI0, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, sI1, hI1, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, sI2, hI2, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sI3, hI3, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, sPrep, hIx, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨rc, _, hSys, hReq⟩
  rw [require_ok_iff] at hReq; rcases hReq with ⟨hRc0, rfl⟩; have hRcEq : rc = 0 := beq_iff_eq.mp hRc0; subst hRcEq
  have hInvI0 := hAdv (hSpanOut 104 51 rfl (by decide) (by omega)) (statePres_writeInfo _ _ (by rw [hP 104 104 rfl (by decide)]; omega)) hInvM3 hI0
  have hInvI1 := hAdv (hSpanOut 160 51 rfl (by decide) (by omega)) (statePres_writeInfo _ _ (by rw [hP 160 160 rfl (by decide)]; omega)) hInvI0 hI1
  have hInvI2 := hAdv (hSpanOut 216 51 rfl (by decide) (by omega)) (statePres_writeInfo _ _ (by rw [hP 216 216 rfl (by decide)]; omega)) hInvI1 hI2
  have hInvI3 := hAdv (hSpanOut 272 51 rfl (by decide) (by omega)) (statePres_writeInfo _ _ (by rw [hP 272 272 rfl (by decide)]; omega)) hInvI2 hI3
  have ⟨hPrepSp, hPrepHand, hOp12, hAboveEq⟩ := hAdv (hSpanOut (c := 0) 0 40 rfl (by decide) (by omega)) (by simpa [u64_add_0] using statePres_writeIx b (AccountView.keyPtr tokProg) (b + 40) 4 (b + 328) 10 (by omega)) hInvI3 hIx
  have hIxSpec := writeInstruction_ok_spec b (AccountView.keyPtr tokProg) (b + 40) 4 (b + 328) 10 sI3 sPrep (by omega) hIx
  have hWI : ∀ (c : UInt64) (n m : Nat) (acc : AccountView), c.toNat = n → m ≤ n → n + 51 ≤ 323 → StatePres (fun x => (b.toNat + m ≤ x.toNat ∧ x.toNat < b.toNat + 323) ∨ (b.toNat ≤ x.toNat ∧ x.toNat < b.toNat + 40)) (CPI.writeAccountInfo (b + c) acc) :=
    fun c n m acc hc _ _ => statePres_weaken (fun x hx => Or.inl (by unfold inSpanNat at hx; rw [hP c n hc (by omega)] at hx; omega)) (statePres_writeInfo _ _ (by rw [hP c n hc (by omega)]; omega))
  have hWIx : ∀ m : Nat, StatePres (fun x => (b.toNat + m ≤ x.toNat ∧ x.toNat < b.toNat + 323) ∨ (b.toNat ≤ x.toNat ∧ x.toNat < b.toNat + 40)) (CPI.writeInstruction b (AccountView.keyPtr tokProg) (b + 40) 4 (b + 328) 10) :=
    fun _ => statePres_weaken (fun x hx => Or.inr (by unfold inSpanNat at hx; exact hx)) (statePres_writeIx _ _ _ _ _ _ (by omega))
  have hInfo0 := decodeInfo_of_tail (by rw [hP 104 104 rfl (by decide)]; omega) hSrcLo (by omega) hInvM3.2.2.2 hI0 (statePres_bind (hWI 160 160 160 _ rfl (by decide) (by decide)) <| statePres_bind (hWI 216 216 160 _ rfl (by decide) (by decide)) <| statePres_bind (hWI 272 272 160 _ rfl (by decide) (by decide)) (hWIx 160)) ((bind_ok_iff ..).mpr ⟨(), sI1, hI1, (bind_ok_iff ..).mpr ⟨(), sI2, hI2, (bind_ok_iff ..).mpr ⟨(), sI3, hI3, hIx⟩⟩⟩) (fun x hx hw => by unfold inSpanNat at hx; rw [hP 104 104 rfl (by decide)] at hx; rcases hw with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega)
  have hInfo1 := decodeInfo_of_tail (by rw [hP 160 160 rfl (by decide)]; omega) hMintLo (by omega) hInvI0.2.2.2 hI1 (statePres_bind (hWI 216 216 216 _ rfl (by decide) (by decide)) <| statePres_bind (hWI 272 272 216 _ rfl (by decide) (by decide)) (hWIx 216)) ((bind_ok_iff ..).mpr ⟨(), sI2, hI2, (bind_ok_iff ..).mpr ⟨(), sI3, hI3, hIx⟩⟩) (fun x hx hw => by unfold inSpanNat at hx; rw [hP 160 160 rfl (by decide)] at hx; rcases hw with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega)
  have hInfo2 := decodeInfo_of_tail (by rw [hP 216 216 rfl (by decide)]; omega) hDstLo (by omega) hInvI1.2.2.2 hI2 (statePres_bind (hWI 272 272 272 _ rfl (by decide) (by decide)) (hWIx 272)) ((bind_ok_iff ..).mpr ⟨(), sI3, hI3, hIx⟩) (fun x hx hw => by unfold inSpanNat at hx; rw [hP 216 216 rfl (by decide)] at hx; rcases hw with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega)
  have hInfo3 := decodeInfo_of_tail (by rw [hP 272 272 rfl (by decide)]; omega) hAuthLo (by omega) hInvI2.2.2.2 hI3 (hWIx 323) hIx (fun x hx hw => by unfold inSpanNat at hx; rw [hP 272 272 rfl (by decide)] at hx; rcases hw with ⟨h1, h2⟩ | ⟨_, h2⟩ <;> omega)
  obtain ⟨_, _, _, proposedMem, hHandCall, hSpPost, hHandPost, _, _, hMemPost⟩ := sysInvokeSignedC_ok0_elim b (b + 104) 4 signersPtr (if signersPtr == 0 then 0 else 1) sPrep sPost hSys
  let inv := decodeCpiInvocation sPrep.mem b (b + 104) 4 signersPtr (if signersPtr == 0 then 0 else 1) sPrep.callerProgramId sPrep.txDataAllocated
  let mkInfo : Ptr → AccountView → CpiAccountInfo := fun p a => { infoPtr := p, keyPtr := AccountView.keyPtr a, lamportsPtr := a + ABI.accLamportsOffset, dataLen := s0.readU64 (a + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr a, ownerPtr := AccountView.ownerPtr a, isSigner := s0.mem (a + ABI.accIsSignerOffset) != 0, isWritable := s0.mem (a + ABI.accIsWritableOffset) != 0 }
  have hInvInfos : inv.infos = [mkInfo (b + 104) source, mkInfo (b + 160) mint, mkInfo (b + 216) dest, mkInfo (b + 272) authority] := by
    show decodeCpiInfos sPrep.mem (b + 104) 4 = _
    unfold decodeCpiInfos; rw [hInfo0, show b + 104 + 56 = b + 160 by rw [u64_add_assoc]; rfl]; unfold decodeCpiInfos; rw [hInfo1, show b + 160 + 56 = b + 216 by rw [u64_add_assoc]; rfl]
    unfold decodeCpiInfos; rw [hInfo2, show b + 216 + 56 = b + 272 by rw [u64_add_assoc]; rfl]; unfold decodeCpiInfos; rw [hInfo3]; rfl
  have hTokKey : readPubkey sPrep (AccountView.keyPtr tokProg) = splTokenProgId := by
    rw [readPubkey_eq_of_memEqRange (by rw [keyPtr_toNat_of_lt (by omega)]; omega) fun x hx => hAboveEq x (by unfold inSpan at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; omega)]; exact hTokId
  have hProgSpl : isSplTokenV1Inv sPrep.mem inv := (isSplTokenV1Inv_iff_readPubkey sPrep inv).mpr (by rw [show inv.progKeyPtr = AccountView.keyPtr tokProg from hIxSpec.2.2.2.2.1]; exact hTokKey)
  have hDefOk : defaultCpiHandler sPrep.mem inv = (0, proposedMem) := by rw [← hPol.1 sPrep.mem inv (Or.inl hProgSpl), ← hPrepHand]; exact hHandCall
  have hTC := defaultCpiHandler_splTransferChecked_ok sPrep.mem proposedMem inv _ _ _ _ [] hProgSpl (by rw [show inv.dataLen = 10 from hIxSpec.2.2.2.2.2.2.2.2.1]; decide) (by rw [show inv.dataPtr = b + 328 from hIxSpec.2.2.2.2.2.2.2.1]; exact hOp12) hInvInfos hDefOk
  have hGen := defaultCpiHandler_splTransferChecked_general_frame sPrep.mem proposedMem inv _ _ _ _ [] hProgSpl (by rw [show inv.dataLen = 10 from hIxSpec.2.2.2.2.2.2.2.2.1]; decide) (by rw [show inv.dataPtr = b + 328 from hIxSpec.2.2.2.2.2.2.2.1]; exact hOp12) hInvInfos hDefOk hSrcDNW hDstDNW hSrcLNW hDstLNW
  have hOwnEq : ∀ {acc : AccountView}, ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 < 2 ^ 64 → memEq32 sPrep.mem (AccountView.ownerPtr acc) inv.progKeyPtr = true → accOwner s0 acc = splTokenProgId := fun {acc} hLo _ hM => by
    have : (32 : UInt64).toNat = 32 := rfl; unfold accOwner; rw [← readPubkey_eq_of_memEqRange (s1 := sPrep) (s2 := s0) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (fun x hx => hAboveEq x (by unfold inSpan at hx; rw [ownerPtr_toNat_of_lt (by omega)] at hx; omega))]
    exact ((memEq32_iff_readPubkey sPrep _ _).mp hM).trans (by rw [show inv.progKeyPtr = AccountView.keyPtr tokProg from hIxSpec.2.2.2.2.1]; exact hTokKey)
  exact ⟨by rw [hSpPost, hPrepSp, hBufEq], by rw [hHandPost, hPrepHand, hHand], hTC.2.2.2.2.2.2.1, hTC.2.2.2.2.2.2.2.1, hOwnEq hSrcLo (by omega) hTC.2.2.2.1, hOwnEq hDstLo (by omega) hTC.2.2.2.2.2.1,
    fun x hx hS1 hD1 hSL hDL => by rw [hMemPost x]; change (if cpiAddrWritable sPrep.mem proposedMem inv x = true then proposedMem x else sPrep.mem x) = s0.mem x; split; rw [hGen.2.2 x hS1 hD1 hSL hDL]; exact hAboveEq x hx; exact hAboveEq x hx⟩

private theorem tokenTransferChecked_common_prelude
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi) {tokProg source mint dest authority : AccountView} {a signersPtr : Ptr}
    {amount : UInt64} {decimals : UInt8} {s0 sA sPost : SvmState} (hHand : s0.cpiHandler = hCpi) (hAH : sA.cpiHandler = s0.cpiHandler) (hASp : sA.stackSp = a)
    (hALo : 344 ≤ a.toNat) (hAHi : a.toNat ≤ STACK_MEM_HI.toNat) (hAbv : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x)
    (hA0 : sA.readU64 a = source) (hA1 : sA.readU64 (a + 8) = mint) (hA2 : sA.readU64 (a + 16) = dest) (hA3 : sA.readU64 (a + 24) = authority)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64) (hTokId : accKey s0 tokProg = splTokenProgId)
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat) (hSrcNW : source.toNat + 88 + 10240 < 2 ^ 64) (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 88 + 10240 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64) (hAuthLo : ACC_MEM_LO.toNat ≤ authority.toNat) (hAuthNW : authority.toNat + 88 < 2 ^ 64)
    (hExec : mirrorExecTransferChecked tokProg a amount decimals signersPtr sA = .ok () sPost) :
    sPost.stackSp = a - 344 ∧ sPost.cpiHandler = s0.cpiHandler ∧ s0.readU64 (source + ABI.accDataLenOffset) = 165 ∧ s0.readU64 (dest + ABI.accDataLenOffset) = 165 ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpan (AccountView.dataPtr source + 64) 65 x → ¬ inSpan (AccountView.dataPtr dest + 64) 8 x → ¬ inSpan (source + ABI.accLamportsOffset) 8 x → ¬ inSpan (dest + ABI.accLamportsOffset) 8 x → sPost.mem x = s0.mem x) := by
  have hTokAbv : accKey sA tokProg = splTokenProgId := by
    unfold accKey; rw [readPubkey_eq_of_memEqRange (by rw [keyPtr_toNat_of_lt (by omega)]; omega) fun x hx => hAbv x (by unfold inSpan at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; omega)]; exact hTokId
  have hM := mirrorExecTransferChecked_any_frame hPol (hAH.trans hHand) (by rw [hASp]; omega) (by rw [hASp]; omega) hA0 hA1 hA2 hA3 hTokLo hTokNW hTokAbv hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW hExec
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hEq80 : ∀ acc : AccountView, ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 < 2 ^ 64 → s0.readU64 (acc + ABI.accDataLenOffset) = sA.readU64 (acc + ABI.accDataLenOffset) := fun acc _ _ =>
    (readU64_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by omega)]; omega) fun x hx => hAbv x (by unfold inSpan at hx; rw [u64_add_toNat_noWrap (by omega)] at hx; omega)).symm
  exact ⟨by rw [hM.1, hASp], hM.2.1.trans hAH, (hEq80 source hSrcLo (by omega)).trans hM.2.2.1, (hEq80 dest hDstLo (by omega)).trans hM.2.2.2.1, fun x hx hS1 hD1 hSL hDL => (hM.2.2.2.2.2.2 x hx hS1 hD1 hSL hDL).trans (hAbv x hx)⟩

private theorem stack_4u64_setup {a v0 v1 v2 v3 : UInt64} {k : SolanaM Unit} {s1 sPost : SvmState} (haLt : a.toNat + 32 ≤ STACK_MEM_HI.toNat)
    (hOk : (do storeU64 a 0 v0; storeU64 a 8 v1; storeU64 a 16 v2; storeU64 a 24 v3; k) s1 = .ok () sPost) :
    ∃ sA, sA.stackSp = s1.stackSp ∧ sA.cpiHandler = s1.cpiHandler ∧ sA.readU64 a = v0 ∧ sA.readU64 (a + 8) = v1 ∧ sA.readU64 (a + 16) = v2 ∧ sA.readU64 (a + 24) = v3 ∧
      (∀ x : UInt64, x.toNat < a.toNat ∨ a.toNat + 32 ≤ x.toNat → sA.mem x = s1.mem x) ∧ k sA = .ok () sPost := by
  have h64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl; have h16 : (16 : UInt64).toNat = 16 := rfl; have h24 : (24 : UInt64).toNat = 24 := rfl
  have := u64_add_toNat_noWrap (a := a) (b := 8) (by omega); have := u64_add_toNat_noWrap (a := a) (b := 16) (by omega); have := u64_add_toNat_noWrap (a := a) (b := 24) (by omega)
  have hStep : ∀ {off v : UInt64} {st st' : SvmState}, (a + off).toNat + 8 ≤ STACK_MEM_HI.toNat → storeU64 a off v st = .ok () st' →
      st'.stackSp = st.stackSp ∧ st'.cpiHandler = st.cpiHandler ∧ st'.readU64 (a + off) = v ∧ ∀ x, ¬ inSpan (a + off) 8 x → st'.mem x = st.mem x := fun {off v st st'} hp h => by
    rw [storeU64_ok_iff] at h; subst st'; exact ⟨rfl, rfl, SvmState.readU64_writeU64_same _ _ _, fun x hx => mem_writeU64_outside_span _ _ x _ (by omega) hx⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, _, hW0, k1⟩; rcases hStep (by rw [u64_add_0]; omega) hW0 with ⟨p1, c1, r0, m1⟩; rw [u64_add_0] at r0 m1
  rcases (bind_ok_iff ..).mp k1 with ⟨_, _, hW1, k2⟩; rcases hStep (by omega) hW1 with ⟨p2, c2, r1, m2⟩
  rcases (bind_ok_iff ..).mp k2 with ⟨_, _, hW2, k3⟩; rcases hStep (by omega) hW2 with ⟨p3, c3, r2, m3⟩
  rcases (bind_ok_iff ..).mp k3 with ⟨_, sA, hW3, hK⟩; rcases hStep (by omega) hW3 with ⟨p4, c4, r3, m4⟩
  have hEq : ∀ {st st' : SvmState} {q : UInt64}, (a + q).toNat ≤ STACK_MEM_HI.toNat → (∀ x, ¬ inSpan (a + q) 8 x → st'.mem x = st.mem x) → ∀ p : UInt64, p.toNat + 8 ≤ (a + q).toNat → st'.readU64 p = st.readU64 p :=
    fun hq hF p hp => readU64_eq_of_memEqRange (by omega) fun x hx => hF x (fun hin => by unfold inSpan at hx hin; omega)
  exact ⟨sA, by rw [p4, p3, p2, p1], by rw [c4, c3, c2, c1], by rw [hEq (q := 24) (by omega) m4 a (by omega), hEq (q := 16) (by omega) m3 a (by omega), hEq (q := 8) (by omega) m2 a (by omega), r0],
    by rw [hEq (q := 24) (by omega) m4 _ (by omega), hEq (q := 16) (by omega) m3 _ (by omega), r1], by rw [hEq (q := 24) (by omega) m4 _ (by omega), r2], r3,
    fun x hx => by rw [m4 x (fun h => by unfold inSpan at h; rcases hx with h1 | h1 <;> omega), m3 x (fun h => by unfold inSpan at h; rcases hx with h1 | h1 <;> omega), m2 x (fun h => by unfold inSpan at h; rcases hx with h1 | h1 <;> omega), m1 x (fun h => by unfold inSpan at h; rcases hx with h1 | h1 <;> omega)], hK⟩

private theorem tokenTransferChecked_any_frame
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi) {tokProg source mint dest authority : AccountView} {amount : UInt64} {decimals : UInt8} {s0 sPost : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 376 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64) (hTokId : accKey s0 tokProg = splTokenProgId)
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat) (hSrcNW : source.toNat + 88 + 10240 < 2 ^ 64) (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 88 + 10240 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64) (hAuthLo : ACC_MEM_LO.toNat ≤ authority.toNat) (hAuthNW : authority.toNat + 88 < 2 ^ 64)
    (hOk : CPI.tokenTransferChecked tokProg source mint dest authority amount decimals s0 = .ok () sPost) :
    sPost.stackSp = s0.stackSp - 376 ∧ sPost.cpiHandler = s0.cpiHandler ∧ s0.readU64 (source + ABI.accDataLenOffset) = 165 ∧ s0.readU64 (dest + ABI.accDataLenOffset) = 165 ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpan (AccountView.dataPtr source + 64) 65 x → ¬ inSpan (AccountView.dataPtr dest + 64) 8 x → ¬ inSpan (source + ABI.accLamportsOffset) 8 x → ¬ inSpan (dest + ABI.accLamportsOffset) 8 x → sPost.mem x = s0.mem x) := by
  have hDef : CPI.tokenTransferChecked tokProg source mint dest authority amount decimals s0 = (do let accs4 ← stackAlloc 32; storeU64 accs4 0 source; storeU64 accs4 8 mint; storeU64 accs4 16 dest; storeU64 accs4 24 authority; mirrorExecTransferChecked tokProg accs4 amount decimals 0) s0 := rfl
  rw [hDef] at hOk; rcases (bind_ok_iff ..).mp hOk with ⟨a, s1, hAl, hOk1⟩; rw [stackAlloc_ok_iff] at hAl; rcases hAl with ⟨haEq, hs1Eq⟩
  have h32 : (32 : UInt64).toNat = 32 := rfl; have hSL : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have haN : a.toNat + 32 = s0.stackSp.toNat := by rw [show a = s0.stackSp - 32 by rw [haEq]; rfl, u64_sub_toNat_noWrap (by omega), h32]; omega
  obtain ⟨sA, hsASp, hsAH, hA0, hA1, hA2, hA3, hMem1, hExec⟩ := stack_4u64_setup (by omega) hOk1
  have hP := tokenTransferChecked_common_prelude hPol hHand (by rw [hsAH, hs1Eq]) (by rw [hsASp, hs1Eq]) (by omega) (by omega) (fun x hx => (hMem1 x (Or.inr (by omega))).trans (by rw [hs1Eq]))
    hA0 hA1 hA2 hA3 hTokLo hTokNW hTokId hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW hExec
  exact ⟨hP.1.trans (UInt64.toNat_inj.mp (by have : (344 : UInt64).toNat = 344 := rfl; have : (376 : UInt64).toNat = 376 := rfl; rw [u64_sub_toNat_noWrap (by omega), u64_sub_toNat_noWrap (by omega)]; omega)), hP.2⟩

private theorem stack_pda3_tail {a : Ptr} {tagU32 : UInt32} {bump : UInt8} {keySeedPtr : Ptr} {k : SolanaM Unit} {s sPost : SvmState} (haLt : a.toNat + 104 ≤ STACK_MEM_HI.toNat)
    (hOk : (do storeU32 (a + 32) 0 tagU32; storeU8 (a + 32) 4 bump; storeU64 (a + 40) 0 (a + 32); storeU64 (a + 40) 8 4; storeU64 (a + 40) 16 keySeedPtr; storeU64 (a + 40) 24 32; storeU64 (a + 40) 32 (a + 32 + 4); storeU64 (a + 40) 40 1; storeU64 (a + 88) 0 (a + 40); storeU64 (a + 88) 8 3; k) s = .ok () sPost) :
    ∃ sA, sA.stackSp = s.stackSp ∧ sA.cpiHandler = s.cpiHandler ∧ (∀ x : UInt64, x.toNat < a.toNat + 32 ∨ ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s.mem x) ∧ k sA = .ok () sPost := by
  have h64 : STACK_MEM_HI.toNat < 2 ^ 64 := (by decide); have hSL : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have ha32 := ptr_add (b := a) 32 32 (by omega); have ha40 := ptr_add (b := a) 40 40 (by omega); have ha88 := ptr_add (b := a) 88 88 (by omega)
  have hW64 : ∀ {b c v : UInt64} {n cn : Nat}, b.toNat = a.toNat + n → c.toNat = cn → 32 ≤ n → n + cn + 8 ≤ 104 → StatePres (inSpanNat (a + 32) 72) (storeU64 b c v) := fun {b c v n cn} hb hc _ _ =>
    statePres_weaken (fun x hx => by unfold inSpan at hx; unfold inSpanNat; rw [u64_add_toNat_noWrap (by omega), hb, hc] at hx; rw [ha32]; have : (8 : UInt64).toNat = 8 := rfl; omega) (statePres_storeU64 b c v (by rw [u64_add_toNat_noWrap (by omega), hb, hc]; omega))
  have hPres : StatePres (inSpanNat (a + 32) 72) (do storeU32 (a + 32) 0 tagU32; storeU8 (a + 32) 4 bump; storeU64 (a + 40) 0 (a + 32); storeU64 (a + 40) 8 4; storeU64 (a + 40) 16 keySeedPtr; storeU64 (a + 40) 24 32; storeU64 (a + 40) 32 (a + 32 + 4); storeU64 (a + 40) 40 1; storeU64 (a + 88) 0 (a + 40); storeU64 (a + 88) 8 3) :=
    statePres_bind (statePres_weaken (fun x hx => by unfold inSpan at hx; rw [u64_add_0] at hx; unfold inSpanNat; rw [ha32] at hx ⊢; have : (4 : UInt64).toNat = 4 := rfl; omega) (statePres_storeU32 (a + 32) 0 tagU32 (by rw [u64_add_0, ha32]; omega))) <|
    statePres_bind (statePres_weaken (fun x hx => by unfold inSpan at hx; rw [u64_add_toNat_noWrap (by rw [ha32]; have : (4 : UInt64).toNat = 4 := rfl; omega), ha32] at hx; unfold inSpanNat; rw [ha32]; have : (4 : UInt64).toNat = 4 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega) (statePres_storeU8 (a + 32) 4 bump)) <|
    statePres_bind (hW64 (cn := 0) ha40 rfl (by omega) (by omega)) <| statePres_bind (hW64 (cn := 8) ha40 rfl (by omega) (by omega)) <|
    statePres_bind (hW64 (cn := 16) ha40 rfl (by omega) (by omega)) <| statePres_bind (hW64 (cn := 24) ha40 rfl (by omega) (by omega)) <|
    statePres_bind (hW64 (cn := 32) ha40 rfl (by omega) (by omega)) <| statePres_bind (hW64 (cn := 40) ha40 rfl (by omega) (by omega)) <|
    statePres_bind (hW64 (cn := 0) ha88 rfl (by omega) (by omega)) (hW64 (cn := 8) ha88 rfl (by omega) (by omega))
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s1, h1, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, s2, h2, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, s3, h3, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s4, h4, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, s5, h5, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, s6, h6, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s7, h7, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, s8, h8, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, s9, h9, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, sA, h10, hK⟩
  have hR := hPres s sA ((bind_ok_iff ..).mpr ⟨(), s1, h1, (bind_ok_iff ..).mpr ⟨(), s2, h2, (bind_ok_iff ..).mpr ⟨(), s3, h3, (bind_ok_iff ..).mpr ⟨(), s4, h4, (bind_ok_iff ..).mpr ⟨(), s5, h5, (bind_ok_iff ..).mpr ⟨(), s6, h6, (bind_ok_iff ..).mpr ⟨(), s7, h7, (bind_ok_iff ..).mpr ⟨(), s8, h8, (bind_ok_iff ..).mpr ⟨(), s9, h9, h10⟩⟩⟩⟩⟩⟩⟩⟩⟩)
  exact ⟨sA, hR.1, hR.2.1, fun x hx => hR.2.2 x fun h => by unfold inSpanNat at h; rw [ha32] at h; rcases hx with h' | h' <;> omega, hK⟩

private theorem tokenTransferCheckedSigned_any_frame
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi) {tokProg source mint dest pdaAuthority : AccountView} {amount : UInt64} {decimals : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s0 sPost : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 448 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64) (hTokId : accKey s0 tokProg = splTokenProgId)
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat) (hSrcNW : source.toNat + 88 + 10240 < 2 ^ 64) (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 88 + 10240 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64) (hAuthLo : ACC_MEM_LO.toNat ≤ pdaAuthority.toNat) (hAuthNW : pdaAuthority.toNat + 88 < 2 ^ 64)
    (hOk : CPI.tokenTransferCheckedSigned tokProg source mint dest pdaAuthority amount decimals tagU32 keySeedPtr bump s0 = .ok () sPost) :
    sPost.stackSp = s0.stackSp - 448 ∧ sPost.cpiHandler = s0.cpiHandler ∧ s0.readU64 (source + ABI.accDataLenOffset) = 165 ∧ s0.readU64 (dest + ABI.accDataLenOffset) = 165 ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpan (AccountView.dataPtr source + 64) 65 x → ¬ inSpan (AccountView.dataPtr dest + 64) 8 x → ¬ inSpan (source + ABI.accLamportsOffset) 8 x → ¬ inSpan (dest + ABI.accLamportsOffset) 8 x → sPost.mem x = s0.mem x) := by
  have hDef : CPI.tokenTransferCheckedSigned tokProg source mint dest pdaAuthority amount decimals tagU32 keySeedPtr bump s0 =
      (do let sbuf ← stackAlloc 104; storeU64 sbuf 0 source; storeU64 sbuf 8 mint; storeU64 sbuf 16 dest; storeU64 sbuf 24 pdaAuthority; storeU32 (sbuf + 32) 0 tagU32; storeU8 (sbuf + 32) 4 bump; storeU64 (sbuf + 40) 0 (sbuf + 32); storeU64 (sbuf + 40) 8 4; storeU64 (sbuf + 40) 16 keySeedPtr; storeU64 (sbuf + 40) 24 32; storeU64 (sbuf + 40) 32 (sbuf + 32 + 4); storeU64 (sbuf + 40) 40 1; storeU64 (sbuf + 88) 0 (sbuf + 40); storeU64 (sbuf + 88) 8 3; mirrorExecTransferChecked tokProg sbuf amount decimals (sbuf + 88)) s0 := rfl
  rw [hDef] at hOk; rcases (bind_ok_iff ..).mp hOk with ⟨a, s1, hAl, hOk1⟩; rw [stackAlloc_ok_iff] at hAl; rcases hAl with ⟨haEq, hs1Eq⟩
  have h104 : (104 : UInt64).toNat = 104 := rfl; have hSL : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have haN : a.toNat + 104 = s0.stackSp.toNat := by rw [show a = s0.stackSp - 104 by rw [haEq]; rfl, u64_sub_toNat_noWrap (by omega), h104]; omega
  obtain ⟨s5, hs5Sp, hs5H, h5R0, h5R8, h5R16, h5R24, hMem5, hOk2⟩ := stack_4u64_setup (by omega) hOk1
  obtain ⟨sA, hsASp, hsAH, hMemA, hExec⟩ := stack_pda3_tail (a := a) (by omega) hOk2
  have h8 : (8 : UInt64).toNat = 8 := rfl; have h16 : (16 : UInt64).toNat = 16 := rfl; have h24 : (24 : UInt64).toNat = 24 := rfl
  have := u64_add_toNat_noWrap (a := a) (b := 8) (by omega); have := u64_add_toNat_noWrap (a := a) (b := 16) (by omega); have := u64_add_toNat_noWrap (a := a) (b := 24) (by omega)
  have hR : ∀ {p : UInt64}, p.toNat + 8 ≤ a.toNat + 32 → sA.readU64 p = s5.readU64 p := fun hp => readU64_eq_of_memEqRange (by omega) fun x hx => hMemA x (Or.inl (by unfold inSpan at hx; omega))
  have hP := tokenTransferChecked_common_prelude hPol hHand (by rw [hsAH, hs5H, hs1Eq]) (by rw [hsASp, hs5Sp, hs1Eq]) (by omega) (by omega)
    (fun x hx => (hMemA x (Or.inr hx)).trans ((hMem5 x (Or.inr (by omega))).trans (by rw [hs1Eq]))) (by rw [hR (by omega), h5R0]) (by rw [hR (by omega), h5R8]) (by rw [hR (by omega), h5R16]) (by rw [hR (by omega), h5R24])
    hTokLo hTokNW hTokId hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW hExec
  exact ⟨hP.1.trans (UInt64.toNat_inj.mp (by have : (344 : UInt64).toNat = 344 := rfl; have : (448 : UInt64).toNat = 448 := rfl; rw [u64_sub_toNat_noWrap (by omega), u64_sub_toNat_noWrap (by omega)]; omega)), hP.2⟩

private theorem checkOwnedMagic_withCpi_eq {acc progIdPtr sz : UInt64} {mag : UInt32} {s : SvmState} {hCpi : VerifyCpiHandler}
    (h : Program.checkOwnedMagic acc progIdPtr sz mag { s with cpiHandler := hCpi } = .ok () { s with cpiHandler := hCpi }) : Program.checkOwnedMagic acc progIdPtr sz mag s = .ok () s := by
  cases s; simp only [prog_checkOwnedMagic_ok_iff] at h ⊢; exact h

private theorem addSubU64At_out {base off amt : UInt64} {isAdd : Bool} {s s' : SvmState} (hNW : base.toNat + off.toNat + 8 < 2 ^ 64)
    (hok : (if isAdd then Program.addU64At base off amt else Program.subU64At base off amt) s = .ok () s') :
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧ ∀ x : UInt64, ¬ inSpan (base + off) 8 x → s'.mem x = s.mem x := by
  have hBoNW : (base + off).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega)]; omega
  cases isAdd <;> simp only [Bool.false_eq_true, ↓reduceIte] at hok
  · rcases DoStep.memLoadSubStoreU64_ok hBoNW hok with ⟨_, _, _, _, hF⟩; unfold Program.subU64At at hok
    rcases (bind_ok_iff ..).mp hok with ⟨_, _, hL, k⟩; rw [loadU64_ok_iff] at hL; rcases hL with ⟨_, rfl⟩
    rcases bind_pureM_ok (PureM.checkedSub64 _ _ _) k with ⟨_, _, k2⟩; rw [storeU64_ok_iff] at k2; exact ⟨by rw [k2]; rfl, by rw [k2]; rfl, fun x hx => hF x hx⟩
  · rcases DoStep.memLoadAddStoreU64_ok hBoNW hok with ⟨_, _, _, _, hF⟩; unfold Program.addU64At at hok
    rcases (bind_ok_iff ..).mp hok with ⟨_, _, hL, k⟩; rw [loadU64_ok_iff] at hL; rcases hL with ⟨_, rfl⟩
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) k with ⟨_, _, k2⟩; rw [storeU64_ok_iff] at k2; exact ⟨by rw [k2]; rfl, by rw [k2]; rfl, fun x hx => hF x hx⟩

private theorem getClockSlot_cpi {v : UInt64} {s s' : SvmState} (h : Program.getClockSlot s = .ok v s') : s'.cpiHandler = s.cpiHandler := by
  unfold Program.getClockSlot at h; rcases (bind_ok_iff ..).mp h with ⟨_, _, h1, h⟩; rw [stackAlloc_ok_iff] at h1; rcases h1 with ⟨_, rfl⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, _, h2, h⟩; unfold sysGetClock at h2; split at h2
  · cases h2; exact absurd (bind_require_ok h).1 (by decide)
  · cases h2; rcases (bind_ok_iff ..).mp h with ⟨_, _, h3, h⟩; rw [require_ok_iff] at h3; rcases h3 with ⟨_, rfl⟩; rw [loadU64_ok_iff] at h; rcases h with ⟨_, rfl⟩; rfl

private theorem acct_size_ne_mkt_pfl {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {sz : Nat} (hSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = sz) (hNeM : sz ≠ MktOff.size.toNat) (hNeP : sz ≠ PflOff.size.toNat)
    (h80 : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = (serializeTx c metas signers ix progId).mem x) :
    (∀ a, c.accts (metas[j]'hj).key = some a → ¬ isLiveMktAcct progId a ∧ ¬ isLivePflAcct progId a) ∧
    (∀ a', (commitTx c metas signers sPost).accts (metas[j]'hj).key = some a' → ¬ isLiveMktAcct progId a' ∧ ¬ isLivePflAcct progId a') := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hPreSz : ∀ a, c.accts (metas[j]'hj).key = some a → a.data.size = sz := fun a hA => by rw [← hSz]; unfold Chain.acctOrEmpty; rw [hA]
  refine ⟨fun a hA => (not_live_of_sz (by rw [hPreSz a hA]; exact hNeP) (by rw [hPreSz a hA]; exact hNeM)).symm, fun a' hA' => ?_⟩
  by_cases hWrt : metaIsWritable metas (metas[j]'hj).key = true
  · rw [commitTx_writable_at_slot c metas signers sPost hWrt hj rfl hnd] at hA'; cases hA'
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; have hP80 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) ABI.accDataLenOffset 80 (by have := hI.2.1; omega)
    have hP80' := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 80 80 (by have := hI.2.1; omega)
    have hEq := readU64_eq_of_memEqRange (by rw [hP80]; have := hI.2.1; omega) fun x hx => h80 x (by unfold inSpan at hx; unfold inSpanNat; rw [hP80']; have : (8 : UInt64).toNat = 8 := rfl; rw [hP80] at hx; omega)
    have hLt := hB.2.1 (metas[j]'hj) (List.getElem_mem hj); have hAdd : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    have hSz' : (readChainAcctFromSlot sPost (metas[j]'hj).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).executable).data.size = sz := by
      rw [readChainAcctFromSlot_size, hEq, hI.2.2.2.2.2.2.1, hSz, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact (not_live_of_sz (by rw [hSz']; exact hNeP) (by rw [hSz']; exact hNeM)).symm
  · rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt)] at hA'; exact (not_live_of_sz (by rw [hPreSz a' hA']; exact hNeP) (by rw [hPreSz a' hA']; exact hNeM)).symm

private abbrev Spl7OutMem (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) (sPost : SvmState) (jSrc jDst : Nat) (off1 : UInt64) : Prop :=
  ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) 136 x →
    ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + off1) 8 x → ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jSrc) + 64) 65 x →
    ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jDst) + 64) 8 x → ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jSrc + ABI.accLamportsOffset) 8 x →
    ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jDst + ABI.accLamportsOffset) 8 x → sPost.mem x = (serializeTx c metas signers ix progId).mem x

private theorem spl7_mem_facts {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hMLen : 7 ≤ metas.length) {jSrc jDst : Nat} (hjS : jSrc < metas.length) (hjD : jDst < metas.length) (_hNeSD : jSrc ≠ jDst)
    (_hS0 : jSrc ≠ 0) (_hS1 : jSrc ≠ 1) (_hD0 : jDst ≠ 0) (_hD1 : jDst ≠ 1)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; omega)).isDup = false) (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    (hndS : ((txAccSpecs c metas signers)[jSrc]'(by rw [txAccSpecs_length]; exact hjS)).isDup = false) (hndD : ((txAccSpecs c metas signers)[jDst]'(by rw [txAccSpecs_length]; exact hjD)).isDup = false)
    (hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true) {dPre a1Pre : ChainAcct} {sz1 : Nat} (hdPre : c.accts (metas[0]'(by omega)).key = some dPre) (hdSz : dPre.data.size = DexOff.size.toNat)
    (ha1Pre : c.accts (metas[1]'(by omega)).key = some a1Pre) (ha1Sz : a1Pre.data.size = sz1) {off1 : UInt64} (hOff1 : off1.toNat + 8 ≤ sz1 ∧ off1.toNat ≤ 10240)
    (hDL_S : (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jSrc + ABI.accDataLenOffset) = 165)
    (hDL_D : (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jDst + ABI.accDataLenOffset) = 165)
    (hOut : Spl7OutMem c metas signers ix df.percProgId sPost jSrc jDst off1) :
    let Dirty : Pubkey → Prop := fun k => k = (metas[0]'(by omega)).key ∨ k = (metas[1]'(by omega)).key ∨ k = (metas[jSrc]'hjS).key ∨ k = (metas[jDst]'hjD).key
    SlotsCleanOutside c metas signers ix df.percProgId sPost Dirty ∧
    (∀ k a, Dirty k → k ≠ (metas[1]'(by omega)).key → c.accts k = some a → ¬ isLiveMktAcct df.percProgId a ∧ ¬ isLivePflAcct df.percProgId a) ∧
    (∀ k a', Dirty k → k ≠ (metas[1]'(by omega)).key → (commitTx c metas signers sPost).accts k = some a' → ¬ isLiveMktAcct df.percProgId a' ∧ ¬ isLivePflAcct df.percProgId a') ∧
    (∃ a1', (commitTx c metas signers sPost).accts (metas[1]'(by omega)).key = some a1' ∧ a1'.owner = a1Pre.owner ∧ a1'.data.size = sz1 ∧
      ∀ i < sz1, ¬ (off1.toNat ≤ i ∧ i < off1.toNat + 8) → byteArrayRead a1'.data i = byteArrayRead a1Pre.data i) := by
  obtain ⟨h0, h1⟩ : 0 < metas.length ∧ 1 < metas.length := ⟨by omega, by omega⟩
  have h0Sz : (c.acctOrEmpty (metas[0]'h0).key).data.size = 136 := by unfold Chain.acctOrEmpty; rw [hdPre, hdSz]; rfl
  have h1Sz : (c.acctOrEmpty (metas[1]'h1).key).data.size = sz1 := by unfold Chain.acctOrEmpty; rw [ha1Pre, ha1Sz]
  have hSzS := dataSize_eq_of_slot_readU64 (hCpi := defaultCpiHandler) hB hjS hndS hDL_S; have hSzD := dataSize_eq_of_slot_readU64 (hCpi := defaultCpiHandler) hB hjD hndD hDL_D
  let W : UInt64 → Prop := fun x => inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) 136 x ∨
    inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + off1) 8 x ∨ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jSrc) + 64) 65 x ∨
    inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jDst) + 64) 8 x ∨ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jSrc + ABI.accLamportsOffset) 8 x ∨
    inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jDst + ABI.accLamportsOffset) 8 x
  have hNotW_out : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hx hNW =>
    hOut x hx (fun h => hNW (Or.inl h)) (fun h => hNW (Or.inr (Or.inl h))) (fun h => hNW (Or.inr (Or.inr (Or.inl h))))
      (fun h => hNW (Or.inr (Or.inr (Or.inr (Or.inl h))))) (fun h => hNW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))) (fun h => hNW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  have hNotW_hdr : ∀ {q : Nat} (hq : q < metas.length) (hndq : ((txAccSpecs c metas signers)[q]'(by rw [txAccSpecs_length]; exact hq)).isDup = false) {x : UInt64},
      inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) q) x → ¬ W x := fun {q} hq hndq {x} hx hW => by
    rcases hW with h | h | h | h | h | h
    · rw [← u64_add_0 (AccountView.dataPtr _)] at h; exact slot_hdr_not_in_slot df.percProgId hB hq hndq h0 hnd0 (by decide) h0Sz (by decide) hx h
    · exact slot_hdr_not_in_slot df.percProgId hB hq hndq h1 hnd1 hOff1.2 h1Sz (w := 8) (by have : (8 : UInt64).toNat = 8 := rfl; omega) hx h
    · exact slot_hdr_not_in_slot df.percProgId hB hq hndq hjS hndS (by decide) hSzS (by decide) hx h
    · exact slot_hdr_not_in_slot df.percProgId hB hq hndq hjD hndD (by decide) hSzD (by decide) hx h
    · exact slot_hdrOrData_disj_lam (progId := df.percProgId) hB hq hjS hndq hndS (inSlotOwnerDataLen_sub_inSlotHeaderOrData hx) h
    · exact slot_hdrOrData_disj_lam (progId := df.percProgId) hB hq hjD hndq hndD (inSlotOwnerDataLen_sub_inSlotHeaderOrData hx) h
  have hMemHdr : ∀ {q : Nat} (hq : q < metas.length) (hndq : ((txAccSpecs c metas signers)[q]'(by rw [txAccSpecs_length]; exact hq)).isDup = false) x,
      inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) q) x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x :=
    fun hq hndq x hx => hNotW_out x (slot_hdr_self_disj (progId := df.percProgId) hB hq hndq hx).1 (hNotW_hdr hq hndq hx)
  have h0B := acct_size_ne_mkt_pfl (progId := df.percProgId) hB h0 hnd0 h0Sz (by decide) (by decide) fun x hx => hMemHdr h0 hnd0 x (Or.inr hx)
  have hSB := acct_size_ne_mkt_pfl (progId := df.percProgId) hB hjS hndS hSzS (by decide) (by decide) fun x hx => hMemHdr hjS hndS x (Or.inr hx)
  have hDB := acct_size_ne_mkt_pfl (progId := df.percProgId) hB hjD hndD hSzD (by decide) (by decide) fun x hx => hMemHdr hjD hndD x (Or.inr hx)
  obtain ⟨a1', ha1Post, hOwn', hSz', hByte', _, _, _⟩ := slot_read_of_outside hB h1 hnd1 rfl hW1 ha1Pre hNotW_out (fun x hx => hNotW_hdr h1 hnd1 hx)
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1; have hDP1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; omega)
  refine ⟨slot_clean_of_out hB hNotW_out (fun _ hw => by
      rcases hw with h | h | h | h | h | h
      · rw [← u64_add_0 (AccountView.dataPtr _)] at h; exact ⟨0, h0, Or.inl rfl, hnd0, inSpan_sub_inSlotFull (progId := df.percProgId) hB h0 hnd0 h0Sz (by decide) h⟩
      · exact ⟨1, h1, Or.inr (Or.inl rfl), hnd1, inSpan_sub_inSlotFull (progId := df.percProgId) hB h1 hnd1 h1Sz hOff1.1 h⟩
      · exact ⟨jSrc, hjS, Or.inr (Or.inr (Or.inl rfl)), hndS, inSpan_sub_inSlotFull (progId := df.percProgId) hB hjS hndS hSzS (by decide) h⟩
      · exact ⟨jDst, hjD, Or.inr (Or.inr (Or.inr rfl)), hndD, inSpan_sub_inSlotFull (progId := df.percProgId) hB hjD hndD hSzD (by decide) h⟩
      · exact ⟨jSrc, hjS, Or.inr (Or.inr (Or.inl rfl)), hndS, lamports_inSlotFull (serializeTx_slot_info c metas signers ix df.percProgId hB hjS hndS).2.1 h⟩
      · exact ⟨jDst, hjD, Or.inr (Or.inr (Or.inr rfl)), hndD, lamports_inSlotFull (serializeTx_slot_info c metas signers ix df.percProgId hB hjD hndD).2.1 h⟩),
    fun k a hk hne hA => by rcases hk with rfl | rfl | rfl | rfl; exact h0B.1 a hA; exact absurd rfl hne; exact hSB.1 a hA; exact hDB.1 a hA,
    fun k a' hk hne hA' => by rcases hk with rfl | rfl | rfl | rfl; exact h0B.2 a' hA'; exact absurd rfl hne; exact hSB.2 a' hA'; exact hDB.2 a' hA',
    a1', ha1Post, hOwn', hSz'.trans ha1Sz, fun i hi hNot => hByte' i (ha1Sz ▸ hi) fun hW => by
      have hIn1 := inSpan_sub_inSlotFull (progId := df.percProgId) hB h1 hnd1 (off := UInt64.ofNat i) (w := 1) rfl (by rw [h1Sz, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; have : (1 : UInt64).toNat = 1 := rfl; omega)
        ⟨Nat.le_refl _, by rw [u64_add_ofNat_toNat_noWrap (by rw [hDP1]; omega), show (1 : UInt64).toNat = 1 from rfl]; omega⟩
      rcases hW with h | h | h | h | h | h
      · rw [← u64_add_0 (AccountView.dataPtr _)] at h; exact (slot_ne_full_disj (progId := df.percProgId) hB h1 h0 (by omega) hnd1 hnd0 hIn1).2.2 0 136 (by rw [h0Sz]; decide) h
      · unfold inSpan at h; rw [u64_add_ofNat_toNat_noWrap (by rw [hDP1]; omega), u64_add_toNat_noWrap (by rw [hDP1]; omega), show (8 : UInt64).toNat = 8 from rfl] at h; omega
      · exact (slot_ne_full_disj (progId := df.percProgId) hB h1 hjS (Ne.symm _hS1) hnd1 hndS hIn1).2.2 64 65 (by rw [hSzS]; decide) h
      · exact (slot_ne_full_disj (progId := df.percProgId) hB h1 hjD (Ne.symm _hD1) hnd1 hndD hIn1).2.2 64 8 (by rw [hSzD]; decide) h
      · exact (slot_ne_full_disj (progId := df.percProgId) hB h1 hjS (Ne.symm _hS1) hnd1 hndS hIn1).2.1 h
      · exact (slot_ne_full_disj (progId := df.percProgId) hB h1 hjD (Ne.symm _hD1) hnd1 hndD hIn1).2.1 h⟩

private theorem spl7_pfl_of_out {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {mktKey : Pubkey} {pflKeys : List Pubkey} {sPost : SvmState}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys) (hCoh : ChainMktLegCoherent df c mktKey) (hB : AgaveTxBounds c metas signers ix) (hMLen : 7 ≤ metas.length)
    {jSrc jDst : Nat} (hjS : jSrc < metas.length) (hjD : jDst < metas.length) (hNeSD : jSrc ≠ jDst) (hS0 : jSrc ≠ 0) (hS1 : jSrc ≠ 1) (hD0 : jDst ≠ 0) (hD1 : jDst ≠ 1)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; omega)).isDup = false) (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    (hndS : ((txAccSpecs c metas signers)[jSrc]'(by rw [txAccSpecs_length]; exact hjS)).isDup = false) (hndD : ((txAccSpecs c metas signers)[jDst]'(by rw [txAccSpecs_length]; exact hjD)).isDup = false)
    (hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true) {dPre fPre : ChainAcct} (hdPre : c.accts (metas[0]'(by omega)).key = some dPre) (hdSz : dPre.data.size = DexOff.size.toNat)
    (hfPre : c.accts (metas[1]'(by omega)).key = some fPre) (hfLive : isLivePflAcct df.percProgId fPre)
    (hDL_S : (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jSrc + ABI.accDataLenOffset) = 165)
    (hDL_D : (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jDst + ABI.accDataLenOffset) = 165)
    (hOut : Spl7OutMem c metas signers ix df.percProgId sPost jSrc jDst PflOff.capital) :
    ∃ pflKeys', ChainMktPnlSolventInv df (commitTx c metas signers sPost) mktKey pflKeys' ∧ ChainMktLegCoherent df (commitTx c metas signers sPost) mktKey := by
  obtain ⟨hClean, hDPre, hDPost, fPost, hfPost, hOwn', hSz', hByte⟩ := spl7_mem_facts hB hMLen hjS hjD hNeSD hS0 hS1 hD0 hD1 hnd0 hnd1 hndS hndD hW1 hdPre hdSz hfPre hfLive.2.1 ⟨by change PflOff.capital.toNat + 8 ≤ PflOff.size.toNat; decide, by decide⟩ hDL_S hDL_D hOut
  have hB' : ∀ i < 976, ¬ (88 ≤ i ∧ i < 96) → byteArrayRead fPost.data i = byteArrayRead fPre.data i := fun i hi hout => hByte i (by have : PflOff.size.toNat = 976 := rfl; omega) (by have : PflOff.capital.toNat = 88 := rfl; omega)
  refine dirty_onePfl_preserves_pnlSolvent hInv hCoh hB _ hClean (Or.inr (Or.inl rfl)) hfPre hfPost hfLive hOwn' (hSz'.trans hfLive.2.1.symm)
    (Spec.byteArrayReadU32_eq_of_bytes fun j hj => by simpa using hB' j (by omega) (by omega)) (Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => hB' (24 + j) (by omega) (by omega))
    (fun k a hd hne hA => (hDPre k a hd hne hA).2) (fun k a' hd hne hA' => ⟨fun hM _ _ => absurd hM (hDPost k a' hd hne hA').1, (hDPost k a' hd hne hA').2⟩)
    fun idx hi => Or.inl <| pfl_legSlot_eq_of_lt64 fun o ho => by
      have : MAX_LEGS.toNat = 8 := rfl; have : idx * 104 ≤ 7 * 104 := Nat.mul_le_mul_right 104 (by omega)
      unfold legOffNat; rw [show PflOff.headerSize.toNat = 144 from rfl, show PflOff.legStride.toNat = 104 from rfl]; exact hB' _ (by omega) (by omega)

private theorem spl7_mkt_of_out {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {mktKey : Pubkey} {pflKeys : List Pubkey} {sPost : SvmState}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys) (hCoh : ChainMktLegCoherent df c mktKey) (hB : AgaveTxBounds c metas signers ix) (hMLen : 7 ≤ metas.length)
    {jSrc jDst : Nat} (hjS : jSrc < metas.length) (hjD : jDst < metas.length) (hNeSD : jSrc ≠ jDst) (hS0 : jSrc ≠ 0) (hS1 : jSrc ≠ 1) (hD0 : jDst ≠ 0) (hD1 : jDst ≠ 1)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; omega)).isDup = false) (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    (hndS : ((txAccSpecs c metas signers)[jSrc]'(by rw [txAccSpecs_length]; exact hjS)).isDup = false) (hndD : ((txAccSpecs c metas signers)[jDst]'(by rw [txAccSpecs_length]; exact hjD)).isDup = false)
    (hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true) {dPre mPre : ChainAcct} (hdPre : c.accts (metas[0]'(by omega)).key = some dPre) (hdSz : dPre.data.size = DexOff.size.toNat)
    (hmPre : c.accts (metas[1]'(by omega)).key = some mPre) (hmLive : isLiveMktAcct df.percProgId mPre)
    (hDL_S : (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jSrc + ABI.accDataLenOffset) = 165)
    (hDL_D : (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jDst + ABI.accDataLenOffset) = 165)
    {offM : UInt64} (hoffM : offM.toNat + 8 ≤ MktOff.size.toNat) (hNP : offM = 184 ∨ offM = 304 ∨ offM = 400) (hOut : Spl7OutMem c metas signers ix df.percProgId sPost jSrc jDst offM) :
    ∃ pflKeys', ChainMktPnlSolventInv df (commitTx c metas signers sPost) mktKey pflKeys' ∧ ChainMktLegCoherent df (commitTx c metas signers sPost) mktKey := by
  obtain ⟨hClean, hDPre, hDPost, mPost, hmPost, hOwn', hSz', hByte⟩ := spl7_mem_facts hB hMLen hjS hjD hNeSD hS0 hS1 hD0 hD1 hnd0 hnd1 hndS hndD hW1 hdPre hdSz hmPre hmLive.2.1 ⟨hoffM, by rcases hNP with rfl | rfl | rfl <;> decide⟩ hDL_S hDL_D hOut
  refine dirty_oneMkt_preserves_pnlSolvent hInv hCoh hB _ hClean (Or.inr (Or.inl rfl)) hmPre hmPost hmLive hOwn' (hSz'.trans hmLive.2.1.symm)
    (fun i hi hN => hByte i (hmLive.2.1 ▸ hi) fun h => by rcases hNP with rfl | rfl | rfl; exact hN.1 h; exact hN.2.1 h; exact hN.2.2 h) (fun k a hd hne hA => (hDPre k a hd hne hA).2) hDPost

private theorem op_inflow7_common {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {s1 sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hMLen : 7 ≤ metas.length)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; omega)).isDup = false) (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    (hnd4 : ((txAccSpecs c metas signers)[4]'(by rw [txAccSpecs_length]; omega)).isDup = false) (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    (hnd6 : ((txAccSpecs c metas signers)[6]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    (hTok : accKey (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) = splTokenProgId)
    {amt : UInt64} {dec8 : UInt8} (hCpi : CPI.tokenTransferChecked (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) amt dec8 (serializeTx c metas signers ix df.percProgId) = .ok () s1)
    {off1 : UInt64} (hTail : ∀ x : UInt64, ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) 136 x → ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + off1) 8 x → sPost.mem x = s1.mem x) :
    (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) = 165 ∧
    (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset) = 165 ∧
    Spl7OutMem c metas signers ix df.percProgId sPost 3 5 off1 := by
  have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd2; have hI3 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd3
  have hI4 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd4; have hI5 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd5
  have hI6 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd6; have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  obtain ⟨_, _, hDL3, hDL5, hCpiMem⟩ := tokenTransferChecked_any_frame (defaultCpiHandler_satisfies_cpiPolicyAgave df.percProgId) rfl (by change 376 ≤ STACK_MEM_HI.toNat; decide) (by change STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat; omega)
    hI6.1 (by have := hI6.2.1; omega) hTok hI3.1 (by have := hI3.2.1; omega) hI5.1 (by have := hI5.2.1; omega) hI4.1 (by have := hI4.2.1; omega) hI2.1 (by have := hI2.2.1; omega) hCpi
  exact ⟨hDL3, hDL5, fun x hx h0 h1 hS1 hD1 hSL hDL => (hTail x h0 h1).trans (hCpiMem x hx hS1 hD1 hSL hDL)⟩

/-- **Op 6 (`DepositCollateral`)** preserves `ChainMktPnlSolventInv ∧ ChainMktLegCoherent`. -/
theorem op6_depositCollateral_preserves_pnlSolvent
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {mktKey : Pubkey} {pflKeys : List Pubkey} {sPost : SvmState}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys) (hCoh : ChainMktLegCoherent df c mktKey) (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId defaultCpiHandler) = .ok () sPost) :
    ∃ pflKeys', ChainMktPnlSolventInv df (commitTx c metas signers sPost) mktKey pflKeys' ∧ ChainMktLegCoherent df (commitTx c metas signers sPost) mktKey := by
  rw [serializeTxWithCpi_default] at hOk; have hv := hB.valid_input df.percProgId; unfold Program.handleDepositCollateral at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, hP, k⟩
  obtain ⟨rfl, hLen7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2, hnd3, hnd4, hnd5, hnd6⟩ := hv.parseStrict7_ok hP
  have hMLen : 7 ≤ metas.length := by rw [txAccSpecs_length] at hLen7; exact hLen7
  have ⟨_, k⟩ := bind_require_ok k; rcases bind_pureM_ok (pureM_prog_requireSigner _) k with ⟨_, _, k⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, _, k⟩; rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, hWrt1, k⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) k with ⟨_, hChk0, k⟩; rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) k with ⟨_, hChk1, k⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) k with ⟨_, _, k⟩; rcases bind_pureM_ok (pureM_prog_checkDexVaultAndMint _ _ _ _) k with ⟨_, hVM, k⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) k with ⟨_, _, k⟩; have ⟨_, k⟩ := bind_require_ok (bind_loadU64_ok k); have k := bind_loadU8_ok k
  rcases (bind_ok_iff ..).mp k with ⟨_, s1, hCpi, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, s2, hA1, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, s3, hA2, hA3⟩
  obtain ⟨dPre, hdPre, hdLive, hSp0, _, _, _⟩ := Spec.requireDexAcct_ok rfl hB (by omega) hnd0 hChk0
  obtain ⟨fPre, hfPre, hfOwn, hfSz, hfMag, hSp1, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB (by omega) hnd1 (by decide) hChk1
  have hA1F := (addSubU64At_out (isAdd := true) (by have := hSp0.2; have : DexOff.size.toNat = 136 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; omega) hA1).2.2
  have hA2F := (addSubU64At_out (isAdd := true) (by have := hSp0.2; have : DexOff.size.toNat = 136 := rfl; have : DexOff.totalCapital.toNat = 96 := rfl; omega) hA2).2.2
  have hA3F := (addSubU64At_out (isAdd := true) (by have := hSp1.2; have : PflOff.size.toNat = 976 := rfl; have : PflOff.capital.toNat = 88 := rfl; omega) hA3).2.2
  have hSp0V : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) := ⟨hSp0.1, hSp0.2⟩
  obtain ⟨hDL3, hDL5, hOut⟩ := op_inflow7_common hB hMLen hnd2 hnd3 hnd4 hnd5 hnd6 ((prog_checkDexVaultAndMint_ok_iff ..).mp hVM).2.2.2.1 hCpi fun x h0 h1 =>
    (hA3F x h1).trans ((hA2F x (fun h => h0 (hSp0V.inSpan_sub (by decide) h))).trans (hA1F x (fun h => h0 (hSp0V.inSpan_sub (by decide) h))))
  exact spl7_pfl_of_out hInv hCoh hB hMLen (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hnd0 hnd1 hnd3 hnd5 (metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB (by omega) hnd1 ((prog_requireWritable_ok_iff ..).mp hWrt1).1) hdPre hdLive.2.1 hfPre ⟨hfOwn, hfSz, hfMag⟩ hDL3 hDL5 hOut

private theorem checkAllLegsFreshLoop_cpi (fData freshCtx curSlot idx : UInt64) (s s' : SvmState)
    (h : Program.checkAllLegsFreshLoop fData freshCtx curSlot idx true s = .ok () s') : s'.cpiHandler = s.cpiHandler := by
  let P := fun {α : Type} (m : SolanaM α) => ∀ r st st', m st = .ok r st' → st'.cpiHandler = st.cpiHandler
  have hB : ∀ {α β} {m : SolanaM α} {f : α → SolanaM β}, P m → (∀ a, P (f a)) → P (m >>= f) := fun hm hf r st st' h => by rcases (bind_ok_iff ..).mp h with ⟨a, s1, h1, h2⟩; exact (hf a r s1 st' h2).trans (hm a st s1 h1)
  have hPm : ∀ {α} {m : SolanaM α}, PureM m → P m := fun hp r st _ h => congrArg SvmState.cpiHandler (hp st r _ h)
  have hDL : ∀ a, P (AccountView.dataLen a) := fun _ _ _ _ hdl => by unfold AccountView.dataLen rawLoadU64 at hdl; cases hdl; rfl
  have hMd : ∀ a b d, P (Math.mulDiv64 a b d) := fun a b d _ s _ hm => (MathSpecs.mulDiv64_preservesMeta a b d s _ _ hm).2.2.2.2.2.2.2
  have hMdc : ∀ a b d, P (Math.mulDiv64Ceil a b d) := fun a b d _ s _ hm => (MathSpecs.mulDiv64Ceil_preservesMeta a b d s _ _ hm).2.2.2.2.2.2.2
  have hPu : ∀ {α} (v : α), P (pure v) := fun _ _ _ _ h => by cases h; rfl
  have hIt : ∀ {α} {p : Prop} [Decidable p] {a b : SolanaM α}, P a → P b → P (if p then a else b) := fun ha hb r st st' h => by split at h; exact ha r st st' h; exact hb r st st' h
  have hMcs : ∀ a b d, P (Program.mulDiv64CeilSat a b d) := fun _ _ _ => hIt (hPu _) <| hB (hMd _ _ _) fun _ => hIt (hPu _) <| hIt (hIt (hPu _) (hPu _)) (hIt (hPu _) (hPu _))
  have hCmf : ∀ e m b f, P (Program.computeMarginWithFloor e m b f) := fun _ _ _ _ => hIt (hPu _) <| hB (hIt (hPu _) (hB (hMdc _ _ _) fun _ => hMdc _ _ _)) fun _ => hPu _
  have hVerMkt : ∀ lp mkt pid, P (Program.verifyLegFreshAgainstMkt fData lp mkt pid curSlot true) := fun _ _ _ =>
    hB (hPm (pureM_prog_requireKeyEq _ _ _)) fun _ => hB (hDL _) fun _ => hB (hPm (PureM.require _ _)) fun _ => hB (hPm (PureM.loadU32 _ _)) fun _ => hB (hPm (PureM.require _ _)) fun _ =>
    hB (hPm (PureM.loadU8 _ _)) fun _ => hB (hPm (PureM.loadU64 _ _)) fun _ => hB (hPm (PureM.loadU64 _ _)) fun _ => hB (hPm (PureM.loadU8 _ _)) fun _ =>
    hIt (hB (hPm (PureM.require _ _)) fun _ => hB (hPm (PureM.require _ _)) fun _ => hB (hPm (PureM.loadU64 _ _)) fun _ => hB (hPm (PureM.loadU8 _ _)) fun _ =>
      hB (hPm (PureM.require _ _)) fun _ => hB (hPm (PureM.loadU64 _ _)) fun _ => hB (hPm (PureM.loadU64 _ _)) fun _ => hB (hPm (PureM.loadU64 _ _)) fun _ =>
      hB (hPm (PureM.loadU64 _ _)) fun _ => hB (hPm (PureM.loadU64 _ _)) fun _ => hB (hMd _ _ _) fun _ => hB (hCmf _ _ _ _) fun _ => hB (hPm (PureM.loadU64 _ _)) fun _ => hPm (PureM.require _ _))
      (hB (hPm (PureM.require _ _)) fun _ => hB (hPm (PureM.loadU64 _ _)) fun _ => hB (hMcs _ _ _) fun _ => hB (hPm (PureM.loadU64 _ _)) fun _ => hB (hPm (PureM.loadU64 _ _)) fun _ =>
      hB (hPm (PureM.checkedAdd64 _ _)) fun _ => hB (hPm (PureM.loadU64 _ _)) fun _ => hB (hPm (PureM.checkedAdd64 _ _)) fun _ => hPm (PureM.require _ _))
  have hVerCtx : ∀ lp, P (Program.verifyLegMktFresh fData lp freshCtx curSlot true) := fun lp =>
    hB (hPm (PureM.loadU64 _ _)) fun pid => hB (hPm (PureM.loadU64 _ _)) fun mA => hB (hPm (PureM.loadU64 _ _)) fun nA => hB (hPm (PureM.loadU64 _ _)) fun tS => hB (hPm (PureM.loadU64 _ _)) fun _ =>
    let jp2 := fun mf => hB (hPm (PureM.require _ _)) fun _ => hVerMkt lp mf pid
    let jp1 := fun m1 => hIt (hB (hPu m1) jp2) (hIt (hB (hPm (findMktInTrailLoop_pure tS (lp + LegOff.market) _)) jp2) (hB (hPu 0) jp2))
    hIt (hB (hPm (findMktInArrLoop_pure mA (lp + LegOff.market) 0 nA)) jp1) (hB (hPu 0) jp1)
  have hLoop : ∀ (n : Nat) (i : UInt64), (MAX_LEGS - i).toNat = n → P (Program.checkAllLegsFreshLoop fData freshCtx curSlot i true) := by
    intro n; induction n with
    | zero => intro i hn r st st' hL; unfold Program.checkAllLegsFreshLoop at hL; by_cases hge : i ≥ MAX_LEGS; simp only [hge, ↓reduceDIte] at hL; exact hPu () r st st' hL; have hlt := Nat.lt_of_not_ge fun h => hge (UInt64.le_iff_toNat_le.mpr h); rw [u64_sub_toNat_noWrap (by omega)] at hn; omega
    | succ k ih =>
      intro i hn r st st' hL; unfold Program.checkAllLegsFreshLoop at hL; by_cases hge : i ≥ MAX_LEGS; simp only [hge, ↓reduceDIte] at hL; exact hPu () r st st' hL
      simp only [hge, ↓reduceDIte] at hL; have hlt := Nat.lt_of_not_ge fun h => hge (UInt64.le_iff_toNat_le.mpr h)
      have hSub : (MAX_LEGS - (i + 1)).toNat = k := by have : (1 : UInt64).toNat = 1 := rfl; have : MAX_LEGS.toNat = 8 := rfl; have hAdd := u64_add_toNat_noWrap (a := i) (b := 1) (by omega); rw [u64_sub_toNat_noWrap (by omega)] at hn; rw [u64_sub_toNat_noWrap (by omega), hAdd]; omega
      let hNxt := ih (i + 1) hSub
      exact (hB (hPm (PureM.loadU8 _ _)) fun _ => hIt (hB (hPm (PureM.loadU8 _ _)) fun _ => hIt (hB (hPm (PureM.loadU64 _ _)) fun _ => hB (hPm (PureM.require _ _)) fun _ => hIt
        (hB (hPm (PureM.loadU8 _ _)) fun _ => hB (hPm (PureM.loadU64 _ _)) fun _ => hB (hPm (PureM.loadU64 _ _)) fun _ => hB (hPm (PureM.require _ _)) fun _ => hIt (hB (hVerCtx _) fun _ => hNxt) hNxt)
        (hIt (hB (hVerCtx _) fun _ => hNxt) hNxt)) hNxt) hNxt) r st st' hL
  exact hLoop (MAX_LEGS - idx).toNat idx rfl () s s' h

private theorem sC_tok_and_dl_eq {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {sC : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hMLen : 7 ≤ metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; omega)).isDup = false) (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; omega)).isDup = false) (hnd6 : ((txAccSpecs c metas signers)[6]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    {dPre a1Pre : ChainAcct} (hdPre : c.accts (metas[0]'(by omega)).key = some dPre) (hdSz : dPre.data.size = DexOff.size.toNat) (ha1Pre : c.accts (metas[1]'(by omega)).key = some a1Pre)
    {off1 : UInt64} (hOff1 : off1.toNat + 8 ≤ a1Pre.data.size) (hTokPre : accKey (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) = splTokenProgId)
    (hCDiff : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) 136 x → ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + off1) 8 x → sC.mem x = (serializeTx c metas signers ix df.percProgId).mem x) :
    accKey sC (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) = splTokenProgId ∧ ∀ q (hq : q < metas.length), q ≠ 0 → q ≠ 1 → ((txAccSpecs c metas signers)[q]'(by rw [txAccSpecs_length]; exact hq)).isDup = false →
      sC.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) q + ABI.accDataLenOffset) = (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) q + ABI.accDataLenOffset) := by
  have h0Sz : (c.acctOrEmpty (metas[0]'(by omega)).key).data.size = 136 := by unfold Chain.acctOrEmpty; rw [hdPre, hdSz]; rfl
  have h1Sz : (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = a1Pre.data.size := by unfold Chain.acctOrEmpty; rw [ha1Pre]
  have hAgree : ∀ {q : Nat} (hq : q < metas.length), q ≠ 0 → q ≠ 1 → ((txAccSpecs c metas signers)[q]'(by rw [txAccSpecs_length]; exact hq)).isDup = false → ∀ {x : UInt64},
      inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) q) (c.acctOrEmpty (metas[q]'hq).key).data.size x → sC.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun {q} hq hq0 hq1 hndq {x} hx => by
    have hIq := serializeTx_slot_info c metas signers ix df.percProgId hB hq hndq; have hD0 := slot_ne_full_disj (progId := df.percProgId) hB hq (by omega) hq0 hndq hnd0 hx; have hD1 := slot_ne_full_disj (progId := df.percProgId) hB hq (by omega) hq1 hndq hnd1 hx
    exact hCDiff x (by unfold inSlotFull inSpanNat at hx; have := hIq.1; omega) (fun h => by rw [← u64_add_0 (AccountView.dataPtr _)] at h; exact hD0.2.2 0 136 (by rw [h0Sz]; decide) h) (hD1.2.2 off1 8 (by rw [h1Sz]; exact hOff1))
  have hI6 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd6; have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  refine ⟨by unfold accKey at hTokPre ⊢; exact (readPubkey_eq_of_memEqRange (by rw [keyPtr_toNat_of_lt (by have := hI6.2.1; omega)]; have := hI6.2.1; omega)
    fun x hx => hAgree (by omega) (by omega) (by omega) hnd6 (by unfold inSpan at hx; unfold inSlotFull inSpanNat; rw [keyPtr_toNat_of_lt (by have := hI6.2.1; omega)] at hx; have : (32 : UInt64).toNat = 32 := rfl; omega)).trans hTokPre, fun q hq hq0 hq1 hndq => ?_⟩
  have hIq := serializeTx_slot_info c metas signers ix df.percProgId hB hq hndq; have hQ80 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) q) ABI.accDataLenOffset 80 (by have := hIq.2.1; omega)
  exact readU64_eq_of_memEqRange (by rw [hQ80]; have := hIq.2.1; omega) fun x hx => hAgree hq hq0 hq1 hndq (by unfold inSpan at hx; unfold inSlotFull inSpanNat; rw [hQ80] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)

/-- **Op 7 (`WithdrawCollateral`)** preserves `ChainMktPnlSolventInv ∧ ChainMktLegCoherent`. -/
theorem op7_withdrawCollateral_preserves_pnlSolvent
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {mktKey : Pubkey} {pflKeys : List Pubkey} {sPost : SvmState}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys) (hCoh : ChainMktLegCoherent df c mktKey) (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleWithdrawCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId defaultCpiHandler) = .ok () sPost) :
    ∃ pflKeys', ChainMktPnlSolventInv df (commitTx c metas signers sPost) mktKey pflKeys' ∧ ChainMktLegCoherent df (commitTx c metas signers sPost) mktKey := by
  rw [serializeTxWithCpi_default] at hOk; have hv := hB.valid_input df.percProgId; unfold Program.handleWithdrawCollateral at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, hP, k⟩
  obtain ⟨rfl, hLen7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, _, hnd3, hnd4, hnd5, hnd6⟩ := hv.parseStrict7_ok hP
  have hMLen : 7 ≤ metas.length := by rw [txAccSpecs_length] at hLen7; exact hLen7
  have ⟨_, k⟩ := bind_require_ok k; rcases bind_pureM_ok (pureM_prog_requireSigner _) k with ⟨_, _, k⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, _, k⟩; rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, hWrt1, k⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) k with ⟨_, hChk0, k⟩; rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) k with ⟨_, hChk1, k⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) k with ⟨_, _, k⟩; rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) k with ⟨_, _, k⟩
  rcases bind_pureM_ok (pureM_prog_checkDexVaultAndMint _ _ _ _) k with ⟨_, hVM, k⟩; rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) k with ⟨_, _, k⟩
  have ⟨_, k⟩ := bind_require_ok (bind_loadU64_ok k); rcases (bind_ok_iff ..).mp k with ⟨curSlot, sClk, hClk, k⟩
  have hSp0 : StackRoom (serializeTx c metas signers ix df.percProgId) 720 := stackRoom_serializeTx c metas signers ix df.percProgId (by decide)
  have ⟨_, hAccClk, hStClk⟩ := getClockSlot_step curSlot _ sClk (hSp0.mono (by decide)) hClk
  rcases (bind_ok_iff ..).mp k with ⟨nAccs, _, hNA, k⟩; rw [PureM.numAccounts _ _ _ _ hNA] at k; rcases do_if_val_jp_ok k with ⟨_, sTS, hTS, k⟩
  have hsTS : sTS = sClk := by by_cases hgt : (if nAccs > 7 then nAccs - 7 else 0) > 0 <;> simp only [hgt, ↓reduceIte] at hTS; exact PureM.nextCursor _ _ _ _ hTS; exact (pure_ok_iff ..).mp hTS |>.2
  subst sTS; rcases (bind_ok_iff ..).mp k with ⟨fc, _, hAl, k⟩; rw [stackAlloc_ok_iff, show ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 by decide] at hAl; rcases hAl with ⟨rfl, rfl⟩
  have hRoomClk := hStClk.room_after (need := 680) hSp0; have hRCL := hRoomClk.1; have hRCH := hRoomClk.2; have h64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hFcB : (sClk.stackSp - 40).toNat + 40 ≤ STACK_MEM_HI.toNat ∧ 640 ≤ (sClk.stackSp - 40).toNat := by have h40 : (40 : UInt64).toNat = 40 := rfl; rw [u64_sub_toNat_noWrap (by omega), h40]; exact ⟨by omega, by omega⟩
  have hStep5 : ∀ {o v : UInt64} {st st' : SvmState}, o.toNat + 8 ≤ 40 → storeU64 (sClk.stackSp - 40) o v st = .ok () st' → AccMemUnchanged st st' ∧ st'.stackSp = st.stackSp ∧ st'.cpiHandler = st.cpiHandler := fun {o v st st'} ho h => by
    rw [storeU64_ok_iff] at h; subst st'; have hAdd := u64_add_toNat_noWrap (a := sClk.stackSp - 40) (b := o) (by have := hFcB.1; omega)
    exact ⟨fun x hx => mem_writeU64_outside_span _ _ x v (by have := hFcB.1; omega) fun hin => hx (by unfold inSpan at hin; rw [hAdd, show (8 : UInt64).toNat = 8 from rfl] at hin; omega), rfl, rfl⟩
  rcases (bind_ok_iff ..).mp k with ⟨_, s0, hw0, k⟩; have ⟨a0, sp0, cp0⟩ := hStep5 (by decide) hw0
  rcases (bind_ok_iff ..).mp k with ⟨_, s1, hw1, k⟩; have ⟨a1, sp1, cp1⟩ := hStep5 (by decide) hw1
  rcases (bind_ok_iff ..).mp k with ⟨_, s2, hw2, k⟩; have ⟨a2, sp2, cp2⟩ := hStep5 (by decide) hw2
  rcases (bind_ok_iff ..).mp k with ⟨_, s3, hw3, k⟩; have ⟨a3, sp3, cp3⟩ := hStep5 (by decide) hw3
  rcases (bind_ok_iff ..).mp k with ⟨_, sW4, hw4, k⟩; have ⟨a4, sp4, cp4⟩ := hStep5 (by decide) hw4
  rcases (bind_ok_iff ..).mp k with ⟨_, sMid, hLoop, k⟩
  have hSpFr : StackRoom sW4 640 := ⟨by rw [sp4, sp3, sp2, sp1, sp0]; exact hFcB.2, by rw [sp4, sp3, sp2, sp1, sp0]; dsimp only; omega⟩
  have ⟨hAccLoop, hStLoop⟩ := kernel_checkAllLegsFreshLoop_spec _ _ curSlot 0 true _ sMid (hSpFr.mono (by decide)) hLoop
  have hAccMid := (hAccClk.trans ((((a0.trans a1).trans a2).trans a3).trans a4)).trans hAccLoop; have hSpMid := hStLoop.room_after (need := 448) hSpFr
  have hMidH : sMid.cpiHandler = defaultCpiHandler := (checkAllLegsFreshLoop_cpi _ _ _ _ _ _ hLoop).trans (by rw [cp4, cp3, cp2, cp1, cp0]; exact getClockSlot_cpi hClk)
  have k := bind_loadU64_ok k; rcases bind_pureM_ok (PureM.checkedSub64 _ _ _) k with ⟨_, _, k⟩; have k := bind_loadU64_ok k
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) k with ⟨_, _, k⟩; have k := bind_loadU64_ok k; have ⟨_, k⟩ := bind_require_ok k
  rcases (bind_ok_iff ..).mp k with ⟨_, sA, hWCap, k⟩; rw [storeU64_ok_iff] at hWCap
  rcases (bind_ok_iff ..).mp k with ⟨_, sB, hSub1, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, sC, hSub2, k⟩; have k := bind_loadU8_ok k; have k := bind_loadU8_ok k
  obtain ⟨dPre, hdPre, hdLive, hSp0V, _, _, _⟩ := Spec.requireDexAcct_ok rfl hB (by omega) hnd0 hChk0
  obtain ⟨fPre, hfPre, hfOwn, hfSz, hfMag, hSp1V, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB (by omega) hnd1 (by decide) hChk1
  have hSp0VS : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) := ⟨hSp0V.1, hSp0V.2⟩
  have hSp1VS : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) := ⟨hSp1V.1, hSp1V.2⟩
  have hSB := addSubU64At_out (isAdd := false) (by have := hSp0V.2; have : DexOff.size.toNat = 136 := rfl; have : DexOff.totalCapital.toNat = 96 := rfl; omega) hSub1
  have hSC := addSubU64At_out (isAdd := false) (by have := hSp0V.2; have : DexOff.size.toNat = 136 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; omega) hSub2
  have hCDiff : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) 136 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + PflOff.capital) 8 x → sC.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x _ h0 h1 =>
    (by rw [hSC.2.2 x (fun h => h0 (hSp0VS.inSpan_sub (by decide) h)), hSB.2.2 x (fun h => h0 (hSp0VS.inSpan_sub (by decide) h)), hWCap]
        exact mem_writeU64_outside_span _ _ x _ (hSp1VS.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1 h1 : sC.mem x = sMid.mem x).trans
      (hAccMid x (fun hlt => by have := stack_le_accLo; omega))
  obtain ⟨hTokC, hC_Eq⟩ := sC_tok_and_dl_eq hB hMLen hnd0 hnd1 hnd6 hdPre hdLive.2.1 hfPre (by rw [hfSz]; change PflOff.capital.toNat + 8 ≤ PflOff.size.toNat; decide) ((prog_checkDexVaultAndMint_ok_iff ..).mp hVM).2.2.2.1 hCDiff
  have hI3 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd3; have hI4 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd4
  have hI5 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd5; have hI6 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd6; have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  obtain ⟨_, _, hDL5, hDL3, hCpiMem⟩ := tokenTransferCheckedSigned_any_frame (defaultCpiHandler_satisfies_cpiPolicyAgave df.percProgId)
    (by rw [hSC.2.1, hSB.2.1, hWCap]; exact hMidH) (by rw [hSC.1, hSB.1, hWCap]; exact hSpMid.1) (by rw [hSC.1, hSB.1, hWCap]; exact hSpMid.2)
    hI6.1 (by have := hI6.2.1; omega) hTokC hI5.1 (by have := hI5.2.1; omega) hI3.1 (by have := hI3.2.1; omega) hI4.1 (by have := hI4.2.1; omega) hI5.1 (by have := hI5.2.1; omega) k
  exact spl7_pfl_of_out hInv hCoh hB hMLen (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hnd0 hnd1 hnd5 hnd3
    (metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB (by omega) hnd1 ((prog_requireWritable_ok_iff ..).mp hWrt1).1)
    hdPre hdLive.2.1 hfPre ⟨hfOwn, hfSz, hfMag⟩ ((hC_Eq 5 (by omega) (by omega) (by omega) hnd5).symm.trans hDL5) ((hC_Eq 3 (by omega) (by omega) (by omega) hnd3).symm.trans hDL3)
    fun x hx h0 h1 hS1 hD1 hSL hDL => (hCpiMem x hx hS1 hD1 hSL hDL).trans (hCDiff x hx h0 h1)

private theorem op_inflow7_mkt_handler {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {mktKey : Pubkey} {pflKeys : List Pubkey} {sPost : SvmState}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys) (hCoh : ChainMktLegCoherent df c mktKey) (hB : AgaveTxBounds c metas signers ix) {offM oD1 oD2 : UInt64}
    (hoffM : offM.toNat + 8 ≤ MktOff.size.toNat) (hNP : offM = 184 ∨ offM = 304 ∨ offM = 400) (hoD1 : oD1.toNat + 8 ≤ DexOff.size.toNat) (hoD2 : oD2.toNat + 8 ≤ DexOff.size.toNat)
    (hOk : (do
      let (dex, mkt, depositor, srcTok, mint, vaultPda, tokProg, ixS, progId) ← parseStrict7 ACC_MEM_LO PErr.aliasedAccounts
      SolanaM.require (ixS.len >= 9) Err.invalidInstructionData; Program.requireSigner depositor; Program.requireWritable dex; Program.requireWritable mkt
      Program.requireWritable srcTok; Program.requireWritable vaultPda; Program.checkOwnedMagic dex progId DexOff.size MAGIC_DEX; Program.checkOwnedMagic mkt progId MktOff.size MAGIC_MARKET
      let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt
      Program.requireKeyEq (AccountView.keyPtr dex) (mData + MktOff.dex) PErr.dexMismatch; Program.checkDexVaultAndMint dData mint vaultPda tokProg
      Program.requireKeyNe (AccountView.keyPtr srcTok) (AccountView.keyPtr vaultPda) PErr.aliasedAccounts
      let st ← loadU8 mData MktOff.status; SolanaM.require (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus
      let amount ← loadU64 ixS.ptr 1; SolanaM.require (amount > 0) PErr.invalidParams; let dec ← loadU8 dData DexOff.decimals
      CPI.tokenTransferChecked tokProg srcTok mint vaultPda depositor amount dec; Program.addU64At mData offM amount; Program.addU64At dData oD1 amount; Program.addU64At dData oD2 amount) (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ∃ pflKeys', ChainMktPnlSolventInv df (commitTx c metas signers sPost) mktKey pflKeys' ∧ ChainMktLegCoherent df (commitTx c metas signers sPost) mktKey := by
  have hv := hB.valid_input df.percProgId; rcases (bind_ok_iff ..).mp hOk with ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, hP, k⟩
  obtain ⟨rfl, hLen7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2, hnd3, hnd4, hnd5, hnd6⟩ := hv.parseStrict7_ok hP
  have hMLen : 7 ≤ metas.length := by rw [txAccSpecs_length] at hLen7; exact hLen7
  have ⟨_, k⟩ := bind_require_ok k; rcases bind_pureM_ok (pureM_prog_requireSigner _) k with ⟨_, _, k⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, _, k⟩; rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, hWrt1, k⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, _, k⟩; rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, _, k⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) k with ⟨_, hChk0, k⟩; rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) k with ⟨_, hChk1, k⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) k with ⟨_, _, k⟩; rcases bind_pureM_ok (pureM_prog_checkDexVaultAndMint _ _ _ _) k with ⟨_, hVM, k⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) k with ⟨_, _, k⟩; have ⟨_, k⟩ := bind_require_ok (bind_loadU8_ok k); have ⟨_, k⟩ := bind_require_ok (bind_loadU64_ok k); have k := bind_loadU8_ok k
  rcases (bind_ok_iff ..).mp k with ⟨_, s1, hCpi, k⟩
  obtain ⟨dPre, hdPre, hdLive, hSp0, _, _, _⟩ := Spec.requireDexAcct_ok rfl hB (by omega) hnd0 hChk0
  obtain ⟨mPre, hmPre, hmOwn, hmSz, hmMag, hSp1, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB (by omega) hnd1 (by decide) hChk1
  rcases (bind_ok_iff ..).mp k with ⟨_, s2, hA1, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, s3, hA2, hA3⟩
  have hA1F := (addSubU64At_out (isAdd := true) (by have := hSp1.2; have : MktOff.size.toNat = 464 := rfl; omega) hA1).2.2
  have hA2F := (addSubU64At_out (isAdd := true) (by have := hSp0.2; have : DexOff.size.toNat = 136 := rfl; omega) hA2).2.2
  have hA3F := (addSubU64At_out (isAdd := true) (by have := hSp0.2; have : DexOff.size.toNat = 136 := rfl; omega) hA3).2.2
  have hSp0V : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) := ⟨hSp0.1, hSp0.2⟩
  obtain ⟨hDL3, hDL5, hOut⟩ := op_inflow7_common hB hMLen hnd2 hnd3 hnd4 hnd5 hnd6 ((prog_checkDexVaultAndMint_ok_iff ..).mp hVM).2.2.2.1 hCpi fun x h0 h1 =>
    (hA3F x (fun h => h0 (hSp0V.inSpan_sub hoD2 h))).trans ((hA2F x (fun h => h0 (hSp0V.inSpan_sub hoD1 h))).trans (hA1F x h1))
  exact spl7_mkt_of_out hInv hCoh hB hMLen (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hnd0 hnd1 hnd3 hnd5
    (metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB (by omega) hnd1 ((prog_requireWritable_ok_iff ..).mp hWrt1).1) hdPre hdLive.2.1 hmPre ⟨hmOwn, hmSz, hmMag⟩ hDL3 hDL5 hoffM hNP hOut

/-- **Op 8 (`DepositInsurance`)** preserves `ChainMktPnlSolventInv ∧ ChainMktLegCoherent`. -/
theorem op8_depositInsurance_preserves_pnlSolvent {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {mktKey : Pubkey} {pflKeys : List Pubkey} {sPost : SvmState}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys) (hCoh : ChainMktLegCoherent df c mktKey) (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleDepositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId defaultCpiHandler) = .ok () sPost) :
    ∃ pflKeys', ChainMktPnlSolventInv df (commitTx c metas signers sPost) mktKey pflKeys' ∧ ChainMktLegCoherent df (commitTx c metas signers sPost) mktKey := by
  rw [serializeTxWithCpi_default] at hOk; unfold Program.handleDepositInsurance at hOk
  exact op_inflow7_mkt_handler hInv hCoh hB (offM := MktOff.insurance) (oD1 := DexOff.totalInsurance) (oD2 := DexOff.vaultBalance) (by decide) (Or.inl rfl) (by decide) (by decide) hOk

/-- **Op 24 (`DepositBuffer`)** preserves `ChainMktPnlSolventInv ∧ ChainMktLegCoherent`. -/
theorem op24_depositBuffer_preserves_pnlSolvent {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {mktKey : Pubkey} {pflKeys : List Pubkey} {sPost : SvmState}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys) (hCoh : ChainMktLegCoherent df c mktKey) (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId defaultCpiHandler) = .ok () sPost) :
    ∃ pflKeys', ChainMktPnlSolventInv df (commitTx c metas signers sPost) mktKey pflKeys' ∧ ChainMktLegCoherent df (commitTx c metas signers sPost) mktKey := by
  rw [serializeTxWithCpi_default] at hOk; unfold Program.handleDepositBuffer at hOk
  exact op_inflow7_mkt_handler hInv hCoh hB (offM := MktOff.buffer) (oD1 := DexOff.totalBuffer) (oD2 := DexOff.vaultBalance) (by decide) (Or.inr (Or.inr rfl)) (by decide) (by decide) hOk

private theorem op_outflow7_mkt {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {mktKey : Pubkey} {pflKeys : List Pubkey} {hCpi : VerifyCpiHandler}
    (hPol : CpiPolicyAgave df.percProgId hCpi) (hInv : ChainMktPnlSolventInv df c mktKey pflKeys) (hCoh : ChainMktLegCoherent df c mktKey) (hB : AgaveTxBounds c metas signers ix) (hMLen : 7 ≤ metas.length)
    {jSrc jDst jMint jAuth : Nat} (hjS : jSrc < metas.length) (hjD : jDst < metas.length) (hjM : jMint < metas.length) (hjA : jAuth < metas.length)
    (hNeSD : jSrc ≠ jDst) (hS0 : jSrc ≠ 0) (hS1 : jSrc ≠ 1) (hD0 : jDst ≠ 0) (hD1 : jDst ≠ 1)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; omega)).isDup = false) (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    (hndS : ((txAccSpecs c metas signers)[jSrc]'(by rw [txAccSpecs_length]; exact hjS)).isDup = false) (hndD : ((txAccSpecs c metas signers)[jDst]'(by rw [txAccSpecs_length]; exact hjD)).isDup = false)
    (hndM : ((txAccSpecs c metas signers)[jMint]'(by rw [txAccSpecs_length]; exact hjM)).isDup = false) (hndA : ((txAccSpecs c metas signers)[jAuth]'(by rw [txAccSpecs_length]; exact hjA)).isDup = false)
    (hnd6 : ((txAccSpecs c metas signers)[6]'(by rw [txAccSpecs_length]; omega)).isDup = false) (hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true)
    (hChk0 : Program.checkOwnedMagic (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) DexOff.size MAGIC_DEX (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () (serializeTxWithCpi c metas signers ix df.percProgId hCpi))
    (hChk1 : Program.checkOwnedMagic (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) MktOff.size MAGIC_MARKET (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () (serializeTxWithCpi c metas signers ix df.percProgId hCpi))
    {offM oD1 oD2 amt : UInt64} {sPost : SvmState} (hoffM : offM.toNat + 8 ≤ MktOff.size.toNat) (hNP : offM = 184 ∨ offM = 304 ∨ offM = 400) (hoD1 : oD1.toNat + 8 ≤ DexOff.size.toNat) (hoD2 : oD2.toNat + 8 ≤ DexOff.size.toNat)
    (hTokPre : accKey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) = splTokenProgId)
    (hOkTail : (do Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) offM amt
                   Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) oD1 amt; Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) oD2 amt
                   let dec ← loadU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.decimals; let bump ← loadU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.vaultBump
                   CPI.tokenTransferCheckedSigned (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jSrc) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jMint)
                     (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jDst) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jAuth) amt dec TAG_DEX_VAULT (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) bump)
                   (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    ∃ pflKeys', ChainMktPnlSolventInv df (commitTx c metas signers sPost) mktKey pflKeys' ∧ ChainMktLegCoherent df (commitTx c metas signers sPost) mktKey := by
  obtain ⟨dPre, hdPre, hdLive, hSp0, _, _, _⟩ := Spec.requireDexAcct_ok rfl hB (by omega) hnd0 (checkOwnedMagic_withCpi_eq hChk0)
  obtain ⟨mPre, hmPre, hmOwn, hmSz, hmMag, hSp1, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB (by omega) hnd1 (by decide) (checkOwnedMagic_withCpi_eq hChk1)
  have hSp0V : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) := ⟨hSp0.1, hSp0.2⟩
  rcases (bind_ok_iff ..).mp hOkTail with ⟨_, sA, hSA, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, sB, hSB, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, sC, hSC, k⟩; have k := bind_loadU8_ok k; have k := bind_loadU8_ok k
  have hSAF := addSubU64At_out (isAdd := false) (by have := hSp1.2; have : MktOff.size.toNat = 464 := rfl; omega) hSA
  have hSBF := addSubU64At_out (isAdd := false) (by have := hSp0.2; have : DexOff.size.toNat = 136 := rfl; omega) hSB
  have hSCF := addSubU64At_out (isAdd := false) (by have := hSp0.2; have : DexOff.size.toNat = 136 := rfl; omega) hSC
  have hCDiff : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) 136 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + offM) 8 x → sC.mem x = (serializeTx c metas signers ix df.percProgId).mem x :=
    fun x _ h0 h1 => by rw [hSCF.2.2 x (fun h => h0 (hSp0V.inSpan_sub hoD2 h)), hSBF.2.2 x (fun h => h0 (hSp0V.inSpan_sub hoD1 h)), hSAF.2.2 x h1]; rfl
  obtain ⟨hTokC, hC_Eq⟩ := sC_tok_and_dl_eq hB hMLen hnd0 hnd1 hnd6 hdPre hdLive.2.1 hmPre (by rw [hmSz]; exact hoffM) (by unfold accKey at hTokPre ⊢; rw [serializeTxWithCpi_readPubkey] at hTokPre; exact hTokPre) hCDiff
  have hI6 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd6; have hIM := serializeTx_slot_info c metas signers ix df.percProgId hB hjM hndM
  have hIA := serializeTx_slot_info c metas signers ix df.percProgId hB hjA hndA; have hIS := serializeTx_slot_info c metas signers ix df.percProgId hB hjS hndS
  have hID := serializeTx_slot_info c metas signers ix df.percProgId hB hjD hndD; have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  obtain ⟨_, _, hDLS, hDLD, hCpiMem⟩ := tokenTransferCheckedSigned_any_frame hPol (by rw [hSCF.2.1, hSBF.2.1, hSAF.2.1]; rfl) (by rw [hSCF.1, hSBF.1, hSAF.1]; change 448 ≤ STACK_MEM_HI.toNat; decide) (by rw [hSCF.1, hSBF.1, hSAF.1]; change STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat; omega)
    hI6.1 (by have := hI6.2.1; omega) hTokC hIS.1 (by have := hIS.2.1; omega) hID.1 (by have := hID.2.1; omega) hIM.1 (by have := hIM.2.1; omega) hIA.1 (by have := hIA.2.1; omega) k
  exact spl7_mkt_of_out hInv hCoh hB hMLen hjS hjD hNeSD hS0 hS1 hD0 hD1 hnd0 hnd1 hndS hndD hW1 hdPre hdLive.2.1 hmPre ⟨hmOwn, hmSz, hmMag⟩
    ((hC_Eq jSrc hjS hS0 hS1 hndS).symm.trans hDLS) ((hC_Eq jDst hjD hD0 hD1 hndD).symm.trans hDLD) hoffM hNP fun x hx h0 h1 hS1' hD1' hSL hDL => (hCpiMem x hx hS1' hD1' hSL hDL).trans (hCDiff x hx h0 h1)

private theorem op_withdraw7_mkt_handler {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {mktKey : Pubkey} {pflKeys : List Pubkey} {sPost : SvmState}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys) (hCoh : ChainMktLegCoherent df c mktKey) (hB : AgaveTxBounds c metas signers ix) {authOff offM oD1 oD2 : UInt64}
    (hoffM : offM.toNat + 8 ≤ MktOff.size.toNat) (hNP : offM = 184 ∨ offM = 304 ∨ offM = 400) (hoD1 : oD1.toNat + 8 ≤ DexOff.size.toNat) (hoD2 : oD2.toNat + 8 ≤ DexOff.size.toNat)
    (hOk : (do
      let (dex, mkt, auth, destTok, mint, vaultPda, tokProg, ixS, progId) ← parseStrict7 ACC_MEM_LO PErr.aliasedAccounts
      SolanaM.require (ixS.len >= 9) Err.invalidInstructionData; Program.requireSigner auth; Program.requireWritable dex; Program.requireWritable mkt
      Program.requireWritable destTok; Program.requireWritable vaultPda; Program.checkOwnedMagic dex progId DexOff.size MAGIC_DEX; Program.checkOwnedMagic mkt progId MktOff.size MAGIC_MARKET
      let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt
      Program.requireKeyEq (AccountView.keyPtr dex) (mData + MktOff.dex) PErr.dexMismatch; SolanaM.require (!(← Program.pubkeyIsZero (mData + authOff))) PErr.unauthorized
      Program.requireKeyEq (AccountView.keyPtr auth) (mData + authOff) PErr.unauthorized; Program.checkDexVaultAndMint dData mint vaultPda tokProg
      Program.requireKeyNe (AccountView.keyPtr destTok) (AccountView.keyPtr vaultPda) PErr.aliasedAccounts
      let amount ← loadU64 ixS.ptr 1; SolanaM.require (amount > 0) PErr.invalidParams; let cur ← loadU64 mData offM; SolanaM.require (amount <= cur) PErr.insufficientFunds
      Program.subU64At mData offM amount; Program.subU64At dData oD1 amount; Program.subU64At dData oD2 amount
      let dec ← loadU8 dData DexOff.decimals; let bump ← loadU8 dData DexOff.vaultBump
      CPI.tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda amount dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump)
      (serializeTxWithCpi c metas signers ix df.percProgId defaultCpiHandler) = .ok () sPost) :
    ∃ pflKeys', ChainMktPnlSolventInv df (commitTx c metas signers sPost) mktKey pflKeys' ∧ ChainMktLegCoherent df (commitTx c metas signers sPost) mktKey := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix df.percProgId defaultCpiHandler hB; rcases (bind_ok_iff ..).mp hOk with ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, hP, k⟩
  obtain ⟨rfl, hLen7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, _, hnd3, hnd4, hnd5, hnd6⟩ := hv.parseStrict7_ok hP; have hMLen : 7 ≤ metas.length := by rw [txAccSpecs_length] at hLen7; exact hLen7
  have ⟨_, k⟩ := bind_require_ok k; rcases bind_pureM_ok (pureM_prog_requireSigner _) k with ⟨_, _, k⟩; rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, _, k⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, hWrt1, k⟩; rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, _, k⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, _, k⟩; rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) k with ⟨_, hChk0, k⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) k with ⟨_, hChk1, k⟩; rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) k with ⟨_, _, k⟩
  rcases bind_pureM_ok (pureM_prog_pubkeyIsZero _) k with ⟨_, _, k⟩; have ⟨_, k⟩ := bind_require_ok k; rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) k with ⟨_, _, k⟩
  rcases bind_pureM_ok (pureM_prog_checkDexVaultAndMint _ _ _ _) k with ⟨_, hVM, k⟩; rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) k with ⟨_, _, k⟩
  have k := bind_loadU64_ok k; have ⟨_, k⟩ := bind_require_ok k; have k := bind_loadU64_ok k; have ⟨_, k⟩ := bind_require_ok k
  exact op_outflow7_mkt (defaultCpiHandler_satisfies_cpiPolicyAgave df.percProgId) hInv hCoh hB hMLen (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hnd0 hnd1 hnd5 hnd3 hnd4 hnd5 hnd6 (metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB (by omega) hnd1 ((prog_requireWritable_ok_iff ..).mp hWrt1).1) hChk0 hChk1 hoffM hNP hoD1 hoD2 ((prog_checkDexVaultAndMint_ok_iff ..).mp hVM).2.2.2.1 k

/-- **Op 9 (`WithdrawInsurance`)** preserves `ChainMktPnlSolventInv ∧ ChainMktLegCoherent`. -/
theorem op9_withdrawInsurance_preserves_pnlSolvent {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {mktKey : Pubkey} {pflKeys : List Pubkey} {sPost : SvmState}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys) (hCoh : ChainMktLegCoherent df c mktKey) (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleWithdrawInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId defaultCpiHandler) = .ok () sPost) :
    ∃ pflKeys', ChainMktPnlSolventInv df (commitTx c metas signers sPost) mktKey pflKeys' ∧ ChainMktLegCoherent df (commitTx c metas signers sPost) mktKey := by
  unfold Program.handleWithdrawInsurance at hOk; exact op_withdraw7_mkt_handler hInv hCoh hB (authOff := MktOff.insuranceAuth) (offM := MktOff.insurance) (oD1 := DexOff.totalInsurance) (oD2 := DexOff.vaultBalance) (by decide) (Or.inl rfl) (by decide) (by decide) hOk

/-- **Op 25 (`WithdrawBuffer`)** preserves `ChainMktPnlSolventInv ∧ ChainMktLegCoherent`. -/
theorem op25_withdrawBuffer_preserves_pnlSolvent {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {mktKey : Pubkey} {pflKeys : List Pubkey} {sPost : SvmState}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys) (hCoh : ChainMktLegCoherent df c mktKey) (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleWithdrawBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId defaultCpiHandler) = .ok () sPost) :
    ∃ pflKeys', ChainMktPnlSolventInv df (commitTx c metas signers sPost) mktKey pflKeys' ∧ ChainMktLegCoherent df (commitTx c metas signers sPost) mktKey := by
  unfold Program.handleWithdrawBuffer at hOk; exact op_withdraw7_mkt_handler hInv hCoh hB (authOff := MktOff.bufferAuth) (offM := MktOff.buffer) (oD1 := DexOff.totalBuffer) (oD2 := DexOff.vaultBalance) (by decide) (Or.inr (Or.inr rfl)) (by decide) (by decide) hOk

/-- **Op 21 (`ClaimReward`)** preserves `ChainMktPnlSolventInv ∧ ChainMktLegCoherent`. -/
theorem op21_claimReward_preserves_pnlSolvent {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {mktKey : Pubkey} {pflKeys : List Pubkey} {sPost : SvmState} {hCpi : VerifyCpiHandler}
    (hPol : CpiPolicyAgave df.percProgId hCpi) (hInv : ChainMktPnlSolventInv df c mktKey pflKeys) (hCoh : ChainMktLegCoherent df c mktKey) (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleClaimReward ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    ∃ pflKeys', ChainMktPnlSolventInv df (commitTx c metas signers sPost) mktKey pflKeys' ∧ ChainMktLegCoherent df (commitTx c metas signers sPost) mktKey := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix df.percProgId hCpi hB; unfold Program.handleClaimReward at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, hP, k⟩
  obtain ⟨rfl, hLen7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, _, hnd3, hnd4, hnd5, hnd6⟩ := hv.parseStrict7_ok hP; have hMLen : 7 ≤ metas.length := by rw [txAccSpecs_length] at hLen7; exact hLen7
  have ⟨_, k⟩ := bind_require_ok k; rcases bind_pureM_ok (pureM_prog_requireSigner _) k with ⟨_, _, k⟩; rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, _, k⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, hWrt1, k⟩; rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, _, k⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, _, k⟩; rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) k with ⟨_, hChk0, k⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) k with ⟨_, hChk1, k⟩; rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) k with ⟨_, _, k⟩
  rcases bind_pureM_ok (pureM_prog_checkDexVaultAndMint _ _ _ _) k with ⟨_, hVM, k⟩; rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) k with ⟨_, _, k⟩
  rcases bind_pureM_ok (pureM_prog_pubkeyIsZero _) k with ⟨_, _, k⟩; have ⟨_, k⟩ := bind_require_ok k; rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) k with ⟨_, _, k⟩
  have k := bind_loadU64_ok k; have k := bind_loadU64_ok k; have ⟨_, k⟩ := bind_require_ok k
  exact op_outflow7_mkt hPol hInv hCoh hB hMLen (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hnd0 hnd1 hnd4 hnd5 hnd3 hnd4 hnd6 (metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB (by omega) hnd1 ((prog_requireWritable_ok_iff ..).mp hWrt1).1)
    hChk0 hChk1 (offM := MktOff.rewardAccrued) (oD1 := DexOff.totalRewards) (oD2 := DexOff.vaultBalance) (by decide) (Or.inr (Or.inl rfl)) (by decide) (by decide) ((prog_checkDexVaultAndMint_ok_iff ..).mp hVM).2.2.2.1 k

/-! ===========================================================================
    SECTION 3: GENESIS, LIFECYCLE INIT & CLOSE-OUT (Ops `0, 2, 5`)
    =========================================================================== -/

private theorem magic_mkt_ne_pfl : MAGIC_MARKET ≠ MAGIC_PORTFOLIO := by decide

private theorem not_live_of_magic0 (progId : Pubkey) {a : ChainAcct} (h : acctMagic a = 0) :
    ¬ isLiveDexAcct progId a ∧ ¬ isLiveMktAcct progId a ∧ ¬ isLivePflAcct progId a ∧ ¬ isClosedAcct progId a :=
  ⟨fun hL => absurd (h.symm.trans hL.2.2) (by decide), fun hL => absurd (h.symm.trans hL.2.2) (by decide),
   fun hL => absurd (h.symm.trans hL.2.2) (by decide), fun hL => absurd (h.symm.trans hL.2.2) (by decide)⟩

private theorem prog_checkFreshAccount_ok_iff (acc : AccountView) (progId exactLen : UInt64) (s s' : SvmState) :
    Program.checkFreshAccount acc progId exactLen s = .ok () s' ↔
      s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0 ∧ accOwner s acc = readPubkey s progId ∧
      s.readU64 (acc + ABI.accDataLenOffset) = exactLen ∧ s.readU32 (AccountView.dataPtr acc + 0) = 0 ∧ s' = s := by
  unfold Program.checkFreshAccount AccountView.dataLen; constructor
  · intro h; rcases (bind_ok_iff ..).mp h with ⟨⟨⟩, _, h1, k1⟩; rcases (prog_requireWritable_ok_iff ..).mp h1 with ⟨hW, rfl⟩
    rcases (bind_ok_iff ..).mp k1 with ⟨⟨⟩, _, h2, k2⟩; rcases (prog_requireKeyEq_ok_iff ..).mp h2 with ⟨hOwn, rfl⟩
    simp only [bind_ok_iff, rawLoadU64_ok_iff, loadU32_ok_iff, require_ok_iff, beq_iff_eq] at k2
    rcases k2 with ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨hLen, rfl⟩, _, _, ⟨rfl, rfl⟩, hMag, rfl⟩; exact ⟨hW, hOwn, hLen, hMag, rfl⟩
  · rintro ⟨hW, hOwn, hLen, hMag, rfl⟩
    refine (bind_ok_iff ..).mpr ⟨(), _, (prog_requireWritable_ok_iff ..).mpr ⟨hW, rfl⟩, (bind_ok_iff ..).mpr ⟨(), _, (prog_requireKeyEq_ok_iff ..).mpr ⟨hOwn, rfl⟩, ?_⟩⟩
    simp only [bind_ok_iff, rawLoadU64_ok_iff, loadU32_ok_iff, require_ok_iff, beq_iff_eq]; exact ⟨_, _, ⟨rfl, rfl⟩, (), _, ⟨hLen, rfl⟩, _, _, ⟨rfl, rfl⟩, hMag, rfl⟩

private theorem prog_checkSysProg_ok_iff (sysProg : AccountView) (s s' : SvmState) :
    Program.checkSysProg sysProg s = .ok () s' ↔ accKey s sysProg = Pubkey.zero ∧ s' = s := by
  unfold Program.checkSysProg accKey; rw [bind_ok_iff]; simp only [prog_pubkeyIsZero_ok_iff, require_ok_iff]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, h0, rfl⟩; exact ⟨of_decide_eq_true h0, rfl⟩
  · rintro ⟨h0, rfl⟩; exact ⟨_, _, ⟨rfl, rfl⟩, decide_eq_true h0, rfl⟩

private theorem pureM_prog_checkFreshAccount (acc : AccountView) (progId exactLen : UInt64) : PureM (Program.checkFreshAccount acc progId exactLen) :=
  fun _ _ _ h => ((prog_checkFreshAccount_ok_iff ..).mp h).2.2.2.2
private theorem pureM_prog_checkSysProg (sysProg : AccountView) : PureM (Program.checkSysProg sysProg) :=
  fun _ _ _ h => ((prog_checkSysProg_ok_iff ..).mp h).2

private theorem slot_checked_fresh4 {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {i : Nat} (hi : i < metas.length) (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    {exactLen : UInt64} (hLenGe4 : 4 ≤ exactLen.toNat) (hChk : Program.checkFreshAccount (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) exactLen (serializeTx c metas signers ix progId) = .ok () (serializeTx c metas signers ix progId)) :
    metaIsWritable metas (metas[i]'hi).key = true ∧ ∃ a : ChainAcct, c.accts (metas[i]'hi).key = some a ∧ a.owner = progId ∧ a.data.size = exactLen.toNat ∧ acctMagic a = 0 := by
  rcases (prog_checkFreshAccount_ok_iff ..).mp hChk with ⟨hW, hOwn, hLen, hMag, _⟩
  obtain ⟨a, ha, hAown, hAsz, hAmag, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB hi hnd hLenGe4 ((prog_checkOwnedMagic_ok_iff ..).mpr ⟨hOwn, hLen, hMag, rfl⟩)
  exact ⟨metaIsWritable_of_slot_writable c metas signers ix progId hB hi hnd hW, a, ha, hAown, hAsz, hAmag⟩

private theorem slot_nonDup_data_spanValid {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {i : Nat} (hi : i < metas.length) (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    {len : UInt64} (hSz : (c.acctOrEmpty (metas[i]'hi).key).data.size = len.toNat) : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) len := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd; have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (by have := hI.2.1; omega)
  have := stack_le_accLo; exact ⟨by have := hI.1; omega, by have := hI.2.1; rw [hSz] at this; omega⟩

private theorem slot_hdr_in_full {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {i : Nat} (hi : i < metas.length) (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    {off : UInt64} {n : Nat} (hFit : off.toNat + n ≤ 88) (x : UInt64) (hx : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + off) n x) :
    inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd; have hOff := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (b := off) (by have := hI.2.1; omega)
  unfold inSpanNat at hx; unfold inSlotFull inSpanNat; omega

private theorem slot_realloc_data_in_full {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {i : Nat} (hi : i < metas.length) (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (n : Nat) (hn : n ≤ ABI.maxPermittedDataIncrease.toNat) (x : UInt64) (hx : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) n x) :
    inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd; have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (by have := hI.2.1; omega)
  unfold inSpanNat at hx; unfold inSlotFull inSpanNat; omega

private theorem do_if_then2_jp_ok {c : Prop} [Decidable c] {m1 m2 : SolanaM Unit} {jp : Unit → SolanaM Unit} {s s' : SvmState}
    (h : (if c then (do m1; let __r ← m2; jp __r) else jp ()) s = .ok () s') : ∃ s1, (if c then (do m1; m2) else pure ()) s = .ok () s1 ∧ jp () s1 = .ok () s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h ⊢; rcases (bind_ok_iff ..).mp h with ⟨⟨⟩, s1, h1, h2⟩; rcases (bind_ok_iff ..).mp h2 with ⟨⟨⟩, s2, h2a, h2b⟩; exact ⟨s2, (bind_ok_iff ..).mpr ⟨(), s1, h1, h2a⟩, h2b⟩
  · simp only [hc, ↓reduceIte, pure_ok_iff] at h ⊢; exact ⟨s, ⟨trivial, rfl⟩, h⟩

private theorem cpi_systemTransfer_lamports (sysProg fromAcc toAcc : AccountView) (lamports : UInt64) (s s' : SvmState)
    (hSpLo : 200 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hCpi : s.cpiHandler = defaultCpiHandler) (hSys : accKey s sysProg = Pubkey.zero)
    (hSysOk : ACC_MEM_LO.toNat ≤ sysProg.toNat ∧ sysProg.toNat + 88 < 2 ^ 64) (hFromOk : ACC_MEM_LO.toNat ≤ fromAcc.toNat ∧ fromAcc.toNat + 88 < 2 ^ 64)
    (hToOk : ACC_MEM_LO.toNat ≤ toAcc.toNat ∧ toAcc.toNat + 88 < 2 ^ 64) (hDisj : fromAcc.toNat + 88 ≤ toAcc.toNat ∨ toAcc.toNat + 88 ≤ fromAcc.toNat)
    (hOk : CPI.systemTransfer sysProg fromAcc toAcc lamports s = .ok () s') :
    s'.cpiHandler = defaultCpiHandler ∧ StackStep s s' 200 ∧
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpan (fromAcc + ABI.accLamportsOffset) 8 x → ¬ inSpan (toAcc + ABI.accLamportsOffset) 8 x → s'.mem x = s.mem x := by
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  unfold CPI.systemTransfer at hOk; rcases (bind_ok_iff ..).mp hOk with ⟨buf, _, hAl, hOk⟩
  rw [stackAlloc_ok_iff, show ((200 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 200 by decide] at hAl; rcases hAl with ⟨hbEq, rfl⟩
  have hbNat : buf.toNat = s.stackSp.toNat - 200 := by rw [hbEq]; exact u64_sub_toNat_noWrap (by change 200 ≤ s.stackSp.toNat; omega)
  have hbHi : buf.toNat + 200 ≤ STACK_MEM_HI.toNat := by omega
  rcases (bind_ok_iff ..).mp hOk with ⟨_, d1, hd1, hOk⟩; rw [storeU32_ok_iff] at hd1; rcases (bind_ok_iff ..).mp hOk with ⟨_, d2, hd2, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, m1, hm1, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, m2, hm2, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, a1, ha1, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, a2, ha2, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sMid, hix, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨rc, _, hSysCall, hReq⟩
  rw [require_ok_iff] at hReq; rcases hReq with ⟨hRcB, hs'⟩; subst hs'; have hRc0 : rc = 0 := beq_iff_eq.mp hRcB; subst hRc0
  have hO : ∀ (c : UInt64) (n : Nat), c.toNat = n → n ≤ 200 → (buf + c).toNat = buf.toNat + n := fun c n hc hn => by rw [u64_add_toNat_noWrap (by omega), hc]
  have hO40 := hO 40 40 rfl (by decide); have hO56 := hO 56 56 rfl (by decide); have hO72 := hO 72 72 rfl (by decide); have hO80 := hO 80 80 rfl (by decide)
  have hO128 := hO 128 128 rfl (by decide); have hO136 := hO 136 136 rfl (by decide); have hO184 := hO 184 184 rfl (by decide); have hO188 := hO 188 188 rfl (by decide)
  simp only [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, show (72 : UInt64) + 56 = 128 from rfl] at hm2 ha2
  let R_rest : UInt64 → Prop := fun x => (buf.toNat ≤ x.toNat ∧ x.toNat < buf.toNat + 184) ∨ (buf.toNat + 188 ≤ x.toNat ∧ x.toNat < buf.toNat + 200)
  have hWm : ∀ (c : UInt64) (n : Nat) (acc : AccountView) (w sg : UInt8), c.toNat = n → n + 16 ≤ 184 → StatePres R_rest (CPI.writeMeta (buf + c) acc w sg) := fun c n acc w sg hc _ =>
    statePres_weaken (fun x hx => Or.inl (by unfold inSpanNat at hx; rw [hO c n hc (by omega)] at hx; omega)) (statePres_writeMeta _ acc w sg (by rw [hO c n hc (by omega)]; omega))
  have hWa : ∀ (c : UInt64) (n : Nat) (acc : AccountView), c.toNat = n → n + 56 ≤ 184 → StatePres R_rest (CPI.writeAccountInfo (buf + c) acc) := fun c n acc hc _ =>
    statePres_weaken (fun x hx => Or.inl (by unfold inSpanNat at hx; rw [hO c n hc (by omega)] at hx; omega)) (statePres_writeInfo _ acc (by rw [hO c n hc (by omega)]; omega))
  have hRest := (statePres_bind (statePres_weaken (fun x hx => Or.inr (by unfold inSpan at hx; rw [u64_add_assoc, show (184 : UInt64) + 4 = 188 from rfl, hO188] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega))
      (statePres_storeU64 (buf + 184) 4 lamports (by rw [u64_add_assoc, show (184 : UInt64) + 4 = 188 from rfl, hO188]; omega))) <|
    statePres_bind (hWm 40 40 fromAcc 1 1 rfl (by decide)) <| statePres_bind (hWm 56 56 toAcc 1 0 rfl (by decide)) <|
    statePres_bind (hWa 72 72 fromAcc rfl (by decide)) <| statePres_bind (hWa 128 128 toAcc rfl (by decide)) <|
    statePres_weaken (fun x hx => Or.inl (by unfold inSpanNat at hx; omega)) (statePres_writeIx buf (AccountView.keyPtr sysProg) (buf + 40) 2 (buf + 184) 12 (by omega)))
    d1 sMid ((bind_ok_iff ..).mpr ⟨(), d2, hd2, (bind_ok_iff ..).mpr ⟨(), m1, hm1, (bind_ok_iff ..).mpr ⟨(), m2, hm2, (bind_ok_iff ..).mpr ⟨(), a1, ha1, (bind_ok_iff ..).mpr ⟨(), a2, ha2, hix⟩⟩⟩⟩⟩)
  have hd1' : d1 = { s with stackSp := buf }.writeU32 (buf + 184) 2 := by rw [hd1, u64_add_0]
  have hMidMeta : sMid.stackSp = buf ∧ sMid.cpiHandler = defaultCpiHandler := ⟨hRest.1.trans (by rw [hd1']; rfl), hRest.2.1.trans (by rw [hd1']; exact hCpi)⟩
  have hBufLtAcc : buf.toNat + 200 < ACC_MEM_LO.toNat := Nat.lt_of_le_of_lt hbHi hStackLt
  have hMidOutAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sMid.mem x = s.mem x := fun x hx =>
    (hRest.2.2 x fun h => by rcases h with h | h <;> omega).trans (by rw [hd1', mem_writeU32_outside _ _ x _ (by rw [hO184]; omega) (by unfold inSpan; rw [hO184]; have : (4 : UInt64).toNat = 4 := rfl; omega)])
  have wa1 := writeAccountInfo_ok_spec _ _ _ _ (by omega) ha1; have wa2 := writeAccountInfo_ok_spec _ _ _ _ (by omega) ha2; have wix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hix
  obtain ⟨_, _, _, propMem, hCall, hSpP, hCpiP, _, _, hMemP⟩ := sysInvokeSignedC_ok0_elim buf (buf + 72) 2 0 0 sMid s' hSysCall
  rw [hMidMeta.2] at hCall; let inv := decodeCpiInvocation sMid.mem buf (buf + 72) 2 0 0 sMid.callerProgramId sMid.txDataAllocated
  have hInvOp : memReadU32 sMid.mem inv.dataPtr = 2 := by
    rw [show inv.dataPtr = buf + 184 from by change memReadU64 sMid.mem (buf + 24) = _; rw [memReadU64_eq_readU64]; exact wix.2.2.2.2.2.2.2.1, memReadU32_eq_readU32,
        readU32_eq_of_mem_agree (s2 := d1) (by rw [hO184]; omega) (fun x hx => hRest.2.2 x (by unfold inSpanNat at hx; rw [hO184] at hx; rintro (h | h) <;> omega)), hd1', readU32_writeU32_same]
  have hIsSys : isSystemProgInv sMid.mem inv := by
    rw [isSystemProgInv_iff_readPubkey, show inv.progKeyPtr = AccountView.keyPtr sysProg from by change memReadU64 sMid.mem buf = _; rw [memReadU64_eq_readU64]; exact wix.2.2.2.2.1,
      readPubkey_eq_of_memEqRange (s2 := s) (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (fun x hx => hMidOutAcc x (by unfold inSpan at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; omega))]; exact hSys
  let mkI (p : Ptr) : CpiAccountInfo :=
    { infoPtr := p, keyPtr := memReadU64 sMid.mem p, lamportsPtr := memReadU64 sMid.mem (p + 8), dataLen := memReadU64 sMid.mem (p + 16),
      dataPtr := memReadU64 sMid.mem (p + 24), ownerPtr := memReadU64 sMid.mem (p + 32), isSigner := sMid.mem (p + 48) != 0, isWritable := sMid.mem (p + 49) != 0 }
  have hi0Lam : (mkI (buf + 72)).lamportsPtr = fromAcc + ABI.accLamportsOffset := by
    change memReadU64 sMid.mem _ = _; have h80 : (buf + 72 + 8).toNat = buf.toNat + 80 := by rw [u64_add_assoc, show (72 : UInt64) + 8 = 80 from rfl, hO80]
    rw [memReadU64_eq_readU64, readU64_eq_of_memEqRange (s2 := a1) (by rw [h80]; omega) fun x hx =>
      (wix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpan at hx; exact Nat.not_lt_of_ge (by omega) hin.2)).trans
      (wa2.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpan at hx; have h1 := hin.1; rw [hO128] at h1; have : (8 : UInt64).toNat = 8 := rfl; exact Nat.not_lt_of_ge (by omega) (Nat.lt_of_lt_of_le hx.2 (by omega)))), wa1.2.2.2.2.2.1]
  have hi1Lam : (mkI (buf + 128)).lamportsPtr = toAcc + ABI.accLamportsOffset := by
    change memReadU64 sMid.mem _ = _; have h136 : (buf + 128 + 8).toNat = buf.toNat + 136 := by rw [u64_add_assoc, show (128 : UInt64) + 8 = 136 from rfl, hO136]
    rw [memReadU64_eq_readU64, readU64_eq_of_memEqRange (s2 := a2) (by rw [h136]; omega) fun x hx => wix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpan at hx; exact Nat.not_lt_of_ge (by omega) hin.2), wa2.2.2.2.2.2.1]
  have hFL := ptr_add (b := fromAcc) ABI.accLamportsOffset 72 (by omega); have hTL := ptr_add (b := toAcc) ABI.accLamportsOffset 72 (by omega)
  have hInvDLen : inv.dataLen = 12 := by change memReadU64 sMid.mem (buf + 32) = _; rw [memReadU64_eq_readU64]; exact wix.2.2.2.2.2.2.2.2.1
  rcases defaultCpiHandler_systemTransfer_frame_ok sMid.mem propMem inv (mkI (buf + 72)) (mkI (buf + 128)) [] hIsSys (by rw [hInvDLen]; decide)
      hInvOp (by show decodeCpiInfos sMid.mem (buf + 72) 2 = [mkI (buf + 72), mkI (buf + 128)]; simp only [decodeCpiInfos, mkI, u64_add_assoc, show (72 : UInt64) + 56 = 128 from rfl])
      (by rw [hi0Lam, hi1Lam]; unfold spansDisjoint; rw [hFL, hTL]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj with h | h <;> omega)
      (by rw [hi0Lam, hFL]; omega) (by rw [hi1Lam, hTL]; omega) hCall with ⟨_, _, _, _, _, _, _, _, _, hFrame⟩
  exact ⟨hCpiP.trans hMidMeta.2, by unfold StackStep; rw [hSpP, hMidMeta.1, hbNat]; exact ⟨Nat.le_refl _, Nat.sub_le _ _⟩,
    fun x hx hNF hNT => by rw [hMemP x, hFrame x (fun h => h.elim (fun h1 => hNF (hi0Lam ▸ h1)) (fun h2 => hNT (hi1Lam ▸ h2))), ite_self]; exact hMidOutAcc x hx⟩

/-- **Op 0 (`InitDex`)** preserves `ChainMktPnlSolventInv ∧ ChainMktLegCoherent`. -/
theorem op0_initDex_preserves_pnlSolvent
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {mktKey : Pubkey} {pflKeys : List Pubkey} {sPost : SvmState}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys) (hCoh : ChainMktLegCoherent df c mktKey) (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleInitDex ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId defaultCpiHandler) = .ok () sPost) :
    ∃ pflKeys', ChainMktPnlSolventInv df (commitTx c metas signers sPost) mktKey pflKeys' ∧ ChainMktLegCoherent df (commitTx c metas signers sPost) mktKey := by
  rw [serializeTxWithCpi_default] at hOk; let sPre := serializeTx c metas signers ix df.percProgId; let specs := txAccSpecs c metas signers
  have hv := hB.valid_input df.percProgId; unfold Program.handleInitDex at hOk; rcases (bind_ok_iff ..).mp hOk with ⟨⟨_, _, _, _, _, _, _, _⟩, _, hP, hOk⟩
  rcases hv.parseStrict6_ok hP with ⟨rfl, hLen6, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2, hnd3, hnd4, hnd5⟩
  have hMLen : 6 ≤ metas.length := by rw [txAccSpecs_length] at hLen6; exact hLen6
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length ∧ 3 < metas.length ∧ 4 < metas.length ∧ 5 < metas.length := ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  let k0 := (metas[0]'h0).key; let k3 := (metas[3]'h3).key
  have ⟨_, hOk⟩ := bind_require_ok hOk; rcases bind_pureM_ok (pureM_prog_requireSigner _) hOk with ⟨_, _, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hOk with ⟨_, hWrtV, hOk⟩; rcases bind_pureM_ok (PureM.isSigner _) hOk with ⟨_, _, hOk⟩; have ⟨_, hOk⟩ := bind_require_ok hOk
  rcases bind_pureM_ok (pureM_prog_checkFreshAccount _ _ _) hOk with ⟨_, hChkD, hOk⟩
  rcases bind_pureM_ok (pureM_prog_checkTokenProg _) hOk with ⟨_, hChkTok, hOk⟩; rcases bind_pureM_ok (pureM_prog_checkSysProg _) hOk with ⟨_, hChkSys, hOk⟩
  obtain ⟨hWrt0, dPre, hdPre, _, hdSz, hdMag⟩ := slot_checked_fresh4 hB h0 hnd0 (by decide) hChkD
  have hWrt3 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h3 hnd3 ((prog_requireWritable_ok_iff ..).mp hWrtV).1
  have hOk := bind_loadU8_ok hOk; have hOk := bind_loadU8_ok hOk; have hOk := bind_loadU8_ok hOk; have hOk := bind_loadU64_ok hOk; have ⟨_, hOk⟩ := bind_require_ok hOk
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hOk with ⟨_, _, hOk⟩; rcases bind_pureM_ok (PureM.dataLen _) hOk with ⟨_, _, hOk⟩
  have ⟨_, hOk⟩ := bind_require_ok hOk; have hOk := bind_loadU8_ok hOk; have ⟨_, hOk⟩ := bind_require_ok hOk; have hOk := bind_loadU8_ok hOk; have ⟨_, hOk⟩ := bind_require_ok hOk
  rcases do_if_jp_ok hOk with ⟨sFrz, hFrz, hOk⟩
  have hsFrz : sFrz = sPre := by rcases (do_when_ok_iff ..).mp hFrz with ⟨_, hF⟩ | ⟨_, hF⟩; exact ((require_ok_iff ..).mp hF).2; exact hF
  subst sFrz; rcases bind_pureM_ok (PureM.lamports _) hOk with ⟨_, _, hOk⟩
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0; have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2; have hI3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
  have hI4 := serializeTx_slot_info c metas signers ix df.percProgId hB h4 hnd4; have hI5 := serializeTx_slot_info c metas signers ix df.percProgId hB h5 hnd5
  have hOr0 : c.acctOrEmpty k0 = dPre := by unfold Chain.acctOrEmpty; rw [hdPre]
  have hdV : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size := slot_nonDup_data_spanValid (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz])
  have hDisj13 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 h3 (by omega) hnd1 hnd3
  have hSpPre : sPre.stackSp.toNat = STACK_MEM_HI.toNat := rfl; have hPol := defaultCpiHandler_satisfies_cpiPolicyAgave df.percProgId; have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  rcases do_if_jp_ok hOk with ⟨sT, hTr, hOk⟩
  have ⟨hCpi1, ⟨hSt1Lo, hSt1Hi⟩, hFr1⟩ : sT.cpiHandler = defaultCpiHandler ∧ (STACK_MEM_HI.toNat - 200 ≤ sT.stackSp.toNat ∧ sT.stackSp.toNat ≤ STACK_MEM_HI.toNat) ∧
      ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1 + ABI.accLamportsOffset) 8 x → ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accLamportsOffset) 8 x → sT.mem x = sPre.mem x := by
    rcases (do_when_ok_iff ..).mp hTr with ⟨_, hTr⟩ | ⟨_, rfl⟩
    · rcases cpi_systemTransfer_lamports (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) _ sPre sT
          (by rw [hSpPre]; decide) (by rw [hSpPre]; exact Nat.le_refl _) rfl ((prog_checkSysProg_ok_iff ..).mp hChkSys).1
          ⟨hI5.1, by have := hI5.2.1; omega⟩ ⟨hI1.1, by have := hI1.2.1; omega⟩ ⟨hI3.1, by have := hI3.2.1; omega⟩
          (hDisj13.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hTr with ⟨hc1, hSt, hFr1⟩
      exact ⟨hc1, ⟨by have := hSt.1; omega, by have := hSt.2; omega⟩, hFr1⟩
    · exact ⟨rfl, ⟨by rw [hSpPre]; exact Nat.sub_le _ _, Nat.le_of_eq hSpPre⟩, fun _ _ _ _ => rfl⟩
  have hNot3 : ∀ {j : Nat} (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false), j ≠ 3 →
      ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) 8 x ∧ ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)) 165 x ∧ ¬ inSpanNat (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)) 32 x :=
    fun hj hnd hne3 x hx =>
    ⟨fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj h3 hne3 hnd hnd3 (slot_hdr_in_full (progId := df.percProgId) (off := ABI.accDataLenOffset) (n := 8) hB h3 hnd3 (by decide) x h) hx,
     fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj h3 hne3 hnd hnd3 (slot_realloc_data_in_full (progId := df.percProgId) hB h3 hnd3 165 (by decide) x h) hx,
     fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj h3 hne3 hnd hnd3 (slot_hdr_in_full (progId := df.percProgId) (off := 40) (n := 32) hB h3 hnd3 (by decide) x h) hx⟩
  have hS1Not13 : ∀ {j : Nat} (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false), j ≠ 1 → j ≠ 3 →
      ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x → sT.mem x = sPre.mem x := fun hj hnd hn1 hn3 x hx =>
    hFr1 x (Nat.le_trans (serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd).1 hx.1)
      (fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj h1 hn1 hnd hnd1 (lamports_inSlotFull hI1.2.1 h) hx)
      (fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj h3 hn3 hnd hnd3 (lamports_inSlotFull hI3.2.1 h) hx)
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sA, hAl, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, sAs, hAs, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, sTok, hInitTok, hOk⟩
  have hKeyOk : ∀ {j : Nat} (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat ∧ (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + 32 < 2 ^ 64 := fun hj hnd => by
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd; rw [keyPtr_toNat_of_lt (by have := hI.2.1; omega)]; exact ⟨by have := hI.1; omega, by have := hI.2.1; omega⟩
  have hSlotKeyEq : ∀ {j : Nat} (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) {s1 s2 : SvmState},
      (∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x → s1.mem x = s2.mem x) → accKey s1 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = accKey s2 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) := fun {j} hj hnd {s1 s2} hAg => by
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd; unfold accKey
    exact readPubkey_eq_of_mem_agree (by have := (hKeyOk hj hnd).2; omega) fun x hx =>
      hAg x (by unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by have := hI.2.1; omega)] at hx; unfold inSlotFull inSpanNat; omega)
  have hSys1 : accKey sT (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) = systemProgId :=
    (hSlotKeyEq h5 hnd5 (hS1Not13 h5 hnd5 (by omega) (by omega))).trans ((prog_checkSysProg_ok_iff ..).mp hChkSys).1
  rcases systemAllocateSigned_ok hPol hCpi1 (by have : 401 ≤ STACK_MEM_HI.toNat := (by decide); omega) hSt1Hi hI5.1 (by have := hI5.2.1; omega) hSys1 hI3.1 (by have := hI3.2.1; have : (165 : UInt64).toNat = 165 := rfl; omega) (hKeyOk h0 hnd0).1 (hKeyOk h0 hnd0).2 hAl with ⟨hSpA, hCpiA, _, hVaultDL0, _, _, _, _, _, hFr2⟩
  have hSpANat : sA.stackSp.toNat = sT.stackSp.toNat - 200 := by rw [hSpA, u64_sub_toNat_noWrap (by change 200 ≤ sT.stackSp.toNat; have : 400 ≤ STACK_MEM_HI.toNat := (by decide); omega)]; rfl
  have hSys2 : accKey sA (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) = systemProgId :=
    (hSlotKeyEq h5 hnd5 fun x hx => have ⟨hN1, hN2, _⟩ := hNot3 h5 hnd5 (by omega) x hx; hFr2 x (Nat.le_trans hI5.1 hx.1) hN1 hN2).trans hSys1
  rcases systemAssignSigned_ok hPol (hCpiA.trans hCpi1) (by have : 625 ≤ STACK_MEM_HI.toNat := (by decide); omega) (by omega) hI5.1 (by have := hI5.2.1; omega) hSys2 hI3.1 (by have := hI3.2.1; omega) (hKeyOk h4 hnd4).1 (hKeyOk h4 hnd4).2 (hKeyOk h0 hnd0).1 (hKeyOk h0 hnd0).2 hAs with ⟨hSpAs, hCpiAs, _, _, _, hFr3⟩
  have hSpAsNat : sAs.stackSp.toNat = sA.stackSp.toNat - 224 := by rw [hSpAs, u64_sub_toNat_noWrap (by change 224 ≤ sA.stackSp.toNat; have : 624 ≤ STACK_MEM_HI.toNat := (by decide); omega)]; rfl
  have hTok3 : accKey sAs (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) = splTokenProgId :=
    (hSlotKeyEq h4 hnd4 fun x hx => have ⟨hN1, hN2, hN3⟩ := hNot3 h4 hnd4 (by omega) x hx
      (hFr3 x (Nat.le_trans hI4.1 hx.1) hN3).trans ((hFr2 x (Nat.le_trans hI4.1 hx.1) hN1 hN2).trans (hS1Not13 h4 hnd4 (by omega) (by omega) x hx))).trans ((prog_checkTokenProg_ok_iff ..).mp hChkTok).1
  rcases tokenInitializeAccount3_ok hPol (hCpiAs.trans (hCpiA.trans hCpi1)) (by have : 848 ≤ STACK_MEM_HI.toNat := (by decide); omega) (by omega) hI4.1 (by have := hI4.2.1; omega) hTok3 hI3.1 (by have := hI3.2.1; omega) hI2.1 (by have := hI2.2.1; omega) (hKeyOk h3 hnd3).1 (hKeyOk h3 hnd3).2 hInitTok with ⟨_, _, _, _, hVPostDL, _, _, _, _, _, _, _, hFr4⟩
  have hVaultSz0 : (c.acctOrEmpty k3).data.size = 0 := by
    have h80p := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) ABI.accDataLenOffset 80 (by have := hI3.2.1; omega); have h72p := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) ABI.accLamportsOffset 72 (by have := hI3.2.1; omega)
    have hDL3Eq : sT.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) = sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_agree (by rw [h80p]; have := hI3.2.1; omega) fun x hx =>
        hFr1 x (by unfold inSpanNat at hx; rw [h80p] at hx; have := hI3.1; omega)
          (fun h1l => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h3 h1 (by omega) hnd3 hnd1 (lamports_inSlotFull hI1.2.1 h1l) (slot_hdr_in_full (progId := df.percProgId) hB h3 hnd3 (by decide) x hx))
          (by unfold inSpanNat at hx; unfold inSpan; rw [h72p, h80p] at *; have : (8 : UInt64).toNat = 8 := rfl; omega)
    have h1' := congrArg UInt64.toNat (hI3.2.2.2.2.2.2.1.symm.trans (hDL3Eq.symm.trans hVaultDL0))
    have hLt3 := hB.2.1 (metas[3]'h3) (List.getElem_mem h3); have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h1'
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
  have hDD : dData.toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 88 := dataPtr_toNat_of_lt (by have := hI0.2.1; omega)
  have hDNW : dData.toNat + 136 < 2 ^ 64 := by have : DexOff.size.toNat = 136 := rfl; have h2 := hdV.2; change dData.toNat + DexOff.size.toNat < 2 ^ 64 at h2; omega
  rcases (bind_ok_iff ..).mp hOk with ⟨_, z0, hz0, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, u1, hu1, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, u3, hu3, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, u4, hu4, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, u5, hu5, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, u6, hu6, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, u7, hu7, hu8⟩
  have hZW := zeroWordsLoop_writesWithin dData 0 (DexOff.size >>> 3) (by rw [u64_add_0]; have : (DexOff.size >>> 3).toNat * 8 = 136 := (by decide); omega) (by decide) sTok () z0 hz0
  have hDexOut : ∀ x : UInt64, ¬ inSpanNat dData 136 x → sPost.mem x = sTok.mem x := fun x hx => by
    have hN : ∀ {off : UInt64} {n w : Nat}, off.toNat = n → n + w ≤ 136 → ∀ {k : UInt64}, k.toNat = w → ¬ inSpan (dData + off) k x := fun {off n w} hc hfit {k} hk hin => by
      unfold inSpan at hin; unfold inSpanNat at hx; rw [u64_add_toNat_noWrap (by omega), hc, hk] at hin; omega
    have hD72 := ptr_add (b := dData) DexOff.nextMarketId 72 (by omega); have hD40 := ptr_add (b := dData) DexOff.vaultPda 40 (by omega); have hD8 := ptr_add (b := dData) DexOff.quoteMint 8 (by omega)
    rw [WritesWithin.storeU64 dData DexOff.nextMarketId 1 (by rw [hD72]; omega) _ _ _ hu8 x (hN rfl (by decide) rfl),
        WritesWithin.pubkeyCopy (dData + DexOff.vaultPda) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)) (by rw [hD40]; omega) _ _ _ hu7 x (hN rfl (by decide) rfl),
        WritesWithin.pubkeyCopy (dData + DexOff.quoteMint) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) (by rw [hD8]; omega) _ _ _ hu6 x (hN rfl (by decide) rfl),
        WritesWithin.storeU8 dData DexOff.allowFreeze _ _ _ _ hu5 x (hN rfl (by decide) rfl), WritesWithin.storeU8 dData DexOff.decimals _ _ _ _ hu4 x (hN rfl (by decide) rfl),
        WritesWithin.storeU8 dData DexOff.vaultBump _ _ _ _ hu3 x (hN rfl (by decide) rfl), WritesWithin.storeU32 dData DexOff.magic MAGIC_DEX (by rw [show DexOff.magic = 0 from rfl, u64_add_0]; omega) _ _ _ hu1 x (hN rfl (by decide) rfl),
        hZW x (by rw [u64_add_0]; have : (DexOff.size >>> 3).toNat * 8 = 136 := (by decide); rw [this]; exact hx)]
  have hMemNot3 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat dData 136 x → ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1 + ABI.accLamportsOffset) 8 x →
      ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) 8 x → ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)) 165 x → ¬ inSpanNat (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)) 32 x →
      ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accLamportsOffset) 8 x → sPost.mem x = sPre.mem x := fun x hx h0d h1l h3dl h3d h3o h3l => by
    rw [hDexOut x h0d, hFr4 x hx h3d, hFr3 x hx h3o, hFr2 x hx h3dl h3d, hFr1 x hx h1l h3l]
  have hPostSz : ∀ {j : Nat} (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
      (hWrt : metaIsWritable metas (metas[j]'hj).key = true) (sz : UInt64) (hLen : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = sz),
      ∀ a2, (commitTx c metas signers sPost).accts (metas[j]'hj).key = some a2 → a2.data.size = sz.toNat := fun hj hnd hWrt sz hLen a2 ha2 => by
    rw [commitTx_writable_at_slot c metas signers sPost hWrt hj rfl hnd] at ha2; cases ha2; rw [readChainAcctFromSlot_size, hLen]
  have hPostSz0 := hPostSz h0 hnd0 hWrt0 136 <|
    (readU64_eq_of_mem_agree (by rw [ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) ABI.accDataLenOffset 80 (by have := hI0.2.1; omega)]; have := hI0.2.1; omega) fun x hx => by
      have h80 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) ABI.accDataLenOffset 80 (by have := hI0.2.1; omega)
      have hIn0 := slot_hdr_in_full (progId := df.percProgId) (off := ABI.accDataLenOffset) (n := 8) hB h0 hnd0 (by decide) x hx
      have ⟨hN3L, hN3D, hN3O⟩ := hNot3 h0 hnd0 (by omega) x hIn0
      exact hMemNot3 x (by unfold inSpanNat at hx; rw [h80] at hx; have := hI0.1; omega) (by unfold inSpanNat at hx ⊢; rw [h80] at hx; rw [hDD]; omega)
        (fun h1l => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h1 (by omega) hnd0 hnd1 (lamports_inSlotFull hI1.2.1 h1l) hIn0)
        hN3L hN3D hN3O (fun h3l => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h3 (by omega) hnd0 hnd3 (lamports_inSlotFull hI3.2.1 h3l) hIn0)).trans (by rw [hI0.2.2.2.2.2.2.1, hOr0, hdSz]; rfl)
  have hPostSz3 := hPostSz h3 hnd3 hWrt3 165 <|
    (readU64_eq_of_mem_agree (by rw [ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) ABI.accDataLenOffset 80 (by have := hI3.2.1; omega)]; have := hI3.2.1; omega) fun x hx =>
      hDexOut x fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h3 (by omega) hnd0 hnd3
        (slot_hdr_in_full (progId := df.percProgId) (off := ABI.accDataLenOffset) (n := 8) hB h3 hnd3 (by decide) x hx)
        (inSpan_sub_inSlotFull (progId := df.percProgId) hB h0 hnd0 (off := 0) (w := DexOff.size) (by rw [hOr0, hdSz]) (by decide) (by unfold inSpan; rw [u64_add_0]; have : DexOff.size.toNat = 136 := rfl; exact hin))).trans hVPostDL
  let Dirty : Pubkey → Prop := fun k => k = k0 ∨ k = k3
  have hSame : SameOutside c (commitTx c metas signers sPost) Dirty := fun k hND =>
    commitTx_owner_data_unchanged_of_mem_outside (progId := df.percProgId) hB fun j hj hndj hkj => by
      have hne0 : j ≠ 0 := fun h => hND (Or.inl (by subst h; exact hkj.symm)); have hne3 : j ≠ 3 := fun h => hND (Or.inr (by subst h; exact hkj.symm))
      have hIJ := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
      have hAg : ∀ x, inSlotHeaderOrData (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x → sPost.mem x = sPre.mem x := fun x hx => by
        have hFull := inSlotHeaderOrData_sub_inSlotFull (by have := hIJ.2.1; omega) hx; have ⟨hN3L, hN3D, hN3O⟩ := hNot3 hj hndj hne3 x hFull
        have hNot0 : ¬ inSpanNat dData 136 x := fun hin => (slot_ne_full_disj (progId := df.percProgId) hB hj h0 hne0 hndj hnd0 hFull).2.2 0 DexOff.size (by rw [hOr0, hdSz]; decide)
          (by unfold inSpan; rw [u64_add_0]; exact ⟨hin.1, by have : DexOff.size.toNat = 136 := rfl; exact hin.2⟩)
        exact hMemNot3 x (by unfold inSlotFull inSpanNat at hFull; have := hIJ.1; omega) hNot0 (slot_hdrOrData_disj_lam (progId := df.percProgId) hB hj h1 hndj hnd1 hx)
          hN3L hN3D hN3O (slot_hdrOrData_disj_lam (progId := df.percProgId) hB hj h3 hndj hnd3 hx)
      rw [← hkj]; exact ⟨fun x hx => hAg x (inSlotOwnerDataLen_sub_inSlotHeaderOrData hx), fun x hx => hAg x (Or.inr (Or.inr hx))⟩
  exact dirty_noLive_preserves_pnlSolvent hInv hCoh Dirty hSame
    (fun k a hd h1 => by
      rcases hd with rfl | rfl
      · rw [hdPre] at h1; cases h1; exact (not_live_of_magic0 df.percProgId hdMag).2.2.1
      · exact not_livePfl_of_sz (by have hE : c.acctOrEmpty k3 = a := by { unfold Chain.acctOrEmpty; rw [h1] }; rw [← hE, hVaultSz0]; decide))
    fun k a' hd h2 => by
      rcases hd with rfl | rfl
      · exact (not_live_of_sz (by rw [hPostSz0 a' h2]; decide) (by rw [hPostSz0 a' h2]; decide)).imp id fun h _ hm => absurd hm h
      · exact (not_live_of_sz (by rw [hPostSz3 a' h2]; decide) (by rw [hPostSz3 a' h2]; decide)).imp id fun h _ hm => absurd hm h

private theorem op2_mktInit_writes_spec {mData ixData dKeyPtr oraKeyPtr : Ptr} (hmLo : ACC_MEM_LO.toNat ≤ mData.toNat) (hmV : MktPtrValid mData)
    {s1 sPost : SvmState} (hSp1 : StackRoom s1 48) {ixLen mid initPrice maxStaleness imBps mmBps liqFeeBps tradeFeeBps maxMoveBps maxOi minMm fundingCfg : UInt64} {maxFrontBps : UInt16}
    (hWriteM : (do
      Program.zeroWordsLoop mData 0 (MktOff.size >>> 3); storeU32 mData MktOff.magic MAGIC_MARKET; storeU8 mData MktOff.status STATUS_ACTIVE; storeU16 mData MktOff.maxFrontBps maxFrontBps
      storeU64 mData MktOff.marketId mid; pubkeyCopy (mData + MktOff.dex) dKeyPtr; pubkeyCopy (mData + MktOff.oracleAuth) oraKeyPtr
      storeU64 mData MktOff.markPrice initPrice; storeU64 mData MktOff.lastOracleSlot (← Program.getClockSlot)
      storeU64 mData MktOff.maxStaleness maxStaleness; storeU64 mData MktOff.imBps imBps; storeU64 mData MktOff.mmBps mmBps; storeU64 mData MktOff.liqFeeBps liqFeeBps
      storeU64 mData MktOff.tradeFeeBps tradeFeeBps; storeU64 mData MktOff.maxMoveBps maxMoveBps; storeU64 mData MktOff.maxOi maxOi; storeU64 mData MktOff.adlLong ADL_ONE
      storeU64 mData MktOff.adlShort ADL_ONE; storeU64 mData MktOff.kLong K_ZERO; storeU64 mData MktOff.kShort K_ZERO; storeU64 mData MktOff.minMm minMm
      if ixLen ≥ 113 then pubkeyCopy (mData + MktOff.rewardRecipient) (ixData + 81) else pure ()
      storeU64 mData MktOff.fundingCfg fundingCfg
      if ixLen ≥ 155 then pubkeyCopy (mData + MktOff.insuranceAuth) (ixData + 123) else pure ()
      if ixLen ≥ 187 then pubkeyCopy (mData + MktOff.bufferAuth) (ixData + 155) else pure ()) s1 = .ok () sPost) :
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat mData 464 x → sPost.mem x = s1.mem x) ∧
    (∀ off : UInt64, ((176 ≤ off.toNat ∧ off.toNat + 8 ≤ 240) ∨ (360 ≤ off.toNat ∧ off.toNat + 8 ≤ 368)) → sPost.readU64 (mData + off) = 0) ∧
    sPost.readU32 (mData + 0) = MAGIC_MARKET := by
  have hmNW : mData.toNat + 464 < 2 ^ 64 := by have : MktOff.size.toNat = 464 := rfl; have := hmV.2; omega
  have hOff : ∀ (c : UInt64) (cn : Nat), c.toNat = cn → cn < 464 → (mData + c).toNat = mData.toNat + cn := fun c cn hc hn => by rw [u64_add_toNat_noWrap (by omega), hc]
  rcases (bind_ok_iff ..).mp hWriteM with ⟨_, z0, hz0, k⟩
  have hZW := zeroWordsLoop_writesWithin mData 0 (MktOff.size >>> 3) (by rw [u64_add_0]; have : (MktOff.size >>> 3).toNat * 8 = 464 := (by decide); omega) (by decide) s1 () z0 hz0
  have hZMem := zeroWordsLoop_mem_zero mData 0 (MktOff.size >>> 3) s1 z0 (by change 0 + (MktOff.size >>> 3).toNat * 8 < 2 ^ 64; decide)
    (by change mData.toNat + 0 + (MktOff.size >>> 3).toNat * 8 < 2 ^ 64; have : (MktOff.size >>> 3).toNat * 8 = 464 := (by decide); omega) hz0
  have hZSp := zeroWordsLoop_stackSp mData 0 (MktOff.size >>> 3) s1 z0 hz0
  rcases (bind_ok_iff ..).mp k with ⟨_, t1, ht1, k⟩; rw [storeU32_ok_iff] at ht1
  rcases (bind_ok_iff ..).mp k with ⟨_, t2, ht2, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, t2b, ht2b, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, t3, ht3, k⟩
  rcases (bind_ok_iff ..).mp k with ⟨_, t4, ht4, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, t5, ht5, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, t6, ht6, k⟩
  rcases (bind_ok_iff ..).mp k with ⟨clk, t6c, hClk, kTail⟩
  let R_mkt : UInt64 → Prop := fun x => (mData.toNat + 4 ≤ x.toNat ∧ x.toNat < mData.toNat + 176) ∨
    (mData.toNat + 240 ≤ x.toNat ∧ x.toNat < mData.toNat + 360) ∨ (mData.toNat + 368 ≤ x.toNat ∧ x.toNat < mData.toNat + 464)
  have hW_mkt : ∀ {c : UInt64} {n w : Nat} {m : SolanaM Unit}, c.toNat = n → ((4 ≤ n ∧ n + w ≤ 176) ∨ (240 ≤ n ∧ n + w ≤ 360) ∨ (368 ≤ n ∧ n + w ≤ 464)) →
      WritesWithin (inSpanNat (mData + c) w) m → WritesWithin R_mkt m := fun {c n w _} hc hBnd hw => WritesWithin.weaken (fun x hx => by
    unfold inSpanNat at hx; rw [hOff c n hc (by omega)] at hx; rcases hBnd with h | h | h; exact Or.inl ⟨by omega, by omega⟩; exact Or.inr (Or.inl ⟨by omega, by omega⟩); exact Or.inr (Or.inr ⟨by omega, by omega⟩)) hw
  have hS_mkt : ∀ {c : UInt64} {n w : Nat} {m : SolanaM Unit}, c.toNat = n → ((4 ≤ n ∧ n + w ≤ 176) ∨ (240 ≤ n ∧ n + w ≤ 360) ∨ (368 ≤ n ∧ n + w ≤ 464)) →
      StatePres (inSpanNat (mData + c) w) m → StatePres R_mkt m := fun {c n w _} hc hBnd hp => statePres_weaken (fun x hx => by
    unfold inSpanNat at hx; rw [hOff c n hc (by omega)] at hx; rcases hBnd with h | h | h; exact Or.inl ⟨by omega, by omega⟩; exact Or.inr (Or.inl ⟨by omega, by omega⟩); exact Or.inr (Or.inr ⟨by omega, by omega⟩)) hp
  have hS64 : ∀ {c v : UInt64} {n : Nat}, c.toNat = n → ((4 ≤ n ∧ n + 8 ≤ 176) ∨ (240 ≤ n ∧ n + 8 ≤ 360)) → WritesWithin R_mkt (storeU64 mData c v) := fun {c v n} hc hBnd =>
    hW_mkt hc (hBnd.elim Or.inl (Or.inr ∘ Or.inl)) (WritesWithin.weaken (fun _ h => ⟨h.1, by have : (8 : UInt64).toNat = 8 := rfl; exact h.2⟩) (WritesWithin.storeU64 mData c v (by rw [hOff c n hc (by omega)]; omega)))
  have hPC : ∀ {c : UInt64} {src : Ptr} {n : Nat}, c.toNat = n → ((4 ≤ n ∧ n + 32 ≤ 176) ∨ (240 ≤ n ∧ n + 32 ≤ 360) ∨ (368 ≤ n ∧ n + 32 ≤ 464)) →
      WritesWithin R_mkt (pubkeyCopy (mData + c) src) := fun {c src n} hc hBnd =>
    hW_mkt hc hBnd (WritesWithin.weaken (fun _ h => ⟨h.1, by have : (32 : UInt64).toNat = 32 := rfl; exact h.2⟩) (WritesWithin.pubkeyCopy (mData + c) src (by rw [hOff c n hc (by omega)]; omega)))
  have hMidP : StatePres R_mkt (do
      storeU8 mData MktOff.status STATUS_ACTIVE; storeU16 mData MktOff.maxFrontBps maxFrontBps; storeU64 mData MktOff.marketId mid
      pubkeyCopy (mData + MktOff.dex) dKeyPtr; pubkeyCopy (mData + MktOff.oracleAuth) oraKeyPtr; storeU64 mData MktOff.markPrice initPrice) :=
    statePres_bind (hS_mkt (w := 1) rfl (by decide) (statePres_weaken (fun _ h => ⟨h.1, by have : (1 : UInt64).toNat = 1 := rfl; exact h.2⟩) (statePres_storeU8 mData MktOff.status STATUS_ACTIVE))) <|
    statePres_bind (hS_mkt (w := 2) rfl (by decide) (statePres_weaken (fun _ h => ⟨h.1, by have : (2 : UInt64).toNat = 2 := rfl; exact h.2⟩) (statePres_storeU16 mData MktOff.maxFrontBps maxFrontBps (by rw [hOff MktOff.maxFrontBps 6 rfl (by decide)]; omega)))) <|
    statePres_bind (hS_mkt (w := 8) rfl (by decide) (statePres_weaken (fun _ h => ⟨h.1, by have : (8 : UInt64).toNat = 8 := rfl; exact h.2⟩) (statePres_storeU64 mData MktOff.marketId mid (by rw [hOff MktOff.marketId 8 rfl (by decide)]; omega)))) <|
    statePres_bind (hS_mkt rfl (by decide) (statePres_pubkeyCopy (mData + MktOff.dex) dKeyPtr (by rw [hOff MktOff.dex 16 rfl (by decide)]; omega))) <|
    statePres_bind (hS_mkt rfl (by decide) (statePres_pubkeyCopy (mData + MktOff.oracleAuth) oraKeyPtr (by rw [hOff MktOff.oracleAuth 48 rfl (by decide)]; omega))) <|
    hS_mkt (w := 8) rfl (by decide) (statePres_weaken (fun _ h => ⟨h.1, by have : (8 : UInt64).toNat = 8 := rfl; exact h.2⟩) (statePres_storeU64 mData MktOff.markPrice initPrice (by rw [hOff MktOff.markPrice 80 rfl (by decide)]; omega)))
  have hT6R := hMidP t1 t6 ((bind_ok_iff ..).mpr ⟨(), t2, ht2, (bind_ok_iff ..).mpr ⟨(), t2b, ht2b, (bind_ok_iff ..).mpr ⟨(), t3, ht3, (bind_ok_iff ..).mpr ⟨(), t4, ht4, (bind_ok_iff ..).mpr ⟨(), t5, ht5, ht6⟩⟩⟩⟩⟩)
  have ⟨_, hAccClk, _⟩ := getClockSlot_step clk t6 t6c (by unfold StackRoom; rw [hT6R.1, ht1, writeU32_stackSp, hZSp]; exact ⟨by have := hSp1.1; omega, hSp1.2⟩) hClk
  have hTailW : WritesWithin R_mkt (do
      storeU64 mData MktOff.lastOracleSlot clk; storeU64 mData MktOff.maxStaleness maxStaleness; storeU64 mData MktOff.imBps imBps; storeU64 mData MktOff.mmBps mmBps
      storeU64 mData MktOff.liqFeeBps liqFeeBps; storeU64 mData MktOff.tradeFeeBps tradeFeeBps; storeU64 mData MktOff.maxMoveBps maxMoveBps; storeU64 mData MktOff.maxOi maxOi
      storeU64 mData MktOff.adlLong ADL_ONE; storeU64 mData MktOff.adlShort ADL_ONE; storeU64 mData MktOff.kLong K_ZERO; storeU64 mData MktOff.kShort K_ZERO; storeU64 mData MktOff.minMm minMm
      if ixLen ≥ 113 then pubkeyCopy (mData + MktOff.rewardRecipient) (ixData + 81) else pure ()
      storeU64 mData MktOff.fundingCfg fundingCfg
      if ixLen ≥ 155 then pubkeyCopy (mData + MktOff.insuranceAuth) (ixData + 123) else pure ()
      if ixLen ≥ 187 then pubkeyCopy (mData + MktOff.bufferAuth) (ixData + 155) else pure ()) :=
    have b64 : ∀ {c v : UInt64} {n : Nat} {k : Unit → SolanaM Unit}, c.toNat = n → ((4 ≤ n ∧ n + 8 ≤ 176) ∨ (240 ≤ n ∧ n + 8 ≤ 360)) →
        WritesWithin R_mkt (k ()) → WritesWithin R_mkt (storeU64 mData c v >>= k) := fun hc hb hk => WritesWithin.bind (hS64 hc hb) fun _ => hk
    b64 rfl (by decide) <| b64 rfl (by decide) <| b64 rfl (by decide) <| b64 rfl (by decide) <|
    b64 rfl (by decide) <| b64 rfl (by decide) <| b64 rfl (by decide) <| b64 rfl (by decide) <|
    b64 rfl (by decide) <| b64 rfl (by decide) <| b64 rfl (by decide) <| b64 rfl (by decide) <| b64 rfl (by decide) <|
    writesWithin_if_jp (hPC (c := MktOff.rewardRecipient) rfl (by decide)) <| b64 rfl (by decide) <|
    writesWithin_if_jp (hPC (c := MktOff.insuranceAuth) rfl (by decide)) <|
    WritesWithin.ite (ixLen ≥ 187) (fun _ => hPC (c := MktOff.bufferAuth) rfl (by decide)) (fun _ => WritesWithin.pure _ ())
  have hAfterT1 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → (x.toNat < mData.toNat + 4 ∨ (mData.toNat + 176 ≤ x.toNat ∧ x.toNat < mData.toNat + 240) ∨
      (mData.toNat + 360 ≤ x.toNat ∧ x.toNat < mData.toNat + 368) ∨ mData.toNat + 464 ≤ x.toNat) → sPost.mem x = t1.mem x := fun x hx hSafe => by
    have hNR : ¬ R_mkt x := fun h => by rcases h with h1 | h1 | h1 <;> rcases hSafe with h | ⟨h', _⟩ | ⟨h', _⟩ | h <;> omega
    have hNoS : ¬ x.toNat < STACK_MEM_HI.toNat := by have := stack_le_accLo; omega
    rw [hTailW t6c () sPost kTail x hNR, hAccClk x hNoS, hT6R.2.2 x hNR]
  refine ⟨fun x hx hNotM => ?_, fun off ho => ?_, ?_⟩
  · have hO : x.toNat < mData.toNat ∨ mData.toNat + 464 ≤ x.toNat := by unfold inSpanNat at hNotM; omega
    rw [hAfterT1 x hx (hO.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (Or.inr (Or.inr h)))), ht1, show MktOff.magic = 0 from rfl, u64_add_0,
        mem_writeU32_outside _ _ x _ (by omega) (by unfold inSpan; have : (4 : UInt64).toNat = 4 := rfl; omega), hZW x (by rw [u64_add_0]; have : (MktOff.size >>> 3).toNat * 8 = 464 := (by decide); rw [this]; exact hNotM)]
  · have hEq : sPost.readU64 (mData + off) = { sPost with mem := fun _ => 0 }.readU64 (mData + off) :=
      readU64_eq_of_mem_agree (by rw [u64_add_toNat_noWrap (by omega)]; omega) fun x hx => by
        unfold inSpanNat at hx; rw [u64_add_toNat_noWrap (by omega)] at hx
        have hAi := u64_add_ofNat_toNat_noWrap (a := mData) (k := x.toNat - mData.toNat) (by omega)
        have hLo : ACC_MEM_LO.toNat ≤ (mData + UInt64.ofNat (x.toNat - mData.toNat)).toNat := by omega
        rw [show x = mData + UInt64.ofNat (x.toNat - mData.toNat) from UInt64.toNat_inj.mp (by rw [hAi]; omega),
            hAfterT1 _ hLo (by rcases ho with h | h; exact Or.inr (Or.inl (by omega)); exact Or.inr (Or.inr (Or.inl (by omega)))), ht1, show MktOff.magic = 0 from rfl, u64_add_0,
            mem_writeU32_outside _ _ _ _ (by omega) (by unfold inSpan; have : (4 : UInt64).toNat = 4 := rfl; rw [hAi]; omega)]
        simpa only [u64_add_0] using hZMem (x.toNat - mData.toNat) (by have : (MktOff.size >>> 3).toNat * 8 = 464 := (by decide); omega)
    rw [hEq]; simp only [SvmState.readU64, SvmState.readU32]; decide
  · have hEq1 : sPost.readU32 (mData + 0) = t1.readU32 (mData + 0) :=
      readU32_eq_of_mem_agree (by rw [u64_add_0]; omega) fun x hx => by unfold inSpanNat at hx; rw [u64_add_0] at hx; exact hAfterT1 x (by omega) (Or.inl hx.2)
    rw [hEq1, ht1, show MktOff.magic = 0 from rfl, u64_add_0, readU32_writeU32_same]

private theorem op2_createMarket_mem_facts
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleCreateMarket ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId defaultCpiHandler) = .ok () sPost) :
    ∃ hLen4 : 4 ≤ metas.length, let k0 := (metas[0]'(by omega)).key; let k1 := (metas[1]'(by omega)).key; let c2 := commitTx c metas signers sPost
      (∃ dPre dPost, c.accts k0 = some dPre ∧ isLiveDexAcct df.percProgId dPre ∧ c2.accts k0 = some dPost ∧ dPost.data.size = DexOff.size.toNat) ∧
      (∃ mPre mPost, c.accts k1 = some mPre ∧ acctMagic mPre = 0 ∧ mPre.data.size = MktOff.size.toNat ∧ c2.accts k1 = some mPost ∧ isLiveMktAcct df.percProgId mPost ∧
        acctMktOiLong mPost = 0 ∧ acctMktOiShort mPost = 0 ∧ acctMktRawBasisLong mPost = 0 ∧ acctMktRawBasisShort mPost = 0 ∧
        acctMktRealizedPool mPost = 0 ∧ acctMktTotalPosPnl mPost = 0 ∧ acctMktInsFronted mPost = 0) ∧
      SameOutside c c2 (fun k => k = k0 ∨ k = k1) := by
  rw [serializeTxWithCpi_default] at hOk; let sPre := serializeTx c metas signers ix df.percProgId; let specs := txAccSpecs c metas signers
  have hv := hB.valid_input df.percProgId; have hSp0 : StackRoom sPre 128 := stackRoom_serializeTx c metas signers ix df.percProgId (by decide)
  unfold Program.handleCreateMarket at hOk; rcases (bind_ok_iff ..).mp hOk with ⟨⟨_, _, _, _, _, _⟩, _, hP, hOk⟩
  rcases hv.parseStrict4_ok hP with ⟨rfl, hLen4, rfl, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, _, _⟩
  have hMLen : 4 ≤ metas.length := by rw [txAccSpecs_length] at hLen4; exact hLen4
  obtain ⟨h0, h1⟩ : 0 < metas.length ∧ 1 < metas.length := ⟨by omega, by omega⟩
  have ⟨_, hOk⟩ := bind_require_ok hOk; rcases bind_pureM_ok (pureM_prog_requireWritable _) hOk with ⟨_, hWrtD, hOk⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hOk with ⟨_, hChkD, hOk⟩; rcases bind_pureM_ok (pureM_prog_checkFreshAccount _ _ _) hOk with ⟨_, hChkM, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hOk with ⟨_, _, hOk⟩
  let k0 := (metas[0]'h0).key; let k1 := (metas[1]'h1).key
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hWrtD).1
  obtain ⟨dPre, hdPre, hdLive, hdV, _, _, _⟩ := Spec.requireDexAcct_ok rfl hB h0 hnd0 hChkD
  obtain ⟨hWrt1, mPre, hmPre, hmOwn, hmSz, hmMag⟩ := slot_checked_fresh4 hB h1 hnd1 (by decide) hChkM
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hOr1 : c.acctOrEmpty k1 = mPre := by unfold Chain.acctOrEmpty; rw [hmPre]
  have hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) := slot_nonDup_data_spanValid (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz])
  have hOk := bind_loadU64_ok hOk; have hOk := bind_loadU64_ok hOk; have hOk := bind_loadU64_ok hOk; have hOk := bind_loadU64_ok hOk; have hOk := bind_loadU64_ok hOk
  have hOk := bind_loadU64_ok hOk; have hOk := bind_loadU64_ok hOk; have hOk := bind_loadU64_ok hOk; have hOk := bind_loadU64_ok hOk
  rcases do_if_val_jp_ok hOk with ⟨_, sF, hFndL, hOk⟩
  have hsF : sF = sPre := by by_cases h : UInt64.ofNat ix.size ≥ 121 <;> simp only [h, ↓reduceIte, loadU64_ok_iff, pure_ok_iff] at hFndL <;> exact hFndL.2
  subst sF; rcases do_if_val_jp_ok hOk with ⟨_, sMF, hMFL, hOk⟩
  have hsMF : sMF = sPre := by by_cases h : UInt64.ofNat ix.size ≥ 123 <;> simp only [h, ↓reduceIte, loadU16_ok_iff, pure_ok_iff] at hMFL <;> exact hMFL.2
  subst sMF; have ⟨_, hOk⟩ := bind_require_ok hOk; have ⟨_, hOk⟩ := bind_require_ok hOk; rcases do_if_then2_jp_ok hOk with ⟨sZ, hZ, hOk⟩
  have hsZ : sZ = sPre := by rcases (do_when_ok_iff ..).mp hZ with ⟨_, hZ⟩ | ⟨_, hZ⟩; exact ((require_ok_iff ..).mp (bind_require_ok hZ).2).2; exact hZ
  subst sZ; have ⟨_, hOk⟩ := bind_require_ok hOk; have ⟨_, hOk⟩ := bind_require_ok hOk; have ⟨_, hOk⟩ := bind_require_ok hOk; have ⟨_, hOk⟩ := bind_require_ok hOk
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hOk with ⟨_, _, hOk⟩; rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hOk with ⟨_, _, hOk⟩
  have ⟨_, hOk⟩ := bind_require_ok hOk; have ⟨_, hOk⟩ := bind_require_ok hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sC, hChkF, hOk⟩; have ⟨hsC, _⟩ := kernel_checkFundingCfg_spec _ sPre sC hChkF; subst sC
  rcases (bind_ok_iff ..).mp hOk with ⟨initNot, sN, hMulN, hOk⟩
  have ⟨_, _, _, _, _, hStN, hAccN, _, _⟩ := MathSpecs.mulDiv64Ceil_full_spec _ _ POS_SCALE initNot sPre sN (hSp0.mono (by omega)) hMulN
  have ⟨_, hOk⟩ := bind_require_ok hOk; have hOk := bind_loadU64_ok hOk; rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hOk with ⟨_, _, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s1, hs1, hWriteM⟩; rw [storeU64_ok_iff] at hs1
  have hSp1 : StackRoom s1 48 := by have := hStN.room_after (need := 48) (hSp0.mono (by omega)); unfold StackRoom at this ⊢; rw [hs1]; exact this
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1); have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; have hS : MktOff.size.toNat = 464 := rfl
  have hmLo : ACC_MEM_LO.toNat ≤ mData.toNat := by dsimp only [mData, specs]; have := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; omega); have := hI1.1; omega
  obtain ⟨hWMOut, hPostZero, hPostMag⟩ := op2_mktInit_writes_spec hmLo hmV hSp1 hWriteM
  have hMemW : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.nextMarketId) 8 x ∨ inSpan (mData + 0) MktOff.size x) → sPost.mem x = sPre.mem x := fun x hx hw => by
    have hNotSt : ¬ x.toNat < STACK_MEM_HI.toNat := by have := stack_le_accLo; omega
    have hD72 := ptr_add (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.nextMarketId 72 (by have := hdV.2; have : DexOff.size.toNat = 136 := rfl; omega)
    have hDNW : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.nextMarketId).toNat + 8 ≤ 2 ^ 64 := by dsimp only [specs] at hdV ⊢; rw [hD72]; have := hdV.2; have : DexOff.size.toNat = 136 := rfl; omega
    rw [hWMOut x hx (fun hm => hw (Or.inr (by rw [u64_add_0]; exact ⟨hm.1, by change x.toNat < mData.toNat + MktOff.size.toNat; exact hm.2⟩))), hs1, mem_writeU64_outside_span _ _ x _ hDNW (fun hd => hw (Or.inl hd)), hAccN x hNotSt]
  obtain ⟨hClean, ⟨dPost, hdPost, _, hdPSz, _, _, _, _⟩, ⟨mPost, hmPost, hmPOwn, hmPSz, _, _, hmPU32, hmPU64⟩⟩ :=
    dirty2_data_slot_frame hB h0 h1 (by omega) hnd0 hnd1 hWrt0 hWrt1 hdPre hmPre (by decide) (by rw [hdLive.2.1]; decide) (by decide) (by rw [hmSz]; decide) hMemW
  have hMPostZero : ∀ off : UInt64, ((176 ≤ off.toNat ∧ off.toNat + 8 ≤ 240) ∨ (360 ≤ off.toNat ∧ off.toNat + 8 ≤ 368)) → byteArrayReadU64 mPost.data off.toNat = 0 := fun off ho => by
    have hS : MktOff.size.toNat = 464 := rfl; rw [hmPU64 off.toNat (by rw [hmSz]; omega), UInt64.ofNat_toNat]; exact hPostZero off ho
  refine ⟨hMLen, ⟨dPre, dPost, hdPre, hdLive, hdPost, hdPSz.trans hdLive.2.1⟩,
    ⟨mPre, mPost, hmPre, hmMag, hmSz, hmPost, ⟨hmPOwn.trans hmOwn, hmPSz.trans hmSz, by unfold acctMagic; rw [hmPU32 0 (by rw [hmSz]; decide)]; exact hPostMag⟩,
      hMPostZero MktOff.oiLong (Or.inl ⟨by decide, by decide⟩), hMPostZero MktOff.oiShort (Or.inl ⟨by decide, by decide⟩),
      hMPostZero MktOff.rawBasisLong (Or.inl ⟨by decide, by decide⟩), hMPostZero MktOff.rawBasisShort (Or.inl ⟨by decide, by decide⟩),
      hMPostZero MktOff.realizedPool (Or.inl ⟨by decide, by decide⟩), hMPostZero MktOff.totalPosPnl (Or.inl ⟨by decide, by decide⟩), hMPostZero MktOff.insFronted (Or.inr ⟨by decide, by decide⟩)⟩,
    slotsClean_toSameOutside hB hClean⟩

/-- **Op 2 (`CreateMarket`) Genesis Establishment**:
    Directly on compiled `Program.handleCreateMarket`, given a `Nodup` cover `pflKeys` of all
    live `df` portfolios in `c` with no active leg pointing to `newMktKey`, establishes
    `ChainMktCreationRules`, `ChainMktPnlSolventInv`, and `ChainMktLegCoherent` at `newMktKey`. -/
theorem op2_createMarket_establishes_pnlSolvent_and_creationRules
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {newMktKey : Pubkey} {pflKeys : List Pubkey} {sPost : SvmState}
    (hNd : pflKeys.Nodup) (hCover : ∀ pKey p, c.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hNoLegsPre : ∀ pKey p, c.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → ∀ i < MAX_LEGS.toNat, acctLegActive p i ≠ 0 → acctLegMarket p i ≠ newMktKey)
    (hNewKey : ∀ h1 : 1 < metas.length, (metas[1]'h1).key = newMktKey) (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleCreateMarket ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId defaultCpiHandler) = .ok () sPost) :
    let c2 := commitTx c metas signers sPost
    ChainMktCreationRules df c2 newMktKey ∧ ChainMktPnlSolventInv df c2 newMktKey pflKeys ∧ ChainMktLegCoherent df c2 newMktKey := by
  have hRules := ProofA_ExactRules.proofA_op2_createMarket_exports_margin_rules df c metas signers ix sPost hB (by rwa [← serializeTxWithCpi_default])
  obtain ⟨hLen4, _, _, _, _, _, _, _, _, _, _, _, hM2⟩ := hRules; have h1 : 1 < metas.length := by omega
  obtain ⟨_, _, hRulesOut, _, _, _, _, _⟩ := hM2 h1; rw [hNewKey h1] at hRulesOut
  obtain ⟨_, ⟨_, dPost, _, _, hdPost, hdPSz⟩, ⟨_, mPost, _, _, _, hmPost, hmPLive, hOiL0, hOiS0, hRL0, hRS0, hPool0, hTot0, hFr0⟩, hSame⟩ := op2_createMarket_mem_facts hB hOk
  rw [hNewKey h1] at hmPost hSame; let k0 := (metas[0]'(by omega)).key; let c2 := commitTx c metas signers sPost
  have hPflBack : ∀ pKey p, c2.accts pKey = some p → isLivePflAcct df.percProgId p → ∃ a, c.accts pKey = some a ∧ AcctSameData p a := fun pKey p hp hLP =>
    (hSame pKey fun h => h.elim (fun h0 => by subst h0; rw [hdPost] at hp; cases hp; exact not_livePfl_of_sz (by rw [hdPSz]; decide) hLP)
      (fun h1' => by subst h1'; rw [hmPost] at hp; cases hp; exact absurd hmPLive.2.2 (by rw [hLP.2.2]; exact Ne.symm magic_mkt_ne_pfl))).2 p hp (by rw [hLP.2.1]; decide)
  have hCover' : ∀ pKey p, c2.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys := fun pKey p hP hLP hDP => by
    obtain ⟨a, hA, hS⟩ := hPflBack pKey p hP hLP; exact hCover pKey a hA ((acctSameData_livePfl hS).mp hLP) (by simp [acctPflDex, ← hS.2]; exact hDP)
  have hNoLegsPost : ∀ pKey p, c2.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → ∀ i < MAX_LEGS.toNat, acctLegActive p i ≠ 0 → acctLegMarket p i ≠ newMktKey :=
    fun pKey p hp hLP hDP i hi hA => by
      obtain ⟨a, hA0, hS⟩ := hPflBack pKey p hp hLP; simpa [acctLegMarket, hS.2] using hNoLegsPre pKey a hA0 ((acctSameData_livePfl hS).mp hLP) (by simp [acctPflDex, ← hS.2]; exact hDP) i hi (by simpa [acctLegActive, hS.2] using hA)
  exact ⟨hRulesOut, pnlSolventInv_genesis hNd hCover' hmPost hOiL0 hOiS0 hRL0 hRS0 hPool0 hTot0 hFr0 fun pKey _ => hNoLegsPost pKey, coherent_established_at_createMarket hNoLegsPost⟩

/-- **Op 2 (`CreateMarket`)** preserves `ChainMktPnlSolventInv ∧ ChainMktLegCoherent` for any
    existing live market `mktKey` (`checkFreshAccount` guarantees `newMktKey ≠ mktKey`). -/
theorem op2_createMarket_preserves_pnlSolvent_of_live
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {mktKey : Pubkey} {pflKeys : List Pubkey} {sPost : SvmState}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys) (hCoh : ChainMktLegCoherent df c mktKey) (hLiveM : ∃ m, c.accts mktKey = some m ∧ isLiveMktAcct df.percProgId m)
    (hB : AgaveTxBounds c metas signers ix) (hOk : Program.handleCreateMarket ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId defaultCpiHandler) = .ok () sPost) :
    ∃ pflKeys', ChainMktPnlSolventInv df (commitTx c metas signers sPost) mktKey pflKeys' ∧ ChainMktLegCoherent df (commitTx c metas signers sPost) mktKey := by
  obtain ⟨hLen4, ⟨dPre, dPost, hdPre, hdLive, hdPost, hdPSz⟩, ⟨mPre, mPost, hmPre, hmMag, _, hmPost, hmPLive, _, _, _, _, _, _, _⟩, hSame⟩ := op2_createMarket_mem_facts hB hOk
  exact dirty_noLive_preserves_pnlSolvent hInv hCoh (fun k => k = (metas[0]'(by omega)).key ∨ k = (metas[1]'(by omega)).key) hSame
    (fun _ a hd hA => by rcases hd with rfl | rfl; rw [hdPre] at hA; cases hA; exact isLiveDexAcct_not_pfl hdLive; rw [hmPre] at hA; cases hA; exact (not_live_of_magic0 df.percProgId hmMag).2.2.1)
    fun k a' hd hA' => by
      rcases hd with rfl | rfl
      · rw [hdPost] at hA'; cases hA'; exact (not_live_of_sz (by rw [hdPSz]; decide) (by rw [hdPSz]; decide)).imp id fun h _ hm => absurd hm h
      · rw [hmPost] at hA'; cases hA'; refine ⟨fun h => absurd hmPLive.2.2 (by rw [h.2.2]; exact Ne.symm magic_mkt_ne_pfl), fun hk _ _ => ?_⟩
        obtain ⟨m, hm, hLM⟩ := hLiveM; rw [← hk, hmPre] at hm; cases hm; exact absurd hLM (not_live_of_magic0 df.percProgId hmMag).2.1

/-- **Op 5 (`InitPortfolio`)** preserves `ChainMktPnlSolventInv ∧ ChainMktLegCoherent`. -/
theorem op5_initPortfolio_preserves_pnlSolvent
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {mktKey : Pubkey} {pflKeys : List Pubkey} {sPost : SvmState}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys) (hCoh : ChainMktLegCoherent df c mktKey) (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleInitPortfolio ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId defaultCpiHandler) = .ok () sPost) :
    ∃ pflKeys', ChainMktPnlSolventInv df (commitTx c metas signers sPost) mktKey pflKeys' ∧ ChainMktLegCoherent df (commitTx c metas signers sPost) mktKey := by
  rw [serializeTxWithCpi_default] at hOk
  let sPre := serializeTx c metas signers ix df.percProgId; let specs := txAccSpecs c metas signers
  have hv := hB.valid_input df.percProgId; unfold Program.handleInitPortfolio at hOk; rcases (bind_ok_iff ..).mp hOk with ⟨⟨_, _, _, _, _⟩, _, hP, hOk⟩
  rcases hv.parseStrict3_ok hP with ⟨rfl, hLen3, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, _⟩
  have hMLen : 3 ≤ metas.length := by rw [txAccSpecs_length] at hLen3; exact hLen3
  obtain ⟨h0, h1⟩ : 0 < metas.length ∧ 1 < metas.length := ⟨by omega, by omega⟩; let pNew := (metas[1]'h1).key
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hOk with ⟨_, _, hOk⟩; rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hOk with ⟨_, _, hOk⟩
  rcases bind_pureM_ok (pureM_prog_checkFreshAccount _ _ _) hOk with ⟨_, hChkF, hOk⟩
  obtain ⟨hWrt1, fPre, hfPre, _, hfSz, hfMag⟩ := slot_checked_fresh4 hB h1 hnd1 (by decide) hChkF
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hOr1 : c.acctOrEmpty pNew = fPre := by unfold Chain.acctOrEmpty; rw [hfPre]
  have hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) := slot_nonDup_data_spanValid (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfSz])
  rcases (bind_ok_iff ..).mp hOk with ⟨⟨⟩, s1, hs1, hTail⟩; let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
  have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hFD : fData.toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat + 88 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; omega)
  have hFNW : fData.toNat + 976 < 2 ^ 64 := by have : PflOff.size.toNat = 976 := rfl; have h2 := hfV.2; change fData.toNat + PflOff.size.toNat < 2 ^ 64 at h2; omega
  have hZW := zeroWordsLoop_writesWithin fData 0 (PflOff.size >>> 3) (by rw [u64_add_0]; have : (PflOff.size >>> 3).toNat * 8 = 976 := (by decide); omega) (by decide) sPre () s1 hs1
  have hZMem := zeroWordsLoop_mem_zero fData 0 (PflOff.size >>> 3) sPre s1 (by change 0 + (PflOff.size >>> 3).toNat * 8 < 2 ^ 64; decide)
    (by change fData.toNat + 0 + (PflOff.size >>> 3).toNat * 8 < 2 ^ 64; have : (PflOff.size >>> 3).toNat * 8 = 976 := (by decide); omega) hs1
  have hTailW : WritesWithin (inSpanNat fData 88)
      (do storeU32 fData PflOff.magic MAGIC_PORTFOLIO; pubkeyCopy (fData + PflOff.dex) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
          pubkeyCopy (fData + PflOff.owner) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))) :=
    have hPC : ∀ {c : UInt64} {n : Nat} {src : Ptr}, c.toNat = n → n + 32 ≤ 88 → WritesWithin (inSpanNat fData 88) (pubkeyCopy (fData + c) src) := fun {c n src} hc _ =>
      WritesWithin.weaken (fun x hx => by unfold inSpan at hx; unfold inSpanNat; rw [u64_add_toNat_noWrap (by omega), hc] at hx; have : (32 : UInt64).toNat = 32 := rfl; omega)
        (WritesWithin.pubkeyCopy (fData + c) src (by rw [u64_add_toNat_noWrap (by omega), hc]; omega))
    WritesWithin.bind (WritesWithin.weaken (fun x hx => by unfold inSpan at hx; unfold inSpanNat; rw [show PflOff.magic = 0 from rfl, u64_add_0] at hx; have : (4 : UInt64).toNat = 4 := rfl; omega)
      (WritesWithin.storeU32 fData PflOff.magic MAGIC_PORTFOLIO (by rw [show PflOff.magic = 0 from rfl, u64_add_0]; omega))) fun _ =>
    WritesWithin.bind (hPC (c := PflOff.dex) rfl (by decide)) fun _ => hPC (c := PflOff.owner) rfl (by decide)
  have hMemOut : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpan (fData + 0) PflOff.size x → sPost.mem x = sPre.mem x := fun x _ hNF => by
    have hNF' : ¬ inSpanNat fData 976 x := fun hin => hNF (by rw [u64_add_0]; exact ⟨hin.1, by have : PflOff.size.toNat = 976 := rfl; exact hin.2⟩)
    rw [hTailW s1 () sPost hTail x (fun hin => hNF' (by unfold inSpanNat at hin ⊢; omega)), hZW x (by rw [u64_add_0]; have : (PflOff.size >>> 3).toNat * 8 = 976 := (by decide); rw [this]; exact hNF')]
  obtain ⟨hClean, fPost, hfPost, _, hfPSz, _, hfPByte, _, _⟩ := dirty1_data_slot_frame hB h1 hnd1 hWrt1 hfPre (by decide) (by rw [hfSz]; decide) hMemOut
  have hNewInact : ∀ i < MAX_LEGS.toNat, acctLegActive fPost i = 0 := fun i hi => by
    have h144 : 144 ≤ legOffNat i + LegOff.active.toNat ∧ legOffNat i + LegOff.active.toNat < 976 := by
      unfold legOffNat; rw [show PflOff.headerSize.toNat = 144 from rfl, show PflOff.legStride.toNat = 104 from rfl, show LegOff.active.toNat = 0 from rfl]
      have : MAX_LEGS.toNat = 8 := rfl; have : i * 104 ≤ 7 * 104 := Nat.mul_le_mul_right 104 (by omega); omega
    have hAi := u64_add_ofNat_toNat_noWrap (a := fData) (k := legOffNat i + LegOff.active.toNat) (by omega)
    unfold acctLegActive; rw [hfPByte _ (by rw [hfSz]; have : PflOff.size.toNat = 976 := rfl; omega)]
    change sPost.mem (fData + UInt64.ofNat (legOffNat i + LegOff.active.toNat)) = 0
    rw [hTailW s1 () sPost hTail _ (by unfold inSpanNat; omega), ← u64_add_0 fData]; exact hZMem _ (by have : (PflOff.size >>> 3).toNat * 8 = 976 := (by decide); omega)
  have ⟨hOth1, hOth2⟩ := mem_outside_dirty_of_disj (df := df) hB (Dirty := (· = pNew)) hClean; let c' := commitTx c metas signers sPost
  have hCoh' : ChainMktLegCoherent df c' mktKey := fun pKey p slotIdx hP' hLP' hDP' hi hAct hMkt =>
    if hEq : pKey = pNew then by subst hEq; rw [hfPost] at hP'; cases hP'; exact absurd (hNewInact slotIdx hi) hAct
    else hCoh pKey p slotIdx (hOth2 pKey p hEq hP' (by rw [hLP'.2.1]; decide)) hLP' hDP' hi hAct hMkt
  have hSame5 : SameOutside c c' (· = pNew) := slotsClean_toSameOutside hB hClean
  have hPflSame : ∀ pKey, pKey ≠ pNew → ∀ i, LegSidesEq df c c' mktKey pKey i := fun pKey hNe i => clean_legSide_eq (hSame5 pKey hNe).1 (hSame5 pKey hNe).2 i
  have hMktBack : ∀ m', c'.accts mktKey = some m' → isLiveMktAcct df.percProgId m' → acctMktDex m' = df.dexKey → acctMktStatus m' = STATUS_ACTIVE →
      ∃ m, c.accts mktKey = some m ∧ isLiveMktAcct df.percProgId m ∧ acctMktDex m = df.dexKey ∧ acctMktStatus m = STATUS_ACTIVE ∧ MktFieldsSame m m' := fun m' hM' hLM' hDM' hAct' =>
    have hNe : mktKey ≠ pNew := fun h => by subst h; rw [hfPost] at hM'; cases hM'; exact not_liveMkt_of_sz (by rw [hfPSz, hfSz]; decide) hLM'
    ⟨m', hOth2 mktKey m' hNe hM' (by rw [hLM'.2.1]; decide), hLM', hDM', hAct', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  by_cases hMemP : pNew ∈ pflKeys
  · refine ⟨pflKeys, pnlSolventInv_preserved_by_frame hInv (fun pKey p hP' hLP' hDP' => if hEq : pKey = pNew then hEq ▸ hMemP else hInv.2.1 pKey p (hOth2 pKey p hEq hP' (by rw [hLP'.2.1]; decide)) hLP' hDP')
        (fun pKey _ i hi => if hEq : pKey = pNew then by
          subst hEq; have hNL0 : isLiveDexPflBool df fPre = false := Bool.eq_false_iff.mpr fun h => (not_live_of_magic0 df.percProgId hfMag).2.2.1 (isLiveDexPflBool_eq_true_iff.mp h).1
          have hZ0 : ∀ sd, legSideRawBasis df c mktKey sd pNew i = 0 ∧ legSideEntryK df c mktKey sd pNew i = 0 := fun _ => by have hP : c.accts pNew = some fPre := hfPre; simp [legSideRawBasis, legSideEntryK, hP, hNL0]
          have hZE : ∀ sd, legSideEntryK df c' mktKey sd pNew i = 0 := fun _ => by have hI := hNewInact i hi; have hP : c'.accts pNew = some fPost := hfPost; unfold legSideEntryK; simp [hP, hI]
          exact ⟨(legSideRawBasis_zero_of_inactive hfPost (Or.inl (hNewInact i hi))).trans (hZ0 _).1.symm, (legSideRawBasis_zero_of_inactive hfPost (Or.inl (hNewInact i hi))).trans (hZ0 _).1.symm,
            (hZE _).trans (hZ0 _).2.symm, (hZE _).trans (hZ0 _).2.symm⟩
        else hPflSame pKey hEq i) hMktBack, hCoh'⟩
  · refine ⟨pNew :: pflKeys, pnlSolventInv_preserved_by_add_fresh_pfl hInv hMemP (fun pKey p hP' hLP' hDP' => if hEq : pKey = pNew then hEq ▸ List.mem_cons_self
          else List.mem_cons_of_mem _ (hInv.2.1 pKey p (hOth2 pKey p hEq hP' (by rw [hLP'.2.1]; decide)) hLP' hDP'))
        (fun pKey hk i _ => hPflSame pKey (fun h => hMemP (h ▸ hk)) i)
        (fun i hi => ⟨legSideRawBasis_zero_of_inactive hfPost (Or.inl (hNewInact i hi)), legSideRawBasis_zero_of_inactive hfPost (Or.inl (hNewInact i hi))⟩) hMktBack, hCoh'⟩

/-! ===========================================================================
    SECTION 4: NON-ACTIVE LIFECYCLE & CLOSE-OUT (Ops `14, 16, 17, 19, 22`)
    =========================================================================== -/

private theorem sweepDustFootprint_sub {dData mData x : UInt64} (hd : DexPtrValid dData) (hm : MktPtrValid mData) (h : SweepDustFootprint dData mData x) :
    inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x := by
  rcases h with h | h | h | h | h | h | h | h | h
  · exact Or.inr (hm.inSpan_sub (by decide) h)
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  all_goals exact Or.inr (hm.inSpan_sub (by decide) h)

private theorem spanValid_off_inSpan {b len : UInt64} (hb : SpanValid b len) {i : Nat} (hi : i < len.toNat) : inSpan b len (b + UInt64.ofNat i) :=
  have hAi := u64_add_ofNat_toNat_noWrap (a := b) (k := i) (by have := hb.2; omega); ⟨by rw [hAi]; omega, by rw [hAi]; omega⟩

private theorem spanValid_off_not_inSpan {b len : UInt64} (hb : SpanValid b len) {i : Nat} (hi : i < len.toNat)
    {off w : UInt64} (hw : off.toNat + w.toNat ≤ len.toNat) (hDisj : i < off.toNat ∨ off.toNat + w.toNat ≤ i) : ¬ inSpan (b + off) w (b + UInt64.ofNat i) := fun hin => by
  have hAi := u64_add_ofNat_toNat_noWrap (a := b) (k := i) (by have := hb.2; omega); have hOff := u64_add_toNat_noWrap (a := b) (b := off) (by have := hb.2; omega)
  unfold inSpan at hin; rw [hAi, hOff] at hin; omega

private theorem sweepDust_not_at_status {dData mData : Ptr} (hdV : DexPtrValid dData) (hmV : MktPtrValid mData)
    (hDisj : spansDisjoint dData DexOff.size mData MktOff.size) : ¬ SweepDustFootprint dData mData (mData + UInt64.ofNat 4) := fun hs =>
  have hND : ¬ inSpan dData DexOff.size (mData + UInt64.ofNat 4) := fun hi => not_inSpan_of_spansDisjoint hDisj (spanValid_off_inSpan hmV (i := 4) (by decide)) hi
  by rcases hs with h | h | h | h | h | h | h | h | h
     · exact spanValid_off_not_inSpan hmV (i := 4) (by decide) (by decide) (by decide) h
     · exact hND (hdV.inSpan_sub (by decide) h)
     · exact hND (hdV.inSpan_sub (by decide) h)
     · exact hND (hdV.inSpan_sub (by decide) h)
     · exact hND (hdV.inSpan_sub (by decide) h)
     all_goals exact spanValid_off_not_inSpan hmV (i := 4) (by decide) (by decide) (by decide) h

/-- **Op 14 (`StartWindDown`)** preserves `ChainMktPnlSolventInv ∧ ChainMktLegCoherent`. -/
theorem op14_startWindDown_preserves_pnlSolvent {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {mktKey : Pubkey} {pflKeys : List Pubkey} {sPost : SvmState}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys) (hCoh : ChainMktLegCoherent df c mktKey) (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleStartWindDown ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId defaultCpiHandler) = .ok () sPost) :
    ∃ pflKeys', ChainMktPnlSolventInv df (commitTx c metas signers sPost) mktKey pflKeys' ∧ ChainMktLegCoherent df (commitTx c metas signers sPost) mktKey := by
  rw [serializeTxWithCpi_default] at hOk; let sPre := serializeTx c metas signers ix df.percProgId
  unfold Program.handleStartWindDown at hOk; rcases (bind_ok_iff ..).mp hOk with ⟨⟨_, _, _⟩, _, hP, hOk⟩
  rcases (hB.valid_input df.percProgId).parseStrict1_ok hP with ⟨rfl, hLen1, rfl, rfl, rfl, hnd0⟩; have h0 : 0 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hOk with ⟨_, hW0, hOk⟩; rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hOk with ⟨_, hCM, hOk⟩
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hW0).1
  obtain ⟨mPre, hmPre, _, hmSz, _, _, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hCM
  have ⟨_, hOk⟩ := bind_require_ok (bind_loadU8_ok hOk); rcases (bind_ok_iff ..).mp hOk with ⟨curSlot, s1, hCk, hOk⟩
  have ⟨_, hAcc1, _⟩ := getClockSlot_step curSlot sPre s1 (stackRoom_serializeTx c metas signers ix df.percProgId (by decide)) hCk
  have ⟨_, hOk⟩ := bind_require_ok (bind_loadU64_ok (bind_loadU64_ok hOk)); rw [storeU8_ok_iff] at hOk; subst sPost
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
  obtain ⟨hClean, mPost, hmPost, _, hmPSz, _, hmPByte, _, _⟩ := dirty1_data_slot_frame hB h0 hnd0 hWrt0 hmPre (off := MktOff.status) (w := 1) (by decide) (by rw [hmSz]; decide)
    fun x _ hN => (mem_writeU8_outside _ _ x _ hN).trans (hAcc1 x (by have := stack_le_accLo; omega))
  refine dirty_noLive_preserves_pnlSolvent hInv hCoh (· = (metas[0]'h0).key) (slotsClean_toSameOutside hB hClean)
    (fun _ a hd hA hLA => by rw [hd, hmPre] at hA; cases hA; exact not_livePfl_of_sz (by rw [hmSz]; decide) hLA)
    fun _ a' hd hA' => by
      rw [hd, hmPost] at hA'; cases hA'; refine ⟨not_livePfl_of_sz (by rw [hmPSz, hmSz]; decide), fun _ _ _ => ?_⟩
      unfold acctMktStatus; rw [hmPByte MktOff.status.toNat (by rw [hmSz]; decide), show mData + UInt64.ofNat MktOff.status.toNat = mData + MktOff.status from rfl]
      dsimp only [mData, SvmState.writeU8]; simp only [beq_self_eq_true, ↓reduceIte]; decide

/-- **Op 16 (`ResolveMarket`)** preserves `ChainMktPnlSolventInv ∧ ChainMktLegCoherent`. -/
theorem op16_resolveMarket_preserves_pnlSolvent {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {mktKey : Pubkey} {pflKeys : List Pubkey} {sPost : SvmState}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys) (hCoh : ChainMktLegCoherent df c mktKey) (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleResolveMarket ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId defaultCpiHandler) = .ok () sPost) :
    ∃ pflKeys', ChainMktPnlSolventInv df (commitTx c metas signers sPost) mktKey pflKeys' ∧ ChainMktLegCoherent df (commitTx c metas signers sPost) mktKey := by
  rw [serializeTxWithCpi_default] at hOk; let sPre := serializeTx c metas signers ix df.percProgId; let specs := txAccSpecs c metas signers
  unfold Program.handleResolveMarket at hOk; rcases (bind_ok_iff ..).mp hOk with ⟨⟨_, _, _, _⟩, _, hP, hOk⟩
  rcases (hB.valid_input df.percProgId).parseStrict2_ok hP with ⟨rfl, hLen2, rfl, rfl, rfl, rfl, hnd0, hnd1⟩
  obtain ⟨h0, h1⟩ : 0 < metas.length ∧ 1 < metas.length := by rw [txAccSpecs_length] at hLen2; exact ⟨by omega, by omega⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hOk with ⟨_, hWD, hOk⟩; rcases bind_pureM_ok (pureM_prog_requireWritable _) hOk with ⟨_, hWM, hOk⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hOk with ⟨_, hCD, hOk⟩; rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hOk with ⟨_, hCM, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hOk with ⟨_, _, hOk⟩
  have hWrtD := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hWD).1
  have hWrtM := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff ..).mp hWM).1
  obtain ⟨dPre, hdPre, _, hdSz, _, hdSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hCD
  obtain ⟨mPre, hmPre, _, hmSz, _, hmSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h1 hnd1 (by decide) hCM
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0); let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
  have hdV : DexPtrValid dData := ⟨hdSpan.1, hdSpan.2⟩; have hmV : MktPtrValid mData := ⟨hmSpan.1, hmSpan.2⟩
  have hDisjDM := slots_data_disjoint (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by unfold Chain.acctOrEmpty; rw [hdPre, hdSz]) (by unfold Chain.acctOrEmpty; rw [hmPre, hmSz])
  have hOk := bind_loadU8_ok hOk; have ⟨_, hOk⟩ := bind_require_ok hOk; have hOk := bind_loadU64_ok hOk; have hOk := bind_loadU64_ok hOk; have hOk := bind_loadU64_ok hOk
  have hOk := bind_loadU64_ok hOk; have hOk := bind_loadU64_ok hOk; have ⟨_, hOk⟩ := bind_require_ok hOk; have hOk := bind_loadU64_ok hOk; have hOk := bind_loadU64_ok hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sa, hSa, hOk⟩; rw [storeU64_ok_iff] at hSa; rcases (bind_ok_iff ..).mp hOk with ⟨_, sb, hSb, hOk⟩; rw [storeU64_ok_iff] at hSb
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s1a, hS1a, hOk⟩; rw [storeU8_ok_iff] at hS1a; rcases (bind_ok_iff ..).mp hOk with ⟨_, s1, hS1, hSw⟩; rw [storeU64_ok_iff] at hS1
  have hSwMem := (kernel_sweepResolvedDust_spec dData mData s1 sPost hdV hmV hDisjDM hSw).1
  have hMemW : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ (inSpan (dData + 0) DexOff.size x ∨ inSpan (mData + 0) MktOff.size x) → sPost.mem x = sPre.mem x := fun x _ hW => by
    have hND : ¬ inSpan dData DexOff.size x := fun h => hW (Or.inl (by rwa [u64_add_0]))
    have hNM : ¬ inSpan mData MktOff.size x := fun h => hW (Or.inr (by rwa [u64_add_0]))
    have hOut : ∀ {c w : UInt64}, c.toNat + w.toNat ≤ 464 → ¬ inSpan (mData + c) w x := fun hc hi => hNM (hmV.inSpan_sub hc hi)
    rw [hSwMem x (fun hs => (sweepDustFootprint_sub hdV hmV hs).elim hND hNM), hS1, mem_writeU64_outside_span _ _ x _ (hmV.off_noWrap (off := MktOff.insFronted) (w := 8) (by decide) (by decide)).2.1 (hOut (by decide)),
        hS1a, mem_writeU8_outside _ _ x _ (hOut (by decide)), hSb, mem_writeU64_outside_span _ _ x _ (hmV.off_noWrap (off := MktOff.resolvedDen) (w := 8) (by decide) (by decide)).2.1 (hOut (by decide)),
        hSa, mem_writeU64_outside_span _ _ x _ (hmV.off_noWrap (off := MktOff.resolvedNum) (w := 8) (by decide) (by decide)).2.1 (hOut (by decide))]
  obtain ⟨hClean, ⟨dPost, hdPost, _, hdPSz, _, _, _, _⟩, ⟨mPost, hmPost, _, hmPSz, _, hmPByte, _, _⟩⟩ :=
    dirty2_data_slot_frame hB h0 h1 (by omega) hnd0 hnd1 hWrtD hWrtM hdPre hmPre (by decide) (by rw [hdSz]; decide) (by decide) (by rw [hmSz]; decide) hMemW
  have hMPostStatus : acctMktStatus mPost = STATUS_RESOLVED := by
    unfold acctMktStatus; rw [hmPByte MktOff.status.toNat (by rw [hmSz]; decide), show mData + UInt64.ofNat MktOff.status.toNat = mData + UInt64.ofNat 4 from rfl,
      hSwMem _ (sweepDust_not_at_status hdV hmV hDisjDM), hS1, mem_writeU64_outside_span _ _ _ _ (hmV.off_noWrap (off := MktOff.insFronted) (w := 8) (by decide) (by decide)).2.1
      (spanValid_off_not_inSpan hmV (i := 4) (by decide) (off := MktOff.insFronted) (w := 8) (by decide) (by decide)), hS1a, show mData + UInt64.ofNat 4 = mData + MktOff.status from rfl]
    dsimp only [mData, specs, SvmState.writeU8]; simp only [beq_self_eq_true, ↓reduceIte]
  refine dirty_noLive_preserves_pnlSolvent hInv hCoh (fun k => k = (metas[0]'h0).key ∨ k = (metas[1]'h1).key) (slotsClean_toSameOutside hB hClean)
    (fun _ a hd hA => by rcases hd with rfl | rfl; rw [hdPre] at hA; cases hA; exact not_livePfl_of_sz (by rw [hdSz]; decide); rw [hmPre] at hA; cases hA; exact not_livePfl_of_sz (by rw [hmSz]; decide))
    fun _ a' hd hA' => by
      rcases hd with rfl | rfl
      · rw [hdPost] at hA'; cases hA'; exact (not_live_of_sz (by rw [hdPSz, hdSz]; decide) (by rw [hdPSz, hdSz]; decide)).imp id fun h _ hL => absurd hL h
      · rw [hmPost] at hA'; cases hA'; exact ⟨not_livePfl_of_sz (by rw [hmPSz, hmSz]; decide), fun _ _ _ => by rw [hMPostStatus]; decide⟩

/-- **Op 17 (`ClaimResolved`)** preserves `ChainMktPnlSolventInv ∧ ChainMktLegCoherent`. -/
theorem op17_claimResolved_preserves_pnlSolvent {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {mktKey : Pubkey} {pflKeys : List Pubkey} {sPost : SvmState}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys) (hCoh : ChainMktLegCoherent df c mktKey) (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleClaimResolved ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId defaultCpiHandler) = .ok () sPost) :
    ∃ pflKeys', ChainMktPnlSolventInv df (commitTx c metas signers sPost) mktKey pflKeys' ∧ ChainMktLegCoherent df (commitTx c metas signers sPost) mktKey := by
  rw [serializeTxWithCpi_default] at hOk; let sPre := serializeTx c metas signers ix df.percProgId; let specs := txAccSpecs c metas signers
  unfold Program.handleClaimResolved at hOk; rcases (bind_ok_iff ..).mp hOk with ⟨⟨_, _, _, _, _⟩, _, hP, hOk⟩
  rcases (hB.valid_input df.percProgId).parseStrict3_ok hP with ⟨rfl, hLen3, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2⟩
  obtain ⟨h0, h1, h2⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length := by rw [txAccSpecs_length] at hLen3; exact ⟨by omega, by omega, by omega⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hOk with ⟨_, hW0, hOk⟩; rcases bind_pureM_ok (pureM_prog_requireWritable _) hOk with ⟨_, hW1, hOk⟩; rcases bind_pureM_ok (pureM_prog_requireWritable _) hOk with ⟨_, hW2, hOk⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hOk with ⟨_, hCD, hOk⟩; rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hOk with ⟨_, hCM, hOk⟩; rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hOk with ⟨_, hCF, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hOk with ⟨_, _, hOk⟩; rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hOk with ⟨_, _, hOk⟩
  have hWrtD := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hW0).1
  have hWrtM := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff ..).mp hW1).1
  have hWrtF := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h2 hnd2 ((prog_requireWritable_ok_iff ..).mp hW2).1
  obtain ⟨dPre, hdPre, _, hdSz, _, hdSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hCD
  obtain ⟨mPre, hmPre, _, hmSz, _, hmSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h1 hnd1 (by decide) hCM
  obtain ⟨fPre, hfPre, hfOwn, hfSz, hfMag, hfSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h2 hnd2 (by decide) hCF
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0); let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1); let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
  have hdV : DexPtrValid dData := ⟨hdSpan.1, hdSpan.2⟩; have hmV : MktPtrValid mData := ⟨hmSpan.1, hmSpan.2⟩; have hfV : PflPtrValid fData := ⟨hfSpan.1, hfSpan.2⟩
  let dKey := (metas[0]'h0).key; let mKey := (metas[1]'h1).key; let pKey := (metas[2]'h2).key
  have hOrD : (c.acctOrEmpty dKey).data.size = DexOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hdPre, hdSz]
  have hOrM : (c.acctOrEmpty mKey).data.size = MktOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hmPre, hmSz]
  have hOrF : (c.acctOrEmpty pKey).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hfPre, hfSz]
  have hDisjDM := slots_data_disjoint (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 hOrD hOrM
  have hDisjDF := slots_data_disjoint (progId := df.percProgId) hB h0 h2 (by omega) hnd0 hnd2 hOrD hOrF
  have hDisjMF := slots_data_disjoint (progId := df.percProgId) hB h1 h2 (by omega) hnd1 hnd2 hOrM hOrF
  have ⟨hStResB, hOk⟩ := bind_require_ok (bind_loadU8_ok hOk); rcases (bind_ok_iff ..).mp (bind_loadU64_ok hOk) with ⟨slotIdx, sF, hFind, hOk⟩
  rw [findLegLoop_pure _ (sPre.readU64 (mData + MktOff.marketId)) 0 sPre slotIdx sF hFind] at hOk
  have ⟨hSlotLtB, hOk⟩ := bind_require_ok hOk; have hSlotLt : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlotLtB)
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hOk with ⟨_, _, hOk⟩
  have ⟨hFlatB, hOk⟩ := bind_require_ok (bind_loadU64_ok (bind_loadU8_ok hOk))
  have hSidePre : sPre.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = SIDE_FLAT := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hFlatB).1
  rcases (do_if_val_jp_ok (s := sPre) (bind_loadU64_ok (bind_loadU64_ok (bind_loadU64_ok hOk)))) with ⟨pay, sPay, hPayExec, hOk⟩
  have hSpPre : StackRoom sPre 1024 := stackRoom_serializeTx c metas signers ix df.percProgId (by decide)
  have hPayMem : memEqOutside sPay.mem sPre.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by
    split at hPayExec
    · rcases (pure_ok_iff ..).mp hPayExec with ⟨_, rfl⟩; exact fun _ _ => rfl
    · exact fun x hx => (Math.mulDiv64_ok_spec _ _ _ pay sPre sPay (by have := hSpPre.1; omega) hPayExec).2.2.2 x (Or.inr (UInt64.le_iff_toNat_le.mpr (by have := hSpPre.2; omega)))
  rcases (do_if4_jp_ok (s := sPay) hOk) with ⟨sA, hPayBr, hOk⟩
  have hAMem : memEqOutside sA.mem sPay.mem (fun x => inSpan (mData + MktOff.realizedPool) 8 x ∨ inSpan (dData + DexOff.totalResidual) 8 x ∨ inSpan (fData + PflOff.capital) 8 x ∨ inSpan (dData + DexOff.totalCapital) 8 x) := by
    split at hPayBr
    · rcases (bind_ok_iff ..).mp hPayBr with ⟨_, sa1, h1', hRest⟩; rcases (bind_ok_iff ..).mp hRest with ⟨_, sa2, h2', hRest⟩; rcases (bind_ok_iff ..).mp hRest with ⟨_, sa3, h3', h4'⟩
      have h1'' := (addSubU64At_out (isAdd := false) (by have := hmV.2; have : MktOff.realizedPool.toNat = 176 := rfl; have : MktOff.size.toNat = 464 := rfl; omega) h1').2.2
      have h2'' := (addSubU64At_out (isAdd := false) (by have := hdV.2; have : DexOff.totalResidual.toNat = 112 := rfl; have : DexOff.size.toNat = 136 := rfl; omega) h2').2.2
      have h3'' := (addSubU64At_out (isAdd := true) (by have := hfV.2; have : PflOff.capital.toNat = 88 := rfl; have : PflOff.size.toNat = 976 := rfl; omega) h3').2.2
      have h4'' := (addSubU64At_out (isAdd := true) (by have := hdV.2; have : DexOff.totalCapital.toNat = 96 := rfl; have : DexOff.size.toNat = 136 := rfl; omega) h4').2.2
      intro x hx; rw [h4'' x (fun hi => hx (Or.inr (Or.inr (Or.inr hi)))), h3'' x (fun hi => hx (Or.inr (Or.inr (Or.inl hi)))), h2'' x (fun hi => hx (Or.inr (Or.inl hi))), h1'' x (fun hi => hx (Or.inl hi))]
    · rcases (pure_ok_iff ..).mp hPayBr with ⟨_, rfl⟩; exact memEqOutside_refl _ _
  rcases (do_if_jp_ok (s := sA) hOk) with ⟨sB, hPosBr, hOk⟩
  have hBMem : memEqOutside sB.mem sA.mem (fun x => inSpan (mData + MktOff.totalPosPnl) 8 x) := by
    split at hPosBr
    · exact (addSubU64At_out (isAdd := false) (by have := hmV.2; have : MktOff.totalPosPnl.toNat = 192 := rfl; have : MktOff.size.toNat = 464 := rfl; omega) hPosBr).2.2
    · rcases (pure_ok_iff ..).mp hPosBr with ⟨_, rfl⟩; exact memEqOutside_refl _ _
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sC, hSPnl, hOk⟩; rw [storeU64_ok_iff] at hSPnl; rcases (bind_ok_iff ..).mp hOk with ⟨_, sD, hFree, hSw⟩
  have hFreeSpec := kernel_freeLegIfEmpty_spec _ slotIdx sC sD hfV hSlotLt hFree; have hFreeSt := kernel_freeLegIfEmpty_state _ slotIdx sC sD hfV hSlotLt hFree
  have hSwMem := (kernel_sweepResolvedDust_spec _ _ sD sPost hdV hmV hDisjDM hSw).1
  let lp := Program.legPtrAt fData slotIdx; have hLpV := legPtrAt_spanValid hfV hSlotLt
  have hPosNW : (lp + LegOff.posPnl).toNat + 8 ≤ 2 ^ 64 := by have hLS : PflOff.legStride.toNat = 104 := rfl; have hPN : LegOff.posPnl.toNat = 64 := rfl; dsimp only [lp, fData] at hLpV ⊢; have := hLpV.2; rw [ptr_add (b := Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdx) LegOff.posPnl 64 (by omega) rfl]; omega
  have hMemC : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpan dData DexOff.size x → ¬ inSpan mData MktOff.size x → ¬ inSpan (fData + PflOff.capital) 8 x → ¬ inSpan (lp + LegOff.posPnl) 8 x → sC.mem x = sPre.mem x := fun x hx hND hNM hNC hNP => by
    have hNA : ¬ (inSpan (mData + MktOff.realizedPool) 8 x ∨ inSpan (dData + DexOff.totalResidual) 8 x ∨ inSpan (fData + PflOff.capital) 8 x ∨ inSpan (dData + DexOff.totalCapital) 8 x) := by
      rintro (h | h | h | h); exact hNM (hmV.inSpan_sub (by decide) h); exact hND (hdV.inSpan_sub (by decide) h); exact hNC h; exact hND (hdV.inSpan_sub (by decide) h)
    rw [hSPnl, mem_writeU64_outside_span _ _ x _ hPosNW hNP, hBMem x (fun hi => hNM (hmV.inSpan_sub (by decide) hi)), hAMem x hNA, hPayMem x (by omega)]
  let W17 : UInt64 → Prop := fun x => inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan (fData + PflOff.capital) 8 x ∨ inSpan lp PflOff.legStride x
  have hMemW : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W17 x → sPost.mem x = sPre.mem x := fun x hx hw => by
    have hND : ¬ inSpan dData DexOff.size x := fun h => hw (Or.inl h); have hNM : ¬ inSpan mData MktOff.size x := fun h => hw (Or.inr (Or.inl h))
    have hNC : ¬ inSpan (fData + PflOff.capital) 8 x := fun h => hw (Or.inr (Or.inr (Or.inl h))); have hNL : ¬ inSpan lp PflOff.legStride x := fun h => hw (Or.inr (Or.inr (Or.inr h)))
    rw [hSwMem x (fun hs => (sweepDustFootprint_sub hdV hmV hs).elim hND hNM), hFreeSpec.1 x hNL, hMemC x (Nat.le_trans stack_le_accLo hx) hND hNM hNC (fun hi => hNL (hLpV.inSpan_sub (by decide) hi))]
  have hNotW_hdr : ∀ {a : Nat} (ha : a < 3) (hnda : ((txAccSpecs c metas signers)[a]'(by rw [txAccSpecs_length]; omega)).isDup = false) x, inSlotOwnerDataLen (accPtr ACC_MEM_LO specs a) x → ¬ W17 x := fun ha hnda x hx hw => by
    rcases hw with hd | hm | hc | hl
    · rw [← u64_add_0 dData] at hd; exact slot_hdr_not_in_slot df.percProgId hB (by omega) hnda h0 hnd0 (by decide) hOrD (by decide) hx hd
    · rw [← u64_add_0 mData] at hm; exact slot_hdr_not_in_slot df.percProgId hB (by omega) hnda h1 hnd1 (by decide) hOrM (by decide) hx hm
    · exact slot_hdr_not_in_slot df.percProgId hB (by omega) hnda h2 hnd2 (off := PflOff.capital) (w := 8) (by decide) hOrF (by decide) hx hc
    · exact slot_hdr_not_in_slot df.percProgId hB (by omega) hnda h2 hnd2 (off := 0) (w := PflOff.size) (by decide) hOrF (by decide) hx (by simpa [u64_add_0] using legPtrAt_inSpan_pfl hfV hSlotLt hl)
  obtain ⟨dPost, hdPost, _, hdPSz, _, _, _, _⟩ := slot_read_of_outside hB h0 hnd0 rfl hWrtD hdPre hMemW (hNotW_hdr (by omega) hnd0)
  obtain ⟨mPost, hmPost, _, hmPSz, _, hmPByte, _, _⟩ := slot_read_of_outside hB h1 hnd1 rfl hWrtM hmPre hMemW (hNotW_hdr (by omega) hnd1)
  obtain ⟨fPost, hfPost, hfPOwn, hfPSz, hfByte, hfPByte, _, _⟩ := slot_read_of_outside hB h2 hnd2 rfl hWrtF hfPre hMemW (hNotW_hdr (by omega) hnd2)
  have hSz976 : PflOff.size.toNat = 976 := rfl; have hLS104 : PflOff.legStride.toNat = 104 := rfl; have hHS144 : PflOff.headerSize.toNat = 144 := rfl
  have hMPostStatus : acctMktStatus mPost = STATUS_RESOLVED := by
    unfold acctMktStatus; rw [hmPByte MktOff.status.toNat (by rw [hmSz]; decide), show MktOff.status.toNat = 4 from rfl]
    have h4In := spanValid_off_inSpan hmV (i := 4) (by decide)
    have hNF : ¬ inSpan fData PflOff.size (mData + UInt64.ofNat 4) := fun hi => not_inSpan_of_spansDisjoint hDisjMF.symm h4In hi
    have hND : ¬ inSpan dData DexOff.size (mData + UInt64.ofNat 4) := fun hi => not_inSpan_of_spansDisjoint hDisjDM h4In hi
    rw [hSwMem _ (sweepDust_not_at_status hdV hmV hDisjDM), hFreeSpec.1 _ (fun hf => hNF (legPtrAt_inSpan_pfl hfV hSlotLt hf)),
        hSPnl, mem_writeU64_outside_span _ _ _ _ hPosNW (fun hs => hNF (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) hs))),
        hBMem _ (spanValid_off_not_inSpan hmV (i := 4) (by decide) (off := MktOff.totalPosPnl) (w := 8) (by decide) (by decide)),
        hAMem _ (fun h => by rcases h with h | h | h | h; exact spanValid_off_not_inSpan hmV (by decide) (by decide) (by decide) h; exact hND (hdV.inSpan_sub (by decide) h); exact hNF (hfV.inSpan_sub (by decide) h); exact hND (hdV.inSpan_sub (by decide) h)),
        hPayMem _ (by dsimp only [mData, specs] at h4In ⊢; have := h4In.1; have := hmV.1; have := stack_le_accLo; omega), show (mData + UInt64.ofNat 4 : Ptr) = mData + MktOff.status from rfl]; exact beq_iff_eq.mp hStResB
  have hFNotW : ∀ {i : Nat}, i < 976 → ¬ (88 ≤ i ∧ i < 96) → ¬ inSpan lp PflOff.legStride (fData + UInt64.ofNat i) → ¬ W17 (fData + UInt64.ofNat i) := fun {i} hi hNC hNL hw => by
    have hInF := spanValid_off_inSpan hfV (i := i) (by omega); rcases hw with hd | hm | hc | hl
    exact not_inSpan_of_spansDisjoint hDisjDF.symm hd hInF; exact not_inSpan_of_spansDisjoint hDisjMF.symm hm hInF
    exact absurd hc (spanValid_off_not_inSpan hfV (by omega) (off := PflOff.capital) (w := 8) (by decide) (by have : PflOff.capital.toNat = 88 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega)); exact hNL hl
  have hFNotW_hdr : ∀ i < 88, ¬ W17 (fData + UInt64.ofNat i) := fun i hi => hFNotW (by omega) (by omega) fun hl =>
    not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfV hSlotLt) hl (spanValid_off_inSpan ⟨hfV.1, by have := hfV.2; omega⟩ (by omega))
  have hClean17 : SlotsCleanOutside c metas signers ix df.percProgId sPost (fun k => k = dKey ∨ k = mKey ∨ k = pKey) := slot_clean_of_out hB hMemW fun _ hw => by
    rcases hw with hd | hm | hc | hl
    · rw [← u64_add_0 dData] at hd; exact ⟨0, h0, Or.inl rfl, hnd0, inSpan_sub_inSlotFull (progId := df.percProgId) hB h0 hnd0 hOrD (by decide) hd⟩
    · rw [← u64_add_0 mData] at hm; exact ⟨1, h1, Or.inr (Or.inl rfl), hnd1, inSpan_sub_inSlotFull (progId := df.percProgId) hB h1 hnd1 hOrM (by decide) hm⟩
    · exact ⟨2, h2, Or.inr (Or.inr rfl), hnd2, inSpan_sub_inSlotFull (progId := df.percProgId) hB h2 hnd2 hOrF (by decide) hc⟩
    · exact ⟨2, h2, Or.inr (Or.inr rfl), hnd2, inSpan_sub_inSlotFull (progId := df.percProgId) hB h2 hnd2 hOrF (off := 0) (w := PflOff.size) (by decide) (by simpa [u64_add_0] using legPtrAt_inSpan_pfl hfV hSlotLt hl)⟩
  refine dirty_onePfl_preserves_pnlSolvent hInv hCoh hB _ hClean17 (Or.inr (Or.inr rfl)) hfPre hfPost ⟨hfOwn, hfSz, hfMag⟩ hfPOwn hfPSz
    (Spec.byteArrayReadU32_eq_of_bytes fun j hj => by simpa using hfByte j (by rw [hfSz]; omega) (hFNotW_hdr j (by omega)))
    (Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => hfByte (PflOff.dex.toNat + j) (by rw [hfSz]; have : PflOff.dex.toNat = 24 := rfl; omega) (hFNotW_hdr (PflOff.dex.toNat + j) (by have : PflOff.dex.toNat = 24 := rfl; omega)))
    (fun _ a hd hne hA => by rcases hd with rfl | rfl | rfl; rw [hdPre] at hA; cases hA; exact not_livePfl_of_sz (by rw [hdSz]; decide); rw [hmPre] at hA; cases hA; exact not_livePfl_of_sz (by rw [hmSz]; decide); exact absurd rfl hne)
    (fun _ a' hd hne hA' => by
      rcases hd with rfl | rfl | rfl
      · rw [hdPost] at hA'; cases hA'; exact (not_live_of_sz (by rw [hdPSz, hdSz]; decide) (by rw [hdPSz, hdSz]; decide)).elim fun h1 h2 => ⟨fun h => absurd h h2, h1⟩
      · rw [hmPost] at hA'; cases hA'; exact ⟨fun _ _ hAct => by rw [hMPostStatus] at hAct; exact absurd hAct (by decide), not_livePfl_of_sz (by rw [hmPSz, hmSz]; decide)⟩
      · exact absurd rfl hne)
    fun idx hi => by
      have hM8 : MAX_LEGS.toNat = 8 := rfl; have hLOff : legOffNat idx = 144 + idx * 104 := rfl
      by_cases hIs : idx = slotIdx.toNat
      · subst hIs; have hEqLP : ∀ (o : Nat), o < 64 → fData + UInt64.ofNat (legOffNat slotIdx.toNat + o) = lp + UInt64.ofNat o := fun o ho => by
          have := legPtrAt_add_eq hfV hSlotLt (off := o) (by omega); simp only [UInt64.ofNat_toNat] at this; exact this.symm
        rcases hFreeSt with rfl | ⟨_, _, hZeroA⟩
        · refine Or.inl (pfl_legSlot_eq_of_lt64 fun o ho => ?_)
          have hxLp := spanValid_off_inSpan hLpV (i := o) (by omega); have hxPfl := legPtrAt_inSpan_pfl hfV hSlotLt hxLp
          have hxLo : STACK_MEM_HI.toNat ≤ (lp + UInt64.ofNat o).toNat := Nat.le_trans hfV.1 hxPfl.1
          have hND : ¬ inSpan dData DexOff.size (lp + UInt64.ofNat o) := fun h => not_inSpan_of_spansDisjoint hDisjDF.symm h hxPfl
          have hNM : ¬ inSpan mData MktOff.size (lp + UInt64.ofNat o) := fun h => not_inSpan_of_spansDisjoint hDisjMF.symm h hxPfl
          have hNC : ¬ inSpan (fData + PflOff.capital) 8 (lp + UInt64.ofNat o) := fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfV hSlotLt) hxLp (SpanValid.inSpan_sub ⟨hfV.1, by have := hfV.2; omega⟩ (by decide) h)
          rw [hfPByte (legOffNat slotIdx.toNat + o) (by rw [hfSz, hLOff]; omega), hEqLP o ho, hSwMem _ (fun hs => (sweepDustFootprint_sub hdV hmV hs).elim hND hNM),
              hMemC _ hxLo hND hNM hNC (spanValid_off_not_inSpan hLpV (i := o) (by omega) (off := LegOff.posPnl) (w := 8) (by decide) (by have : LegOff.posPnl.toNat = 64 := rfl; omega)), ← hEqLP o ho]
          have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h2 hnd2 (off := legOffNat slotIdx.toNat + o) (by unfold Chain.acctOrEmpty; rw [hfPre, hfSz, hLOff]; omega)
          unfold Chain.acctOrEmpty at hR; rw [hfPre] at hR; exact hR
        · refine Or.inr ⟨?_, ?_⟩
          · have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h2 hnd2 (off := legOffNat slotIdx.toNat + 1) (by unfold Chain.acctOrEmpty; rw [hfPre, hfSz, hLOff]; omega)
            unfold Chain.acctOrEmpty at hR; rw [hfPre] at hR; unfold acctLegSide; change byteArrayRead fPre.data (legOffNat slotIdx.toNat + 1) = SIDE_FLAT
            rw [← hR, show fData + UInt64.ofNat (legOffNat slotIdx.toNat + 1) = lp + LegOff.side from hEqLP 1 (by omega)]; exact hSidePre
          · unfold acctLegActive; rw [show LegOff.active.toNat = 0 from rfl, hfPByte (legOffNat slotIdx.toNat + 0) (by rw [hfSz, hLOff]; omega), hEqLP 0 (by omega)]
            have hxPfl := legPtrAt_inSpan_pfl hfV hSlotLt (spanValid_off_inSpan hLpV (i := 0) (by decide))
            rw [hSwMem _ (fun hs => (sweepDustFootprint_sub hdV hmV hs).elim (not_inSpan_of_spansDisjoint hDisjDF.symm · hxPfl) (not_inSpan_of_spansDisjoint hDisjMF.symm · hxPfl)), show UInt64.ofNat 0 = 0 from rfl, u64_add_0]
            exact by simpa [SvmState.readU8, lp, LegOff.active, u64_add_0] using hZeroA
      · refine Or.inl (pfl_legSlot_eq_of_lt64 fun o ho => hfByte (legOffNat idx + o) (by rw [hfSz, hLOff]; have : idx * 104 ≤ 7 * 104 := Nat.mul_le_mul_right 104 (by omega); omega)
          (hFNotW (by rw [hLOff]; have : idx * 104 ≤ 7 * 104 := Nat.mul_le_mul_right 104 (by omega); omega) (by rw [hLOff]; omega) fun hl => by
            have hiU := ofNat_lt8 (by omega : idx < 8); have hNeU : UInt64.ofNat idx ≠ slotIdx := fun h => hIs (by rw [← h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
            have hInLi : inSpan (Program.legPtrAt fData (UInt64.ofNat idx)) PflOff.legStride (fData + UInt64.ofNat (legOffNat idx + o)) := by
              have hAi := u64_add_ofNat_toNat_noWrap (a := fData) (k := legOffNat idx + o) (by dsimp only [fData] at hfV ⊢; have := hfV.2; rw [hLOff]; have : idx * 104 ≤ 7 * 104 := Nat.mul_le_mul_right 104 (by omega); omega)
              have hLi := legPtrAt_toNat hfV hiU; dsimp only [fData] at hAi hLi ⊢; unfold inSpan; rw [hAi, hLi, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hLOff]; omega
            exact not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hfV hSlotLt hiU (Ne.symm hNeU)) hInLi hl))

/-- **Op 19 (`CloseAccount`)** preserves `ChainMktPnlSolventInv ∧ ChainMktLegCoherent`. -/
theorem op19_closeAccount_preserves_pnlSolvent
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {mktKey : Pubkey} {pflKeys : List Pubkey} (hCpi : VerifyCpiHandler) {sPost : SvmState}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys) (hCoh : ChainMktLegCoherent df c mktKey) (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleCloseAccount ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    ∃ pflKeys', ChainMktPnlSolventInv df (commitTx c metas signers sPost) mktKey pflKeys' ∧ ChainMktLegCoherent df (commitTx c metas signers sPost) mktKey := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix df.percProgId hCpi hB
  let sPre := serializeTx c metas signers ix df.percProgId; let sCpi := serializeTxWithCpi c metas signers ix df.percProgId hCpi; have hSL := txAccSpecs_length c metas signers
  unfold Program.handleCloseAccount at hOk; rcases (bind_ok_iff ..).mp hOk with ⟨⟨_, _, _, _, _⟩, s1, hParse, k1'⟩; obtain ⟨hs1, h3, rfl, rfl, rfl, rfl, rfl⟩ := hv.parse3_ok hParse; subst hs1
  rcases (bind_ok_iff ..).mp k1' with ⟨_, _, hND0, k2'⟩; rcases (prog_requireNonDup_ok_iff ..).mp hND0 with ⟨hM0, rfl⟩
  rcases (bind_ok_iff ..).mp k2' with ⟨_, _, hND1, k3⟩; rcases (prog_requireNonDup_ok_iff ..).mp hND1 with ⟨hM1, rfl⟩
  have hnd0 := nonDup_of_marker_on_validInput hv (by omega) hM0; have hnd1 := nonDup_of_marker_on_validInput hv (by omega) hM1
  rcases (bind_ok_iff ..).mp k3 with ⟨dest, s4, hRes, k4⟩; obtain ⟨hs4, destIdx, hDestLt, hDestCases, rfl, hndD⟩ := hv.resolveDup_slot_ok (k := 2) (prev := 1) (by omega) (by omega) hnd1 hRes; subst hs4
  rcases bind_pureM_ok (pureM_prog_requireSigner _) k4 with ⟨_, _, k5⟩; rcases (bind_ok_iff ..).mp k5 with ⟨_, _, hWA, k6⟩; rcases (prog_requireWritable_ok_iff ..).mp hWA with ⟨hWAB, rfl⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) k6 with ⟨_, _, k7⟩; rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) k7 with ⟨_, _, k8⟩
  rcases (bind_ok_iff ..).mp k8 with ⟨_, _, hOw, k9⟩; rcases (prog_requireKeyEq_ok_iff ..).mp hOw with ⟨hOwnRaw, rfl⟩
  rcases (bind_ok_iff ..).mp k9 with ⟨dlen, s10, hDlen, k10⟩; unfold AccountView.dataLen at hDlen; rcases (rawLoadU64_ok_iff ..).mp hDlen with ⟨rfl, rfl⟩
  have k11 := bind_loadU32_ok k10; have h0 : 0 < metas.length := by rw [← hSL]; omega
  have hDestLtM : destIdx < metas.length := by rw [← hSL]; exact hDestLt
  have hDestNe0 : destIdx ≠ 0 := by rcases hDestCases with h | h <;> omega
  let k0 := (metas[0]'h0).key; have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0; have hID := serializeTx_slot_info c metas signers ix df.percProgId hB hDestLtM hndD
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 (by rw [serializeTxWithCpi_readU8] at hWAB; exact hWAB)
  have hOwn0 : accOwner sCpi (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) = df.percProgId := hOwnRaw.trans (by rw [serializeTxWithCpi_readPubkey]; exact serializeTx_progId_eq c metas signers ix df.percProgId hB)
  have hBr : ∃ closeWords : UInt64, closeWords.toNat * 8 = (sCpi.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset)).toNat ∧
      ((sCpi.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) = MAGIC_PORTFOLIO ∧ sCpi.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset) = PflOff.size ∧
        Program.checkAllLegsFlatLoop (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) 0 sCpi = .ok () sCpi) ∨
       (sCpi.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) = MAGIC_MARKET ∧ sCpi.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset) = MktOff.size)) ∧
      (do Program.zeroWordsLoop (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) 0 closeWords; storeU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) 0 MAGIC_CLOSED
          let accLam ← AccountView.lamports (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0); let destLam ← AccountView.lamports (accPtr ACC_MEM_LO (txAccSpecs c metas signers) destIdx)
          AccountView.setLamports (accPtr ACC_MEM_LO (txAccSpecs c metas signers) destIdx) (← checkedAdd64 destLam accLam); AccountView.setLamports (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 0) sCpi = .ok () sPost := by
    by_cases hP : sCpi.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) = MAGIC_PORTFOLIO
    · have hPt : (sCpi.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) == MAGIC_PORTFOLIO) = true := beq_iff_eq.mpr hP
      simp only [sCpi] at hPt; simp only [hPt, ↓reduceIte] at k11; have ⟨hSzP, k12⟩ := bind_require_ok k11; rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) k12 with ⟨_, _, k13⟩
      have ⟨_, k18⟩ := bind_require_ok (bind_loadU64_ok (bind_loadU64_ok (bind_loadU64_ok (bind_loadU64_ok k13))))
      rcases (bind_ok_iff ..).mp k18 with ⟨_, sFlat, hFlat, k19⟩; have hsFlat := (kernel_checkAllLegsFlatLoop_spec _ 0 sCpi sFlat hFlat).1; subst hsFlat
      rcases (bind_ok_iff ..).mp k19 with ⟨_, _, hCw, kTail⟩; rw [pure_ok_iff] at hCw; rcases hCw with ⟨rfl, rfl⟩; exact ⟨PflOff.size >>> 3, by rw [beq_iff_eq.mp hSzP]; decide, Or.inl ⟨hP, beq_iff_eq.mp hSzP, hFlat⟩, kTail⟩
    · have hPf : (sCpi.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) == MAGIC_PORTFOLIO) = false := beq_eq_false_iff_ne.mpr hP
      simp only [sCpi] at hPf; simp only [hPf, Bool.false_eq_true, ↓reduceIte] at k11
      by_cases hM : sCpi.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) = MAGIC_MARKET
      · have hMt : (sCpi.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) == MAGIC_MARKET) = true := beq_iff_eq.mpr hM
        simp only [sCpi] at hMt; simp only [hMt, ↓reduceIte] at k11; have ⟨hSzM, k12⟩ := bind_require_ok k11; have ⟨_, k14⟩ := bind_require_ok (bind_loadU8_ok k12)
        have k15 := bind_loadU64_ok k14; have k16 := bind_loadU64_ok k15; have k17 := bind_loadU64_ok k16; have k18 := bind_loadU64_ok k17; have k19 := bind_loadU64_ok k18; have k20 := bind_loadU64_ok k19
        have k21 := bind_loadU64_ok k20; have k22 := bind_loadU64_ok k21; have k23 := bind_loadU64_ok k22; have k24 := bind_loadU64_ok k23; have k25 := bind_loadU64_ok k24; have ⟨_, k26⟩ := bind_require_ok k25
        rcases (bind_ok_iff ..).mp k26 with ⟨_, _, hCw, kTail⟩; rw [pure_ok_iff] at hCw; rcases hCw with ⟨rfl, rfl⟩; exact ⟨MktOff.size >>> 3, by rw [beq_iff_eq.mp hSzM]; decide, Or.inr ⟨hM, beq_iff_eq.mp hSzM⟩, kTail⟩
      · have hMf : (sCpi.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) == MAGIC_MARKET) = false := beq_eq_false_iff_ne.mpr hM
        simp only [sCpi] at hMf; simp only [hMf, Bool.false_eq_true, ↓reduceIte] at k11; cases k11
  rcases hBr with ⟨closeWords, hWordsEq, hKind, kTail⟩
  rcases (bind_ok_iff ..).mp kTail with ⟨_, sZ, hZero, kT1⟩; rcases (bind_ok_iff ..).mp kT1 with ⟨_, sM, hMagW, kT2⟩; rw [storeU32_ok_iff] at hMagW; subst sM
  rcases (bind_ok_iff ..).mp kT2 with ⟨_, _, hL1, kT3⟩; unfold AccountView.lamports at hL1; rcases (rawLoadU64_ok_iff ..).mp hL1 with ⟨rfl, rfl⟩
  rcases (bind_ok_iff ..).mp kT3 with ⟨_, _, hL2, kT4⟩; unfold AccountView.lamports at hL2; rcases (rawLoadU64_ok_iff ..).mp hL2 with ⟨rfl, rfl⟩
  rcases (bind_ok_iff ..).mp kT4 with ⟨_, _, hAdd, kT5⟩; rcases (checkedAdd64_ok_iff ..).mp hAdd with ⟨_, rfl, _, rfl⟩
  rcases (bind_ok_iff ..).mp kT5 with ⟨_, sL4, hSL4, kT6⟩; unfold AccountView.setLamports at hSL4 kT6; rw [rawStoreU64_ok_iff] at hSL4; subst sL4; rw [rawStoreU64_ok_iff] at kT6
  have hNW0 := hI0.2.1; have hNWD := hID.2.1; have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; have hPD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by omega)
  have hDlenNat : (sCpi.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset)).toNat = (c.acctOrEmpty k0).data.size := by rw [serializeTxWithCpi_readU64]; exact (dataSize_eq_of_slot_readU64 hB h0 hnd0 rfl).symm
  have hPreInfo : ∃ a0, c.accts k0 = some a0 ∧ a0.owner = df.percProgId ∧ 4 ≤ a0.data.size ∧ ((isLivePflAcct df.percProgId a0 ∧ ∀ i < MAX_LEGS.toNat, acctLegActive a0 i = 0) ∨ isLiveMktAcct df.percProgId a0) := by
    rcases hKind with ⟨hM, hL, hFlat⟩ | ⟨hM, hL⟩
    · obtain ⟨a0, hSome, hOwnE, hSzE, hMagE⟩ := liveKind_of_slot_check hB h0 hnd0 (by decide) hOwn0 hL hM
      have hOr : c.acctOrEmpty k0 = a0 := by unfold Chain.acctOrEmpty; rw [hSome]
      have hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) := slot_nonDup_data_spanValid (progId := df.percProgId) hB h0 hnd0 (by rw [hOr, hSzE])
      have hFl := (kernel_checkAllLegsFlatLoop_spec _ 0 sCpi sCpi hFlat).2
      refine ⟨a0, hSome, hOwnE, by rw [hSzE]; decide, Or.inl ⟨⟨hOwnE, hSzE, hMagE⟩, fun i hi => ?_⟩⟩
      have hM8 : MAX_LEGS.toNat = 8 := rfl; have hiULt := ofNat_lt8 (by omega : i < 8); have hLOff : legOffNat i = 144 + i * 104 := rfl
      have hSz976 : PflOff.size.toNat = 976 := rfl; have : i * 104 ≤ 7 * 104 := Nat.mul_le_mul_right 104 (by omega)
      have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h0 hnd0 (off := legOffNat i + LegOff.active.toNat) (by rw [hOr, hSzE, hLOff, show LegOff.active.toNat = 0 from rfl]; omega)
      rw [hOr] at hR; unfold acctLegActive; rw [hR.symm, ← legPtrAt_add_eq hfV (by omega) (by decide), ← serializeTxWithCpi_readU8 c metas signers ix df.percProgId hCpi]; exact (hFl (UInt64.ofNat i) (Nat.zero_le _) hiULt).1
    · obtain ⟨a0, hSome, hOwnE, hSzE, hMagE⟩ := liveKind_of_slot_check hB h0 hnd0 (by decide) hOwn0 hL hM; exact ⟨a0, hSome, hOwnE, by rw [hSzE]; decide, Or.inr ⟨hOwnE, hSzE, hMagE⟩⟩
  obtain ⟨a0, hA0, hOwnA0, hGe4, hKindA0⟩ := hPreInfo
  have hLamNW : ∀ p : Ptr, p.toNat + 88 < 2 ^ 64 → (p + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := fun p hp => by rw [u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)]; have : ABI.accLamportsOffset.toNat = 72 := rfl; omega
  have hAccLamNW := hLamNW (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by omega); have hDestLamNW := hLamNW (accPtr ACC_MEM_LO (txAccSpecs c metas signers) destIdx) (by omega)
  have hW8 : closeWords.toNat * 8 = (c.acctOrEmpty (metas[0]'h0).key).data.size := by dsimp only [k0] at hDlenNat; rw [hWordsEq, hDlenNat]
  have hZeroFoot := zeroWordsLoop_writesWithin (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) 0 closeWords (by rw [u64_add_0, hPD0]; have : (0 : UInt64).toNat = 0 := rfl; omega) (by have := hNW0; have : (0 : UInt64).toNat = 0 := rfl; omega) sCpi () sZ hZero
  let W19 : UInt64 → Prop := fun x => inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) (c.acctOrEmpty k0).data.size x ∨
    inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accLamportsOffset) 8 x ∨ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) destIdx + ABI.accLamportsOffset) 8 x
  have hMemOut : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W19 x → sPost.mem x = sPre.mem x := fun x _ hw => by
    have hK0Ge4 : 4 ≤ (c.acctOrEmpty k0).data.size := by unfold Chain.acctOrEmpty; rw [hA0]; exact hGe4
    rw [kT6, mem_writeU64_outside_span _ _ x _ hAccLamNW (fun h => hw (Or.inr (Or.inl h))), mem_writeU64_outside_span _ _ x _ hDestLamNW (fun h => hw (Or.inr (Or.inr h))),
        mem_writeU32_outside _ _ x _ (by rw [u64_add_0, hPD0]; omega) (fun hin => hw (Or.inl (by unfold inSpan at hin; unfold inSpanNat; rw [u64_add_0] at hin; have : (4 : UInt64).toNat = 4 := rfl; rw [← hDlenNat]; omega))),
        hZeroFoot x (fun hin => hw (Or.inl (by unfold inSpanNat at hin ⊢; rw [u64_add_0, hWordsEq, hDlenNat] at hin; exact hin))), serializeTxWithCpi_mem]
  have hDisj0D := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 hDestLtM (Ne.symm hDestNe0) hnd0 hndD
  have hPostMag : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) = MAGIC_CLOSED := by
    rw [show sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) = (sZ.writeU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) MAGIC_CLOSED).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) from by
      apply readU32_eq_of_mem_agree (by rw [u64_add_0, hPD0]; omega); intro x hx
      have hAL := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) ABI.accLamportsOffset 72 (by omega); have hDL := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) destIdx) ABI.accLamportsOffset 72 (by omega)
      have : (8 : UInt64).toNat = 8 := rfl; unfold inSpanNat at hx
      rw [kT6, mem_writeU64_outside_span _ _ x _ hAccLamNW (fun hin => by unfold inSpan at hin; rw [hAL] at hin; rw [u64_add_0, hPD0] at hx; omega),
          mem_writeU64_outside_span _ _ x _ hDestLamNW (fun hin => by unfold inSpan at hin; rw [hDL] at hin; rw [u64_add_0, hPD0] at hx; rcases hDisj0D with hL | hR <;> omega)], readU32_writeU32_same]
  have hSzK0 : (UInt64.ofNat (c.acctOrEmpty k0).data.size).toNat = (c.acctOrEmpty k0).data.size := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hB.2.1 (metas[0]'h0) (List.getElem_mem h0)))]
  have hHdr0 : ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) x → sPost.mem x = sPre.mem x := fun x hx =>
    have hS0 := slot_hdr_self_disj (progId := df.percProgId) hB h0 hnd0 hx
    hMemOut x hS0.1 fun hw => by rcases hw with hw | hw | hw; exact hS0.2.2 0 (UInt64.ofNat (c.acctOrEmpty k0).data.size) (by decide) (by unfold inSpan; unfold inSpanNat at hw; rw [u64_add_0, hSzK0]; exact hw); exact hS0.2.1 hw; exact slot_hdrOrData_disj_lam (progId := df.percProgId) hB h0 hDestLtM hnd0 hndD (inSlotOwnerDataLen_sub_inSlotHeaderOrData hx) hw
  obtain ⟨a0', hA0', hOwnA0', hSzA0', _, _, _, hU32A0', _, _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId sPost k0 a0 hB hA0 0 h0 rfl hnd0 hWrt0 (fun x hx => hHdr0 x (Or.inl hx)) (fun x hx => hHdr0 x (Or.inr hx))
  have hClosed0 : isClosedAcct df.percProgId a0' := ⟨hOwnA0'.trans hOwnA0, by rw [hSzA0']; exact hGe4, (hU32A0' 0 (by omega)).trans hPostMag⟩
  have hSame : SameOutside c (commitTx c metas signers sPost) (· = k0) := fun k hne =>
    commitTx_owner_data_unchanged_of_mem_outside (progId := df.percProgId) hB fun j hj hndj hkj => by
      have hjNe0 : j ≠ 0 := fun h => hne (by subst h; exact hkj.symm); have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
      have hAg : ∀ x, inSlotHeaderOrData (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x → sPost.mem x = sPre.mem x := fun x hx => by
        have hFull := inSlotHeaderOrData_sub_inSlotFull hIj.2.1 hx; have hNJ := slot_ne_full_disj (progId := df.percProgId) hB hj h0 hjNe0 hndj hnd0 hFull
        exact hMemOut x (by unfold inSlotFull inSpanNat at hFull; have := hIj.1; omega) fun hw => by
          rcases hw with hw | hw | hw; exact hNJ.2.2 0 (UInt64.ofNat (c.acctOrEmpty k0).data.size) (by have : (0 : UInt64).toNat = 0 := rfl; rw [this, Nat.zero_add, hSzK0]; exact Nat.le_refl _) (by unfold inSpan; unfold inSpanNat at hw; rw [u64_add_0, hSzK0]; exact hw)
          exact hNJ.2.1 hw; exact slot_hdrOrData_disj_lam (progId := df.percProgId) hB hj hDestLtM hndj hndD hx hw
      rw [← hkj]; exact ⟨fun x hx => hAg x (inSlotOwnerDataLen_sub_inSlotHeaderOrData hx), fun x hx => hAg x (Or.inr (Or.inr hx))⟩
  exact dirty_preserves_pnlSolvent hInv hCoh (· = k0) hSame
    (fun _ p hk hP hLP _ => by subst hk; rw [hA0'] at hP; cases hP; exact absurd (hClosed0.2.2.symm.trans hLP.2.2) (by decide))
    (fun pk _ hd i hi => by
      subst hd; have hNL' : isLiveDexPflBool df a0' = false := Bool.eq_false_iff.mpr fun h => absurd ((isLiveDexPflBool_eq_true_iff.mp h).1.2.2.symm.trans hClosed0.2.2) (by decide)
      rcases hKindA0 with ⟨_, hInact0⟩ | hLiveM0; simp [LegSidesEq, legSideRawBasis, legSideEntryK, hA0, hA0', hNL', hInact0 i hi]
      have hNL1 : isLiveDexPflBool df a0 = false := Bool.eq_false_iff.mpr fun h => absurd ((isLiveDexPflBool_eq_true_iff.mp h).1.2.1.symm.trans hLiveM0.2.1) (by decide); simp [LegSidesEq, legSideRawBasis, legSideEntryK, hA0, hA0', hNL1, hNL'])
    (fun hx m' hM' hLM' _ _ => by subst hx; rw [hA0'] at hM'; cases hM'; exact absurd (hClosed0.2.2.symm.trans hLM'.2.2) (by decide))
    (fun _ p _ hk hP hLP _ _ _ _ => by subst hk; rw [hA0'] at hP; cases hP; exact absurd (hClosed0.2.2.symm.trans hLP.2.2) (by decide))


/-- **Op 22 (`SetPortfolioMatcher`)** preserves `ChainMktPnlSolventInv ∧ ChainMktLegCoherent`. -/
theorem op22_setPortfolioMatcher_preserves_pnlSolvent
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {mktKey : Pubkey} {pflKeys : List Pubkey} (hCpi : VerifyCpiHandler) {sPost : SvmState}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys) (hCoh : ChainMktLegCoherent df c mktKey) (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleSetPortfolioMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    ∃ pflKeys', ChainMktPnlSolventInv df (commitTx c metas signers sPost) mktKey pflKeys' ∧ ChainMktLegCoherent df (commitTx c metas signers sPost) mktKey := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix df.percProgId hCpi hB
  let sPre := serializeTx c metas signers ix df.percProgId; let specs := txAccSpecs c metas signers; let sCpi := serializeTxWithCpi c metas signers ix df.percProgId hCpi; have hSL := txAccSpecs_length c metas signers
  unfold Program.handleSetPortfolioMatcher at hOk; rcases (bind_ok_iff ..).mp hOk with ⟨⟨_, _, _, _⟩, s1, hParse, k1⟩; rw [hv.parseIxOnly_valid] at hParse; cases hParse
  have ⟨hGe2, k2⟩ := bind_require_ok k1; have h := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe2)
  have hM2 : 2 ≤ metas.length := by have : (2 : UInt64).toNat = 2 := rfl; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64] at h; omega
  have h0 : 0 < metas.length := by omega
  rcases (bind_ok_iff ..).mp k2 with ⟨_, s2, hNxt1, k3⟩; rw [hv.nextCursor_at (k := 0) (by omega)] at hNxt1; cases hNxt1
  rcases (bind_ok_iff ..).mp k3 with ⟨_, _, hND0, k4⟩; rcases (prog_requireNonDup_ok_iff ..).mp hND0 with ⟨hM0, rfl⟩
  rcases (bind_ok_iff ..).mp k4 with ⟨_, _, hND1, k5⟩; rcases (prog_requireNonDup_ok_iff ..).mp hND1 with ⟨_, rfl⟩
  have hnd0 := nonDup_of_marker_on_validInput hv (by rw [hSL]; omega) hM0
  rcases bind_pureM_ok (pureM_prog_requireSigner _) k5 with ⟨_, _, k6⟩; rcases (bind_ok_iff ..).mp k6 with ⟨_, _, hW, k7⟩; rcases (prog_requireWritable_ok_iff ..).mp hW with ⟨hWB, rfl⟩
  rcases (bind_ok_iff ..).mp k7 with ⟨_, _, hCM, k8⟩; have hs7 := ((prog_checkOwnedMagic_ok_iff ..).mp hCM).2.2.2; subst hs7
  rcases (bind_ok_iff ..).mp k8 with ⟨_, _, hOwnEq, k9⟩; have hs8 := ((prog_requireKeyEq_ok_iff ..).mp hOwnEq).2; subst hs8
  obtain ⟨fPre, hfPre, hfOwn, hfSz, hfMag, hfSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok (serializeTxWithCpi_mem c metas signers ix df.percProgId hCpi) hB h0 hnd0 (by decide) hCM
  have hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) := ⟨hfSpan.1, hfSpan.2⟩
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 (by rw [serializeTxWithCpi_readU8] at hWB; exact hWB)
  let pKey := (metas[0]'h0).key; let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
  have hMCNW : (fData + PflOff.matcherCtx).toNat + 32 ≤ 2 ^ 64 := (hfV.off_noWrap (off := PflOff.matcherCtx) (w := 32) (by decide) (by decide)).2.1
  have hFoot : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpan (fData + PflOff.matcherCtx) 32 x → sPost.mem x = sPre.mem x := fun x _ hx => by
    have hf : memEqOutside sPost.mem sCpi.mem (inSpan (fData + PflOff.matcherCtx) 32) := by
      by_cases hGe3 : UInt64.ofNat (txAccSpecs c metas signers).length ≥ 3
      · simp only [hGe3, ↓reduceIte] at k9; rcases (bind_ok_iff ..).mp k9 with ⟨mc, s9, hNxt2, k10⟩; rw [PureM.nextCursor _ _ _ _ hNxt2] at k10
        rcases (bind_ok_iff ..).mp k10 with ⟨_, s10, hND2, k11⟩; rw [pureM_prog_requireNonDup _ _ _ _ hND2] at k11; exact WritesWithin.pubkeyCopy _ _ hMCNW _ () sPost k11
      · simp only [hGe3, ↓reduceIte] at k9
        have hW : ∀ (o : UInt64), o.toNat + 8 ≤ 32 → WritesWithin (inSpan (fData + PflOff.matcherCtx) 32) (storeU64 fData (PflOff.matcherCtx + o) 0) := fun o ho =>
          WritesWithin.weaken (fun y hy => by
            have hMCNo := (hfV.off_noWrap (off := PflOff.matcherCtx) (w := 32) (by decide) (by decide)).1; rw [(u64_add_assoc ..).symm] at hy
            unfold inSpan at hy ⊢; rw [u64_add_toNat_noWrap (by omega)] at hy; have : (8 : UInt64).toNat = 8 := rfl; have : (32 : UInt64).toNat = 32 := rfl; exact ⟨by omega, by omega⟩)
            (WritesWithin.storeU64 fData (PflOff.matcherCtx + o) 0 (by have hMCNo := (hfV.off_noWrap (off := PflOff.matcherCtx) (w := 32) (by decide) (by decide)).1; rw [(u64_add_assoc ..).symm, u64_add_toNat_noWrap (by omega)]; omega))
        exact (WritesWithin.bind (hW 0 (by decide)) fun _ => WritesWithin.bind (hW 8 (by decide)) fun _ => WritesWithin.bind (hW 16 (by decide)) fun _ => hW 24 (by decide)) _ () _ k9
    exact (hf x hx).trans (by rw [serializeTxWithCpi_mem])
  obtain ⟨hClean, fPost, hfPost, hfPOwn, hfPSz, hfByte, _, _, _⟩ := dirty1_data_slot_frame hB h0 hnd0 hWrt0 hfPre (by decide) (by rw [hfSz]; decide) hFoot
  have hByteOut : ∀ i : Nat, i < 976 → (i < 112 ∨ 144 ≤ i) → byteArrayRead fPost.data i = byteArrayRead fPre.data i := fun i hi hout =>
    hfByte i (by rw [hfSz]; exact hi) (spanValid_off_not_inSpan hfV (by have : PflOff.size.toNat = 976 := rfl; exact hi) (off := PflOff.matcherCtx) (w := 32) (by decide) (by have : PflOff.matcherCtx.toNat = 112 := rfl; have : (32 : UInt64).toNat = 32 := rfl; omega))
  refine dirty_onePfl_preserves_pnlSolvent hInv hCoh hB (· = pKey) hClean rfl hfPre hfPost ⟨hfOwn, hfSz, hfMag⟩ hfPOwn hfPSz
    (Spec.byteArrayReadU32_eq_of_bytes fun j hj => hByteOut (0 + j) (by omega) (by omega))
    (Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => hByteOut (PflOff.dex.toNat + j) (by have : PflOff.dex.toNat = 24 := rfl; omega) (by have : PflOff.dex.toNat = 24 := rfl; omega))
    (fun _ _ hd hne => absurd hd hne) (fun _ _ hd hne => absurd hd hne)
    fun idx hi => Or.inl (pfl_legSlot_eq_of_lt64 fun o ho =>
      have hLOff : legOffNat idx = 144 + idx * 104 := rfl; have hM8 : MAX_LEGS.toNat = 8 := rfl
      hByteOut (legOffNat idx + o) (by rw [hLOff]; have : idx * 104 ≤ 7 * 104 := Nat.mul_le_mul_right 104 (by omega); omega) (Or.inr (by rw [hLOff]; omega)))

/-! ===========================================================================
    SECTION 5: OP 4 (`UpdateOracle`) — `applySidePay` 0/1/2-STEP K-SHIFT
    =========================================================================== -/

private theorem sumUnrealInt_kShift_add_sub {α : Type} (rawB entryK : α → Nat → Nat) (kSide g l n : Nat) (ks : List α) (hLe : l ≤ kSide) :
    sumChainLegsInt (fun k i => (rawB k i : Int) * ((entryK k i : Int) - ((kSide + g - l : Nat) : Int))) n ks =
      sumChainLegsInt (fun k i => (rawB k i : Int) * ((entryK k i : Int) - (kSide : Int))) n ks - (sumChainLegs rawB n ks : Int) * ((g : Int) - (l : Int)) := by
  have hAdd := sumChainLegsInt_add (fun k i => (rawB k i : Int) * ((entryK k i : Int) - ((kSide + g - l : Nat) : Int))) (fun k i => (rawB k i : Int) * ((g : Int) - (l : Int))) n ks
  rw [sumChainLegsInt_congr _ (fun k i => (rawB k i : Int) * ((entryK k i : Int) - (kSide : Int))) n ks (fun k _ i _ => by
    rw [show ((kSide + g - l : Nat) : Int) = (kSide : Int) + (g : Int) - (l : Int) from by rw [Int.natCast_sub (by omega : l ≤ kSide + g), Int.natCast_add], ← Int.mul_add]; congr 1; omega),
    sumChainLegsInt_mul_const_right, sumChainLegsInt_nat_cast] at hAdd; omega

private def UpdateOracleWriteSet (mData x : UInt64) : Prop :=
  inSpan (mData + MktOff.markPrice) 8 x ∨ inSpan (mData + MktOff.lastOracleSlot) 8 x ∨ inSpan (mData + MktOff.kLong) 8 x ∨ inSpan (mData + MktOff.kShort) 8 x

private def UpdateOracleDisj (off : UInt64) : Bool :=
  ({ off := off, size := 8 } : FieldSpan).disjoint { off := MktOff.markPrice, size := 8 } &&
  ({ off := off, size := 8 } : FieldSpan).disjoint { off := MktOff.lastOracleSlot, size := 8 } &&
  ({ off := off, size := 8 } : FieldSpan).disjoint { off := MktOff.kLong, size := 8 } &&
  ({ off := off, size := 8 } : FieldSpan).disjoint { off := MktOff.kShort, size := 8 }

private def MktPnlStateOk (mData : Ptr) (s : SvmState) : Prop :=
  (s.readU64 (mData + MktOff.oiLong)).toNat = (s.readU64 (mData + MktOff.oiShort)).toNat ∧
  (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
  (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat ∧
  (s.readU64 (mData + MktOff.rawBasisLong)).toNat * (s.readU64 (mData + MktOff.adlLong)).toNat ≤ (s.readU64 (mData + MktOff.oiLong)).toNat * ADL_ONE.toNat ∧
  (s.readU64 (mData + MktOff.rawBasisShort)).toNat * (s.readU64 (mData + MktOff.adlShort)).toNat ≤ (s.readU64 (mData + MktOff.oiShort)).toNat * ADL_ONE.toNat

private theorem updateOracleWriteSet_sub_mkt {mData x : UInt64} (hm : MktPtrValid mData) (h : UpdateOracleWriteSet mData x) : inSpan mData MktOff.size x :=
  h.elim (hm.inSpan_sub (by decide)) (fun h => h.elim (hm.inSpan_sub (by decide)) (fun h => h.elim (hm.inSpan_sub (by decide)) (hm.inSpan_sub (by decide))))

private theorem updateOracleWriteSet_not_disj {mData off : UInt64} (hm : MktPtrValid mData) (ho : off.toNat + 8 ≤ 464) (hd : UpdateOracleDisj off = true)
    {x : UInt64} (hx : inSpan (mData + off) 8 x) : ¬ UpdateOracleWriteSet mData x := fun hw => by
  unfold UpdateOracleDisj at hd; simp only [Bool.and_eq_true] at hd
  have hS : MktOff.size.toNat = 464 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
  rcases hw with h | h | h | h
  · exact spanValid_field_disj hm (by omega) (by decide) hd.1.1.1 hx h
  · exact spanValid_field_disj hm (by omega) (by decide) hd.1.1.2 hx h
  · exact spanValid_field_disj hm (by omega) (by decide) hd.1.2 hx h
  · exact spanValid_field_disj hm (by omega) (by decide) hd.2 hx h

private theorem applySidePay_if_spec (mData : Ptr) (cond : Prop) [Decidable cond] (winLong : Bool) (delta : UInt64) {s s' : SvmState} (hm : MktPtrValid mData) (hSp : StackRoom s 16)
    (hok : (if cond then Program.applySidePay mData winLong delta else pure ()) s = .ok () s') :
    memEqOutside s'.mem s.mem (MemStackOr (UpdateOracleWriteSet mData)) ∧ StackStep s s' 16 ∧
    (MktPnlStateOk mData s → s'.readU64 (mData + MktOff.rawBasisLong) = s.readU64 (mData + MktOff.rawBasisLong) ∧ s'.readU64 (mData + MktOff.rawBasisShort) = s.readU64 (mData + MktOff.rawBasisShort) ∧
      MktPnlStateOk mData s' ∧ ∃ gL lL gS lS : Nat, lL ≤ (s.readU64 (mData + MktOff.kLong)).toNat ∧ lS ≤ (s.readU64 (mData + MktOff.kShort)).toNat ∧
        (s'.readU64 (mData + MktOff.kLong)).toNat = (s.readU64 (mData + MktOff.kLong)).toNat + gL - lL ∧
        (s'.readU64 (mData + MktOff.kShort)).toNat = (s.readU64 (mData + MktOff.kShort)).toNat + gS - lS ∧
        (s.readU64 (mData + MktOff.rawBasisLong)).toNat * gL ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat * lS ∧
        (s.readU64 (mData + MktOff.rawBasisShort)).toNat * gS ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat * lL) := by
  by_cases hc : cond
  · simp only [hc, ↓reduceIte] at hok; have hK := kernel_applySidePay_spec mData winLong delta s s' hm hSp hok
    refine ⟨memEqOutside_weaken hK.1 fun _ hx => hx.elim Or.inl (fun h => Or.inr (h.elim (fun hL => Or.inr (Or.inr (Or.inl hL))) (fun hS => Or.inr (Or.inr (Or.inr hS))))), hK.2.1, fun hInvSt => ?_⟩
    have hS := applySidePay_preserves_pnlSlack mData winLong delta s s' hm hSp hInvSt.1 hInvSt.2.1 hInvSt.2.2.1 hInvSt.2.2.2.1 hInvSt.2.2.2.2 hok
    refine ⟨hS.2.2.2.2.1, hS.2.2.2.2.2.1, ⟨hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩, ?_⟩
    cases winLong
    · obtain ⟨hKS, hKL, _⟩ := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl; have hPay := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [Bool.false_eq_true, ↓reduceIte] at hPay hKL hKS
      exact ⟨0, _, _, 0, by rw [← hKL]; exact Nat.le_add_left _ _, Nat.zero_le _, by rw [Nat.add_zero, ← hKL, Nat.add_sub_cancel], by rw [Nat.sub_zero, ← hKS], by simp, hPay⟩
    · obtain ⟨hKL, hKS, _⟩ := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl; have hPay := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [↓reduceIte] at hPay hKL hKS
      exact ⟨_, 0, 0, _, Nat.zero_le _, by rw [← hKS]; exact Nat.le_add_left _ _, by rw [Nat.sub_zero, ← hKL], by rw [Nat.add_zero, ← hKS, Nat.add_sub_cancel], hPay, by simp⟩
  · simp only [hc, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, rfl⟩
    exact ⟨memEqOutside_refl _ _, StackStep.refl s' 16, fun hInvSt => ⟨rfl, rfl, hInvSt, 0, 0, 0, 0, Nat.zero_le _, Nat.zero_le _, by simp, by simp, by simp, by simp⟩⟩

private def oracleTail (mData : Ptr) (oldPrice newPrice diff oiL oiS curSlot fundE6 : UInt64) (fundSign : UInt8) : SolanaM Unit := do
  let maxOiCur := if oiL > oiS then oiL else oiS
  if maxOiCur > 0 then let curNot ← Math.mulDiv64Ceil maxOiCur newPrice POS_SCALE; SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
  if newPrice > oldPrice then Program.applySidePay mData true diff else if oldPrice > newPrice then Program.applySidePay mData false diff
  if fundE6 > 0 then Program.applySidePay mData (fundSign != 0) fundE6
  storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot curSlot

private theorem oracle_tail_spec_pnl (mData : Ptr) (oldPrice newPrice diff oiL oiS curSlot fundE6 : UInt64) (fundSign : UInt8) (sT sPost : SvmState)
    (hm : MktPtrValid mData) (hSpT : StackRoom sT 64) (hOk : oracleTail mData oldPrice newPrice diff oiL oiS curSlot fundE6 fundSign sT = .ok () sPost) :
    memEqOutside sPost.mem sT.mem (MemStackOr (UpdateOracleWriteSet mData)) ∧
    (MktPnlStateOk mData sT → ∃ pGL pLL pGS pLS fGL fLL fGS fLS : Nat,
      pLL ≤ (sT.readU64 (mData + MktOff.kLong)).toNat ∧ pLS ≤ (sT.readU64 (mData + MktOff.kShort)).toNat ∧
      fLL ≤ (sT.readU64 (mData + MktOff.kLong)).toNat + pGL - pLL ∧ fLS ≤ (sT.readU64 (mData + MktOff.kShort)).toNat + pGS - pLS ∧
      (sPost.readU64 (mData + MktOff.kLong)).toNat = (sT.readU64 (mData + MktOff.kLong)).toNat + pGL - pLL + fGL - fLL ∧
      (sPost.readU64 (mData + MktOff.kShort)).toNat = (sT.readU64 (mData + MktOff.kShort)).toNat + pGS - pLS + fGS - fLS ∧
      (sT.readU64 (mData + MktOff.rawBasisLong)).toNat * pGL ≤ (sT.readU64 (mData + MktOff.rawBasisShort)).toNat * pLS ∧
      (sT.readU64 (mData + MktOff.rawBasisShort)).toNat * pGS ≤ (sT.readU64 (mData + MktOff.rawBasisLong)).toNat * pLL ∧
      (sT.readU64 (mData + MktOff.rawBasisLong)).toNat * fGL ≤ (sT.readU64 (mData + MktOff.rawBasisShort)).toNat * fLS ∧
      (sT.readU64 (mData + MktOff.rawBasisShort)).toNat * fGS ≤ (sT.readU64 (mData + MktOff.rawBasisLong)).toNat * fLL) := by
  unfold oracleTail at hOk; dsimp only at hOk
  have ⟨s1, hFr1, hSt1, hOk⟩ : ∃ s1, memEqOutside s1.mem sT.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧ StackStep sT s1 8 ∧
      (do if newPrice > oldPrice then Program.applySidePay mData true diff else if oldPrice > newPrice then Program.applySidePay mData false diff else pure ()
          if fundE6 > 0 then Program.applySidePay mData (fundSign != 0) fundE6 else pure ()
          storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot curSlot) s1 = .ok () sPost := by
    by_cases hOi : (if oiL > oiS then oiL else oiS) > 0
    · simp only [hOi, ↓reduceIte] at hOk; rcases (bind_ok_iff ..).mp hOk with ⟨curNot, sa, hMul, hOk⟩
      have ⟨_, _, _, _, _, hSt, hFr, _, _⟩ := MathSpecs.mulDiv64Ceil_full_spec _ newPrice POS_SCALE curNot sT sa (hSpT.mono (by omega)) hMul; exact ⟨sa, hFr, hSt, (bind_require_ok hOk).2⟩
    · simp only [hOi, ↓reduceIte] at hOk; exact ⟨sT, memEqOutside_refl _ _, StackStep.refl sT 8, hOk⟩
  have hSp1 : StackRoom s1 56 := hSt1.room_after (need := 56) hSpT
  have hM1 : ∀ off : UInt64, off.toNat + 8 ≤ 464 → s1.readU64 (mData + off) = sT.readU64 (mData + off) := fun off ho =>
    hm.memEqOutside_readU64 (R := fun _ => False) (off := off) (by have : MktOff.size.toNat = 464 := rfl; omega) (memEqOutside_weaken hFr1 (fun _ h => Or.inl h)) (fun _ _ h => h)
  have hStep2 : ∃ s2, memEqOutside s2.mem s1.mem (MemStackOr (UpdateOracleWriteSet mData)) ∧ StackStep s1 s2 16 ∧
      (MktPnlStateOk mData s1 → s2.readU64 (mData + MktOff.rawBasisLong) = s1.readU64 (mData + MktOff.rawBasisLong) ∧ s2.readU64 (mData + MktOff.rawBasisShort) = s1.readU64 (mData + MktOff.rawBasisShort) ∧
        MktPnlStateOk mData s2 ∧ ∃ pGL pLL pGS pLS : Nat, pLL ≤ (s1.readU64 (mData + MktOff.kLong)).toNat ∧ pLS ≤ (s1.readU64 (mData + MktOff.kShort)).toNat ∧
        (s2.readU64 (mData + MktOff.kLong)).toNat = (s1.readU64 (mData + MktOff.kLong)).toNat + pGL - pLL ∧ (s2.readU64 (mData + MktOff.kShort)).toNat = (s1.readU64 (mData + MktOff.kShort)).toNat + pGS - pLS ∧
        (s1.readU64 (mData + MktOff.rawBasisLong)).toNat * pGL ≤ (s1.readU64 (mData + MktOff.rawBasisShort)).toNat * pLS ∧ (s1.readU64 (mData + MktOff.rawBasisShort)).toNat * pGS ≤ (s1.readU64 (mData + MktOff.rawBasisLong)).toNat * pLL) ∧
      (do if fundE6 > 0 then Program.applySidePay mData (fundSign != 0) fundE6 else pure ()
          storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot curSlot) s2 = .ok () sPost := by
    by_cases hGt : newPrice > oldPrice
    · simp only [hGt, ↓reduceIte, bind_ok_iff] at hOk; rcases hOk with ⟨_, s2, hPay, hNext⟩
      rcases applySidePay_if_spec mData True true diff hm (hSp1.mono (by omega)) (by simpa using hPay) with ⟨hW, hS, hP⟩; exact ⟨s2, hW, hS, hP, hNext⟩
    · simp only [hGt, ↓reduceIte] at hOk; rcases (do_if_jp_ok (s := s1) hOk) with ⟨s2, hBr, hNext⟩
      rcases applySidePay_if_spec mData (oldPrice > newPrice) false diff hm (hSp1.mono (by omega)) hBr with ⟨hW, hS, hP⟩; exact ⟨s2, hW, hS, hP, hNext⟩
  rcases hStep2 with ⟨s2, hW2, hSt2, hP2, hOk⟩; rcases (do_if_jp_ok (s := s2) hOk) with ⟨s3, hBr3, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s4, hS4, hS5⟩; rw [storeU64_ok_iff] at hS4 hS5
  have ⟨hW3, _, hP3⟩ := applySidePay_if_spec mData (fundE6 > 0) (fundSign != 0) fundE6 hm ((hSt2.room_after (need := 40) hSp1).mono (by omega)) hBr3
  have hW34 : memEqOutside sPost.mem s3.mem (fun x => inSpan (mData + MktOff.markPrice) 8 x ∨ inSpan (mData + MktOff.lastOracleSlot) 8 x) := fun x hx => by
    rw [hS5, mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (off := MktOff.lastOracleSlot) (w := 8) (by decide) (by decide)).2.1 (fun hi => hx (Or.inr hi)),
        hS4, mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (off := MktOff.markPrice) (w := 8) (by decide) (by decide)).2.1 (fun hi => hx (Or.inl hi))]
  have hM34 : ∀ off : UInt64, off.toNat + 8 ≤ 464 → ({ off := off, size := 8 } : FieldSpan).disjoint { off := MktOff.markPrice, size := 8 } = true →
      ({ off := off, size := 8 } : FieldSpan).disjoint { off := MktOff.lastOracleSlot, size := 8 } = true → sPost.readU64 (mData + off) = s3.readU64 (mData + off) := fun off ho d1 d2 => by
    have hS : MktOff.size.toNat = 464 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
    exact hm.memEqOutside_readU64 (R := fun x => inSpan (mData + MktOff.markPrice) 8 x ∨ inSpan (mData + MktOff.lastOracleSlot) 8 x) (off := off) (by omega)
      (memEqOutside_weaken hW34 fun _ => Or.inr) fun _ hx hw => hw.elim (spanValid_field_disj hm (by omega) (by decide) d1 hx) (spanValid_field_disj hm (by omega) (by decide) d2 hx)
  refine ⟨memEqOutside_trans (memEqOutside_weaken hW34 fun _ h => Or.inr (h.elim Or.inl (Or.inr ∘ Or.inl))) (memEqOutside_trans hW3 (memEqOutside_trans hW2 (memEqOutside_weaken hFr1 (fun _ h => Or.inl h)))), fun hInvT => ?_⟩
  obtain ⟨hRL2, hRS2, hI2, pGL, pLL, pGS, pLS, hpL, hpS, hk2L, hk2S, hppL, hppS⟩ := hP2 (by unfold MktPnlStateOk at hInvT ⊢; rw [hM1 _ (by decide), hM1 _ (by decide), hM1 _ (by decide), hM1 _ (by decide), hM1 _ (by decide), hM1 _ (by decide)]; exact hInvT)
  obtain ⟨_, _, _, fGL, fLL, fGS, fLS, hfL, hfS, hk3L, hk3S, hpfL, hpfS⟩ := hP3 hI2
  rw [hM1 MktOff.kLong (by decide)] at hpL hk2L; rw [hM1 MktOff.kShort (by decide)] at hpS hk2S; rw [hM1 MktOff.rawBasisLong (by decide), hM1 MktOff.rawBasisShort (by decide)] at hppL hppS
  rw [hk2L] at hfL hk3L; rw [hk2S] at hfS hk3S; rw [hRL2, hRS2, hM1 MktOff.rawBasisLong (by decide), hM1 MktOff.rawBasisShort (by decide)] at hpfL hpfS
  exact ⟨pGL, pLL, pGS, pLS, fGL, fLL, fGS, fLS, hpL, hpS, hfL, hfS,
    by rw [hM34 MktOff.kLong (by decide) (by decide) (by decide)]; exact hk3L, by rw [hM34 MktOff.kShort (by decide) (by decide) (by decide)]; exact hk3S, hppL, hppS, hpfL, hpfS⟩

/-- **Op 4 (`UpdateOracle`)** preserves `ChainMktPnlSolventInv ∧ ChainMktLegCoherent` without any no-saturation-loss assumption. -/
theorem op4_updateOracle_preserves_pnlSolvent
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {mktKey : Pubkey} {pflKeys : List Pubkey} {sPost : SvmState}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys) (hCoh : ChainMktLegCoherent df c mktKey) (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleUpdateOracle ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId defaultCpiHandler) = .ok () sPost) :
    ∃ pflKeys', ChainMktPnlSolventInv df (commitTx c metas signers sPost) mktKey pflKeys' ∧ ChainMktLegCoherent df (commitTx c metas signers sPost) mktKey := by
  rw [serializeTxWithCpi_default] at hOk; let sPre := serializeTx c metas signers ix df.percProgId; let specs := txAccSpecs c metas signers
  have hv := hB.valid_input df.percProgId; have hSp0 : StackRoom sPre 256 := stackRoom_serializeTx c metas signers ix df.percProgId (by decide)
  unfold Program.handleUpdateOracle at hOk; rcases (bind_ok_iff ..).mp hOk with ⟨⟨_, _, _, _⟩, _, hP, hOk⟩
  rcases hv.parseStrict2_ok hP with ⟨rfl, hLen2, rfl, rfl, rfl, rfl, hnd0, _⟩; have h0 : 0 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  let mKey := (metas[0]'h0).key; let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
  have ⟨_, hOk⟩ := bind_require_ok hOk; rcases bind_pureM_ok (pureM_prog_requireSigner _) hOk with ⟨_, _, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hOk with ⟨_, hWM, hOk⟩; rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hOk with ⟨_, hCM, hOk⟩
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hWM).1
  obtain ⟨mPre, hmPre, hmOwn, hmSz, hmMag, hmSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hCM
  have hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) := ⟨hmSpan.1, hmSpan.2⟩
  have ⟨_, hOk⟩ := bind_require_ok (bind_loadU8_ok hOk); rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hOk with ⟨_, _, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨curSlot, sCk, hCk, hOk⟩; have ⟨_, hAccCk, hStCk⟩ := getClockSlot_step curSlot sPre sCk (hSp0.mono (by omega)) hCk
  have hRoomCk : StackRoom sCk 215 := hStCk.room_after (need := 215) (hSp0.mono (by omega))
  have hOk := bind_loadU64_ok hOk; have ⟨_, hOk⟩ := bind_require_ok hOk; have hOk := bind_loadU64_ok hOk; have hOk := bind_loadU8_ok hOk
  have hOk := bind_loadU64_ok hOk; have ⟨_, hOk⟩ := bind_require_ok hOk; have hOk := bind_loadU64_ok hOk; have hOk := bind_loadU64_ok hOk
  have hOk := bind_loadU64_ok hOk; have hOk := bind_loadU64_ok hOk; have hOk := bind_loadU64_ok hOk
  let oldPrice := sCk.readU64 (mData + MktOff.markPrice); let newPrice := sCk.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)
  let diff := if newPrice ≥ oldPrice then newPrice - oldPrice else oldPrice - newPrice
  let fundSign := sCk.readU8 (afterAccsPtr ACC_MEM_LO specs + 8 + 9); let fundE6 := sCk.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 10)
  let oiL := sCk.readU64 (mData + MktOff.oiLong); let oiS := sCk.readU64 (mData + MktOff.oiShort)
  let rL := sCk.readU64 (mData + MktOff.rawBasisLong); let rS := sCk.readU64 (mData + MktOff.rawBasisShort)
  have hPreTail : ∃ sT : SvmState, StackRoom sT 64 ∧ memEqOutside sT.mem sCk.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧ oracleTail mData oldPrice newPrice diff oiL oiS curSlot fundE6 fundSign sT = .ok () sPost := by
    by_cases hE : (oiL == 0 && oiS == 0 && rL == 0 && rS == 0) = true
    · have hE' := hE; dsimp only [oiL, oiS, rL, rS, mData, specs] at hE'; simp only [hE', ↓reduceIte] at hOk; exact ⟨sCk, hRoomCk.mono (by omega), memEqOutside_refl _ _, (bind_require_ok hOk).2⟩
    · have hE' := hE; dsimp only [oiL, oiS, rL, rS, mData, specs] at hE'; simp only [hE', Bool.false_eq_true, ↓reduceIte] at hOk
      rcases (bind_ok_iff ..).mp (bind_loadU64_ok hOk) with ⟨maxAllowed, s1, hMul1, hOk⟩
      have ⟨_, _, _, _, hSt1, hFr1, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ BPS_DEN maxAllowed sCk s1 (hRoomCk.mono (by omega)) hMul1
      have hRoom1 : StackRoom s1 200 := hSt1.room_after (need := 200) (hRoomCk.mono (by omega)); have hOk := bind_loadU64_ok (bind_require_ok hOk).2
      by_cases hCfg : (s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.fundingCfg) == 0) = true
      · simp only [hCfg, ↓reduceIte] at hOk; exact ⟨s1, hRoom1.mono (by omega), hFr1, (bind_require_ok hOk).2⟩
      · simp only [hCfg, Bool.false_eq_true, ↓reduceIte] at hOk; rcases (do_if_val_jp_ok hOk) with ⟨maxFundDelta, s2, hMFD, hOk⟩
        have ⟨hSt2, hFr2⟩ : StackStep s1 s2 8 ∧ memEqOutside s2.mem s1.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by
          (repeat' split at hMFD) <;> first
            | (rcases (pure_ok_iff ..).mp hMFD with ⟨_, rfl⟩; exact ⟨StackStep.refl s2 8, memEqOutside_refl _ _⟩)
            | (have ⟨_, _, _, _, hSt2, hFr2, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ (POS_SCALE * SLOTS_PER_8H) maxFundDelta s1 s2 (hRoom1.mono (by omega)) hMFD; exact ⟨hSt2, hFr2⟩)
        exact ⟨s2, (hSt2.room_after (need := 160) (hRoom1.mono (by omega))).mono (by omega), memEqOutside_trans hFr2 hFr1, (bind_require_ok hOk).2⟩
  rcases hPreTail with ⟨sT, hRoomT, hAccT, hTail⟩; obtain ⟨hPostMem, hTailPnl⟩ := oracle_tail_spec_pnl mData oldPrice newPrice diff oiL oiS curSlot fundE6 fundSign sT sPost hmV hRoomT hTail
  have hMemTPre : memEqOutside sT.mem sPre.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := memEqOutside_trans hAccT hAccCk
  have hMemW : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ UpdateOracleWriteSet mData x → sPost.mem x = sPre.mem x := fun x _ hNW => by
    have hNSt : ¬ x.toNat < STACK_MEM_HI.toNat := by have := stack_le_accLo; omega
    rw [hPostMem x (fun h => h.elim hNSt hNW), hMemTPre x hNSt]
  have hOr0 : (c.acctOrEmpty mKey).data.size = MktOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hmPre, hmSz]
  obtain ⟨mPost, hmPost, _, hmPSz, hmByte, _, _, hmPU64⟩ := slot_read_of_outside hB h0 hnd0 rfl hWrt0 hmPre hMemW fun x hx hw =>
    (slot_hdr_self_disj (progId := df.percProgId) hB h0 hnd0 hx).2.2 0 MktOff.size (by decide) (by simpa [u64_add_0] using updateOracleWriteSet_sub_mkt hmV hw)
  have hClean : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key ≠ mKey → ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x, inSlotFull (accPtr ACC_MEM_LO specs j) (c.acctOrEmpty (metas[j]'hj).key).data.size x → sPost.mem x = sPre.mem x := fun j hj hne hndj x hx =>
    hMemW x (Nat.le_trans (serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj).1 hx.1) fun hw =>
      (slot_ne_full_disj (progId := df.percProgId) hB hj h0 (fun h => hne (by subst h; rfl)) hndj hnd0 hx).2.2 0 MktOff.size (by rw [hOr0]; decide) (by simpa [u64_add_0] using updateOracleWriteSet_sub_mkt hmV hw)
  have hPreEq : ∀ off : UInt64, off.toNat + 8 ≤ 464 → sT.readU64 (mData + off) = byteArrayReadU64 mPre.data off.toNat := fun off ho => by
    have hS : MktOff.size.toNat = 464 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
    have hEq := readU64_eq_of_mem_agree (hmV.off_noWrap (off := off) (w := 8) (by omega) (by decide)).2.1 fun x hx =>
      hMemTPre x (by dsimp only [mData, specs] at hx; have := (hmV.inSpan_sub (off := off) (w := 8) (by omega) ⟨hx.1, hx.2⟩).1; have := hmV.1; have := stack_le_accLo; omega)
    have hPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 off.toNat (by rw [hOr0]; exact ho); unfold Chain.acctOrEmpty at hPre; rw [hmPre, UInt64.ofNat_toNat] at hPre; exact hEq.trans hPre
  have hU : ∀ off : UInt64, (ho : off.toNat + 8 ≤ 464 := by decide) → (hd : UpdateOracleDisj off = true := by decide) →
      byteArrayReadU64 mPost.data off.toNat = byteArrayReadU64 mPre.data off.toNat := fun off ho hd => by
    have hS : MktOff.size.toNat = 464 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [hmPU64 off.toNat (by rw [hmSz]; omega), UInt64.ofNat_toNat]
    exact (hmV.memEqOutside_readU64 (off := off) (by omega) hPostMem fun _ hx hw =>
      updateOracleWriteSet_not_disj hmV ho hd hx hw).trans (hPreEq off ho)
  by_cases hOkM : mKey = mktKey ∧ acctMktDex mPre = df.dexKey ∧ acctMktStatus mPre = STATUS_ACTIVE
  · obtain ⟨rfl, hDexPre, hActPre⟩ := hOkM; obtain ⟨hOiEq, hSumL, hSumS, hLeL, hLeS, hAdlMulL, hAdlMulS, hSolv⟩ := hInv.2.2 mPre hmPre ⟨hmOwn, hmSz, hmMag⟩ hDexPre hActPre
    have hStOkT : MktPnlStateOk mData sT := by unfold MktPnlStateOk; dsimp only [acctMktOiLong, acctMktOiShort, acctMktRawBasisLong, acctMktRawBasisShort, acctMktAdlLong, acctMktAdlShort] at hOiEq hLeL hLeS hAdlMulL hAdlMulS; rw [hPreEq _ (by decide), hPreEq _ (by decide), hPreEq _ (by decide), hPreEq _ (by decide), hPreEq _ (by decide), hPreEq _ (by decide)]; exact ⟨hOiEq, hLeL, hLeS, hAdlMulL, hAdlMulS⟩
    obtain ⟨pGainL, pLossL, pGainS, pLossS, fGainL, fLossL, fGainS, fLossS, hLePL, hLePS, hLeFL, hLeFS, hKL', hKS', hPayPL, hPayPS, hPayFL, hPayFS⟩ := hTailPnl hStOkT
    have ⟨hUnt1, hUnt2⟩ := mem_outside_dirty_of_disj (df := df) hB (Dirty := (· = mKey)) hClean; let c' := commitTx c metas signers sPost
    have hNeM : ∀ pk p, c'.accts pk = some p → isLivePflAcct df.percProgId p → pk ≠ mKey := fun pk p hP' hLP' h => by subst h; rw [hmPost] at hP'; cases hP'; exact absurd hLP'.2.1 (by rw [hmPSz, hmSz]; decide)
    have hLegsSame : ∀ pk ∈ pflKeys, ∀ i < MAX_LEGS.toNat, legSideRawBasis df c' mKey SIDE_LONG pk i = legSideRawBasis df c mKey SIDE_LONG pk i ∧ legSideRawBasis df c' mKey SIDE_SHORT pk i = legSideRawBasis df c mKey SIDE_SHORT pk i ∧
        legSideEntryK df c' mKey SIDE_LONG pk i = legSideEntryK df c mKey SIDE_LONG pk i ∧ legSideEntryK df c' mKey SIDE_SHORT pk i = legSideEntryK df c mKey SIDE_SHORT pk i := fun pk _ i _ => by
      by_cases hNe : pk = mKey
      · subst hNe; exact dirty_nonLive_legSide_eq (fun a ha => by rw [hmPre] at ha; cases ha; exact fun h => absurd h.2.1 (by rw [hmSz]; decide)) (fun a' ha' => by rw [hmPost] at ha'; cases ha'; exact fun h => absurd h.2.1 (by rw [hmPSz, hmSz]; decide)) i
      · exact clean_legSide_eq (fun a ha => ⟨a, hUnt1 pk a hNe ha, rfl, rfl⟩) (fun a' ha' hp => ⟨a', hUnt2 pk a' hNe ha' hp, rfl, rfl⟩) i
    refine ⟨pflKeys, ⟨hInv.1, fun pk p hP' hLP' hDP' => hInv.2.1 pk p (hUnt2 pk p (hNeM pk p hP' hLP') hP' (by rw [hLP'.2.1]; decide)) hLP' hDP', fun m' hM' _ _ _ => ?_⟩,
      fun pk p i hP' hLP' hDP' hi hAct hMkt => hCoh pk p i (hUnt2 pk p (hNeM pk p hP' hLP') hP' (by rw [hLP'.2.1]; decide)) hLP' hDP' hi hAct hMkt⟩
    rw [hmPost] at hM'; cases hM'
    have hUnCong : ∀ (sd : UInt8) (kS : Nat), (∀ k ∈ pflKeys, ∀ i < MAX_LEGS.toNat, legSideRawBasis df c' mKey sd k i = legSideRawBasis df c mKey sd k i ∧ legSideEntryK df c' mKey sd k i = legSideEntryK df c mKey sd k i) →
        sumChainLegsInt (legSideUnrealInt df c' mKey sd kS) MAX_LEGS.toNat pflKeys = sumChainLegsInt (fun k i => (legSideRawBasis df c mKey sd k i : Int) * ((legSideEntryK df c mKey sd k i : Int) - (kS : Int))) MAX_LEGS.toNat pflKeys := fun sd kS hF =>
      sumChainLegsInt_congr _ _ _ _ fun k hk i hi => by rw [legSideUnrealInt_eq_mul, (hF k hk i hi).1, (hF k hk i hi).2]
    have hPreCong : ∀ (sd : UInt8) (kS : Nat), sumChainLegsInt (fun k i => (legSideRawBasis df c mKey sd k i : Int) * ((legSideEntryK df c mKey sd k i : Int) - (kS : Int))) MAX_LEGS.toNat pflKeys = sumChainLegsInt (legSideUnrealInt df c mKey sd kS) MAX_LEGS.toNat pflKeys := fun _ _ => sumChainLegsInt_congr _ _ _ _ fun k _ i _ => (legSideUnrealInt_eq_mul _ _ _ _ _ k i).symm
    rw [show (sT.readU64 (mData + MktOff.kLong)).toNat = (acctMktKLong mPre).toNat from by unfold acctMktKLong; rw [hPreEq _ (by decide)]] at hLePL hLeFL hKL'
    rw [show (sT.readU64 (mData + MktOff.kShort)).toNat = (acctMktKShort mPre).toNat from by unfold acctMktKShort; rw [hPreEq _ (by decide)]] at hLePS hLeFS hKS'
    rw [show (sPost.readU64 (mData + MktOff.kLong)).toNat = (acctMktKLong mPost).toNat from by unfold acctMktKLong; rw [hmPU64 MktOff.kLong.toNat (by rw [hmSz]; decide), UInt64.ofNat_toNat]] at hKL'
    rw [show (sPost.readU64 (mData + MktOff.kShort)).toNat = (acctMktKShort mPost).toNat from by unfold acctMktKShort; rw [hmPU64 MktOff.kShort.toNat (by rw [hmSz]; decide), UInt64.ofNat_toNat]] at hKS'
    rw [show (sT.readU64 (mData + MktOff.rawBasisLong)).toNat = (acctMktRawBasisLong mPre).toNat from by unfold acctMktRawBasisLong; rw [hPreEq _ (by decide)],
        show (sT.readU64 (mData + MktOff.rawBasisShort)).toNat = (acctMktRawBasisShort mPre).toNat from by unfold acctMktRawBasisShort; rw [hPreEq _ (by decide)]] at hPayPL hPayPS hPayFL hPayFS
    unfold acctMktRealizedPool acctMktTotalPosPnl acctMktInsFronted at hSolv; unfold acctMktOiLong acctMktOiShort acctMktRawBasisLong acctMktRawBasisShort acctMktAdlLong acctMktAdlShort acctMktRealizedPool acctMktTotalPosPnl acctMktInsFronted
    rw [hU MktOff.oiLong, hU MktOff.oiShort, hU MktOff.rawBasisLong, hU MktOff.rawBasisShort, hU MktOff.adlLong, hU MktOff.adlShort, hU MktOff.realizedPool, hU MktOff.totalPosPnl, hU MktOff.insFronted]
    refine ⟨hOiEq, by rw [sumChainLegs_congr _ _ _ _ (fun k hk i hi => (hLegsSame k hk i hi).1)]; exact hSumL, by rw [sumChainLegs_congr _ _ _ _ (fun k hk i hi => (hLegsSame k hk i hi).2.1)]; exact hSumS, hLeL, hLeS, hAdlMulL, hAdlMulS, ?_⟩
    rw [hKL', hKS', hUnCong SIDE_LONG _ (fun k hk i hi => ⟨(hLegsSame k hk i hi).1, (hLegsSame k hk i hi).2.2.1⟩), hUnCong SIDE_SHORT _ (fun k hk i hi => ⟨(hLegsSame k hk i hi).2.1, (hLegsSame k hk i hi).2.2.2⟩),
      sumUnrealInt_kShift_add_sub (legSideRawBasis df c mKey SIDE_LONG) (legSideEntryK df c mKey SIDE_LONG) ((acctMktKLong mPre).toNat + pGainL - pLossL) fGainL fLossL MAX_LEGS.toNat pflKeys hLeFL,
      sumUnrealInt_kShift_add_sub (legSideRawBasis df c mKey SIDE_LONG) (legSideEntryK df c mKey SIDE_LONG) (acctMktKLong mPre).toNat pGainL pLossL MAX_LEGS.toNat pflKeys hLePL,
      sumUnrealInt_kShift_add_sub (legSideRawBasis df c mKey SIDE_SHORT) (legSideEntryK df c mKey SIDE_SHORT) ((acctMktKShort mPre).toNat + pGainS - pLossS) fGainS fLossS MAX_LEGS.toNat pflKeys hLeFS,
      sumUnrealInt_kShift_add_sub (legSideRawBasis df c mKey SIDE_SHORT) (legSideEntryK df c mKey SIDE_SHORT) (acctMktKShort mPre).toNat pGainS pLossS MAX_LEGS.toNat pflKeys hLePS,
      hPreCong SIDE_LONG _, hPreCong SIDE_SHORT _, ← hSumL, ← hSumS]; simp only [Int.mul_sub]
    have hC : ∀ a b c d : Nat, a * b ≤ c * d → (a : Int) * (b : Int) ≤ (c : Int) * (d : Int) := fun _ _ _ _ h => by rw [← Int.natCast_mul, ← Int.natCast_mul]; exact Int.ofNat_le.mpr h
    have h1 := hC _ _ _ _ hPayPL; have h2 := hC _ _ _ _ hPayPS; have h3 := hC _ _ _ _ hPayFL; have h4 := hC _ _ _ _ hPayFS; omega
  · have hMOutNW : ∀ i : Nat, i < 80 → ¬ UpdateOracleWriteSet mData (mData + UInt64.ofNat i) := fun i hi =>
      have hS : MktOff.size.toNat = 464 := rfl; fun hw => hw.elim
        (spanValid_off_not_inSpan hmV (by omega) (by decide) (by have : MktOff.markPrice.toNat = 80 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega))
        (fun hw => hw.elim (spanValid_off_not_inSpan hmV (by omega) (by decide) (by have : MktOff.lastOracleSlot.toNat = 88 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega))
          (fun hw => hw.elim (spanValid_off_not_inSpan hmV (by omega) (by decide) (by have : MktOff.kLong.toNat = 256 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega))
            (spanValid_off_not_inSpan hmV (by omega) (by decide) (by have : MktOff.kShort.toNat = 264 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega))))
    refine dirty_noLive_preserves_pnlSolvent hInv hCoh (· = mKey) (slotsClean_toSameOutside hB hClean) (fun _ a hd hA => by rw [hd, hmPre] at hA; cases hA; exact not_livePfl_of_sz (by rw [hmSz]; decide))
      fun _ a' hd hA' => by
        subst hd; rw [hmPost] at hA'; cases hA'
        refine ⟨fun h => absurd h.2.1 (by rw [hmPSz, hmSz]; decide), fun hEq _ hDM' hAct' => hOkM ⟨hEq, ?_, ?_⟩⟩
        · unfold acctMktDex at hDM' ⊢; rw [show MktOff.dex.toNat = 16 from rfl] at hDM' ⊢; rw [← Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => hmByte (16 + j) (by rw [hmSz]; have : MktOff.size.toNat = 464 := rfl; omega) (hMOutNW (16 + j) (by omega))]; exact hDM'
        · unfold acctMktStatus at hAct' ⊢; rw [show MktOff.status.toNat = 4 from rfl] at hAct' ⊢; rw [← hmByte 4 (by rw [hmSz]; decide) (hMOutNW 4 (by decide))]; exact hAct'
