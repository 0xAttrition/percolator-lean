import Percolator.Verify.TypedRewardSinkFixture

/-!
Serialized-state readback and geometry helpers for the concrete Issue #147 non-vacuity witness
built from `TypedRewardSinkFixture`.
-/
namespace Percolator.Verify.TypedRewardSinkWitnessSetup

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardAccountDbOpPres Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedRewardAccountDbClosureFinal Percolator.Verify.TypedRewardSettleAndTrace
open Percolator.Verify.TypedRewardSinkFixture

abbrev wB := wSetup.slots
abbrev wS : SvmState := wTx.serialize wLayout wDb
abbrev wPtr (i : Nat) : AccountView := wB.slotPtr i

theorem wSer_eq : wS = wB.sPre :=
  serializeTxWithCpi_default wDb wTx.metas wTx.signers wTx.ix wProg

def wView (k : Pubkey) : AccountView :=
  if k = wCfgKey then wPtr 0
  else if k = wEpKey then wPtr 1
  else if k = wEscKey then wPtr 3
  else if k = wQuoteKey then wPtr 7
  else if k = wRcKey then wPtr 8
  else wPtr 0

theorem wView_cfg : wView wCfgKey = wPtr 0 := by simp [wView]
theorem wView_ep : wView wEpKey = wPtr 1 := by simp [wView, wEpKey, wCfgKey, wk]
theorem wView_esc : wView wEscKey = wPtr 3 := by simp [wView, wEscKey, wEpKey, wCfgKey, wk]
theorem wView_quote : wView wQuoteKey = wPtr 7 := by
  simp [wView, wQuoteKey, wEscKey, wEpKey, wCfgKey, wk]
theorem wView_rc : wView wRcKey = wPtr 8 := by
  simp [wView, wRcKey, wQuoteKey, wEscKey, wEpKey, wCfgKey, wk]

theorem wFit {n a b : Nat} (hb : b = a) (h : n ≤ a) : n ≤ b := hb ▸ h
theorem wFitLt {n a b : Nat} (hb : b = a) (h : n < a) : n < b := hb ▸ h

theorem wSzCfg : (wDb.acctOrEmpty wCfgKey).data.size = 400 := by
  change (dbData wDb0 wCfgKey).size = 400
  rw [wDb0_data_cfg, wCfgData, wSparseBytes_size]

theorem wSzEp : (wDb.acctOrEmpty wEpKey).data.size = 112 := by
  change (dbData wDb0 wEpKey).size = 112
  rw [wDb0_data_ep, wEpData, wSparseBytes_size]

theorem wSzEsc : (wDb.acctOrEmpty wEscKey).data.size = 165 := by
  change (dbData wDb0 wEscKey).size = 165
  rw [wDb0_data_esc, wTokData, wSparseBytes_size]

theorem wSzMint : (wDb.acctOrEmpty wMintKey).data.size = 82 := by
  change (dbData wDb0 wMintKey).size = 82
  rw [wDb0_data_mint, wMintData, wSparseBytes_size]

theorem wSzSink : (wDb.acctOrEmpty wSinkKey).data.size = 165 := by
  change (dbData wDb0 wSinkKey).size = 165
  rw [wDb0_data_sink, wTokData, wSparseBytes_size]

theorem wSzQuote : (wDb.acctOrEmpty wQuoteKey).data.size = 165 := by
  change (dbData wDb0 wQuoteKey).size = 165
  rw [wDb0_data_quote, wTokData, wSparseBytes_size]

theorem wSzRc : (wDb.acctOrEmpty wRcKey).data.size = 120 := by
  change (dbData wDb0 wRcKey).size = 120
  rw [wDb0_data_rc, wRcData, wSparseBytes_size]

theorem wNd (i : Fin wTx.metas.length) :
    ((txAccSpecs wDb wTx.metas wTx.signers)[i.val]'(by
      rw [txAccSpecs_length]
      exact i.isLt)).isDup = false :=
  wB.hNonDup i (wSetup.nonDup i)

theorem wNdMarker (i : Fin wTx.metas.length) :
    (wS.readU8 (wPtr i.val) == ABI.nonDupMarker) = true := by
  rw [wSer_eq]
  change ((serializeTx wDb wTx.metas wTx.signers wTx.ix wProg).mem
    (accPtr ACC_MEM_LO (txAccSpecs wDb wTx.metas wTx.signers) i.val) == ABI.nonDupMarker) = true
  rw [(serializeTx_slot_info wDb wTx.metas wTx.signers wTx.ix wProg wSetup.bounds
    i.isLt (wNd i)).2.2.1]
  rfl

theorem wWritable (i : Fin wTx.metas.length)
    (hw : metaIsWritable wTx.metas (wTx.metas[i.val]'i.isLt).key = true) :
    (wS.readU8 (wPtr i.val + ABI.accIsWritableOffset) != 0) = true := by
  rw [wSer_eq]
  have h := (serializeTx_slot_info wDb wTx.metas wTx.signers wTx.ix wProg wSetup.bounds
    i.isLt (wNd i)).2.2.2.2.2.2.2.2.1.mpr hw
  exact bne_iff_ne.mpr h

theorem wK (i : Fin wTx.metas.length) (k : Pubkey)
    (hk : (wTx.metas[i.val]'i.isLt).key = k := by rfl) :
    accKey wS (wPtr i.val) = k := by
  rw [wSer_eq, ← hk]
  exact (serializeTx_slot_info wDb wTx.metas wTx.signers wTx.ix wProg wSetup.bounds
    i.isLt (wNd i)).2.2.2.1

theorem wO (i : Fin wTx.metas.length) (k : Pubkey)
    (hk : (wTx.metas[i.val]'i.isLt).key = k := by rfl) :
    accOwner wS (wPtr i.val) = (wDb.acctOrEmpty k).owner := by
  rw [wSer_eq, ← hk]
  exact (serializeTx_slot_info wDb wTx.metas wTx.signers wTx.ix wProg wSetup.bounds
    i.isLt (wNd i)).2.2.2.2.1

theorem wL (i : Fin wTx.metas.length) (k : Pubkey)
    (hk : (wTx.metas[i.val]'i.isLt).key = k := by rfl) :
    wS.readU64 (wPtr i.val + 72) = (wDb.acctOrEmpty k).lamports := by
  rw [wSer_eq, ← hk]
  exact (serializeTx_slot_info wDb wTx.metas wTx.signers wTx.ix wProg wSetup.bounds
    i.isLt (wNd i)).2.2.2.2.2.1

theorem wSz (i : Fin wTx.metas.length) (k : Pubkey)
    (hk : (wTx.metas[i.val]'i.isLt).key = k := by rfl) :
    wS.readU64 (wPtr i.val + 80) = UInt64.ofNat (wDb.acctOrEmpty k).data.size := by
  rw [wSer_eq, ← hk]
  exact (serializeTx_slot_info wDb wTx.metas wTx.signers wTx.ix wProg wSetup.bounds
    i.isLt (wNd i)).2.2.2.2.2.2.1

theorem wReadU64 (i : Fin wTx.metas.length) (k : Pubkey) (off : UInt64)
    (hfit : off.toNat + 8 ≤ (wDb.acctOrEmpty k).data.size)
    (hk : (wTx.metas[i.val]'i.isLt).key = k := by rfl) :
    wS.readU64 ((wPtr i.val).dataPtr + off) = dbWord wDb k off := by
  rw [wSer_eq, ← hk]
  have h := serializeTx_slot_readU64 wDb wTx.metas wTx.signers wTx.ix wProg wSetup.bounds
    i.isLt (wNd i) off.toNat (hk.symm ▸ hfit)
  rw [UInt64.ofNat_toNat] at h
  exact h

theorem wReadU32 (i : Fin wTx.metas.length) (k : Pubkey) (off : UInt64)
    (hfit : off.toNat + 4 ≤ (wDb.acctOrEmpty k).data.size)
    (hk : (wTx.metas[i.val]'i.isLt).key = k := by rfl) :
    wS.readU32 ((wPtr i.val).dataPtr + off) = byteArrayReadU32 (dbData wDb k) off.toNat := by
  rw [wSer_eq, ← hk]
  have h := serializeTx_slot_readU32 wDb wTx.metas wTx.signers wTx.ix wProg wSetup.bounds
    i.isLt (wNd i) off.toNat (hk.symm ▸ hfit)
  rw [UInt64.ofNat_toNat] at h
  exact h

theorem wReadU8 (i : Fin wTx.metas.length) (k : Pubkey) (off : UInt64)
    (hfit : off.toNat < (wDb.acctOrEmpty k).data.size)
    (hk : (wTx.metas[i.val]'i.isLt).key = k := by rfl) :
    wS.readU8 ((wPtr i.val).dataPtr + off) = dbByte wDb k off := by
  rw [wSer_eq, ← hk]
  have h := (serializeTx_slot_info wDb wTx.metas wTx.signers wTx.ix wProg wSetup.bounds
    i.isLt (wNd i)).2.2.2.2.2.2.2.2.2 off.toNat (hk.symm ▸ hfit)
  rw [UInt64.ofNat_toNat] at h
  exact h

private theorem dbPubkey_eq_byteArrayReadPubkey (c : Chain) (k : Pubkey) (off : UInt64)
    (h : off.toNat + 24 < 2 ^ 64) :
    dbPubkey c k off = byteArrayReadPubkey (dbData c k) off.toNat := by
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h16n : (16 : UInt64).toNat = 16 := rfl
  have h24n : (24 : UInt64).toNat = 24 := rfl
  have h8 : (off + 8).toNat = off.toNat + 8 := by
    rw [UInt64.toNat_add, h8n, Nat.mod_eq_of_lt (by omega)]
  have h16 : (off + 16).toNat = off.toNat + 16 := by
    rw [UInt64.toNat_add, h16n, Nat.mod_eq_of_lt (by omega)]
  have h24 : (off + 24).toNat = off.toNat + 24 := by
    rw [UInt64.toNat_add, h24n, Nat.mod_eq_of_lt (by omega)]
  unfold dbPubkey byteArrayReadPubkey dbWord
  rw [h8, h16, h24]

theorem wReadPk (i : Fin wTx.metas.length) (k : Pubkey) (off : UInt64)
    (hfit : off.toNat + 32 ≤ (wDb.acctOrEmpty k).data.size)
    (hk : (wTx.metas[i.val]'i.isLt).key = k := by rfl) :
    readPubkey wS ((wPtr i.val).dataPtr + off) = dbPubkey wDb k off := by
  have hsz : (wDb.acctOrEmpty (wTx.metas[i.val]'i.isLt).key).data.size ≤ MAX_PERMITTED_DATA_LENGTH :=
    wSetup.sizes _ (List.getElem_mem i.isLt)
  rw [hk] at hsz
  have hmax : MAX_PERMITTED_DATA_LENGTH = 10485760 := rfl
  rw [wSer_eq, dbPubkey_eq_byteArrayReadPubkey wDb k off (by omega), ← hk]
  have h := serializeTx_slot_readPubkey wDb wTx.metas wTx.signers wTx.ix wProg wSetup.bounds
    i.isLt (wNd i) off.toNat (hk.symm ▸ hfit)
  rw [UInt64.ofNat_toNat] at h
  exact h

private theorem wStep_le (i j : Nat) (hj : j = i + 1) (hi : i < 8) :
    (wPtr i).toNat + 88 +
      (wDb.acctOrEmpty (wTx.metas[i]'(Nat.lt_trans hi (by decide))).key).data.size +
      ABI.maxPermittedDataIncrease.toNat + 8 ≤ (wPtr j).toNat := by
  subst hj
  have hmLen : wTx.metas.length = 9 := rfl
  have hv := serializeTx_valid_input_of_bounds wDb wTx.metas wTx.signers wTx.ix wProg wSetup.bounds
  have hlen : (txAccSpecs wDb wTx.metas wTx.signers).length = 9 := by
    rw [txAccSpecs_length]
    exact hmLen
  have hp0 := hv.accPtr_toNat (k := i) (by omega)
  have hp1 := hv.accPtr_toNat (k := i + 1) (by omega)
  have hnd := wNd ⟨i, by omega⟩
  have hslot := hv.slotsValid i (by omega)
  unfold ValidAccSlot at hslot
  simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hslot
  have hf := txAccSpecs_nonDup_fields wDb wTx.metas wTx.signers (j := i) (by omega) hnd
  have hoff : accOffsetNat (txAccSpecs wDb wTx.metas wTx.signers) (i + 1) =
      accOffsetNat (txAccSpecs wDb wTx.metas wTx.signers) i +
        ((txAccSpecs wDb wTx.metas wTx.signers)[i]'(by omega)).stride.toNat :=
    accOffsetNat_succ (by omega)
  have hle := (serializeTx_slot_info wDb wTx.metas wTx.signers wTx.ix wProg wSetup.bounds
    (j := i) (by omega) hnd).2.1
  have hdt : ((txAccSpecs wDb wTx.metas wTx.signers)[i]'(by omega)).dataLen.toNat =
      (wDb.acctOrEmpty (wTx.metas[i]'(by omega)).key).data.size := by
    rw [hf.2.2.2.2.2.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hstr : 88 + ((txAccSpecs wDb wTx.metas wTx.signers)[i]'(by omega)).dataLen.toNat +
      ABI.maxPermittedDataIncrease.toNat + 8 ≤
      ((txAccSpecs wDb wTx.metas wTx.signers)[i]'(by omega)).stride.toNat := by
    unfold SerializedAccSpec.stride
    simp only [hnd, Bool.false_eq_true, ↓reduceIte]
    exact (accStride_bounds _ hslot.2.2.2.2.2.2.2.2).1
  change (wPtr i).toNat = _ at hp0
  change (wPtr (i + 1)).toNat = _ at hp1
  omega

private theorem geoS_of_steps {p0 p1 p2 p3 p4 p5 p6 : AccountView}
    (hi0 : ACC_MEM_LO.toNat ≤ p0.toNat)
    (h0 : p0.toNat + 88 + 400 + ABI.maxPermittedDataIncrease.toNat + 8 ≤ p1.toNat)
    (h1 : p1.toNat + 88 + 112 + ABI.maxPermittedDataIncrease.toNat + 8 ≤ p2.toNat)
    (h2 : p2.toNat + 88 + ABI.maxPermittedDataIncrease.toNat + 8 ≤ p3.toNat)
    (h3 : p3.toNat + 88 + 165 + ABI.maxPermittedDataIncrease.toNat + 8 ≤ p4.toNat)
    (h4 : p4.toNat + 88 + 82 + ABI.maxPermittedDataIncrease.toNat + 8 ≤ p5.toNat)
    (h5 : p5.toNat + 88 + ABI.maxPermittedDataIncrease.toNat + 8 ≤ p6.toNat)
    (nw6 : p6.toNat + 88 + 165 + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64) :
    GeoS p0 p1 p2 p3 p4 p5 p6 ∧ p6.toNat + 253 < 2 ^ 64 := by
  have hhi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h10240 : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩, by omega⟩

private theorem wPtr_eq (i : Nat) :
    wPtr i = accPtr ACC_MEM_LO (txAccSpecs wDb wTx.metas wTx.signers) i := rfl

theorem wGeo : GeoS (wPtr 0) (wPtr 1) (wPtr 2) (wPtr 3) (wPtr 4) (wPtr 5) (wPtr 6) ∧
    (wPtr 6).toNat + 253 < 2 ^ 64 := by
  have h0 := wStep_le 0 1 rfl (by decide)
  have h1 := wStep_le 1 2 rfl (by decide)
  have h2 := wStep_le 2 3 rfl (by decide)
  have h3 := wStep_le 3 4 rfl (by decide)
  have h4 := wStep_le 4 5 rfl (by decide)
  have h5 := wStep_le 5 6 rfl (by decide)
  have hi0 := (serializeTx_slot_info wDb wTx.metas wTx.signers wTx.ix wProg wSetup.bounds
    (j := 0) (by decide) (wNd ⟨0, by decide⟩)).1
  have nw6 := (serializeTx_slot_info wDb wTx.metas wTx.signers wTx.ix wProg wSetup.bounds
    (j := 6) (by decide) (wNd ⟨6, by decide⟩)).2.1
  rw [← wPtr_eq 0] at hi0
  rw [← wPtr_eq 6] at nw6
  have hk0 : (wTx.metas[0]'(by decide)).key = wCfgKey := rfl
  have hk1 : (wTx.metas[1]'(by decide)).key = wEpKey := rfl
  have hk3 : (wTx.metas[3]'(by decide)).key = wEscKey := rfl
  have hk4 : (wTx.metas[4]'(by decide)).key = wMintKey := rfl
  have hk6 : (wTx.metas[6]'(by decide)).key = wSinkKey := rfl
  rw [hk0, wSzCfg] at h0
  rw [hk1, wSzEp] at h1
  rw [hk3, wSzEsc] at h3
  rw [hk4, wSzMint] at h4
  rw [hk6, wSzSink] at nw6
  exact @geoS_of_steps (wPtr 0) (wPtr 1) (wPtr 2) (wPtr 3) (wPtr 4) (wPtr 5) (wPtr 6) hi0 h0 h1
    (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_right _ _) _) _) h2)
    h3 h4 (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_right _ _) _) _) h5)
    nw6

theorem wReads : RewardDbReadback wLayout wDb wView wS := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  · simpa only [wLayout, wView_cfg] using
      wReadU64 ⟨0, by decide⟩ wCfgKey RewOff.activeQuote (wFit wSzCfg (by decide))
  · simpa only [wLayout, wView_cfg] using
      wReadU64 ⟨0, by decide⟩ wCfgKey RewOff.rolloverQuote (wFit wSzCfg (by decide))
  · simpa only [wLayout, wView_cfg] using
      wReadU64 ⟨0, by decide⟩ wCfgKey RewOff.pendingClaims (wFit wSzCfg (by decide))
  · simpa only [wLayout, wView_quote, splBalance] using
      wReadU64 ⟨7, by decide⟩ wQuoteKey SPL_TOKEN_AMOUNT_OFF (wFit wSzQuote (by decide))
  · simpa only [wLayout, wView_esc, splBalance] using
      wReadU64 ⟨3, by decide⟩ wEscKey SPL_TOKEN_AMOUNT_OFF (wFit wSzEsc (by decide))
  · intro key hk
    cases Option.some.inj hk
    simp only [wLayout, readEpoch, dbEpoch, List.map_cons, List.map_nil, wView_ep, wView_rc]
    rw [wReadU64 ⟨1, by decide⟩ wEpKey EpochOff.quotePot (wFit wSzEp (by decide)),
      wReadU64 ⟨1, by decide⟩ wEpKey EpochOff.totalBids (wFit wSzEp (by decide)),
      wReadU64 ⟨1, by decide⟩ wEpKey EpochOff.virtBids (wFit wSzEp (by decide)),
      wReadU64 ⟨1, by decide⟩ wEpKey EpochOff.quotePaid (wFit wSzEp (by decide)),
      wReadU64 ⟨1, by decide⟩ wEpKey EpochOff.claimedBids (wFit wSzEp (by decide)),
      wReadU64 ⟨1, by decide⟩ wEpKey EpochOff.claimedQuote (wFit wSzEp (by decide)),
      wReadU64 ⟨8, by decide⟩ wRcKey BidOff.amount (wFit wSzRc (by decide))]
  · intro key hk
    cases Option.some.inj hk
    simpa only [wView_ep] using
      wReadU8 ⟨1, by decide⟩ wEpKey EpochOff.settled (wFitLt wSzEp (by decide))

end Percolator.Verify.TypedRewardSinkWitnessSetup

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardSinkWitnessSetup."
