import Percolator.Verify.ChainTargetSpl2

/-!
# Target-Tx Preservation for Op 12 (`Liquidate`)

Proves `targetTx_op12_ok` (`ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost)`)
directly on `serializeTx c metas signers ix df.percProgId` under `defaultCpiHandler`
(both `mode = 0` backstop/ADL and `mode = 1` liquidator takeover, ZERO assumed CPI laws,
ZERO `sorry`, strictly pure kernel Lean).
-/

namespace Percolator.Verify.ChainTargetOp12

open LeanSVM LeanSVM.Verify Percolator Percolator.Verify
open Percolator.Verify.ChainCpi Percolator.Verify.ChainSplCpi Percolator.Verify.ChainSplLaws
open Percolator.Verify.ChainOpSwap Percolator.Verify.ChainOpFrames
open Percolator.Verify.ChainOpInsSwaps Percolator.Verify.ChainOp12Swap
open Percolator.Verify.ChainCommit Percolator.Verify.ChainTargetPure
open Percolator.Verify.ChainTargetSpl Percolator.Verify.ChainTargetSpl2

/-! ===========================================================================
    SECTION 3: OP 12 (`Liquidate`)
    =========================================================================== -/

/-- **Op 12 (`Liquidate`)** on `serializeTx` → `commitTx` under `defaultCpiHandler`. -/
theorem targetTx_op12_ok
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners : Pubkey → Prop}
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hNotSig : u ∉ signers)
    (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ tcb.isOffCurve k)
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleLiquidate ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨n, dex, mkt, pfl, liqTok, vaultPda, ixS, progPtr, mLiqPfl, h0,
    hRD, hRM, hRP, hRLT, hRV, ndD, ndM, ndP, ndLT, ndV,
    hDLen, hMLen, hMMagPre, hPLen, hMktDex, hPflDex, hVpLink, hLPInfo, hM1Info, hSwap, hNoCpiOrCpi⟩ :=
    op12_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf
      (serializeTx_slotDisj c metas signers ix df.percProgId hB) hCall
  obtain ⟨jd, hjd, hDEq, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, hMEq, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jp, hjp, hPEq, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRP
  obtain ⟨jlt, hjlt, hLTEq, _, hndLTFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRLT
  obtain ⟨jv, hjv, hVEq, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRV
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP := hndPFn ndP
  have hndLT := hndLTFn ndLT; have hndV := hndVFn ndV
  subst hDEq; subst hMEq; subst hPEq; subst hLTEq; subst hVEq
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  have hInv0 := hInv
  obtain ⟨hDex0, hUsr0, hMkt0, hRec0, hRew0⟩ := hInv
  -- Unified frame helper covering BOTH `liqFee = 0` and `liqFee > 0`, AND `mLiqPfl = none / some lp`!
  have hFrame6 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size.toNat x →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) 352 x →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) PflOff.size.toNat x →
      (∀ lp, mLiqPfl = some lp →
        ∀ jlp (hjlp : jlp < metas.length) (hndLP : ((txAccSpecs c metas signers)[jlp]'(by rw [txAccSpecs_length]; exact hjlp)).isDup = false),
        lp = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlp →
        (c.acctOrEmpty (metas[jlp]'hjlp).key).data.size = PflOff.size.toNat →
        LeanSVM.Verify.readPubkey sPre (AccountView.dataPtr lp + PflOff.dex) =
          LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) →
        ¬ inSpanNat (AccountView.dataPtr lp) PflOff.size.toNat x) →
      (LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) = splTokenProgId →
       LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt)) = splTokenProgId →
       ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) 253 x ∧
       ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt) 253 x) →
      sPost.mem x = sPre.mem x := fun x hLo h1 h2 h3 h4 h5 => by
    have h4' : ∀ lp, mLiqPfl = some lp → ¬ inSpanNat (AccountView.dataPtr lp) PflOff.size.toNat x := fun lp hlp => by
      have ⟨hRLP, ndLP, hLPLen, hLPDex⟩ := hLPInfo lp hlp
      obtain ⟨jlp, hjlp, hLPEq, _, hndLPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRLP
      have hndLP := hndLPFn ndLP
      have hLPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjlp hndLP (hLPEq ▸ hLPLen)
      exact h4 lp hlp jlp hjlp hndLP hLPEq hLPSz hLPDex
    rcases hNoCpiOrCpi with hNo | ⟨hVpO, hLTO, _, _, _, hCpiFr, _⟩
    · exact hNo x hLo h1 h2 h3 h4'
    · have ⟨hNV, hNLT⟩ := h5 hVpO hLTO
      exact hCpiFr x hLo h1 h2 h3 h4' hNV hNLT
  -- `ChainDexMktRewBpsLe` holds UNIVERSALLY for BOTH Branch A and Branch B!
  have hRewOut : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hRew0 fun k j hj hkj hnd hWrt hOwn hSz hMag => by
      have hHdrJ : (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
          (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) := by
        have hNB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1
        have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) →
            sPost.mem x = sPre.mem x := fun x hx => by
          have hb := hNB x hx
          have hNotLP : ∀ lp, mLiqPfl = some lp →
              ∀ jlp (hjlp : jlp < metas.length) (hndLP : ((txAccSpecs c metas signers)[jlp]'(by rw [txAccSpecs_length]; exact hjlp)).isDup = false),
              lp = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlp →
              (c.acctOrEmpty (metas[jlp]'hjlp).key).data.size = PflOff.size.toNat →
              LeanSVM.Verify.readPubkey sPre (AccountView.dataPtr lp + PflOff.dex) =
                LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) →
              ¬ inSpanNat (AccountView.dataPtr lp) PflOff.size.toNat x := fun lp _ jlp hjlp hndLP hEq hLPSz _ => by
            rw [hEq]
            by_cases h : j = jlp
            · subst h; rw [← hLPSz]; exact hb.2.2.2.1
            · have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjlp h hnd hndLP x (by omega) (by omega)).1; rw [hLPSz] at h'; exact h'
          rcases hNoCpiOrCpi with hNo | ⟨_, _, hVpP, hLTP, _, hCpiFr, _⟩
          · exact hNo x hb.1
              (if h : j = jd then by subst h; rw [← hDSz]; exact hb.2.2.2.1 else by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd h hnd hndD x (by omega) (by omega)).1; rw [hDSz] at h'; exact h')
              (if h : j = jm then by subst h; intro hin; exact hb.2.2.2.1 (by unfold inSpanNat at hin ⊢; rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega) else by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm h hnd hndM x (by omega) (by omega)).1; intro hin; exact h' (by unfold inSpanNat at hin ⊢; rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega))
              (if h : j = jp then by subst h; rw [← hPSz]; exact hb.2.2.2.1 else by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjp h hnd hndP x (by omega) (by omega)).1; rw [hPSz] at h'; exact h')
              fun lp hlp => by
                have ⟨hRLP, ndLP, hLPLen, hLPDex⟩ := hLPInfo lp hlp
                obtain ⟨jlp, hjlp, hLPEq, _, hndLPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRLP
                have hndLP := hndLPFn ndLP
                have hLPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjlp hndLP (hLPEq ▸ hLPLen)
                exact hNotLP lp hlp jlp hjlp hndLP hLPEq hLPSz hLPDex
          · have hNV : j ≠ jv := fun h => by subst h; exact spl_slot_not_perc_mkt df c metas signers sPost hj hVpP hOwn
            have hNLT : j ≠ jlt := fun h => by subst h; exact spl_slot_not_perc_mkt df c metas signers sPost hj hLTP hOwn
            exact hCpiFr x hb.1
              (if h : j = jd then by subst h; rw [← hDSz]; exact hb.2.2.2.1 else by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd h hnd hndD x (by omega) (by omega)).1; rw [hDSz] at h'; exact h')
              (if h : j = jm then by subst h; intro hin; exact hb.2.2.2.1 (by unfold inSpanNat at hin ⊢; rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega) else by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm h hnd hndM x (by omega) (by omega)).1; intro hin; exact h' (by unfold inSpanNat at hin ⊢; rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega))
              (if h : j = jp then by subst h; rw [← hPSz]; exact hb.2.2.2.1 else by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjp h hnd hndP x (by omega) (by omega)).1; rw [hPSz] at h'; exact h')
              (fun lp hlp => by
                have ⟨hRLP, ndLP, hLPLen, hLPDex⟩ := hLPInfo lp hlp
                obtain ⟨jlp, hjlp, hLPEq, _, hndLPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRLP
                have hndLP := hndLPFn ndLP
                have hLPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjlp hndLP (hLPEq ▸ hLPLen)
                exact hNotLP lp hlp jlp hjlp hndLP hLPEq hLPSz hLPDex)
              (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv hNV hnd hndV x (by omega) (by omega)).2.2.1
              (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjlt hNLT hnd hndLT x (by omega) (by omega)).2.2.1
        exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
      have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
      have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
      have hLenEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size := by
        rw [readU64_eq_of_memEqRange (by rw [hP80]; omega) fun x hx => hHdrJ.2 x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, hx.2⟩), hI.2.2.2.2.2.2.1]
      have hJSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = MktOff.size.toNat := by
        unfold readChainAcctFromSlot at hSz; dsimp only at hSz; rw [ChainCommit.readByteArray_size, hLenEq] at hSz
        have hTN : (UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size).toNat = (c.acctOrEmpty (metas[j]'hj).key).data.size := Nat.mod_eq_of_lt (by omega)
        rw [hTN] at hSz; exact hSz
      have hNeD : j ≠ jd := fun h => by subst h; rw [hDSz] at hJSz; exact absurd hJSz (by decide)
      have hNeP : j ≠ jp := fun h => by subst h; rw [hPSz] at hJSz; exact absurd hJSz (by decide)
      have hOwnPreEq : LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = df.percProgId := by
        unfold readChainAcctFromSlot at hOwn; dsimp only at hOwn
        have hEq := readPubkey_eq_of_mem_agree (s1 := sPost) (s2 := sPre) (p := AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j))
          (by rw [ownerPtr_toNat (by omega)]; omega) (by rw [ownerPtr_toNat (by omega)]; omega) fun x _ hx => hHdrJ.1 x (by unfold AccountView.ownerPtr at hx; exact hx)
        exact hEq.symm.trans hOwn
      by_cases hM : j = jm
      · subst hM
        have hPDm := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
        have hRewEq : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.rewardBps) =
            sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.rewardBps) := by
          have h352 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.rewardBps).toNat =
              (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 352 := by
            rw [u64_add_toNat_noWrap (by rw [hPDm]; have : MktOff.rewardBps.toNat = 352 := rfl; have : MktOff.size.toNat = 416 := rfl; omega), hPDm]; rfl
          exact readU64_eq_of_memEqRange (by rw [h352]; have : MktOff.size.toNat = 416 := rfl; omega) fun x hx => by
            unfold inSpan at hx; rw [h352] at hx; have : (8 : UInt64).toNat = 8 := rfl
            have hInJ : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
              unfold inSpanNat; rw [hPDm, hJSz]; have : MktOff.size.toNat = 416 := rfl; omega
            have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hInJ
            exact hFrame6 x hb.1
              (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD x (by omega) (by omega)).1; rw [hDSz] at h'; exact h')
              (fun hin => by unfold inSpanNat at hin; rw [hPDm] at hin; omega)
              (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjp hNeP hnd hndP x (by omega) (by omega)).1; rw [hPSz] at h'; exact h')
              (fun lp _ jlp hjlp hndLP hEq hLPSz _ => by
                rw [hEq]; have hNeLP : j ≠ jlp := fun h => by subst h; rw [hJSz] at hLPSz; exact absurd hLPSz (by decide)
                have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjlp hNeLP hnd hndLP x (by omega) (by omega)).1; rw [hLPSz] at h'; exact h')
              fun hVpO hLTO =>
                ⟨(slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv (fun h => by subst h; exact df.percProgNeSpl (hOwnPreEq.symm.trans hVpO)) hnd hndV x (by omega) (by omega)).2.2.1,
                 (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjlt (fun h => by subst h; exact df.percProgNeSpl (hOwnPreEq.symm.trans hLTO)) hnd hndLT x (by omega) (by omega)).2.2.1⟩
        exact mkt_slot_rewBps_preserved df c metas signers ix sPost hB hRew0 hj hkj hnd hWrt hJSz hHdrJ.1 hHdrJ.2 hMMagPre hRewEq hOwn
      · have hD : ∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
            sPost.mem x = sPre.mem x := fun x hx => by
          have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx
          exact hFrame6 x hb.1
            (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD x (by omega) (by omega)).1; rw [hDSz] at h'; exact h')
            (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm hM hnd hndM x (by omega) (by omega)).1
                intro hin; exact h' (by unfold inSpanNat at hin ⊢; rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega))
            (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjp hNeP hnd hndP x (by omega) (by omega)).1; rw [hPSz] at h'; exact h')
            (fun lp _ jlp hjlp hndLP hEq hLPSz _ => by
              rw [hEq]; have hNeLP : j ≠ jlp := fun h => by subst h; rw [hJSz] at hLPSz; exact absurd hLPSz (by decide)
              have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjlp hNeLP hnd hndLP x (by omega) (by omega)).1; rw [hLPSz] at h'; exact h')
            fun hVpO hLTO =>
              ⟨(slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv (fun h => by subst h; exact df.percProgNeSpl (hOwnPreEq.symm.trans hVpO)) hnd hndV x (by omega) (by omega)).2.2.1,
               (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjlt (fun h => by subst h; exact df.percProgNeSpl (hOwnPreEq.symm.trans hLTO)) hnd hndLT x (by omega) (by omega)).2.2.1⟩
        exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hRew0 k j hj hkj hnd
          ⟨hHdrJ.1, hHdrJ.2, fun x hx => hD x (by rw [hkj]; exact hx)⟩ hOwn hSz hMag
  -- Shared unchanged helper for `df.percProgId`-owned accounts distinct from `jd, jm, jp, mLiqPfl`!
  have hPercUnch : ∀ (k : Pubkey) (old : ChainAcct), c.accts k = some old → old.owner = df.percProgId →
      (∀ j (hj : j < metas.length), (metas[j]'hj).key = k →
        j ≠ jd ∧ j ≠ jm ∧ j ≠ jp ∧
        ∀ lp, mLiqPfl = some lp →
          ∀ jlp (hjlp : jlp < metas.length) (hndLP : ((txAccSpecs c metas signers)[jlp]'(by rw [txAccSpecs_length]; exact hjlp)).isDup = false),
          lp = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlp →
          (c.acctOrEmpty (metas[jlp]'hjlp).key).data.size = PflOff.size.toNat →
          LeanSVM.Verify.readPubkey sPre (AccountView.dataPtr lp + PflOff.dex) =
            LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) →
          j ≠ jlp) →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data := fun k old hOld hOwn hNe4 => by
    obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k old hB hOld
      fun j hj hkj hnd => by
        have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
        have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
        have ⟨hNeD, hNeM, hNeP, hNeLP⟩ := hNe4 j hj hkj
        have hNB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1
        have hOwnPre : LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = df.percProgId :=
          hI.2.2.2.2.1.trans (by rw [hOr]; exact hOwn)
        have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) →
            sPost.mem x = sPre.mem x := fun x hx => by
          have hb := hNB x hx
          exact hFrame6 x hb.1
            (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD x (by omega) (by omega)).1; rw [hDSz] at h'; exact h')
            (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm hNeM hnd hndM x (by omega) (by omega)).1
                intro hin; exact h' (by unfold inSpanNat at hin ⊢; rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega))
            (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjp hNeP hnd hndP x (by omega) (by omega)).1; rw [hPSz] at h'; exact h')
            (fun lp hlp jlp hjlp hndLP hEq hLPSz hLPD => by
              rw [hEq]; have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjlp (hNeLP lp hlp jlp hjlp hndLP hEq hLPSz hLPD) hnd hndLP x (by omega) (by omega)).1; rw [hLPSz] at h'; exact h')
            fun hVpO hLTO =>
              ⟨(slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv (fun h => by subst h; exact df.percProgNeSpl (hOwnPre.symm.trans hVpO)) hnd hndV x (by omega) (by omega)).2.2.1,
               (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjlt (fun h => by subst h; exact df.percProgNeSpl (hOwnPre.symm.trans hLTO)) hnd hndLT x (by omega) (by omega)).2.2.1⟩
        refine ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx), fun x hx => ?_⟩
        have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x (by rw [hOr]; exact hx)
        exact hFrame6 x hb.1
          (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD x (by omega) (by omega)).1; rw [hDSz] at h'; exact h')
          (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm hNeM hnd hndM x (by omega) (by omega)).1
              intro hin; exact h' (by unfold inSpanNat at hin ⊢; rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega))
          (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjp hNeP hnd hndP x (by omega) (by omega)).1; rw [hPSz] at h'; exact h')
          (fun lp hlp jlp hjlp hndLP hEq hLPSz hLPD => by
            rw [hEq]; have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjlp (hNeLP lp hlp jlp hjlp hndLP hEq hLPSz hLPD) hnd hndLP x (by omega) (by omega)).1; rw [hLPSz] at h'; exact h')
          fun hVpO hLTO =>
            ⟨(slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv (fun h => by subst h; exact df.percProgNeSpl (hOwnPre.symm.trans hVpO)) hnd hndV x (by omega) (by omega)).2.2.1,
             (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjlt (fun h => by subst h; exact df.percProgNeSpl (hOwnPre.symm.trans hLTO)) hnd hndLT x (by omega) (by omega)).2.2.1⟩
    exact ⟨a', hA', hO, hD⟩
  -- `rKey` is ALWAYS untouched (`88 ≠ 208, 416, 976`)!
  obtain ⟨rA, hRAcc, hROwn, hRSz0, hRMag, hROwner, hRMkt⟩ := hRec0
  obtain ⟨rA', hR', hRO, hRD⟩ := hPercUnch rKey rA hRAcc hROwn fun j hj hkj =>
    have hOr : c.acctOrEmpty (metas[j]'hj).key = rA := by unfold Chain.acctOrEmpty; rw [hkj, hRAcc]
    ⟨fun h => by subst h; rw [hOr, hRSz0] at hDSz; exact absurd hDSz (by decide),
     fun h => by subst h; rw [hOr, hRSz0] at hMSz; exact absurd hMSz (by decide),
     fun h => by subst h; rw [hOr, hRSz0] at hPSz; exact absurd hPSz (by decide),
     fun _ _ _ _ _ _ hLPSz _ h => by subst h; rw [hOr, hRSz0] at hLPSz; exact absurd hLPSz (by decide)⟩
  have hRecPost : ChainInsReceiptOk df u mKey rKey (commitTx c metas signers sPost) :=
    ⟨rA', hR', hRO.trans hROwn, by rw [hRD]; exact hRSz0, by rw [hRD]; exact hRMag,
     by rw [hRD]; exact hROwner, by rw [hRD]; exact hRMkt⟩
  have hRecShEq : chainInsReceiptShares (commitTx c metas signers sPost) rKey = chainInsReceiptShares c rKey := by
    unfold chainInsReceiptShares Chain.acctOrEmpty; rw [hR', hRAcc, hRD]
  by_cases hDexEq : (metas[jd]'hjd).key = df.dexKey
  · -- BRANCH A: Real DEX `df.dexKey` → swap to `safeSplCpiHandler`, apply `compiled_op12_liquidate_spec_ext`!
    obtain ⟨hVpKey, hVSz, hVpNat0, hVpOwn32, hVpDel72⟩ := spl_slot_info_of_chainDex df c metas signers ix hB hDex0 hjd hjv hndD hndV hDexEq hVpLink
    have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
    have hVNeD : jv ≠ jd := fun h => by subst h; rw [hVSz] at hDSz; exact absurd hDSz (by decide)
    have hVNeM : jv ≠ jm := fun h => by subst h; rw [hVSz] at hMSz; exact absurd hMSz (by decide)
    have hVNeP : jv ≠ jp := fun h => by subst h; rw [hVSz] at hPSz; exact absurd hPSz (by decide)
    have hVpNeD : accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd := fun h => by
      have h1 := (slotInfo c metas signers ix df.percProgId hB hjv hndV).2.2.2.1
      rw [h, hId.2.2.2.1] at h1; exact txAccSpecs_nonDup_key_ne c metas signers hjv hjd hVNeD hndV hndD h1.symm
    have hVpNeM : accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm := fun h => by
      have h1 := (slotInfo c metas signers ix df.percProgId hB hjv hndV).2.2.2.1
      have h2 := (slotInfo c metas signers ix df.percProgId hB hjm hndM).2.2.2.1
      rw [h, h2] at h1; exact txAccSpecs_nonDup_key_ne c metas signers hjv hjm hVNeM hndV hndM h1.symm
    have hVpNeP : accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp := fun h => by
      have h1 := (slotInfo c metas signers ix df.percProgId hB hjv hndV).2.2.2.1
      have h2 := (slotInfo c metas signers ix df.percProgId hB hjp hndP).2.2.2.1
      rw [h, h2] at h1; exact txAccSpecs_nonDup_key_ne c metas signers hjv hjp hVNeP hndV hndP h1.symm
    have hSwapCall := hSwap df.dexKey df.vaultPdaKey (hId.2.2.2.1.trans hDexEq) hVpNat0 hVpOwn32 hVpDel72 hVpNeD hVpNeM hVpNeP
    obtain ⟨n', dex', mkt', pfl', lt', mint', vp', tp', ix', pid', mode, liqFee, hP0', hn7',
      hN1, hN2, hN3, hN4, hN5, hN6, hModeLe, hModeEq, _, hDLen', _, _, hMLen', _, _, hPLen', _, _, _, _, hVpLink', hLTNeVpK, hBody⟩ :=
      UserSecurity.compiled_op12_liquidate_spec_ext (safeSplLaw df.dexKey df.vaultPdaKey)
        (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hSwapCall
    have hCpi0 := fun {α : Type} {m : SolanaM α} (hCfs : CpiFreeSpec (fun _ => False) 0 m) {v : α}
        (h : m { sPre with cpiHandler := safeSplCpiHandler df.dexKey df.vaultPdaKey } =
             .ok v { sPre with cpiHandler := safeSplCpiHandler df.dexKey df.vaultPdaKey }) => by
      have h1 := hCfs.1 defaultCpiHandler { sPre with cpiHandler := safeSplCpiHandler df.dexKey df.vaultPdaKey }
        { sPre with cpiHandler := safeSplCpiHandler df.dexKey df.vaultPdaKey } v h
      rwa [with_cpi_default hRes.2.2.1] at h1
    have hP0s : Input.parseIxOnly ACC_MEM_LO sPre = .ok (n', dex', ix', pid') sPre := hCpi0 (cfs_parseIxOnly ACC_MEM_LO) hP0'
    have hN1s : AccountView.nextCursor dex' sPre = .ok mkt' sPre := hCpi0 (cfs_nextCursor dex') hN1
    have hN2s : AccountView.nextCursor mkt' sPre = .ok pfl' sPre := hCpi0 (cfs_nextCursor mkt') hN2
    have hN3s : AccountView.nextCursor pfl' sPre = .ok lt' sPre := hCpi0 (cfs_nextCursor pfl') hN3
    have hN4s : AccountView.nextCursor lt' sPre = .ok mint' sPre := hCpi0 (cfs_nextCursor lt') hN4
    have hN5s : AccountView.nextCursor mint' sPre = .ok vp' sPre := hCpi0 (cfs_nextCursor mint') hN5
    have hN6s : AccountView.nextCursor vp' sPre = .ok tp' sPre := hCpi0 (cfs_nextCursor vp') hN6
    obtain ⟨n2, dex2, ix2, pid2, hP0b, hDWrtM⟩ := op12_dex_writable hCall
    rw [hP0s] at hP0b; cases hP0b
    have r1 : UserSecurity.CursorReachableN dex' sPre 1 mkt' := .next .zero hN1s
    have r2 : UserSecurity.CursorReachableN dex' sPre 2 pfl' := .next r1 hN2s
    have r3 : UserSecurity.CursorReachableN dex' sPre 3 lt' := .next r2 hN3s
    have r4 : UserSecurity.CursorReachableN dex' sPre 4 mint' := .next r3 hN4s
    have r5 : UserSecurity.CursorReachableN dex' sPre 5 vp' := .next r4 hN5s
    have r6 : UserSecurity.CursorReachableN dex' sPre 6 tp' := .next r5 hN6s
    -- Extract nonDup flags for slots 0..6 from `hCall`:
    have ⟨ndD', ndM', ndP', ndLT', ndV', ndT'⟩ :
        sPre.mem dex' = ABI.nonDupMarker ∧ sPre.mem mkt' = ABI.nonDupMarker ∧
        sPre.mem pfl' = ABI.nonDupMarker ∧ sPre.mem lt' = ABI.nonDupMarker ∧
        sPre.mem vp' = ABI.nonDupMarker ∧ sPre.mem tp' = ABI.nonDupMarker := by
      have hC0 := hCall; unfold Program.handleLiquidate at hC0
      obtain ⟨_, sa, ha, ka⟩ := bind_ok_elim hC0; rw [hP0s] at ha; cases ha
      obtain ⟨_, s1, h1, ka⟩ := bind_ok_elim ka; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
      obtain ⟨_, s2, h2, ka⟩ := bind_ok_elim ka; rw [hN1s] at h2; cases h2
      obtain ⟨_, s3, h3, ka⟩ := bind_ok_elim ka; rw [hN2s] at h3; cases h3
      obtain ⟨_, s4, h4, ka⟩ := bind_ok_elim ka; rw [hN3s] at h4; cases h4
      obtain ⟨_, s5, h5, ka⟩ := bind_ok_elim ka; rw [hN4s] at h5; cases h5
      obtain ⟨_, s6, h6, ka⟩ := bind_ok_elim ka; rw [hN5s] at h6; cases h6
      obtain ⟨_, s7, h7, ka⟩ := bind_ok_elim ka; rw [hN6s] at h7; cases h7
      obtain ⟨_, s8, h8, ka⟩ := bind_ok_elim ka; have ⟨d0, _⟩ := perc_requireNonDup_ok h8; subst s8
      obtain ⟨_, s9, h9, ka⟩ := bind_ok_elim ka; have ⟨d1, _⟩ := perc_requireNonDup_ok h9; subst s9
      obtain ⟨_, s10, h10, ka⟩ := bind_ok_elim ka; have ⟨d2, _⟩ := perc_requireNonDup_ok h10; subst s10
      obtain ⟨_, s11, h11, ka⟩ := bind_ok_elim ka; have ⟨d3, _⟩ := perc_requireNonDup_ok h11; subst s11
      obtain ⟨_, s12, h12, ka⟩ := bind_ok_elim ka; have ⟨_, _⟩ := perc_requireNonDup_ok h12; subst s12
      obtain ⟨_, s13, h13, ka⟩ := bind_ok_elim ka; have ⟨d5, _⟩ := perc_requireNonDup_ok h13; subst s13
      obtain ⟨_, s14, h14, _⟩ := bind_ok_elim ka; have ⟨d6, _⟩ := perc_requireNonDup_ok h14
      exact ⟨d0, d1, d2, d3, d5, d6⟩
    obtain ⟨jd', hjd', hDEq', _, hndDFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0s ⟨0, by omega, .zero⟩
    obtain ⟨jm', hjm', hMEq', _, hndMFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0s ⟨1, by omega, r1⟩
    obtain ⟨jp', hjp', hPEq', _, hndPFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0s ⟨2, by omega, r2⟩
    obtain ⟨jlt', hjlt', hLTEq', _, hndLTFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0s ⟨3, by omega, r3⟩
    obtain ⟨jv', hjv', hVEq', _, hndVFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0s ⟨5, by omega, r5⟩
    obtain ⟨jt', hjt', hTEq', _, hndTFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0s ⟨6, by omega, r6⟩
    have hndD' := hndDFn' ndD'; have hndM' := hndMFn' ndM'; have hndP' := hndPFn' ndP'
    have hndLT' := hndLTFn' ndLT'; have hndV' := hndVFn' ndV'; have hndT' := hndTFn' ndT'
    subst hDEq'; subst hMEq'; subst hPEq'; subst hLTEq'; subst hVEq'; subst hTEq'
    rw [readU64_with_cpi] at hDLen' hMLen' hPLen'
    simp only [user_readPubkey_with_cpi] at hVpLink' hLTNeVpK
    have hDSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd' hndD' hDLen'
    have hMSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm' hndM' hMLen'
    have hPSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp' hndP' hPLen'
    have hTup : (n, accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd, ixS, progPtr) =
        (n', accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd', ix', pid') :=
      (SvmStep.ok.inj (h0.symm.trans hP0s)).1
    have hDexPtrEq : accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd' = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd :=
      (congrArg (fun t => t.2.1) hTup).symm
    have hDexEq' : (metas[jd']'hjd').key = df.dexKey := by
      have hId' := slotInfo c metas signers ix df.percProgId hB hjd' hndD'
      rw [← hId'.2.2.2.1, hDexPtrEq, hId.2.2.2.1]; exact hDexEq
    have hVpL := readPubkey_eq_of_user hVpLink'
    obtain ⟨hVpKey', hVSz', _, _, _⟩ := spl_slot_info_of_chainDex df c metas signers ix hB hDex0 hjd' hjv' hndD' hndV' hDexEq' hVpL
    have hDNeM : jd' ≠ jm' := fun h => by subst h; rw [hDSz'] at hMSz'; exact absurd hMSz' (by decide)
    have hDNeP : jd' ≠ jp' := fun h => by subst h; rw [hDSz'] at hPSz'; exact absurd hPSz' (by decide)
    have hMNeP : jm' ≠ jp' := fun h => by subst h; rw [hMSz'] at hPSz'; exact absurd hPSz' (by decide)
    have hDNeV : jd' ≠ jv' := fun h => by subst h; rw [hDSz'] at hVSz'; exact absurd hVSz' (by decide)
    have hMNeV : jm' ≠ jv' := fun h => by subst h; rw [hMSz'] at hVSz'; exact absurd hVSz' (by decide)
    have hPNeV : jp' ≠ jv' := fun h => by subst h; rw [hPSz'] at hVSz'; exact absurd hVSz' (by decide)
    have hLTNeV : jlt' ≠ jv' := fun h => by subst h; exact hLTNeVpK rfl
    -- Idle user `pKey` CANNOT be `pfl'` (`T2.op12_liquidate_outflow_authorized` proves `pfl'` has an active leg!)
    obtain ⟨pA, hPAcc, hPOwn, hPSz0, hPMag, hPDex, hPOwner, hPMCtx, hPLegs⟩ := hUsr0
    have hPflNeP : (metas[jp']'hjp').key ≠ pKey := fun hEq => by
      obtain ⟨n1, d1, m1, p1, _, _, _, _, _, _, sl, hP01, hN11, hN21, _, _, _, _, _, _, _, _, _, _, _, hSlLt, hActFn⟩ :=
        T2.op12_liquidate_outflow_authorized (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
      rw [hP0s] at hP01; cases hP01
      rw [hN1s] at hN11; cases hN11
      rw [hN2s] at hN21; cases hN21
      have hIm' := slotInfo c metas signers ix df.percProgId hB hjm' hndM'
      have hIp' := slotInfo c metas signers ix df.percProgId hB hjp' hndP'
      have hPDm' := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm') (by omega)
      have hPDp' := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp') (by omega)
      have hStLt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have ⟨hAct, _, _, _⟩ := hActFn
        (by rw [hPDm']; have := hIm'.1; omega) (by rw [hPDm']; have := hIm'.2.1; rw [hMSz'] at this; omega)
        (by rw [hPDp']; have := hIp'.1; omega) (by rw [hPDp']; have := hIp'.2.1; rw [hPSz'] at this; omega)
      exact hAct (idle_pfl_no_active_leg df c metas signers ix hB hInv0.2.1 hjp' hEq hndP' sl hSlLt)
    have hVBD := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjd' hndD' (sz := DexOff.size) (by rw [hDSz']; decide)
    have hVBM := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjm' hndM' (sz := MktOff.size) (by rw [hMSz']; decide)
    have hVBP := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjp' hndP' (sz := PflOff.size) (by rw [hPSz']; decide)
    have hVBT0 := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjt' hndT' (sz := 0) (Nat.zero_le _)
    have hVBV0 := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjv' hndV' (sz := 0) (Nat.zero_le _)
    have hVBLT0 := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjlt' hndLT' (sz := 0) (Nat.zero_le _)
    have hDD := UserSecurity.validAccBuf_dataPtr hVBD
    have hMD := UserSecurity.validAccBuf_dataPtr hVBM
    have hPD := UserSecurity.validAccBuf_dataPtr hVBP
    have hVL1 : UserSecurity.ValidLayout1 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd'))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm'))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) :=
      ⟨hDD.2.1, hDD.2.2, hMD.2.1, hMD.2.2, hPD.2.1, hPD.2.2,
       slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjm' hDNeM hndD' hndM' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hMSz'.symm),
       slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjp' hDNeP hndD' hndP' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hPSz'.symm),
       slot_disj_data_pair c metas signers ix df.percProgId hB hjm' hjp' hMNeP hndM' hndP' (Nat.le_of_eq hMSz'.symm) (Nat.le_of_eq hPSz'.symm)⟩
    have ⟨hTokAcc, hBody2⟩ := hBody hVL1 hVBT0
      (slot_keyDisj_any c metas signers ix df.percProgId hB hjt' hjd' hndT' hndD' (Nat.le_of_eq hDSz'.symm))
      (slot_keyDisj_any c metas signers ix df.percProgId hB hjt' hjm' hndT' hndM' (Nat.le_of_eq hMSz'.symm))
      (slot_keyDisj_any c metas signers ix df.percProgId hB hjt' hjp' hndT' hndP' (Nat.le_of_eq hPSz'.symm))
    have hLTSzOf : liqFee > 0 → (c.acctOrEmpty (metas[jlt']'hjlt').key).data.size = 165 := fun hPos => by
      have ⟨_, ⟨_, hLTSZ⟩⟩ := hTokAcc hPos hVBV0 hVBLT0
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjv' hjd' hndV' hndD' (Nat.le_of_eq hDSz'.symm))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjv' hjm' hndV' hndM' (Nat.le_of_eq hMSz'.symm))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjv' hjp' hndV' hndP' (Nat.le_of_eq hPSz'.symm))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjlt' hjd' hndLT' hndD' (Nat.le_of_eq hDSz'.symm))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjlt' hjm' hndLT' hndM' (Nat.le_of_eq hMSz'.symm))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjlt' hjp' hndLT' hndP' (Nat.le_of_eq hPSz'.symm))
      rw [readU64_with_cpi] at hLTSZ
      exact slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjlt' hndLT' hLTSZ
    have hOp12 := hBody2 fun hPos =>
      let hLTSz' := hLTSzOf hPos
      have hDNeLT : jd' ≠ jlt' := fun h => by subst h; rw [hDSz'] at hLTSz'; exact absurd hLTSz' (by decide)
      have hMNeLT : jm' ≠ jlt' := fun h => by subst h; rw [hMSz'] at hLTSz'; exact absurd hLTSz' (by decide)
      have hPNeLT : jp' ≠ jlt' := fun h => by subst h; rw [hPSz'] at hLTSz'; exact absurd hLTSz' (by decide)
      ⟨serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjv' hndV' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hVSz']; decide),
       serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjlt' hndLT' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hLTSz']; decide),
       slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjv' hDNeV hndD' hndV' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hVSz'.symm),
       slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjlt' hDNeLT hndD' hndLT' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hLTSz'.symm),
       slot_disj_data_pair c metas signers ix df.percProgId hB hjm' hjv' hMNeV hndM' hndV' (Nat.le_of_eq hMSz'.symm) (Nat.le_of_eq hVSz'.symm),
       slot_disj_data_pair c metas signers ix df.percProgId hB hjm' hjlt' hMNeLT hndM' hndLT' (Nat.le_of_eq hMSz'.symm) (Nat.le_of_eq hLTSz'.symm),
       slot_disj_data_pair c metas signers ix df.percProgId hB hjp' hjv' hPNeV hndP' hndV' (Nat.le_of_eq hPSz'.symm) (Nat.le_of_eq hVSz'.symm),
       slot_disj_data_pair c metas signers ix df.percProgId hB hjp' hjlt' hPNeLT hndP' hndLT' (Nat.le_of_eq hPSz'.symm) (Nat.le_of_eq hLTSz'.symm)⟩
    have hWrtD : metaIsWritable metas df.dexKey := by
      rw [← hDexEq']; exact metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB hjd' hndD' hDWrtM
    have hNotSlotData : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
        (k : Nat) (hk : k < metas.length) (hndK : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false)
        (off len : UInt64), off.toNat + len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size →
        ∀ x : UInt64, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat →
        x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size →
        (j ≠ k ∨ x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88) →
        ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + off) len x := fun j hj hnd k hk hndK off len hfit x hx1 hx2 hDisj hin => by
      have hIk := slotInfo c metas signers ix df.percProgId hB hk hndK
      have hPDk := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) (by omega)
      have hpo := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) (b := off) (by rw [hPDk]; omega)
      unfold UserSecurity.inSpan at hin; rw [hpo, hPDk] at hin
      rcases hDisj with hjk | hHdr
      · have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hk hjk hnd hndK; rcases hD with d | d <;> omega
      · by_cases hjk : j = k
        · subst hjk; omega
        · have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hk hjk hnd hndK; rcases hD with d | d <;> omega
    -- Helper: combine common postconditions (`hSplIf, hFeeLeVb, hVb', hFive', hDMag', hDVp', hMeta', hInsPres, hHdrAll, hVNonAmt, hSplEq0, hPKeyUnch, hMKeyUnchIfNe`)
    -- for BOTH `mode = 0` and `mode = 1`!
    have hFinishA :
        (liqFee > 0 → liqFee.toNat ≤ UserSecurity.splBalance sPre (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') ∧
          UserSecurity.splBalance sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') =
            UserSecurity.splBalance sPre (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') - liqFee.toNat) →
        (liqFee = 0 → UserSecurity.splBalance sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') =
          UserSecurity.splBalance sPre (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv')) →
        liqFee.toNat ≤ (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd') + DexOff.vaultBalance)).toNat →
        (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd') + DexOff.vaultBalance)).toNat =
          (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd') + DexOff.vaultBalance)).toNat - liqFee.toNat →
        UserSecurity.dexFiveSum sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd')) =
          UserSecurity.dexFiveSum sPre (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd')) - liqFee.toNat →
        sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd') + DexOff.magic) =
          sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd') + DexOff.magic) →
        UserSecurity.readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd') + DexOff.vaultPda) =
          UserSecurity.readPubkey sPre (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd') + DexOff.vaultPda) →
        UserSecurity.MktMetaEq (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm')) sPre sPost →
        UserSecurity.MktInsPres (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm')) sPre sPost →
        (∀ (j : Nat) (hj : j < metas.length), ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
          (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
          (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x)) →
        (∀ x : UInt64, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv')) 165 x →
          ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') + 64) 8 x → sPost.mem x = sPre.mem x) →
        (∃ pA', (commitTx c metas signers sPost).accts pKey = some pA' ∧ pA'.owner = pA.owner ∧ pA'.data = pA.data) →
        ((metas[jm']'hjm').key ≠ mKey → ∀ mA, c.accts mKey = some mA →
          ∃ mA', (commitTx c metas signers sPost).accts mKey = some mA' ∧ mA'.owner = mA.owner ∧ mA'.data = mA.data) →
        ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) :=
      fun hSplPos hSpl0 hFeeLeVb hVb' hFive' hDMag' hDVp' hMeta' hInsPres hHdrAll hVNonAmt hPUnch hMUnchNe => by
        have hBalRel : UserSecurity.dexFiveSum sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd')) =
            (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd') + DexOff.vaultBalance)).toNat ∧
            (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd') + DexOff.vaultBalance)).toNat ≤
            UserSecurity.splBalance sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') := by
          obtain ⟨dexA, vA, _, hDAcc, hVAcc, _, hDSz0, _, _, hVInit, _, _, _, hFive0, hBack0⟩ := hDex0
          have hOrD : c.acctOrEmpty (metas[jd']'hjd').key = dexA := by unfold Chain.acctOrEmpty; rw [hDexEq', hDAcc]
          have hOrV : c.acctOrEmpty (metas[jv']'hjv').key = vA := by unfold Chain.acctOrEmpty; rw [hVpKey', hVAcc]
          have hRdD := fun (off : UInt64) (hf : off.toNat + 8 ≤ DexOff.size.toNat) => by
            have h := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjd' hndD' off.toNat (by rw [hOrD, hDSz0]; exact hf)
            rw [hOrD, UInt64.ofNat_toNat] at h; exact h
          have hFivePre : UserSecurity.dexFiveSum sPre (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd')) =
              (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd') + DexOff.vaultBalance)).toNat := by
            unfold UserSecurity.dexFiveSum
            rw [hRdD DexOff.totalCapital (by decide), hRdD DexOff.totalInsurance (by decide),
                hRdD DexOff.totalResidual (by decide), hRdD DexOff.totalSurplus (by decide),
                hRdD DexOff.totalRewards (by decide), hRdD DexOff.vaultBalance (by decide)]; exact hFive0
          have hBackPre : (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd') + DexOff.vaultBalance)).toNat ≤
              UserSecurity.splBalance sPre (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') := by
            rw [hRdD DexOff.vaultBalance (by decide)]
            have hSplPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjv' hndV' 64 (by rw [hOrV, hVInit.2.1]; decide)
            rw [hOrV, show UInt64.ofNat 64 = (64 : UInt64) from rfl] at hSplPre
            unfold UserSecurity.splBalance UserSecurity.SPL_TOKEN_AMOUNT_OFF; rw [hSplPre]; exact hBack0
          dsimp only [sPre] at hFivePre hBackPre hFive' hVb' hFeeLeVb
          refine ⟨by rw [hFive', hVb', hFivePre], ?_⟩
          by_cases hf0 : liqFee = 0
          · have hF0 : liqFee.toNat = 0 := by rw [hf0]; rfl
            have hS0 := hSpl0 hf0; dsimp only [sPre] at hS0
            rw [hVb', hF0, Nat.sub_zero, hS0]; exact hBackPre
          · have hPos : liqFee > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h => hf0 (UInt64.toNat_inj.mp h))
            have ⟨_, hSpl'⟩ := hSplPos hPos; dsimp only [sPre] at hSpl'
            rw [hVb', hSpl']; omega
        have hDexPost := commitTx_dex_vault_pair_conserved df c metas signers ix sPost hB hDex0 hjd' hjv' hndD' hndV' hDexEq' hVpKey'
          hWrtD (Or.inr (by dsimp only [sPre] at hVb'; rw [hVb']; omega)) (hHdrAll jd' hjd' hndD') (hHdrAll jv' hjv' hndV') hVNonAmt hDMag' hDVp' hBalRel
        obtain ⟨pA', hP', hPO, hPD⟩ := hPUnch
        have ⟨hMktPost, hNav⟩ : ChainMktInsOk df mKey (commitTx c metas signers sPost) ∧
            chainMktInsurance c mKey * chainMktTotalInsShares (commitTx c metas signers sPost) mKey ≤
              chainMktInsurance (commitTx c metas signers sPost) mKey * chainMktTotalInsShares c mKey := by
          by_cases hHitM : (metas[jm']'hjm').key = mKey
          · obtain ⟨mA, hMAcc, _, hMSz0, _, _, _, hMFb, hMInsPos, hMShPos⟩ := hMkt0
            have hOrM : c.acctOrEmpty (metas[jm']'hjm').key = mA := by unfold Chain.acctOrEmpty; rw [hHitM, hMAcc]
            have hPreSh := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjm' hndM' MktOff.totalInsShares.toNat (by rw [hOrM, hMSz0]; decide)
            have hPreFb := serializeTx_slot_readU16 c metas signers ix df.percProgId hB hjm' hndM' MktOff.maxFrontBps.toNat (by rw [hOrM, hMSz0]; decide)
            have hPreIns := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjm' hndM' MktOff.insurance.toNat (by rw [hOrM, hMSz0]; decide)
            rw [hOrM, show UInt64.ofNat MktOff.totalInsShares.toNat = MktOff.totalInsShares from rfl] at hPreSh
            rw [hOrM, show UInt64.ofNat MktOff.maxFrontBps.toNat = MktOff.maxFrontBps from rfl] at hPreFb
            rw [hOrM, show UInt64.ofNat MktOff.insurance.toNat = MktOff.insurance from rfl] at hPreIns
            have hInsLe : UserSecurity.mktIns sPre (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm')) ≤
                UserSecurity.mktIns sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm')) :=
              hInsPres.2.2 (by rw [hPreFb]; exact hMFb) (by rw [hPreSh]; exact hMShPos)
            exact commitTx_mkt_ins_of_nav df c metas signers ix sPost mKey hB hInv0.2.2.1 hjm' hHitM hndM'
              (hHdrAll jm' hjm' hndM') hMeta' hInsPres.1
              (by rw [hInsPres.2.1]; exact Nat.mul_le_mul_right _ hInsLe)
              (fun _ => by rw [hInsPres.2.1, hPreSh]; exact hMShPos)
          · obtain ⟨mA, hMAcc, hMOwn, hMSz0, hMMag, hMDex, hMSt, hMFb, hMInsPos, hMShPos⟩ := hMkt0
            obtain ⟨mA', hM', hMO, hMD⟩ := hMUnchNe hHitM mA hMAcc
            exact ⟨⟨mA', hM', hMO.trans hMOwn, by rw [hMD]; exact hMSz0, by rw [hMD]; exact hMMag,
              by rw [hMD]; exact hMDex, by rw [hMD]; exact hMSt, by rw [hMD]; exact hMFb,
              by rw [hMD]; exact hMInsPos, by rw [hMD]; exact hMShPos⟩,
              by unfold chainMktInsurance chainMktTotalInsShares Chain.acctOrEmpty; rw [hM', hMAcc, hMD]; exact Nat.le_refl _⟩
        exact ⟨⟨hDexPost,
          ⟨pA', hP', hPO.trans hPOwn, by rw [hPD]; exact hPSz0, by rw [hPD]; exact hPMag,
           by rw [hPD]; exact hPDex, by rw [hPD]; exact hPOwner, by rw [hPD]; exact hPMCtx,
           fun idx hlt => by rw [hPD]; exact hPLegs idx hlt⟩,
          hMktPost, hRecPost, hRewOut⟩,
          by unfold chainPflCapital Chain.acctOrEmpty; rw [hP', hPAcc, hPD]; exact Nat.le_refl _,
          hNav, hRecShEq⟩
    by_cases hm0 : mode = 0
    · -- SUB-BRANCH A1: `mode = 0` (backstop / ADL liquidation, 7 accounts)
      obtain ⟨hSplIf, _, hFeeLeVb, hVb', hFive', _, _, _, _, hDMag', _, hDVp', _, hMeta', _, hFrame', hInsPres⟩ := hOp12.1 hm0
      unfold UserSecurity.MktMetaEq at hMeta'
      unfold UserSecurity.MktInsPres at hInsPres
      simp only [readU64_with_cpi, readU32_with_cpi, readU16_with_cpi, readU8_with_cpi, user_readPubkey_with_cpi, splBalance_with_cpi, dexFiveSum_with_cpi, mktIns_with_cpi] at hSplIf hFeeLeVb hVb' hFive' hDMag' hDVp' hMeta' hFrame' hInsPres
      have hTokDisjOf : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
          (x : UInt64), (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat →
          x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size →
          (x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 ∨
            (j ≠ jv' ∧ (liqFee > 0 → j ≠ jlt'))) →
          liqFee = 0 ∨ (¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') + UserSecurity.SPL_TOKEN_AMOUNT_OFF) 8 x ∧
                        ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt') + UserSecurity.SPL_TOKEN_AMOUNT_OFF) 8 x) := fun j hj hnd x hx1 hx2 hCond => by
        by_cases hf0 : liqFee = 0
        · exact Or.inl hf0
        · have hPos : liqFee > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h => hf0 (UInt64.toNat_inj.mp h))
          rcases hCond with hHdr | ⟨hNV, hNLT⟩
          · exact Or.inr ⟨hNotSlotData j hj hnd jv' hjv' hndV' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide) x hx1 hx2 (Or.inr hHdr),
                          hNotSlotData j hj hnd jlt' hjlt' hndLT' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hLTSzOf hPos]; decide) x hx1 hx2 (Or.inr hHdr)⟩
          · exact Or.inr ⟨hNotSlotData j hj hnd jv' hjv' hndV' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide) x hx1 hx2 (Or.inl hNV),
                          hNotSlotData j hj hnd jlt' hjlt' hndLT' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hLTSzOf hPos]; decide) x hx1 hx2 (Or.inl (hNLT hPos))⟩
      have hHdrAll : ∀ (j : Nat) (hj : j < metas.length), ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
          (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
          (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) := fun j hj hnd => by
        have hNB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1
        have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) →
            sPost.mem x = sPre.mem x := fun x hx => by
          have hb := hNB x hx
          have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
          exact hFrame' x (by omega)
            (by have h := hNotSlotData j hj hnd jd' hjd' hndD' 0 DexOff.size (by rw [hDSz']; decide) x (by omega) (by omega) (Or.inr hb.2.2.1); rwa [u64_add_0] at h)
            (by have h := hNotSlotData j hj hnd jm' hjm' hndM' 0 MktOff.size (by rw [hMSz']; decide) x (by omega) (by omega) (Or.inr hb.2.2.1); rwa [u64_add_0] at h)
            (by have h := hNotSlotData j hj hnd jp' hjp' hndP' 0 PflOff.size (by rw [hPSz']; decide) x (by omega) (by omega) (Or.inr hb.2.2.1); rwa [u64_add_0] at h)
            (hTokDisjOf j hj hnd x (by omega) (by omega) (Or.inl hb.2.2.1))
        exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
      have hVNonAmt : ∀ x : UInt64, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv')) 165 x →
          ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') + 64) 8 x → sPost.mem x = sPre.mem x := fun x hx hNot64 => by
        have hIv := slotInfo c metas signers ix df.percProgId hB hjv' hndV'
        have hPDv := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') (by omega)
        unfold inSpanNat at hx; rw [hPDv] at hx
        have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
        exact hFrame' x (by omega)
          (by have h := hNotSlotData jv' hjv' hndV' jd' hjd' hndD' 0 DexOff.size (by rw [hDSz']; decide) x (by omega) (by rw [hVSz']; omega) (Or.inl hDNeV.symm); rwa [u64_add_0] at h)
          (by have h := hNotSlotData jv' hjv' hndV' jm' hjm' hndM' 0 MktOff.size (by rw [hMSz']; decide) x (by omega) (by rw [hVSz']; omega) (Or.inl hMNeV.symm); rwa [u64_add_0] at h)
          (by have h := hNotSlotData jv' hjv' hndV' jp' hjp' hndP' 0 PflOff.size (by rw [hPSz']; decide) x (by omega) (by rw [hVSz']; omega) (Or.inl hPNeV.symm); rwa [u64_add_0] at h)
          (if hf0 : liqFee = 0 then Or.inl hf0 else
            have hPos : liqFee > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h => hf0 (UInt64.toNat_inj.mp h))
            Or.inr ⟨hNot64, hNotSlotData jv' hjv' hndV' jlt' hjlt' hndLT' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hLTSzOf hPos]; decide) x (by omega) (by rw [hVSz']; omega) (Or.inl hLTNeV.symm)⟩)
      apply hFinishA (fun hPos => ⟨(hSplIf hPos).1, (hSplIf hPos).2.1⟩)
        (fun hf0 => by
          have hIv := slotInfo c metas signers ix df.percProgId hB hjv' hndV'
          have hPDv := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') (by omega)
          have h64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') + 64).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv').toNat + 88 + 64 := by
            rw [u64_add_toNat_noWrap (by rw [hPDv]; have : (64 : UInt64).toNat = 64 := rfl; omega), hPDv]; rfl
          unfold UserSecurity.splBalance UserSecurity.SPL_TOKEN_AMOUNT_OFF
          rw [readU64_eq_of_memEqRange (s1 := sPost) (s2 := sPre) (by rw [h64]; omega) fun x hx => by
            unfold inSpan at hx; rw [h64] at hx; have : (8 : UInt64).toNat = 8 := rfl
            have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
            exact hFrame' x (by omega)
              (by have h := hNotSlotData jv' hjv' hndV' jd' hjd' hndD' 0 DexOff.size (by rw [hDSz']; decide) x (by omega) (by rw [hVSz']; omega) (Or.inl hDNeV.symm); rwa [u64_add_0] at h)
              (by have h := hNotSlotData jv' hjv' hndV' jm' hjm' hndM' 0 MktOff.size (by rw [hMSz']; decide) x (by omega) (by rw [hVSz']; omega) (Or.inl hMNeV.symm); rwa [u64_add_0] at h)
              (by have h := hNotSlotData jv' hjv' hndV' jp' hjp' hndP' 0 PflOff.size (by rw [hPSz']; decide) x (by omega) (by rw [hVSz']; omega) (Or.inl hPNeV.symm); rwa [u64_add_0] at h)
              (Or.inl hf0)])
        hFeeLeVb hVb' hFive' hDMag' hDVp' hMeta' hInsPres hHdrAll hVNonAmt
      · obtain ⟨pA', hP', hPO, hPD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost pKey pA hB hPAcc
          fun j hj hkj hnd => by
            have hOr : c.acctOrEmpty (metas[j]'hj).key = pA := by unfold Chain.acctOrEmpty; rw [hkj, hPAcc]
            have hNeD : j ≠ jd' := fun h => by subst h; rw [hOr, hPSz0] at hDSz'; exact absurd hDSz' (by decide)
            have hNeM : j ≠ jm' := fun h => by subst h; rw [hOr, hPSz0] at hMSz'; exact absurd hMSz' (by decide)
            have hNeP : j ≠ jp' := fun h => by subst h; exact hPflNeP hkj
            have hNeV : j ≠ jv' := fun h => by subst h; rw [hOr, hPSz0] at hVSz'; exact absurd hVSz' (by decide)
            have ⟨hO, hL⟩ := hHdrAll j hj hnd
            refine ⟨hO, hL, fun x hx => ?_⟩
            have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x (by rw [hOr]; exact hx)
            have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
            exact hFrame' x (by omega)
              (by have h := hNotSlotData j hj hnd jd' hjd' hndD' 0 DexOff.size (by rw [hDSz']; decide) x (by omega) (by omega) (Or.inl hNeD); rwa [u64_add_0] at h)
              (by have h := hNotSlotData j hj hnd jm' hjm' hndM' 0 MktOff.size (by rw [hMSz']; decide) x (by omega) (by omega) (Or.inl hNeM); rwa [u64_add_0] at h)
              (by have h := hNotSlotData j hj hnd jp' hjp' hndP' 0 PflOff.size (by rw [hPSz']; decide) x (by omega) (by omega) (Or.inl hNeP); rwa [u64_add_0] at h)
              (hTokDisjOf j hj hnd x (by omega) (by omega) (Or.inr ⟨hNeV, fun hPos h => by subst h; have hL := hLTSzOf hPos; rw [hOr, hPSz0] at hL; exact absurd hL (by decide)⟩))
        exact ⟨pA', hP', hPO, hPD⟩
      · intro hMNe mA hMAcc
        obtain ⟨_, hM2, _, hMSz0, _, _, _, _, _, _⟩ := hMkt0; rw [hMAcc] at hM2; cases hM2
        obtain ⟨mA', hM', hMO, hMD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost mKey mA hB hMAcc
          fun j hj hkj hnd => by
            have hOr : c.acctOrEmpty (metas[j]'hj).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hMAcc]
            have hNeD : j ≠ jd' := fun h => by subst h; rw [hOr, hMSz0] at hDSz'; exact absurd hDSz' (by decide)
            have hNeM : j ≠ jm' := fun h => by subst h; exact hMNe hkj
            have hNeP : j ≠ jp' := fun h => by subst h; rw [hOr, hMSz0] at hPSz'; exact absurd hPSz' (by decide)
            have hNeV : j ≠ jv' := fun h => by subst h; rw [hOr, hMSz0] at hVSz'; exact absurd hVSz' (by decide)
            have ⟨hO, hL⟩ := hHdrAll j hj hnd
            refine ⟨hO, hL, fun x hx => ?_⟩
            have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x (by rw [hOr]; exact hx)
            have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
            exact hFrame' x (by omega)
              (by have h := hNotSlotData j hj hnd jd' hjd' hndD' 0 DexOff.size (by rw [hDSz']; decide) x (by omega) (by omega) (Or.inl hNeD); rwa [u64_add_0] at h)
              (by have h := hNotSlotData j hj hnd jm' hjm' hndM' 0 MktOff.size (by rw [hMSz']; decide) x (by omega) (by omega) (Or.inl hNeM); rwa [u64_add_0] at h)
              (by have h := hNotSlotData j hj hnd jp' hjp' hndP' 0 PflOff.size (by rw [hPSz']; decide) x (by omega) (by omega) (Or.inl hNeP); rwa [u64_add_0] at h)
              (hTokDisjOf j hj hnd x (by omega) (by omega) (Or.inr ⟨hNeV, fun hPos h => by subst h; have hL := hLTSzOf hPos; rw [hOr, hMSz0] at hL; exact absurd hL (by decide)⟩))
        exact ⟨mA', hM', hMO, hMD⟩
    · -- SUB-BRANCH A2: `mode = 1` (liquidator takeover, 9 accounts: `liqPfl` & `liqOwner` signed!)
      have hM1 : mode = 1 := UInt8.toNat_inj.mp (by
        have h0u : (0 : UInt8).toNat = 0 := rfl; have h1u : (1 : UInt8).toNat = 1 := rfl
        have hne : mode.toNat ≠ 0 := fun h => hm0 (UInt8.toNat_inj.mp (by omega))
        omega)
      obtain ⟨hn9, liqPfl, liqOwner, hN7, hLpHdrFn, hM1Post⟩ := hOp12.2 hM1
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjt' hjd' hndT' hndD' (Nat.le_of_eq hDSz'.symm))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjt' hjm' hndT' hndM' (Nat.le_of_eq hMSz'.symm))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjt' hjp' hndT' hndP' (Nat.le_of_eq hPSz'.symm))
        fun hPos =>
          ⟨slot_hdrDisj_any c metas signers ix df.percProgId hB hjt' hjv' hndT' hndV' (Nat.le_of_eq hVSz'.symm),
           slot_hdrDisj_any c metas signers ix df.percProgId hB hjt' hjlt' hndT' hndLT' (Nat.le_of_eq (hLTSzOf hPos).symm)⟩
      have hN7s : AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt') sPre = .ok liqPfl sPre :=
        hCpi0 (cfs_nextCursor _) hN7
      have r7 : UserSecurity.CursorReachableN (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd') sPre 7 liqPfl := .next r6 hN7s
      have hIxEq : ix' = ixS := (congrArg (fun t => t.2.2.1) hTup).symm
      have hM1S : (if ixS.len > 1 then sPre.readU8 (ixS.ptr + 1) else 0) = 1 := by
        rw [← hIxEq]; rw [readU8_with_cpi] at hModeEq; exact hModeEq.symm.trans hM1
      obtain ⟨lp0, lo0, _, r7_0, hN8_0, ndLP0, ndLO0⟩ := hM1Info hM1S
      have hLpEq0 : liqPfl = lp0 := cursorReachableN_det (by rw [hDexPtrEq] at r7; exact r7) r7_0
      have ndLP' : sPre.mem liqPfl = ABI.nonDupMarker := hLpEq0 ▸ ndLP0
      obtain ⟨jlp', hjlp', hLPEq', _, hndLPFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0s ⟨7, by omega, r7⟩
      have hndLP' := hndLPFn' ndLP'
      subst hLPEq'
      have hPidInfo := parseIxOnly_progPtr_info c metas signers ix df.percProgId hB hP0s
      have hIp' := slotInfo c metas signers ix df.percProgId hB hjp' hndP'
      have hId' := slotInfo c metas signers ix df.percProgId hB hjd' hndD'
      have hKeyDisjSlot : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
          (k : Nat) (hk : k < metas.length) (hndK : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false)
          (sz : UInt64), sz.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size →
          ∀ a : UInt64, UserSecurity.inSpan (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) 32 a →
          ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) sz a := fun j hj hnd k hk hndK sz hSz a ha hin => by
        have hIj := slotInfo c metas signers ix df.percProgId hB hj hnd
        have hIk := slotInfo c metas signers ix df.percProgId hB hk hndK
        have hKP := keyPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
        have hDP := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) (by omega)
        unfold UserSecurity.inSpan at ha hin; rw [hKP] at ha; rw [hDP] at hin
        have : (32 : UInt64).toNat = 32 := rfl
        by_cases hjk : j = k
        · subst hjk; omega
        · have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hk hjk hnd hndK; rcases hD with d | d <;> omega
      have hPidDisjSlot : ∀ (k : Nat) (hk : k < metas.length) (hndK : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false)
          (sz : UInt64), sz.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size →
          ∀ a : UInt64, UserSecurity.inSpan pid' 32 a →
          ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) sz a := fun k hk hndK sz hSz a ha hin => by
        have hIk := slotInfo c metas signers ix df.percProgId hB hk hndK
        have hDP := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) (by omega)
        have hPl := hPidInfo.2.2 k hk hndK
        unfold UserSecurity.inSpan at ha hin; rw [hDP] at hin; omega
      have hKeyOrPidSafe : ∀ a : UInt64, (UserSecurity.inSpan pid' 32 a ∨
          UserSecurity.inSpan (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd')) 32 a ∨
          UserSecurity.inSpan (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) 32 a) →
          UserSecurity.ACC_MEM_LO.toNat ≤ a.toNat ∧
          ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd')) DexOff.size a ∧
          ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm')) MktOff.size a ∧
          ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) PflOff.size a ∧
          (liqFee = 0 ∨ (¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv')) UserSecurity.SPL_TOKEN_SIZE a ∧
                         ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt')) UserSecurity.SPL_TOKEN_SIZE a)) := fun a hA => by
        have hLoA : UserSecurity.ACC_MEM_LO.toNat ≤ a.toNat := by
          have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
          rcases hA with h1 | h2 | h3
          · unfold UserSecurity.inSpan at h1; omega
          · have hK := keyPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd') (by omega); unfold UserSecurity.inSpan at h2; rw [hK] at h2; omega
          · have hK := keyPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp') (by omega); unfold UserSecurity.inSpan at h3; rw [hK] at h3; omega
        have hOne : ∀ (k : Nat) (hk : k < metas.length) (hndK : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false)
            (sz : UInt64), sz.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size →
            ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) sz a := fun k hk hndK sz hSz =>
          hA.elim (hPidDisjSlot k hk hndK sz hSz a) fun h2 =>
            h2.elim (hKeyDisjSlot jd' hjd' hndD' k hk hndK sz hSz a) (hKeyDisjSlot jp' hjp' hndP' k hk hndK sz hSz a)
        refine ⟨hLoA, hOne jd' hjd' hndD' DexOff.size (Nat.le_of_eq hDSz'.symm),
          hOne jm' hjm' hndM' MktOff.size (Nat.le_of_eq hMSz'.symm),
          hOne jp' hjp' hndP' PflOff.size (Nat.le_of_eq hPSz'.symm), ?_⟩
        by_cases hf0 : liqFee = 0
        · exact Or.inl hf0
        · have hPos : liqFee > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h => hf0 (UInt64.toNat_inj.mp h))
          exact Or.inr ⟨hOne jv' hjv' hndV' UserSecurity.SPL_TOKEN_SIZE (Nat.le_of_eq hVSz'.symm),
                        hOne jlt' hjlt' hndLT' UserSecurity.SPL_TOKEN_SIZE (Nat.le_of_eq (hLTSzOf hPos).symm)⟩
      have hKP_p : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')).toNat + 32 < 2 ^ 64 := by
        rw [keyPtr_toNat (by omega)]; omega
      have hKP_d : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd')).toNat + 32 < 2 ^ 64 := by
        rw [keyPtr_toNat (by omega)]; omega
      have ⟨hN8', _, _, hLPLen'⟩ := hLpHdrFn
        (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjlp' hndLP' (sz := 0) (Nat.zero_le _))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjlp' hjd' hndLP' hndD' (Nat.le_of_eq hDSz'.symm))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjlp' hjm' hndLP' hndM' (Nat.le_of_eq hMSz'.symm))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjlp' hjp' hndLP' hndP' (Nat.le_of_eq hPSz'.symm))
        (fun hPos => ⟨slot_hdrDisj_any c metas signers ix df.percProgId hB hjlp' hjv' hndLP' hndV' (Nat.le_of_eq hVSz'.symm),
                      slot_hdrDisj_any c metas signers ix df.percProgId hB hjlp' hjlt' hndLP' hndLT' (Nat.le_of_eq (hLTSzOf hPos).symm)⟩)
        hPidInfo.2.1 hKP_p (fun a hA => hKeyOrPidSafe a (hA.elim Or.inl (fun h => Or.inr (Or.inr h))))
      rw [readU64_with_cpi] at hLPLen'
      have hLPSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjlp' hndLP' hLPLen'
      have hN8s : AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlp') sPre = .ok liqOwner sPre :=
        hCpi0 (cfs_nextCursor _) hN8'
      have hLoEq0 : liqOwner = lo0 := by rw [← hLpEq0] at hN8_0; rw [hN8s] at hN8_0; cases hN8_0; rfl
      have ndLO' : sPre.mem liqOwner = ABI.nonDupMarker := hLoEq0 ▸ ndLO0
      have r8 : UserSecurity.CursorReachableN (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd') sPre 8 liqOwner := .next r7 hN8s
      obtain ⟨jlo', hjlo', hLOEq', _, hndLOFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0s ⟨8, by omega, r8⟩
      have hndLO' := hndLOFn' ndLO'
      subst hLOEq'
      have hLPNeD : jlp' ≠ jd' := fun h => by subst h; rw [hLPSz'] at hDSz'; exact absurd hDSz' (by decide)
      have hLPNeM : jlp' ≠ jm' := fun h => by subst h; rw [hLPSz'] at hMSz'; exact absurd hMSz' (by decide)
      have hLPNeV : jlp' ≠ jv' := fun h => by subst h; rw [hLPSz'] at hVSz'; exact absurd hVSz' (by decide)
      have hLPNeP : jlp' ≠ jp' := fun h => by
        subst h
        have h2 := (hLpHdrFn
          (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjlp' hndLP' (sz := 0) (Nat.zero_le _))
          (slot_hdrDisj_any c metas signers ix df.percProgId hB hjlp' hjd' hndLP' hndD' (Nat.le_of_eq hDSz'.symm))
          (slot_hdrDisj_any c metas signers ix df.percProgId hB hjlp' hjm' hndLP' hndM' (Nat.le_of_eq hMSz'.symm))
          (slot_hdrDisj_any c metas signers ix df.percProgId hB hjlp' hjlp' hndLP' hndLP' (Nat.le_of_eq hPSz'.symm))
          (fun hPos => ⟨slot_hdrDisj_any c metas signers ix df.percProgId hB hjlp' hjv' hndLP' hndV' (Nat.le_of_eq hVSz'.symm),
                        slot_hdrDisj_any c metas signers ix df.percProgId hB hjlp' hjlt' hndLP' hndLT' (Nat.le_of_eq (hLTSzOf hPos).symm)⟩)
          hPidInfo.2.1 hKP_p (fun a hA => hKeyOrPidSafe a (hA.elim Or.inl (fun h => Or.inr (Or.inr h))))).2.1
        exact h2 rfl
      obtain ⟨_, hLoSig', _, _, _, _, _, hLoOwn', hSplIf, _, hFeeLeVb, hVb', hFive', _, _, _, _,
        hDMag', _, hDVp', _, hMeta', _, _, hFrame', hInsPres⟩ := hM1Post
        (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjlp' hndLP' (sz := PflOff.size) (by rw [hLPSz']; decide))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjlp' hjd' hndLP' hndD' (Nat.le_of_eq hDSz'.symm))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjlp' hjm' hndLP' hndM' (Nat.le_of_eq hMSz'.symm))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjlp' hjp' hndLP' hndP' (Nat.le_of_eq hPSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjlp' hjd' hLPNeD hndLP' hndD' (Nat.le_of_eq hLPSz'.symm) (Nat.le_of_eq hDSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjlp' hjm' hLPNeM hndLP' hndM' (Nat.le_of_eq hLPSz'.symm) (Nat.le_of_eq hMSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjlp' hjp' hLPNeP hndLP' hndP' (Nat.le_of_eq hLPSz'.symm) (Nat.le_of_eq hPSz'.symm))
        (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjlo' hndLO' (sz := 0) (Nat.zero_le _))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjlo' hjd' hndLO' hndD' (Nat.le_of_eq hDSz'.symm))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjlo' hjm' hndLO' hndM' (Nat.le_of_eq hMSz'.symm))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjlo' hjp' hndLO' hndP' (Nat.le_of_eq hPSz'.symm))
        (fun hPos =>
          have hLPNeLT : jlp' ≠ jlt' := fun h => by subst h; have hL := hLTSzOf hPos; rw [hLPSz'] at hL; exact absurd hL (by decide)
          ⟨slot_hdrDisj_any c metas signers ix df.percProgId hB hjlp' hjv' hndLP' hndV' (Nat.le_of_eq hVSz'.symm),
           slot_hdrDisj_any c metas signers ix df.percProgId hB hjlp' hjlt' hndLP' hndLT' (Nat.le_of_eq (hLTSzOf hPos).symm),
           slot_disj_data_pair c metas signers ix df.percProgId hB hjlp' hjv' hLPNeV hndLP' hndV' (Nat.le_of_eq hLPSz'.symm) (Nat.le_of_eq hVSz'.symm),
           slot_disj_data_pair c metas signers ix df.percProgId hB hjlp' hjlt' hLPNeLT hndLP' hndLT' (Nat.le_of_eq hLPSz'.symm) (Nat.le_of_eq (hLTSzOf hPos).symm),
           slot_hdrDisj_any c metas signers ix df.percProgId hB hjlo' hjv' hndLO' hndV' (Nat.le_of_eq hVSz'.symm),
           slot_hdrDisj_any c metas signers ix df.percProgId hB hjlo' hjlt' hndLO' hndLT' (Nat.le_of_eq (hLTSzOf hPos).symm)⟩)
        hPidInfo.2.1 hKP_d hKP_p hKeyOrPidSafe
      unfold UserSecurity.MktMetaEq at hMeta'
      unfold UserSecurity.MktInsPres at hInsPres
      simp only [readU64_with_cpi, readU32_with_cpi, readU16_with_cpi, readU8_with_cpi, user_readPubkey_with_cpi, splBalance_with_cpi, dexFiveSum_with_cpi, mktIns_with_cpi] at hLoOwn' hSplIf hFeeLeVb hVb' hFive' hDMag' hDVp' hMeta' hFrame' hInsPres
      -- `liqPfl.key ≠ pKey` because `liqOwner` signed (`u ∉ signers`) and `liqPfl.owner = liqOwner.key`!
      have hLiqPflNeP : (metas[jlp']'hjlp').key ≠ pKey := fun hEq => by
        have hIlo := slotInfo c metas signers ix df.percProgId hB hjlo' hndLO'
        have hOrLP : c.acctOrEmpty (metas[jlp']'hjlp').key = pA := by unfold Chain.acctOrEmpty; rw [hEq, hPAcc]
        have hOwnLP := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjlp' hndLP' PflOff.owner.toNat (by rw [hOrLP, hPSz0]; decide)
        rw [hOrLP, show UInt64.ofNat PflOff.owner.toNat = PflOff.owner from rfl] at hOwnLP
        have hLoKeyU : (metas[jlo']'hjlo').key = u :=
          hIlo.2.2.2.1.symm.trans ((readPubkey_eq_of_user hLoOwn').trans (hOwnLP.trans hPOwner))
        exact hNotSig (hLoKeyU ▸ hIlo.2.2.2.2.2.2.2.1.mp hLoSig')
      have hTokDisjOf : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
          (x : UInt64), (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat →
          x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size →
          (x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 ∨
            (j ≠ jv' ∧ (liqFee > 0 → j ≠ jlt'))) →
          liqFee = 0 ∨ (¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') + UserSecurity.SPL_TOKEN_AMOUNT_OFF) 8 x ∧
                        ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt') + UserSecurity.SPL_TOKEN_AMOUNT_OFF) 8 x) := fun j hj hnd x hx1 hx2 hCond => by
        by_cases hf0 : liqFee = 0
        · exact Or.inl hf0
        · have hPos : liqFee > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h => hf0 (UInt64.toNat_inj.mp h))
          rcases hCond with hHdr | ⟨hNV, hNLT⟩
          · exact Or.inr ⟨hNotSlotData j hj hnd jv' hjv' hndV' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide) x hx1 hx2 (Or.inr hHdr),
                          hNotSlotData j hj hnd jlt' hjlt' hndLT' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hLTSzOf hPos]; decide) x hx1 hx2 (Or.inr hHdr)⟩
          · exact Or.inr ⟨hNotSlotData j hj hnd jv' hjv' hndV' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide) x hx1 hx2 (Or.inl hNV),
                          hNotSlotData j hj hnd jlt' hjlt' hndLT' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hLTSzOf hPos]; decide) x hx1 hx2 (Or.inl (hNLT hPos))⟩
      have hHdrAll : ∀ (j : Nat) (hj : j < metas.length), ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
          (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
          (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) := fun j hj hnd => by
        have hNB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1
        have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) →
            sPost.mem x = sPre.mem x := fun x hx => by
          have hb := hNB x hx
          have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
          exact hFrame' x (by omega)
            (by have h := hNotSlotData j hj hnd jd' hjd' hndD' 0 DexOff.size (by rw [hDSz']; decide) x (by omega) (by omega) (Or.inr hb.2.2.1); rwa [u64_add_0] at h)
            (by have h := hNotSlotData j hj hnd jm' hjm' hndM' 0 MktOff.size (by rw [hMSz']; decide) x (by omega) (by omega) (Or.inr hb.2.2.1); rwa [u64_add_0] at h)
            (by have h := hNotSlotData j hj hnd jp' hjp' hndP' 0 PflOff.size (by rw [hPSz']; decide) x (by omega) (by omega) (Or.inr hb.2.2.1); rwa [u64_add_0] at h)
            (by have h := hNotSlotData j hj hnd jlp' hjlp' hndLP' 0 PflOff.size (by rw [hLPSz']; decide) x (by omega) (by omega) (Or.inr hb.2.2.1); rwa [u64_add_0] at h)
            (hTokDisjOf j hj hnd x (by omega) (by omega) (Or.inl hb.2.2.1))
        exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
      have hVNonAmt : ∀ x : UInt64, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv')) 165 x →
          ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') + 64) 8 x → sPost.mem x = sPre.mem x := fun x hx hNot64 => by
        have hIv := slotInfo c metas signers ix df.percProgId hB hjv' hndV'
        have hPDv := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') (by omega)
        unfold inSpanNat at hx; rw [hPDv] at hx
        have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
        exact hFrame' x (by omega)
          (by have h := hNotSlotData jv' hjv' hndV' jd' hjd' hndD' 0 DexOff.size (by rw [hDSz']; decide) x (by omega) (by rw [hVSz']; omega) (Or.inl hDNeV.symm); rwa [u64_add_0] at h)
          (by have h := hNotSlotData jv' hjv' hndV' jm' hjm' hndM' 0 MktOff.size (by rw [hMSz']; decide) x (by omega) (by rw [hVSz']; omega) (Or.inl hMNeV.symm); rwa [u64_add_0] at h)
          (by have h := hNotSlotData jv' hjv' hndV' jp' hjp' hndP' 0 PflOff.size (by rw [hPSz']; decide) x (by omega) (by rw [hVSz']; omega) (Or.inl hPNeV.symm); rwa [u64_add_0] at h)
          (by have h := hNotSlotData jv' hjv' hndV' jlp' hjlp' hndLP' 0 PflOff.size (by rw [hLPSz']; decide) x (by omega) (by rw [hVSz']; omega) (Or.inl hLPNeV.symm); rwa [u64_add_0] at h)
          (if hf0 : liqFee = 0 then Or.inl hf0 else
            have hPos : liqFee > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h => hf0 (UInt64.toNat_inj.mp h))
            Or.inr ⟨hNot64, hNotSlotData jv' hjv' hndV' jlt' hjlt' hndLT' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hLTSzOf hPos]; decide) x (by omega) (by rw [hVSz']; omega) (Or.inl hLTNeV.symm)⟩)
      apply hFinishA (fun hPos => ⟨(hSplIf hPos).1, (hSplIf hPos).2.1⟩)
        (fun hf0 => by
          have hIv := slotInfo c metas signers ix df.percProgId hB hjv' hndV'
          have hPDv := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') (by omega)
          have h64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') + 64).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv').toNat + 88 + 64 := by
            rw [u64_add_toNat_noWrap (by rw [hPDv]; have : (64 : UInt64).toNat = 64 := rfl; omega), hPDv]; rfl
          unfold UserSecurity.splBalance UserSecurity.SPL_TOKEN_AMOUNT_OFF
          rw [readU64_eq_of_memEqRange (s1 := sPost) (s2 := sPre) (by rw [h64]; omega) fun x hx => by
            unfold inSpan at hx; rw [h64] at hx; have : (8 : UInt64).toNat = 8 := rfl
            have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
            exact hFrame' x (by omega)
              (by have h := hNotSlotData jv' hjv' hndV' jd' hjd' hndD' 0 DexOff.size (by rw [hDSz']; decide) x (by omega) (by rw [hVSz']; omega) (Or.inl hDNeV.symm); rwa [u64_add_0] at h)
              (by have h := hNotSlotData jv' hjv' hndV' jm' hjm' hndM' 0 MktOff.size (by rw [hMSz']; decide) x (by omega) (by rw [hVSz']; omega) (Or.inl hMNeV.symm); rwa [u64_add_0] at h)
              (by have h := hNotSlotData jv' hjv' hndV' jp' hjp' hndP' 0 PflOff.size (by rw [hPSz']; decide) x (by omega) (by rw [hVSz']; omega) (Or.inl hPNeV.symm); rwa [u64_add_0] at h)
              (by have h := hNotSlotData jv' hjv' hndV' jlp' hjlp' hndLP' 0 PflOff.size (by rw [hLPSz']; decide) x (by omega) (by rw [hVSz']; omega) (Or.inl hLPNeV.symm); rwa [u64_add_0] at h)
              (Or.inl hf0)])
        hFeeLeVb hVb' hFive' hDMag' hDVp' hMeta' hInsPres hHdrAll hVNonAmt
      · obtain ⟨pA', hP', hPO, hPD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost pKey pA hB hPAcc
          fun j hj hkj hnd => by
            have hOr : c.acctOrEmpty (metas[j]'hj).key = pA := by unfold Chain.acctOrEmpty; rw [hkj, hPAcc]
            have hNeD : j ≠ jd' := fun h => by subst h; rw [hOr, hPSz0] at hDSz'; exact absurd hDSz' (by decide)
            have hNeM : j ≠ jm' := fun h => by subst h; rw [hOr, hPSz0] at hMSz'; exact absurd hMSz' (by decide)
            have hNeP : j ≠ jp' := fun h => by subst h; exact hPflNeP hkj
            have hNeLP : j ≠ jlp' := fun h => by subst h; exact hLiqPflNeP hkj
            have hNeV : j ≠ jv' := fun h => by subst h; rw [hOr, hPSz0] at hVSz'; exact absurd hVSz' (by decide)
            have ⟨hO, hL⟩ := hHdrAll j hj hnd
            refine ⟨hO, hL, fun x hx => ?_⟩
            have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x (by rw [hOr]; exact hx)
            have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
            exact hFrame' x (by omega)
              (by have h := hNotSlotData j hj hnd jd' hjd' hndD' 0 DexOff.size (by rw [hDSz']; decide) x (by omega) (by omega) (Or.inl hNeD); rwa [u64_add_0] at h)
              (by have h := hNotSlotData j hj hnd jm' hjm' hndM' 0 MktOff.size (by rw [hMSz']; decide) x (by omega) (by omega) (Or.inl hNeM); rwa [u64_add_0] at h)
              (by have h := hNotSlotData j hj hnd jp' hjp' hndP' 0 PflOff.size (by rw [hPSz']; decide) x (by omega) (by omega) (Or.inl hNeP); rwa [u64_add_0] at h)
              (by have h := hNotSlotData j hj hnd jlp' hjlp' hndLP' 0 PflOff.size (by rw [hLPSz']; decide) x (by omega) (by omega) (Or.inl hNeLP); rwa [u64_add_0] at h)
              (hTokDisjOf j hj hnd x (by omega) (by omega) (Or.inr ⟨hNeV, fun hPos h => by subst h; have hL := hLTSzOf hPos; rw [hOr, hPSz0] at hL; exact absurd hL (by decide)⟩))
        exact ⟨pA', hP', hPO, hPD⟩
      · intro hMNe mA hMAcc
        obtain ⟨_, hM2, _, hMSz0, _, _, _, _, _, _⟩ := hMkt0; rw [hMAcc] at hM2; cases hM2
        obtain ⟨mA', hM', hMO, hMD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost mKey mA hB hMAcc
          fun j hj hkj hnd => by
            have hOr : c.acctOrEmpty (metas[j]'hj).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hMAcc]
            have hNeD : j ≠ jd' := fun h => by subst h; rw [hOr, hMSz0] at hDSz'; exact absurd hDSz' (by decide)
            have hNeM : j ≠ jm' := fun h => by subst h; exact hMNe hkj
            have hNeP : j ≠ jp' := fun h => by subst h; rw [hOr, hMSz0] at hPSz'; exact absurd hPSz' (by decide)
            have hNeLP : j ≠ jlp' := fun h => by subst h; rw [hOr, hMSz0] at hLPSz'; exact absurd hLPSz' (by decide)
            have hNeV : j ≠ jv' := fun h => by subst h; rw [hOr, hMSz0] at hVSz'; exact absurd hVSz' (by decide)
            have ⟨hO, hL⟩ := hHdrAll j hj hnd
            refine ⟨hO, hL, fun x hx => ?_⟩
            have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x (by rw [hOr]; exact hx)
            have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
            exact hFrame' x (by omega)
              (by have h := hNotSlotData j hj hnd jd' hjd' hndD' 0 DexOff.size (by rw [hDSz']; decide) x (by omega) (by omega) (Or.inl hNeD); rwa [u64_add_0] at h)
              (by have h := hNotSlotData j hj hnd jm' hjm' hndM' 0 MktOff.size (by rw [hMSz']; decide) x (by omega) (by omega) (Or.inl hNeM); rwa [u64_add_0] at h)
              (by have h := hNotSlotData j hj hnd jp' hjp' hndP' 0 PflOff.size (by rw [hPSz']; decide) x (by omega) (by omega) (Or.inl hNeP); rwa [u64_add_0] at h)
              (by have h := hNotSlotData j hj hnd jlp' hjlp' hndLP' 0 PflOff.size (by rw [hLPSz']; decide) x (by omega) (by omega) (Or.inl hNeLP); rwa [u64_add_0] at h)
              (hTokDisjOf j hj hnd x (by omega) (by omega) (Or.inr ⟨hNeV, fun hPos h => by subst h; have hL := hLTSzOf hPos; rw [hOr, hMSz0] at hL; exact absurd hL (by decide)⟩))
        exact ⟨mA', hM', hMO, hMD⟩
  · -- BRANCH B: Foreign DEX (`dex.key ≠ df.dexKey`)
    obtain ⟨dexA, vA, hVpEq, hDAcc, hVAcc, hDOwn, hDSz0, hDMag, hDVp, hVInit, hVOwn, hVDel, hVNat, hFive, hBacked⟩ := hDex0
    obtain ⟨pA, hPAcc, hPOwn, hPSz0, hPMag, hPDex, hPOwner, hPMCtx, hPLegs⟩ := hUsr0
    obtain ⟨mA, hMAcc, hMOwn, hMSz0, hMMag, hMDex, hMSt, hMFb, hMInsPos, hMShPos⟩ := hMkt0
    have hMktNeM : (metas[jm]'hjm).key ≠ mKey := fun hEq => by
      have hOrM : c.acctOrEmpty (metas[jm]'hjm).key = mA := by unfold Chain.acctOrEmpty; rw [hEq, hMAcc]
      have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
      have h16 := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjm hndM MktOff.dex.toNat (by rw [hOrM, hMSz0]; decide)
      rw [hOrM, show UInt64.ofNat MktOff.dex.toNat = MktOff.dex from rfl] at h16
      exact hDexEq (hId.2.2.2.1.symm.trans (hMktDex.symm.trans (h16.trans hMDex)))
    have hPflNeP : (metas[jp]'hjp).key ≠ pKey := fun hEq => by
      have hOrP : c.acctOrEmpty (metas[jp]'hjp).key = pA := by unfold Chain.acctOrEmpty; rw [hEq, hPAcc]
      have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
      have h24 := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjp hndP PflOff.dex.toNat (by rw [hOrP, hPSz0]; decide)
      rw [hOrP, show UInt64.ofNat PflOff.dex.toNat = PflOff.dex from rfl] at h24
      exact hDexEq (hId.2.2.2.1.symm.trans (hPflDex.symm.trans (h24.trans hPDex)))
    obtain ⟨dexA', hD', hDO, hDD⟩ := hPercUnch df.dexKey dexA hDAcc hDOwn fun j hj hkj =>
      have hOr : c.acctOrEmpty (metas[j]'hj).key = dexA := by unfold Chain.acctOrEmpty; rw [hkj, hDAcc]
      ⟨fun h => by subst h; exact hDexEq hkj,
       fun h => by subst h; rw [hOr, hDSz0] at hMSz; exact absurd hMSz (by decide),
       fun h => by subst h; rw [hOr, hDSz0] at hPSz; exact absurd hPSz (by decide),
       fun _ _ _ _ _ _ hLPSz _ h => by subst h; rw [hOr, hDSz0] at hLPSz; exact absurd hLPSz (by decide)⟩
    obtain ⟨mA', hM', hMO, hMD⟩ := hPercUnch mKey mA hMAcc hMOwn fun j hj hkj =>
      have hOr : c.acctOrEmpty (metas[j]'hj).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hMAcc]
      ⟨fun h => by subst h; rw [hOr, hMSz0] at hDSz; exact absurd hDSz (by decide),
       fun h => by subst h; exact hMktNeM hkj,
       fun h => by subst h; rw [hOr, hMSz0] at hPSz; exact absurd hPSz (by decide),
       fun _ _ _ _ _ _ hLPSz _ h => by subst h; rw [hOr, hMSz0] at hLPSz; exact absurd hLPSz (by decide)⟩
    obtain ⟨pA', hP', hPO, hPD⟩ := hPercUnch pKey pA hPAcc hPOwn fun j hj hkj =>
      have hOr : c.acctOrEmpty (metas[j]'hj).key = pA := by unfold Chain.acctOrEmpty; rw [hkj, hPAcc]
      ⟨fun h => by subst h; rw [hOr, hPSz0] at hDSz; exact absurd hDSz (by decide),
       fun h => by subst h; rw [hOr, hPSz0] at hMSz; exact absurd hMSz (by decide),
       fun h => by subst h; exact hPflNeP hkj,
       fun lp _ jlp hjlp hndLP hEq _ hLPD h => by
         subst h; rw [hEq] at hLPD
         have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
         have h24 := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjlp hndLP PflOff.dex.toNat (by rw [hOr, hPSz0]; decide)
         rw [hOr, show UInt64.ofNat PflOff.dex.toNat = PflOff.dex from rfl] at h24
         exact hDexEq (hId.2.2.2.1.symm.trans (hLPD.symm.trans (h24.trans hPDex)))⟩
    have hVaultPost : ∃ vA', (commitTx c metas signers sPost).accts df.vaultTokKey = some vA' ∧
        vA'.isInitSplTokenV1 ∧ vA'.splOwner = vA.splOwner ∧ vA'.splDelegateOpt = vA.splDelegateOpt ∧
        vA'.splIsNative = vA.splIsNative ∧ vA.splAmount.toNat ≤ vA'.splAmount.toNat := by
      apply commitTx_spl_credit_preserves c metas signers ix df.percProgId sPost df.vaultTokKey vA hB hVAcc hVInit
      intro j hj hkj hnd
      have hOr : c.acctOrEmpty (metas[j]'hj).key = vA := by unfold Chain.acctOrEmpty; rw [hkj, hVAcc]
      have hNeD : j ≠ jd := fun h => by subst h; rw [hOr, hVInit.2.1] at hDSz; exact absurd hDSz (by decide)
      have hNeM : j ≠ jm := fun h => by subst h; rw [hOr, hVInit.2.1] at hMSz; exact absurd hMSz (by decide)
      have hNeP : j ≠ jp := fun h => by subst h; rw [hOr, hVInit.2.1] at hPSz; exact absurd hPSz (by decide)
      rcases hNoCpiOrCpi with hNo | ⟨_, _, _, _, hTcb, hCpiFr, hLTCredit⟩
      · have hI := slotInfo c metas signers ix df.percProgId hB hj hnd; rw [hOr, hVInit.2.1] at hI
        have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
        have h64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 64 := by
          rw [u64_add_toNat_noWrap (by rw [hPD]; have : (64 : UInt64).toNat = 64 := rfl; omega), hPD]; rfl
        have hAll253 : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 253 x → sPost.mem x = sPre.mem x := fun x hx => by
          unfold inSpanNat at hx
          exact hNo x (by omega)
            (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD x (by omega) (by rw [hOr, hVInit.2.1]; omega)).1; rw [hDSz] at h'; exact h')
            (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm hNeM hnd hndM x (by omega) (by rw [hOr, hVInit.2.1]; omega)).1
                intro hin; exact h' (by unfold inSpanNat at hin ⊢; rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega))
            (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjp hNeP hnd hndP x (by omega) (by rw [hOr, hVInit.2.1]; omega)).1; rw [hPSz] at h'; exact h')
            fun lp hlp => by
              have ⟨hRLP, ndLP, hLPLen, _⟩ := hLPInfo lp hlp
              obtain ⟨jlp, hjlp, hLPEq, _, hndLPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRLP
              have hndLP := hndLPFn ndLP
              have hLPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjlp hndLP (hLPEq ▸ hLPLen)
              have hNeLP : j ≠ jlp := fun h => by subst h; rw [hOr, hVInit.2.1] at hLPSz; exact absurd hLPSz (by decide)
              rw [hLPEq]; have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjlp hNeLP hnd hndLP x (by omega) (by rw [hOr, hVInit.2.1]; omega)).1; rw [hLPSz] at h'; exact h'
        refine ⟨by unfold UserSecurity.splBalance UserSecurity.SPL_TOKEN_AMOUNT_OFF; rw [readU64_eq_of_memEqRange (s1 := sPost) (s2 := sPre) (by rw [h64]; omega) fun x hx => hAll253 x (by unfold inSpan at hx; unfold inSpanNat; rw [h64] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)]; exact Nat.le_refl _, fun x hx _ => hAll253 x hx⟩
      · have hVpNeV : (metas[jv]'hjv).key ≠ df.vaultTokKey := fun hEq => by
          have hOrV : c.acctOrEmpty (metas[jv]'hjv).key = vA := by unfold Chain.acctOrEmpty; rw [hEq, hVAcc]
          have hVNeD : jv ≠ jd := fun h => by subst h; rw [hOrV, hVInit.2.1] at hDSz; exact absurd hDSz (by decide)
          have hVNeM : jv ≠ jm := fun h => by subst h; rw [hOrV, hVInit.2.1] at hMSz; exact absurd hMSz (by decide)
          have hVNeP : jv ≠ jp := fun h => by subst h; rw [hOrV, hVInit.2.1] at hPSz; exact absurd hPSz (by decide)
          have hVpNeD : accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd := fun h => by
            have h1 := (slotInfo c metas signers ix df.percProgId hB hjv hndV).2.2.2.1
            have h2 := (slotInfo c metas signers ix df.percProgId hB hjd hndD).2.2.2.1
            rw [h, h2] at h1; exact txAccSpecs_nonDup_key_ne c metas signers hjv hjd hVNeD hndV hndD h1.symm
          have hVpNeM : accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm := fun h => by
            have h1 := (slotInfo c metas signers ix df.percProgId hB hjv hndV).2.2.2.1
            have h2 := (slotInfo c metas signers ix df.percProgId hB hjm hndM).2.2.2.1
            rw [h, h2] at h1; exact txAccSpecs_nonDup_key_ne c metas signers hjv hjm hVNeM hndV hndM h1.symm
          have hVpNeP : accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp := fun h => by
            have h1 := (slotInfo c metas signers ix df.percProgId hB hjv hndV).2.2.2.1
            have h2 := (slotInfo c metas signers ix df.percProgId hB hjp hndP).2.2.2.1
            rw [h, h2] at h1; exact txAccSpecs_nonDup_key_ne c metas signers hjv hjp hVNeP hndV hndP h1.symm
          exact foreign_vault_not_pda_src df tcb c metas signers ix hSign hB hInv0.1 hjd hjv hndD hndV hDexEq
            (fun hC hO hD hS => hTcb df.percProgId df.dexKey df.vaultPdaKey vaultBump tcb hC hVpNeD hVpNeM hVpNeP hO hD hS) hEq
        have hNeV : j ≠ jv := fun h => by subst h; exact hVpNeV hkj
        by_cases hEqLT : j = jlt
        · subst hEqLT
          have hNat0 : sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 109) = 0 := by
            have h := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd 109 (by rw [hOr, hVInit.2.1]; decide)
            rw [hOr, show UInt64.ofNat 109 = (109 : UInt64) from rfl] at h; exact h.trans hVNat
          have hLTNeD : accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd := fun h => by
            have h1 := (slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.1
            have h2 := (slotInfo c metas signers ix df.percProgId hB hjd hndD).2.2.2.1
            rw [h, h2] at h1; exact txAccSpecs_nonDup_key_ne c metas signers hj hjd hNeD hnd hndD h1.symm
          have hLTNeM : accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm := fun h => by
            have h1 := (slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.1
            have h2 := (slotInfo c metas signers ix df.percProgId hB hjm hndM).2.2.2.1
            rw [h, h2] at h1; exact txAccSpecs_nonDup_key_ne c metas signers hj hjm hNeM hnd hndM h1.symm
          have hLTNeP : accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp := fun h => by
            have h1 := (slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.1
            have h2 := (slotInfo c metas signers ix df.percProgId hB hjp hndP).2.2.2.1
            rw [h, h2] at h1; exact txAccSpecs_nonDup_key_ne c metas signers hj hjp hNeP hnd hndP h1.symm
          exact hLTCredit hNat0 hLTNeD hLTNeM hLTNeP fun lp hlp hEq => by
            have ⟨_, _, hLPLen, _⟩ := hLPInfo lp hlp
            rw [← hEq] at hLPLen
            have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
            rw [hI.2.2.2.2.2.2.1, hOr, hVInit.2.1] at hLPLen; exact absurd hLPLen (by decide)
        · have hI := slotInfo c metas signers ix df.percProgId hB hj hnd; rw [hOr, hVInit.2.1] at hI
          have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
          have h64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 64 := by
            rw [u64_add_toNat_noWrap (by rw [hPD]; have : (64 : UInt64).toNat = 64 := rfl; omega), hPD]; rfl
          have hAll253 : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 253 x → sPost.mem x = sPre.mem x := fun x hx => by
            unfold inSpanNat at hx
            exact hCpiFr x (by omega)
              (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD x (by omega) (by rw [hOr, hVInit.2.1]; omega)).1; rw [hDSz] at h'; exact h')
              (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm hNeM hnd hndM x (by omega) (by rw [hOr, hVInit.2.1]; omega)).1
                  intro hin; exact h' (by unfold inSpanNat at hin ⊢; rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega))
              (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjp hNeP hnd hndP x (by omega) (by rw [hOr, hVInit.2.1]; omega)).1; rw [hPSz] at h'; exact h')
              (fun lp hlp => by
                have ⟨hRLP, ndLP, hLPLen, _⟩ := hLPInfo lp hlp
                obtain ⟨jlp, hjlp, hLPEq, _, hndLPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRLP
                have hndLP := hndLPFn ndLP
                have hLPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjlp hndLP (hLPEq ▸ hLPLen)
                have hNeLP : j ≠ jlp := fun h => by subst h; rw [hOr, hVInit.2.1] at hLPSz; exact absurd hLPSz (by decide)
                rw [hLPEq]; have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjlp hNeLP hnd hndLP x (by omega) (by rw [hOr, hVInit.2.1]; omega)).1; rw [hLPSz] at h'; exact h')
              (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv hNeV hnd hndV x (by omega) (by rw [hOr, hVInit.2.1]; omega)).2.2.1
              (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjlt hEqLT hnd hndLT x (by omega) (by rw [hOr, hVInit.2.1]; omega)).2.2.1
          refine ⟨by unfold UserSecurity.splBalance UserSecurity.SPL_TOKEN_AMOUNT_OFF; rw [readU64_eq_of_memEqRange (s1 := sPost) (s2 := sPre) (by rw [h64]; omega) fun x hx => hAll253 x (by unfold inSpan at hx; unfold inSpanNat; rw [h64] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)]; exact Nat.le_refl _, fun x hx _ => hAll253 x hx⟩
    obtain ⟨vA', hV', hVInit', hVOwn', hVDel', hVNat', hVAmtLe⟩ := hVaultPost
    exact ⟨⟨⟨dexA', vA', hVpEq, hD', hV', hDO.trans hDOwn, by rw [hDD]; exact hDSz0, by rw [hDD]; exact hDMag,
        by rw [hDD]; exact hDVp, hVInit', hVOwn'.trans hVOwn, hVDel'.trans hVDel, hVNat'.trans hVNat,
        by rw [hDD]; exact hFive, by rw [hDD]; exact Nat.le_trans hBacked hVAmtLe⟩,
      ⟨pA', hP', hPO.trans hPOwn, by rw [hPD]; exact hPSz0, by rw [hPD]; exact hPMag,
       by rw [hPD]; exact hPDex, by rw [hPD]; exact hPOwner, by rw [hPD]; exact hPMCtx,
       fun idx hlt => by rw [hPD]; exact hPLegs idx hlt⟩,
      ⟨mA', hM', hMO.trans hMOwn, by rw [hMD]; exact hMSz0, by rw [hMD]; exact hMMag,
       by rw [hMD]; exact hMDex, by rw [hMD]; exact hMSt, by rw [hMD]; exact hMFb,
       by rw [hMD]; exact hMInsPos, by rw [hMD]; exact hMShPos⟩,
      hRecPost, hRewOut⟩,
      by unfold chainPflCapital Chain.acctOrEmpty; rw [hP', hPAcc, hPD]; exact Nat.le_refl _,
      by unfold chainMktInsurance chainMktTotalInsShares Chain.acctOrEmpty; rw [hM', hMAcc, hMD]; exact Nat.le_refl _,
      hRecShEq⟩

end Percolator.Verify.ChainTargetOp12
