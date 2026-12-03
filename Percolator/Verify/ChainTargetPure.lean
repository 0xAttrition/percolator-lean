/-
  Percolator.Verify.ChainTargetPure
  **Discharged `ChainStep.targetTx` Preservation — All 17 Non-SPL-CPI Opcodes**:

  Proves `ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost)` directly on
  `serializeTx c metas signers ix df.percProgId` for EVERY non-SPL-CPI opcode of compiled
  `Percolator.Program.dispatch`:
    - Unconditional rejects: Op 1, Op 3, Op 23 (`op23_defaultCpi_fails`), Op ≥ 24
    - Init/Create: Op 0 (`op0_defaultCpi_frame`), Op 2 (`op2_defaultCpi_frame`), Op 5 (`InitPortfolio`)
    - Market-only: Op 4 (`UpdateOracle`), Op 14 (`StartWindDown`), Op 16 (`ResolveMarket`), Op 18 (`TombstoneMarket`)
    - KernelRel1/2: Op 10 (`RefreshLeg`), Op 11 (`Trade`), Op 13 (`ClearDeadLeg`), Op 15 (`ForceClosePair`), Op 17 (`ClaimResolved`)
    - Close & MatcherCfg: Op 19 (`CloseAccount`), Op 22 (`SetPortfolioMatcher`)

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.ChainCommit
import Percolator.Verify.T3NonSigner

namespace Percolator.Verify.ChainTargetPure

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input
open LeanSVM.Verify
open Percolator
open Percolator.Verify
open Percolator.Verify.ChainCpi
open Percolator.Verify.ChainDispatch
open Percolator.Verify.ChainOpFrames
open Percolator.Verify.ChainOpSplSwaps
open Percolator.Verify.ChainCommit

/-! ===========================================================================
    SECTION 1: SHARED REUSABLE HELPERS (CONVERT `UserSecurity.Pubkey`, ACTIVE LEG,
               KERNELREL1 / KERNELREL2 COMMIT BRIDGES)
    =========================================================================== -/

private theorem userReadPubkey_eq_verify (s : SvmState) (p : Ptr) :
    (⟨(UserSecurity.readPubkey s p).w0, (UserSecurity.readPubkey s p).w1,
      (UserSecurity.readPubkey s p).w2, (UserSecurity.readPubkey s p).w3⟩ : Pubkey) =
    LeanSVM.Verify.readPubkey s p := rfl

/-- Convenience: convert `UserSecurity.readPubkey s p1 = UserSecurity.readPubkey s p2` to `LeanSVM.Verify.readPubkey`. -/
theorem readPubkey_eq_of_user {s1 s2 : SvmState} {p1 p2 : Ptr}
    (h : UserSecurity.readPubkey s1 p1 = UserSecurity.readPubkey s2 p2) :
    LeanSVM.Verify.readPubkey s1 p1 = LeanSVM.Verify.readPubkey s2 p2 :=
  congrArg (fun k => (⟨k.w0, k.w1, k.w2, k.w3⟩ : Pubkey)) h

theorem readPubkey_ne_of_user {s1 s2 : SvmState} {p1 p2 : Ptr}
    (h : UserSecurity.readPubkey s1 p1 ≠ UserSecurity.readPubkey s2 p2) :
    LeanSVM.Verify.readPubkey s1 p1 ≠ LeanSVM.Verify.readPubkey s2 p2 := fun heq => by
  apply h
  have h0 : (LeanSVM.Verify.readPubkey s1 p1).w0 = (LeanSVM.Verify.readPubkey s2 p2).w0 := congrArg Pubkey.w0 heq
  have h1 : (LeanSVM.Verify.readPubkey s1 p1).w1 = (LeanSVM.Verify.readPubkey s2 p2).w1 := congrArg Pubkey.w1 heq
  have h2 : (LeanSVM.Verify.readPubkey s1 p1).w2 = (LeanSVM.Verify.readPubkey s2 p2).w2 := congrArg Pubkey.w2 heq
  have h3 : (LeanSVM.Verify.readPubkey s1 p1).w3 = (LeanSVM.Verify.readPubkey s2 p2).w3 := congrArg Pubkey.w3 heq
  unfold UserSecurity.readPubkey; unfold LeanSVM.Verify.readPubkey at h0 h1 h2 h3
  dsimp only at h0 h1 h2 h3; rw [h0, h1, h2, h3]

private theorem bind_ok_elim {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {b : β} {s s' : SvmState}
    (h : (m >>= f) s = .ok b s') : ∃ a s1, m s = .ok a s1 ∧ f a s1 = .ok b s' := by
  simp only [Bind.bind, SolanaM.bind] at h
  cases hm : m s with
  | err e => rw [hm] at h; cases h
  | ok a s1 => rw [hm] at h; exact ⟨a, s1, rfl, h⟩

private theorem slotInfo
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix)
    {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ∧
    (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + 10240 < 2 ^ 64 ∧
    (serializeTx c metas signers ix progId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = ABI.nonDupMarker ∧
    LeanSVM.Verify.readPubkey (serializeTx c metas signers ix progId) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = (metas[j]'hj).key ∧
    LeanSVM.Verify.readPubkey (serializeTx c metas signers ix progId) (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = (c.acctOrEmpty (metas[j]'hj).key).owner ∧
    (serializeTx c metas signers ix progId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset) = (c.acctOrEmpty (metas[j]'hj).key).lamports ∧
    (serializeTx c metas signers ix progId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size ∧
    ((serializeTx c metas signers ix progId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accIsSignerOffset) ≠ 0 ↔ (metas[j]'hj).key ∈ signers) ∧
    (∀ i : Nat, i < (c.acctOrEmpty (metas[j]'hj).key).data.size →
      (serializeTx c metas signers ix progId).mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i) =
        byteArrayRead (c.acctOrEmpty (metas[j]'hj).key).data i) :=
  serializeTx_slot_info c metas signers ix progId hB hj hnd

private theorem parseIxOnly_progId_eq
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {n : UInt64} {acc0 : AccountView} {ixS : LeanSVM.ByteSlice} {progPtr : Ptr}
    (h0 : Input.parseIxOnly ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok (n, acc0, ixS, progPtr) (serializeTx c metas signers ix progId)) :
    LeanSVM.Verify.readPubkey (serializeTx c metas signers ix progId) progPtr = progId := by
  have hv := serializeTx_valid_input c metas signers ix progId hB.1 hB.2.1 hB.2.2
  have hP := ChainDispatch.ValidSerializedInput.parseIxOnly_valid hv
  have hEq := hP.symm.trans h0
  injection hEq with hTup
  have hPid : progPtr = afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size := (congrArg (fun t => t.2.2.2) hTup).symm
  rw [hPid]; exact serializeTx_progId_eq c metas signers ix progId hB

/-- Any non-dup slot `j` in `metas` with `(metas[j]).key = pKey` cannot have an active leg in `sPre`
    when `ChainIdleUserOk df u pKey c` holds! -/
theorem idle_pfl_no_active_leg
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hB : AgaveTxBounds c metas signers ix) {u pKey : Pubkey}
    (hUsr : ChainIdleUserOk df u pKey c)
    {j : Nat} (hj : j < metas.length) (hEq : (metas[j]'hj).key = pKey)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (sl : UInt64) (hSlLt : sl.toNat < MAX_LEGS.toNat) :
    (serializeTx c metas signers ix df.percProgId).readU8
      (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) sl + LegOff.active) = 0 := by
  obtain ⟨pA, hPEq, _, hPSz, _, _, _, _, hPLegs⟩ := hUsr
  have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
  have hOr : c.acctOrEmpty (metas[j]'hj).key = pA := by unfold Chain.acctOrEmpty; rw [hEq, hPEq]
  have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by rw [hOr, hPSz] at hI; omega)
  have hMax8 : MAX_LEGS.toNat = 8 := rfl
  have hHdr : PflOff.headerSize.toNat = 144 := rfl
  have hStr : PflOff.legStride.toNat = 104 := rfl
  have hAct0 : LegOff.active.toNat = 0 := rfl
  have hSl8 : sl.toNat < 8 := hMax8 ▸ hSlLt
  have hOffNat : PflOff.headerSize.toNat + sl.toNat * PflOff.legStride.toNat + LegOff.active.toNat < pA.data.size := by
    rw [hPSz, hHdr, hStr, hAct0]; have : PflOff.size.toNat = 976 := rfl; omega
  have hPtrEq : Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) sl + LegOff.active =
      AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) +
      UInt64.ofNat (PflOff.headerSize.toNat + sl.toNat * PflOff.legStride.toNat + LegOff.active.toNat) := by
    unfold Program.legPtrAt
    apply UInt64.toNat_inj.mp
    have hMul : (sl * PflOff.legStride).toNat = sl.toNat * PflOff.legStride.toNat := by
      rw [UInt64.toNat_mul, hStr, Nat.mod_eq_of_lt (by omega)]
    rw [hOr, hPSz] at hI
    have h976 : PflOff.size.toNat = 976 := rfl
    have hA1 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + PflOff.headerSize).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 144 := by
      rw [u64_add_toNat_noWrap (by rw [hPD, hHdr]; omega), hPD, hHdr]
    have hA2 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + PflOff.headerSize + sl * PflOff.legStride).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 144 + sl.toNat * 104 := by
      rw [u64_add_toNat_noWrap (by rw [hA1, hMul, hStr]; omega), hA1, hMul, hStr]
    have hA3 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + PflOff.headerSize + sl * PflOff.legStride + LegOff.active).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 144 + sl.toNat * 104 := by
      rw [u64_add_toNat_noWrap (by rw [hA2, hAct0]; omega), hA2, hAct0]; omega
    rw [hA3, u64_add_ofNat_toNat_noWrap (by rw [hPD, hHdr, hStr, hAct0]; omega), hPD, hHdr, hStr, hAct0]
    omega
  have hByte := hI.2.2.2.2.2.2.2.2 (PflOff.headerSize.toNat + sl.toNat * PflOff.legStride.toNat + LegOff.active.toNat) (by rw [hOr]; exact hOffNat)
  rw [hOr] at hByte
  unfold SvmState.readU8
  rw [hPtrEq, hByte]
  exact hPLegs sl.toNat hSlLt

private theorem vl1_of_eq
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix)
    {jd jm jp : Nat} (hjd : jd < metas.length) (hjm : jm < metas.length) (hjp : jp < metas.length)
    (hndD : ((txAccSpecs c metas signers)[jd]'(by rw [txAccSpecs_length]; exact hjd)).isDup = false)
    (hndM : ((txAccSpecs c metas signers)[jm]'(by rw [txAccSpecs_length]; exact hjm)).isDup = false)
    (hndP : ((txAccSpecs c metas signers)[jp]'(by rw [txAccSpecs_length]; exact hjp)).isDup = false)
    (hDSz : (c.acctOrEmpty (metas[jd]'hjd).key).data.size = DexOff.size.toNat)
    (hMSz : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat)
    (hPSz : (c.acctOrEmpty (metas[jp]'hjp).key).data.size = PflOff.size.toNat) :
    UserSecurity.ValidLayout1
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) :=
  validLayout1_of_slots c metas signers ix progId hB hjd hjm hjp hndD hndM hndP
    (fun h => by subst h; rw [hDSz] at hMSz; exact absurd hMSz (by decide))
    (fun h => by subst h; rw [hDSz] at hPSz; exact absurd hPSz (by decide))
    (fun h => by subst h; rw [hMSz] at hPSz; exact absurd hPSz (by decide))
    (Nat.le_of_eq hDSz.symm) (Nat.le_of_eq hMSz.symm) (Nat.le_of_eq hPSz.symm)

private theorem vl2_of_eq
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix)
    {jd jm jp1 jp2 : Nat} (hjd : jd < metas.length) (hjm : jm < metas.length)
    (hjp1 : jp1 < metas.length) (hjp2 : jp2 < metas.length)
    (hndD : ((txAccSpecs c metas signers)[jd]'(by rw [txAccSpecs_length]; exact hjd)).isDup = false)
    (hndM : ((txAccSpecs c metas signers)[jm]'(by rw [txAccSpecs_length]; exact hjm)).isDup = false)
    (hndP1 : ((txAccSpecs c metas signers)[jp1]'(by rw [txAccSpecs_length]; exact hjp1)).isDup = false)
    (hndP2 : ((txAccSpecs c metas signers)[jp2]'(by rw [txAccSpecs_length]; exact hjp2)).isDup = false)
    (hDSz : (c.acctOrEmpty (metas[jd]'hjd).key).data.size = DexOff.size.toNat)
    (hMSz : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat)
    (hP1Sz : (c.acctOrEmpty (metas[jp1]'hjp1).key).data.size = PflOff.size.toNat)
    (hP2Sz : (c.acctOrEmpty (metas[jp2]'hjp2).key).data.size = PflOff.size.toNat)
    (hP12 : jp1 ≠ jp2) :
    UserSecurity.ValidLayout2
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp2)) :=
  validLayout2_of_slots c metas signers ix progId hB hjd hjm hjp1 hjp2 hndD hndM hndP1 hndP2
    (fun h => by subst h; rw [hDSz] at hMSz; exact absurd hMSz (by decide))
    (fun h => by subst h; rw [hDSz] at hP1Sz; exact absurd hP1Sz (by decide))
    (fun h => by subst h; rw [hDSz] at hP2Sz; exact absurd hP2Sz (by decide))
    (fun h => by subst h; rw [hMSz] at hP1Sz; exact absurd hP1Sz (by decide))
    (fun h => by subst h; rw [hMSz] at hP2Sz; exact absurd hP2Sz (by decide))
    hP12 (Nat.le_of_eq hDSz.symm) (Nat.le_of_eq hMSz.symm) (Nat.le_of_eq hP1Sz.symm) (Nat.le_of_eq hP2Sz.symm)

/-- Op 17 (`handleClaimResolved`) requires an active leg on `pfl` (same 8-line proof as Op 10/13). -/
private theorem op17_requires_active_leg {input : Ptr} {s s' : SvmState}
    (h : Program.handleClaimResolved input s = .ok () s') :
    ∃ (dex mkt pfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (sl : UInt64),
      Input.parseStrict3 input PErr.aliasedAccounts s = .ok (dex, mkt, pfl, ix, progId) s ∧
      sl.toNat < MAX_LEGS.toNat ∧
      s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) sl + LegOff.active) ≠ 0 := by
  unfold Program.handleClaimResolved at h
  obtain ⟨⟨dex, mkt, pfl, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim h; have hs0 := UserSecurity.parseStrict3_ok_pure h0; subst s0
  obtain ⟨_, a, ha, k0⟩ := bind_ok_elim k0; rw [UserSecurity.requireWritable_ok_pure ha] at k0
  obtain ⟨_, a, ha, k0⟩ := bind_ok_elim k0; rw [UserSecurity.requireWritable_ok_pure ha] at k0
  obtain ⟨_, a, ha, k0⟩ := bind_ok_elim k0; rw [UserSecurity.requireWritable_ok_pure ha] at k0
  obtain ⟨_, a, ha, k0⟩ := bind_ok_elim k0; have ⟨hs, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure ha; subst a
  obtain ⟨_, a, ha, k0⟩ := bind_ok_elim k0; have ⟨hs, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure ha; subst a
  obtain ⟨_, a, ha, k0⟩ := bind_ok_elim k0; have ⟨hs, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure ha; subst a
  obtain ⟨_, a, ha, k0⟩ := bind_ok_elim k0; have ⟨hs, _⟩ := UserSecurity.requireKeyEq_ok_pure ha; subst a
  obtain ⟨_, a, ha, k0⟩ := bind_ok_elim k0; have ⟨hs, _⟩ := UserSecurity.requireKeyEq_ok_pure ha; subst a
  obtain ⟨_, a, ha, k0⟩ := bind_ok_elim k0; have ⟨_, hs⟩ := UserSecurity.loadU8_ok_pure ha; subst a
  obtain ⟨_, a, ha, k0⟩ := bind_ok_elim k0; have ⟨_, hs⟩ := UserSecurity.require_ok_elim ha; subst a
  obtain ⟨mid, a, ha, k0⟩ := bind_ok_elim k0; have ⟨_, hs⟩ := UserSecurity.loadU64_ok_pure ha; subst a
  obtain ⟨sl, a, hFL, k0⟩ := bind_ok_elim k0
  have hsFL := UserSecurity.findLegLoop_ok_pure _ _ _ hFL; subst a
  obtain ⟨_, a, hReq, _⟩ := bind_ok_elim k0; have ⟨hLtB, _⟩ := UserSecurity.require_ok_elim hReq
  have hSlLt : sl.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLtB)
  have hLoop : ∀ (k : Nat) (idx : UInt64), k + idx.toNat = MAX_LEGS.toNat →
      Program.findLegLoop (AccountView.dataPtr pfl) mid idx s = .ok sl s →
      s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) sl + LegOff.active) ≠ 0 := by
    intro k
    induction k with
    | zero =>
      intro idx hsum hL
      unfold Program.findLegLoop at hL
      have hGe : idx ≥ MAX_LEGS := UInt64.le_iff_toNat_le.mpr (by omega)
      simp only [hGe, ↓reduceDIte] at hL; cases hL; omega
    | succ k' ih =>
      intro idx hsum hL
      unfold Program.findLegLoop at hL
      have hNotGe : ¬ (idx ≥ MAX_LEGS) := fun hge => by
        have := UInt64.le_iff_toNat_le.mp hge; omega
      simp only [hNotGe, ↓reduceDIte] at hL
      obtain ⟨act, s1, hAct, k1⟩ := bind_ok_elim hL; have ⟨hact, hs1⟩ := UserSecurity.loadU8_ok_pure hAct; subst s1
      by_cases ha0 : (act != 0) = true
      · simp only [ha0, ↓reduceIte] at k1
        obtain ⟨mid', s2, hMid, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := UserSecurity.loadU64_ok_pure hMid; subst s2
        by_cases hm : (mid' == mid) = true
        · simp only [hm, ↓reduceIte] at k2; cases k2; rw [← hact]; exact bne_iff_ne.mp ha0
        · simp only [hm, Bool.false_eq_true, ↓reduceIte] at k2
          exact ih (idx + 1) (by rw [u64_add_toNat_noWrap (by have : MAX_LEGS.toNat = 8 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega)]; have : (1 : UInt64).toNat = 1 := rfl; omega) k2
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at k1
        exact ih (idx + 1) (by rw [u64_add_toNat_noWrap (by have : MAX_LEGS.toNat = 8 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega)]; have : (1 : UInt64).toNat = 1 := rfl; omega) k1
  exact ⟨dex, mkt, pfl, ix, progId, sl, h0, hSlLt, hLoop MAX_LEGS.toNat 0 (by decide) hFL⟩

/-- **MASTER `KernelRel1` COMMIT BRIDGE** (handles Ops 10, 13, 17 in ~10 lines each!). -/
theorem chainStepOk_of_kernelRel1
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    {jd jm jp : Nat} (hjd : jd < metas.length) (hjm : jm < metas.length) (hjp : jp < metas.length)
    (hndD : ((txAccSpecs c metas signers)[jd]'(by rw [txAccSpecs_length]; exact hjd)).isDup = false)
    (hndM : ((txAccSpecs c metas signers)[jm]'(by rw [txAccSpecs_length]; exact hjm)).isDup = false)
    (hndP : ((txAccSpecs c metas signers)[jp]'(by rw [txAccSpecs_length]; exact hjp)).isDup = false)
    (hDSz : (c.acctOrEmpty (metas[jd]'hjd).key).data.size = DexOff.size.toNat)
    (hMSz : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat)
    (hPSz : (c.acctOrEmpty (metas[jp]'hjp).key).data.size = PflOff.size.toNat)
    (hPflNe : (metas[jp]'hjp).key ≠ pKey)
    (hRel : UserSecurity.KernelRel1
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp))
      (serializeTx c metas signers ix df.percProgId) sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hDM : jd ≠ jm := fun h => by subst h; rw [hDSz] at hMSz; exact absurd hMSz (by decide)
  have hDP : jd ≠ jp := fun h => by subst h; rw [hDSz] at hPSz; exact absurd hPSz (by decide)
  have hMP : jm ≠ jp := fun h => by subst h; rw [hMSz] at hPSz; exact absurd hPSz (by decide)
  have hDSzU : UInt64.ofNat (c.acctOrEmpty (metas[jd]'hjd).key).data.size = DexOff.size := by rw [hDSz]; rfl
  have hMSzU : UInt64.ofNat (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size := by rw [hMSz]; rfl
  have hPSzU : UInt64.ofNat (c.acctOrEmpty (metas[jp]'hjp).key).data.size = PflOff.size := by rw [hPSz]; rfl
  have hHdrUnch : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) := fun j hj hnd => by
    have hNB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1
    have hNotSlot : ∀ (j' : Nat) (hj' : j' < metas.length) (hnd' : ((txAccSpecs c metas signers)[j']'(by rw [txAccSpecs_length]; exact hj')).isDup = false)
        (x : UInt64), (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) →
        ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j'))
            (UInt64.ofNat (c.acctOrEmpty (metas[j']'hj').key).data.size) x := fun j' hj' hnd' x hx => by
      by_cases heq : j = j'
      · subst heq; exact (hNB x hx).2.2.2.2.1
      · have hB1 := hNB x hx
        exact (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hj' heq hnd hnd' x (by omega) (by omega)).2.1
    refine ⟨fun x hx => hRel.memOutside x (by have := (hNB x (Or.inl hx)).1; exact this)
        (by rw [← hDSzU]; exact hNotSlot jd hjd hndD x (Or.inl hx))
        (by rw [← hMSzU]; exact hNotSlot jm hjm hndM x (Or.inl hx))
        (by rw [← hPSzU]; exact hNotSlot jp hjp hndP x (Or.inl hx)),
      fun x hx => hRel.memOutside x (by have := (hNB x (Or.inr hx)).1; exact this)
        (by rw [← hDSzU]; exact hNotSlot jd hjd hndD x (Or.inr hx))
        (by rw [← hMSzU]; exact hNotSlot jm hjm hndM x (Or.inr hx))
        (by rw [← hPSzU]; exact hNotSlot jp hjp hndP x (Or.inr hx))⟩
  have hUnchOfNe : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ jd → j ≠ jm → j ≠ jp →
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        sPost.mem x = sPre.mem x) := fun j hj hnd h1 h2 h3 => by
    have ⟨hO, hL⟩ := hHdrUnch j hj hnd
    have hDB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2
    refine ⟨hO, hL, fun x hx => ?_⟩
    have hb := hDB x hx
    exact hRel.memOutside x hb.1
      (by rw [← hDSzU]; exact (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd h1 hnd hndD x (by omega) (by omega)).2.1)
      (by rw [← hMSzU]; exact (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm h2 hnd hndM x (by omega) (by omega)).2.1)
      (by rw [← hPSzU]; exact (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjp h3 hnd hndP x (by omega) (by omega)).2.1)
  obtain ⟨hDex0, hUsr0, hMkt0, hRec0, hRew0⟩ := hInv
  have hVault' : ∀ vA, c.accts df.vaultTokKey = some vA →
      ∃ vA', (commitTx c metas signers sPost).accts df.vaultTokKey = some vA' ∧
        vA'.isInitSplTokenV1 ∧ vA'.splOwner = vA.splOwner ∧
        vA'.splDelegateOpt = vA.splDelegateOpt ∧ vA'.splIsNative = vA.splIsNative ∧
        vA.splAmount.toNat ≤ vA'.splAmount.toNat := fun vA hVEq => by
    obtain ⟨_, vA0, _, _, hVEq0, _, _, _, _, hVI0, _, _, _, _, _⟩ := hDex0
    rw [hVEq0] at hVEq; cases hVEq
    obtain ⟨vA', hV', hVO, hVD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost df.vaultTokKey vA hB hVEq0
      fun j hj hkj hnd => by
        have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = 165 := by unfold Chain.acctOrEmpty; rw [hkj, hVEq0]; exact hVI0.2.1
        have h1 : j ≠ jd := fun h => by subst h; rw [hDSz] at hSzJ; exact absurd hSzJ (by decide)
        have h2 : j ≠ jm := fun h => by subst h; rw [hMSz] at hSzJ; exact absurd hSzJ (by decide)
        have h3 : j ≠ jp := fun h => by subst h; rw [hPSz] at hSzJ; exact absurd hSzJ (by decide)
        have ⟨a1, a2, a3⟩ := hUnchOfNe j hj hnd h1 h2 h3
        refine ⟨a1, a2, fun x hx => a3 x (by unfold Chain.acctOrEmpty; rw [hkj, hVEq0]; exact hx)⟩
    exact ⟨vA', hV', ⟨hVO.trans hVI0.1, by rw [hVD]; exact hVI0.2.1, by unfold ChainAcct.splState; rw [hVD]; exact hVI0.2.2⟩,
      by unfold ChainAcct.splOwner; rw [hVD], by unfold ChainAcct.splDelegateOpt; rw [hVD],
      by unfold ChainAcct.splIsNative; rw [hVD], by unfold ChainAcct.splAmount; rw [hVD]; exact Nat.le_refl _⟩
  have hDex' : ChainDexConserved df (commitTx c metas signers sPost) :=
    commitTx_dex_conserved_of_fiveSum_eq df c metas signers ix sPost hB hDex0 hVault' fun j hj hkj hnd _ => by
      obtain ⟨dA, _, _, hDEq, _, _, hDSz0, _, _, _, _, _, _, _, _⟩ := hDex0
      have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = DexOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hkj, hDEq]; exact hDSz0
      by_cases hEqD : j = jd
      · subst hEqD
        have ⟨hO, hL⟩ := hHdrUnch j hj hnd
        exact ⟨hO, hL, hRel.dexMeta, hRel.fiveEq⟩
      · have h2 : j ≠ jm := fun h => by subst h; rw [hMSz] at hSzJ; exact absurd hSzJ (by decide)
        have h3 : j ≠ jp := fun h => by subst h; rw [hPSz] at hSzJ; exact absurd hSzJ (by decide)
        have ⟨hO, hL, hD⟩ := hUnchOfNe j hj hnd hEqD h2 h3
        have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
        have h208 : DexOff.size.toNat = 208 := rfl
        rw [hSzJ] at hI
        have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
        have hU32Eq : ∀ (off : UInt64), off.toNat + 4 ≤ DexOff.size.toNat →
            sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) =
            sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) := fun off hf => by
          have ho : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + off.toNat := by
            rw [u64_add_toNat_noWrap (by rw [hPD]; omega), hPD]
          exact readU32_eq_of_mem_agree (by rw [ho]; omega) (by rw [ho]; omega) fun x _ hx =>
            hD x (by unfold inSpanNat at hx ⊢; rw [ho] at hx; rw [hSzJ]; omega)
        have hU64Eq : ∀ (off : UInt64), off.toNat + 8 ≤ DexOff.size.toNat →
            sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) =
            sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) := fun off hf => by
          have ho : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + off.toNat := by
            rw [u64_add_toNat_noWrap (by rw [hPD]; omega), hPD]
          exact readU64_eq_of_memEqRange (by rw [ho]; omega) fun x hx =>
            hD x (by unfold inSpan at hx; unfold inSpanNat; rw [ho] at hx; rw [hSzJ]; have : (8 : UInt64).toNat = 8 := rfl; omega)
        have hPkEq : ∀ (off : UInt64), off.toNat + 32 ≤ DexOff.size.toNat →
            UserSecurity.readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) =
            UserSecurity.readPubkey sPre (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) := fun off hf => by
          unfold UserSecurity.readPubkey
          rw [hU64Eq off (by omega), u64_add_assoc, hU64Eq (off + 8) (by rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega),
              u64_add_assoc, hU64Eq (off + 16) (by rw [u64_add_toNat_noWrap (by have : (16 : UInt64).toNat = 16 := rfl; omega)]; have : (16 : UInt64).toNat = 16 := rfl; omega),
              u64_add_assoc, hU64Eq (off + 24) (by rw [u64_add_toNat_noWrap (by have : (24 : UInt64).toNat = 24 := rfl; omega)]; have : (24 : UInt64).toNat = 24 := rfl; omega)]
        refine ⟨hO, hL, ⟨hU32Eq DexOff.magic (by decide), hPkEq DexOff.quoteMint (by decide),
          hPkEq DexOff.vaultPda (by decide), hPkEq DexOff.feeVault (by decide), hU64Eq DexOff.vaultBalance (by decide)⟩, ?_⟩
        unfold UserSecurity.dexFiveSum
        rw [hU64Eq DexOff.totalCapital (by decide), hU64Eq DexOff.totalInsurance (by decide),
            hU64Eq DexOff.totalResidual (by decide), hU64Eq DexOff.totalSurplus (by decide), hU64Eq DexOff.totalRewards (by decide)]
  have ⟨hUsr', hCapLe⟩ : ChainIdleUserOk df u pKey (commitTx c metas signers sPost) ∧
      chainPflCapital c pKey ≤ chainPflCapital (commitTx c metas signers sPost) pKey := by
    obtain ⟨pA, hPEq, hPOwn, hPSz0, hPMag, hPDex, hPOwner, hPMc, hPLegs⟩ := hUsr0
    obtain ⟨pA', hP', hPO, hPD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost pKey pA hB hPEq
      fun j hj hkj hnd => by
        have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hkj, hPEq]; exact hPSz0
        have h1 : j ≠ jd := fun h => by subst h; rw [hDSz] at hSzJ; exact absurd hSzJ (by decide)
        have h2 : j ≠ jm := fun h => by subst h; rw [hMSz] at hSzJ; exact absurd hSzJ (by decide)
        have h3 : j ≠ jp := fun h => by subst h; exact hPflNe hkj
        have ⟨a1, a2, a3⟩ := hUnchOfNe j hj hnd h1 h2 h3
        exact ⟨a1, a2, fun x hx => a3 x (by unfold Chain.acctOrEmpty; rw [hkj, hPEq]; exact hx)⟩
    have hCapEq : chainPflCapital (commitTx c metas signers sPost) pKey = chainPflCapital c pKey := by
      unfold chainPflCapital Chain.acctOrEmpty; rw [hP', hPEq, hPD]
    exact ⟨⟨pA', hP', hPO.trans hPOwn, by rw [hPD]; exact hPSz0, by rw [hPD]; exact hPMag,
      by rw [hPD]; exact hPDex, by rw [hPD]; exact hPOwner, by rw [hPD]; exact hPMc, by rw [hPD]; exact hPLegs⟩,
      by rw [hCapEq]; exact Nat.le_refl _⟩
  have ⟨hMkt', hNav⟩ := commitTx_mkt_ins_of_pres df c metas signers ix sPost mKey hB hMkt0 fun j hj hkj hnd _ => by
    obtain ⟨mA, hMEq, _, hMSz0, hMMag, hMDex, hMSt, _, _, _⟩ := hMkt0
    have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = MktOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hkj, hMEq]; exact hMSz0
    have hOr : c.acctOrEmpty (metas[j]'hj).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hMEq]
    have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
    have hPreMag : sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.magic) = MAGIC_MARKET := by
      have h := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd MktOff.magic.toNat (by rw [hOr, hMSz0]; decide)
      rw [hOr] at h; simpa [UInt64.ofNat_toNat] using h.trans hMMag
    have hPreDex : LeanSVM.Verify.readPubkey sPre (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.dex) = df.dexKey := by
      have h := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hj hnd MktOff.dex.toNat (by rw [hOr, hMSz0]; decide)
      rw [hOr] at h; simpa [UInt64.ofNat_toNat] using h.trans hMDex
    have hPreSt : sPre.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.status) ≠ STATUS_TOMBSTONED := by
      have h := hI.2.2.2.2.2.2.2.2 MktOff.status.toNat (by rw [hOr, hMSz0]; decide)
      rw [hOr, show UInt64.ofNat MktOff.status.toNat = MktOff.status from rfl] at h; rw [h]; exact hMSt
    by_cases hEqM : j = jm
    · subst hEqM
      have ⟨hO, hL⟩ := hHdrUnch j hj hnd
      refine ⟨hO, hL, hRel.mktMeta.1.trans hPreMag,
        (readPubkey_eq_of_user hRel.mktMeta.2.2.1).trans hPreDex,
        by rw [show sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.status) =
          sPre.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.status) from hRel.mktMeta.2.1]; exact hPreSt,
        hRel.mktInsPres⟩
    · have h1 : j ≠ jd := fun h => by subst h; rw [hDSz] at hSzJ; exact absurd hSzJ (by decide)
      have h3 : j ≠ jp := fun h => by subst h; rw [hPSz] at hSzJ; exact absurd hSzJ (by decide)
      have ⟨hO, hL, hD⟩ := hUnchOfNe j hj hnd h1 hEqM h3
      have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
      have h416a : MktOff.size.toNat = 416 := rfl
      have hU64Eq : ∀ (off : UInt64), off.toNat + 8 ≤ MktOff.size.toNat →
          sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) =
          sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) := fun off hf => by
        have ho : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + off.toNat := by
          rw [u64_add_toNat_noWrap (by rw [hPD]; omega), hPD]
        exact readU64_eq_of_memEqRange (by rw [ho]; omega) fun x hx =>
          hD x (by unfold inSpan at hx; unfold inSpanNat; rw [ho] at hx; rw [hSzJ]; have : (8 : UInt64).toNat = 8 := rfl; omega)
      have h416 : MktOff.size.toNat = 416 := rfl
      have hMag0 : MktOff.magic.toNat = 0 := rfl
      have hDex16 : MktOff.dex.toNat = 16 := rfl
      rw [hSzJ] at hI
      have hU32Mag : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.magic) = MAGIC_MARKET := by
        rw [readU32_eq_of_mem_agree (by rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.magic.toNat = 0 := rfl; omega), hPD]; omega)
            (by rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.magic.toNat = 0 := rfl; omega), hPD]; omega)
            fun x _ hx => hD x (by unfold inSpanNat at hx ⊢; rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.magic.toNat = 0 := rfl; omega), hPD] at hx; rw [hSzJ]; omega)]
        exact hPreMag
      have hPkDex : LeanSVM.Verify.readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.dex) = df.dexKey := by
        have ho : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.dex).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + MktOff.dex.toNat := by
          rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.dex.toNat = 16 := rfl; omega), hPD]
        rw [readPubkey_eq_of_mem_agree (by rw [ho]; omega) (by rw [ho]; omega) fun x _ hx =>
          hD x (by unfold inSpanNat at hx ⊢; rw [ho] at hx; rw [hSzJ]; have : MktOff.dex.toNat = 16 := rfl; omega)]
        exact hPreDex
      have hStEq : sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.status) =
          sPre.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.status) := by
        have ho : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.status).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 4 := by
          rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.status.toNat = 4 := rfl; omega), hPD]; rfl
        exact hD _ (by unfold inSpanNat; rw [ho, hSzJ]; omega)
      have hMfbEq : sPost.readU16 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.maxFrontBps) =
          sPre.readU16 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.maxFrontBps) := by
        have h6 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.maxFrontBps).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 6 := by
          rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.maxFrontBps.toNat = 6 := rfl; omega), hPD]; rfl
        have h7 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.maxFrontBps + 1).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 7 := by
          rw [u64_add_toNat_noWrap (by rw [h6]; have : (1 : UInt64).toNat = 1 := rfl; omega), h6]; rfl
        unfold SvmState.readU16
        rw [hD _ (by unfold inSpanNat; rw [h6, hSzJ]; omega), hD _ (by unfold inSpanNat; rw [h7, hSzJ]; omega)]
      refine ⟨hO, hL, hU32Mag, hPkDex, by rw [hStEq]; exact hPreSt,
        hMfbEq, hU64Eq MktOff.totalInsShares (by decide),
        fun _ _ => by unfold UserSecurity.mktIns; rw [hU64Eq MktOff.insurance (by decide)]; exact Nat.le_refl _⟩
  have ⟨hRec', hRecSh⟩ : ChainInsReceiptOk df u mKey rKey (commitTx c metas signers sPost) ∧
      chainInsReceiptShares (commitTx c metas signers sPost) rKey = chainInsReceiptShares c rKey := by
    obtain ⟨rA, hREq, hROwn, hRSz0, hRMag, hROwner, hRMkt⟩ := hRec0
    obtain ⟨rA', hR', hRO, hRD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost rKey rA hB hREq
      fun j hj hkj hnd => by
        have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = InsOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hkj, hREq]; exact hRSz0
        have h1 : j ≠ jd := fun h => by subst h; rw [hDSz] at hSzJ; exact absurd hSzJ (by decide)
        have h2 : j ≠ jm := fun h => by subst h; rw [hMSz] at hSzJ; exact absurd hSzJ (by decide)
        have h3 : j ≠ jp := fun h => by subst h; rw [hPSz] at hSzJ; exact absurd hSzJ (by decide)
        have ⟨a1, a2, a3⟩ := hUnchOfNe j hj hnd h1 h2 h3
        exact ⟨a1, a2, fun x hx => a3 x (by unfold Chain.acctOrEmpty; rw [hkj, hREq]; exact hx)⟩
    exact ⟨⟨rA', hR', hRO.trans hROwn, by rw [hRD]; exact hRSz0, by rw [hRD]; exact hRMag,
      by rw [hRD]; exact hROwner, by rw [hRD]; exact hRMkt⟩,
      by unfold chainInsReceiptShares Chain.acctOrEmpty; rw [hR', hREq, hRD]⟩
  have hRew' : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hRew0 fun k j hj hkj hnd hWrt hOwn hSz hMag => by
      by_cases hEqM : j = jm
      · subst hEqM
        have ⟨hO, hL⟩ := hHdrUnch j hj hnd
        cases hC : c.accts k with
        | none =>
          have hEmp : (c.acctOrEmpty (metas[j]'hj).key).data.size = 0 := by unfold Chain.acctOrEmpty; rw [hkj, hC]; rfl
          rw [hMSz] at hEmp; exact absurd hEmp (by decide)
        | some old =>
          have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hC]
          obtain ⟨a', hA', hAOwn, hASz, _, _, hAU32, hAU64, _⟩ :=
            commitTx_writable_slot_read c metas signers ix df.percProgId sPost k old hB hC j hj hkj hnd hWrt hO hL
          have hCommit := (commitTx_writable_slot c metas signers sPost hWrt).choose_spec
          have hA'Eq : a' = readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable := by
            obtain ⟨j', hj', hkj', hnd', hc'⟩ := commitTx_writable_slot c metas signers sPost hWrt
            have hjj : j' = j := if h : j' = j then h else absurd (hkj'.trans hkj.symm) (txAccSpecs_nonDup_key_ne c metas signers hj' hj h hnd' hnd)
            subst j'; rw [hc'] at hA'; cases hA'; rfl
          rw [← hA'Eq] at hOwn hSz hMag ⊢
          have hOldSz : old.data.size = MktOff.size.toNat := by rw [← hOr]; exact hMSz
          have hPreMag : byteArrayReadU32 old.data MktOff.magic.toNat = MAGIC_MARKET := by
            rw [hAU32 MktOff.magic.toNat (by rw [hOldSz]; decide), UInt64.ofNat_toNat, hRel.mktMeta.1] at hMag
            have h := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd MktOff.magic.toNat (by rw [hOr, hOldSz]; decide)
            rw [hOr] at h; rw [← h, UInt64.ofNat_toNat]; exact hMag
          have hPreRew := hRew0 k old hC (hAOwn.symm.trans hOwn) hOldSz hPreMag
          rw [hAU64 MktOff.rewardBps.toNat (by rw [hOldSz]; decide), UInt64.ofNat_toNat, hRel.mktMeta.2.2.2]
          have h := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hj hnd MktOff.rewardBps.toNat (by rw [hOr, hOldSz]; decide)
          rw [hOr] at h; rw [show sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.rewardBps) =
            byteArrayReadU64 old.data MktOff.rewardBps.toNat by simpa [UInt64.ofNat_toNat] using h]
          exact hPreRew
      · by_cases hEqD : j = jd
        · subst hEqD
          have ⟨hO, hL⟩ := hHdrUnch j hj hnd
          have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
          have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 :=
            u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
          have hLenEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = UInt64.ofNat DexOff.size.toNat := by
            rw [readU64_eq_of_memEqRange (by rw [hP80]; omega) fun x hx => hL x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, hx.2⟩),
                hI.2.2.2.2.2.2.1, hDSz]
          unfold readChainAcctFromSlot at hSz; dsimp only at hSz
          rw [ChainCommit.readByteArray_size, hLenEq] at hSz; exact absurd hSz (by decide)
        · by_cases hEqP : j = jp
          · subst hEqP
            have ⟨hO, hL⟩ := hHdrUnch j hj hnd
            have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
            have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 :=
              u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
            have hLenEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = UInt64.ofNat PflOff.size.toNat := by
              rw [readU64_eq_of_memEqRange (by rw [hP80]; omega) fun x hx => hL x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, hx.2⟩),
                  hI.2.2.2.2.2.2.1, hPSz]
            unfold readChainAcctFromSlot at hSz; dsimp only at hSz
            rw [ChainCommit.readByteArray_size, hLenEq] at hSz; exact absurd hSz (by decide)
          · have hM := hUnchOfNe j hj hnd hEqD hEqM hEqP
            exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hRew0 k j hj hkj hnd
              ⟨hM.1, hM.2.1, fun x hx => hM.2.2 x (by rw [hkj]; exact hx)⟩ hOwn hSz hMag
  exact ⟨⟨hDex', hUsr', hMkt', hRec', hRew'⟩, hCapLe, hNav, hRecSh⟩

/-- **MASTER `KernelRel2` COMMIT BRIDGE** (handles Ops 11 and 15 in ~10 lines each!). -/
theorem chainStepOk_of_kernelRel2
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    {jd jm jp1 jp2 : Nat} (hjd : jd < metas.length) (hjm : jm < metas.length)
    (hjp1 : jp1 < metas.length) (hjp2 : jp2 < metas.length)
    (hndD : ((txAccSpecs c metas signers)[jd]'(by rw [txAccSpecs_length]; exact hjd)).isDup = false)
    (hndM : ((txAccSpecs c metas signers)[jm]'(by rw [txAccSpecs_length]; exact hjm)).isDup = false)
    (hndP1 : ((txAccSpecs c metas signers)[jp1]'(by rw [txAccSpecs_length]; exact hjp1)).isDup = false)
    (hndP2 : ((txAccSpecs c metas signers)[jp2]'(by rw [txAccSpecs_length]; exact hjp2)).isDup = false)
    (hDSz : (c.acctOrEmpty (metas[jd]'hjd).key).data.size = DexOff.size.toNat)
    (hMSz : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat)
    (hP1Sz : (c.acctOrEmpty (metas[jp1]'hjp1).key).data.size = PflOff.size.toNat)
    (hP2Sz : (c.acctOrEmpty (metas[jp2]'hjp2).key).data.size = PflOff.size.toNat)
    (hP1Ne : (metas[jp1]'hjp1).key ≠ pKey)
    (hP2Ne : (metas[jp2]'hjp2).key ≠ pKey)
    (hRel : UserSecurity.KernelRel2
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp2))
      (serializeTx c metas signers ix df.percProgId) sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hDSzU : UInt64.ofNat (c.acctOrEmpty (metas[jd]'hjd).key).data.size = DexOff.size := by rw [hDSz]; rfl
  have hMSzU : UInt64.ofNat (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size := by rw [hMSz]; rfl
  have hP1SzU : UInt64.ofNat (c.acctOrEmpty (metas[jp1]'hjp1).key).data.size = PflOff.size := by rw [hP1Sz]; rfl
  have hP2SzU : UInt64.ofNat (c.acctOrEmpty (metas[jp2]'hjp2).key).data.size = PflOff.size := by rw [hP2Sz]; rfl
  have hHdrUnch : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) := fun j hj hnd => by
    have hNB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1
    have hNotSlot : ∀ (j' : Nat) (hj' : j' < metas.length) (hnd' : ((txAccSpecs c metas signers)[j']'(by rw [txAccSpecs_length]; exact hj')).isDup = false)
        (x : UInt64), (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) →
        ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j'))
            (UInt64.ofNat (c.acctOrEmpty (metas[j']'hj').key).data.size) x := fun j' hj' hnd' x hx => by
      by_cases heq : j = j'
      · subst heq; exact (hNB x hx).2.2.2.2.1
      · have hB1 := hNB x hx
        exact (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hj' heq hnd hnd' x (by omega) (by omega)).2.1
    refine ⟨fun x hx => hRel.memOutside x (by have := (hNB x (Or.inl hx)).1; exact this)
        (by rw [← hDSzU]; exact hNotSlot jd hjd hndD x (Or.inl hx))
        (by rw [← hMSzU]; exact hNotSlot jm hjm hndM x (Or.inl hx))
        (by rw [← hP1SzU]; exact hNotSlot jp1 hjp1 hndP1 x (Or.inl hx))
        (by rw [← hP2SzU]; exact hNotSlot jp2 hjp2 hndP2 x (Or.inl hx)),
      fun x hx => hRel.memOutside x (by have := (hNB x (Or.inr hx)).1; exact this)
        (by rw [← hDSzU]; exact hNotSlot jd hjd hndD x (Or.inr hx))
        (by rw [← hMSzU]; exact hNotSlot jm hjm hndM x (Or.inr hx))
        (by rw [← hP1SzU]; exact hNotSlot jp1 hjp1 hndP1 x (Or.inr hx))
        (by rw [← hP2SzU]; exact hNotSlot jp2 hjp2 hndP2 x (Or.inr hx))⟩
  have hUnchOfNe : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ jd → j ≠ jm → j ≠ jp1 → j ≠ jp2 →
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        sPost.mem x = sPre.mem x) := fun j hj hnd h1 h2 h3 h4 => by
    have ⟨hO, hL⟩ := hHdrUnch j hj hnd
    have hDB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2
    refine ⟨hO, hL, fun x hx => ?_⟩
    have hb := hDB x hx
    exact hRel.memOutside x hb.1
      (by rw [← hDSzU]; exact (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd h1 hnd hndD x (by omega) (by omega)).2.1)
      (by rw [← hMSzU]; exact (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm h2 hnd hndM x (by omega) (by omega)).2.1)
      (by rw [← hP1SzU]; exact (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjp1 h3 hnd hndP1 x (by omega) (by omega)).2.1)
      (by rw [← hP2SzU]; exact (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjp2 h4 hnd hndP2 x (by omega) (by omega)).2.1)
  obtain ⟨hDex0, hUsr0, hMkt0, hRec0, hRew0⟩ := hInv
  have hVault' : ∀ vA, c.accts df.vaultTokKey = some vA →
      ∃ vA', (commitTx c metas signers sPost).accts df.vaultTokKey = some vA' ∧
        vA'.isInitSplTokenV1 ∧ vA'.splOwner = vA.splOwner ∧
        vA'.splDelegateOpt = vA.splDelegateOpt ∧ vA'.splIsNative = vA.splIsNative ∧
        vA.splAmount.toNat ≤ vA'.splAmount.toNat := fun vA hVEq => by
    obtain ⟨_, vA0, _, _, hVEq0, _, _, _, _, hVI0, _, _, _, _, _⟩ := hDex0
    rw [hVEq0] at hVEq; cases hVEq
    obtain ⟨vA', hV', hVO, hVD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost df.vaultTokKey vA hB hVEq0
      fun j hj hkj hnd => by
        have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = 165 := by unfold Chain.acctOrEmpty; rw [hkj, hVEq0]; exact hVI0.2.1
        have ⟨a1, a2, a3⟩ := hUnchOfNe j hj hnd
          (fun h => by subst h; rw [hDSz] at hSzJ; exact absurd hSzJ (by decide))
          (fun h => by subst h; rw [hMSz] at hSzJ; exact absurd hSzJ (by decide))
          (fun h => by subst h; rw [hP1Sz] at hSzJ; exact absurd hSzJ (by decide))
          (fun h => by subst h; rw [hP2Sz] at hSzJ; exact absurd hSzJ (by decide))
        exact ⟨a1, a2, fun x hx => a3 x (by unfold Chain.acctOrEmpty; rw [hkj, hVEq0]; exact hx)⟩
    exact ⟨vA', hV', ⟨hVO.trans hVI0.1, by rw [hVD]; exact hVI0.2.1, by unfold ChainAcct.splState; rw [hVD]; exact hVI0.2.2⟩,
      by unfold ChainAcct.splOwner; rw [hVD], by unfold ChainAcct.splDelegateOpt; rw [hVD],
      by unfold ChainAcct.splIsNative; rw [hVD], by unfold ChainAcct.splAmount; rw [hVD]; exact Nat.le_refl _⟩
  have hDex' : ChainDexConserved df (commitTx c metas signers sPost) :=
    commitTx_dex_conserved_of_fiveSum_eq df c metas signers ix sPost hB hDex0 hVault' fun j hj hkj hnd _ => by
      obtain ⟨dA, _, _, hDEq, _, _, hDSz0, _, _, _, _, _, _, _, _⟩ := hDex0
      have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = DexOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hkj, hDEq]; exact hDSz0
      by_cases hEqD : j = jd
      · subst hEqD; have ⟨hO, hL⟩ := hHdrUnch j hj hnd; exact ⟨hO, hL, hRel.dexMeta, hRel.fiveEq⟩
      · have ⟨hO, hL, hD⟩ := hUnchOfNe j hj hnd hEqD
          (fun h => by subst h; rw [hMSz] at hSzJ; exact absurd hSzJ (by decide))
          (fun h => by subst h; rw [hP1Sz] at hSzJ; exact absurd hSzJ (by decide))
          (fun h => by subst h; rw [hP2Sz] at hSzJ; exact absurd hSzJ (by decide))
        have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
        have h208 : DexOff.size.toNat = 208 := rfl
        rw [hSzJ] at hI
        have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
        have hU32Eq : ∀ (off : UInt64), off.toNat + 4 ≤ DexOff.size.toNat →
            sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) =
            sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) := fun off hf => by
          have ho : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + off.toNat := by
            rw [u64_add_toNat_noWrap (by rw [hPD]; omega), hPD]
          exact readU32_eq_of_mem_agree (by rw [ho]; omega) (by rw [ho]; omega) fun x _ hx =>
            hD x (by unfold inSpanNat at hx ⊢; rw [ho] at hx; rw [hSzJ]; omega)
        have hU64Eq : ∀ (off : UInt64), off.toNat + 8 ≤ DexOff.size.toNat →
            sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) =
            sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) := fun off hf => by
          have ho : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + off.toNat := by
            rw [u64_add_toNat_noWrap (by rw [hPD]; omega), hPD]
          exact readU64_eq_of_memEqRange (by rw [ho]; omega) fun x hx =>
            hD x (by unfold inSpan at hx; unfold inSpanNat; rw [ho] at hx; rw [hSzJ]; have : (8 : UInt64).toNat = 8 := rfl; omega)
        have hPkEq : ∀ (off : UInt64), off.toNat + 32 ≤ DexOff.size.toNat →
            UserSecurity.readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) =
            UserSecurity.readPubkey sPre (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) := fun off hf => by
          unfold UserSecurity.readPubkey
          rw [hU64Eq off (by omega), u64_add_assoc, hU64Eq (off + 8) (by rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega),
              u64_add_assoc, hU64Eq (off + 16) (by rw [u64_add_toNat_noWrap (by have : (16 : UInt64).toNat = 16 := rfl; omega)]; have : (16 : UInt64).toNat = 16 := rfl; omega),
              u64_add_assoc, hU64Eq (off + 24) (by rw [u64_add_toNat_noWrap (by have : (24 : UInt64).toNat = 24 := rfl; omega)]; have : (24 : UInt64).toNat = 24 := rfl; omega)]
        refine ⟨hO, hL, ⟨hU32Eq DexOff.magic (by decide), hPkEq DexOff.quoteMint (by decide),
          hPkEq DexOff.vaultPda (by decide), hPkEq DexOff.feeVault (by decide), hU64Eq DexOff.vaultBalance (by decide)⟩, ?_⟩
        unfold UserSecurity.dexFiveSum
        rw [hU64Eq DexOff.totalCapital (by decide), hU64Eq DexOff.totalInsurance (by decide),
            hU64Eq DexOff.totalResidual (by decide), hU64Eq DexOff.totalSurplus (by decide), hU64Eq DexOff.totalRewards (by decide)]
  have ⟨hUsr', hCapLe⟩ : ChainIdleUserOk df u pKey (commitTx c metas signers sPost) ∧
      chainPflCapital c pKey ≤ chainPflCapital (commitTx c metas signers sPost) pKey := by
    obtain ⟨pA, hPEq, hPOwn, hPSz0, hPMag, hPDex, hPOwner, hPMc, hPLegs⟩ := hUsr0
    obtain ⟨pA', hP', hPO, hPD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost pKey pA hB hPEq
      fun j hj hkj hnd => by
        have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hkj, hPEq]; exact hPSz0
        have ⟨a1, a2, a3⟩ := hUnchOfNe j hj hnd
          (fun h => by subst h; rw [hDSz] at hSzJ; exact absurd hSzJ (by decide))
          (fun h => by subst h; rw [hMSz] at hSzJ; exact absurd hSzJ (by decide))
          (fun h => by subst h; exact hP1Ne hkj) (fun h => by subst h; exact hP2Ne hkj)
        exact ⟨a1, a2, fun x hx => a3 x (by unfold Chain.acctOrEmpty; rw [hkj, hPEq]; exact hx)⟩
    have hCapEq : chainPflCapital (commitTx c metas signers sPost) pKey = chainPflCapital c pKey := by
      unfold chainPflCapital Chain.acctOrEmpty; rw [hP', hPEq, hPD]
    exact ⟨⟨pA', hP', hPO.trans hPOwn, by rw [hPD]; exact hPSz0, by rw [hPD]; exact hPMag,
      by rw [hPD]; exact hPDex, by rw [hPD]; exact hPOwner, by rw [hPD]; exact hPMc, by rw [hPD]; exact hPLegs⟩,
      by rw [hCapEq]; exact Nat.le_refl _⟩
  have ⟨hMkt', hNav⟩ := commitTx_mkt_ins_of_pres df c metas signers ix sPost mKey hB hMkt0 fun j hj hkj hnd _ => by
    obtain ⟨mA, hMEq, _, hMSz0, hMMag, hMDex, hMSt, _, _, _⟩ := hMkt0
    have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = MktOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hkj, hMEq]; exact hMSz0
    have hOr : c.acctOrEmpty (metas[j]'hj).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hMEq]
    have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
    have hPreMag : sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.magic) = MAGIC_MARKET := by
      have h := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd MktOff.magic.toNat (by rw [hOr, hMSz0]; decide)
      rw [hOr] at h; simpa [UInt64.ofNat_toNat] using h.trans hMMag
    have hPreDex : LeanSVM.Verify.readPubkey sPre (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.dex) = df.dexKey := by
      have h := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hj hnd MktOff.dex.toNat (by rw [hOr, hMSz0]; decide)
      rw [hOr] at h; simpa [UInt64.ofNat_toNat] using h.trans hMDex
    have hPreSt : sPre.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.status) ≠ STATUS_TOMBSTONED := by
      have h := hI.2.2.2.2.2.2.2.2 MktOff.status.toNat (by rw [hOr, hMSz0]; decide)
      rw [hOr, show UInt64.ofNat MktOff.status.toNat = MktOff.status from rfl] at h; rw [h]; exact hMSt
    by_cases hEqM : j = jm
    · subst hEqM; have ⟨hO, hL⟩ := hHdrUnch j hj hnd
      refine ⟨hO, hL, hRel.mktMeta.1.trans hPreMag,
        (readPubkey_eq_of_user hRel.mktMeta.2.2.1).trans hPreDex,
        by rw [show sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.status) =
          sPre.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.status) from hRel.mktMeta.2.1]; exact hPreSt,
        hRel.mktInsPres⟩
    · have ⟨hO, hL, hD⟩ := hUnchOfNe j hj hnd
        (fun h => by subst h; rw [hDSz] at hSzJ; exact absurd hSzJ (by decide)) hEqM
        (fun h => by subst h; rw [hP1Sz] at hSzJ; exact absurd hSzJ (by decide))
        (fun h => by subst h; rw [hP2Sz] at hSzJ; exact absurd hSzJ (by decide))
      have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
      have h416a : MktOff.size.toNat = 416 := rfl
      have hU64Eq : ∀ (off : UInt64), off.toNat + 8 ≤ MktOff.size.toNat →
          sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) =
          sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) := fun off hf => by
        have ho : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + off.toNat := by
          rw [u64_add_toNat_noWrap (by rw [hPD]; omega), hPD]
        exact readU64_eq_of_memEqRange (by rw [ho]; omega) fun x hx =>
          hD x (by unfold inSpan at hx; unfold inSpanNat; rw [ho] at hx; rw [hSzJ]; have : (8 : UInt64).toNat = 8 := rfl; omega)
      have h416 : MktOff.size.toNat = 416 := rfl
      have hMag0 : MktOff.magic.toNat = 0 := rfl
      have hDex16 : MktOff.dex.toNat = 16 := rfl
      rw [hSzJ] at hI
      have hU32Mag : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.magic) = MAGIC_MARKET := by
        rw [readU32_eq_of_mem_agree (by rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.magic.toNat = 0 := rfl; omega), hPD]; omega)
            (by rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.magic.toNat = 0 := rfl; omega), hPD]; omega)
            fun x _ hx => hD x (by unfold inSpanNat at hx ⊢; rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.magic.toNat = 0 := rfl; omega), hPD] at hx; rw [hSzJ]; omega)]
        exact hPreMag
      have hPkDex : LeanSVM.Verify.readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.dex) = df.dexKey := by
        have ho : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.dex).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + MktOff.dex.toNat := by
          rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.dex.toNat = 16 := rfl; omega), hPD]
        rw [readPubkey_eq_of_mem_agree (by rw [ho]; omega) (by rw [ho]; omega) fun x _ hx =>
          hD x (by unfold inSpanNat at hx ⊢; rw [ho] at hx; rw [hSzJ]; have : MktOff.dex.toNat = 16 := rfl; omega)]
        exact hPreDex
      have hStEq : sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.status) =
          sPre.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.status) := by
        have ho : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.status).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 4 := by
          rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.status.toNat = 4 := rfl; omega), hPD]; rfl
        exact hD _ (by unfold inSpanNat; rw [ho, hSzJ]; omega)
      have hMfbEq : sPost.readU16 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.maxFrontBps) =
          sPre.readU16 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.maxFrontBps) := by
        have h6 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.maxFrontBps).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 6 := by
          rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.maxFrontBps.toNat = 6 := rfl; omega), hPD]; rfl
        have h7 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.maxFrontBps + 1).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 7 := by
          rw [u64_add_toNat_noWrap (by rw [h6]; have : (1 : UInt64).toNat = 1 := rfl; omega), h6]; rfl
        unfold SvmState.readU16
        rw [hD _ (by unfold inSpanNat; rw [h6, hSzJ]; omega), hD _ (by unfold inSpanNat; rw [h7, hSzJ]; omega)]
      refine ⟨hO, hL, hU32Mag, hPkDex, by rw [hStEq]; exact hPreSt,
        hMfbEq, hU64Eq MktOff.totalInsShares (by decide),
        fun _ _ => by unfold UserSecurity.mktIns; rw [hU64Eq MktOff.insurance (by decide)]; exact Nat.le_refl _⟩
  have ⟨hRec', hRecSh⟩ : ChainInsReceiptOk df u mKey rKey (commitTx c metas signers sPost) ∧
      chainInsReceiptShares (commitTx c metas signers sPost) rKey = chainInsReceiptShares c rKey := by
    obtain ⟨rA, hREq, hROwn, hRSz0, hRMag, hROwner, hRMkt⟩ := hRec0
    obtain ⟨rA', hR', hRO, hRD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost rKey rA hB hREq
      fun j hj hkj hnd => by
        have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = InsOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hkj, hREq]; exact hRSz0
        have ⟨a1, a2, a3⟩ := hUnchOfNe j hj hnd
          (fun h => by subst h; rw [hDSz] at hSzJ; exact absurd hSzJ (by decide))
          (fun h => by subst h; rw [hMSz] at hSzJ; exact absurd hSzJ (by decide))
          (fun h => by subst h; rw [hP1Sz] at hSzJ; exact absurd hSzJ (by decide))
          (fun h => by subst h; rw [hP2Sz] at hSzJ; exact absurd hSzJ (by decide))
        exact ⟨a1, a2, fun x hx => a3 x (by unfold Chain.acctOrEmpty; rw [hkj, hREq]; exact hx)⟩
    exact ⟨⟨rA', hR', hRO.trans hROwn, by rw [hRD]; exact hRSz0, by rw [hRD]; exact hRMag,
      by rw [hRD]; exact hROwner, by rw [hRD]; exact hRMkt⟩,
      by unfold chainInsReceiptShares Chain.acctOrEmpty; rw [hR', hREq, hRD]⟩
  have hRew' : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hRew0 fun k j hj hkj hnd hWrt hOwn hSz hMag => by
      by_cases hEqM : j = jm
      · subst hEqM
        have ⟨hO, hL⟩ := hHdrUnch j hj hnd
        cases hC : c.accts k with
        | none =>
          have hEmp : (c.acctOrEmpty (metas[j]'hj).key).data.size = 0 := by unfold Chain.acctOrEmpty; rw [hkj, hC]; rfl
          rw [hMSz] at hEmp; exact absurd hEmp (by decide)
        | some old =>
          have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hC]
          obtain ⟨a', hA', hAOwn, _, _, _, hAU32, hAU64, _⟩ :=
            commitTx_writable_slot_read c metas signers ix df.percProgId sPost k old hB hC j hj hkj hnd hWrt hO hL
          have hA'Eq : a' = readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable := by
            obtain ⟨j', hj', hkj', hnd', hc'⟩ := commitTx_writable_slot c metas signers sPost hWrt
            have hjj : j' = j := if h : j' = j then h else absurd (hkj'.trans hkj.symm) (txAccSpecs_nonDup_key_ne c metas signers hj' hj h hnd' hnd)
            subst j'; rw [hc'] at hA'; cases hA'; rfl
          rw [← hA'Eq] at hOwn hSz hMag ⊢
          have hOldSz : old.data.size = MktOff.size.toNat := by rw [← hOr]; exact hMSz
          have hPreMag : byteArrayReadU32 old.data MktOff.magic.toNat = MAGIC_MARKET := by
            rw [hAU32 MktOff.magic.toNat (by rw [hOldSz]; decide), UInt64.ofNat_toNat, hRel.mktMeta.1] at hMag
            have h := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd MktOff.magic.toNat (by rw [hOr, hOldSz]; decide)
            rw [hOr] at h; rw [← h, UInt64.ofNat_toNat]; exact hMag
          have hPreRew := hRew0 k old hC (hAOwn.symm.trans hOwn) hOldSz hPreMag
          rw [hAU64 MktOff.rewardBps.toNat (by rw [hOldSz]; decide), UInt64.ofNat_toNat, hRel.mktMeta.2.2.2]
          have h := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hj hnd MktOff.rewardBps.toNat (by rw [hOr, hOldSz]; decide)
          rw [hOr] at h; rw [show sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.rewardBps) =
            byteArrayReadU64 old.data MktOff.rewardBps.toNat by simpa [UInt64.ofNat_toNat] using h]
          exact hPreRew
      · by_cases hEqD : j = jd
        · subst hEqD; have ⟨_, hL⟩ := hHdrUnch j hj hnd; have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
          have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
          have hLenEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = UInt64.ofNat DexOff.size.toNat := by
            rw [readU64_eq_of_memEqRange (by rw [hP80]; omega) fun x hx => hL x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, hx.2⟩), hI.2.2.2.2.2.2.1, hDSz]
          unfold readChainAcctFromSlot at hSz; dsimp only at hSz; rw [ChainCommit.readByteArray_size, hLenEq] at hSz; exact absurd hSz (by decide)
        · by_cases hEqP1 : j = jp1
          · subst hEqP1; have ⟨_, hL⟩ := hHdrUnch j hj hnd; have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
            have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
            have hLenEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = UInt64.ofNat PflOff.size.toNat := by
              rw [readU64_eq_of_memEqRange (by rw [hP80]; omega) fun x hx => hL x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, hx.2⟩), hI.2.2.2.2.2.2.1, hP1Sz]
            unfold readChainAcctFromSlot at hSz; dsimp only at hSz; rw [ChainCommit.readByteArray_size, hLenEq] at hSz; exact absurd hSz (by decide)
          · by_cases hEqP2 : j = jp2
            · subst hEqP2; have ⟨_, hL⟩ := hHdrUnch j hj hnd; have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
              have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
              have hLenEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = UInt64.ofNat PflOff.size.toNat := by
                rw [readU64_eq_of_memEqRange (by rw [hP80]; omega) fun x hx => hL x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, hx.2⟩), hI.2.2.2.2.2.2.1, hP2Sz]
              unfold readChainAcctFromSlot at hSz; dsimp only at hSz; rw [ChainCommit.readByteArray_size, hLenEq] at hSz; exact absurd hSz (by decide)
            · have hM := hUnchOfNe j hj hnd hEqD hEqM hEqP1 hEqP2
              exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hRew0 k j hj hkj hnd
                ⟨hM.1, hM.2.1, fun x hx => hM.2.2 x (by rw [hkj]; exact hx)⟩ hOwn hSz hMag
  exact ⟨⟨hDex', hUsr', hMkt', hRec', hRew'⟩, hCapLe, hNav, hRecSh⟩

/-! ===========================================================================
    SECTION 2: PER-OPCODE THEOREMS FOR ALL 17 NON-SPL-CPI OPCODES
    =========================================================================== -/

private theorem slot_size_eq_of_readU64
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {sz : UInt64}
    (hLen : (serializeTx c metas signers ix progId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = sz) :
    (c.acctOrEmpty (metas[j]'hj).key).data.size = sz.toNat := by
  have hI := slotInfo c metas signers ix progId hB hj hnd
  have hSzLt := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
  have hEq : UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size = sz := hI.2.2.2.2.2.2.1.symm.trans hLen
  rw [← hEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)]

/-- **Op 0 (`InitDex`)** on `serializeTx` → `commitTx`. -/
theorem targetTx_op0_ok
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleInitDex ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨n, dex, admin, vp, ixS, progPtr, h0, hRD, hRA, hRV, ndD, ndA, ndV, hDMag0, hDLen, hVLen0, hVLenPost, hFrame⟩ :=
    op0_defaultCpi_frame hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, hDEq, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨ja, hja, hAEq, _, hndAFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRA
  obtain ⟨jv, hjv, hVEq, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRV
  have hndD := hndDFn ndD; have hndA := hndAFn ndA; have hndV := hndVFn ndV
  subst hDEq; subst hAEq; subst hVEq
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hVSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjv hndV hVLen0
  have hUnchOfNe : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ jd → j ≠ jv →
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        sPost.mem x = sPre.mem x) := fun j hj hnd hNeD hNeV => by
    have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
    have hStep : ∀ (x : UInt64), ACC_MEM_LO.toNat ≤ x.toNat →
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat →
        x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size →
        ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset) 8 x →
        sPost.mem x = sPre.mem x := fun x hxLo h1 h2 hNotOwnLam => by
      have hNotD := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD x h1 h2).1
      rw [hDSz] at hNotD
      have hNotV := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv hNeV hnd hndV x h1 h2).2.2.1
      have hNotALam : ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) ja + ABI.accLamportsOffset) 8 x := by
        by_cases hjaEq : j = ja
        · subst hjaEq; exact hNotOwnLam
        · exact (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hja hjaEq hnd hndA x h1 h2).2.2.2.1
      exact hFrame x hxLo hNotD hNotALam hNotV
    exact ⟨fun x hx => let hb := hNB.1 x (Or.inl hx); hStep x hb.1 (by omega) (by omega) hb.2.2.2.2.2.1,
      fun x hx => let hb := hNB.1 x (Or.inr hx); hStep x hb.1 (by omega) (by omega) hb.2.2.2.2.2.1,
      fun x hx => let hb := hNB.2 x hx; hStep x hb.1 (by omega) (by omega) hb.2.2.2.1⟩
  have hInv0 := hInv
  obtain ⟨⟨dexA, vA, _, hDAcc, hVAcc, _, hDSz0, hDMag, _, hVInit, _, _, _, _, _⟩,
    ⟨pA, hPAcc, _, hPSz0, _, _, _, _, _⟩, ⟨mA, hMAcc, _, hMSz0, _, _, _, _, _, _⟩,
    ⟨rA, hRAcc, _, hRSz0, _, _, _⟩, hRew0⟩ := hInv
  have hUnchKey : ∀ (k : Pubkey) (old : ChainAcct), c.accts k = some old →
      (old.data.size ≠ 0) →
      (old.data.size = DexOff.size.toNat → byteArrayReadU32 old.data 0 ≠ 0) →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data := fun k old hOld hNe0 hMagNe0 => by
    obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k old hB hOld
      fun j hj hkj hnd => by
        have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
        have hNeV : j ≠ jv := fun h => by subst h; rw [hOr] at hVSz; exact hNe0 hVSz
        have hNeD : j ≠ jd := fun h => by
          subst h; have hSzD : old.data.size = DexOff.size.toNat := by rw [← hOr]; exact hDSz
          have hM := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd 0 (by rw [hOr, hSzD]; decide)
          dsimp only at hM; rw [hOr, show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at hM; exact hMagNe0 hSzD (hM.symm.trans hDMag0)
        have ⟨a1, a2, a3⟩ := hUnchOfNe j hj hnd hNeD hNeV
        exact ⟨a1, a2, fun x hx => a3 x (by rw [hOr]; exact hx)⟩
    exact ⟨a', hA', hO, hD⟩
  apply chainStepOk_of_data_unchanged df hInv0
  · obtain ⟨a', hA', hO, hD⟩ := hUnchKey df.dexKey dexA hDAcc (by rw [hDSz0]; decide) (fun _ => by rw [show (0 : Nat) = DexOff.magic.toNat from rfl, hDMag]; decide)
    exact ⟨a', hA', fun x hx => by rw [hDAcc] at hx; cases hx; exact ⟨hO, hD⟩⟩
  · intro vA1 hV1; rw [hVAcc] at hV1; cases hV1
    obtain ⟨a', hA', hO, hD⟩ := hUnchKey df.vaultTokKey vA hVAcc (by rw [hVInit.2.1]; decide) (fun h => by rw [hVInit.2.1] at h; exact absurd h (by decide))
    exact ⟨a', hA', ⟨hO.trans hVInit.1, by rw [hD]; exact hVInit.2.1, by unfold ChainAcct.splState; rw [hD]; exact hVInit.2.2⟩,
      by unfold ChainAcct.splOwner; rw [hD], by unfold ChainAcct.splDelegateOpt; rw [hD],
      by unfold ChainAcct.splIsNative; rw [hD], by unfold ChainAcct.splAmount; rw [hD]; exact Nat.le_refl _⟩
  · obtain ⟨a', hA', hO, hD⟩ := hUnchKey pKey pA hPAcc (by rw [hPSz0]; decide) (fun h => by rw [hPSz0] at h; exact absurd h (by decide))
    exact ⟨a', hA', fun x hx => by rw [hPAcc] at hx; cases hx; exact ⟨hO, hD⟩⟩
  · obtain ⟨a', hA', hO, hD⟩ := hUnchKey mKey mA hMAcc (by rw [hMSz0]; decide) (fun h => by rw [hMSz0] at h; exact absurd h (by decide))
    exact ⟨a', hA', fun x hx => by rw [hMAcc] at hx; cases hx; exact ⟨hO, hD⟩⟩
  · obtain ⟨a', hA', hO, hD⟩ := hUnchKey rKey rA hRAcc (by rw [hRSz0]; decide) (fun h => by rw [hRSz0] at h; exact absurd h (by decide))
    exact ⟨a', hA', fun x hx => by rw [hRAcc] at hx; cases hx; exact ⟨hO, hD⟩⟩
  · exact commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hRew0 fun k j hj hkj hnd _ hOwn hSz hMag => by
      by_cases hEqV : j = jv
      · subst hEqV; unfold readChainAcctFromSlot at hSz; dsimp only at hSz
        rw [ChainCommit.readByteArray_size, hVLenPost] at hSz; exact absurd hSz (by decide)
      · by_cases hEqD : j = jd
        · subst hEqD
          have hNB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1
          have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
          have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 :=
            u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
          have hLenEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = UInt64.ofNat DexOff.size.toNat := by
            rw [readU64_eq_of_memEqRange (by rw [hP80]; omega) fun x hx => by
              have hxN : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x := by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, hx.2⟩
              have hb := hNB x (Or.inr hxN)
              have hNotD : ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) DexOff.size.toNat x := by rw [← hDSz]; exact hb.2.2.2.1
              have hNotA : ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) ja + ABI.accLamportsOffset) 8 x := by
                by_cases h : j = ja
                · subst h; exact hb.2.2.2.2.2.1
                · exact (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hja h hnd hndA x (by omega) (by omega)).2.2.2.1
              have hNotV := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv hEqV hnd hndV x (by omega) (by omega)).2.2.1
              exact hFrame x hb.1 hNotD hNotA hNotV, hI.2.2.2.2.2.2.1, hDSz]
          unfold readChainAcctFromSlot at hSz; dsimp only at hSz
          rw [ChainCommit.readByteArray_size, hLenEq] at hSz; exact absurd hSz (by decide)
        · have hM := hUnchOfNe j hj hnd hEqD hEqV
          exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hRew0 k j hj hkj hnd
            ⟨hM.1, hM.2.1, fun x hx => hM.2.2 x (by rw [hkj]; exact hx)⟩ hOwn hSz hMag

/-- **Op 2 (`CreateMarket`)** on `serializeTx` → `commitTx`. -/
theorem targetTx_op2_ok
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners : Pubkey → Prop}
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ tcb.isOffCurve k)
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨n, dex, mkt, cr, cTok, fvTok, ixS, progPtr, cf, h0, hRD, hRM, hRC, hRCT, hRFV,
    ndD, ndM, ndC, ndCT, ndFV, hMMag0, hDLen, hMLen, hDOwnPtr, hMOwnPtr, hCrSig, hRewPost, hCf0, hCfNe0⟩ :=
    op2_defaultCpi_frame hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, hDEq, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, hMEq, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jc, hjc, hCEq, _, hndCFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRC
  obtain ⟨jct, hjct, hCTEq, _, hndCTFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRCT
  obtain ⟨jfv, hjfv, hFVEq, _, hndFVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRFV
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndC := hndCFn ndC
  have hndCT := hndCTFn ndCT; have hndFV := hndFVFn ndFV
  subst hDEq; subst hMEq; subst hCEq; subst hCTEq; subst hFVEq
  have hProgEq : LeanSVM.Verify.readPubkey sPre progPtr = df.percProgId :=
    parseIxOnly_progId_eq c metas signers ix df.percProgId hB h0
  have hDOwnP : LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) = df.percProgId :=
    hDOwnPtr.trans hProgEq
  have hMOwnP : LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) = df.percProgId :=
    hMOwnPtr.trans hProgEq
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hIC := slotInfo c metas signers ix df.percProgId hB hjc hndC
  have hCrInSig : (metas[jc]'hjc).key ∈ signers := hIC.2.2.2.2.2.2.2.1.mp hCrSig
  have hCrNotOff : ¬ tcb.isOffCurve (metas[jc]'hjc).key := (hSign _ hCrInSig).2
  have hOutOf3 : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
      (hNeM : j ≠ jm) (hNotCT : cf ≠ 0 → j ≠ jct) (hNotFV : cf ≠ 0 → j ≠ jfv),
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        (j = jd → ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.nextMarketId) 8 x) →
        sPost.mem x = sPre.mem x) := fun j hj hnd hNeM hNotCT hNotFV => by
    have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
    have hNotDexNM : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) →
        ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.nextMarketId) 8 x := fun x hx hin => by
      have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
      have hPDd := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) (by omega)
      have h136 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.nextMarketId).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd).toNat + 88 + 136 := by
        rw [u64_add_toNat_noWrap (by rw [hPDd]; have : DexOff.nextMarketId.toNat = 136 := rfl; omega), hPDd]; rfl
      unfold inSpanNat at hin; rw [h136] at hin
      have hb := hNB.1 x hx
      by_cases hEq : j = jd
      · subst hEq; omega
      · have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hjd hEq hnd hndD
        rcases hD with d | d <;> omega
    have hStep : ∀ (x : UInt64), ACC_MEM_LO.toNat ≤ x.toNat →
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat →
        x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size →
        ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.nextMarketId) 8 x →
        sPost.mem x = sPre.mem x := fun x hxLo h1 h2 hNotNM => by
      have hNotM := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm hNeM hnd hndM x h1 h2).1
      rw [hMSz] at hNotM
      by_cases hcf : cf = 0
      · exact hCf0 hcf x hxLo hNotNM hNotM
      · have hNotCT' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjct (hNotCT hcf) hnd hndCT x h1 h2).2.2.1
        have hNotFV' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjfv (hNotFV hcf) hnd hndFV x h1 h2).2.2.1
        exact (hCfNe0 hcf).2.2.2.2.2.2.1 x hxLo hNotNM hNotM hNotCT' hNotFV'
    refine ⟨fun x hx => let hb := hNB.1 x (Or.inl hx); hStep x hb.1 (by omega) (by omega) (hNotDexNM x (Or.inl hx)),
      fun x hx => let hb := hNB.1 x (Or.inr hx); hStep x hb.1 (by omega) (by omega) (hNotDexNM x (Or.inr hx)),
      fun x hx hNotNMIf => ?_⟩
    have hb := hNB.2 x hx
    have hNotNM : ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.nextMarketId) 8 x := by
      by_cases hEq : j = jd
      · exact hNotNMIf hEq
      · intro hin
        have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
        have hPDd := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) (by omega)
        have h136 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.nextMarketId).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd).toNat + 88 + 136 := by
          rw [u64_add_toNat_noWrap (by rw [hPDd]; have : DexOff.nextMarketId.toNat = 136 := rfl; omega), hPDd]; rfl
        unfold inSpanNat at hin; rw [h136] at hin
        have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hjd hEq hnd hndD
        rcases hD with d | d <;> omega
    exact hStep x hb.1 (by omega) (by omega) hNotNM
  obtain ⟨hDex0, hUsr0, hMkt0, hRec0, hRew0⟩ := hInv
  obtain ⟨dexA, vA, hVpEq, hDAcc, hVAcc, hDOwn, hDSz0, hDMag, hDVp, hVInit, hVOwn, hVDel, hVNat, hFive, hBacked⟩ := hDex0
  have hPercNeTok : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (c.acctOrEmpty (metas[j]'hj).key).owner = df.percProgId → cf ≠ 0 → j ≠ jct ∧ j ≠ jfv := fun j hj hnd hOwn hcf => by
    have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
    have hO := hI.2.2.2.2.1.trans hOwn
    exact ⟨fun h => by subst h; exact df.percProgNeSpl (hO.symm.trans (hCfNe0 hcf).1),
      fun h => by subst h; exact df.percProgNeSpl (hO.symm.trans (hCfNe0 hcf).2.1)⟩
  have hVaultNeCT : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (metas[j]'hj).key = df.vaultTokKey → cf ≠ 0 → j ≠ jct := fun j hj hnd hkj hcf heq => by
    subst heq
    have hOr : c.acctOrEmpty (metas[j]'hj).key = vA := by unfold Chain.acctOrEmpty; rw [hkj, hVAcc]
    have hOwn32 := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hj hnd 32 (by rw [hOr, hVInit.2.1]; decide)
    have hDel72 := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd 72 (by rw [hOr, hVInit.2.1]; decide)
    rw [hOr, show UInt64.ofNat 32 = (32 : UInt64) from rfl] at hOwn32
    rw [hOr, show UInt64.ofNat 72 = (72 : UInt64) from rfl] at hDel72
    rcases (hCfNe0 hcf).2.2.2.2.2.1 with hEqO | hDel1
    · rw [hOwn32, hIC.2.2.2.1] at hEqO
      have hSO : ChainCommit.byteArrayReadPubkey vA.data 32 = df.vaultPdaKey := hVOwn
      rw [hSO] at hEqO; exact hCrNotOff (hEqO ▸ tcb.vaultPdaIsOffCurve)
    · rw [hDel72] at hDel1; exact absurd (hVDel.symm.trans hDel1) (by decide)
  have hVault' : ∀ vA1, c.accts df.vaultTokKey = some vA1 →
      ∃ vA', (commitTx c metas signers sPost).accts df.vaultTokKey = some vA' ∧
        vA'.isInitSplTokenV1 ∧ vA'.splOwner = vA1.splOwner ∧
        vA'.splDelegateOpt = vA1.splDelegateOpt ∧ vA'.splIsNative = vA1.splIsNative ∧
        vA1.splAmount.toNat ≤ vA'.splAmount.toNat := fun vA1 hV1 => by
    rw [hVAcc] at hV1; cases hV1
    apply commitTx_spl_credit_preserves c metas signers ix df.percProgId sPost df.vaultTokKey vA hB hVAcc hVInit
    intro j hj hkj hnd
    have hOr : c.acctOrEmpty (metas[j]'hj).key = vA := by unfold Chain.acctOrEmpty; rw [hkj, hVAcc]
    have hNeM : j ≠ jm := fun h => by subst h; rw [hOr, hVInit.2.1] at hMSz; exact absurd hMSz (by decide)
    have hNeD : j ≠ jd := fun h => by subst h; rw [hOr, hVInit.2.1] at hDSz; exact absurd hDSz (by decide)
    by_cases hEqFV : cf ≠ 0 ∧ j = jfv
    · obtain ⟨hcf, rfl⟩ := hEqFV
      have hNeCT := hVaultNeCT j hj hnd hkj hcf
      have hNat0 : sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 109) = 0 := by
        have h := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd 109 (by rw [hOr, hVInit.2.1]; decide)
        rw [hOr] at h; exact h.trans hVNat
      have hNeDex : accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd := fun heq => by
        have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
        have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
        exact txAccSpecs_nonDup_key_ne c metas signers hj hjd hNeD hnd hndD (by rw [← hI.2.2.2.1, heq, hId.2.2.2.1])
      have hNeM' : accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm := fun heq => by
        have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
        have hIm := slotInfo c metas signers ix df.percProgId hB hjm hndM
        exact txAccSpecs_nonDup_key_ne c metas signers hj hjm hNeM hnd hndM (by rw [← hI.2.2.2.1, heq, hIm.2.2.2.1])
      have ⟨hBal, hMem⟩ := (hCfNe0 hcf).2.2.2.2.2.2.2 hNat0 hNeDex hNeM'
      refine ⟨hBal, fun x hx253 hNot64 => hMem x hx253 hNot64 (Or.inr ?_)⟩
      have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
      have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hjct hNeCT hnd hndCT
      unfold inSpanNat at hx253 ⊢; intro hCT; rcases hD with d | d <;> omega
    · have hNotFV : cf ≠ 0 → j ≠ jfv := fun hcf h => hEqFV ⟨hcf, h⟩
      have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
      have hAll253 : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 253 x → sPost.mem x = sPre.mem x := fun x hx => by
        have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; omega
        have hNotNM : ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.nextMarketId) 8 x := by
          have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
          have hPDd := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) (by omega)
          have h136 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.nextMarketId).toNat =
              (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd).toNat + 88 + 136 := by
            rw [u64_add_toNat_noWrap (by rw [hPDd]; have : DexOff.nextMarketId.toNat = 136 := rfl; omega), hPDd]; rfl
          intro hin; unfold inSpanNat at hx hin; rw [h136] at hin
          have hDisj := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD
          rw [hOr, hVInit.2.1] at hDisj; rcases hDisj with d | d <;> omega
        have hNotM : ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.size.toNat x := by
          rw [← hMSz]
          exact (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm hNeM hnd hndM x
            (by unfold inSpanNat at hx; omega) (by unfold inSpanNat at hx; rw [hOr, hVInit.2.1]; omega)).1
        by_cases hcf : cf = 0
        · exact hCf0 hcf x hxLo hNotNM hNotM
        · have hNotCT' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjct (hVaultNeCT j hj hnd hkj hcf) hnd hndCT x
            (by unfold inSpanNat at hx; omega) (by unfold inSpanNat at hx; rw [hOr, hVInit.2.1]; omega)).2.2.1
          have hNotFV' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjfv (hNotFV hcf) hnd hndFV x
            (by unfold inSpanNat at hx; omega) (by unfold inSpanNat at hx; rw [hOr, hVInit.2.1]; omega)).2.2.1
          exact (hCfNe0 hcf).2.2.2.2.2.2.1 x hxLo hNotNM hNotM hNotCT' hNotFV'
      have hBalEq := splBalance_eq_of_mem_agree (s1 := sPost) (s2 := sPre) hI.1 (by rw [hOr, hVInit.2.1] at hI; omega)
        fun x _ hx => hAll253 x hx
      exact ⟨by rw [hBalEq]; exact Nat.le_refl _, fun x hx _ => hAll253 x hx⟩
  have hDex' : ChainDexConserved df (commitTx c metas signers sPost) :=
    commitTx_dex_conserved_of_fiveSum_eq df c metas signers ix sPost hB
      ⟨dexA, vA, hVpEq, hDAcc, hVAcc, hDOwn, hDSz0, hDMag, hDVp, hVInit, hVOwn, hVDel, hVNat, hFive, hBacked⟩
      hVault' fun j hj hkj hnd _ => by
        have hOr : c.acctOrEmpty (metas[j]'hj).key = dexA := by unfold Chain.acctOrEmpty; rw [hkj, hDAcc]
        have hNeM : j ≠ jm := fun h => by subst h; rw [hOr, hDSz0] at hMSz; exact absurd hMSz (by decide)
        have hNT := hPercNeTok j hj hnd (by rw [hOr]; exact hDOwn)
        have ⟨hO, hL, hD⟩ := hOutOf3 j hj hnd hNeM (fun hcf => (hNT hcf).1) (fun hcf => (hNT hcf).2)
        have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
        have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
        have hNotNMOff : ∀ (off len : Nat), off + len ≤ 208 → (off + len ≤ 136 ∨ 144 ≤ off) →
            ∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off) len x → sPost.mem x = sPre.mem x := fun off len hfit hDisj x hx => by
          have ho : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + off := by
            rw [u64_add_ofNat_toNat_noWrap (by rw [hPD]; omega), hPD]
          apply hD x (by unfold inSpanNat at hx ⊢; rw [ho] at hx; rw [hOr, hDSz0]; have : DexOff.size.toNat = 208 := rfl; omega)
          intro heq; subst heq; intro hin
          have h136 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + DexOff.nextMarketId).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 136 := by
            rw [u64_add_toNat_noWrap (by rw [hPD]; have : DexOff.nextMarketId.toNat = 136 := rfl; omega), hPD]; rfl
          unfold inSpanNat at hx hin; rw [ho] at hx; rw [h136] at hin; omega
        have hU32Eq : ∀ (off : UInt64), off.toNat + 4 ≤ 208 → (off.toNat + 4 ≤ 136 ∨ 144 ≤ off.toNat) →
            sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) =
            sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) := fun off hf hd => by
          have ho : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + off.toNat := by
            rw [u64_add_toNat_noWrap (by rw [hPD]; omega), hPD]
          exact readU32_eq_of_mem_agree (by rw [ho]; omega) (by rw [ho]; omega) fun x _ hx =>
            hNotNMOff off.toNat 4 hf hd x (by simpa [UInt64.ofNat_toNat] using hx)
        have hU64Eq : ∀ (off : UInt64), off.toNat + 8 ≤ 208 → (off.toNat + 8 ≤ 136 ∨ 144 ≤ off.toNat) →
            sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) =
            sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) := fun off hf hd => by
          have ho : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + off.toNat := by
            rw [u64_add_toNat_noWrap (by rw [hPD]; omega), hPD]
          exact readU64_eq_of_memEqRange (by rw [ho]; omega) fun x hx =>
            hNotNMOff off.toNat 8 hf hd x (by unfold inSpan at hx; unfold inSpanNat; rw [UInt64.ofNat_toNat]; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, hx.2⟩)
        have hPkEq : ∀ (off : UInt64), off.toNat + 32 ≤ 136 →
            UserSecurity.readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) =
            UserSecurity.readPubkey sPre (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) := fun off hf => by
          unfold UserSecurity.readPubkey
          rw [hU64Eq off (by omega) (Or.inl (by omega)),
              u64_add_assoc, hU64Eq (off + 8) (by rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega)
                (Or.inl (by rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega)),
              u64_add_assoc, hU64Eq (off + 16) (by rw [u64_add_toNat_noWrap (by have : (16 : UInt64).toNat = 16 := rfl; omega)]; have : (16 : UInt64).toNat = 16 := rfl; omega)
                (Or.inl (by rw [u64_add_toNat_noWrap (by have : (16 : UInt64).toNat = 16 := rfl; omega)]; have : (16 : UInt64).toNat = 16 := rfl; omega)),
              u64_add_assoc, hU64Eq (off + 24) (by rw [u64_add_toNat_noWrap (by have : (24 : UInt64).toNat = 24 := rfl; omega)]; have : (24 : UInt64).toNat = 24 := rfl; omega)
                (Or.inl (by rw [u64_add_toNat_noWrap (by have : (24 : UInt64).toNat = 24 := rfl; omega)]; have : (24 : UInt64).toNat = 24 := rfl; omega))]
        refine ⟨hO, hL, ⟨hU32Eq DexOff.magic (by decide) (by left; decide),
          hPkEq DexOff.quoteMint (by decide), hPkEq DexOff.vaultPda (by decide), hPkEq DexOff.feeVault (by decide),
          hU64Eq DexOff.vaultBalance (by decide) (by right; decide)⟩, ?_⟩
        unfold UserSecurity.dexFiveSum
        rw [hU64Eq DexOff.totalCapital (by decide) (by right; decide),
            hU64Eq DexOff.totalInsurance (by decide) (by right; decide),
            hU64Eq DexOff.totalResidual (by decide) (by right; decide),
            hU64Eq DexOff.totalSurplus (by decide) (by right; decide),
            hU64Eq DexOff.totalRewards (by decide) (by right; decide)]
  have hPercUnch : ∀ (k : Pubkey) (old : ChainAcct), c.accts k = some old →
      old.owner = df.percProgId →
      old.data.size ≠ DexOff.size.toNat →
      (old.data.size = MktOff.size.toNat → byteArrayReadU32 old.data 0 ≠ 0) →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data := fun k old hOld hOwn hNeDSz hMagNe0 => by
    obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k old hB hOld
      fun j hj hkj hnd => by
        have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
        have hNeM : j ≠ jm := fun h => by
          subst h; have hSzM : old.data.size = MktOff.size.toNat := by rw [← hOr]; exact hMSz
          have hM := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd 0 (by rw [hOr, hSzM]; decide)
          dsimp only at hM; rw [hOr, show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at hM; exact hMagNe0 hSzM (hM.symm.trans hMMag0)
        have hNT := hPercNeTok j hj hnd (by rw [hOr]; exact hOwn)
        have ⟨a1, a2, a3⟩ := hOutOf3 j hj hnd hNeM (fun hcf => (hNT hcf).1) (fun hcf => (hNT hcf).2)
        refine ⟨a1, a2, fun x hx => a3 x (by rw [hOr]; exact hx) fun hEqD => ?_⟩
        subst hEqD; rw [hOr] at hDSz; exact absurd hDSz hNeDSz
    exact ⟨a', hA', hO, hD⟩
  obtain ⟨pA, hPEq, hPOwn, hPSz0, hPMag, hPDex, hPOwner, hPMc, hPLegs⟩ := hUsr0
  obtain ⟨pA', hP', hPO, hPD⟩ := hPercUnch pKey pA hPEq hPOwn (by rw [hPSz0]; decide) (fun h => by rw [hPSz0] at h; exact absurd h (by decide))
  obtain ⟨mA, hMEq, hMOwn, hMSz0, hMMag, hMDex, hMSt, hMfb, hMIns, hMSh⟩ := hMkt0
  obtain ⟨mA', hM', hMO, hMD⟩ := hPercUnch mKey mA hMEq hMOwn (by rw [hMSz0]; decide) (fun _ => by rw [show (0 : Nat) = MktOff.magic.toNat from rfl, hMMag]; decide)
  obtain ⟨rA, hREq, hROwn, hRSz0, hRMag, hROwner, hRMkt⟩ := hRec0
  obtain ⟨rA', hR', hRO, hRD⟩ := hPercUnch rKey rA hREq hROwn (by rw [hRSz0]; decide) (fun h => by rw [hRSz0] at h; exact absurd h (by decide))
  have hRew' : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hRew0 fun k j hj hkj hnd _ hOwn hSz hMag => by
      by_cases hEqM : j = jm
      · subst hEqM
        have hNB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1
        have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
        have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
        have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 :=
          u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
        have hLenEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = UInt64.ofNat MktOff.size.toNat := by
          have hStepL : ∀ x, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) 8 x → sPost.mem x = sPre.mem x := fun x hx => by
            have hxN : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x := by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, hx.2⟩
            have hb := hNB x (Or.inr hxN)
            have hNotM : ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) MktOff.size.toNat x := by rw [← hMSz]; exact hb.2.2.2.1
            have hNotNM : ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.nextMarketId) 8 x := by
              have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
              have hPDd := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) (by omega)
              have h136 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.nextMarketId).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd).toNat + 88 + 136 := by
                rw [u64_add_toNat_noWrap (by rw [hPDd]; have : DexOff.nextMarketId.toNat = 136 := rfl; omega), hPDd]; rfl
              intro hin; unfold inSpanNat at hin; rw [h136] at hin
              by_cases hEqD : j = jd
              · subst hEqD; omega
              · have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hjd hEqD hnd hndD; rcases hD with d | d <;> omega
            by_cases hcf : cf = 0
            · exact hCf0 hcf x hb.1 hNotNM hNotM
            · have hNeCT : j ≠ jct := fun h => by subst h; exact df.percProgNeSpl (hMOwnP.symm.trans (hCfNe0 hcf).1)
              have hNeFV : j ≠ jfv := fun h => by subst h; exact df.percProgNeSpl (hMOwnP.symm.trans (hCfNe0 hcf).2.1)
              have hNotCT' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjct hNeCT hnd hndCT x (by omega) (by omega)).2.2.1
              have hNotFV' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjfv hNeFV hnd hndFV x (by omega) (by omega)).2.2.1
              exact (hCfNe0 hcf).2.2.2.2.2.2.1 x hb.1 hNotNM hNotM hNotCT' hNotFV'
          rw [readU64_eq_of_memEqRange (by rw [hP80]; omega) hStepL, hI.2.2.2.2.2.2.1, hMSz]
        unfold readChainAcctFromSlot; dsimp only
        rw [hLenEq, show (UInt64.ofNat MktOff.size.toNat).toNat = MktOff.size.toNat from rfl]
        rw [byteArrayReadU64_readByteArray sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) MktOff.size.toNat MktOff.rewardBps.toNat (by decide) (by have : MktOff.size.toNat = 416 := rfl; have : MktOff.rewardBps.toNat = 352 := rfl; rw [hPD]; rw [hMSz] at hI; omega)]
        simpa [UInt64.ofNat_toNat] using hRewPost
      · by_cases hEqD : j = jd
        · subst hEqD
          have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
          have hNT := hPercNeTok j hj hnd (hI.2.2.2.2.1.symm.trans hDOwnP)
          have ⟨_, hL, _⟩ := hOutOf3 j hj hnd hEqM (fun hcf => (hNT hcf).1) (fun hcf => (hNT hcf).2)
          have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 :=
            u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
          have hLenEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = UInt64.ofNat DexOff.size.toNat := by
            rw [readU64_eq_of_memEqRange (by rw [hP80]; omega) fun x hx => hL x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, hx.2⟩), hI.2.2.2.2.2.2.1, hDSz]
          unfold readChainAcctFromSlot at hSz; dsimp only at hSz; rw [ChainCommit.readByteArray_size, hLenEq] at hSz; exact absurd hSz (by decide)
        · by_cases hTok : (cf ≠ 0 ∧ j = jct) ∨ (cf ≠ 0 ∧ j = jfv)
          · exfalso
            rcases hTok with ⟨hcf, rfl⟩ | ⟨hcf, rfl⟩
            · exact df.percProgNeSpl (hOwn.symm.trans (hCfNe0 hcf).2.2.1)
            · exact df.percProgNeSpl (hOwn.symm.trans (hCfNe0 hcf).2.2.2.1)
          · have hNotCT : cf ≠ 0 → j ≠ jct := fun hcf h => hTok (Or.inl ⟨hcf, h⟩)
            have hNotFV : cf ≠ 0 → j ≠ jfv := fun hcf h => hTok (Or.inr ⟨hcf, h⟩)
            have ⟨hO, hL, hD⟩ := hOutOf3 j hj hnd hEqM hNotCT hNotFV
            exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hRew0 k j hj hkj hnd
              ⟨hO, hL, fun x hx => hD x (by rw [hkj]; exact hx) (fun h => absurd h hEqD)⟩ hOwn hSz hMag
  have hCapEq : chainPflCapital (commitTx c metas signers sPost) pKey = chainPflCapital c pKey := by
    unfold chainPflCapital Chain.acctOrEmpty; rw [hP', hPEq, hPD]
  have hInsEq : chainMktInsurance (commitTx c metas signers sPost) mKey = chainMktInsurance c mKey := by
    unfold chainMktInsurance Chain.acctOrEmpty; rw [hM', hMEq, hMD]
  have hShEq : chainMktTotalInsShares (commitTx c metas signers sPost) mKey = chainMktTotalInsShares c mKey := by
    unfold chainMktTotalInsShares Chain.acctOrEmpty; rw [hM', hMEq, hMD]
  have hRecShEq : chainInsReceiptShares (commitTx c metas signers sPost) rKey = chainInsReceiptShares c rKey := by
    unfold chainInsReceiptShares Chain.acctOrEmpty; rw [hR', hREq, hRD]
  exact ⟨⟨hDex',
    ⟨pA', hP', hPO.trans hPOwn, by rw [hPD]; exact hPSz0, by rw [hPD]; exact hPMag,
      by rw [hPD]; exact hPDex, by rw [hPD]; exact hPOwner, by rw [hPD]; exact hPMc, by rw [hPD]; exact hPLegs⟩,
    ⟨mA', hM', hMO.trans hMOwn, by rw [hMD]; exact hMSz0, by rw [hMD]; exact hMMag,
      by rw [hMD]; exact hMDex, by rw [hMD]; exact hMSt, by rw [hMD]; exact hMfb, by rw [hMD]; exact hMIns, by rw [hMD]; exact hMSh⟩,
    ⟨rA', hR', hRO.trans hROwn, by rw [hRD]; exact hRSz0, by rw [hRD]; exact hRMag,
      by rw [hRD]; exact hROwner, by rw [hRD]; exact hRMkt⟩,
    hRew'⟩,
    by rw [hCapEq]; exact Nat.le_refl _,
    by rw [hInsEq, hShEq]; exact Nat.le_refl _,
    hRecShEq⟩

/-! ### Tiny `parseStrict{1,2,3,4}` & `resolveDup` nonDup extractors -/

private theorem parseStrict1_nonDup {input err : UInt64} {a0 : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState}
    (h : parseStrict1 input err s = .ok (a0, ix, progId) s) :
    s.mem a0 = ABI.nonDupMarker := by
  unfold parseStrict1 at h
  obtain ⟨⟨_, _, _⟩, s1, _, k1⟩ := bind_ok_elim h
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [AccountView.requireNonDup_ok_iff] at h2; rcases h2 with ⟨nd0, rfl⟩
  cases k2; exact nd0

private theorem parseStrict2_nonDup {input err : UInt64} {a0 a1 : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState}
    (h : parseStrict2 input err s = .ok (a0, a1, ix, progId) s) :
    s.mem a0 = ABI.nonDupMarker ∧ s.mem a1 = ABI.nonDupMarker := by
  unfold parseStrict2 at h
  obtain ⟨⟨_, _, _, _⟩, s1, _, k1⟩ := bind_ok_elim h
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [AccountView.requireNonDup_ok_iff] at h2; rcases h2 with ⟨nd0, rfl⟩
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [AccountView.requireNonDup_ok_iff] at h3; rcases h3 with ⟨nd1, rfl⟩
  cases k3; exact ⟨nd0, nd1⟩

private theorem parseStrict3_nonDup {input err : UInt64} {a0 a1 a2 : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState}
    (h : parseStrict3 input err s = .ok (a0, a1, a2, ix, progId) s) :
    s.mem a0 = ABI.nonDupMarker ∧ s.mem a1 = ABI.nonDupMarker ∧ s.mem a2 = ABI.nonDupMarker := by
  unfold parseStrict3 at h
  obtain ⟨⟨_, _, _, _, _⟩, s1, _, k1⟩ := bind_ok_elim h
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [AccountView.requireNonDup_ok_iff] at h2; rcases h2 with ⟨nd0, rfl⟩
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [AccountView.requireNonDup_ok_iff] at h3; rcases h3 with ⟨nd1, rfl⟩
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; rw [AccountView.requireNonDup_ok_iff] at h4; rcases h4 with ⟨nd2, rfl⟩
  cases k4; exact ⟨nd0, nd1, nd2⟩

private theorem parseStrict4_nonDup {input err : UInt64} {a0 a1 a2 a3 : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState}
    (h : parseStrict4 input err s = .ok (a0, a1, a2, a3, ix, progId) s) :
    s.mem a0 = ABI.nonDupMarker ∧ s.mem a1 = ABI.nonDupMarker ∧
    s.mem a2 = ABI.nonDupMarker ∧ s.mem a3 = ABI.nonDupMarker := by
  unfold parseStrict4 at h
  obtain ⟨⟨_, _, _, _, _, _⟩, s1, _, k1⟩ := bind_ok_elim h
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [AccountView.requireNonDup_ok_iff] at h2; rcases h2 with ⟨nd0, rfl⟩
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [AccountView.requireNonDup_ok_iff] at h3; rcases h3 with ⟨nd1, rfl⟩
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; rw [AccountView.requireNonDup_ok_iff] at h4; rcases h4 with ⟨nd2, rfl⟩
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; rw [AccountView.requireNonDup_ok_iff] at h5; rcases h5 with ⟨nd3, rfl⟩
  cases k5; exact ⟨nd0, nd1, nd2, nd3⟩

private theorem resolveDup_nonDup {raw prev res : AccountView} {idx : UInt8} {err : UInt64} {s : SvmState}
    (_hPrev : s.mem prev = ABI.nonDupMarker)
    (h : AccountView.resolveDup raw idx prev err s = .ok res s) :
    (res = raw ∧ s.mem res = ABI.nonDupMarker) ∨ res = prev := by
  unfold AccountView.resolveDup at h
  obtain ⟨b, s1, hb, kb⟩ := bind_ok_elim h
  have ⟨hbv, hs1⟩ := UserSecurity.rawLoadU8_ok_pure hb; subst s1; rw [hbv] at kb
  by_cases hnd : (s.readU8 raw == ABI.nonDupMarker) = true
  · simp only [hnd, ↓reduceIte] at kb; cases kb; exact Or.inl ⟨rfl, beq_iff_eq.mp hnd⟩
  · simp only [hnd, Bool.false_eq_true, ↓reduceIte] at kb
    obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim kb; have ⟨_, hs2⟩ := UserSecurity.require_ok_elim h2; subst s2
    cases k2; exact Or.inr rfl

/-- Helper: single-market-only mutation (Op 4 `UpdateOracle`, Op 14 `StartWindDown`) preserving
    `MktInsPres`, `magic`, `dex`, `rewardBps`, `status ≠ STATUS_TOMBSTONED`, and all memory outside `mkt.data`. -/
private theorem chainStepOk_of_mkt_only
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    {jm : Nat} (hjm : jm < metas.length)
    (hndM : ((txAccSpecs c metas signers)[jm]'(by rw [txAccSpecs_length]; exact hjm)).isDup = false)
    (hMSz : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat)
    (hMag' : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.magic) =
      (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.magic))
    (hDex' : UserSecurity.readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.dex) =
      UserSecurity.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.dex))
    (hSt' : sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.status) ≠ STATUS_TOMBSTONED)
    (hRew' : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.rewardBps) =
      (serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.rewardBps))
    (hInsPres : UserSecurity.MktInsPres (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))
      (serializeTx c metas signers ix df.percProgId) sPost)
    (hFrame : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.size x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hMSzU : UInt64.ofNat (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size := by rw [hMSz]; rfl
  have hHdrUnch : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) := fun j hj hnd => by
    have hNB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1
    have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) →
        sPost.mem x = sPre.mem x := fun x hx => by
      have hb := hNB x hx
      apply hFrame x hb.1
      by_cases h : j = jm
      · subst h; rw [← hMSzU]; exact hb.2.2.2.2.1
      · rw [← hMSzU]; exact (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm h hnd hndM x (by omega) (by omega)).2.1
    exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
  have hUnchNe : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ jm →
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        sPost.mem x = sPre.mem x) := fun j hj hnd hne => by
    have ⟨hO, hL⟩ := hHdrUnch j hj hnd
    have hDB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2
    refine ⟨hO, hL, fun x hx => ?_⟩
    have hb := hDB x hx
    exact hFrame x hb.1 (by rw [← hMSzU]; exact (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm hne hnd hndM x (by omega) (by omega)).2.1)
  have hUnchBySize : ∀ (k : Pubkey) (old : ChainAcct), c.accts k = some old → old.data.size ≠ MktOff.size.toNat →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data := fun k old hOld hNeSz => by
    obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k old hB hOld
      fun j hj hkj hnd => by
        have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
        have hne : j ≠ jm := fun h => by subst h; rw [hOr] at hMSz; exact hNeSz hMSz
        have ⟨a1, a2, a3⟩ := hUnchNe j hj hnd hne
        exact ⟨a1, a2, fun x hx => a3 x (by rw [hOr]; exact hx)⟩
    exact ⟨a', hA', hO, hD⟩
  obtain ⟨hDex0, hUsr0, hMkt0, hRec0, hRew0⟩ := hInv
  obtain ⟨dexA, vA, hVpEq, hDAcc, hVAcc, hDOwn, hDSz0, hDMag, hDVp, hVInit, hVOwn, hVDel, hVNat, hFive, hBacked⟩ := hDex0
  obtain ⟨dexA', hD', hDO, hDD⟩ := hUnchBySize df.dexKey dexA hDAcc (by rw [hDSz0]; decide)
  obtain ⟨vA', hV', hVO, hVD⟩ := hUnchBySize df.vaultTokKey vA hVAcc (by rw [hVInit.2.1]; decide)
  obtain ⟨pA, hPEq, hPOwn, hPSz0, hPMag, hPDex, hPOwner, hPMc, hPLegs⟩ := hUsr0
  obtain ⟨pA', hP', hPO, hPD⟩ := hUnchBySize pKey pA hPEq (by rw [hPSz0]; decide)
  obtain ⟨rA, hREq, hROwn, hRSz0, hRMag, hROwner, hRMkt⟩ := hRec0
  obtain ⟨rA', hR', hRO, hRD⟩ := hUnchBySize rKey rA hREq (by rw [hRSz0]; decide)
  have ⟨hMkt', hNav⟩ := commitTx_mkt_ins_of_pres df c metas signers ix sPost mKey hB hMkt0 fun j hj hkj hnd _ => by
    obtain ⟨mA, hMEq, _, hMSz0, hMMag, hMDex, hMSt, _, _, _⟩ := hMkt0
    have hOr : c.acctOrEmpty (metas[j]'hj).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hMEq]
    have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
    have hPreMag : sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.magic) = MAGIC_MARKET := by
      have h := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd MktOff.magic.toNat (by rw [hOr, hMSz0]; decide)
      rw [hOr] at h; simpa [UInt64.ofNat_toNat] using h.trans hMMag
    have hPreDex : LeanSVM.Verify.readPubkey sPre (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.dex) = df.dexKey := by
      have h := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hj hnd MktOff.dex.toNat (by rw [hOr, hMSz0]; decide)
      rw [hOr] at h; simpa [UInt64.ofNat_toNat] using h.trans hMDex
    have hPreSt : sPre.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.status) ≠ STATUS_TOMBSTONED := by
      have h := hI.2.2.2.2.2.2.2.2 MktOff.status.toNat (by rw [hOr, hMSz0]; decide)
      rw [hOr, show UInt64.ofNat MktOff.status.toNat = MktOff.status from rfl] at h; rw [h]; exact hMSt
    by_cases hEqM : j = jm
    · subst hEqM; have ⟨hO, hL⟩ := hHdrUnch j hj hnd
      exact ⟨hO, hL, hMag'.trans hPreMag, (readPubkey_eq_of_user hDex').trans hPreDex, hSt', hInsPres⟩
    · have ⟨hO, hL, hD⟩ := hUnchNe j hj hnd hEqM
      have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
      have h416a : MktOff.size.toNat = 416 := rfl
      have hU64Eq : ∀ (off : UInt64), off.toNat + 8 ≤ MktOff.size.toNat →
          sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) =
          sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) := fun off hf => by
        have ho : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + off.toNat := by
          rw [u64_add_toNat_noWrap (by rw [hPD]; omega), hPD]
        exact readU64_eq_of_memEqRange (by rw [ho]; omega) fun x hx =>
          hD x (by unfold inSpan at hx; unfold inSpanNat; rw [ho] at hx; rw [hOr, hMSz0]; have : (8 : UInt64).toNat = 8 := rfl; omega)
      have h416 : MktOff.size.toNat = 416 := rfl
      have hMag0 : MktOff.magic.toNat = 0 := rfl
      have hDex16 : MktOff.dex.toNat = 16 := rfl
      rw [hOr, hMSz0] at hI
      have hU32Mag : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.magic) = MAGIC_MARKET := by
        rw [readU32_eq_of_mem_agree (by rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.magic.toNat = 0 := rfl; omega), hPD]; omega)
            (by rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.magic.toNat = 0 := rfl; omega), hPD]; omega)
            fun x _ hx => hD x (by unfold inSpanNat at hx ⊢; rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.magic.toNat = 0 := rfl; omega), hPD] at hx; rw [hOr, hMSz0]; omega)]
        exact hPreMag
      have hPkDex : LeanSVM.Verify.readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.dex) = df.dexKey := by
        have ho : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.dex).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + MktOff.dex.toNat := by
          rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.dex.toNat = 16 := rfl; omega), hPD]
        rw [readPubkey_eq_of_mem_agree (by rw [ho]; omega) (by rw [ho]; omega) fun x _ hx =>
          hD x (by unfold inSpanNat at hx ⊢; rw [ho] at hx; rw [hOr, hMSz0]; have : MktOff.dex.toNat = 16 := rfl; omega)]
        exact hPreDex
      have hStEq : sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.status) =
          sPre.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.status) := by
        have ho : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.status).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 4 := by
          rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.status.toNat = 4 := rfl; omega), hPD]; rfl
        exact hD _ (by unfold inSpanNat; rw [ho, hOr, hMSz0]; omega)
      have hMfbEq : sPost.readU16 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.maxFrontBps) =
          sPre.readU16 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.maxFrontBps) := by
        have h6 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.maxFrontBps).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 6 := by
          rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.maxFrontBps.toNat = 6 := rfl; omega), hPD]; rfl
        have h7 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.maxFrontBps + 1).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 7 := by
          rw [u64_add_toNat_noWrap (by rw [h6]; have : (1 : UInt64).toNat = 1 := rfl; omega), h6]; rfl
        unfold SvmState.readU16
        rw [hD _ (by unfold inSpanNat; rw [h6, hOr, hMSz0]; omega), hD _ (by unfold inSpanNat; rw [h7, hOr, hMSz0]; omega)]
      exact ⟨hO, hL, hU32Mag, hPkDex, by rw [hStEq]; exact hPreSt,
        hMfbEq, hU64Eq MktOff.totalInsShares (by decide),
        fun _ _ => by unfold UserSecurity.mktIns; rw [hU64Eq MktOff.insurance (by decide)]; exact Nat.le_refl _⟩
  have hRewOut : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hRew0 fun k j hj hkj hnd hWrt hOwn hSz hMag => by
      by_cases hEqM : j = jm
      · subst hEqM
        have ⟨hO, hL⟩ := hHdrUnch j hj hnd
        cases hC : c.accts k with
        | none =>
          have hEmp : (c.acctOrEmpty (metas[j]'hj).key).data.size = 0 := by unfold Chain.acctOrEmpty; rw [hkj, hC]; rfl
          rw [hMSz] at hEmp; exact absurd hEmp (by decide)
        | some old =>
          have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hC]
          obtain ⟨a', hA', hAOwn, _, _, _, hAU32, hAU64, _⟩ :=
            commitTx_writable_slot_read c metas signers ix df.percProgId sPost k old hB hC j hj hkj hnd hWrt hO hL
          have hA'Eq : a' = readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable := by
            obtain ⟨j', hj', hkj', hnd', hc'⟩ := commitTx_writable_slot c metas signers sPost hWrt
            have hjj : j' = j := if h : j' = j then h else absurd (hkj'.trans hkj.symm) (txAccSpecs_nonDup_key_ne c metas signers hj' hj h hnd' hnd)
            subst j'; rw [hc'] at hA'; cases hA'; rfl
          rw [← hA'Eq] at hOwn hSz hMag ⊢
          have hOldSz : old.data.size = MktOff.size.toNat := by rw [← hOr]; exact hMSz
          have hPreMag : byteArrayReadU32 old.data MktOff.magic.toNat = MAGIC_MARKET := by
            rw [hAU32 MktOff.magic.toNat (by rw [hOldSz]; decide), UInt64.ofNat_toNat, hMag'] at hMag
            have h := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd MktOff.magic.toNat (by rw [hOr, hOldSz]; decide)
            rw [hOr] at h; rw [← h, UInt64.ofNat_toNat]; exact hMag
          have hPreRew := hRew0 k old hC (hAOwn.symm.trans hOwn) hOldSz hPreMag
          rw [hAU64 MktOff.rewardBps.toNat (by rw [hOldSz]; decide), UInt64.ofNat_toNat, hRew']
          have h := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hj hnd MktOff.rewardBps.toNat (by rw [hOr, hOldSz]; decide)
          rw [hOr] at h; rw [show sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.rewardBps) =
            byteArrayReadU64 old.data MktOff.rewardBps.toNat by simpa [UInt64.ofNat_toNat] using h]
          exact hPreRew
      · have hM := hUnchNe j hj hnd hEqM
        exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hRew0 k j hj hkj hnd
          ⟨hM.1, hM.2.1, fun x hx => hM.2.2 x (by rw [hkj]; exact hx)⟩ hOwn hSz hMag
  have hCapEq : chainPflCapital (commitTx c metas signers sPost) pKey = chainPflCapital c pKey := by
    unfold chainPflCapital Chain.acctOrEmpty; rw [hP', hPEq, hPD]
  have hRecShEq : chainInsReceiptShares (commitTx c metas signers sPost) rKey = chainInsReceiptShares c rKey := by
    unfold chainInsReceiptShares Chain.acctOrEmpty; rw [hR', hREq, hRD]
  exact ⟨⟨⟨dexA', vA', hVpEq, hD', hV', hDO.trans hDOwn, by rw [hDD]; exact hDSz0, by rw [hDD]; exact hDMag,
      by rw [hDD]; exact hDVp, ⟨hVO.trans hVInit.1, by rw [hVD]; exact hVInit.2.1, by unfold ChainAcct.splState; rw [hVD]; exact hVInit.2.2⟩,
      by unfold ChainAcct.splOwner; rw [hVD]; exact hVOwn, by unfold ChainAcct.splDelegateOpt; rw [hVD]; exact hVDel,
      by unfold ChainAcct.splIsNative; rw [hVD]; exact hVNat, by rw [hDD]; exact hFive, by unfold ChainAcct.splAmount; rw [hDD, hVD]; exact hBacked⟩,
    ⟨pA', hP', hPO.trans hPOwn, by rw [hPD]; exact hPSz0, by rw [hPD]; exact hPMag,
      by rw [hPD]; exact hPDex, by rw [hPD]; exact hPOwner, by rw [hPD]; exact hPMc, by rw [hPD]; exact hPLegs⟩,
    hMkt',
    ⟨rA', hR', hRO.trans hROwn, by rw [hRD]; exact hRSz0, by rw [hRD]; exact hRMag,
      by rw [hRD]; exact hROwner, by rw [hRD]; exact hRMkt⟩,
    hRewOut⟩,
    by rw [hCapEq]; exact Nat.le_refl _, hNav, hRecShEq⟩

/-- **Op 4 (`UpdateOracle`)** on `serializeTx` → `commitTx`. -/
theorem targetTx_op4_ok
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨mkt, _, _, _, hP2, _, _, hMLen, _, hMAct, _, hBody⟩ :=
    UserSecurity.compiled_op4_updateOracle_spec_ext (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨n, h0, _, hRM, _⟩ := UserSecurity.parseStrict2_reach hP2
  have ⟨ndM, _⟩ := parseStrict2_nonDup hP2
  obtain ⟨jm, hjm, hMEq, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  have hndM := hndMFn ndM; subst hMEq
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hVB := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide)
  obtain ⟨hMeta, _, _, _, _, _, hFrame, hPres⟩ := hBody hVB
  exact chainStepOk_of_mkt_only df c metas signers ix sPost hB hInv hjm hndM hMSz
    hMeta.1 hMeta.2.2.1 (by rw [show sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.status) =
      (serializeTx c metas signers ix df.percProgId).mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.status) from hMeta.2.1, hMAct]; decide)
    hMeta.2.2.2 hPres hFrame

/-- **Op 5 (`InitPortfolio`)** direct `CpiFreeSpec` frame (works even when `owner = pfl`!). -/
private theorem op5_initPortfolio_frame_direct
    {sPre sPost : SvmState} {input : Ptr}
    (hSpHi : sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed sPre input)
    (hCall : Program.handleInitPortfolio input sPre = .ok () sPost) :
    ∃ (dex pfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (owner : AccountView),
      parseStrict3 input PErr.aliasedAccounts sPre = .ok (dex, pfl, owner, ix, progId) sPre ∧
      sPre.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      sPre.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
      sPre.readU32 (AccountView.dataPtr pfl + PflOff.magic) = 0 ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpanNat (AccountView.dataPtr dex + DexOff.nextPortfolioId) 8 x →
        ¬ inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x →
        sPost.mem x = sPre.mem x) := by
  unfold Program.handleInitPortfolio at hCall
  obtain ⟨⟨dex, pfl, owner, ix, progId⟩, s1, hP3, k1⟩ := bind_ok_elim hCall
  have hs1 : s1 = sPre := UserSecurity.parseStrict3_ok_pure hP3; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1
  have ⟨hs2, _⟩ := UserSecurity.requireSigner_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2
  have hs3 := UserSecurity.requireWritable_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3
  have ⟨hs4, _, hDLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4
  have ⟨hs5, _, hPLen, hPMag0⟩ := UserSecurity.checkFreshAccount_ok_pure h5; subst s5
  obtain ⟨n, h0, _, _, hRD, hRP, _⟩ := UserSecurity.parseStrict3_reach hP3
  have ⟨ndD, ndP, _⟩ := parseStrict3_nonDup hP3
  have hBndD := (hWf n _ _ _ h0).1 dex hRD ndD
  have hBndP := (hWf n _ _ _ h0).1 pfl hRP ndP
  rw [hDLen] at hBndD; rw [hPLen] at hBndP
  have hDD := dataPtr_toNat (a := dex) (by have : DexOff.size.toNat = 208 := rfl; omega)
  have hPD := dataPtr_toNat (a := pfl) (by have : PflOff.size.toNat = 976 := rfl; omega)
  have hDNext := u64_add_toNat_noWrap (a := AccountView.dataPtr dex) (b := DexOff.nextPortfolioId)
    (by have : DexOff.size.toNat = 208 := rfl; have : DexOff.nextPortfolioId.toNat = 144 := rfl; omega)
  let R (x : UInt64) : Prop :=
    inSpanNat (AccountView.dataPtr dex + DexOff.nextPortfolioId) 8 x ∨
    inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x
  have hCfs : ChainOpSwap.CpiFreeSpec R 0 (do
      let dData := AccountView.dataPtr dex
      let pid ← loadU64 dData DexOff.nextPortfolioId
      storeU64 dData DexOff.nextPortfolioId (← checkedAdd64 pid 1)
      let fData := AccountView.dataPtr pfl
      Program.zeroWordsLoop fData 0 (PflOff.size >>> 3)
      storeU32 fData PflOff.magic MAGIC_PORTFOLIO
      storeU8  fData PflOff.legCount 0
      storeU64 fData PflOff.portfolioId pid
      pubkeyCopy (fData + PflOff.dex)   (AccountView.keyPtr dex)
      pubkeyCopy (fData + PflOff.owner) (AccountView.keyPtr owner)) :=
    ChainOpSwap.cfs_bind0 (ChainOpSwap.cfs_loadU64 _ _) fun pid =>
    ChainOpSwap.cfs_bind0 (ChainOpSwap.cfs_checkedAdd64 _ _) fun pid1 =>
    ChainOpSwap.cfs_bind0 (ChainOpSwap.cfs_rawStoreU64 (AccountView.dataPtr dex + DexOff.nextPortfolioId) pid1
      (by rw [hDNext, hDD]; have : DexOff.nextPortfolioId.toNat = 144 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)
      (fun x _ hx => Or.inl hx)) fun _ =>
    ChainOpSwap.cfs_bind0 (ChainOpSwap.cfs_zeroWordsLoop_in (sz := PflOff.size.toNat)
      (by rw [hPD]; have : PflOff.size.toNat = 976 := rfl; omega) (fun x hx => Or.inr hx)
      (PflOff.size >>> 3).toNat 0 (PflOff.size >>> 3) rfl (by decide)) fun _ =>
    ChainOpSwap.cfs_bind0 (ChainOpSwap.cfs_storeU32_in (sz := PflOff.size.toNat)
      (by rw [hPD]; have : PflOff.size.toNat = 976 := rfl; omega) (by decide) (fun x hx => Or.inr hx)) fun _ =>
    ChainOpSwap.cfs_bind0 (ChainOpSwap.cfs_storeU8_in (sz := PflOff.size.toNat)
      (by rw [hPD]; have : PflOff.size.toNat = 976 := rfl; omega) (by decide) (fun x hx => Or.inr hx)) fun _ =>
    ChainOpSwap.cfs_bind0 (ChainOpSwap.cfs_storeU64_in (sz := PflOff.size.toNat)
      (by rw [hPD]; have : PflOff.size.toNat = 976 := rfl; omega) (by decide) (fun x hx => Or.inr hx)) fun _ =>
    ChainOpSwap.cfs_bind0 (ChainOpSwap.cfs_pubkeyCopy_in (sz := PflOff.size.toNat)
      (by rw [hPD]; have : PflOff.size.toNat = 976 := rfl; omega) (by decide) (fun x hx => Or.inr hx)) fun _ =>
    ChainOpSwap.cfs_pubkeyCopy_in (sz := PflOff.size.toNat)
      (by rw [hPD]; have : PflOff.size.toNat = 976 := rfl; omega) (by decide) (fun x hx => Or.inr hx)
  have hRes := hCfs.2 sPre () sPost (Nat.zero_le _) hSpHi k5
  exact ⟨dex, pfl, ix, progId, owner, hP3, hDLen, hPLen, by rwa [show PflOff.magic = 0 from rfl, u64_add_0],
    fun x hx hNotD hNotP => hRes.2.2.2.2 x hx (fun h => h.elim hNotD hNotP)⟩

/-- **Op 5 (`InitPortfolio`)** on `serializeTx` → `commitTx`. -/
theorem targetTx_op5_ok
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleInitPortfolio ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨dex, pfl, _, _, _, hP3, hDLen, hPLen, hPMag0, hFrame⟩ := op5_initPortfolio_frame_direct (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨n, h0, _, _, hRD, hRP, _⟩ := UserSecurity.parseStrict3_reach hP3
  have ⟨ndD, ndP, _⟩ := parseStrict3_nonDup hP3
  obtain ⟨jd, hjd, hDEq, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jp, hjp, hPEq, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRP
  have hndD := hndDFn ndD; have hndP := hndPFn ndP
  subst hDEq; subst hPEq
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  have hDNeP : jd ≠ jp := fun h => by subst h; rw [hDSz] at hPSz; exact absurd hPSz (by decide)
  have hID := slotInfo c metas signers ix df.percProgId hB hjd hndD
  have hIP := slotInfo c metas signers ix df.percProgId hB hjp hndP
  have hDD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) (by rw [hDSz] at hID; have : DexOff.size.toNat = 208 := rfl; omega)
  have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) (by rw [hPSz] at hIP; have : PflOff.size.toNat = 976 := rfl; omega)
  have hDNext := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) (b := DexOff.nextPortfolioId)
    (by rw [hDD]; rw [hDSz] at hID; have : DexOff.size.toNat = 208 := rfl; have : DexOff.nextPortfolioId.toNat = 144 := rfl; omega)
  have hNotD_other : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ jd → ∀ x : UInt64,
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat →
        x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size →
        ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.nextPortfolioId) 8 x := fun j hj hnd hne x hlo hhi hIn => by
    have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hjd hne hnd hndD
    rw [hDSz] at hD; unfold inSpanNat at hIn; rw [hDNext, hDD] at hIn
    have : DexOff.size.toNat = 208 := rfl; have : DexOff.nextPortfolioId.toNat = 144 := rfl
    rcases hD with d | d <;> omega
  have hNotP_other : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ jp → ∀ x : UInt64,
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat →
        x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size →
        ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) PflOff.size.toNat x := fun j hj hnd hne x hlo hhi hIn => by
    have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hjp hne hnd hndP
    rw [hPSz] at hD; unfold inSpanNat at hIn; rw [hPD] at hIn
    have : PflOff.size.toNat = 976 := rfl
    rcases hD with d | d <;> omega
  have hUnchOfNe : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ jd → j ≠ jp →
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        sPost.mem x = sPre.mem x) := fun j hj hnd hNeD hNeP => by
    have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · have hb := hNB.1 x (Or.inl hx); exact hFrame x hb.1 (hNotD_other j hj hnd hNeD x (by omega) (by omega)) (hNotP_other j hj hnd hNeP x (by omega) (by omega))
    · have hb := hNB.1 x (Or.inr hx); exact hFrame x hb.1 (hNotD_other j hj hnd hNeD x (by omega) (by omega)) (hNotP_other j hj hnd hNeP x (by omega) (by omega))
    · have hb := hNB.2 x hx; exact hFrame x hb.1 (hNotD_other j hj hnd hNeD x (by omega) (by omega)) (hNotP_other j hj hnd hNeP x (by omega) (by omega))
  have hUnchNe : ∀ (k : Pubkey) (old : ChainAcct), c.accts k = some old →
      (∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
        ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false → j ≠ jd ∧ j ≠ jp) →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data := fun k old hOld hNeBoth => by
    obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k old hB hOld
      fun j hj hkj hnd => by
        have ⟨hNeD, hNeP⟩ := hNeBoth j hj hkj hnd
        have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
        have ⟨a1, a2, a3⟩ := hUnchOfNe j hj hnd hNeD hNeP
        exact ⟨a1, a2, fun x hx => a3 x (by rw [hOr]; exact hx)⟩
    exact ⟨a', hA', hO, hD⟩
  have hUnchBySize : ∀ (k : Pubkey) (old : ChainAcct), c.accts k = some old →
      old.data.size ≠ DexOff.size.toNat → old.data.size ≠ PflOff.size.toNat →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data :=
    fun k old hOld hNeDSz hNePSz => hUnchNe k old hOld fun j hj hkj _ => by
      have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
      exact ⟨fun h => by subst h; rw [hOr] at hDSz; exact hNeDSz hDSz,
             fun h => by subst h; rw [hOr] at hPSz; exact hNePSz hPSz⟩
  have hDex0 := hInv.1
  obtain ⟨hDex0', hUsr0, hMkt0, hRec0, hRew0⟩ := hInv
  obtain ⟨_, vA, _, hDAcc, hVAcc, _, hDSz0, _, _, hVInit, _, _, _, _, _⟩ := hDex0'
  obtain ⟨pA, hPAcc, hPOwn, hPSz0, hPMag, hPDex, hPOwner, hPMCtx, hPLegs⟩ := hUsr0
  obtain ⟨mA, hMAcc, hMOwn, hMSz0, hMMag, hMDex, hMSt, hMFb, hMInsPos, hMShPos⟩ := hMkt0
  obtain ⟨rA, hRAcc, hROwn, hRSz0, hRMag, hROwner, hRMkt⟩ := hRec0
  obtain ⟨vA', hV', hVO, hVD⟩ := hUnchBySize df.vaultTokKey vA hVAcc (by rw [hVInit.2.1]; decide) (by rw [hVInit.2.1]; decide)
  obtain ⟨mA', hM', hMO, hMD⟩ := hUnchBySize mKey mA hMAcc (by rw [hMSz0]; decide) (by rw [hMSz0]; decide)
  obtain ⟨rA', hR', hRO, hRD⟩ := hUnchBySize rKey rA hRAcc (by rw [hRSz0]; decide) (by rw [hRSz0]; decide)
  obtain ⟨pA', hP', hPO, hPD⟩ := hUnchNe pKey pA hPAcc fun j hj hkj hnd => by
    have hOr : c.acctOrEmpty (metas[j]'hj).key = pA := by unfold Chain.acctOrEmpty; rw [hkj, hPAcc]
    refine ⟨fun h => by subst h; rw [hOr] at hDSz; rw [hPSz0] at hDSz; exact absurd hDSz (by decide), fun h => ?_⟩
    subst h
    have hMagP := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd 0 (by rw [hOr, hPSz0]; decide)
    dsimp only at hMagP; rw [hOr, show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at hMagP
    rw [show (0 : Nat) = PflOff.magic.toNat from rfl, hPMag] at hMagP
    rw [show AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) =
        AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + PflOff.magic from (u64_add_0 _).symm] at hMagP
    rw [hPMag0] at hMagP; exact absurd hMagP (by decide)
  have hVault' : ∀ vA1, c.accts df.vaultTokKey = some vA1 →
      ∃ vA', (commitTx c metas signers sPost).accts df.vaultTokKey = some vA' ∧
        vA'.isInitSplTokenV1 ∧ vA'.splOwner = vA1.splOwner ∧
        vA'.splDelegateOpt = vA1.splDelegateOpt ∧ vA'.splIsNative = vA1.splIsNative ∧
        vA1.splAmount.toNat ≤ vA'.splAmount.toNat := fun vA1 hV1 => by
    rw [hVAcc] at hV1; cases hV1
    exact ⟨vA', hV', ⟨hVO.trans hVInit.1, by rw [hVD]; exact hVInit.2.1, by unfold ChainAcct.splState; rw [hVD]; exact hVInit.2.2⟩,
      by unfold ChainAcct.splOwner; rw [hVD], by unfold ChainAcct.splDelegateOpt; rw [hVD],
      by unfold ChainAcct.splIsNative; rw [hVD], by unfold ChainAcct.splAmount; rw [hVD]; exact Nat.le_refl _⟩
  have hDex' : ChainDexConserved df (commitTx c metas signers sPost) :=
    commitTx_dex_conserved_of_fiveSum_eq df c metas signers ix sPost hB hDex0 hVault' fun j hj hkj hnd _ => by
      have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = DexOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hkj, hDAcc]; exact hDSz0
      have hNeP : j ≠ jp := fun h => by subst h; rw [hPSz] at hSzJ; exact absurd hSzJ (by decide)
      have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
      have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
      have h208 : DexOff.size.toNat = 208 := rfl
      have h144 : DexOff.nextPortfolioId.toNat = 144 := rfl
      rw [hSzJ] at hI
      have hPDj := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
      have hAgreeDisj : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat →
          x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + DexOff.size.toNat →
          (x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 144 ∨
           (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 152 ≤ x.toNat) →
          sPost.mem x = sPre.mem x := fun x hxLo h1 h2 hOut144 => by
        have hNotP := hNotP_other j hj hnd hNeP x h1 (by rw [hSzJ]; exact h2)
        apply hFrame x hxLo _ hNotP
        by_cases hEqD : j = jd
        · subst hEqD; unfold inSpanNat; rw [hDNext, hDD]; omega
        · exact hNotD_other j hj hnd hEqD x h1 (by rw [hSzJ]; exact h2)
      have hO : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x := fun x hx => by
        have hb := hNB.1 x (Or.inl hx); exact hAgreeDisj x hb.1 (by omega) (by rw [hSzJ] at hb; omega) (Or.inl (by omega))
      have hL : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x := fun x hx => by
        have hb := hNB.1 x (Or.inr hx); exact hAgreeDisj x hb.1 (by omega) (by rw [hSzJ] at hb; omega) (Or.inl (by omega))
      have hU32Eq : ∀ (off : UInt64), off.toNat + 4 ≤ DexOff.size.toNat →
          (off.toNat + 4 ≤ 144 ∨ 152 ≤ off.toNat) →
          sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) =
          sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) := fun off hf hOut => by
        have ho : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + off.toNat := by
          rw [u64_add_toNat_noWrap (by rw [hPDj]; omega), hPDj]
        exact readU32_eq_of_mem_agree (by rw [ho]; omega) (by rw [ho]; omega) fun x _ hx => by
          unfold inSpanNat at hx; rw [ho] at hx; exact hAgreeDisj x (by omega) (by omega) (by omega) (by rcases hOut with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
      have hU64Eq : ∀ (off : UInt64), off.toNat + 8 ≤ DexOff.size.toNat →
          (off.toNat + 8 ≤ 144 ∨ 152 ≤ off.toNat) →
          sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) =
          sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) := fun off hf hOut => by
        have ho : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + off.toNat := by
          rw [u64_add_toNat_noWrap (by rw [hPDj]; omega), hPDj]
        exact readU64_eq_of_memEqRange (by rw [ho]; omega) fun x hx => by
          unfold inSpan at hx; rw [ho] at hx; have : (8 : UInt64).toNat = 8 := rfl
          exact hAgreeDisj x (by omega) (by omega) (by omega) (by rcases hOut with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
      have hPkEq : ∀ (off : UInt64), off.toNat + 32 ≤ 144 →
          UserSecurity.readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) =
          UserSecurity.readPubkey sPre (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) := fun off hf => by
        unfold UserSecurity.readPubkey
        rw [hU64Eq off (by omega) (Or.inl (by omega)),
            u64_add_assoc, hU64Eq (off + 8) (by rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega) (Or.inl (by rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega)),
            u64_add_assoc, hU64Eq (off + 16) (by rw [u64_add_toNat_noWrap (by have : (16 : UInt64).toNat = 16 := rfl; omega)]; have : (16 : UInt64).toNat = 16 := rfl; omega) (Or.inl (by rw [u64_add_toNat_noWrap (by have : (16 : UInt64).toNat = 16 := rfl; omega)]; have : (16 : UInt64).toNat = 16 := rfl; omega)),
            u64_add_assoc, hU64Eq (off + 24) (by rw [u64_add_toNat_noWrap (by have : (24 : UInt64).toNat = 24 := rfl; omega)]; have : (24 : UInt64).toNat = 24 := rfl; omega) (Or.inl (by rw [u64_add_toNat_noWrap (by have : (24 : UInt64).toNat = 24 := rfl; omega)]; have : (24 : UInt64).toNat = 24 := rfl; omega))]
      refine ⟨hO, hL, ⟨hU32Eq DexOff.magic (by decide) (by decide), hPkEq DexOff.quoteMint (by decide),
        hPkEq DexOff.vaultPda (by decide), hPkEq DexOff.feeVault (by decide), hU64Eq DexOff.vaultBalance (by decide) (by decide)⟩, ?_⟩
      unfold UserSecurity.dexFiveSum
      rw [hU64Eq DexOff.totalCapital (by decide) (by decide), hU64Eq DexOff.totalInsurance (by decide) (by decide),
          hU64Eq DexOff.totalResidual (by decide) (by decide), hU64Eq DexOff.totalSurplus (by decide) (by decide),
          hU64Eq DexOff.totalRewards (by decide) (by decide)]
  have hRewOut : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hRew0 fun k j hj hkj hnd _ hOwn hSz hMag => by
      by_cases hD : j = jd
      · subst hD
        have hNB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1
        have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 :=
          u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
        have hLenEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = UInt64.ofNat DexOff.size.toNat := by
          rw [readU64_eq_of_memEqRange (by rw [hP80]; omega) fun x hx => by
            have hxN : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x := by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, hx.2⟩
            have hb := hNB x (Or.inr hxN)
            exact hFrame x hb.1 (by unfold inSpanNat; rw [hDNext, hDD]; omega) (hNotP_other j hj hnd hDNeP x (by omega) (by omega)), hID.2.2.2.2.2.2.1, hDSz]
        unfold readChainAcctFromSlot at hSz; dsimp only at hSz; rw [ChainCommit.readByteArray_size, hLenEq] at hSz; exact absurd hSz (by decide)
      · by_cases hP : j = jp
        · subst hP
          have hNB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1
          have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 :=
            u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
          have hLenEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = UInt64.ofNat PflOff.size.toNat := by
            rw [readU64_eq_of_memEqRange (by rw [hP80]; omega) fun x hx => by
              have hxN : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x := by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, hx.2⟩
              have hb := hNB x (Or.inr hxN)
              exact hFrame x hb.1 (hNotD_other j hj hnd hDNeP.symm x (by omega) (by omega)) (by unfold inSpanNat; rw [hPD]; omega), hIP.2.2.2.2.2.2.1, hPSz]
          unfold readChainAcctFromSlot at hSz; dsimp only at hSz; rw [ChainCommit.readByteArray_size, hLenEq] at hSz; exact absurd hSz (by decide)
        · have hM := hUnchOfNe j hj hnd hD hP
          exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hRew0 k j hj hkj hnd
            ⟨hM.1, hM.2.1, fun x hx => hM.2.2 x (by rw [hkj]; exact hx)⟩ hOwn hSz hMag
  have hCapEq : chainPflCapital (commitTx c metas signers sPost) pKey = chainPflCapital c pKey := by
    unfold chainPflCapital Chain.acctOrEmpty; rw [hP', hPAcc, hPD]
  have hInsEq : chainMktInsurance (commitTx c metas signers sPost) mKey = chainMktInsurance c mKey := by
    unfold chainMktInsurance Chain.acctOrEmpty; rw [hM', hMAcc, hMD]
  have hShEq : chainMktTotalInsShares (commitTx c metas signers sPost) mKey = chainMktTotalInsShares c mKey := by
    unfold chainMktTotalInsShares Chain.acctOrEmpty; rw [hM', hMAcc, hMD]
  have hRecShEq : chainInsReceiptShares (commitTx c metas signers sPost) rKey = chainInsReceiptShares c rKey := by
    unfold chainInsReceiptShares Chain.acctOrEmpty; rw [hR', hRAcc, hRD]
  exact ⟨⟨hDex',
    ⟨pA', hP', hPO.trans hPOwn, by rw [hPD]; exact hPSz0, by rw [hPD]; exact hPMag,
      by rw [hPD]; exact hPDex, by rw [hPD]; exact hPOwner, by rw [hPD]; exact hPMCtx,
      fun idx hlt => by rw [hPD]; exact hPLegs idx hlt⟩,
    ⟨mA', hM', hMO.trans hMOwn, by rw [hMD]; exact hMSz0, by rw [hMD]; exact hMMag,
      by rw [hMD]; exact hMDex, by rw [hMD]; exact hMSt, by rw [hMD]; exact hMFb,
      by rw [hMD]; exact hMInsPos, by rw [hMD]; exact hMShPos⟩,
    ⟨rA', hR', hRO.trans hROwn, by rw [hRD]; exact hRSz0, by rw [hRD]; exact hRMag,
      by rw [hRD]; exact hROwner, by rw [hRD]; exact hRMkt⟩,
    hRewOut⟩,
    by rw [hCapEq]; exact Nat.le_refl _,
    by rw [hInsEq, hShEq]; exact Nat.le_refl _,
    hRecShEq⟩

/-- **Op 10 (`RefreshLeg`)** on `serializeTx` → `commitTx`. -/
theorem targetTx_op10_ok
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleRefreshLeg ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨n, dex, mkt, pfl, _, _, _, h0, hn3, hM, hP, _, hDLen, _, _, hMLen, _, _, hPLen, _, _, _, _, hBody⟩ :=
    UserSecurity.compiled_op10_refreshLeg_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  have ⟨ndD, ndM, ndP⟩ : sPre.mem dex = ABI.nonDupMarker ∧ sPre.mem mkt = ABI.nonDupMarker ∧ sPre.mem pfl = ABI.nonDupMarker := by
    unfold Program.handleRefreshLeg at hCall
    obtain ⟨⟨_, d0, _, _⟩, s0, hp0, k0⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseIxOnly_ok_pure hp0; subst s0
    rw [h0] at hp0; cases hp0
    obtain ⟨_, a1, ha1, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha1; subst a1
    obtain ⟨m0, a2, ha2, k0⟩ := bind_ok_elim k0; have _ := UserSecurity.nextCursor_ok_pure ha2; subst a2; rw [hM] at ha2; cases ha2
    obtain ⟨p0, a3, ha3, k0⟩ := bind_ok_elim k0; have _ := UserSecurity.nextCursor_ok_pure ha3; subst a3; rw [hP] at ha3; cases ha3
    obtain ⟨_, a4, ha4, k0⟩ := bind_ok_elim k0; have ⟨d1, _⟩ := perc_requireNonDup_ok ha4; subst a4
    obtain ⟨_, a5, ha5, k0⟩ := bind_ok_elim k0; have ⟨d2, _⟩ := perc_requireNonDup_ok ha5; subst a5
    obtain ⟨_, a6, ha6, _⟩ := bind_ok_elim k0; have ⟨d3, _⟩ := perc_requireNonDup_ok ha6
    exact ⟨d1, d2, d3⟩
  have hRD : UserSecurity.AccInTx n dex sPre dex := ⟨0, by omega, .zero⟩
  have hRM : UserSecurity.AccInTx n dex sPre mkt := ⟨1, by omega, .next .zero hM⟩
  have hRP : UserSecurity.AccInTx n dex sPre pfl := ⟨2, by omega, .next (.next .zero hM) hP⟩
  obtain ⟨jd, hjd, hDEq, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, hMEq, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jp, hjp, hPEq, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRP
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP := hndPFn ndP
  subst hDEq; subst hMEq; subst hPEq
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  have hVL := vl1_of_eq c metas signers ix df.percProgId hB hjd hjm hjp hndD hndM hndP hDSz hMSz hPSz
  have hRel := hBody hVL
  have hPNe : (metas[jp]'hjp).key ≠ pKey := fun hkj => by
    obtain ⟨_, _, _, pfl', _, _, slotIdx, h0', hM', hP', hSlotLt, hAct⟩ :=
      T3.op10_requires_active_leg (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
    rw [h0] at h0'; cases h0'; rw [hM] at hM'; cases hM'; rw [hP] at hP'; cases hP'
    have hI := slotInfo c metas signers ix df.percProgId hB hjp hndP
    have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) (by omega)
    have hSM : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hAct' := hAct (by omega) (by rw [hPD]; rw [hPSz] at hI; omega)
    exact hAct' (idle_pfl_no_active_leg df c metas signers ix hB hInv.2.1 hjp hkj hndP slotIdx hSlotLt)
  exact chainStepOk_of_kernelRel1 df c metas signers ix sPost hB hInv hjd hjm hjp hndD hndM hndP hDSz hMSz hPSz hPNe hRel

/-- **Op 11 (`Trade`)** on `serializeTx` → `commitTx`. -/
theorem targetTx_op11_ok
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hNotSig : u ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleTrade ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨dex, mkt, pflL, ownerL, pflS, ownerSRaw, ownerS, _, progPtr, hP6, hResDup, hSigL, hSigS,
    hPflNe, _, hDLen, _, hMOwn, hMLen, hMMag, _, hPLLen, _, _, hPSLen, _, _, _, _, hLOwn, hSOwn, hBody⟩ :=
    UserSecurity.compiled_op11_trade_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨n, h0, hRD, hRM, hRPL, hROL, hRPS, hROSRaw⟩ := UserSecurity.parse6_reach hP6
  have ⟨ndD, ndM, ndPL, ndOL, ndPS⟩ : sPre.mem dex = ABI.nonDupMarker ∧ sPre.mem mkt = ABI.nonDupMarker ∧
      sPre.mem pflL = ABI.nonDupMarker ∧ sPre.mem ownerL = ABI.nonDupMarker ∧ sPre.mem pflS = ABI.nonDupMarker := by
    unfold Program.handleTrade at hCall
    obtain ⟨⟨_, _, _, _, _, _, _, _⟩, s0, hp0, k0⟩ := bind_ok_elim hCall; have _ := UserSecurity.parse6_ok_pure hp0; subst s0
    rw [hP6] at hp0; cases hp0
    obtain ⟨_, a1, ha1, k0⟩ := bind_ok_elim k0; have ⟨d1, _⟩ := perc_requireNonDup_ok ha1; subst a1
    obtain ⟨_, a2, ha2, k0⟩ := bind_ok_elim k0; have ⟨d2, _⟩ := perc_requireNonDup_ok ha2; subst a2
    obtain ⟨_, a3, ha3, k0⟩ := bind_ok_elim k0; have ⟨d3, _⟩ := perc_requireNonDup_ok ha3; subst a3
    obtain ⟨_, a4, ha4, k0⟩ := bind_ok_elim k0; have ⟨d4, _⟩ := perc_requireNonDup_ok ha4; subst a4
    obtain ⟨_, a5, ha5, _⟩ := bind_ok_elim k0; have ⟨d5, _⟩ := perc_requireNonDup_ok ha5
    exact ⟨d1, d2, d3, d4, d5⟩
  have ⟨hROS, ndOS⟩ : UserSecurity.AccInTx n dex sPre ownerS ∧ sPre.mem ownerS = ABI.nonDupMarker := by
    rcases resolveDup_nonDup ndOL hResDup with ⟨rfl, hnd⟩ | rfl
    · exact ⟨hROSRaw, hnd⟩
    · exact ⟨hROL, ndOL⟩
  obtain ⟨jd, hjd, hDEq, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, hMEq, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jp1, hjp1, hP1Eq, _, hndP1Fn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRPL
  obtain ⟨jo1, hjo1, hO1Eq, _, hndO1Fn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hROL
  obtain ⟨jp2, hjp2, hP2Eq, _, hndP2Fn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRPS
  obtain ⟨jo2, hjo2, hO2Eq, _, hndO2Fn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hROS
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP1 := hndP1Fn ndPL
  have hndO1 := hndO1Fn ndOL; have hndP2 := hndP2Fn ndPS; have hndO2 := hndO2Fn ndOS
  subst hDEq; subst hMEq; subst hP1Eq; subst hO1Eq; subst hP2Eq; subst hO2Eq
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hP1Sz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp1 hndP1 hPLLen
  have hP2Sz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp2 hndP2 hPSLen
  have hP1NeP2 : jp1 ≠ jp2 := fun h => by subst h; exact hPflNe rfl
  have hVL := vl2_of_eq c metas signers ix df.percProgId hB hjd hjm hjp1 hjp2 hndD hndM hndP1 hndP2 hDSz hMSz hP1Sz hP2Sz hP1NeP2
  have hRewLe : (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat := by
    have hProgEq : LeanSVM.Verify.readPubkey sPre progPtr = df.percProgId :=
      parseIxOnly_progId_eq c metas signers ix df.percProgId hB h0
    have hIm := slotInfo c metas signers ix df.percProgId hB hjm hndM
    cases hC : c.accts (metas[jm]'hjm).key with
    | none =>
      have hEmp : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = 0 := by unfold Chain.acctOrEmpty; rw [hC]; rfl
      rw [hMSz] at hEmp; exact absurd hEmp (by decide)
    | some mA =>
      have hOr : c.acctOrEmpty (metas[jm]'hjm).key = mA := by unfold Chain.acctOrEmpty; rw [hC]
      have hOldSz : mA.data.size = MktOff.size.toNat := by rw [← hOr]; exact hMSz
      have hOwnM : mA.owner = df.percProgId := by
        rw [← hOr, ← hIm.2.2.2.2.1]; exact (readPubkey_eq_of_user hMOwn).trans hProgEq
      have hMagM : byteArrayReadU32 mA.data 0 = MAGIC_MARKET := by
        have h := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hjm hndM 0 (by rw [hOr, hOldSz]; decide)
        dsimp only at h; rw [hOr, show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at h; exact h.symm.trans hMMag
      have hR := hInv.2.2.2.2 (metas[jm]'hjm).key mA hC hOwnM hOldSz hMagM
      have h64 := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjm hndM MktOff.rewardBps.toNat (by rw [hOr, hOldSz]; decide)
      rw [hOr, show UInt64.ofNat MktOff.rewardBps.toNat = MktOff.rewardBps from rfl] at h64; rw [h64]; exact hR
  have hRel := hBody hVL hRewLe
  have hSigNe : ∀ (jp jo : Nat) (hjp : jp < metas.length) (hjo : jo < metas.length)
      (hndP : ((txAccSpecs c metas signers)[jp]'(by rw [txAccSpecs_length]; exact hjp)).isDup = false)
      (hndO : ((txAccSpecs c metas signers)[jo]'(by rw [txAccSpecs_length]; exact hjo)).isDup = false),
      sPre.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jo + ABI.accIsSignerOffset) ≠ 0 →
      UserSecurity.readPubkey sPre (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jo)) =
        UserSecurity.readPubkey sPre (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) + PflOff.owner) →
      (metas[jp]'hjp).key ≠ pKey := fun jp jo hjp hjo hndP hndO hSig hKeyEq hkj => by
    obtain ⟨pA, hPEq, _, hPSz0, _, _, hPOwner, _, _⟩ := hInv.2.1
    have hOr : c.acctOrEmpty (metas[jp]'hjp).key = pA := by unfold Chain.acctOrEmpty; rw [hkj, hPEq]
    have hIo := slotInfo c metas signers ix df.percProgId hB hjo hndO
    have hInSig : (metas[jo]'hjo).key ∈ signers := hIo.2.2.2.2.2.2.2.1.mp hSig
    have hO56 := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjp hndP PflOff.owner.toNat (by rw [hOr, hPSz0]; decide)
    rw [hOr] at hO56
    have hEqU : (metas[jo]'hjo).key = u := by
      rw [← hIo.2.2.2.1, readPubkey_eq_of_user hKeyEq]
      simpa [UInt64.ofNat_toNat] using hO56.trans hPOwner
    exact hNotSig (hEqU ▸ hInSig)
  exact chainStepOk_of_kernelRel2 df c metas signers ix sPost hB hInv hjd hjm hjp1 hjp2
    hndD hndM hndP1 hndP2 hDSz hMSz hP1Sz hP2Sz
    (hSigNe jp1 jo1 hjp1 hjo1 hndP1 hndO1 hSigL hLOwn)
    (hSigNe jp2 jo2 hjp2 hjo2 hndP2 hndO2 hSigS hSOwn) hRel

/-- **Op 13 (`ClearDeadLeg`)** on `serializeTx` → `commitTx`. -/
theorem targetTx_op13_ok
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleClearDeadLeg ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨dex, mkt, pfl, _, _, hP3, _, hDLen, _, _, hMLen, _, _, hPLen, _, _, _, hBody⟩ :=
    UserSecurity.compiled_op13_clearDeadLeg_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨n, h0, _, _, hRD, hRM, hRP⟩ := UserSecurity.parseStrict3_reach hP3
  have ⟨ndD, ndM, ndP⟩ := parseStrict3_nonDup hP3
  obtain ⟨jd, hjd, hDEq, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, hMEq, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jp, hjp, hPEq, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRP
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP := hndPFn ndP
  subst hDEq; subst hMEq; subst hPEq
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  have hVL := vl1_of_eq c metas signers ix df.percProgId hB hjd hjm hjp hndD hndM hndP hDSz hMSz hPSz
  have hPNe : (metas[jp]'hjp).key ≠ pKey := fun hkj => by
    obtain ⟨_, _, pfl', _, _, slotIdx, hP3', hSlotLt, hAct⟩ :=
      T3.op13_requires_active_leg (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
    rw [hP3] at hP3'; cases hP3'
    have hI := slotInfo c metas signers ix df.percProgId hB hjp hndP
    have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) (by omega)
    have hSM : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hAct' := hAct (by omega) (by rw [hPD]; rw [hPSz] at hI; omega)
    exact hAct' (idle_pfl_no_active_leg df c metas signers ix hB hInv.2.1 hjp hkj hndP slotIdx hSlotLt)
  exact chainStepOk_of_kernelRel1 df c metas signers ix sPost hB hInv hjd hjm hjp hndD hndM hndP hDSz hMSz hPSz hPNe (hBody hVL)

/-- **Op 14 (`StartWindDown`)** on `serializeTx` → `commitTx`. -/
theorem targetTx_op14_ok
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨mkt, _, _, _, hP2, _, _, hMLen, _, _, hBody⟩ :=
    UserSecurity.compiled_op14_startWindDown_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨n, h0, _, hRM, _⟩ := UserSecurity.parseStrict2_reach hP2
  have ⟨ndM, _⟩ := parseStrict2_nonDup hP2
  obtain ⟨jm, hjm, hMEq, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  have hndM := hndMFn ndM; subst hMEq
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hVB := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide)
  obtain ⟨hMag', hStWd, hDex', hRew', hIns', _, _, _, _, hFrame⟩ := hBody hVB
  have hIm := slotInfo c metas signers ix df.percProgId hB hjm hndM
  have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (by omega)
  have hLo : UserSecurity.ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm).toNat := hIm.1
  have hMfb' : sPost.readU16 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.maxFrontBps) =
      sPre.readU16 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.maxFrontBps) := by
    have h4 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.status).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm).toNat + 88 + 4 := by
      rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.status.toNat = 4 := rfl; omega), hPD]; rfl
    have h128 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.windDownSlot).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm).toNat + 88 + 128 := by
      rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.windDownSlot.toNat = 128 := rfl; omega), hPD]; rfl
    have h6 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.maxFrontBps).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm).toNat + 88 + 6 := by
      rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.maxFrontBps.toNat = 6 := rfl; omega), hPD]; rfl
    have h7 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.maxFrontBps + 1).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm).toNat + 88 + 7 := by
      rw [u64_add_toNat_noWrap (by rw [h6]; have : (1 : UInt64).toNat = 1 := rfl; omega), h6]; rfl
    unfold SvmState.readU16
    rw [hFrame _ (by rw [h6]; omega) (fun h => by have := congrArg UInt64.toNat h; rw [h6, h4] at this; omega)
          (fun h => by unfold UserSecurity.inSpan at h; rw [h6, h128] at h; omega),
        hFrame _ (by rw [h7]; omega) (fun h => by have := congrArg UInt64.toNat h; rw [h7, h4] at this; omega)
          (fun h => by unfold UserSecurity.inSpan at h; rw [h7, h128] at h; omega)]
  have hSh' : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.totalInsShares) =
      sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.totalInsShares) := by
    have h4 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.status).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm).toNat + 88 + 4 := by
      rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.status.toNat = 4 := rfl; omega), hPD]; rfl
    have h128 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.windDownSlot).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm).toNat + 88 + 128 := by
      rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.windDownSlot.toNat = 128 := rfl; omega), hPD]; rfl
    have h248 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.totalInsShares).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm).toNat + 88 + 248 := by
      rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.totalInsShares.toNat = 248 := rfl; omega), hPD]; rfl
    exact readU64_eq_of_memEqRange (by rw [h248]; omega) fun x hx => by
      unfold inSpan at hx; rw [h248] at hx; have : (8 : UInt64).toNat = 8 := rfl
      exact hFrame x (by omega) (fun h => by rw [h, h4] at hx; omega)
        (fun h => by unfold UserSecurity.inSpan at h; rw [h128] at h; omega)
  have hOutM : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.size x →
      sPost.mem x = sPre.mem x := fun x hxLo hNotM => by
    have h4 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.status).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm).toNat + 88 + 4 := by
      rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.status.toNat = 4 := rfl; omega), hPD]; rfl
    have h128 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.windDownSlot).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm).toNat + 88 + 128 := by
      rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.windDownSlot.toNat = 128 := rfl; omega), hPD]; rfl
    exact hFrame x hxLo
      (fun h => hNotM ⟨by rw [h, h4, hPD]; omega, by rw [h, h4, hPD]; have : MktOff.size.toNat = 416 := rfl; omega⟩)
      (fun h => hNotM (by unfold UserSecurity.inSpan at h; rw [h128] at h; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.size.toNat = 416 := rfl; exact ⟨by rw [hPD]; omega, by rw [hPD]; omega⟩))
  exact chainStepOk_of_mkt_only df c metas signers ix sPost hB hInv hjm hndM hMSz
    hMag' hDex' (by rw [hStWd]; decide) hRew' ⟨hMfb', hSh', fun _ _ => by rw [hIns']; exact Nat.le_refl _⟩ hOutM

/-- **Op 15 (`ForceClosePair`)** on `serializeTx` → `commitTx`. -/
theorem targetTx_op15_ok
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleForceClosePair ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨dex, mkt, pflL, pflS, _, _, hP4, hPflNe, _, hDLen, _, _, hMLen, _, _, hPLLen, _, _, hPSLen, _, _, _, _, hBody⟩ :=
    UserSecurity.compiled_op15_forceClosePair_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨n, h0, hRD, hRM, hRPL, hRPS⟩ := UserSecurity.parseStrict4_reach hP4
  have ⟨ndD, ndM, ndPL, ndPS⟩ := parseStrict4_nonDup hP4
  obtain ⟨jd, hjd, hDEq, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, hMEq, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jp1, hjp1, hP1Eq, _, hndP1Fn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRPL
  obtain ⟨jp2, hjp2, hP2Eq, _, hndP2Fn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRPS
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP1 := hndP1Fn ndPL; have hndP2 := hndP2Fn ndPS
  subst hDEq; subst hMEq; subst hP1Eq; subst hP2Eq
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hP1Sz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp1 hndP1 hPLLen
  have hP2Sz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp2 hndP2 hPSLen
  have hP1NeP2 : jp1 ≠ jp2 := fun h => by subst h; exact hPflNe rfl
  have hVL := vl2_of_eq c metas signers ix df.percProgId hB hjd hjm hjp1 hjp2 hndD hndM hndP1 hndP2 hDSz hMSz hP1Sz hP2Sz hP1NeP2
  obtain ⟨_, _, _, _, _, _, slL, slS, hP4', hLtL, hLtS, hActL, hActS⟩ :=
    T3.op15_requires_active_legs (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  rw [hP4] at hP4'; cases hP4'
  have hSM : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hP1Ne : (metas[jp1]'hjp1).key ≠ pKey := fun hkj => by
    have hI := slotInfo c metas signers ix df.percProgId hB hjp1 hndP1
    have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp1) (by omega)
    exact hActL (by omega) (by rw [hPD]; rw [hP1Sz] at hI; omega)
      (idle_pfl_no_active_leg df c metas signers ix hB hInv.2.1 hjp1 hkj hndP1 slL hLtL)
  have hP2Ne : (metas[jp2]'hjp2).key ≠ pKey := fun hkj => by
    have hI := slotInfo c metas signers ix df.percProgId hB hjp2 hndP2
    have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp2) (by omega)
    exact hActS (by omega) (by rw [hPD]; rw [hP2Sz] at hI; omega)
      (idle_pfl_no_active_leg df c metas signers ix hB hInv.2.1 hjp2 hkj hndP2 slS hLtS)
  exact chainStepOk_of_kernelRel2 df c metas signers ix sPost hB hInv hjd hjm hjp1 hjp2
    hndD hndM hndP1 hndP2 hDSz hMSz hP1Sz hP2Sz hP1Ne hP2Ne (hBody hVL)

/-- **Op 16 (`ResolveMarket`)** on `serializeTx` → `commitTx`. -/
theorem targetTx_op16_ok
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  obtain ⟨dex, mkt, _, _, hP2, _, hDLen, _, _, hMLen, _, _, _, _, _, hBody⟩ :=
    UserSecurity.compiled_op16_resolveMarket_spec_ext hCall
  obtain ⟨n, h0, _, hRD, hRM⟩ := UserSecurity.parseStrict2_reach hP2
  have ⟨ndD, ndM⟩ := parseStrict2_nonDup hP2
  obtain ⟨jd, hjd, hDEq, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, hMEq, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  have hndD := hndDFn ndD; have hndM := hndMFn ndM
  subst hDEq; subst hMEq
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hDNeM : jd ≠ jm := fun h => by subst h; rw [hDSz] at hMSz; exact absurd hMSz (by decide)
  have hVBD := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjd hndD (sz := DexOff.size) (by rw [hDSz]; decide)
  have hVBM := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide)
  have hDisjDM := slot_disj_data_pair c metas signers ix df.percProgId hB hjd hjm hDNeM hndD hndM (Nat.le_of_eq hDSz.symm) (Nat.le_of_eq hMSz.symm)
  obtain ⟨hDexMeta, hFiveEq, _, _, _, _, hMMag', hMStRes, hMDex', hMRew', _, hFrame, hInsPres⟩ := hBody hVBD hVBM hDisjDM
  have hDSzU : UInt64.ofNat (c.acctOrEmpty (metas[jd]'hjd).key).data.size = DexOff.size := by rw [hDSz]; rfl
  have hMSzU : UInt64.ofNat (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size := by rw [hMSz]; rfl
  have hHdrUnch : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) := fun j hj hnd => by
    have hNB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1
    have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) →
        sPost.mem x = sPre.mem x := fun x hx => by
      have hb := hNB x hx
      apply hFrame x hb.1
      · by_cases h : j = jd
        · subst h; rw [← hDSzU]; exact hb.2.2.2.2.1
        · rw [← hDSzU]; exact (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd h hnd hndD x (by omega) (by omega)).2.1
      · by_cases h : j = jm
        · subst h; rw [← hMSzU]; exact hb.2.2.2.2.1
        · rw [← hMSzU]; exact (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm h hnd hndM x (by omega) (by omega)).2.1
    exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
  have hUnchNe : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ jd → j ≠ jm →
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        sPost.mem x = sPre.mem x) := fun j hj hnd h1 h2 => by
    have ⟨hO, hL⟩ := hHdrUnch j hj hnd
    have hDB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2
    refine ⟨hO, hL, fun x hx => ?_⟩
    have hb := hDB x hx
    exact hFrame x hb.1
      (by rw [← hDSzU]; exact (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd h1 hnd hndD x (by omega) (by omega)).2.1)
      (by rw [← hMSzU]; exact (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm h2 hnd hndM x (by omega) (by omega)).2.1)
  have hUnchBySize : ∀ (k : Pubkey) (old : ChainAcct), c.accts k = some old →
      old.data.size ≠ DexOff.size.toNat → old.data.size ≠ MktOff.size.toNat →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data := fun k old hOld h1 h2 => by
    obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k old hB hOld
      fun j hj hkj hnd => by
        have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
        have ⟨a1, a2, a3⟩ := hUnchNe j hj hnd
          (fun h => by subst h; rw [hOr] at hDSz; exact h1 hDSz)
          (fun h => by subst h; rw [hOr] at hMSz; exact h2 hMSz)
        exact ⟨a1, a2, fun x hx => a3 x (by rw [hOr]; exact hx)⟩
    exact ⟨a', hA', hO, hD⟩
  obtain ⟨hDex0, hUsr0, hMkt0, hRec0, hRew0⟩ := hInv
  have hVault' : ∀ vA, c.accts df.vaultTokKey = some vA →
      ∃ vA', (commitTx c metas signers sPost).accts df.vaultTokKey = some vA' ∧
        vA'.isInitSplTokenV1 ∧ vA'.splOwner = vA.splOwner ∧
        vA'.splDelegateOpt = vA.splDelegateOpt ∧ vA'.splIsNative = vA.splIsNative ∧
        vA.splAmount.toNat ≤ vA'.splAmount.toNat := fun vA hVEq => by
    obtain ⟨_, vA0, _, _, hVEq0, _, _, _, _, hVI0, _, _, _, _, _⟩ := hDex0
    rw [hVEq0] at hVEq; cases hVEq
    obtain ⟨vA', hV', hVO, hVD⟩ := hUnchBySize df.vaultTokKey vA hVEq0 (by rw [hVI0.2.1]; decide) (by rw [hVI0.2.1]; decide)
    exact ⟨vA', hV', ⟨hVO.trans hVI0.1, by rw [hVD]; exact hVI0.2.1, by unfold ChainAcct.splState; rw [hVD]; exact hVI0.2.2⟩,
      by unfold ChainAcct.splOwner; rw [hVD], by unfold ChainAcct.splDelegateOpt; rw [hVD],
      by unfold ChainAcct.splIsNative; rw [hVD], by unfold ChainAcct.splAmount; rw [hVD]; exact Nat.le_refl _⟩
  have hDex' : ChainDexConserved df (commitTx c metas signers sPost) :=
    commitTx_dex_conserved_of_fiveSum_eq df c metas signers ix sPost hB hDex0 hVault' fun j hj hkj hnd _ => by
      obtain ⟨dA, _, _, hDEq, _, _, hDSz0, _, _, _, _, _, _, _, _⟩ := hDex0
      have hOr : c.acctOrEmpty (metas[j]'hj).key = dA := by unfold Chain.acctOrEmpty; rw [hkj, hDEq]
      by_cases hEqD : j = jd
      · subst hEqD; have ⟨hO, hL⟩ := hHdrUnch j hj hnd; exact ⟨hO, hL, hDexMeta, hFiveEq⟩
      · have ⟨hO, hL, hD⟩ := hUnchNe j hj hnd hEqD (fun h => by subst h; rw [hOr, hDSz0] at hMSz; exact absurd hMSz (by decide))
        have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
        have h208 : DexOff.size.toNat = 208 := rfl
        rw [hOr, hDSz0] at hI
        have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
        have hU32Eq : ∀ (off : UInt64), off.toNat + 4 ≤ DexOff.size.toNat →
            sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) =
            sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) := fun off hf => by
          have ho : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + off.toNat := by
            rw [u64_add_toNat_noWrap (by rw [hPD]; omega), hPD]
          exact readU32_eq_of_mem_agree (by rw [ho]; omega) (by rw [ho]; omega) fun x _ hx =>
            hD x (by unfold inSpanNat at hx ⊢; rw [ho] at hx; rw [hOr, hDSz0]; omega)
        have hU64Eq : ∀ (off : UInt64), off.toNat + 8 ≤ DexOff.size.toNat →
            sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) =
            sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) := fun off hf => by
          have ho : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + off.toNat := by
            rw [u64_add_toNat_noWrap (by rw [hPD]; omega), hPD]
          exact readU64_eq_of_memEqRange (by rw [ho]; omega) fun x hx =>
            hD x (by unfold inSpan at hx; unfold inSpanNat; rw [ho] at hx; rw [hOr, hDSz0]; have : (8 : UInt64).toNat = 8 := rfl; omega)
        have hPkEq : ∀ (off : UInt64), off.toNat + 32 ≤ DexOff.size.toNat →
            UserSecurity.readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) =
            UserSecurity.readPubkey sPre (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) := fun off hf => by
          unfold UserSecurity.readPubkey
          rw [hU64Eq off (by omega), u64_add_assoc, hU64Eq (off + 8) (by rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega),
              u64_add_assoc, hU64Eq (off + 16) (by rw [u64_add_toNat_noWrap (by have : (16 : UInt64).toNat = 16 := rfl; omega)]; have : (16 : UInt64).toNat = 16 := rfl; omega),
              u64_add_assoc, hU64Eq (off + 24) (by rw [u64_add_toNat_noWrap (by have : (24 : UInt64).toNat = 24 := rfl; omega)]; have : (24 : UInt64).toNat = 24 := rfl; omega)]
        refine ⟨hO, hL, ⟨hU32Eq DexOff.magic (by decide), hPkEq DexOff.quoteMint (by decide),
          hPkEq DexOff.vaultPda (by decide), hPkEq DexOff.feeVault (by decide), hU64Eq DexOff.vaultBalance (by decide)⟩, ?_⟩
        unfold UserSecurity.dexFiveSum
        rw [hU64Eq DexOff.totalCapital (by decide), hU64Eq DexOff.totalInsurance (by decide),
            hU64Eq DexOff.totalResidual (by decide), hU64Eq DexOff.totalSurplus (by decide), hU64Eq DexOff.totalRewards (by decide)]
  obtain ⟨pA, hPEq, hPOwn, hPSz0, hPMag, hPDex, hPOwner, hPMc, hPLegs⟩ := hUsr0
  obtain ⟨pA', hP', hPO, hPD⟩ := hUnchBySize pKey pA hPEq (by rw [hPSz0]; decide) (by rw [hPSz0]; decide)
  obtain ⟨rA, hREq, hROwn, hRSz0, hRMag, hROwner, hRMkt⟩ := hRec0
  obtain ⟨rA', hR', hRO, hRD⟩ := hUnchBySize rKey rA hREq (by rw [hRSz0]; decide) (by rw [hRSz0]; decide)
  have ⟨hMkt', hNav⟩ := commitTx_mkt_ins_of_pres df c metas signers ix sPost mKey hB hMkt0 fun j hj hkj hnd _ => by
    obtain ⟨mA, hMEq, _, hMSz0, hMMag, hMDex, hMSt, _, _, _⟩ := hMkt0
    have hOr : c.acctOrEmpty (metas[j]'hj).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hMEq]
    have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
    have hPreMag : sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.magic) = MAGIC_MARKET := by
      have h := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd MktOff.magic.toNat (by rw [hOr, hMSz0]; decide)
      rw [hOr] at h; simpa [UInt64.ofNat_toNat] using h.trans hMMag
    have hPreDex : LeanSVM.Verify.readPubkey sPre (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.dex) = df.dexKey := by
      have h := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hj hnd MktOff.dex.toNat (by rw [hOr, hMSz0]; decide)
      rw [hOr] at h; simpa [UInt64.ofNat_toNat] using h.trans hMDex
    have hPreSt : sPre.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.status) ≠ STATUS_TOMBSTONED := by
      have h := hI.2.2.2.2.2.2.2.2 MktOff.status.toNat (by rw [hOr, hMSz0]; decide)
      rw [hOr, show UInt64.ofNat MktOff.status.toNat = MktOff.status from rfl] at h; rw [h]; exact hMSt
    by_cases hEqM : j = jm
    · subst hEqM; have ⟨hO, hL⟩ := hHdrUnch j hj hnd
      exact ⟨hO, hL, hMMag'.trans hPreMag, (readPubkey_eq_of_user hMDex').trans hPreDex, by rw [hMStRes]; decide, hInsPres⟩
    · have ⟨hO, hL, hD⟩ := hUnchNe j hj hnd (fun h => by subst h; rw [hOr, hMSz0] at hDSz; exact absurd hDSz (by decide)) hEqM
      have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
      have h416a : MktOff.size.toNat = 416 := rfl
      have hU64Eq : ∀ (off : UInt64), off.toNat + 8 ≤ MktOff.size.toNat →
          sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) =
          sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) := fun off hf => by
        have ho : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + off.toNat := by
          rw [u64_add_toNat_noWrap (by rw [hPD]; omega), hPD]
        exact readU64_eq_of_memEqRange (by rw [ho]; omega) fun x hx =>
          hD x (by unfold inSpan at hx; unfold inSpanNat; rw [ho] at hx; rw [hOr, hMSz0]; have : (8 : UInt64).toNat = 8 := rfl; omega)
      have h416 : MktOff.size.toNat = 416 := rfl
      have hMag0 : MktOff.magic.toNat = 0 := rfl
      have hDex16 : MktOff.dex.toNat = 16 := rfl
      rw [hOr, hMSz0] at hI
      have hU32Mag : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.magic) = MAGIC_MARKET := by
        rw [readU32_eq_of_mem_agree (by rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.magic.toNat = 0 := rfl; omega), hPD]; omega)
            (by rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.magic.toNat = 0 := rfl; omega), hPD]; omega)
            fun x _ hx => hD x (by unfold inSpanNat at hx ⊢; rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.magic.toNat = 0 := rfl; omega), hPD] at hx; rw [hOr, hMSz0]; omega)]
        exact hPreMag
      have hPkDex : LeanSVM.Verify.readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.dex) = df.dexKey := by
        have ho : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.dex).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + MktOff.dex.toNat := by
          rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.dex.toNat = 16 := rfl; omega), hPD]
        rw [readPubkey_eq_of_mem_agree (by rw [ho]; omega) (by rw [ho]; omega) fun x _ hx =>
          hD x (by unfold inSpanNat at hx ⊢; rw [ho] at hx; rw [hOr, hMSz0]; have : MktOff.dex.toNat = 16 := rfl; omega)]
        exact hPreDex
      have hStEq : sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.status) =
          sPre.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.status) := by
        have ho : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.status).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 4 := by
          rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.status.toNat = 4 := rfl; omega), hPD]; rfl
        exact hD _ (by unfold inSpanNat; rw [ho, hOr, hMSz0]; omega)
      have hMfbEq : sPost.readU16 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.maxFrontBps) =
          sPre.readU16 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.maxFrontBps) := by
        have h6 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.maxFrontBps).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 6 := by
          rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.maxFrontBps.toNat = 6 := rfl; omega), hPD]; rfl
        have h7 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.maxFrontBps + 1).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 7 := by
          rw [u64_add_toNat_noWrap (by rw [h6]; have : (1 : UInt64).toNat = 1 := rfl; omega), h6]; rfl
        unfold SvmState.readU16
        rw [hD _ (by unfold inSpanNat; rw [h6, hOr, hMSz0]; omega), hD _ (by unfold inSpanNat; rw [h7, hOr, hMSz0]; omega)]
      exact ⟨hO, hL, hU32Mag, hPkDex, by rw [hStEq]; exact hPreSt,
        hMfbEq, hU64Eq MktOff.totalInsShares (by decide),
        fun _ _ => by unfold UserSecurity.mktIns; rw [hU64Eq MktOff.insurance (by decide)]; exact Nat.le_refl _⟩
  have hRewOut : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hRew0 fun k j hj hkj hnd hWrt hOwn hSz hMag => by
      by_cases hEqM : j = jm
      · subst hEqM; have ⟨hO, hL⟩ := hHdrUnch j hj hnd
        cases hC : c.accts k with
        | none =>
          have hEmp : (c.acctOrEmpty (metas[j]'hj).key).data.size = 0 := by unfold Chain.acctOrEmpty; rw [hkj, hC]; rfl
          rw [hMSz] at hEmp; exact absurd hEmp (by decide)
        | some old =>
          have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hC]
          obtain ⟨a', hA', hAOwn, _, _, _, hAU32, hAU64, _⟩ :=
            commitTx_writable_slot_read c metas signers ix df.percProgId sPost k old hB hC j hj hkj hnd hWrt hO hL
          have hA'Eq : a' = readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable := by
            obtain ⟨j', hj', hkj', hnd', hc'⟩ := commitTx_writable_slot c metas signers sPost hWrt
            have hjj : j' = j := if h : j' = j then h else absurd (hkj'.trans hkj.symm) (txAccSpecs_nonDup_key_ne c metas signers hj' hj h hnd' hnd)
            subst j'; rw [hc'] at hA'; cases hA'; rfl
          rw [← hA'Eq] at hOwn hSz hMag ⊢
          have hOldSz : old.data.size = MktOff.size.toNat := by rw [← hOr]; exact hMSz
          have hPreMag : byteArrayReadU32 old.data MktOff.magic.toNat = MAGIC_MARKET := by
            rw [hAU32 MktOff.magic.toNat (by rw [hOldSz]; decide), UInt64.ofNat_toNat, hMMag'] at hMag
            have h := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd MktOff.magic.toNat (by rw [hOr, hOldSz]; decide)
            rw [hOr] at h; rw [← h, UInt64.ofNat_toNat]; exact hMag
          have hPreRew := hRew0 k old hC (hAOwn.symm.trans hOwn) hOldSz hPreMag
          rw [hAU64 MktOff.rewardBps.toNat (by rw [hOldSz]; decide), UInt64.ofNat_toNat, hMRew']
          have h := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hj hnd MktOff.rewardBps.toNat (by rw [hOr, hOldSz]; decide)
          rw [hOr] at h; rw [show sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.rewardBps) =
            byteArrayReadU64 old.data MktOff.rewardBps.toNat by simpa [UInt64.ofNat_toNat] using h]
          exact hPreRew
      · by_cases hEqD : j = jd
        · subst hEqD; have ⟨_, hL⟩ := hHdrUnch j hj hnd; have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
          have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
          have hLenEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = UInt64.ofNat DexOff.size.toNat := by
            rw [readU64_eq_of_memEqRange (by rw [hP80]; omega) fun x hx => hL x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, hx.2⟩), hI.2.2.2.2.2.2.1, hDSz]
          unfold readChainAcctFromSlot at hSz; dsimp only at hSz; rw [ChainCommit.readByteArray_size, hLenEq] at hSz; exact absurd hSz (by decide)
        · have hM := hUnchNe j hj hnd hEqD hEqM
          exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hRew0 k j hj hkj hnd
            ⟨hM.1, hM.2.1, fun x hx => hM.2.2 x (by rw [hkj]; exact hx)⟩ hOwn hSz hMag
  have hCapEq : chainPflCapital (commitTx c metas signers sPost) pKey = chainPflCapital c pKey := by
    unfold chainPflCapital Chain.acctOrEmpty; rw [hP', hPEq, hPD]
  have hRecShEq : chainInsReceiptShares (commitTx c metas signers sPost) rKey = chainInsReceiptShares c rKey := by
    unfold chainInsReceiptShares Chain.acctOrEmpty; rw [hR', hREq, hRD]
  exact ⟨⟨hDex',
    ⟨pA', hP', hPO.trans hPOwn, by rw [hPD]; exact hPSz0, by rw [hPD]; exact hPMag,
      by rw [hPD]; exact hPDex, by rw [hPD]; exact hPOwner, by rw [hPD]; exact hPMc, by rw [hPD]; exact hPLegs⟩,
    hMkt',
    ⟨rA', hR', hRO.trans hROwn, by rw [hRD]; exact hRSz0, by rw [hRD]; exact hRMag,
      by rw [hRD]; exact hROwner, by rw [hRD]; exact hRMkt⟩,
    hRewOut⟩,
    by rw [hCapEq]; exact Nat.le_refl _, hNav, hRecShEq⟩

/-- **Op 17 (`ClaimResolved`)** on `serializeTx` → `commitTx`. -/
theorem targetTx_op17_ok
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleClaimResolved ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨dex, mkt, pfl, _, _, hP3, _, hDLen, _, _, hMLen, _, _, hPLen, _, _, _, _, hBody⟩ :=
    UserSecurity.compiled_op17_claimResolved_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨n, h0, _, _, hRD, hRM, hRP⟩ := UserSecurity.parseStrict3_reach hP3
  have ⟨ndD, ndM, ndP⟩ := parseStrict3_nonDup hP3
  obtain ⟨jd, hjd, hDEq, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, hMEq, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jp, hjp, hPEq, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRP
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP := hndPFn ndP
  subst hDEq; subst hMEq; subst hPEq
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  have hVL := vl1_of_eq c metas signers ix df.percProgId hB hjd hjm hjp hndD hndM hndP hDSz hMSz hPSz
  have hPNe : (metas[jp]'hjp).key ≠ pKey := fun hkj => by
    obtain ⟨_, _, _, _, _, slotIdx, hP3', hSlotLt, hAct⟩ := op17_requires_active_leg hCall
    rw [hP3] at hP3'; cases hP3'
    exact hAct (idle_pfl_no_active_leg df c metas signers ix hB hInv.2.1 hjp hkj hndP slotIdx hSlotLt)
  exact chainStepOk_of_kernelRel1 df c metas signers ix sPost hB hInv hjd hjm hjp hndD hndM hndP hDSz hMSz hPSz hPNe (hBody hVL)

/-- **Op 18 (`TombstoneMarket`)** on `serializeTx` → `commitTx`. -/
theorem targetTx_op18_ok
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleTombstoneMarket ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  obtain ⟨mkt, _, _, hP1, _, hMLen, _, _, _, _, hIns0, _, _, hBody⟩ :=
    UserSecurity.compiled_op18_tombstoneMarket_spec hCall
  obtain ⟨n, h0, hRM⟩ := UserSecurity.parseStrict1_reach hP1
  have ndM := parseStrict1_nonDup hP1
  obtain ⟨jm, hjm, hMEq, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  have hndM := hndMFn ndM; subst hMEq
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hVBM := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide)
  obtain ⟨hMag', _, _, hRew', _, _, _, _, _, hFrame⟩ := hBody hVBM
  have hIm := slotInfo c metas signers ix df.percProgId hB hjm hndM
  have hPDm := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (by omega)
  have hStAddr : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.status).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm).toNat + 88 + 4 := by
    rw [u64_add_toNat_noWrap (by rw [hPDm]; have : MktOff.status.toNat = 4 := rfl; omega), hPDm]; rfl
  have hHdrUnch : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) := fun j hj hnd => by
    have hNB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1
    have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) →
        sPost.mem x = sPre.mem x := fun x hx => by
      have hb := hNB x hx
      apply hFrame x; intro hEq
      have hxN := congrArg UInt64.toNat hEq; rw [hStAddr] at hxN
      by_cases h : j = jm
      · subst h; omega
      · have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hjm h hnd hndM; rcases hD with d | d <;> omega
    exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
  have hUnchNe : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ jm →
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        sPost.mem x = sPre.mem x) := fun j hj hnd hne => by
    have ⟨hO, hL⟩ := hHdrUnch j hj hnd
    have hDB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2
    refine ⟨hO, hL, fun x hx => ?_⟩
    have hb := hDB x hx
    apply hFrame x; intro hEq
    have hxN := congrArg UInt64.toNat hEq; rw [hStAddr] at hxN
    have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hjm hne hnd hndM; rcases hD with d | d <;> omega
  have hMNe : (metas[jm]'hjm).key ≠ mKey := fun hkj => by
    obtain ⟨mA, hMEq, _, hMSz0, _, _, _, _, hMInsPos, _⟩ := hInv.2.2.1
    have hOr : c.acctOrEmpty (metas[jm]'hjm).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hMEq]
    have h64 := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjm hndM MktOff.insurance.toNat (by rw [hOr, hMSz0]; decide)
    rw [hOr] at h64
    have h0' : byteArrayReadU64 mA.data MktOff.insurance.toNat = 0 := by simpa [UInt64.ofNat_toNat] using h64.symm.trans hIns0
    rw [h0'] at hMInsPos; exact absurd hMInsPos (by decide)
  have hUnchKey : ∀ (k : Pubkey) (old : ChainAcct), c.accts k = some old → k ≠ (metas[jm]'hjm).key →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data := fun k old hOld hneK => by
    obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k old hB hOld
      fun j hj hkj hnd => by
        have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
        have ⟨a1, a2, a3⟩ := hUnchNe j hj hnd (fun h => by subst h; exact hneK hkj.symm)
        exact ⟨a1, a2, fun x hx => a3 x (by rw [hOr]; exact hx)⟩
    exact ⟨a', hA', hO, hD⟩
  have hInv0 := hInv
  obtain ⟨⟨dexA, vA, _, hDAcc, hVAcc, _, hDSz0, _, _, hVInit, _, _, _, _, _⟩,
    ⟨pA, hPAcc, _, hPSz0, _, _, _, _, _⟩, ⟨mA, hMAcc, _, _, _, _, _, _, _, _⟩,
    ⟨rA, hRAcc, _, hRSz0, _, _, _⟩, hRew0⟩ := hInv
  apply chainStepOk_of_data_unchanged df hInv0
  · obtain ⟨a', hA', hO, hD⟩ := hUnchKey df.dexKey dexA hDAcc (fun h => by have hE : dexA.data.size = MktOff.size.toNat := (by unfold Chain.acctOrEmpty at hMSz; rw [← h, hDAcc] at hMSz; exact hMSz); rw [hDSz0] at hE; exact absurd hE (by decide))
    exact ⟨a', hA', fun x hx => by rw [hDAcc] at hx; cases hx; exact ⟨hO, hD⟩⟩
  · intro vA1 hV1; rw [hVAcc] at hV1; cases hV1
    obtain ⟨a', hA', hO, hD⟩ := hUnchKey df.vaultTokKey vA hVAcc (fun h => by have hE : vA.data.size = MktOff.size.toNat := (by unfold Chain.acctOrEmpty at hMSz; rw [← h, hVAcc] at hMSz; exact hMSz); rw [hVInit.2.1] at hE; exact absurd hE (by decide))
    exact ⟨a', hA', ⟨hO.trans hVInit.1, by rw [hD]; exact hVInit.2.1, by unfold ChainAcct.splState; rw [hD]; exact hVInit.2.2⟩,
      by unfold ChainAcct.splOwner; rw [hD], by unfold ChainAcct.splDelegateOpt; rw [hD],
      by unfold ChainAcct.splIsNative; rw [hD], by unfold ChainAcct.splAmount; rw [hD]; exact Nat.le_refl _⟩
  · obtain ⟨a', hA', hO, hD⟩ := hUnchKey pKey pA hPAcc (fun h => by have hE : pA.data.size = MktOff.size.toNat := (by unfold Chain.acctOrEmpty at hMSz; rw [← h, hPAcc] at hMSz; exact hMSz); rw [hPSz0] at hE; exact absurd hE (by decide))
    exact ⟨a', hA', fun x hx => by rw [hPAcc] at hx; cases hx; exact ⟨hO, hD⟩⟩
  · obtain ⟨a', hA', hO, hD⟩ := hUnchKey mKey mA hMAcc hMNe.symm
    exact ⟨a', hA', fun x hx => by rw [hMAcc] at hx; cases hx; exact ⟨hO, hD⟩⟩
  · obtain ⟨a', hA', hO, hD⟩ := hUnchKey rKey rA hRAcc (fun h => by have hE : rA.data.size = MktOff.size.toNat := (by unfold Chain.acctOrEmpty at hMSz; rw [← h, hRAcc] at hMSz; exact hMSz); rw [hRSz0] at hE; exact absurd hE (by decide))
    exact ⟨a', hA', fun x hx => by rw [hRAcc] at hx; cases hx; exact ⟨hO, hD⟩⟩
  · exact commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hRew0 fun k j hj hkj hnd hWrt hOwn hSz hMag => by
      by_cases hEqM : j = jm
      · subst hEqM; have ⟨hO, hL⟩ := hHdrUnch j hj hnd
        cases hC : c.accts k with
        | none =>
          have hEmp : (c.acctOrEmpty (metas[j]'hj).key).data.size = 0 := by unfold Chain.acctOrEmpty; rw [hkj, hC]; rfl
          rw [hMSz] at hEmp; exact absurd hEmp (by decide)
        | some old =>
          have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hC]
          obtain ⟨a', hA', hAOwn, _, _, _, hAU32, hAU64, _⟩ :=
            commitTx_writable_slot_read c metas signers ix df.percProgId sPost k old hB hC j hj hkj hnd hWrt hO hL
          have hA'Eq : a' = readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable := by
            obtain ⟨j', hj', hkj', hnd', hc'⟩ := commitTx_writable_slot c metas signers sPost hWrt
            have hjj : j' = j := if h : j' = j then h else absurd (hkj'.trans hkj.symm) (txAccSpecs_nonDup_key_ne c metas signers hj' hj h hnd' hnd)
            subst j'; rw [hc'] at hA'; cases hA'; rfl
          rw [← hA'Eq] at hOwn hSz hMag ⊢
          have hOldSz : old.data.size = MktOff.size.toNat := by rw [← hOr]; exact hMSz
          have hPreMag : byteArrayReadU32 old.data MktOff.magic.toNat = MAGIC_MARKET := by
            rw [hAU32 MktOff.magic.toNat (by rw [hOldSz]; decide), UInt64.ofNat_toNat, hMag'] at hMag
            have h := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd MktOff.magic.toNat (by rw [hOr, hOldSz]; decide)
            rw [hOr] at h; rw [← h, UInt64.ofNat_toNat]; exact hMag
          have hPreRew := hRew0 k old hC (hAOwn.symm.trans hOwn) hOldSz hPreMag
          rw [hAU64 MktOff.rewardBps.toNat (by rw [hOldSz]; decide), UInt64.ofNat_toNat, hRew']
          have h := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hj hnd MktOff.rewardBps.toNat (by rw [hOr, hOldSz]; decide)
          rw [hOr] at h; rw [show sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.rewardBps) =
            byteArrayReadU64 old.data MktOff.rewardBps.toNat by simpa [UInt64.ofNat_toNat] using h]
          exact hPreRew
      · have hM := hUnchNe j hj hnd hEqM
        exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hRew0 k j hj hkj hnd
          ⟨hM.1, hM.2.1, fun x hx => hM.2.2 x (by rw [hkj]; exact hx)⟩ hOwn hSz hMag

/-- **Op 19 (`CloseAccount`)** on `serializeTx` → `commitTx`. -/
theorem targetTx_op19_ok
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hNotSig : u ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  obtain ⟨acc, auth, destRaw, dest, _, progPtr, sz, hP3, hResDup, hAuthSig, hAccOwn, hSzLe, hKind, hBody⟩ :=
    UserSecurity.compiled_op19_closeAccount_spec hCall
  obtain ⟨n, h0, _, _, hRAcc, hRAuth, hRDestRaw⟩ := UserSecurity.parse3_reach hP3
  have ⟨ndAcc, ndAuth, hAccNeDestK⟩ : sPre.mem acc = ABI.nonDupMarker ∧ sPre.mem auth = ABI.nonDupMarker ∧
      LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr acc) ≠ LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr dest) := by
    unfold Program.handleCloseAccount at hCall
    obtain ⟨⟨_, _, _, _, _⟩, s0, hp0, k0⟩ := bind_ok_elim hCall; have _ := UserSecurity.parse3_ok_pure hp0; subst s0
    rw [hP3] at hp0; cases hp0
    obtain ⟨_, a1, ha1, k0⟩ := bind_ok_elim k0; have ⟨d1, _⟩ := perc_requireNonDup_ok ha1; subst a1
    obtain ⟨_, a2, ha2, k0⟩ := bind_ok_elim k0; have ⟨d2, _⟩ := perc_requireNonDup_ok ha2; subst a2
    obtain ⟨d0, a3, ha3, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.resolveDup_ok_pure ha3; subst a3
    rw [hResDup] at ha3; cases ha3
    obtain ⟨_, a4, ha4, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure ha4; subst a4
    obtain ⟨_, a5, ha5, k0⟩ := bind_ok_elim k0; rw [UserSecurity.requireWritable_ok_pure ha5] at k0
    obtain ⟨_, a6, ha6, k0⟩ := bind_ok_elim k0; rw [UserSecurity.requireWritable_ok_pure ha6] at k0
    obtain ⟨_, a7, ha7, _⟩ := bind_ok_elim k0; have ⟨_, hNe⟩ := requireKeyNe_ok ha7
    exact ⟨d1, d2, hNe⟩
  have ⟨hRDest, ndDest⟩ : UserSecurity.AccInTx n acc sPre dest ∧ sPre.mem dest = ABI.nonDupMarker := by
    rcases resolveDup_nonDup ndAuth hResDup with ⟨rfl, hnd⟩ | rfl
    · exact ⟨hRDestRaw, hnd⟩
    · exact ⟨hRAuth, ndAuth⟩
  obtain ⟨ja, hja, hAEq, _, hndAFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRAcc
  obtain ⟨jau, hjau, hAuEq, _, hndAuFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRAuth
  obtain ⟨jdst, hjdst, hDstEq, _, hndDstFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRDest
  have hndA := hndAFn ndAcc; have hndAu := hndAuFn ndAuth; have hndDst := hndDstFn ndDest
  subst hAEq; subst hAuEq; subst hDstEq
  have hANeDst : ja ≠ jdst := fun h => by subst h; exact hAccNeDestK rfl
  have hIa := slotInfo c metas signers ix df.percProgId hB hja hndA
  have hSzLeC : sz.toNat ≤ (c.acctOrEmpty (metas[ja]'hja).key).data.size := by
    have hSzLt := hB.2.1 (metas[ja]'hja) (List.getElem_mem hja)
    rw [hIa.2.2.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)] at hSzLe
    exact hSzLe
  have hVBA := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hja hndA (sz := sz) hSzLeC
  have hVBDst := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjdst hndDst (sz := 0) (Nat.zero_le _)
  have hDisjADst : UserSecurity.spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) ja)) sz
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdst + ABI.accLamportsOffset) 8 := by
    have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hja hjdst hANeDst hndA hndDst
    have hPDa := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) ja) (by omega)
    have hIdst := slotInfo c metas signers ix df.percProgId hB hjdst hndDst
    have hL72 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdst + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdst).toNat + 72 :=
      u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
    unfold UserSecurity.spansDisjoint; rw [hPDa, hL72]; have : (8 : UInt64).toNat = 8 := rfl
    rcases hD with d | d
    · left; omega
    · right; omega
  obtain ⟨hClosed, hFrame⟩ := hBody hVBA hVBDst hDisjADst
  have hHdrUnch : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) := fun j hj hnd => by
    have hNB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1
    have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) →
        sPost.mem x = sPre.mem x := fun x hx => by
      have hb := hNB x hx
      apply hFrame x
      · by_cases h : j = ja
        · subst h; intro hin; unfold UserSecurity.inSpan at hin
          have hPDa := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega); rw [hPDa] at hin; omega
        · intro hin; have hPDa := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) ja) (by omega)
          unfold UserSecurity.inSpan at hin; rw [hPDa] at hin
          have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hja h hnd hndA; rcases hD with d | d <;> omega
      · by_cases h : j = ja
        · subst h; exact hb.2.2.2.2.2.1
        · exact (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hja h hnd hndA x (by omega) (by omega)).2.2.2.1
      · by_cases h : j = jdst
        · subst h; exact hb.2.2.2.2.2.1
        · exact (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjdst h hnd hndDst x (by omega) (by omega)).2.2.2.1
    exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
  have hUnchNe : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ ja →
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        sPost.mem x = sPre.mem x) := fun j hj hnd hne => by
    have ⟨hO, hL⟩ := hHdrUnch j hj hnd
    have hDB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2
    refine ⟨hO, hL, fun x hx => ?_⟩
    have hb := hDB x hx
    apply hFrame x
    · intro hin; have hPDa := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) ja) (by omega)
      unfold UserSecurity.inSpan at hin; rw [hPDa] at hin
      have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hja hne hnd hndA; rcases hD with d | d <;> omega
    · exact (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hja hne hnd hndA x (by omega) (by omega)).2.2.2.1
    · by_cases h : j = jdst
      · subst h; exact hb.2.2.2.1
      · exact (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjdst h hnd hndDst x (by omega) (by omega)).2.2.2.1
  have hUnchKey : ∀ (k : Pubkey) (old : ChainAcct), c.accts k = some old → k ≠ (metas[ja]'hja).key →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data := fun k old hOld hneK => by
    obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k old hB hOld
      fun j hj hkj hnd => by
        have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
        have ⟨a1, a2, a3⟩ := hUnchNe j hj hnd (fun h => by subst h; exact hneK hkj.symm)
        exact ⟨a1, a2, fun x hx => a3 x (by rw [hOr]; exact hx)⟩
    exact ⟨a', hA', hO, hD⟩
  have hIau := slotInfo c metas signers ix df.percProgId hB hjau hndAu
  have hAuSig : (metas[jau]'hjau).key ∈ signers := hIau.2.2.2.2.2.2.2.1.mp hAuthSig
  have hProgEq : LeanSVM.Verify.readPubkey sPre progPtr = df.percProgId :=
    parseIxOnly_progId_eq c metas signers ix df.percProgId hB h0
  have hInv0 := hInv
  obtain ⟨⟨dexA, vA, _, hDAcc, hVAcc, _, hDSz0, hDMag, _, hVInit, _, _, _, _, _⟩,
    ⟨pA, hPAcc, _, hPSz0, hPMag, _, hPOwner, _, _⟩,
    ⟨mA, hMAcc, _, hMSz0, hMMag, _, hMSt, _, _, _⟩,
    ⟨rA, hRAcc, _, hRSz0, hRMag, hROwner, _⟩, hRew0⟩ := hInv
  have hNeD : df.dexKey ≠ (metas[ja]'hja).key := fun h => by
    have hOr : c.acctOrEmpty (metas[ja]'hja).key = dexA := by unfold Chain.acctOrEmpty; rw [← h, hDAcc]
    have hM := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hja hndA 0 (by rw [hOr, hDSz0]; decide)
    dsimp only at hM; rw [hOr, show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at hM
    rcases hKind with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ <;> (rw [hM, show (0 : Nat) = DexOff.magic.toNat from rfl, hDMag] at hm; exact absurd hm (by decide))
  have hNeV : df.vaultTokKey ≠ (metas[ja]'hja).key := fun h => by
    have hOr : c.acctOrEmpty (metas[ja]'hja).key = vA := by unfold Chain.acctOrEmpty; rw [← h, hVAcc]
    have hO : vA.owner = df.percProgId := by rw [← hOr, ← hIa.2.2.2.2.1]; exact (readPubkey_eq_of_user hAccOwn).trans hProgEq
    exact df.percProgNeSpl (hO.symm.trans hVInit.1)
  have hNeP : pKey ≠ (metas[ja]'hja).key := fun h => by
    have hOr : c.acctOrEmpty (metas[ja]'hja).key = pA := by unfold Chain.acctOrEmpty; rw [← h, hPAcc]
    have hM := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hja hndA 0 (by rw [hOr, hPSz0]; decide)
    dsimp only at hM; rw [hOr, show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at hM
    rcases hKind with ⟨_, _, hEqO, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩
    · have h56 := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hja hndA PflOff.owner.toNat (by rw [hOr, hPSz0]; decide)
      rw [hOr] at h56
      have hEqU : (metas[jau]'hjau).key = u := by
        rw [← hIau.2.2.2.1, readPubkey_eq_of_user hEqO]; simpa [UInt64.ofNat_toNat] using h56.trans hPOwner
      exact hNotSig (hEqU ▸ hAuSig)
    · rw [hM, show (0 : Nat) = PflOff.magic.toNat from rfl, hPMag] at hm; exact absurd hm (by decide)
    · rw [hM, show (0 : Nat) = PflOff.magic.toNat from rfl, hPMag] at hm; exact absurd hm (by decide)
  have hNeM : mKey ≠ (metas[ja]'hja).key := fun h => by
    have hOr : c.acctOrEmpty (metas[ja]'hja).key = mA := by unfold Chain.acctOrEmpty; rw [← h, hMAcc]
    have hM := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hja hndA 0 (by rw [hOr, hMSz0]; decide)
    dsimp only at hM; rw [hOr, show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at hM
    rcases hKind with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨_, _, hStT⟩
    · rw [hM, show (0 : Nat) = MktOff.magic.toNat from rfl, hMMag] at hm; exact absurd hm (by decide)
    · rw [hM, show (0 : Nat) = MktOff.magic.toNat from rfl, hMMag] at hm; exact absurd hm (by decide)
    · have hSt := hIa.2.2.2.2.2.2.2.2 MktOff.status.toNat (by rw [hOr, hMSz0]; decide)
      rw [hOr, show UInt64.ofNat MktOff.status.toNat = MktOff.status from rfl] at hSt; exact hMSt (hSt.symm.trans hStT)
  have hNeR : rKey ≠ (metas[ja]'hja).key := fun h => by
    have hOr : c.acctOrEmpty (metas[ja]'hja).key = rA := by unfold Chain.acctOrEmpty; rw [← h, hRAcc]
    have hM := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hja hndA 0 (by rw [hOr, hRSz0]; decide)
    dsimp only at hM; rw [hOr, show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at hM
    rcases hKind with ⟨hm, _⟩ | ⟨_, _, hEqO, _⟩ | ⟨hm, _⟩
    · rw [hM, show (0 : Nat) = InsOff.magic.toNat from rfl, hRMag] at hm; exact absurd hm (by decide)
    · have h16 := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hja hndA InsOff.owner.toNat (by rw [hOr, hRSz0]; decide)
      rw [hOr] at h16
      have hEqU : (metas[jau]'hjau).key = u := by
        rw [← hIau.2.2.2.1, readPubkey_eq_of_user hEqO]; simpa [UInt64.ofNat_toNat] using h16.trans hROwner
      exact hNotSig (hEqU ▸ hAuSig)
    · rw [hM, show (0 : Nat) = InsOff.magic.toNat from rfl, hRMag] at hm; exact absurd hm (by decide)
  apply chainStepOk_of_data_unchanged df hInv0
  · obtain ⟨a', hA', hO, hD⟩ := hUnchKey df.dexKey dexA hDAcc hNeD
    exact ⟨a', hA', fun x hx => by rw [hDAcc] at hx; cases hx; exact ⟨hO, hD⟩⟩
  · intro vA1 hV1; rw [hVAcc] at hV1; cases hV1
    obtain ⟨a', hA', hO, hD⟩ := hUnchKey df.vaultTokKey vA hVAcc hNeV
    exact ⟨a', hA', ⟨hO.trans hVInit.1, by rw [hD]; exact hVInit.2.1, by unfold ChainAcct.splState; rw [hD]; exact hVInit.2.2⟩,
      by unfold ChainAcct.splOwner; rw [hD], by unfold ChainAcct.splDelegateOpt; rw [hD],
      by unfold ChainAcct.splIsNative; rw [hD], by unfold ChainAcct.splAmount; rw [hD]; exact Nat.le_refl _⟩
  · obtain ⟨a', hA', hO, hD⟩ := hUnchKey pKey pA hPAcc hNeP
    exact ⟨a', hA', fun x hx => by rw [hPAcc] at hx; cases hx; exact ⟨hO, hD⟩⟩
  · obtain ⟨a', hA', hO, hD⟩ := hUnchKey mKey mA hMAcc hNeM
    exact ⟨a', hA', fun x hx => by rw [hMAcc] at hx; cases hx; exact ⟨hO, hD⟩⟩
  · obtain ⟨a', hA', hO, hD⟩ := hUnchKey rKey rA hRAcc hNeR
    exact ⟨a', hA', fun x hx => by rw [hRAcc] at hx; cases hx; exact ⟨hO, hD⟩⟩
  · exact commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hRew0 fun k j hj hkj hnd _ hOwn hSz hMag => by
      by_cases hEqA : j = ja
      · subst hEqA; exfalso
        have hPDa := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
        unfold readChainAcctFromSlot at hSz hMag; dsimp only at hSz hMag
        have hLenEq : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset)).toNat = MktOff.size.toNat := by
          rw [ChainCommit.readByteArray_size] at hSz; exact hSz
        rw [show MktOff.magic.toNat = 0 from rfl, ChainCommit.byteArrayReadU32_readByteArray sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset)).toNat 0 (by rw [hLenEq]; decide) (by rw [hPDa, hLenEq]; have : MktOff.size.toNat = 416 := rfl; omega), show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0, hClosed] at hMag
        exact absurd hMag (by decide)
      · have hM := hUnchNe j hj hnd hEqA
        exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hRew0 k j hj hkj hnd
          ⟨hM.1, hM.2.1, fun x hx => hM.2.2 x (by rw [hkj]; exact hx)⟩ hOwn hSz hMag

/-- **Op 22 (`SetPortfolioMatcher`)** on `serializeTx` → `commitTx`. -/
theorem targetTx_op22_ok
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hNotSig : u ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  obtain ⟨n, pfl, owner, _, _, h0, hn2, hOwnCur, hOwnSig, _, hPLen, _, hOwnKey, hBody⟩ :=
    UserSecurity.compiled_op22_setPortfolioMatcher_spec hCall
  have ⟨ndP, ndO⟩ : sPre.mem pfl = ABI.nonDupMarker ∧ sPre.mem owner = ABI.nonDupMarker := by
    unfold Program.handleSetPortfolioMatcher at hCall
    obtain ⟨⟨_, _, _, _⟩, s0, hp0, k0⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseIxOnly_ok_pure hp0; subst s0
    rw [h0] at hp0; cases hp0
    obtain ⟨_, a1, ha1, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha1; subst a1
    obtain ⟨o0, a2, ha2, k0⟩ := bind_ok_elim k0; have _ := UserSecurity.nextCursor_ok_pure ha2; subst a2; rw [hOwnCur] at ha2; cases ha2
    obtain ⟨_, a3, ha3, k0⟩ := bind_ok_elim k0; have ⟨d1, _⟩ := perc_requireNonDup_ok ha3; subst a3
    obtain ⟨_, a4, ha4, _⟩ := bind_ok_elim k0; have ⟨d2, _⟩ := perc_requireNonDup_ok ha4
    exact ⟨d1, d2⟩
  have hRP : UserSecurity.AccInTx n pfl sPre pfl := ⟨0, by omega, .zero⟩
  have hRO : UserSecurity.AccInTx n pfl sPre owner := ⟨1, by omega, .next .zero hOwnCur⟩
  obtain ⟨jp, hjp, hPEq, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRP
  obtain ⟨jo, hjo, hOEq, _, hndOFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRO
  have hndP := hndPFn ndP; have hndO := hndOFn ndO
  subst hPEq; subst hOEq
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  have hVBP := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjp hndP (sz := PflOff.size) (by rw [hPSz]; decide)
  obtain ⟨_, _, hFrame⟩ := hBody hVBP
  have hIp := slotInfo c metas signers ix df.percProgId hB hjp hndP
  have hPDp := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) (by omega)
  have hMcAddr : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) + PflOff.matcherCtx).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp).toNat + 88 + 112 := by
    rw [u64_add_toNat_noWrap (by rw [hPDp]; have : PflOff.matcherCtx.toNat = 112 := rfl; omega), hPDp]; rfl
  have hHdrUnch : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) := fun j hj hnd => by
    have hNB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1
    have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) →
        sPost.mem x = sPre.mem x := fun x hx => by
      have hb := hNB x hx
      apply hFrame x; intro hin; unfold UserSecurity.inSpan at hin; rw [hMcAddr] at hin
      have : (32 : UInt64).toNat = 32 := rfl
      by_cases h : j = jp
      · subst h; omega
      · have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hjp h hnd hndP; rcases hD with d | d <;> omega
    exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
  have hUnchNe : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ jp →
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        sPost.mem x = sPre.mem x) := fun j hj hnd hne => by
    have ⟨hO, hL⟩ := hHdrUnch j hj hnd
    have hDB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2
    refine ⟨hO, hL, fun x hx => ?_⟩
    have hb := hDB x hx
    apply hFrame x; intro hin; unfold UserSecurity.inSpan at hin; rw [hMcAddr] at hin
    have : (32 : UInt64).toNat = 32 := rfl
    have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hjp hne hnd hndP; rcases hD with d | d <;> omega
  have hUnchKey : ∀ (k : Pubkey) (old : ChainAcct), c.accts k = some old → k ≠ (metas[jp]'hjp).key →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data := fun k old hOld hneK => by
    obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k old hB hOld
      fun j hj hkj hnd => by
        have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
        have ⟨a1, a2, a3⟩ := hUnchNe j hj hnd (fun h => by subst h; exact hneK hkj.symm)
        exact ⟨a1, a2, fun x hx => a3 x (by rw [hOr]; exact hx)⟩
    exact ⟨a', hA', hO, hD⟩
  have hInv0 := hInv
  obtain ⟨⟨dexA, vA, _, hDAcc, hVAcc, _, hDSz0, _, _, hVInit, _, _, _, _, _⟩,
    ⟨pA, hPAcc, _, hPSz0, _, _, hPOwner, _, _⟩, ⟨mA, hMAcc, _, hMSz0, _, _, _, _, _, _⟩,
    ⟨rA, hRAcc, _, hRSz0, _, _, _⟩, hRew0⟩ := hInv
  have hNeP : pKey ≠ (metas[jp]'hjp).key := fun h => by
    have hOr : c.acctOrEmpty (metas[jp]'hjp).key = pA := by unfold Chain.acctOrEmpty; rw [← h, hPAcc]
    have hIo := slotInfo c metas signers ix df.percProgId hB hjo hndO
    have hInSig : (metas[jo]'hjo).key ∈ signers := hIo.2.2.2.2.2.2.2.1.mp hOwnSig
    have h56 := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjp hndP PflOff.owner.toNat (by rw [hOr, hPSz0]; decide)
    rw [hOr] at h56
    have hEqU : (metas[jo]'hjo).key = u := by
      rw [← hIo.2.2.2.1, readPubkey_eq_of_user hOwnKey]; simpa [UInt64.ofNat_toNat] using h56.trans hPOwner
    exact hNotSig (hEqU ▸ hInSig)
  apply chainStepOk_of_data_unchanged df hInv0
  · obtain ⟨a', hA', hO, hD⟩ := hUnchKey df.dexKey dexA hDAcc (fun h => by have hE : dexA.data.size = PflOff.size.toNat := (by unfold Chain.acctOrEmpty at hPSz; rw [← h, hDAcc] at hPSz; exact hPSz); rw [hDSz0] at hE; exact absurd hE (by decide))
    exact ⟨a', hA', fun x hx => by rw [hDAcc] at hx; cases hx; exact ⟨hO, hD⟩⟩
  · intro vA1 hV1; rw [hVAcc] at hV1; cases hV1
    obtain ⟨a', hA', hO, hD⟩ := hUnchKey df.vaultTokKey vA hVAcc (fun h => by have hE : vA.data.size = PflOff.size.toNat := (by unfold Chain.acctOrEmpty at hPSz; rw [← h, hVAcc] at hPSz; exact hPSz); rw [hVInit.2.1] at hE; exact absurd hE (by decide))
    exact ⟨a', hA', ⟨hO.trans hVInit.1, by rw [hD]; exact hVInit.2.1, by unfold ChainAcct.splState; rw [hD]; exact hVInit.2.2⟩,
      by unfold ChainAcct.splOwner; rw [hD], by unfold ChainAcct.splDelegateOpt; rw [hD],
      by unfold ChainAcct.splIsNative; rw [hD], by unfold ChainAcct.splAmount; rw [hD]; exact Nat.le_refl _⟩
  · obtain ⟨a', hA', hO, hD⟩ := hUnchKey pKey pA hPAcc hNeP
    exact ⟨a', hA', fun x hx => by rw [hPAcc] at hx; cases hx; exact ⟨hO, hD⟩⟩
  · obtain ⟨a', hA', hO, hD⟩ := hUnchKey mKey mA hMAcc (fun h => by have hE : mA.data.size = PflOff.size.toNat := (by unfold Chain.acctOrEmpty at hPSz; rw [← h, hMAcc] at hPSz; exact hPSz); rw [hMSz0] at hE; exact absurd hE (by decide))
    exact ⟨a', hA', fun x hx => by rw [hMAcc] at hx; cases hx; exact ⟨hO, hD⟩⟩
  · obtain ⟨a', hA', hO, hD⟩ := hUnchKey rKey rA hRAcc (fun h => by have hE : rA.data.size = PflOff.size.toNat := (by unfold Chain.acctOrEmpty at hPSz; rw [← h, hRAcc] at hPSz; exact hPSz); rw [hRSz0] at hE; exact absurd hE (by decide))
    exact ⟨a', hA', fun x hx => by rw [hRAcc] at hx; cases hx; exact ⟨hO, hD⟩⟩
  · exact commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hRew0 fun k j hj hkj hnd _ hOwn hSz hMag => by
      by_cases hEqP : j = jp
      · subst hEqP; have ⟨_, hL⟩ := hHdrUnch j hj hnd; have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
        have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
        have hLenEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = UInt64.ofNat PflOff.size.toNat := by
          rw [readU64_eq_of_memEqRange (by rw [hP80]; omega) fun x hx => hL x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, hx.2⟩), hI.2.2.2.2.2.2.1, hPSz]
        unfold readChainAcctFromSlot at hSz; dsimp only at hSz; rw [ChainCommit.readByteArray_size, hLenEq] at hSz; exact absurd hSz (by decide)
      · have hM := hUnchNe j hj hnd hEqP
        exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hRew0 k j hj hkj hnd
          ⟨hM.1, hM.2.1, fun x hx => hM.2.2 x (by rw [hkj]; exact hx)⟩ hOwn hSz hMag

end Percolator.Verify.ChainTargetPure
