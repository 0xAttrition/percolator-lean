/-
  Percolator.Verify.ChainTargetSpl
  **Discharged `ChainStep.targetTx` Preservation — SPL-CPI Opcodes 6, 7, 20, 21 + Shared SPL Helpers**:

  Proves `ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost)` directly on
  `serializeTx c metas signers ix df.percProgId` under `defaultCpiHandler` for:
    - Op 6  (`DepositCollateral`)
    - Op 7  (`WithdrawCollateral`)
    - Op 20 (`SweepSurplus`)
    - Op 21 (`ClaimReward`)

  Plus shared SPL/PDA/vault-pair commit helpers reused by `ChainTargetSpl2` (Ops 8, 9, 12).
  Every opcode splits cleanly on `dex.key = df.dexKey`:
    - Real DEX (`dex.key = df.dexKey`): swaps `defaultCpiHandler → safeSplCpiHandler` via
      `op*_swap_or_general`, then applies existing `compiled_op*_spec` with
      `safeSplCpiHandler_splLaw` (ZERO re-proving of protocol arithmetic!).
    - Foreign DEX (`dex.key ≠ df.dexKey`): uses the general `defaultCpiHandler` frame +
      Ed25519 off-curve / TCB PDA separation (`foreign_vault_not_pda_src`,
      `foreign_vault_not_user_src`) + `commitTx_spl_credit_preserves`.

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.ChainTargetPure

namespace Percolator.Verify.ChainTargetSpl

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input
open LeanSVM.Verify
open Percolator
open Percolator.Verify
open Percolator.Verify.ChainCpi
open Percolator.Verify.ChainDispatch
open Percolator.Verify.ChainSplCpi
open Percolator.Verify.ChainSplLaws
open Percolator.Verify.ChainOpFrames
open Percolator.Verify.ChainOpSplSwaps
open Percolator.Verify.ChainCommit
open Percolator.Verify.ChainTargetPure

/-! ===========================================================================
    SECTION 1: SHARED SPL-CPI HELPERS (REUSED BY `ChainTargetSpl2` FOR OPS 8/9/12)
    =========================================================================== -/

theorem slotInfo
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

theorem slot_size_eq_of_readU64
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

/-- Disjointness between slot `i`'s 88-byte header (`HdrDisj`) and slot `j`'s data `[0..sz)` (holds EVEN when `i = j`!). -/
theorem slot_hdrDisj_any
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {i j : Nat} (hi : i < metas.length) (hj : j < metas.length)
    (hndI : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndJ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {sz : UInt64} (hsz : sz.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size) :
    UserSecurity.HdrDisj (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) sz := by
  have hIj := slotInfo c metas signers ix progId hB hj hndJ
  have hPDj := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
  unfold UserSecurity.HdrDisj UserSecurity.spansDisjoint
  rw [hPDj]; have : (88 : UInt64).toNat = 88 := rfl
  by_cases hne : i = j
  · subst hne; left; omega
  · have hD := serializeTx_nonDup_disj_slots c metas signers ix progId hB hi hj hne hndI hndJ
    rcases hD with d | d
    · left; omega
    · right; omega

/-- Disjointness between slot `i`'s 32-byte key (`keyPtr`) and slot `j`'s data `[0..sz)` (holds EVEN when `i = j`!). -/
theorem slot_keyDisj_any
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {i j : Nat} (hi : i < metas.length) (hj : j < metas.length)
    (hndI : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndJ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {sz : UInt64} (hsz : sz.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size) :
    UserSecurity.spansDisjoint (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) 32
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) sz := by
  have hIi := slotInfo c metas signers ix progId hB hi hndI
  have hIj := slotInfo c metas signers ix progId hB hj hndJ
  have hKi := keyPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (by omega)
  have hPDj := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
  unfold UserSecurity.spansDisjoint; rw [hKi, hPDj]; have : (32 : UInt64).toNat = 32 := rfl
  by_cases hne : i = j
  · subst hne; left; omega
  · have hD := serializeTx_nonDup_disj_slots c metas signers ix progId hB hi hj hne hndI hndJ
    rcases hD with d | d
    · left; omega
    · right; omega

/-- Disjointness between slot `i`'s data `[0..sz)` and slot `j`'s 32-byte key (`keyPtr`) (holds EVEN when `i = j`!). -/
theorem slot_dataDisj_key_any
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {i j : Nat} (hi : i < metas.length) (hj : j < metas.length)
    (hndI : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndJ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {sz : UInt64} (hsz : sz.toNat ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size) :
    UserSecurity.spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) sz
      (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) 32 := by
  have h := slot_keyDisj_any c metas signers ix progId hB hj hi hndJ hndI hsz
  unfold UserSecurity.spansDisjoint at h ⊢; exact h.symm

/-- Extract SPL Token v1 fields of `vaultPda` slot `jv` when `(metas[jd]).key = df.dexKey` and
    `vaultPda.key = dex.vaultPda`. -/
theorem spl_slot_info_of_chainDex
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hB : AgaveTxBounds c metas signers ix)
    (hDex0 : ChainDexConserved df c)
    {jd jv : Nat} (hjd : jd < metas.length) (hjv : jv < metas.length)
    (hndD : ((txAccSpecs c metas signers)[jd]'(by rw [txAccSpecs_length]; exact hjd)).isDup = false)
    (hndV : ((txAccSpecs c metas signers)[jv]'(by rw [txAccSpecs_length]; exact hjv)).isDup = false)
    (hDexEq : (metas[jd]'hjd).key = df.dexKey)
    (hVpLink : LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId)
        (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) =
      LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultPda)) :
    let sPre := serializeTx c metas signers ix df.percProgId
    let pV := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv
    (metas[jv]'hjv).key = df.vaultTokKey ∧
    (c.acctOrEmpty (metas[jv]'hjv).key).data.size = 165 ∧
    sPre.readU32 (AccountView.dataPtr pV + 109) = 0 ∧
    LeanSVM.Verify.readPubkey sPre (AccountView.dataPtr pV + 32) = df.vaultPdaKey ∧
    sPre.readU32 (AccountView.dataPtr pV + 72) = 0 := by
  dsimp only
  obtain ⟨dexA, vA, _, hDAcc, hVAcc, _, hDSz0, _, hDVp, hVInit, hVOwn, hVDel, hVNat, _, _⟩ := hDex0
  have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
  have hIv := slotInfo c metas signers ix df.percProgId hB hjv hndV
  have hOrD : c.acctOrEmpty (metas[jd]'hjd).key = dexA := by unfold Chain.acctOrEmpty; rw [hDexEq, hDAcc]
  have hVpD := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjd hndD DexOff.vaultPda.toNat (by rw [hOrD, hDSz0]; decide)
  rw [hOrD, show UInt64.ofNat DexOff.vaultPda.toNat = DexOff.vaultPda from rfl] at hVpD
  have hVpKey : (metas[jv]'hjv).key = df.vaultTokKey := by
    rw [← hIv.2.2.2.1, hVpLink, hVpD]; exact hDVp
  have hOrV : c.acctOrEmpty (metas[jv]'hjv).key = vA := by unfold Chain.acctOrEmpty; rw [hVpKey, hVAcc]
  have hVSz : (c.acctOrEmpty (metas[jv]'hjv).key).data.size = 165 := by rw [hOrV]; exact hVInit.2.1
  have hNat := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hjv hndV 109 (by rw [hVSz]; decide)
  have hOwn := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjv hndV 32 (by rw [hVSz]; decide)
  have hDel := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hjv hndV 72 (by rw [hVSz]; decide)
  rw [hOrV, show UInt64.ofNat 109 = (109 : UInt64) from rfl] at hNat
  rw [hOrV, show UInt64.ofNat 32 = (32 : UInt64) from rfl] at hOwn
  rw [hOrV, show UInt64.ofNat 72 = (72 : UInt64) from rfl] at hDel
  exact ⟨hVpKey, hVSz, hNat.trans hVNat, hOwn.trans hVOwn, hDel.trans hVDel⟩

/-- Foreign-DEX helper: a PDA-signed `vaultPda` slot CANNOT be `df.vaultTokKey` when `dex.key ≠ df.dexKey`! -/
theorem foreign_vault_not_pda_src
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners : Pubkey → Prop}
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ tcb.isOffCurve k)
    (hB : AgaveTxBounds c metas signers ix)
    (hDex0 : ChainDexConserved df c)
    {jd jv : Nat} (hjd : jd < metas.length) (hjv : jv < metas.length)
    (hndD : ((txAccSpecs c metas signers)[jd]'(by rw [txAccSpecs_length]; exact hjd)).isDup = false)
    (hndV : ((txAccSpecs c metas signers)[jv]'(by rw [txAccSpecs_length]; exact hjv)).isDup = false)
    (hDexNe : (metas[jd]'hjd).key ≠ df.dexKey)
    (hTcbClause :
      (serializeTx c metas signers ix df.percProgId).callerProgramId = pubkeyToBytes df.percProgId →
      LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) + 32) = df.vaultPdaKey →
      (serializeTx c metas signers ix df.percProgId).readU32
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) + 72) = 0 →
      (serializeTx c metas signers ix df.percProgId).mem
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv + ABI.accIsSignerOffset) = 0 →
      LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId)
        (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) = df.dexKey) :
    (metas[jv]'hjv).key ≠ df.vaultTokKey := by
  intro hEq
  obtain ⟨_, vA, hVpEq, _, hVAcc, _, _, _, _, hVInit, hVOwn, hVDel, _, _, _⟩ := hDex0
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
  have hIv := slotInfo c metas signers ix df.percProgId hB hjv hndV
  have hOrV : c.acctOrEmpty (metas[jv]'hjv).key = vA := by unfold Chain.acctOrEmpty; rw [hEq, hVAcc]
  have hOwn := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjv hndV 32 (by rw [hOrV, hVInit.2.1]; decide)
  have hDel := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hjv hndV 72 (by rw [hOrV, hVInit.2.1]; decide)
  rw [hOrV, show UInt64.ofNat 32 = (32 : UInt64) from rfl] at hOwn
  rw [hOrV, show UInt64.ofNat 72 = (72 : UInt64) from rfl] at hDel
  have hNotSig : (serializeTx c metas signers ix df.percProgId).mem
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv + ABI.accIsSignerOffset) = 0 :=
    Classical.byContradiction fun hne => by
      have hIn : (metas[jv]'hjv).key ∈ signers := hIv.2.2.2.2.2.2.2.1.mp hne
      rw [hEq, hVpEq] at hIn
      exact (hSign _ hIn).2 tcb.vaultPdaIsOffCurve
  have hDE := hTcbClause hRes.2.2.2.2 (hOwn.trans hVOwn) (hDel.trans hVDel) hNotSig
  exact hDexNe (hId.2.2.2.1.symm.trans hDE)

/-- Foreign-DEX helper: a user-signed source SPL account CANNOT be `df.vaultTokKey`! -/
theorem foreign_vault_not_user_src
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners : Pubkey → Prop}
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ tcb.isOffCurve k)
    (hB : AgaveTxBounds c metas signers ix)
    (hDex0 : ChainDexConserved df c)
    {jSrc jAuth : Nat} (hjSrc : jSrc < metas.length) (hjAuth : jAuth < metas.length)
    (hndSrc : ((txAccSpecs c metas signers)[jSrc]'(by rw [txAccSpecs_length]; exact hjSrc)).isDup = false)
    (hndAuth : ((txAccSpecs c metas signers)[jAuth]'(by rw [txAccSpecs_length]; exact hjAuth)).isDup = false)
    (hAuthSig : (serializeTx c metas signers ix df.percProgId).mem
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jAuth + ABI.accIsSignerOffset) ≠ 0)
    (hAuthOrDel :
      LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jSrc) + 32) =
      LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId)
        (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jAuth)) ∨
      (serializeTx c metas signers ix df.percProgId).readU32
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jSrc) + 72) = 1) :
    (metas[jSrc]'hjSrc).key ≠ df.vaultTokKey := by
  intro hEq
  obtain ⟨_, vA, _, _, hVAcc, _, _, _, _, hVInit, hVOwn, hVDel, _, _, _⟩ := hDex0
  have hIa := slotInfo c metas signers ix df.percProgId hB hjAuth hndAuth
  have hOrV : c.acctOrEmpty (metas[jSrc]'hjSrc).key = vA := by unfold Chain.acctOrEmpty; rw [hEq, hVAcc]
  have hOwn := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjSrc hndSrc 32 (by rw [hOrV, hVInit.2.1]; decide)
  have hDel := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hjSrc hndSrc 72 (by rw [hOrV, hVInit.2.1]; decide)
  rw [hOrV, show UInt64.ofNat 32 = (32 : UInt64) from rfl] at hOwn
  rw [hOrV, show UInt64.ofNat 72 = (72 : UInt64) from rfl] at hDel
  rcases hAuthOrDel with hO | hD
  · rw [hOwn, hIa.2.2.2.1] at hO
    have hSO : ChainCommit.byteArrayReadPubkey vA.data 32 = df.vaultPdaKey := hVOwn
    rw [hSO] at hO
    have hIn : (metas[jAuth]'hjAuth).key ∈ signers := hIa.2.2.2.2.2.2.2.1.mp hAuthSig
    exact (hSign _ hIn).2 (hO ▸ tcb.vaultPdaIsOffCurve)
  · rw [hDel] at hD; exact absurd (hVDel.symm.trans hD) (by decide)

/-- Shared SPL-slot non-Percolator-market discharge for `ChainDexMktRewBpsLe` when post-state
    `ownerPtr = splTokenProgId`. -/
theorem spl_slot_not_perc_mkt
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (sPost : SvmState) {k : Pubkey} {j : Nat} (_hj : j < metas.length)
    (hOwnPost : LeanSVM.Verify.readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = splTokenProgId)
    (hOwn : (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable).owner = df.percProgId) :
    False := by
  unfold readChainAcctFromSlot at hOwn; dsimp only at hOwn
  exact df.percProgNeSpl (hOwn.symm.trans hOwnPost)

/-- Shared `ChainDexMktRewBpsLe` preservation for a market slot `jm` whose pre-state is
    a `df.percProgId`-owned `MktOff.size` `MAGIC_MARKET` account and whose owner, dataLen,
    and `MktOff.rewardBps` (`[352..360)`) are unchanged. -/
theorem mkt_slot_rewBps_preserved
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix)
    (hRew0 : ChainDexMktRewBpsLe df c)
    {k : Pubkey} {jm : Nat} (hjm : jm < metas.length) (hkj : (metas[jm]'hjm).key = k)
    (hndM : ((txAccSpecs c metas signers)[jm]'(by rw [txAccSpecs_length]; exact hjm)).isDup = false)
    (hWrt : metaIsWritable metas k)
    (hMSz : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat)
    (hHdrO : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm + 40) 32 x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hHdrL : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm + 80) 8 x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hPreMag : (serializeTx c metas signers ix df.percProgId).readU32
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) = MAGIC_MARKET)
    (hRewEq : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.rewardBps) =
      (serializeTx c metas signers ix df.percProgId).readU64
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.rewardBps))
    (hOwn : (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (c.acctOrEmpty k).executable).owner = df.percProgId) :
    (byteArrayReadU64 (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (c.acctOrEmpty k).executable).data MktOff.rewardBps.toNat).toNat ≤ BPS_DEN.toNat := by
  cases hC : c.accts k with
  | none =>
    have hEmp : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = 0 := by unfold Chain.acctOrEmpty; rw [hkj, hC]; rfl
    rw [hMSz] at hEmp; exact absurd hEmp (by decide)
  | some old =>
    have hOr : c.acctOrEmpty (metas[jm]'hjm).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hC]
    obtain ⟨a', hA', hAOwn, _, _, _, _, hAU64, _⟩ :=
      commitTx_writable_slot_read c metas signers ix df.percProgId sPost k old hB hC jm hjm hkj hndM hWrt hHdrO hHdrL
    have hA'Eq : a' = readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (c.acctOrEmpty k).executable := by
      obtain ⟨j', hj', hkj', hnd', hc'⟩ := commitTx_writable_slot c metas signers sPost hWrt
      have hjj : j' = jm := if h : j' = jm then h else absurd (hkj'.trans hkj.symm) (txAccSpecs_nonDup_key_ne c metas signers hj' hjm h hnd' hndM)
      subst j'; rw [hc'] at hA'; cases hA'; rfl
    rw [← hA'Eq] at hOwn ⊢
    have hOldSz : old.data.size = MktOff.size.toNat := by rw [← hOr]; exact hMSz
    have hOldMag : byteArrayReadU32 old.data MktOff.magic.toNat = MAGIC_MARKET := by
      have h := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hjm hndM 0 (by rw [hOr, hOldSz]; decide)
      dsimp only at h; rw [hOr, show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at h
      exact h.symm.trans hPreMag
    have hPreRew := hRew0 k old hC (hAOwn.symm.trans hOwn) hOldSz hOldMag
    rw [hAU64 MktOff.rewardBps.toNat (by rw [hOldSz]; decide), show UInt64.ofNat MktOff.rewardBps.toNat = MktOff.rewardBps from rfl, hRewEq]
    have h64 := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjm hndM MktOff.rewardBps.toNat (by rw [hOr, hOldSz]; decide)
    rw [hOr, show UInt64.ofNat MktOff.rewardBps.toNat = MktOff.rewardBps from rfl] at h64
    rw [h64]; exact hPreRew

theorem with_cpi_default {s : SvmState} (h : s.cpiHandler = defaultCpiHandler) :
    { s with cpiHandler := defaultCpiHandler } = s := by
  cases s; dsimp only at h; subst h; rfl

theorem readU64_with_cpi {s : SvmState} {h : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)} {p : Ptr} :
    ({ s with cpiHandler := h }).readU64 p = s.readU64 p := rfl

theorem readU32_with_cpi {s : SvmState} {h : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)} {p : Ptr} :
    ({ s with cpiHandler := h }).readU32 p = s.readU32 p := rfl

theorem user_readPubkey_with_cpi {s : SvmState} {h : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)} {p : Ptr} :
    UserSecurity.readPubkey { s with cpiHandler := h } p = UserSecurity.readPubkey s p := rfl

theorem splBalance_with_cpi {s : SvmState} {h : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)} {a : AccountView} :
    UserSecurity.splBalance { s with cpiHandler := h } a = UserSecurity.splBalance s a := rfl

theorem dexFiveSum_with_cpi {s : SvmState} {h : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)} {p : Ptr} :
    UserSecurity.dexFiveSum { s with cpiHandler := h } p = UserSecurity.dexFiveSum s p := rfl

theorem pflCap_with_cpi {s : SvmState} {h : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)} {p : Ptr} :
    UserSecurity.pflCap { s with cpiHandler := h } p = UserSecurity.pflCap s p := rfl

theorem mem_with_cpi {s : SvmState} {h : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)} :
    ({ s with cpiHandler := h }).mem = s.mem := rfl

theorem safeSplLaw (dexKey vaultPdaKey : Pubkey) :
    UserSecurity.SplTokenV1RuntimeLaw UserSecurity.ACC_MEM_LO (safeSplCpiHandler dexKey vaultPdaKey) :=
  safeSplCpiHandler_splLaw dexKey vaultPdaKey

/-- From a succeeding `CPI.tokenTransferChecked` under `defaultCpiHandler`, `dst` MUST be
    writable (`s.mem (dst + ABI.accIsWritableOffset) ≠ 0`)! -/
theorem defaultCpi_tokenTransferChecked_dst_writable
    (tokProg src mint dst auth : AccountView) (amt : UInt64) (dec : UInt8) (s s' : SvmState)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 512 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokHi : tokProg.toNat + 88 < 2 ^ 64)
    (hSrcLo : ACC_MEM_LO.toNat ≤ src.toNat) (hSrcHi : src.toNat + 88 ≤ 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintHi : mint.toNat + 88 ≤ 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dst.toNat) (hDstHi : dst.toNat + 88 ≤ 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ auth.toNat) (hAuthHi : auth.toNat + 88 ≤ 2 ^ 64)
    (hTokProg : LeanSVM.Verify.readPubkey s (AccountView.keyPtr tokProg) = LeanSVM.Verify.splTokenProgId)
    (hCall : CPI.tokenTransferChecked tokProg src mint dst auth amt dec s = .ok () s') :
    s.mem (dst + ABI.accIsWritableOffset) ≠ 0 := by
  obtain ⟨sMid, _, hCpiMid, _, _, _, hInvOk, _, hDec⟩ :=
    tokenTransferChecked_decode tokProg src mint dst auth amt dec s s' hCall
  have hSub376 : (s.stackSp - 376).toNat = s.stackSp.toNat - 376 :=
    u64_sub_toNat_noWrap (by have : (376 : UInt64).toNat = 376 := rfl; omega)
  have hStLtAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hBufHi : (s.stackSp - 376).toNat + 376 ≤ ACC_MEM_LO.toNat := by rw [hSub376]; omega
  obtain ⟨_, hMemEq, hProgPtr, _, _, _, hDL10, hOp12, _, _, _, _, _, _, _, hInfos⟩ := hDec hBufHi
  have hInfos' := hInfos hSrcLo hSrcHi hMintLo hMintHi hDstLo hDstHi hAuthLo hAuthHi
  have hTokK := keyPtr_toNat (a := tokProg) hTokHi
  have hTokMid : isSplTokenV1Inv sMid.mem
      (decodeCpiInvocation sMid.mem (s.stackSp - 376) ((s.stackSp - 376) + 104) 4 0 0 sMid.callerProgramId sMid.txDataAllocated) := by
    rw [isSplTokenV1Inv, hProgPtr]
    have hEq := readPubkey_eq_of_mem_agree (s1 := sMid) (s2 := s) (p := AccountView.keyPtr tokProg)
      (by rw [hTokK]; omega) (by rw [hTokK]; omega) fun x hxLo _ => hMemEq x hxLo
    have hK := hEq.trans hTokProg
    have hw0 := congrArg Pubkey.w0 hK; have hw1 := congrArg Pubkey.w1 hK
    have hw2 := congrArg Pubkey.w2 hK; have hw3 := congrArg Pubkey.w3 hK
    unfold LeanSVM.Verify.readPubkey splTokenProgId at hw0 hw1 hw2 hw3
    dsimp only at hw0 hw1 hw2 hw3
    exact ⟨by simpa [memReadU64_eq_readU64] using hw0, by simpa [memReadU64_eq_readU64] using hw1,
           by simpa [memReadU64_eq_readU64] using hw2, by simpa [memReadU64_eq_readU64] using hw3⟩
  obtain ⟨_, _, _, proposedMem, hCpiInv, _, _, _, _, _⟩ :=
    sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ hInvOk
  rw [hCpiMid, hCpi] at hCpiInv
  have hOk := defaultCpiHandler_splTransferChecked_ok sMid.mem proposedMem _ _ _ _ _ []
    hTokMid (by rw [hDL10]; decide) hOp12 hInfos' hCpiInv
  have hW2 := hOk.2.1
  unfold cpiCalleeIsWritable at hW2
  intro hZero
  simp [hZero] at hW2

/-- **MASTER REAL-DEX + VAULT-PDA CONSERVATION BRIDGE** (handles ALL 7 SPL-CPI opcodes on `dex.key = df.dexKey`!):
    Given `dex` at slot `jd` (`dex.key = df.dexKey`) and `vaultPda` at slot `jv` (`vaultPda.key = df.vaultTokKey`),
    if `dex` is writable (`hWrtD`), `dex`'s metadata is preserved, `vaultPda`'s non-amount bytes
    are preserved, `dexFiveSum' = V' ≤ splBalance'`, AND either `vaultPda` is writable (`hWrtV`)
    OR `V' ≤ V` (outbound / zero-transfer), then `ChainDexConserved df (commitTx c metas signers sPost)` holds! -/
theorem commitTx_dex_vault_pair_conserved
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix)
    (hDex0 : ChainDexConserved df c)
    {jd jv : Nat} (hjd : jd < metas.length) (hjv : jv < metas.length)
    (hndD : ((txAccSpecs c metas signers)[jd]'(by rw [txAccSpecs_length]; exact hjd)).isDup = false)
    (hndV : ((txAccSpecs c metas signers)[jv]'(by rw [txAccSpecs_length]; exact hjv)).isDup = false)
    (hDexEq : (metas[jd]'hjd).key = df.dexKey)
    (hVpEqK : (metas[jv]'hjv).key = df.vaultTokKey)
    (hWrtD : metaIsWritable metas df.dexKey)
    (hWrtVOrLe : metaIsWritable metas df.vaultTokKey ∨
      (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultBalance)).toNat ≤
      ((serializeTx c metas signers ix df.percProgId).readU64
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultBalance)).toNat)
    (hHdrD : (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd + 40) 32 x →
                sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
             (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd + 80) 8 x →
                sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x))
    (hHdrV : (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv + 40) 32 x →
                sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
             (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv + 80) 8 x →
                sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x))
    (hVNonAmt : ∀ x : UInt64,
      inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) 165 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) + 64) 8 x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hDMag' : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.magic) =
      (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.magic))
    (hDVp' : UserSecurity.readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultPda) =
      UserSecurity.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultPda))
    (hBalRel :
      (UserSecurity.dexFiveSum sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) =
        (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultBalance)).toNat) ∧
      ((sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultBalance)).toNat ≤
        UserSecurity.splBalance sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv))) :
    ChainDexConserved df (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  obtain ⟨dexA, vA, hVpEq, hDAcc, hVAcc, hDOwn, hDSz0, hDMag, hDVp, hVInit, hVOwn, hVDel, hVNat, hFive, hBacked⟩ := hDex0
  have hOrD : c.acctOrEmpty (metas[jd]'hjd).key = dexA := by unfold Chain.acctOrEmpty; rw [hDexEq, hDAcc]
  have hOrV : c.acctOrEmpty (metas[jv]'hjv).key = vA := by unfold Chain.acctOrEmpty; rw [hVpEqK, hVAcc]
  have hIv := slotInfo c metas signers ix df.percProgId hB hjv hndV
  have hPDv := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) (by omega)
  obtain ⟨dexA', hD', hDO', hDSz', _, _, hDU32, hDU64, hDPk⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost df.dexKey dexA hB hDAcc jd hjd hDexEq hndD hWrtD hHdrD.1 hHdrD.2
  have hMagPre := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hjd hndD DexOff.magic.toNat (by rw [hOrD, hDSz0]; decide)
  rw [hOrD, show UInt64.ofNat DexOff.magic.toNat = DexOff.magic from rfl] at hMagPre
  have hVpPre := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjd hndD DexOff.vaultPda.toNat (by rw [hOrD, hDSz0]; decide)
  rw [hOrD, show UInt64.ofNat DexOff.vaultPda.toNat = DexOff.vaultPda from rfl] at hVpPre
  have hVbPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjd hndD DexOff.vaultBalance.toNat (by rw [hOrD, hDSz0]; decide)
  rw [hOrD, show UInt64.ofNat DexOff.vaultBalance.toNat = DexOff.vaultBalance from rfl] at hVbPre
  have h5' : (byteArrayReadU64 dexA'.data DexOff.totalCapital.toNat).toNat +
      (byteArrayReadU64 dexA'.data DexOff.totalInsurance.toNat).toNat +
      (byteArrayReadU64 dexA'.data DexOff.totalResidual.toNat).toNat +
      (byteArrayReadU64 dexA'.data DexOff.totalSurplus.toNat).toNat +
      (byteArrayReadU64 dexA'.data DexOff.totalRewards.toNat).toNat =
      (byteArrayReadU64 dexA'.data DexOff.vaultBalance.toNat).toNat := by
    rw [hDU64 DexOff.totalCapital.toNat (by rw [hDSz0]; decide),
        hDU64 DexOff.totalInsurance.toNat (by rw [hDSz0]; decide),
        hDU64 DexOff.totalResidual.toNat (by rw [hDSz0]; decide),
        hDU64 DexOff.totalSurplus.toNat (by rw [hDSz0]; decide),
        hDU64 DexOff.totalRewards.toNat (by rw [hDSz0]; decide),
        hDU64 DexOff.vaultBalance.toNat (by rw [hDSz0]; decide)]
    exact hBalRel.1
  have hDWB : (byteArrayReadU64 dexA'.data DexOff.vaultBalance.toNat).toNat =
      (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultBalance)).toNat := by
    rw [hDU64 DexOff.vaultBalance.toNat (by rw [hDSz0]; decide)]; rfl
  have hDMag'2 : byteArrayReadU32 dexA'.data DexOff.magic.toNat = MAGIC_DEX := by
    rw [hDU32 DexOff.magic.toNat (by rw [hDSz0]; decide), show UInt64.ofNat DexOff.magic.toNat = DexOff.magic from rfl, hDMag', hMagPre]; exact hDMag
  have hDVp'2 : ChainCommit.byteArrayReadPubkey dexA'.data DexOff.vaultPda.toNat = df.vaultTokKey := by
    rw [hDPk DexOff.vaultPda.toNat (by rw [hDSz0]; decide), show UInt64.ofNat DexOff.vaultPda.toNat = DexOff.vaultPda from rfl, readPubkey_eq_of_user hDVp', hVpPre]; exact hDVp
  by_cases hWrtV : metaIsWritable metas df.vaultTokKey
  · obtain ⟨vA', hV', hVO, hVSz, hVByte, _, hVU32, hVU64, hVPk⟩ :=
      commitTx_writable_slot_read c metas signers ix df.percProgId sPost df.vaultTokKey vA hB hVAcc jv hjv hVpEqK hndV hWrtV hHdrV.1 hHdrV.2
    rw [hOrV, hVInit.2.1] at hIv
    have hVByteUnch : ∀ i : Nat, i < 165 → (i < 64 ∨ 72 ≤ i) → byteArrayRead vA'.data i = byteArrayRead vA.data i := fun i hi hOut => by
      rw [hVByte i (by rw [hVInit.2.1]; exact hi)]
      have hPtr := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) (k := i) (by rw [hPDv]; omega)
      have h64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) + 64).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv).toNat + 88 + 64 := by
        rw [u64_add_toNat_noWrap (by rw [hPDv]; have : (64 : UInt64).toNat = 64 := rfl; omega), hPDv]; rfl
      have hEqM := hVNonAmt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) + UInt64.ofNat i)
        (by unfold inSpanNat; rw [hPtr, hPDv]; omega)
        (by intro hin; unfold inSpan at hin; rw [hPtr, h64] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
      rw [hEqM, hIv.2.2.2.2.2.2.2.2 i hi]
    have hSt : vA'.splState = 1 := by
      unfold ChainAcct.splState; rw [hVByteUnch 108 (by decide) (by decide)]; exact hVInit.2.2
    have hOwnV : vA'.splOwner = df.vaultPdaKey := by
      rw [show vA'.splOwner = ChainCommit.byteArrayReadPubkey vA'.data 32 from rfl, hVPk 32 (by rw [hVInit.2.1]; decide)]
      have h32 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) + UInt64.ofNat 32).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv).toNat + 88 + 32 := by
        rw [u64_add_ofNat_toNat_noWrap (by rw [hPDv]; omega), hPDv]
      have h64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) + 64).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv).toNat + 88 + 64 := by
        rw [u64_add_toNat_noWrap (by rw [hPDv]; have : (64 : UInt64).toNat = 64 := rfl; omega), hPDv]; rfl
      rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [h32]; omega) (by rw [h32]; omega) fun x _ hx => by
        unfold inSpanNat at hx; rw [h32] at hx
        exact hVNonAmt x (by unfold inSpanNat; rw [hPDv]; omega) (by intro hin; unfold inSpan at hin; rw [h64] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)]
      have hPre := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjv hndV 32 (by rw [hOrV, hVInit.2.1]; decide)
      rw [hOrV] at hPre; exact hPre.trans hVOwn
    have hDelV : vA'.splDelegateOpt = 0 := by
      unfold ChainAcct.splDelegateOpt; rw [hVU32 72 (by rw [hVInit.2.1]; decide)]
      have h72 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) + UInt64.ofNat 72).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv).toNat + 88 + 72 := by
        rw [u64_add_ofNat_toNat_noWrap (by rw [hPDv]; omega), hPDv]
      have h64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) + 64).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv).toNat + 88 + 64 := by
        rw [u64_add_toNat_noWrap (by rw [hPDv]; have : (64 : UInt64).toNat = 64 := rfl; omega), hPDv]; rfl
      rw [readU32_eq_of_mem_agree (s2 := sPre) (by rw [h72]; omega) (by rw [h72]; omega) fun x _ hx => by
        unfold inSpanNat at hx; rw [h72] at hx
        exact hVNonAmt x (by unfold inSpanNat; rw [hPDv]; omega) (by intro hin; unfold inSpan at hin; rw [h64] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)]
      have hPre := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hjv hndV 72 (by rw [hOrV, hVInit.2.1]; decide)
      rw [hOrV] at hPre; exact hPre.trans hVDel
    have hNatV : vA'.splIsNative = 0 := by
      unfold ChainAcct.splIsNative; rw [hVU32 109 (by rw [hVInit.2.1]; decide)]
      have h109 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) + UInt64.ofNat 109).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv).toNat + 88 + 109 := by
        rw [u64_add_ofNat_toNat_noWrap (by rw [hPDv]; omega), hPDv]
      have h64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) + 64).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv).toNat + 88 + 64 := by
        rw [u64_add_toNat_noWrap (by rw [hPDv]; have : (64 : UInt64).toNat = 64 := rfl; omega), hPDv]; rfl
      rw [readU32_eq_of_mem_agree (s2 := sPre) (by rw [h109]; omega) (by rw [h109]; omega) fun x _ hx => by
        unfold inSpanNat at hx; rw [h109] at hx
        exact hVNonAmt x (by unfold inSpanNat; rw [hPDv]; omega) (by intro hin; unfold inSpan at hin; rw [h64] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)]
      have hPre := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hjv hndV 109 (by rw [hOrV, hVInit.2.1]; decide)
      rw [hOrV] at hPre; exact hPre.trans hVNat
    have hAmtV : vA'.splAmount.toNat = UserSecurity.splBalance sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) := by
      unfold ChainAcct.splAmount UserSecurity.splBalance
      rw [hVU64 64 (by rw [hVInit.2.1]; decide)]; rfl
    exact ⟨dexA', vA', hVpEq, hD', hV', hDO'.trans hDOwn, hDSz'.trans hDSz0, hDMag'2, hDVp'2,
      ⟨hVO.trans hVInit.1, hVSz.trans hVInit.2.1, hSt⟩, hOwnV, hDelV, hNatV, h5',
      by rw [hDWB, hAmtV]; exact hBalRel.2⟩
  · have hLe := hWrtVOrLe.resolve_left hWrtV
    exact ⟨dexA', vA, hVpEq, hD',
      by rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrtV)]; exact hVAcc,
      hDO'.trans hDOwn, hDSz'.trans hDSz0, hDMag'2, hDVp'2, hVInit, hVOwn, hVDel, hVNat, h5',
      by rw [hDWB]; exact Nat.le_trans hLe (by rw [hVbPre]; exact hBacked)⟩

private theorem bind_ok_elim {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {b : β} {s s' : SvmState}
    (h : (m >>= f) s = .ok b s') : ∃ a s1, m s = .ok a s1 ∧ f a s1 = .ok b s' := by
  simp only [Bind.bind, SolanaM.bind] at h
  cases hm : m s with
  | err e => rw [hm] at h; cases h
  | ok a s1 => rw [hm] at h; exact ⟨a, s1, rfl, h⟩

/-- Helper: extract `dex` writable (`s.mem (dex + 2) ≠ 0`) and (for Op 6) `vaultPda` writable (`s.mem (vaultPda + 2) ≠ 0`). -/
private theorem op6_dex_and_vault_writable
    {input : Ptr} {s s' : SvmState}
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input)
    (hCall : Program.handleDepositCollateral input s = .ok () s') :
    ∃ (dex pfl owner ownerTok mint vaultPda tokProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict7 input PErr.aliasedAccounts s = .ok (dex, pfl, owner, ownerTok, mint, vaultPda, tokProg, ix, progId) s ∧
      s.mem (dex + ABI.accIsWritableOffset) ≠ 0 ∧
      s.mem (vaultPda + ABI.accIsWritableOffset) ≠ 0 := by
  unfold Program.handleDepositCollateral at hCall
  obtain ⟨⟨dex, pfl, owner, ownerTok, mint, vaultPda, tokProg, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim hCall
  have _ := UserSecurity.parseStrict7_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2
  have hDWrt : s.mem (dex + ABI.accIsWritableOffset) ≠ 0 := by
    unfold Program.requireWritable AccountView.isWritable SolanaM.require at h3
    obtain ⟨b, sa, ha, kb⟩ := bind_ok_elim h3; obtain ⟨b1, sb, hb, kc⟩ := bind_ok_elim ha
    have ⟨hb1, _⟩ := UserSecurity.loadU8_ok_pure hb; subst sb; cases kc; subst hb1
    unfold SvmState.readU8 at kb
    by_cases hne : (s.mem (dex + ABI.accIsWritableOffset) != 0) = true
    · exact bne_iff_ne.mp hne
    · have hf : (s.mem (dex + ABI.accIsWritableOffset) != 0) = false := Bool.eq_false_iff.mpr hne
      rw [hf] at kb; cases kb
  have _ := UserSecurity.requireWritable_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have _ := UserSecurity.requireWritable_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h6; subst s6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h7; subst s7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨_, hTokK, _, _⟩ := UserSecurity.checkDexVaultAndMint_ok_pure h8; subst s8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; have ⟨_, _⟩ := UserSecurity.requireKeyNe_ok_pure h9; subst s9
  obtain ⟨amt, s10, h10, k10⟩ := bind_ok_elim k9; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h10; subst s10
  obtain ⟨_, s11, h11, k11⟩ := bind_ok_elim k10; have ⟨_, _⟩ := UserSecurity.require_ok_elim h11; subst s11
  obtain ⟨dec, s12, h12, k12⟩ := bind_ok_elim k11; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h12; subst s12
  obtain ⟨_, sX, hX, _⟩ := bind_ok_elim k12
  obtain ⟨n, hP0, _, _, hROwn, hROT, hRMint, hRVp, hRTok⟩ := UserSecurity.parseStrict7_reach h0
  have ⟨_, _, ndOwn, ndOT, ndMint, ndVp, ndTok⟩ :
      s.mem dex = ABI.nonDupMarker ∧ s.mem pfl = ABI.nonDupMarker ∧ s.mem owner = ABI.nonDupMarker ∧
      s.mem ownerTok = ABI.nonDupMarker ∧ s.mem mint = ABI.nonDupMarker ∧ s.mem vaultPda = ABI.nonDupMarker ∧
      s.mem tokProg = ABI.nonDupMarker := by
    unfold parseStrict7 at h0
    obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, sa, _, ka⟩ := bind_ok_elim h0
    obtain ⟨_, sb, hb, kb⟩ := bind_ok_elim ka; rw [AccountView.requireNonDup_ok_iff] at hb; rcases hb with ⟨d0, rfl⟩
    obtain ⟨_, sc, hc, kc⟩ := bind_ok_elim kb; rw [AccountView.requireNonDup_ok_iff] at hc; rcases hc with ⟨d1, rfl⟩
    obtain ⟨_, sd, hd, kd⟩ := bind_ok_elim kc; rw [AccountView.requireNonDup_ok_iff] at hd; rcases hd with ⟨d2, rfl⟩
    obtain ⟨_, se, he, ke⟩ := bind_ok_elim kd; rw [AccountView.requireNonDup_ok_iff] at he; rcases he with ⟨d3, rfl⟩
    obtain ⟨_, sf, hf, kf⟩ := bind_ok_elim ke; rw [AccountView.requireNonDup_ok_iff] at hf; rcases hf with ⟨d4, rfl⟩
    obtain ⟨_, sg, hg, kg⟩ := bind_ok_elim kf; rw [AccountView.requireNonDup_ok_iff] at hg; rcases hg with ⟨d5, rfl⟩
    obtain ⟨_, sh, hh, kh⟩ := bind_ok_elim kg; rw [AccountView.requireNonDup_ok_iff] at hh; rcases hh with ⟨d6, rfl⟩
    cases kh; exact ⟨d0, d1, d2, d3, d4, d5, d6⟩
  have ⟨hOwnLo, hOwnHi⟩ := (hWf n dex ix progId hP0).1 owner hROwn ndOwn
  have ⟨hOTLo, hOTHi⟩ := (hWf n dex ix progId hP0).1 ownerTok hROT ndOT
  have ⟨hMintLo, hMintHi⟩ := (hWf n dex ix progId hP0).1 mint hRMint ndMint
  have ⟨hVpLo, hVpHi⟩ := (hWf n dex ix progId hP0).1 vaultPda hRVp ndVp
  have ⟨hTokLo, hTokHi⟩ := (hWf n dex ix progId hP0).1 tokProg hRTok ndTok
  have hTokEq : LeanSVM.Verify.readPubkey s (AccountView.keyPtr tokProg) = splTokenProgId := by
    exact congrArg (fun k => (⟨k.w0, k.w1, k.w2, k.w3⟩ : Pubkey)) hTokK
  have hVpWrt := defaultCpi_tokenTransferChecked_dst_writable tokProg ownerTok mint vaultPda owner amt dec s sX
    hCpi (by omega) hSpHi hTokLo (by omega) hOTLo (by omega) hMintLo (by omega) hVpLo (by omega) hOwnLo (by omega) hTokEq hX
  exact ⟨dex, pfl, owner, ownerTok, mint, vaultPda, tokProg, ix, progId, h0, hDWrt, hVpWrt⟩

/-- Helper: extract `s.mem (acc + ABI.accIsWritableOffset) ≠ 0` from `Program.requireWritable acc s = .ok () s`. -/
theorem requireWritable_mem_ne_zero {acc : AccountView} {s s' : SvmState}
    (h : Program.requireWritable acc s = .ok () s') :
    s.mem (acc + ABI.accIsWritableOffset) ≠ 0 ∧ s' = s := by
  unfold Program.requireWritable AccountView.isWritable SolanaM.require at h
  obtain ⟨b, sa, ha, kb⟩ := bind_ok_elim h; obtain ⟨b1, sb, hb, kc⟩ := bind_ok_elim ha
  have ⟨hb1, _⟩ := UserSecurity.loadU8_ok_pure hb; subst sb; cases kc; subst hb1
  unfold SvmState.readU8 at kb
  by_cases hne : (s.mem (acc + ABI.accIsWritableOffset) != 0) = true
  · rw [hne] at kb; cases kb; exact ⟨bne_iff_ne.mp hne, rfl⟩
  · have hf : (s.mem (acc + ABI.accIsWritableOffset) != 0) = false := Bool.eq_false_iff.mpr hne
    rw [hf] at kb; cases kb

/-! ===========================================================================
    SECTION 2: OP 6 (`DepositCollateral`) & OP 7 (`WithdrawCollateral`)
    =========================================================================== -/

/-- **Op 6 (`DepositCollateral`)** on `serializeTx` → `commitTx` under `defaultCpiHandler`. -/
theorem targetTx_op6_ok
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners : Pubkey → Prop}
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ tcb.isOffCurve k)
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleDepositCollateral ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨n, dex, pfl, owner, ownerTok, vaultPda, ixS, progPtr, h0, hRD, hRP, hRO, hROT, hRV,
    ndD, ndP, ndO, ndOT, ndV, hOSig, hDLen, hPLen, hPflDex, hVpLink,
    hOTOwnPre, hVpOwnPre, hOTOwnPost, hVpOwnPost, hOTAuth, hSwap, hGenFrame, hVpCredit⟩ :=
    op6_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, hDEq, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jp, hjp, hPEq, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRP
  obtain ⟨jo, hjo, hOEq, _, hndOFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRO
  obtain ⟨jot, hjot, hOTEq, _, hndOTFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hROT
  obtain ⟨jv, hjv, hVEq, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRV
  have hndD := hndDFn ndD; have hndP := hndPFn ndP; have hndO := hndOFn ndO
  have hndOT := hndOTFn ndOT; have hndV := hndVFn ndV
  subst hDEq; subst hPEq; subst hOEq; subst hOTEq; subst hVEq
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  have hInv0 := hInv
  obtain ⟨hDex0, hUsr0, hMkt0, hRec0, hRew0⟩ := hInv
  have hHdrUnch_notTok : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ jot → j ≠ jv →
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) := fun j hj hnd h1 h2 => by
    have hNB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1
    have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) →
        sPost.mem x = sPre.mem x := fun x hx => by
      have hb := hNB x hx
      apply hGenFrame x hb.1
      · by_cases h : j = jd
        · subst h; rw [← hDSz]; exact hb.2.2.2.1
        · have hNot := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd h hnd hndD x (by omega) (by omega)).1; rw [hDSz] at hNot; exact hNot
      · by_cases h : j = jp
        · subst h; rw [← hPSz]; exact hb.2.2.2.1
        · have hNot := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjp h hnd hndP x (by omega) (by omega)).1; rw [hPSz] at hNot; exact hNot
      · exact (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjot h1 hnd hndOT x (by omega) (by omega)).2.2.1
      · exact (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv h2 hnd hndV x (by omega) (by omega)).2.2.1
    exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
  have hUnchOf4 : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ jd → j ≠ jp → j ≠ jot → j ≠ jv →
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        sPost.mem x = sPre.mem x) := fun j hj hnd h1 h2 h3 h4 => by
    have ⟨hO, hL⟩ := hHdrUnch_notTok j hj hnd h3 h4
    have hDB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2
    refine ⟨hO, hL, fun x hx => ?_⟩
    have hb := hDB x hx
    exact hGenFrame x hb.1
      (by have h := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd h1 hnd hndD x (by omega) (by omega)).1; rw [hDSz] at h; exact h)
      (by have h := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjp h2 hnd hndP x (by omega) (by omega)).1; rw [hPSz] at h; exact h)
      (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjot h3 hnd hndOT x (by omega) (by omega)).2.2.1
      (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv h4 hnd hndV x (by omega) (by omega)).2.2.1
  have hRewOut : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hRew0 fun k j hj hkj hnd _ hOwn hSz _ => by
      by_cases hOT : j = jot
      · subst hOT; exact absurd (spl_slot_not_perc_mkt df c metas signers sPost hj hOTOwnPost hOwn) id
      · by_cases hV : j = jv
        · subst hV; exact absurd (spl_slot_not_perc_mkt df c metas signers sPost hj hVpOwnPost hOwn) id
        · by_cases hD : j = jd
          · subst hD; have ⟨_, hL⟩ := hHdrUnch_notTok j hj hnd hOT hV; have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
            have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
            have hLenEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = UInt64.ofNat DexOff.size.toNat := by
              rw [readU64_eq_of_memEqRange (by rw [hP80]; omega) fun x hx => hL x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, hx.2⟩), hI.2.2.2.2.2.2.1, hDSz]
            unfold readChainAcctFromSlot at hSz; dsimp only at hSz; rw [ChainCommit.readByteArray_size, hLenEq] at hSz; exact absurd hSz (by decide)
          · by_cases hP : j = jp
            · subst hP; have ⟨_, hL⟩ := hHdrUnch_notTok j hj hnd hOT hV; have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
              have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
              have hLenEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = UInt64.ofNat PflOff.size.toNat := by
                rw [readU64_eq_of_memEqRange (by rw [hP80]; omega) fun x hx => hL x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, hx.2⟩), hI.2.2.2.2.2.2.1, hPSz]
              unfold readChainAcctFromSlot at hSz; dsimp only at hSz; rw [ChainCommit.readByteArray_size, hLenEq] at hSz; exact absurd hSz (by decide)
            · have hM := hUnchOf4 j hj hnd hD hP hOT hV
              exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hRew0 k j hj hkj hnd
                ⟨hM.1, hM.2.1, fun x hx => hM.2.2 x (by rw [hkj]; exact hx)⟩ hOwn hSz (by assumption)
  have hMktRecUnch : ∀ (k : Pubkey) (old : ChainAcct), c.accts k = some old → old.owner = df.percProgId →
      old.data.size ≠ DexOff.size.toNat → old.data.size ≠ PflOff.size.toNat →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data := fun k old hOld hOwn hNeD hNeP => by
    obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k old hB hOld
      fun j hj hkj hnd => by
        have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
        have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
        have h1 : j ≠ jd := fun h => by subst h; rw [hOr] at hDSz; exact hNeD hDSz
        have h2 : j ≠ jp := fun h => by subst h; rw [hOr] at hPSz; exact hNeP hPSz
        have h3 : j ≠ jot := fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hOwn)).symm.trans hOTOwnPre)
        have h4 : j ≠ jv := fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hOwn)).symm.trans hVpOwnPre)
        have ⟨a1, a2, a3⟩ := hUnchOf4 j hj hnd h1 h2 h3 h4
        exact ⟨a1, a2, fun x hx => a3 x (by rw [hOr]; exact hx)⟩
    exact ⟨a', hA', hO, hD⟩
  obtain ⟨mA, hMAcc, hMOwn, hMSz0, hMMag, hMDex, hMSt, hMFb, hMInsPos, hMShPos⟩ := hMkt0
  obtain ⟨rA, hRAcc, hROwn, hRSz0, hRMag, hROwner, hRMkt⟩ := hRec0
  obtain ⟨mA', hM', hMO, hMD⟩ := hMktRecUnch mKey mA hMAcc hMOwn (by rw [hMSz0]; decide) (by rw [hMSz0]; decide)
  obtain ⟨rA', hR', hRO, hRD⟩ := hMktRecUnch rKey rA hRAcc hROwn (by rw [hRSz0]; decide) (by rw [hRSz0]; decide)
  have hMktPost : ChainMktInsOk df mKey (commitTx c metas signers sPost) :=
    ⟨mA', hM', hMO.trans hMOwn, by rw [hMD]; exact hMSz0, by rw [hMD]; exact hMMag,
     by rw [hMD]; exact hMDex, by rw [hMD]; exact hMSt, by rw [hMD]; exact hMFb,
     by rw [hMD]; exact hMInsPos, by rw [hMD]; exact hMShPos⟩
  have hRecPost : ChainInsReceiptOk df u mKey rKey (commitTx c metas signers sPost) :=
    ⟨rA', hR', hRO.trans hROwn, by rw [hRD]; exact hRSz0, by rw [hRD]; exact hRMag,
     by rw [hRD]; exact hROwner, by rw [hRD]; exact hRMkt⟩
  have hNav : chainMktInsurance c mKey * chainMktTotalInsShares (commitTx c metas signers sPost) mKey ≤
      chainMktInsurance (commitTx c metas signers sPost) mKey * chainMktTotalInsShares c mKey := by
    unfold chainMktInsurance chainMktTotalInsShares Chain.acctOrEmpty; rw [hM', hMAcc, hMD]; exact Nat.le_refl _
  have hRecShEq : chainInsReceiptShares (commitTx c metas signers sPost) rKey = chainInsReceiptShares c rKey := by
    unfold chainInsReceiptShares Chain.acctOrEmpty; rw [hR', hRAcc, hRD]
  by_cases hDexEq : (metas[jd]'hjd).key = df.dexKey
  · -- BRANCH A: Real DEX `df.dexKey` → swap to `safeSplCpiHandler`, apply `compiled_op6_depositCollateral_spec`!
    obtain ⟨_, _, hVpNat0, _, _⟩ := spl_slot_info_of_chainDex df c metas signers ix hB hDex0 hjd hjv hndD hndV hDexEq hVpLink
    have hSwapCall := hSwap df.dexKey df.vaultPdaKey hVpNat0
    obtain ⟨dex', pfl', own', ot', mint', vp', tp', ix', pid', amt, hP7, _, _, hDLen', _, _, hPLen', _, _, _, hVpLink', hOTNeVpK, _,
      ⟨_, hOTSZ⟩, ⟨_, hVpSZ⟩, _, hBody⟩ :=
      UserSecurity.compiled_op6_depositCollateral_spec (safeSplLaw df.dexKey df.vaultPdaKey) hSwapCall
    rw [readU64_with_cpi] at hDLen' hPLen' hOTSZ hVpSZ
    simp only [user_readPubkey_with_cpi] at hVpLink' hOTNeVpK
    obtain ⟨d2, p2, o2, ot2, m2, vp2, tp2, ix2, pid2, hP7b, hDWrtM, hVpWrtM⟩ :=
      op6_dex_and_vault_writable hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
    have hEqP7 : parseStrict7 ACC_MEM_LO PErr.aliasedAccounts sPre = .ok (dex', pfl', own', ot', mint', vp', tp', ix', pid') sPre := by
      have hC := (ChainOpFrames.cfs_parseStrict7 (R := fun _ => False) ACC_MEM_LO PErr.aliasedAccounts).1 defaultCpiHandler
        { sPre with cpiHandler := safeSplCpiHandler df.dexKey df.vaultPdaKey }
        { sPre with cpiHandler := safeSplCpiHandler df.dexKey df.vaultPdaKey } _ hP7
      rwa [with_cpi_default hRes.2.2.1] at hC
    rw [hEqP7] at hP7b; cases hP7b
    obtain ⟨n', h0', hRD', hRP', _, hROT', _, hRV', _⟩ := UserSecurity.parseStrict7_reach hEqP7
    have ⟨ndD', ndP', _, ndOT', _, ndV', _⟩ :
        sPre.mem dex' = ABI.nonDupMarker ∧ sPre.mem pfl' = ABI.nonDupMarker ∧ sPre.mem own' = ABI.nonDupMarker ∧
        sPre.mem ot' = ABI.nonDupMarker ∧ sPre.mem mint' = ABI.nonDupMarker ∧ sPre.mem vp' = ABI.nonDupMarker ∧
        sPre.mem tp' = ABI.nonDupMarker := by
      unfold parseStrict7 at hEqP7
      obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, sa, _, ka⟩ := bind_ok_elim hEqP7
      obtain ⟨_, sb, hb, kb⟩ := bind_ok_elim ka; rw [AccountView.requireNonDup_ok_iff] at hb; rcases hb with ⟨d0, rfl⟩
      obtain ⟨_, sc, hc, kc⟩ := bind_ok_elim kb; rw [AccountView.requireNonDup_ok_iff] at hc; rcases hc with ⟨d1, rfl⟩
      obtain ⟨_, sd, hd, kd⟩ := bind_ok_elim kc; rw [AccountView.requireNonDup_ok_iff] at hd; rcases hd with ⟨d2, rfl⟩
      obtain ⟨_, se, he, ke⟩ := bind_ok_elim kd; rw [AccountView.requireNonDup_ok_iff] at he; rcases he with ⟨d3, rfl⟩
      obtain ⟨_, sf, hf, kf⟩ := bind_ok_elim ke; rw [AccountView.requireNonDup_ok_iff] at hf; rcases hf with ⟨d4, rfl⟩
      obtain ⟨_, sg, hg, kg⟩ := bind_ok_elim kf; rw [AccountView.requireNonDup_ok_iff] at hg; rcases hg with ⟨d5, rfl⟩
      obtain ⟨_, sh, hh, kh⟩ := bind_ok_elim kg; rw [AccountView.requireNonDup_ok_iff] at hh; rcases hh with ⟨d6, rfl⟩
      cases kh; exact ⟨d0, d1, d2, d3, d4, d5, d6⟩
    obtain ⟨jd', hjd', hDEq', _, hndDFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRD'
    obtain ⟨jp', hjp', hPEq', _, hndPFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRP'
    obtain ⟨jot', hjot', hOTEq', _, hndOTFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hROT'
    obtain ⟨jv', hjv', hVEq', _, hndVFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRV'
    have hndD' := hndDFn' ndD'; have hndP' := hndPFn' ndP'; have hndOT' := hndOTFn' ndOT'; have hndV' := hndVFn' ndV'
    subst hDEq'; subst hPEq'; subst hOTEq'; subst hVEq'
    have hDSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd' hndD' hDLen'
    have hPSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp' hndP' hPLen'
    have hOTSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjot' hndOT' hOTSZ
    have hVSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjv' hndV' hVpSZ
    have hEq0 := h0.symm.trans h0'; injection hEq0 with hTup
    have hDexPtrEq : accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd' = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd :=
      (congrArg (fun t => t.2.1) hTup).symm
    have hDexEq' : (metas[jd']'hjd').key = df.dexKey := by
      have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
      have hId' := slotInfo c metas signers ix df.percProgId hB hjd' hndD'
      rw [← hId'.2.2.2.1, hDexPtrEq, hId.2.2.2.1]; exact hDexEq
    have hVpL := readPubkey_eq_of_user hVpLink'
    obtain ⟨hVpKey', _, _, _, _⟩ := spl_slot_info_of_chainDex df c metas signers ix hB hDex0 hjd' hjv' hndD' hndV' hDexEq' hVpL
    have hDNeP : jd' ≠ jp' := fun h => by subst h; rw [hDSz'] at hPSz'; exact absurd hPSz' (by decide)
    have hDNeV : jd' ≠ jv' := fun h => by subst h; rw [hDSz'] at hVSz'; exact absurd hVSz' (by decide)
    have hDNeOT : jd' ≠ jot' := fun h => by subst h; rw [hDSz'] at hOTSz'; exact absurd hOTSz' (by decide)
    have hPNeV : jp' ≠ jv' := fun h => by subst h; rw [hPSz'] at hVSz'; exact absurd hVSz' (by decide)
    have hPNeOT : jp' ≠ jot' := fun h => by subst h; rw [hPSz'] at hOTSz'; exact absurd hOTSz' (by decide)
    have hVBD := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjd' hndD' (sz := DexOff.size) (by rw [hDSz']; decide)
    have hVBP := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjp' hndP' (sz := PflOff.size) (by rw [hPSz']; decide)
    have hVBV := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjv' hndV' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hVSz']; decide)
    have hVBOT := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjot' hndOT' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hOTSz']; decide)
    obtain ⟨hSpl', hVb', _, hPflCap', hFive', _, _, _, _, hDMag', _, hDVp', _, hPflMeta', hFrame'⟩ :=
      hBody hVBD hVBP hVBV hVBOT
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjp' hDNeP hndD' hndP' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hPSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjv' hDNeV hndD' hndV' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hVSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjot' hDNeOT hndD' hndOT' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hOTSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjp' hjv' hPNeV hndP' hndV' (Nat.le_of_eq hPSz'.symm) (Nat.le_of_eq hVSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjp' hjot' hPNeOT hndP' hndOT' (Nat.le_of_eq hPSz'.symm) (Nat.le_of_eq hOTSz'.symm))
    unfold UserSecurity.PflMetaEq at hPflMeta'
    simp only [readU64_with_cpi, readU32_with_cpi, user_readPubkey_with_cpi, splBalance_with_cpi, dexFiveSum_with_cpi, pflCap_with_cpi] at hSpl' hVb' hPflCap' hFive' hDMag' hDVp' hPflMeta' hFrame'
    have hHdrAll : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
        (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
        (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) := fun j hj hnd => by
      have hNB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1
      have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) →
          sPost.mem x = sPre.mem x := fun x hx => by
        have hb := hNB x hx
        have hNotField : ∀ (k : Nat) (hk : k < metas.length) (hndK : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false)
            (off len : UInt64), off.toNat + len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size →
            ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + off) len x := fun k hk hndK off len hfit hin => by
          have hIk := slotInfo c metas signers ix df.percProgId hB hk hndK
          have hPDk := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) (by omega)
          have hpo := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) (b := off) (by rw [hPDk]; omega)
          unfold UserSecurity.inSpan at hin; rw [hpo, hPDk] at hin
          by_cases hjk : j = k
          · subst hjk; omega
          · have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hk hjk hnd hndK; rcases hD with d | d <;> omega
        exact hFrame' x hb.1
          (hNotField jd' hjd' hndD' DexOff.vaultBalance 8 (by rw [hDSz']; decide))
          (hNotField jd' hjd' hndD' DexOff.totalCapital 8 (by rw [hDSz']; decide))
          (hNotField jp' hjp' hndP' PflOff.capital 8 (by rw [hPSz']; decide))
          (hNotField jv' hjv' hndV' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide))
          (hNotField jot' hjot' hndOT' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hOTSz']; decide))
          (Or.inr (hNotField jot' hjot' hndOT' 72 57 (by rw [hOTSz']; decide)))
      exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
    have hOTNeV : jot' ≠ jv' := fun h => by subst h; exact hOTNeVpK rfl
    have hVNonAmt : ∀ x : UInt64, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv')) 165 x →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') + 64) 8 x →
        sPost.mem x = sPre.mem x := fun x hx hNot64 => by
      have hIv := slotInfo c metas signers ix df.percProgId hB hjv' hndV'
      have hPDv := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') (by omega)
      have hNotField : ∀ (k : Nat) (hk : k < metas.length) (hndK : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false),
          jv' ≠ k → ∀ (off len : UInt64), off.toNat + len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size →
          ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + off) len x := fun k hk hndK hne off len hfit hin => by
        have hIk := slotInfo c metas signers ix df.percProgId hB hk hndK
        have hPDk := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) (by omega)
        have hpo := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) (b := off) (by rw [hPDk]; omega)
        have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hjv' hk hne hndV' hndK
        unfold inSpanNat at hx; rw [hPDv] at hx; unfold UserSecurity.inSpan at hin; rw [hpo, hPDk] at hin; rw [hVSz'] at hD
        rcases hD with d | d <;> omega
      have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
      exact hFrame' x (by unfold inSpanNat at hx; rw [hPDv] at hx; omega)
        (hNotField jd' hjd' hndD' hDNeV.symm DexOff.vaultBalance 8 (by rw [hDSz']; decide))
        (hNotField jd' hjd' hndD' hDNeV.symm DexOff.totalCapital 8 (by rw [hDSz']; decide))
        (hNotField jp' hjp' hndP' hPNeV.symm PflOff.capital 8 (by rw [hPSz']; decide))
        hNot64
        (hNotField jot' hjot' hndOT' hOTNeV.symm UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hOTSz']; decide))
        (Or.inr (hNotField jot' hjot' hndOT' hOTNeV.symm 72 57 (by rw [hOTSz']; decide)))
    have hWrtD : metaIsWritable metas df.dexKey := by
      rw [← hDexEq']; exact metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB hjd' hndD' hDWrtM
    have hWrtV : metaIsWritable metas df.vaultTokKey := by
      rw [← hVpKey']; exact metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB hjv' hndV' hVpWrtM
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
            hRdD DexOff.totalRewards (by decide), hRdD DexOff.vaultBalance (by decide)]
        exact hFive0
      have hBackPre : (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd') + DexOff.vaultBalance)).toNat ≤
          UserSecurity.splBalance sPre (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') := by
        rw [hRdD DexOff.vaultBalance (by decide)]
        have hSplPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjv' hndV' 64 (by rw [hOrV, hVInit.2.1]; decide)
        rw [hOrV, show UInt64.ofNat 64 = (64 : UInt64) from rfl] at hSplPre
        unfold UserSecurity.splBalance UserSecurity.SPL_TOKEN_AMOUNT_OFF; rw [hSplPre]; exact hBack0
      dsimp only [sPre] at hFivePre hBackPre
      exact ⟨by rw [hFive', hVb', hFivePre], by rw [hVb', hSpl']; omega⟩
    have hDexPost := commitTx_dex_vault_pair_conserved df c metas signers ix sPost hB hDex0 hjd' hjv' hndD' hndV' hDexEq' hVpKey'
      hWrtD (Or.inl hWrtV) (hHdrAll jd' hjd' hndD') (hHdrAll jv' hjv' hndV') hVNonAmt hDMag' hDVp' hBalRel
    -- Idle user `pKey`: either `pKey ≠ pfl'` (unchanged) OR `pKey = pfl'` (capital increased by `+ amt`, all other bytes untouched!)
    have ⟨hUsrPost, hCapLe⟩ : ChainIdleUserOk df u pKey (commitTx c metas signers sPost) ∧
        chainPflCapital c pKey ≤ chainPflCapital (commitTx c metas signers sPost) pKey := by
      obtain ⟨pA, hPAcc, hPOwn, hPSz0, hPMag, hPDex, hPOwner, hPMCtx, hPLegs⟩ := hUsr0
      by_cases hHitP : (metas[jp']'hjp').key = pKey
      · by_cases hWrtP : metaIsWritable metas pKey
        · obtain ⟨pA', hP', hPO, hPSzPost, hPByte, _, hPU32, hPU64, hPPk⟩ :=
            commitTx_writable_slot_read c metas signers ix df.percProgId sPost pKey pA hB hPAcc jp' hjp' hHitP hndP' hWrtP
              (hHdrAll jp' hjp' hndP').1 (hHdrAll jp' hjp' hndP').2
          have hOrP : c.acctOrEmpty (metas[jp']'hjp').key = pA := by unfold Chain.acctOrEmpty; rw [hHitP, hPAcc]
          have hIp' := slotInfo c metas signers ix df.percProgId hB hjp' hndP'
          rw [hOrP, hPSz0] at hIp'
          have hPDp' := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp') (by omega)
          have hPNonCap : ∀ i : Nat, i < PflOff.size.toNat → (i < PflOff.capital.toNat ∨ PflOff.capital.toNat + 8 ≤ i) →
              byteArrayRead pA'.data i = byteArrayRead pA.data i := fun i hi hOut => by
            rw [hPByte i (by rw [hPSz0]; exact hi)]
            have h976 : PflOff.size.toNat = 976 := rfl
            have hCapOff : PflOff.capital.toNat = 88 := rfl
            have hPtr := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) (k := i) (by rw [hPDp']; omega)
            have hNotF : ∀ (k : Nat) (hk : k < metas.length) (hndK : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false),
                jp' ≠ k → ∀ (off len : UInt64), off.toNat + len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size →
                ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + off) len
                    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp') + UInt64.ofNat i) := fun k hk hndK hne off len hfit hin => by
              have hIk := slotInfo c metas signers ix df.percProgId hB hk hndK
              have hPDk := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) (by omega)
              have hpo := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) (b := off) (by rw [hPDk]; omega)
              have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hjp' hk hne hndP' hndK
              unfold UserSecurity.inSpan at hin; rw [hpo, hPDk, hPtr, hPDp'] at hin; rw [hPSz'] at hD
              rcases hD with d | d <;> omega
            have hCapPtr : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp') + PflOff.capital).toNat =
                (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp').toNat + 88 + 88 := by
              rw [u64_add_toNat_noWrap (by rw [hPDp']; omega), hPDp']; rfl
            have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
            have hEqM := hFrame' (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp') + UInt64.ofNat i)
              (by rw [hPtr, hPDp']; omega)
              (hNotF jd' hjd' hndD' hDNeP.symm DexOff.vaultBalance 8 (by rw [hDSz']; decide))
              (hNotF jd' hjd' hndD' hDNeP.symm DexOff.totalCapital 8 (by rw [hDSz']; decide))
              (fun hin => by unfold UserSecurity.inSpan at hin; rw [hPtr, hPDp', hCapPtr] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
              (hNotF jv' hjv' hndV' hPNeV UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide))
              (hNotF jot' hjot' hndOT' hPNeOT UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hOTSz']; decide))
              (Or.inr (hNotF jot' hjot' hndOT' hPNeOT 72 57 (by rw [hOTSz']; decide)))
            rw [hEqM, hIp'.2.2.2.2.2.2.2.2 i hi]
          have hMagPre := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hjp' hndP' PflOff.magic.toNat (by rw [hOrP, hPSz0]; decide)
          have hDexPre := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjp' hndP' PflOff.dex.toNat (by rw [hOrP, hPSz0]; decide)
          have hOwnPre := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjp' hndP' PflOff.owner.toNat (by rw [hOrP, hPSz0]; decide)
          have hMcPre := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjp' hndP' PflOff.matcherCtx.toNat (by rw [hOrP, hPSz0]; decide)
          have hCapPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjp' hndP' PflOff.capital.toNat (by rw [hOrP, hPSz0]; decide)
          rw [hOrP, show UInt64.ofNat PflOff.magic.toNat = PflOff.magic from rfl] at hMagPre
          rw [hOrP, show UInt64.ofNat PflOff.dex.toNat = PflOff.dex from rfl] at hDexPre
          rw [hOrP, show UInt64.ofNat PflOff.owner.toNat = PflOff.owner from rfl] at hOwnPre
          rw [hOrP, show UInt64.ofNat PflOff.matcherCtx.toNat = PflOff.matcherCtx from rfl] at hMcPre
          rw [hOrP, show UInt64.ofNat PflOff.capital.toNat = PflOff.capital from rfl] at hCapPre
          have hMcPost : ChainCommit.byteArrayReadPubkey pA'.data PflOff.matcherCtx.toNat = Pubkey.zero := by
            rw [hPPk PflOff.matcherCtx.toNat (by rw [hPSz0]; decide), show UInt64.ofNat PflOff.matcherCtx.toNat = PflOff.matcherCtx from rfl]
            have hMcP : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp') + PflOff.matcherCtx).toNat =
                (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp').toNat + 88 + 112 := by
              rw [u64_add_toNat_noWrap (by rw [hPDp']; have : PflOff.matcherCtx.toNat = 112 := rfl; omega), hPDp']; rfl
            rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [hMcP]; have : PflOff.size.toNat = 976 := rfl; omega)
              (by rw [hMcP]; have : PflOff.size.toNat = 976 := rfl; omega) fun x _ hx => by
                unfold inSpanNat at hx; rw [hMcP] at hx
                have hCapPtr : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp') + PflOff.capital).toNat =
                    (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp').toNat + 88 + 88 := by
                  rw [u64_add_toNat_noWrap (by rw [hPDp']; have : PflOff.capital.toNat = 88 := rfl; omega), hPDp']; rfl
                have hNotF : ∀ (k : Nat) (hk : k < metas.length) (hndK : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false),
                    jp' ≠ k → ∀ (off len : UInt64), off.toNat + len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size →
                    ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + off) len x := fun k hk hndK hne off len hfit hin => by
                  have hIk := slotInfo c metas signers ix df.percProgId hB hk hndK
                  have hPDk := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) (by omega)
                  have hpo := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) (b := off) (by rw [hPDk]; omega)
                  have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hjp' hk hne hndP' hndK
                  unfold UserSecurity.inSpan at hin; rw [hpo, hPDk] at hin; rw [hPSz'] at hD; have : PflOff.size.toNat = 976 := rfl
                  rcases hD with d | d <;> omega
                have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
                exact hFrame' x (by omega)
                  (hNotF jd' hjd' hndD' hDNeP.symm DexOff.vaultBalance 8 (by rw [hDSz']; decide))
                  (hNotF jd' hjd' hndD' hDNeP.symm DexOff.totalCapital 8 (by rw [hDSz']; decide))
                  (fun hin => by unfold UserSecurity.inSpan at hin; rw [hCapPtr] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
                  (hNotF jv' hjv' hndV' hPNeV UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide))
                  (hNotF jot' hjot' hndOT' hPNeOT UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hOTSz']; decide))
                  (Or.inr (hNotF jot' hjot' hndOT' hPNeOT 72 57 (by rw [hOTSz']; decide)))]
            exact hMcPre.trans hPMCtx
          refine ⟨⟨pA', hP', hPO.trans hPOwn, hPSzPost.trans hPSz0, ?_, ?_, ?_, hMcPost, fun idx hlt => ?_⟩, ?_⟩
          · rw [hPU32 PflOff.magic.toNat (by rw [hPSz0]; decide), show UInt64.ofNat PflOff.magic.toNat = PflOff.magic from rfl, hPflMeta'.1, hMagPre]; exact hPMag
          · rw [hPPk PflOff.dex.toNat (by rw [hPSz0]; decide), show UInt64.ofNat PflOff.dex.toNat = PflOff.dex from rfl, readPubkey_eq_of_user hPflMeta'.2.1, hDexPre]; exact hPDex
          · rw [hPPk PflOff.owner.toNat (by rw [hPSz0]; decide), show UInt64.ofNat PflOff.owner.toNat = PflOff.owner from rfl, readPubkey_eq_of_user hPflMeta'.2.2, hOwnPre]; exact hPOwner
          · have hIdx8 : idx < 8 := hlt
            have hOffLt : PflOff.headerSize.toNat + idx * PflOff.legStride.toNat + LegOff.active.toNat < PflOff.size.toNat := by
              rw [show PflOff.headerSize.toNat = 144 from rfl, show PflOff.legStride.toNat = 104 from rfl,
                  show LegOff.active.toNat = 0 from rfl, show PflOff.size.toNat = 976 from rfl]; omega
            have hOffGe : PflOff.capital.toNat + 8 ≤ PflOff.headerSize.toNat + idx * PflOff.legStride.toNat + LegOff.active.toNat := by
              have : PflOff.capital.toNat = 88 := rfl; have : PflOff.headerSize.toNat = 144 := rfl; omega
            rw [hPNonCap _ hOffLt (Or.inr hOffGe)]; exact hPLegs idx hlt
          · unfold chainPflCapital Chain.acctOrEmpty; rw [hP', hPAcc, hPU64 PflOff.capital.toNat (by rw [hPSz0]; decide), show UInt64.ofNat PflOff.capital.toNat = PflOff.capital from rfl]
            have hLckP : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp') + PflOff.totalLockedMm).toNat =
                (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp').toNat + 88 + PflOff.totalLockedMm.toNat := by
              rw [u64_add_toNat_noWrap (by rw [hPDp']; have : PflOff.totalLockedMm.toNat = 16 := rfl; have : PflOff.size.toNat = 976 := rfl; omega), hPDp']
            have hCapPtr : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp') + PflOff.capital).toNat =
                (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp').toNat + 88 + 88 := by
              rw [u64_add_toNat_noWrap (by rw [hPDp']; have : PflOff.capital.toNat = 88 := rfl; have : PflOff.size.toNat = 976 := rfl; omega), hPDp']; rfl
            have hLckEq : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp') + PflOff.totalLockedMm) =
                sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp') + PflOff.totalLockedMm) :=
              readU64_eq_of_memEqRange (by rw [hLckP]; have : PflOff.totalLockedMm.toNat = 16 := rfl; have : PflOff.size.toNat = 976 := rfl; omega) fun x hx => by
                unfold inSpan at hx; rw [hLckP] at hx
                have h16 : PflOff.totalLockedMm.toNat = 16 := rfl
                have hNotF : ∀ (k : Nat) (hk : k < metas.length) (hndK : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false),
                    jp' ≠ k → ∀ (off len : UInt64), off.toNat + len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size →
                    ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + off) len x := fun k hk hndK hne off len hfit hin => by
                  have hIk := slotInfo c metas signers ix df.percProgId hB hk hndK
                  have hPDk := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) (by omega)
                  have hpo := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) (b := off) (by rw [hPDk]; omega)
                  have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hjp' hk hne hndP' hndK
                  unfold UserSecurity.inSpan at hin; rw [hpo, hPDk] at hin; rw [hPSz'] at hD; have : PflOff.size.toNat = 976 := rfl
                  have : (8 : UInt64).toNat = 8 := rfl; rcases hD with d | d <;> omega
                have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
                exact hFrame' x (by omega)
                  (hNotF jd' hjd' hndD' hDNeP.symm DexOff.vaultBalance 8 (by rw [hDSz']; decide))
                  (hNotF jd' hjd' hndD' hDNeP.symm DexOff.totalCapital 8 (by rw [hDSz']; decide))
                  (fun hin => by unfold UserSecurity.inSpan at hin; rw [hCapPtr] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
                  (hNotF jv' hjv' hndV' hPNeV UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide))
                  (hNotF jot' hjot' hndOT' hPNeOT UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hOTSz']; decide))
                  (Or.inr (hNotF jot' hjot' hndOT' hPNeOT 72 57 (by rw [hOTSz']; decide)))
            unfold UserSecurity.pflCap at hPflCap'
            dsimp only [sPre] at hLckEq hCapPre ⊢
            rw [hLckEq, hCapPre] at hPflCap'; omega
        · exact ⟨⟨pA, by rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrtP)]; exact hPAcc,
            hPOwn, hPSz0, hPMag, hPDex, hPOwner, hPMCtx, hPLegs⟩,
            by unfold chainPflCapital Chain.acctOrEmpty; rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrtP)]; exact Nat.le_refl _⟩
      · obtain ⟨pA', hP', hPO, hPD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost pKey pA hB hPAcc
          fun j hj hkj hnd => by
            have hOr : c.acctOrEmpty (metas[j]'hj).key = pA := by unfold Chain.acctOrEmpty; rw [hkj, hPAcc]
            have h1 : j ≠ jd' := fun h => by subst h; rw [hOr, hPSz0] at hDSz'; exact absurd hDSz' (by decide)
            have h2 : j ≠ jp' := fun h => by subst h; exact hHitP hkj
            have h3 : j ≠ jot' := fun h => by subst h; rw [hOr, hPSz0] at hOTSz'; exact absurd hOTSz' (by decide)
            have h4 : j ≠ jv' := fun h => by subst h; rw [hOr, hPSz0] at hVSz'; exact absurd hVSz' (by decide)
            have ⟨hO, hL⟩ := hHdrAll j hj hnd
            refine ⟨hO, hL, fun x hx => ?_⟩
            have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x (by rw [hOr]; exact hx)
            have hNotF : ∀ (k : Nat) (hk : k < metas.length) (hndK : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false),
                j ≠ k → ∀ (off len : UInt64), off.toNat + len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size →
                ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + off) len x := fun k hk hndK hne off len hfit hin => by
              have hIk := slotInfo c metas signers ix df.percProgId hB hk hndK
              have hPDk := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) (by omega)
              have hpo := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) (b := off) (by rw [hPDk]; omega)
              have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hk hne hnd hndK
              unfold UserSecurity.inSpan at hin; rw [hpo, hPDk] at hin; rcases hD with d | d <;> omega
            exact hFrame' x hb.1
              (hNotF jd' hjd' hndD' h1 DexOff.vaultBalance 8 (by rw [hDSz']; decide))
              (hNotF jd' hjd' hndD' h1 DexOff.totalCapital 8 (by rw [hDSz']; decide))
              (hNotF jp' hjp' hndP' h2 PflOff.capital 8 (by rw [hPSz']; decide))
              (hNotF jv' hjv' hndV' h4 UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide))
              (hNotF jot' hjot' hndOT' h3 UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hOTSz']; decide))
              (Or.inr (hNotF jot' hjot' hndOT' h3 72 57 (by rw [hOTSz']; decide)))
        exact ⟨⟨pA', hP', hPO.trans hPOwn, by rw [hPD]; exact hPSz0, by rw [hPD]; exact hPMag,
          by rw [hPD]; exact hPDex, by rw [hPD]; exact hPOwner, by rw [hPD]; exact hPMCtx,
          fun idx hlt => by rw [hPD]; exact hPLegs idx hlt⟩,
          by unfold chainPflCapital Chain.acctOrEmpty; rw [hP', hPAcc, hPD]; exact Nat.le_refl _⟩
    exact ⟨⟨hDexPost, hUsrPost, hMktPost, hRecPost, hRewOut⟩, hCapLe, hNav, hRecShEq⟩
  · -- BRANCH B: Foreign DEX (`dex.key ≠ df.dexKey`) → all watched accounts unchanged, `df.vaultTokKey` credit-only!
    obtain ⟨dexA, vA, _, hDAcc, hVAcc, hDOwn, hDSz0, _, _, hVInit, _, _, hVNat, _, _⟩ := hDex0
    obtain ⟨pA, hPAcc, hPOwn, hPSz0, _, hPDex, _, _, _⟩ := hUsr0
    have hPflNeP : (metas[jp]'hjp).key ≠ pKey := fun h => by
      have hOrP : c.acctOrEmpty (metas[jp]'hjp).key = pA := by unfold Chain.acctOrEmpty; rw [h, hPAcc]
      have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
      have hPD := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjp hndP PflOff.dex.toNat (by rw [hOrP, hPSz0]; decide)
      rw [hOrP, show UInt64.ofNat PflOff.dex.toNat = PflOff.dex from rfl] at hPD
      exact hDexEq (hId.2.2.2.1.symm.trans (hPflDex.symm.trans (hPD.trans hPDex)))
    have hOTNeV : (metas[jot]'hjot).key ≠ df.vaultTokKey :=
      foreign_vault_not_user_src df tcb c metas signers ix hSign hB hInv0.1 hjot hjo hndOT hndO hOSig hOTAuth
    apply chainStepOk_of_data_unchanged df hInv0
    · obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost df.dexKey dexA hB hDAcc
        fun j hj hkj hnd => by
          have hOr : c.acctOrEmpty (metas[j]'hj).key = dexA := by unfold Chain.acctOrEmpty; rw [hkj, hDAcc]
          have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
          have ⟨a1, a2, a3⟩ := hUnchOf4 j hj hnd (fun h => by subst h; exact hDexEq hkj)
            (fun h => by subst h; rw [hOr, hDSz0] at hPSz; exact absurd hPSz (by decide))
            (fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hDOwn)).symm.trans hOTOwnPre))
            (fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hDOwn)).symm.trans hVpOwnPre))
          exact ⟨a1, a2, fun x hx => a3 x (by rw [hOr]; exact hx)⟩
      exact ⟨a', hA', fun x hx => by rw [hDAcc] at hx; cases hx; exact ⟨hO, hD⟩⟩
    · intro vA1 hV1; rw [hVAcc] at hV1; cases hV1
      apply commitTx_spl_credit_preserves c metas signers ix df.percProgId sPost df.vaultTokKey vA hB hVAcc hVInit
      intro j hj hkj hnd
      have hOr : c.acctOrEmpty (metas[j]'hj).key = vA := by unfold Chain.acctOrEmpty; rw [hkj, hVAcc]
      have hNeD : j ≠ jd := fun h => by subst h; rw [hOr, hVInit.2.1] at hDSz; exact absurd hDSz (by decide)
      have hNeP : j ≠ jp := fun h => by subst h; rw [hOr, hVInit.2.1] at hPSz; exact absurd hPSz (by decide)
      have hNeOT : j ≠ jot := fun h => by subst h; exact hOTNeV hkj
      by_cases hEqV : j = jv
      · subst hEqV
        have hNat0 : sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 109) = 0 := by
          have h := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd 109 (by rw [hOr, hVInit.2.1]; decide)
          rw [hOr, show UInt64.ofNat 109 = (109 : UInt64) from rfl] at h; exact h.trans hVNat
        have hVpNeD : accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd := fun h => by
          have h1 := (slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.1
          have h2 := (slotInfo c metas signers ix df.percProgId hB hjd hndD).2.2.2.1
          rw [h, h2] at h1; exact txAccSpecs_nonDup_key_ne c metas signers hj hjd hNeD hnd hndD h1.symm
        have hVpNeP : accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp := fun h => by
          have h1 := (slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.1
          have h2 := (slotInfo c metas signers ix df.percProgId hB hjp hndP).2.2.2.1
          rw [h, h2] at h1; exact txAccSpecs_nonDup_key_ne c metas signers hj hjp hNeP hnd hndP h1.symm
        exact hVpCredit hNat0 hVpNeD hVpNeP
      · have hI := slotInfo c metas signers ix df.percProgId hB hj hnd; rw [hOr, hVInit.2.1] at hI
        have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
        have h64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 64 := by
          rw [u64_add_toNat_noWrap (by rw [hPD]; have : (64 : UInt64).toNat = 64 := rfl; omega), hPD]; rfl
        have hAll253 : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 253 x → sPost.mem x = sPre.mem x := fun x hx => by
          unfold inSpanNat at hx
          exact hGenFrame x (by omega)
            (by have h := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD x (by omega) (by rw [hOr, hVInit.2.1]; omega)).1; rw [hDSz] at h; exact h)
            (by have h := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjp hNeP hnd hndP x (by omega) (by rw [hOr, hVInit.2.1]; omega)).1; rw [hPSz] at h; exact h)
            (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjot hNeOT hnd hndOT x (by omega) (by rw [hOr, hVInit.2.1]; omega)).2.2.1
            (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv hEqV hnd hndV x (by omega) (by rw [hOr, hVInit.2.1]; omega)).2.2.1
        refine ⟨by unfold UserSecurity.splBalance UserSecurity.SPL_TOKEN_AMOUNT_OFF; rw [readU64_eq_of_memEqRange (s1 := sPost) (s2 := sPre) (by rw [h64]; omega) fun x hx => hAll253 x (by unfold inSpan at hx; unfold inSpanNat; rw [h64] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)]; exact Nat.le_refl _, fun x hx _ => hAll253 x hx⟩
    · obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost pKey pA hB hPAcc
        fun j hj hkj hnd => by
          have hOr : c.acctOrEmpty (metas[j]'hj).key = pA := by unfold Chain.acctOrEmpty; rw [hkj, hPAcc]
          have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
          have ⟨a1, a2, a3⟩ := hUnchOf4 j hj hnd
            (fun h => by subst h; rw [hOr, hPSz0] at hDSz; exact absurd hDSz (by decide))
            (fun h => by subst h; exact hPflNeP hkj)
            (fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hPOwn)).symm.trans hOTOwnPre))
            (fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hPOwn)).symm.trans hVpOwnPre))
          exact ⟨a1, a2, fun x hx => a3 x (by rw [hOr]; exact hx)⟩
      exact ⟨a', hA', fun x hx => by rw [hPAcc] at hx; cases hx; exact ⟨hO, hD⟩⟩
    · exact ⟨mA', hM', fun x hx => by rw [hMAcc] at hx; cases hx; exact ⟨hMO, hMD⟩⟩
    · exact ⟨rA', hR', fun x hx => by rw [hRAcc] at hx; cases hx; exact ⟨hRO, hRD⟩⟩
    · exact hRewOut



/-- Helper: extract `dex` writable from Op 7 (`handleWithdrawCollateral`). -/
private theorem op7_dex_writable {input : Ptr} {s s' : SvmState}
    (hCall : Program.handleWithdrawCollateral input s = .ok () s') :
    ∃ (dex pfl owner destTok mint vaultPda tokProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict7 input PErr.aliasedAccounts s = .ok (dex, pfl, owner, destTok, mint, vaultPda, tokProg, ix, progId) s ∧
      s.mem (dex + ABI.accIsWritableOffset) ≠ 0 := by
  unfold Program.handleWithdrawCollateral at hCall
  obtain ⟨⟨dex, pfl, owner, destTok, mint, vaultPda, tokProg, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim hCall
  have _ := UserSecurity.parseStrict7_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, _⟩ := bind_ok_elim k2; have ⟨hW, _⟩ := requireWritable_mem_ne_zero h3
  exact ⟨dex, pfl, owner, destTok, mint, vaultPda, tokProg, ix, progId, h0, hW⟩

/-- **Op 7 (`WithdrawCollateral`)** on `serializeTx` → `commitTx` under `defaultCpiHandler`. -/
theorem targetTx_op7_ok
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners : Pubkey → Prop}
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hNotSig : u ∉ signers)
    (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ tcb.isOffCurve k)
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleWithdrawCollateral ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨n, dex, pfl, destTok, vaultPda, ixS, progPtr, h0, hRD, hRP, hRDT, hRV,
    ndD, ndP, ndDT, ndV, hDLen, hPLen, hPflDex, hVpLink,
    hVpOwnPre, hDTOwnPre, hVpOwnPost, hDTOwnPost, hTcb, hSwap, hGenFrame, hDTCredit⟩ :=
    op7_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, hDEq, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jp, hjp, hPEq, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRP
  obtain ⟨jdt, hjdt, hDTEq, _, hndDTFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRDT
  obtain ⟨jv, hjv, hVEq, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRV
  have hndD := hndDFn ndD; have hndP := hndPFn ndP; have hndDT := hndDTFn ndDT; have hndV := hndVFn ndV
  subst hDEq; subst hPEq; subst hDTEq; subst hVEq
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  have hInv0 := hInv
  obtain ⟨hDex0, hUsr0, hMkt0, hRec0, hRew0⟩ := hInv
  have hHdrUnch_notTok : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ jv → j ≠ jdt →
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) := fun j hj hnd h1 h2 => by
    have hNB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1
    have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) →
        sPost.mem x = sPre.mem x := fun x hx => by
      have hb := hNB x hx
      apply hGenFrame x hb.1
      · by_cases h : j = jd
        · subst h; rw [← hDSz]; exact hb.2.2.2.1
        · have hNot := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd h hnd hndD x (by omega) (by omega)).1; rw [hDSz] at hNot; exact hNot
      · by_cases h : j = jp
        · subst h; rw [← hPSz]; exact hb.2.2.2.1
        · have hNot := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjp h hnd hndP x (by omega) (by omega)).1; rw [hPSz] at hNot; exact hNot
      · exact (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv h1 hnd hndV x (by omega) (by omega)).2.2.1
      · exact (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjdt h2 hnd hndDT x (by omega) (by omega)).2.2.1
    exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
  have hUnchOf4 : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ jd → j ≠ jp → j ≠ jv → j ≠ jdt →
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        sPost.mem x = sPre.mem x) := fun j hj hnd h1 h2 h3 h4 => by
    have ⟨hO, hL⟩ := hHdrUnch_notTok j hj hnd h3 h4
    have hDB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2
    refine ⟨hO, hL, fun x hx => ?_⟩
    have hb := hDB x hx
    exact hGenFrame x hb.1
      (by have h := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd h1 hnd hndD x (by omega) (by omega)).1; rw [hDSz] at h; exact h)
      (by have h := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjp h2 hnd hndP x (by omega) (by omega)).1; rw [hPSz] at h; exact h)
      (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv h3 hnd hndV x (by omega) (by omega)).2.2.1
      (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjdt h4 hnd hndDT x (by omega) (by omega)).2.2.1
  have hRewOut : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hRew0 fun k j hj hkj hnd _ hOwn hSz _ => by
      by_cases hV : j = jv
      · subst hV; exact absurd (spl_slot_not_perc_mkt df c metas signers sPost hj hVpOwnPost hOwn) id
      · by_cases hDT : j = jdt
        · subst hDT; exact absurd (spl_slot_not_perc_mkt df c metas signers sPost hj hDTOwnPost hOwn) id
        · by_cases hD : j = jd
          · subst hD; have ⟨_, hL⟩ := hHdrUnch_notTok j hj hnd hV hDT; have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
            have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
            have hLenEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = UInt64.ofNat DexOff.size.toNat := by
              rw [readU64_eq_of_memEqRange (by rw [hP80]; omega) fun x hx => hL x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, hx.2⟩), hI.2.2.2.2.2.2.1, hDSz]
            unfold readChainAcctFromSlot at hSz; dsimp only at hSz; rw [ChainCommit.readByteArray_size, hLenEq] at hSz; exact absurd hSz (by decide)
          · by_cases hP : j = jp
            · subst hP; have ⟨_, hL⟩ := hHdrUnch_notTok j hj hnd hV hDT; have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
              have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
              have hLenEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = UInt64.ofNat PflOff.size.toNat := by
                rw [readU64_eq_of_memEqRange (by rw [hP80]; omega) fun x hx => hL x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, hx.2⟩), hI.2.2.2.2.2.2.1, hPSz]
              unfold readChainAcctFromSlot at hSz; dsimp only at hSz; rw [ChainCommit.readByteArray_size, hLenEq] at hSz; exact absurd hSz (by decide)
            · have hM := hUnchOf4 j hj hnd hD hP hV hDT
              exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hRew0 k j hj hkj hnd
                ⟨hM.1, hM.2.1, fun x hx => hM.2.2 x (by rw [hkj]; exact hx)⟩ hOwn hSz (by assumption)
  have hMktRecUnch : ∀ (k : Pubkey) (old : ChainAcct), c.accts k = some old → old.owner = df.percProgId →
      old.data.size ≠ DexOff.size.toNat → old.data.size ≠ PflOff.size.toNat →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data := fun k old hOld hOwn hNeD hNeP => by
    obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k old hB hOld
      fun j hj hkj hnd => by
        have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
        have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
        have ⟨a1, a2, a3⟩ := hUnchOf4 j hj hnd
          (fun h => by subst h; rw [hOr] at hDSz; exact hNeD hDSz)
          (fun h => by subst h; rw [hOr] at hPSz; exact hNeP hPSz)
          (fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hOwn)).symm.trans hVpOwnPre))
          (fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hOwn)).symm.trans hDTOwnPre))
        exact ⟨a1, a2, fun x hx => a3 x (by rw [hOr]; exact hx)⟩
    exact ⟨a', hA', hO, hD⟩
  obtain ⟨mA, hMAcc, hMOwn, hMSz0, hMMag, hMDex, hMSt, hMFb, hMInsPos, hMShPos⟩ := hMkt0
  obtain ⟨rA, hRAcc, hROwn, hRSz0, hRMag, hROwner, hRMkt⟩ := hRec0
  obtain ⟨mA', hM', hMO, hMD⟩ := hMktRecUnch mKey mA hMAcc hMOwn (by rw [hMSz0]; decide) (by rw [hMSz0]; decide)
  obtain ⟨rA', hR', hRO, hRD⟩ := hMktRecUnch rKey rA hRAcc hROwn (by rw [hRSz0]; decide) (by rw [hRSz0]; decide)
  by_cases hDexEq : (metas[jd]'hjd).key = df.dexKey
  · -- BRANCH A: Real DEX `df.dexKey` → swap to `safeSplCpiHandler`, apply `compiled_op7_withdrawCollateral_spec`!
    obtain ⟨_, _, hVpNat0, hVpOwn32, hVpDel72⟩ := spl_slot_info_of_chainDex df c metas signers ix hB hDex0 hjd hjv hndD hndV hDexEq hVpLink
    have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
    have hSwapCall := hSwap df.dexKey df.vaultPdaKey (hId.2.2.2.1.trans hDexEq) hVpNat0 hVpOwn32 hVpDel72
    obtain ⟨dex', pfl', own', dt', mint', vp', tp', ix', pid', amt, hP7, hOwnSig', _, hDLen', _, _, hPLen', _, _, hOwnKey', _, hVpLink', hDTNeVpK, _, hTokAcc, hBody⟩ :=
      UserSecurity.compiled_op7_withdrawCollateral_spec (safeSplLaw df.dexKey df.vaultPdaKey)
        (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hSwapCall
    have hEqP7 : parseStrict7 ACC_MEM_LO PErr.aliasedAccounts sPre = .ok (dex', pfl', own', dt', mint', vp', tp', ix', pid') sPre := by
      have hC := (ChainOpFrames.cfs_parseStrict7 (R := fun _ => False) ACC_MEM_LO PErr.aliasedAccounts).1 defaultCpiHandler
        { sPre with cpiHandler := safeSplCpiHandler df.dexKey df.vaultPdaKey }
        { sPre with cpiHandler := safeSplCpiHandler df.dexKey df.vaultPdaKey } _ hP7
      rwa [with_cpi_default hRes.2.2.1] at hC
    obtain ⟨d2, p2, o2, dt2, m2, vp2, tp2, ix2, pid2, hP7b, hDWrtM⟩ := op7_dex_writable hCall
    rw [hEqP7] at hP7b; cases hP7b
    obtain ⟨n', h0', hRD', hRP', hRO', hRDT', _, hRV', hRT'⟩ := UserSecurity.parseStrict7_reach hEqP7
    have ⟨ndD', ndP', ndO', ndDT', _, ndV', ndT'⟩ :
        sPre.mem dex' = ABI.nonDupMarker ∧ sPre.mem pfl' = ABI.nonDupMarker ∧ sPre.mem own' = ABI.nonDupMarker ∧
        sPre.mem dt' = ABI.nonDupMarker ∧ sPre.mem mint' = ABI.nonDupMarker ∧ sPre.mem vp' = ABI.nonDupMarker ∧
        sPre.mem tp' = ABI.nonDupMarker := by
      unfold parseStrict7 at hEqP7
      obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, sa, _, ka⟩ := bind_ok_elim hEqP7
      obtain ⟨_, sb, hb, kb⟩ := bind_ok_elim ka; rw [AccountView.requireNonDup_ok_iff] at hb; rcases hb with ⟨d0, rfl⟩
      obtain ⟨_, sc, hc, kc⟩ := bind_ok_elim kb; rw [AccountView.requireNonDup_ok_iff] at hc; rcases hc with ⟨d1, rfl⟩
      obtain ⟨_, sd, hd, kd⟩ := bind_ok_elim kc; rw [AccountView.requireNonDup_ok_iff] at hd; rcases hd with ⟨d2, rfl⟩
      obtain ⟨_, se, he, ke⟩ := bind_ok_elim kd; rw [AccountView.requireNonDup_ok_iff] at he; rcases he with ⟨d3, rfl⟩
      obtain ⟨_, sf, hf, kf⟩ := bind_ok_elim ke; rw [AccountView.requireNonDup_ok_iff] at hf; rcases hf with ⟨d4, rfl⟩
      obtain ⟨_, sg, hg, kg⟩ := bind_ok_elim kf; rw [AccountView.requireNonDup_ok_iff] at hg; rcases hg with ⟨d5, rfl⟩
      obtain ⟨_, sh, hh, kh⟩ := bind_ok_elim kg; rw [AccountView.requireNonDup_ok_iff] at hh; rcases hh with ⟨d6, rfl⟩
      cases kh; exact ⟨d0, d1, d2, d3, d4, d5, d6⟩
    obtain ⟨jd', hjd', hDEq', _, hndDFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRD'
    obtain ⟨jp', hjp', hPEq', _, hndPFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRP'
    obtain ⟨jo', hjo', hOEq', _, hndOFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRO'
    obtain ⟨jdt', hjdt', hDTEq', _, hndDTFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRDT'
    obtain ⟨jv', hjv', hVEq', _, hndVFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRV'
    obtain ⟨jt', hjt', hTEq', _, hndTFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRT'
    have hndD' := hndDFn' ndD'; have hndP' := hndPFn' ndP'; have hndO' := hndOFn' ndO'
    have hndDT' := hndDTFn' ndDT'; have hndV' := hndVFn' ndV'; have hndT' := hndTFn' ndT'
    subst hDEq'; subst hPEq'; subst hOEq'; subst hDTEq'; subst hVEq'; subst hTEq'
    rw [readU64_with_cpi] at hDLen' hPLen'
    simp only [user_readPubkey_with_cpi] at hVpLink' hDTNeVpK hOwnKey'
    have hDSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd' hndD' hDLen'
    have hPSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp' hndP' hPLen'
    have hEq0 := h0.symm.trans h0'; injection hEq0 with hTup
    have hDexPtrEq : accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd' = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd :=
      (congrArg (fun t => t.2.1) hTup).symm
    have hDexEq' : (metas[jd']'hjd').key = df.dexKey := by
      have hId' := slotInfo c metas signers ix df.percProgId hB hjd' hndD'
      rw [← hId'.2.2.2.1, hDexPtrEq, hId.2.2.2.1]; exact hDexEq
    have hVpL := readPubkey_eq_of_user hVpLink'
    obtain ⟨hVpKey', hVSz', _, _, _⟩ := spl_slot_info_of_chainDex df c metas signers ix hB hDex0 hjd' hjv' hndD' hndV' hDexEq' hVpL
    have hDNeP : jd' ≠ jp' := fun h => by subst h; rw [hDSz'] at hPSz'; exact absurd hPSz' (by decide)
    have hDNeV : jd' ≠ jv' := fun h => by subst h; rw [hDSz'] at hVSz'; exact absurd hVSz' (by decide)
    have hPNeV : jp' ≠ jv' := fun h => by subst h; rw [hPSz'] at hVSz'; exact absurd hVSz' (by decide)
    have hDTNeV : jdt' ≠ jv' := fun h => by subst h; exact hDTNeVpK rfl
    have hVBD := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjd' hndD' (sz := DexOff.size) (by rw [hDSz']; decide)
    have hVBP := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjp' hndP' (sz := PflOff.size) (by rw [hPSz']; decide)
    have hVBT0 := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjt' hndT' (sz := 0) (Nat.zero_le _)
    have hVBV0 := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjv' hndV' (sz := 0) (Nat.zero_le _)
    have hVBDT0 := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjdt' hndDT' (sz := 0) (Nat.zero_le _)
    have ⟨_, ⟨_, hDTSZ⟩⟩ := hTokAcc hVBD hVBP hVBT0 hVBV0 hVBDT0
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjt' hjd' hndT' hndD' (Nat.le_of_eq hDSz'.symm))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjt' hjp' hndT' hndP' (Nat.le_of_eq hPSz'.symm))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjv' hjd' hndV' hndD' (Nat.le_of_eq hDSz'.symm))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjv' hjp' hndV' hndP' (Nat.le_of_eq hPSz'.symm))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjdt' hjd' hndDT' hndD' (Nat.le_of_eq hDSz'.symm))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjdt' hjp' hndDT' hndP' (Nat.le_of_eq hPSz'.symm))
    rw [readU64_with_cpi] at hDTSZ
    have hDTSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjdt' hndDT' hDTSZ
    have hDNeDT : jd' ≠ jdt' := fun h => by subst h; rw [hDSz'] at hDTSz'; exact absurd hDTSz' (by decide)
    have hPNeDT : jp' ≠ jdt' := fun h => by subst h; rw [hPSz'] at hDTSz'; exact absurd hDTSz' (by decide)
    have hVBV := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjv' hndV' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hVSz']; decide)
    have hVBDT := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjdt' hndDT' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hDTSz']; decide)
    obtain ⟨hAmtSpl, hAmtVb, _, _, hSpl', hVb', _, _, hFive', _, _, _, _, hDMag', _, hDVp', _, _, _, _, hFrame'⟩ :=
      hBody hVBD hVBP hVBV hVBDT hVBT0
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjp' hDNeP hndD' hndP' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hPSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjv' hDNeV hndD' hndV' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hVSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjdt' hDNeDT hndD' hndDT' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hDTSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjp' hjv' hPNeV hndP' hndV' (Nat.le_of_eq hPSz'.symm) (Nat.le_of_eq hVSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjp' hjdt' hPNeDT hndP' hndDT' (Nat.le_of_eq hPSz'.symm) (Nat.le_of_eq hDTSz'.symm))
        (slot_keyDisj_any c metas signers ix df.percProgId hB hjt' hjd' hndT' hndD' (Nat.le_of_eq hDSz'.symm))
        (slot_keyDisj_any c metas signers ix df.percProgId hB hjt' hjp' hndT' hndP' (Nat.le_of_eq hPSz'.symm))
    simp only [readU64_with_cpi, readU32_with_cpi, user_readPubkey_with_cpi, splBalance_with_cpi, dexFiveSum_with_cpi] at hAmtSpl hAmtVb hSpl' hVb' hFive' hDMag' hDVp' hFrame'
    have hHdrAll : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
        (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
        (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) := fun j hj hnd => by
      have hNB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1
      have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) →
          sPost.mem x = sPre.mem x := fun x hx => by
        have hb := hNB x hx
        have hNotF : ∀ (k : Nat) (hk : k < metas.length) (hndK : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false)
            (off len : UInt64), off.toNat + len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size →
            ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + off) len x := fun k hk hndK off len hfit hin => by
          have hIk := slotInfo c metas signers ix df.percProgId hB hk hndK
          have hPDk := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) (by omega)
          have hpo := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) (b := off) (by rw [hPDk]; omega)
          unfold UserSecurity.inSpan at hin; rw [hpo, hPDk] at hin
          by_cases hjk : j = k
          · subst hjk; omega
          · have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hk hjk hnd hndK; rcases hD with d | d <;> omega
        exact hFrame' x hb.1
          (hNotF jd' hjd' hndD' DexOff.vaultBalance 8 (by rw [hDSz']; decide))
          (hNotF jd' hjd' hndD' DexOff.totalCapital 8 (by rw [hDSz']; decide))
          (hNotF jp' hjp' hndP' PflOff.capital 8 (by rw [hPSz']; decide))
          (hNotF jv' hjv' hndV' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide))
          (hNotF jdt' hjdt' hndDT' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hDTSz']; decide))
      exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
    have hVNonAmt : ∀ x : UInt64, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv')) 165 x →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') + 64) 8 x →
        sPost.mem x = sPre.mem x := fun x hx hNot64 => by
      have hIv := slotInfo c metas signers ix df.percProgId hB hjv' hndV'
      have hPDv := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') (by omega)
      have hNotF : ∀ (k : Nat) (hk : k < metas.length) (hndK : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false),
          jv' ≠ k → ∀ (off len : UInt64), off.toNat + len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size →
          ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + off) len x := fun k hk hndK hne off len hfit hin => by
        have hIk := slotInfo c metas signers ix df.percProgId hB hk hndK
        have hPDk := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) (by omega)
        have hpo := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) (b := off) (by rw [hPDk]; omega)
        have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hjv' hk hne hndV' hndK
        unfold inSpanNat at hx; rw [hPDv] at hx; unfold UserSecurity.inSpan at hin; rw [hpo, hPDk] at hin; rw [hVSz'] at hD
        rcases hD with d | d <;> omega
      have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
      exact hFrame' x (by unfold inSpanNat at hx; rw [hPDv] at hx; omega)
        (hNotF jd' hjd' hndD' hDNeV.symm DexOff.vaultBalance 8 (by rw [hDSz']; decide))
        (hNotF jd' hjd' hndD' hDNeV.symm DexOff.totalCapital 8 (by rw [hDSz']; decide))
        (hNotF jp' hjp' hndP' hPNeV.symm PflOff.capital 8 (by rw [hPSz']; decide))
        hNot64
        (hNotF jdt' hjdt' hndDT' hDTNeV.symm UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hDTSz']; decide))
    have hWrtD : metaIsWritable metas df.dexKey := by
      rw [← hDexEq']; exact metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB hjd' hndD' hDWrtM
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
            hRdD DexOff.totalRewards (by decide), hRdD DexOff.vaultBalance (by decide)]
        exact hFive0
      have hBackPre : (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd') + DexOff.vaultBalance)).toNat ≤
          UserSecurity.splBalance sPre (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') := by
        rw [hRdD DexOff.vaultBalance (by decide)]
        have hSplPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjv' hndV' 64 (by rw [hOrV, hVInit.2.1]; decide)
        rw [hOrV, show UInt64.ofNat 64 = (64 : UInt64) from rfl] at hSplPre
        unfold UserSecurity.splBalance UserSecurity.SPL_TOKEN_AMOUNT_OFF; rw [hSplPre]; exact hBack0
      dsimp only [sPre] at hFivePre hBackPre
      exact ⟨by rw [hFive', hVb', hFivePre], by rw [hVb', hSpl']; omega⟩
    have hDexPost := commitTx_dex_vault_pair_conserved df c metas signers ix sPost hB hDex0 hjd' hjv' hndD' hndV' hDexEq' hVpKey'
      hWrtD (Or.inr (by rw [hVb']; omega)) (hHdrAll jd' hjd' hndD') (hHdrAll jv' hjv' hndV') hVNonAmt hDMag' hDVp' hBalRel
    -- `pfl' ≠ pKey` because `own'` signed and `u ∉ signers`!
    obtain ⟨pA, hPAcc, hPOwn, hPSz0, hPMag, hPDex, hPOwner, hPMCtx, hPLegs⟩ := hUsr0
    have hPflNeP : (metas[jp']'hjp').key ≠ pKey := fun h => by
      have hOrP : c.acctOrEmpty (metas[jp']'hjp').key = pA := by unfold Chain.acctOrEmpty; rw [h, hPAcc]
      have hIo := slotInfo c metas signers ix df.percProgId hB hjo' hndO'
      have hInSig : (metas[jo']'hjo').key ∈ signers := hIo.2.2.2.2.2.2.2.1.mp hOwnSig'
      have h56 := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjp' hndP' PflOff.owner.toNat (by rw [hOrP, hPSz0]; decide)
      rw [hOrP, show UInt64.ofNat PflOff.owner.toNat = PflOff.owner from rfl] at h56
      have hEqU : (metas[jo']'hjo').key = u := by rw [← hIo.2.2.2.1, readPubkey_eq_of_user hOwnKey', h56]; exact hPOwner
      exact hNotSig (hEqU ▸ hInSig)
    obtain ⟨pA', hP', hPO, hPD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost pKey pA hB hPAcc
      fun j hj hkj hnd => by
        have hOr : c.acctOrEmpty (metas[j]'hj).key = pA := by unfold Chain.acctOrEmpty; rw [hkj, hPAcc]
        have ⟨hO, hL⟩ := hHdrAll j hj hnd
        refine ⟨hO, hL, fun x hx => ?_⟩
        have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x (by rw [hOr]; exact hx)
        have hNotF : ∀ (k : Nat) (hk : k < metas.length) (hndK : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false),
            j ≠ k → ∀ (off len : UInt64), off.toNat + len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size →
            ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + off) len x := fun k hk hndK hne off len hfit hin => by
          have hIk := slotInfo c metas signers ix df.percProgId hB hk hndK
          have hPDk := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) (by omega)
          have hpo := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) (b := off) (by rw [hPDk]; omega)
          have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hk hne hnd hndK
          unfold UserSecurity.inSpan at hin; rw [hpo, hPDk] at hin; rcases hD with d | d <;> omega
        exact hFrame' x hb.1
          (hNotF jd' hjd' hndD' (fun h => by subst h; rw [hOr, hPSz0] at hDSz'; exact absurd hDSz' (by decide)) DexOff.vaultBalance 8 (by rw [hDSz']; decide))
          (hNotF jd' hjd' hndD' (fun h => by subst h; rw [hOr, hPSz0] at hDSz'; exact absurd hDSz' (by decide)) DexOff.totalCapital 8 (by rw [hDSz']; decide))
          (hNotF jp' hjp' hndP' (fun h => by subst h; exact hPflNeP hkj) PflOff.capital 8 (by rw [hPSz']; decide))
          (hNotF jv' hjv' hndV' (fun h => by subst h; rw [hOr, hPSz0] at hVSz'; exact absurd hVSz' (by decide)) UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide))
          (hNotF jdt' hjdt' hndDT' (fun h => by subst h; rw [hOr, hPSz0] at hDTSz'; exact absurd hDTSz' (by decide)) UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hDTSz']; decide))
    exact ⟨⟨hDexPost,
      ⟨pA', hP', hPO.trans hPOwn, by rw [hPD]; exact hPSz0, by rw [hPD]; exact hPMag,
        by rw [hPD]; exact hPDex, by rw [hPD]; exact hPOwner, by rw [hPD]; exact hPMCtx,
        fun idx hlt => by rw [hPD]; exact hPLegs idx hlt⟩,
      ⟨mA', hM', hMO.trans hMOwn, by rw [hMD]; exact hMSz0, by rw [hMD]; exact hMMag,
        by rw [hMD]; exact hMDex, by rw [hMD]; exact hMSt, by rw [hMD]; exact hMFb,
        by rw [hMD]; exact hMInsPos, by rw [hMD]; exact hMShPos⟩,
      ⟨rA', hR', hRO.trans hROwn, by rw [hRD]; exact hRSz0, by rw [hRD]; exact hRMag,
        by rw [hRD]; exact hROwner, by rw [hRD]; exact hRMkt⟩,
      hRewOut⟩,
      by unfold chainPflCapital Chain.acctOrEmpty; rw [hP', hPAcc, hPD]; exact Nat.le_refl _,
      by unfold chainMktInsurance chainMktTotalInsShares Chain.acctOrEmpty; rw [hM', hMAcc, hMD]; exact Nat.le_refl _,
      by unfold chainInsReceiptShares Chain.acctOrEmpty; rw [hR', hRAcc, hRD]⟩
  · -- BRANCH B: Foreign DEX (`dex.key ≠ df.dexKey`) → `vaultPda ≠ df.vaultTokKey` via TCB, `destTok` credit-only!
    obtain ⟨dexA, vA, _, hDAcc, hVAcc, hDOwn, hDSz0, _, _, hVInit, _, _, hVNat, _, _⟩ := hDex0
    obtain ⟨pA, hPAcc, hPOwn, hPSz0, _, hPDex, _, _, _⟩ := hUsr0
    have hPflNeP : (metas[jp]'hjp).key ≠ pKey := fun h => by
      have hOrP : c.acctOrEmpty (metas[jp]'hjp).key = pA := by unfold Chain.acctOrEmpty; rw [h, hPAcc]
      have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
      have hPD := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjp hndP PflOff.dex.toNat (by rw [hOrP, hPSz0]; decide)
      rw [hOrP, show UInt64.ofNat PflOff.dex.toNat = PflOff.dex from rfl] at hPD
      exact hDexEq (hId.2.2.2.1.symm.trans (hPflDex.symm.trans (hPD.trans hPDex)))
    have hVpNeV : (metas[jv]'hjv).key ≠ df.vaultTokKey :=
      foreign_vault_not_pda_src df tcb c metas signers ix hSign hB hInv0.1 hjd hjv hndD hndV hDexEq
        (hTcb df.percProgId df.dexKey df.vaultPdaKey vaultBump tcb)
    apply chainStepOk_of_data_unchanged df hInv0
    · obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost df.dexKey dexA hB hDAcc
        fun j hj hkj hnd => by
          have hOr : c.acctOrEmpty (metas[j]'hj).key = dexA := by unfold Chain.acctOrEmpty; rw [hkj, hDAcc]
          have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
          have ⟨a1, a2, a3⟩ := hUnchOf4 j hj hnd (fun h => by subst h; exact hDexEq hkj)
            (fun h => by subst h; rw [hOr, hDSz0] at hPSz; exact absurd hPSz (by decide))
            (fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hDOwn)).symm.trans hVpOwnPre))
            (fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hDOwn)).symm.trans hDTOwnPre))
          exact ⟨a1, a2, fun x hx => a3 x (by rw [hOr]; exact hx)⟩
      exact ⟨a', hA', fun x hx => by rw [hDAcc] at hx; cases hx; exact ⟨hO, hD⟩⟩
    · intro vA1 hV1; rw [hVAcc] at hV1; cases hV1
      apply commitTx_spl_credit_preserves c metas signers ix df.percProgId sPost df.vaultTokKey vA hB hVAcc hVInit
      intro j hj hkj hnd
      have hOr : c.acctOrEmpty (metas[j]'hj).key = vA := by unfold Chain.acctOrEmpty; rw [hkj, hVAcc]
      have hNeD : j ≠ jd := fun h => by subst h; rw [hOr, hVInit.2.1] at hDSz; exact absurd hDSz (by decide)
      have hNeP : j ≠ jp := fun h => by subst h; rw [hOr, hVInit.2.1] at hPSz; exact absurd hPSz (by decide)
      have hNeV : j ≠ jv := fun h => by subst h; exact hVpNeV hkj
      by_cases hEqDT : j = jdt
      · subst hEqDT
        have hNat0 : sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 109) = 0 := by
          have h := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd 109 (by rw [hOr, hVInit.2.1]; decide)
          rw [hOr, show UInt64.ofNat 109 = (109 : UInt64) from rfl] at h; exact h.trans hVNat
        have hDTNeD : accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd := fun h => by
          have h1 := (slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.1
          have h2 := (slotInfo c metas signers ix df.percProgId hB hjd hndD).2.2.2.1
          rw [h, h2] at h1; exact txAccSpecs_nonDup_key_ne c metas signers hj hjd hNeD hnd hndD h1.symm
        have hDTNeP : accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp := fun h => by
          have h1 := (slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.1
          have h2 := (slotInfo c metas signers ix df.percProgId hB hjp hndP).2.2.2.1
          rw [h, h2] at h1; exact txAccSpecs_nonDup_key_ne c metas signers hj hjp hNeP hnd hndP h1.symm
        exact hDTCredit hNat0 hDTNeD hDTNeP
      · have hI := slotInfo c metas signers ix df.percProgId hB hj hnd; rw [hOr, hVInit.2.1] at hI
        have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
        have h64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 64 := by
          rw [u64_add_toNat_noWrap (by rw [hPD]; have : (64 : UInt64).toNat = 64 := rfl; omega), hPD]; rfl
        have hAll253 : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 253 x → sPost.mem x = sPre.mem x := fun x hx => by
          unfold inSpanNat at hx
          exact hGenFrame x (by omega)
            (by have h := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD x (by omega) (by rw [hOr, hVInit.2.1]; omega)).1; rw [hDSz] at h; exact h)
            (by have h := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjp hNeP hnd hndP x (by omega) (by rw [hOr, hVInit.2.1]; omega)).1; rw [hPSz] at h; exact h)
            (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv hNeV hnd hndV x (by omega) (by rw [hOr, hVInit.2.1]; omega)).2.2.1
            (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjdt hEqDT hnd hndDT x (by omega) (by rw [hOr, hVInit.2.1]; omega)).2.2.1
        refine ⟨by unfold UserSecurity.splBalance UserSecurity.SPL_TOKEN_AMOUNT_OFF; rw [readU64_eq_of_memEqRange (s1 := sPost) (s2 := sPre) (by rw [h64]; omega) fun x hx => hAll253 x (by unfold inSpan at hx; unfold inSpanNat; rw [h64] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)]; exact Nat.le_refl _, fun x hx _ => hAll253 x hx⟩
    · obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost pKey pA hB hPAcc
        fun j hj hkj hnd => by
          have hOr : c.acctOrEmpty (metas[j]'hj).key = pA := by unfold Chain.acctOrEmpty; rw [hkj, hPAcc]
          have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
          have ⟨a1, a2, a3⟩ := hUnchOf4 j hj hnd
            (fun h => by subst h; rw [hOr, hPSz0] at hDSz; exact absurd hDSz (by decide))
            (fun h => by subst h; exact hPflNeP hkj)
            (fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hPOwn)).symm.trans hVpOwnPre))
            (fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hPOwn)).symm.trans hDTOwnPre))
          exact ⟨a1, a2, fun x hx => a3 x (by rw [hOr]; exact hx)⟩
      exact ⟨a', hA', fun x hx => by rw [hPAcc] at hx; cases hx; exact ⟨hO, hD⟩⟩
    · exact ⟨mA', hM', fun x hx => by rw [hMAcc] at hx; cases hx; exact ⟨hMO, hMD⟩⟩
    · exact ⟨rA', hR', fun x hx => by rw [hRAcc] at hx; cases hx; exact ⟨hRO, hRD⟩⟩
    · exact hRewOut

/-! ===========================================================================
    SECTION 3: OP 20 (`SweepSurplus`) & OP 21 (`ClaimReward`)
    =========================================================================== -/

private theorem op20_dex_writable {input : Ptr} {s s' : SvmState}
    (hCall : Program.handleSweepSurplus input s = .ok () s') :
    ∃ (dex caller mint vaultPda feeVaultTok tokProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict6 input PErr.aliasedAccounts s = .ok (dex, caller, mint, vaultPda, feeVaultTok, tokProg, ix, progId) s ∧
      s.mem (dex + ABI.accIsWritableOffset) ≠ 0 := by
  unfold Program.handleSweepSurplus at hCall
  obtain ⟨⟨dex, caller, mint, vaultPda, feeVaultTok, tokProg, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim hCall
  have _ := UserSecurity.parseStrict6_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, _⟩ := bind_ok_elim k2; have ⟨hW, _⟩ := requireWritable_mem_ne_zero h3
  exact ⟨dex, caller, mint, vaultPda, feeVaultTok, tokProg, ix, progId, h0, hW⟩

/-- **Op 20 (`SweepSurplus`)** on `serializeTx` → `commitTx` under `defaultCpiHandler`. -/
theorem targetTx_op20_ok
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners : Pubkey → Prop}
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ tcb.isOffCurve k)
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleSweepSurplus ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨n, dex, feeVaultTok, vaultPda, ixS, progPtr, h0, hRD, hRFV, hRV,
    ndD, ndFV, ndV, hDLen, hVpLink, hVpOwnPre, hFVOwnPre, hVpOwnPost, hFVOwnPost,
    hTcb, hSwap, hGenFrame, hFVCredit⟩ :=
    op20_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, hDEq, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jfv, hjfv, hFVEq, _, hndFVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRFV
  obtain ⟨jv, hjv, hVEq, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRV
  have hndD := hndDFn ndD; have hndFV := hndFVFn ndFV; have hndV := hndVFn ndV
  subst hDEq; subst hFVEq; subst hVEq
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hInv0 := hInv
  obtain ⟨hDex0, hUsr0, hMkt0, hRec0, hRew0⟩ := hInv
  have hHdrUnch_notTok : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ jv → j ≠ jfv →
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) := fun j hj hnd h1 h2 => by
    have hNB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1
    have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) →
        sPost.mem x = sPre.mem x := fun x hx => by
      have hb := hNB x hx
      apply hGenFrame x hb.1
      · by_cases h : j = jd
        · subst h; rw [← hDSz]; exact hb.2.2.2.1
        · have hNot := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd h hnd hndD x (by omega) (by omega)).1; rw [hDSz] at hNot; exact hNot
      · exact (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv h1 hnd hndV x (by omega) (by omega)).2.2.1
      · exact (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjfv h2 hnd hndFV x (by omega) (by omega)).2.2.1
    exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
  have hUnchOf3 : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ jd → j ≠ jv → j ≠ jfv →
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        sPost.mem x = sPre.mem x) := fun j hj hnd h1 h2 h3 => by
    have ⟨hO, hL⟩ := hHdrUnch_notTok j hj hnd h2 h3
    have hDB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2
    refine ⟨hO, hL, fun x hx => ?_⟩
    have hb := hDB x hx
    exact hGenFrame x hb.1
      (by have h := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd h1 hnd hndD x (by omega) (by omega)).1; rw [hDSz] at h; exact h)
      (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv h2 hnd hndV x (by omega) (by omega)).2.2.1
      (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjfv h3 hnd hndFV x (by omega) (by omega)).2.2.1
  have hRewOut : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hRew0 fun k j hj hkj hnd _ hOwn hSz _ => by
      by_cases hV : j = jv
      · subst hV; exact absurd (spl_slot_not_perc_mkt df c metas signers sPost hj hVpOwnPost hOwn) id
      · by_cases hFV : j = jfv
        · subst hFV; exact absurd (spl_slot_not_perc_mkt df c metas signers sPost hj hFVOwnPost hOwn) id
        · by_cases hD : j = jd
          · subst hD; have ⟨_, hL⟩ := hHdrUnch_notTok j hj hnd hV hFV; have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
            have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
            have hLenEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = UInt64.ofNat DexOff.size.toNat := by
              rw [readU64_eq_of_memEqRange (by rw [hP80]; omega) fun x hx => hL x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, hx.2⟩), hI.2.2.2.2.2.2.1, hDSz]
            unfold readChainAcctFromSlot at hSz; dsimp only at hSz; rw [ChainCommit.readByteArray_size, hLenEq] at hSz; exact absurd hSz (by decide)
          · have hM := hUnchOf3 j hj hnd hD hV hFV
            exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hRew0 k j hj hkj hnd
              ⟨hM.1, hM.2.1, fun x hx => hM.2.2 x (by rw [hkj]; exact hx)⟩ hOwn hSz (by assumption)
  have hPercUnch : ∀ (k : Pubkey) (old : ChainAcct), c.accts k = some old → old.owner = df.percProgId →
      old.data.size ≠ DexOff.size.toNat →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data := fun k old hOld hOwn hNeD => by
    obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k old hB hOld
      fun j hj hkj hnd => by
        have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
        have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
        have ⟨a1, a2, a3⟩ := hUnchOf3 j hj hnd
          (fun h => by subst h; rw [hOr] at hDSz; exact hNeD hDSz)
          (fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hOwn)).symm.trans hVpOwnPre))
          (fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hOwn)).symm.trans hFVOwnPre))
        exact ⟨a1, a2, fun x hx => a3 x (by rw [hOr]; exact hx)⟩
    exact ⟨a', hA', hO, hD⟩
  obtain ⟨pA, hPAcc, hPOwn, hPSz0, hPMag, hPDex, hPOwner, hPMCtx, hPLegs⟩ := hUsr0
  obtain ⟨mA, hMAcc, hMOwn, hMSz0, hMMag, hMDex, hMSt, hMFb, hMInsPos, hMShPos⟩ := hMkt0
  obtain ⟨rA, hRAcc, hROwn, hRSz0, hRMag, hROwner, hRMkt⟩ := hRec0
  obtain ⟨pA', hP', hPO, hPD⟩ := hPercUnch pKey pA hPAcc hPOwn (by rw [hPSz0]; decide)
  obtain ⟨mA', hM', hMO, hMD⟩ := hPercUnch mKey mA hMAcc hMOwn (by rw [hMSz0]; decide)
  obtain ⟨rA', hR', hRO, hRD⟩ := hPercUnch rKey rA hRAcc hROwn (by rw [hRSz0]; decide)
  by_cases hDexEq : (metas[jd]'hjd).key = df.dexKey
  · -- BRANCH A: Real DEX `df.dexKey` → swap to `safeSplCpiHandler`, apply `compiled_op20_sweepSurplus_spec`!
    obtain ⟨_, _, hVpNat0, hVpOwn32, hVpDel72⟩ := spl_slot_info_of_chainDex df c metas signers ix hB hDex0 hjd hjv hndD hndV hDexEq hVpLink
    have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
    have hSwapCall := hSwap df.dexKey df.vaultPdaKey (hId.2.2.2.1.trans hDexEq) hVpNat0 hVpOwn32 hVpDel72
    obtain ⟨dex', cal', mint', vp', fv', tp', ix', pid', amt, hP6, _, _, hDLen', _, _, hVpLink', _, hFVNeVpK, _, hTokAcc, hBody⟩ :=
      UserSecurity.compiled_op20_sweepSurplus_spec (safeSplLaw df.dexKey df.vaultPdaKey) hSwapCall
    have hEqP6 : parseStrict6 ACC_MEM_LO PErr.aliasedAccounts sPre = .ok (dex', cal', mint', vp', fv', tp', ix', pid') sPre := by
      have hC := (ChainOpFrames.cfs_parseStrict6 (R := fun _ => False) ACC_MEM_LO PErr.aliasedAccounts).1 defaultCpiHandler
        { sPre with cpiHandler := safeSplCpiHandler df.dexKey df.vaultPdaKey }
        { sPre with cpiHandler := safeSplCpiHandler df.dexKey df.vaultPdaKey } _ hP6
      rwa [with_cpi_default hRes.2.2.1] at hC
    obtain ⟨d2, c2, m2, vp2, fv2, tp2, ix2, pid2, hP6b, hDWrtM⟩ := op20_dex_writable hCall
    rw [hEqP6] at hP6b; cases hP6b
    obtain ⟨n', h0', hRD', _, _, hRV', hRFV', hRT'⟩ := UserSecurity.parseStrict6_reach hEqP6
    have ⟨ndD', _, _, ndV', ndFV', ndT'⟩ :
        sPre.mem dex' = ABI.nonDupMarker ∧ sPre.mem cal' = ABI.nonDupMarker ∧ sPre.mem mint' = ABI.nonDupMarker ∧
        sPre.mem vp' = ABI.nonDupMarker ∧ sPre.mem fv' = ABI.nonDupMarker ∧ sPre.mem tp' = ABI.nonDupMarker := by
      unfold parseStrict6 at hEqP6
      obtain ⟨⟨_, _, _, _, _, _, _, _⟩, sa, _, ka⟩ := bind_ok_elim hEqP6
      obtain ⟨_, sb, hb, kb⟩ := bind_ok_elim ka; rw [AccountView.requireNonDup_ok_iff] at hb; rcases hb with ⟨d0, rfl⟩
      obtain ⟨_, sc, hc, kc⟩ := bind_ok_elim kb; rw [AccountView.requireNonDup_ok_iff] at hc; rcases hc with ⟨d1, rfl⟩
      obtain ⟨_, sd, hd, kd⟩ := bind_ok_elim kc; rw [AccountView.requireNonDup_ok_iff] at hd; rcases hd with ⟨d2, rfl⟩
      obtain ⟨_, se, he, ke⟩ := bind_ok_elim kd; rw [AccountView.requireNonDup_ok_iff] at he; rcases he with ⟨d3, rfl⟩
      obtain ⟨_, sf, hf, kf⟩ := bind_ok_elim ke; rw [AccountView.requireNonDup_ok_iff] at hf; rcases hf with ⟨d4, rfl⟩
      obtain ⟨_, sg, hg, kg⟩ := bind_ok_elim kf; rw [AccountView.requireNonDup_ok_iff] at hg; rcases hg with ⟨d5, rfl⟩
      cases kg; exact ⟨d0, d1, d2, d3, d4, d5⟩
    obtain ⟨jd', hjd', hDEq', _, hndDFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRD'
    obtain ⟨jv', hjv', hVEq', _, hndVFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRV'
    obtain ⟨jfv', hjfv', hFVEq', _, hndFVFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRFV'
    obtain ⟨jt', hjt', hTEq', _, hndTFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRT'
    have hndD' := hndDFn' ndD'; have hndV' := hndVFn' ndV'; have hndFV' := hndFVFn' ndFV'; have hndT' := hndTFn' ndT'
    subst hDEq'; subst hVEq'; subst hFVEq'; subst hTEq'
    rw [readU64_with_cpi] at hDLen'
    simp only [user_readPubkey_with_cpi] at hVpLink' hFVNeVpK
    have hDSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd' hndD' hDLen'
    have hEq0 := h0.symm.trans h0'; injection hEq0 with hTup
    have hDexPtrEq : accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd' = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd :=
      (congrArg (fun t => t.2.1) hTup).symm
    have hDexEq' : (metas[jd']'hjd').key = df.dexKey := by
      have hId' := slotInfo c metas signers ix df.percProgId hB hjd' hndD'
      rw [← hId'.2.2.2.1, hDexPtrEq, hId.2.2.2.1]; exact hDexEq
    have hVpL := readPubkey_eq_of_user hVpLink'
    obtain ⟨hVpKey', hVSz', _, _, _⟩ := spl_slot_info_of_chainDex df c metas signers ix hB hDex0 hjd' hjv' hndD' hndV' hDexEq' hVpL
    have hDNeV : jd' ≠ jv' := fun h => by subst h; rw [hDSz'] at hVSz'; exact absurd hVSz' (by decide)
    have hFVNeV : jfv' ≠ jv' := fun h => by subst h; exact hFVNeVpK hVpLink'
    have hVBD := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjd' hndD' (sz := DexOff.size) (by rw [hDSz']; decide)
    have hVBT0 := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjt' hndT' (sz := 0) (Nat.zero_le _)
    have hVBV0 := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjv' hndV' (sz := 0) (Nat.zero_le _)
    have hVBFV0 := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjfv' hndFV' (sz := 0) (Nat.zero_le _)
    have ⟨_, ⟨_, hFVSZ⟩⟩ := hTokAcc hVBD hVBT0 hVBV0 hVBFV0
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjt' hjd' hndT' hndD' (Nat.le_of_eq hDSz'.symm))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjv' hjd' hndV' hndD' (Nat.le_of_eq hDSz'.symm))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjfv' hjd' hndFV' hndD' (Nat.le_of_eq hDSz'.symm))
    rw [readU64_with_cpi] at hFVSZ
    have hFVSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjfv' hndFV' hFVSZ
    have hDNeFV : jd' ≠ jfv' := fun h => by subst h; rw [hDSz'] at hFVSz'; exact absurd hFVSz' (by decide)
    have hVBV := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjv' hndV' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hVSz']; decide)
    have hVBFV := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjfv' hndFV' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hFVSz']; decide)
    obtain ⟨hAmtSpl, hAmtVb, _, hSpl', hVb', _, hFive', _, _, _, _, hDMag', _, hDVp', _, _, _, hFrame'⟩ :=
      hBody hVBD hVBV hVBFV hVBT0
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjv' hDNeV hndD' hndV' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hVSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjfv' hDNeFV hndD' hndFV' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hFVSz'.symm))
        (slot_keyDisj_any c metas signers ix df.percProgId hB hjt' hjd' hndT' hndD' (Nat.le_of_eq hDSz'.symm))
    simp only [readU64_with_cpi, readU32_with_cpi, user_readPubkey_with_cpi, splBalance_with_cpi, dexFiveSum_with_cpi] at hAmtSpl hAmtVb hSpl' hVb' hFive' hDMag' hDVp' hFrame'
    have hHdrAll : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
        (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
        (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) := fun j hj hnd => by
      have hNB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1
      have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) →
          sPost.mem x = sPre.mem x := fun x hx => by
        have hb := hNB x hx
        have hNotF : ∀ (k : Nat) (hk : k < metas.length) (hndK : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false)
            (off len : UInt64), off.toNat + len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size →
            ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + off) len x := fun k hk hndK off len hfit hin => by
          have hIk := slotInfo c metas signers ix df.percProgId hB hk hndK
          have hPDk := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) (by omega)
          have hpo := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) (b := off) (by rw [hPDk]; omega)
          unfold UserSecurity.inSpan at hin; rw [hpo, hPDk] at hin
          by_cases hjk : j = k
          · subst hjk; omega
          · have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hk hjk hnd hndK; rcases hD with d | d <;> omega
        exact hFrame' x hb.1
          (hNotF jd' hjd' hndD' DexOff.totalSurplus 8 (by rw [hDSz']; decide))
          (hNotF jd' hjd' hndD' DexOff.vaultBalance 8 (by rw [hDSz']; decide))
          (hNotF jv' hjv' hndV' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide))
          (hNotF jfv' hjfv' hndFV' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hFVSz']; decide))
      exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
    have hVNonAmt : ∀ x : UInt64, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv')) 165 x →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') + 64) 8 x →
        sPost.mem x = sPre.mem x := fun x hx hNot64 => by
      have hIv := slotInfo c metas signers ix df.percProgId hB hjv' hndV'
      have hPDv := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') (by omega)
      have hNotF : ∀ (k : Nat) (hk : k < metas.length) (hndK : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false),
          jv' ≠ k → ∀ (off len : UInt64), off.toNat + len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size →
          ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + off) len x := fun k hk hndK hne off len hfit hin => by
        have hIk := slotInfo c metas signers ix df.percProgId hB hk hndK
        have hPDk := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) (by omega)
        have hpo := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) (b := off) (by rw [hPDk]; omega)
        have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hjv' hk hne hndV' hndK
        unfold inSpanNat at hx; rw [hPDv] at hx; unfold UserSecurity.inSpan at hin; rw [hpo, hPDk] at hin; rw [hVSz'] at hD
        rcases hD with d | d <;> omega
      have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
      exact hFrame' x (by unfold inSpanNat at hx; rw [hPDv] at hx; omega)
        (hNotF jd' hjd' hndD' hDNeV.symm DexOff.totalSurplus 8 (by rw [hDSz']; decide))
        (hNotF jd' hjd' hndD' hDNeV.symm DexOff.vaultBalance 8 (by rw [hDSz']; decide))
        hNot64
        (hNotF jfv' hjfv' hndFV' hFVNeV.symm UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hFVSz']; decide))
    have hWrtD : metaIsWritable metas df.dexKey := by
      rw [← hDexEq']; exact metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB hjd' hndD' hDWrtM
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
            hRdD DexOff.totalRewards (by decide), hRdD DexOff.vaultBalance (by decide)]
        exact hFive0
      have hBackPre : (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd') + DexOff.vaultBalance)).toNat ≤
          UserSecurity.splBalance sPre (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') := by
        rw [hRdD DexOff.vaultBalance (by decide)]
        have hSplPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjv' hndV' 64 (by rw [hOrV, hVInit.2.1]; decide)
        rw [hOrV, show UInt64.ofNat 64 = (64 : UInt64) from rfl] at hSplPre
        unfold UserSecurity.splBalance UserSecurity.SPL_TOKEN_AMOUNT_OFF; rw [hSplPre]; exact hBack0
      dsimp only [sPre] at hFivePre hBackPre
      exact ⟨by rw [hFive', hVb', hFivePre], by rw [hVb', hSpl']; omega⟩
    have hDexPost := commitTx_dex_vault_pair_conserved df c metas signers ix sPost hB hDex0 hjd' hjv' hndD' hndV' hDexEq' hVpKey'
      hWrtD (Or.inr (by rw [hVb']; omega)) (hHdrAll jd' hjd' hndD') (hHdrAll jv' hjv' hndV') hVNonAmt hDMag' hDVp' hBalRel
    exact ⟨⟨hDexPost,
      ⟨pA', hP', hPO.trans hPOwn, by rw [hPD]; exact hPSz0, by rw [hPD]; exact hPMag,
        by rw [hPD]; exact hPDex, by rw [hPD]; exact hPOwner, by rw [hPD]; exact hPMCtx,
        fun idx hlt => by rw [hPD]; exact hPLegs idx hlt⟩,
      ⟨mA', hM', hMO.trans hMOwn, by rw [hMD]; exact hMSz0, by rw [hMD]; exact hMMag,
        by rw [hMD]; exact hMDex, by rw [hMD]; exact hMSt, by rw [hMD]; exact hMFb,
        by rw [hMD]; exact hMInsPos, by rw [hMD]; exact hMShPos⟩,
      ⟨rA', hR', hRO.trans hROwn, by rw [hRD]; exact hRSz0, by rw [hRD]; exact hRMag,
        by rw [hRD]; exact hROwner, by rw [hRD]; exact hRMkt⟩,
      hRewOut⟩,
      by unfold chainPflCapital Chain.acctOrEmpty; rw [hP', hPAcc, hPD]; exact Nat.le_refl _,
      by unfold chainMktInsurance chainMktTotalInsShares Chain.acctOrEmpty; rw [hM', hMAcc, hMD]; exact Nat.le_refl _,
      by unfold chainInsReceiptShares Chain.acctOrEmpty; rw [hR', hRAcc, hRD]⟩
  · -- BRANCH B: Foreign DEX (`dex.key ≠ df.dexKey`)
    obtain ⟨dexA, vA, hVpEq, hDAcc, hVAcc, hDOwn, hDSz0, hDMag, hDVp, hVInit, hVOwn, hVDel, hVNat, hFive, hBacked⟩ := hDex0
    have hVpNeV : (metas[jv]'hjv).key ≠ df.vaultTokKey :=
      foreign_vault_not_pda_src df tcb c metas signers ix hSign hB hInv0.1 hjd hjv hndD hndV hDexEq
        (hTcb df.percProgId df.dexKey df.vaultPdaKey vaultBump tcb)
    apply chainStepOk_of_data_unchanged df hInv0
    · obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost df.dexKey dexA hB hDAcc
        fun j hj hkj hnd => by
          have hOr : c.acctOrEmpty (metas[j]'hj).key = dexA := by unfold Chain.acctOrEmpty; rw [hkj, hDAcc]
          have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
          have ⟨a1, a2, a3⟩ := hUnchOf3 j hj hnd (fun h => by subst h; exact hDexEq hkj)
            (fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hDOwn)).symm.trans hVpOwnPre))
            (fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hDOwn)).symm.trans hFVOwnPre))
          exact ⟨a1, a2, fun x hx => a3 x (by rw [hOr]; exact hx)⟩
      exact ⟨a', hA', fun x hx => by rw [hDAcc] at hx; cases hx; exact ⟨hO, hD⟩⟩
    · intro vA1 hV1; rw [hVAcc] at hV1; cases hV1
      apply commitTx_spl_credit_preserves c metas signers ix df.percProgId sPost df.vaultTokKey vA hB hVAcc hVInit
      intro j hj hkj hnd
      have hOr : c.acctOrEmpty (metas[j]'hj).key = vA := by unfold Chain.acctOrEmpty; rw [hkj, hVAcc]
      have hNeD : j ≠ jd := fun h => by subst h; rw [hOr, hVInit.2.1] at hDSz; exact absurd hDSz (by decide)
      have hNeV : j ≠ jv := fun h => by subst h; exact hVpNeV hkj
      by_cases hEqFV : j = jfv
      · subst hEqFV
        have hNat0 : sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 109) = 0 := by
          have h := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd 109 (by rw [hOr, hVInit.2.1]; decide)
          rw [hOr, show UInt64.ofNat 109 = (109 : UInt64) from rfl] at h; exact h.trans hVNat
        have hFVNeD : accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd := fun h => by
          have h1 := (slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.1
          have h2 := (slotInfo c metas signers ix df.percProgId hB hjd hndD).2.2.2.1
          rw [h, h2] at h1; exact txAccSpecs_nonDup_key_ne c metas signers hj hjd hNeD hnd hndD h1.symm
        exact hFVCredit hNat0 hFVNeD
      · have hI := slotInfo c metas signers ix df.percProgId hB hj hnd; rw [hOr, hVInit.2.1] at hI
        have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
        have h64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 64 := by
          rw [u64_add_toNat_noWrap (by rw [hPD]; have : (64 : UInt64).toNat = 64 := rfl; omega), hPD]; rfl
        have hAll253 : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 253 x → sPost.mem x = sPre.mem x := fun x hx => by
          unfold inSpanNat at hx
          exact hGenFrame x (by omega)
            (by have h := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD x (by omega) (by rw [hOr, hVInit.2.1]; omega)).1; rw [hDSz] at h; exact h)
            (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv hNeV hnd hndV x (by omega) (by rw [hOr, hVInit.2.1]; omega)).2.2.1
            (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjfv hEqFV hnd hndFV x (by omega) (by rw [hOr, hVInit.2.1]; omega)).2.2.1
        refine ⟨by unfold UserSecurity.splBalance UserSecurity.SPL_TOKEN_AMOUNT_OFF; rw [readU64_eq_of_memEqRange (s1 := sPost) (s2 := sPre) (by rw [h64]; omega) fun x hx => hAll253 x (by unfold inSpan at hx; unfold inSpanNat; rw [h64] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)]; exact Nat.le_refl _, fun x hx _ => hAll253 x hx⟩
    · exact ⟨pA', hP', fun x hx => by rw [hPAcc] at hx; cases hx; exact ⟨hPO, hPD⟩⟩
    · exact ⟨mA', hM', fun x hx => by rw [hMAcc] at hx; cases hx; exact ⟨hMO, hMD⟩⟩
    · exact ⟨rA', hR', fun x hx => by rw [hRAcc] at hx; cases hx; exact ⟨hRO, hRD⟩⟩
    · exact hRewOut

private theorem op21_dex_writable_and_mkt_magic {input : Ptr} {s s' : SvmState}
    (hCall : Program.handleClaimReward input s = .ok () s') :
    ∃ (dex mkt rewAuth mint vaultPda destTok tokProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict7 input PErr.aliasedAccounts s = .ok (dex, mkt, rewAuth, mint, vaultPda, destTok, tokProg, ix, progId) s ∧
      s.mem (dex + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET := by
  unfold Program.handleClaimReward at hCall
  obtain ⟨⟨dex, mkt, rewAuth, mint, vaultPda, destTok, tokProg, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim hCall
  have _ := UserSecurity.parseStrict7_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨hW, _⟩ := requireWritable_mem_ne_zero h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have _ := UserSecurity.requireWritable_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have _ := UserSecurity.requireWritable_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have _ := UserSecurity.requireWritable_ok_pure h6; subst s6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h7; subst s7
  obtain ⟨_, s8, h8, _⟩ := bind_ok_elim k7; have ⟨_, _, _, hMag⟩ := UserSecurity.checkOwnedMagic_ok_pure h8
  exact ⟨dex, mkt, rewAuth, mint, vaultPda, destTok, tokProg, ix, progId, h0, hW, hMag⟩

/-- **Op 21 (`ClaimReward`)** on `serializeTx` → `commitTx` under `defaultCpiHandler`. -/
theorem targetTx_op21_ok
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners : Pubkey → Prop}
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ tcb.isOffCurve k)
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleClaimReward ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨n, dex, mkt, destTok, vaultPda, ixS, progPtr, h0, hRD, hRM, hRDT, hRV,
    ndD, ndM, ndDT, ndV, hDLen, hMLen, hMktDex, hVpLink,
    hVpOwnPre, hDTOwnPre, hVpOwnPost, hDTOwnPost, hTcb, hSwap, hGenFrame, hDTCredit⟩ :=
    op21_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, hDEq, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, hMEq, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jdt, hjdt, hDTEq, _, hndDTFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRDT
  obtain ⟨jv, hjv, hVEq, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRV
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndDT := hndDTFn ndDT; have hndV := hndVFn ndV
  subst hDEq; subst hMEq; subst hDTEq; subst hVEq
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hIm := slotInfo c metas signers ix df.percProgId hB hjm hndM; rw [hMSz] at hIm
  have hPDm := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (by have : MktOff.size.toNat = 416 := rfl; omega)
  have hMRewAcc := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (b := MktOff.rewardAccrued)
    (by rw [hPDm]; have : MktOff.size.toNat = 416 := rfl; have : MktOff.rewardAccrued.toNat = 360 := rfl; omega)
  have hInv0 := hInv
  obtain ⟨hDex0, hUsr0, hMkt0, hRec0, hRew0⟩ := hInv
  have hHdrUnch_notTok : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ jv → j ≠ jdt →
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) := fun j hj hnd h1 h2 => by
    have hNB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1
    have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) →
        sPost.mem x = sPre.mem x := fun x hx => by
      have hb := hNB x hx
      apply hGenFrame x hb.1
      · by_cases h : j = jd
        · subst h; rw [← hDSz]; exact hb.2.2.2.1
        · have hNot := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd h hnd hndD x (by omega) (by omega)).1; rw [hDSz] at hNot; exact hNot
      · intro hin; unfold inSpanNat at hin; rw [hMRewAcc, hPDm] at hin
        have : MktOff.rewardAccrued.toNat = 360 := rfl; have : MktOff.size.toNat = 416 := rfl
        by_cases h : j = jm
        · subst h; omega
        · have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hjm h hnd hndM; rw [hMSz] at hD; rcases hD with d | d <;> omega
      · exact (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv h1 hnd hndV x (by omega) (by omega)).2.2.1
      · exact (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjdt h2 hnd hndDT x (by omega) (by omega)).2.2.1
    exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
  have hUnchOf4 : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ jd → j ≠ jm → j ≠ jv → j ≠ jdt →
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        sPost.mem x = sPre.mem x) := fun j hj hnd h1 h2 h3 h4 => by
    have ⟨hO, hL⟩ := hHdrUnch_notTok j hj hnd h3 h4
    have hDB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2
    refine ⟨hO, hL, fun x hx => ?_⟩
    have hb := hDB x hx
    exact hGenFrame x hb.1
      (by have h := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd h1 hnd hndD x (by omega) (by omega)).1; rw [hDSz] at h; exact h)
      (fun hin => by
        unfold inSpanNat at hin; rw [hMRewAcc, hPDm] at hin
        have : MktOff.rewardAccrued.toNat = 360 := rfl; have : MktOff.size.toNat = 416 := rfl
        have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hjm h2 hnd hndM; rw [hMSz] at hD; rcases hD with d | d <;> omega)
      (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv h3 hnd hndV x (by omega) (by omega)).2.2.1
      (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjdt h4 hnd hndDT x (by omega) (by omega)).2.2.1
  have hMNeD : jm ≠ jd := fun h => by subst h; rw [hDSz] at hMSz; exact absurd hMSz (by decide)
  -- Helper: on `jm` when `jm ≠ jv` and `jm ≠ jdt`, ALL bytes of `mkt` OUTSIDE `rewardAccrued [360..368)` are untouched!
  have hMktNonRewAcc : jm ≠ jv → jm ≠ jdt →
      ∀ (off len : Nat), off + len ≤ 360 →
      ∀ x : UInt64, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + UInt64.ofNat off) len x →
      sPost.mem x = sPre.mem x := fun hNV hNDT off len hle x hx => by
    have h416 : MktOff.size.toNat = 416 := rfl
    have h360 : MktOff.rewardAccrued.toNat = 360 := rfl
    have ho := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (k := off) (by rw [hPDm]; omega)
    unfold inSpanNat at hx; rw [ho, hPDm] at hx
    have hInM : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (c.acctOrEmpty (metas[jm]'hjm).key).data.size x := by
      unfold inSpanNat; rw [hPDm, hMSz]; omega
    have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hjm hndM).2 x hInM
    exact hGenFrame x hb.1
      (by have h := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hjm hjd hMNeD hndM hndD x (by omega) (by omega)).1; rw [hDSz] at h; exact h)
      (fun hin => by unfold inSpanNat at hin; rw [hMRewAcc, hPDm] at hin; omega)
      (slot_disj_other_nonDup c metas signers ix df.percProgId hB hjm hjv hNV hndM hndV x (by omega) (by omega)).2.2.1
      (slot_disj_other_nonDup c metas signers ix df.percProgId hB hjm hjdt hNDT hndM hndDT x (by omega) (by omega)).2.2.1
  have hRewOut : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hRew0 fun k j hj hkj hnd hWrt hOwn hSz hMag => by
      by_cases hV : j = jv
      · subst hV; exact absurd (spl_slot_not_perc_mkt df c metas signers sPost hj hVpOwnPost hOwn) id
      · by_cases hDT : j = jdt
        · subst hDT; exact absurd (spl_slot_not_perc_mkt df c metas signers sPost hj hDTOwnPost hOwn) id
        · by_cases hD : j = jd
          · subst hD; have ⟨_, hL⟩ := hHdrUnch_notTok j hj hnd hV hDT; have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
            have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
            have hLenEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = UInt64.ofNat DexOff.size.toNat := by
              rw [readU64_eq_of_memEqRange (by rw [hP80]; omega) fun x hx => hL x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, hx.2⟩), hI.2.2.2.2.2.2.1, hDSz]
            unfold readChainAcctFromSlot at hSz; dsimp only at hSz; rw [ChainCommit.readByteArray_size, hLenEq] at hSz; exact absurd hSz (by decide)
          · by_cases hM : j = jm
            · subst hM
              have ⟨hO, hL⟩ := hHdrUnch_notTok j hj hnd hV hDT
              have hPreMag : sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = MAGIC_MARKET := by
                have hM0 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat 0).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 := by
                  rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0, hPDm]
                have hEqMag : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) =
                    sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) :=
                  readU32_eq_of_mem_agree (by rw [hPDm]; have : MktOff.size.toNat = 416 := rfl; omega) (by rw [hPDm]; omega) fun x _ hx =>
                    hMktNonRewAcc hV hDT 0 4 (by decide) x (by rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0]; exact hx)
                have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
                have hLenEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = UInt64.ofNat MktOff.size.toNat := by
                  rw [readU64_eq_of_memEqRange (by rw [hP80]; omega) fun x hx => hL x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, hx.2⟩), hIm.2.2.2.2.2.2.1]
                unfold readChainAcctFromSlot at hMag; dsimp only at hMag
                rw [show MktOff.magic.toNat = 0 from rfl, ChainCommit.byteArrayReadU32_readByteArray sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset)).toNat 0 (by rw [hLenEq]; decide) (by rw [hPDm, hLenEq]; have : (UInt64.ofNat MktOff.size.toNat).toNat = 416 := rfl; have : MktOff.size.toNat = 416 := rfl; omega),
                    show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0, hEqMag] at hMag
                exact hMag
              have hRewEq : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.rewardBps) =
                  sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.rewardBps) := by
                have h352 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.rewardBps).toNat =
                    (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 352 := by
                  rw [u64_add_toNat_noWrap (by rw [hPDm]; have : MktOff.rewardBps.toNat = 352 := rfl; have : MktOff.size.toNat = 416 := rfl; omega), hPDm]; rfl
                exact readU64_eq_of_memEqRange (by rw [h352]; have : MktOff.size.toNat = 416 := rfl; omega) fun x hx =>
                  hMktNonRewAcc hV hDT MktOff.rewardBps.toNat 8 (by decide) x
                    (by rw [show UInt64.ofNat MktOff.rewardBps.toNat = MktOff.rewardBps from rfl]; unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, hx.2⟩)
              exact mkt_slot_rewBps_preserved df c metas signers ix sPost hB hRew0 hj hkj hnd hWrt hMSz hO hL hPreMag hRewEq hOwn
            · have hM' := hUnchOf4 j hj hnd hD hM hV hDT
              exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hRew0 k j hj hkj hnd
                ⟨hM'.1, hM'.2.1, fun x hx => hM'.2.2 x (by rw [hkj]; exact hx)⟩ hOwn hSz hMag
  -- `pKey` and `rKey` are ALWAYS untouched (`976 ≠ 208, 416`, `88 ≠ 208, 416`, and `owner = df.percProgId ≠ splTokenProgId`)!
  have hPflRecUnch : ∀ (k : Pubkey) (old : ChainAcct), c.accts k = some old → old.owner = df.percProgId →
      old.data.size ≠ DexOff.size.toNat → old.data.size ≠ MktOff.size.toNat →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data := fun k old hOld hOwn hNeD hNeM => by
    obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k old hB hOld
      fun j hj hkj hnd => by
        have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
        have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
        have ⟨a1, a2, a3⟩ := hUnchOf4 j hj hnd
          (fun h => by subst h; rw [hOr] at hDSz; exact hNeD hDSz)
          (fun h => by subst h; rw [hOr] at hMSz; exact hNeM hMSz)
          (fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hOwn)).symm.trans hVpOwnPre))
          (fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hOwn)).symm.trans hDTOwnPre))
        exact ⟨a1, a2, fun x hx => a3 x (by rw [hOr]; exact hx)⟩
    exact ⟨a', hA', hO, hD⟩
  obtain ⟨pA, hPAcc, hPOwn, hPSz0, hPMag, hPDex, hPOwner, hPMCtx, hPLegs⟩ := hUsr0
  obtain ⟨rA, hRAcc, hROwn, hRSz0, hRMag, hROwner, hRMkt⟩ := hRec0
  obtain ⟨pA', hP', hPO, hPD⟩ := hPflRecUnch pKey pA hPAcc hPOwn (by rw [hPSz0]; decide) (by rw [hPSz0]; decide)
  obtain ⟨rA', hR', hRO, hRD⟩ := hPflRecUnch rKey rA hRAcc hROwn (by rw [hRSz0]; decide) (by rw [hRSz0]; decide)
  -- `mKey` ALWAYS preserves `ChainMktInsOk` and `I_m, S_m` because even if `jm = mKey`, ONLY `rewardAccrued [360..368)` changes!
  have ⟨hMktPost, hNav⟩ := commitTx_mkt_ins_of_pres df c metas signers ix sPost mKey hB hMkt0 fun j hj hkj hnd _ => by
    obtain ⟨mA, hMAcc, hMOwn, hMSz0, hMMag, hMDex, hMSt, _, _, _⟩ := hMkt0
    have hOr : c.acctOrEmpty (metas[j]'hj).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hMAcc]
    have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
    have hNeD : j ≠ jd := fun h => by subst h; rw [hOr, hMSz0] at hDSz; exact absurd hDSz (by decide)
    have hNeV : j ≠ jv := fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hMOwn)).symm.trans hVpOwnPre)
    have hNeDT : j ≠ jdt := fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hMOwn)).symm.trans hDTOwnPre)
    have ⟨hO, hL⟩ := hHdrUnch_notTok j hj hnd hNeV hNeDT
    have hLt360 : ∀ (off len : Nat), off + len ≤ 360 →
        ∀ x : UInt64, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off) len x →
        sPost.mem x = sPre.mem x := fun off len hle x hx => by
      by_cases hM : j = jm
      · subst hM; exact hMktNonRewAcc hNeV hNeDT off len hle x hx
      · have hD := (hUnchOf4 j hj hnd hNeD hM hNeV hNeDT).2.2
        have h416 : MktOff.size.toNat = 416 := rfl
        rw [hOr, hMSz0] at hI
        have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
        have ho := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (k := off) (by rw [hPD]; omega)
        unfold inSpanNat at hx; rw [ho, hPD] at hx
        exact hD x (by unfold inSpanNat; rw [hOr, hMSz0, hPD]; omega)
    rw [hOr, hMSz0] at hI
    have h416 : MktOff.size.toNat = 416 := rfl
    have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
    have hPreMag := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd MktOff.magic.toNat (by rw [hOr, hMSz0]; decide)
    rw [hOr, show UInt64.ofNat MktOff.magic.toNat = MktOff.magic from rfl] at hPreMag
    have hPreDex := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hj hnd MktOff.dex.toNat (by rw [hOr, hMSz0]; decide)
    rw [hOr, show UInt64.ofNat MktOff.dex.toNat = MktOff.dex from rfl] at hPreDex
    have hPreSt := hI.2.2.2.2.2.2.2.2 MktOff.status.toNat (by decide)
    rw [show UInt64.ofNat MktOff.status.toNat = MktOff.status from rfl] at hPreSt
    have hU64Lt360 : ∀ (off : UInt64), off.toNat + 8 ≤ 360 →
        sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) =
        sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) := fun off hf => by
      have ho : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + off.toNat := by
        rw [u64_add_toNat_noWrap (by rw [hPD]; omega), hPD]
      exact readU64_eq_of_memEqRange (by rw [ho]; omega) fun x hx =>
        hLt360 off.toNat 8 hf x (by rw [UInt64.ofNat_toNat]; unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, hx.2⟩)
    refine ⟨hO, hL, ?_, ?_, ?_, ?_, hU64Lt360 MktOff.totalInsShares (by decide),
      fun _ _ => by unfold UserSecurity.mktIns; rw [hU64Lt360 MktOff.insurance (by decide)]; exact Nat.le_refl _⟩
    · rw [readU32_eq_of_mem_agree (s2 := sPre) (by rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.magic.toNat = 0 := rfl; omega), hPD]; have : MktOff.magic.toNat = 0 := rfl; omega)
        (by rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.magic.toNat = 0 := rfl; omega), hPD]; have : MktOff.magic.toNat = 0 := rfl; omega)
        fun x _ hx => hLt360 MktOff.magic.toNat 4 (by decide) x (by rw [show UInt64.ofNat MktOff.magic.toNat = MktOff.magic from rfl]; exact hx)]
      exact hPreMag.trans hMMag
    · have ho : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.dex).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 16 := by
        rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.dex.toNat = 16 := rfl; omega), hPD]; rfl
      rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [ho]; omega) (by rw [ho]; omega)
        fun x _ hx => hLt360 MktOff.dex.toNat 32 (by decide) x (by rw [show UInt64.ofNat MktOff.dex.toNat = MktOff.dex from rfl]; exact hx)]
      exact hPreDex.trans hMDex
    · have h4 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.status).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 4 := by
        rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.status.toNat = 4 := rfl; omega), hPD]; rfl
      rw [hLt360 MktOff.status.toNat 1 (by decide) _ (by rw [show UInt64.ofNat MktOff.status.toNat = MktOff.status from rfl]; unfold inSpanNat; omega), hPreSt]
      exact hMSt
    · have h6 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.maxFrontBps).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 6 := by
        rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.maxFrontBps.toNat = 6 := rfl; omega), hPD]; rfl
      have h7 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.maxFrontBps + 1).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 7 := by
        rw [u64_add_toNat_noWrap (by rw [h6]; have : (1 : UInt64).toNat = 1 := rfl; omega), h6]; rfl
      unfold SvmState.readU16
      rw [hLt360 MktOff.maxFrontBps.toNat 2 (by decide) _ (by rw [show UInt64.ofNat MktOff.maxFrontBps.toNat = MktOff.maxFrontBps from rfl]; unfold inSpanNat; omega),
          hLt360 MktOff.maxFrontBps.toNat 2 (by decide) _ (by rw [show UInt64.ofNat MktOff.maxFrontBps.toNat = MktOff.maxFrontBps from rfl]; unfold inSpanNat; rw [h7, h6]; omega)]
  by_cases hDexEq : (metas[jd]'hjd).key = df.dexKey
  · -- BRANCH A: Real DEX `df.dexKey` → swap to `safeSplCpiHandler`, apply `compiled_op21_claimReward_spec`!
    obtain ⟨_, _, hVpNat0, hVpOwn32, hVpDel72⟩ := spl_slot_info_of_chainDex df c metas signers ix hB hDex0 hjd hjv hndD hndV hDexEq hVpLink
    have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
    have hSwapCall := hSwap df.dexKey df.vaultPdaKey (hId.2.2.2.1.trans hDexEq) hVpNat0 hVpOwn32 hVpDel72
    obtain ⟨dex', mkt', rew', mint', vp', dt', tp', ix', pid', amt, hP7, _, _, hDLen', _, _, hMLen', _, _, _, hVpLink', hDTNeVpK, _, _, hTokAcc, hBody⟩ :=
      UserSecurity.compiled_op21_claimReward_spec (safeSplLaw df.dexKey df.vaultPdaKey) hSwapCall
    have hEqP7 : parseStrict7 ACC_MEM_LO PErr.aliasedAccounts sPre = .ok (dex', mkt', rew', mint', vp', dt', tp', ix', pid') sPre := by
      have hC := (ChainOpFrames.cfs_parseStrict7 (R := fun _ => False) ACC_MEM_LO PErr.aliasedAccounts).1 defaultCpiHandler
        { sPre with cpiHandler := safeSplCpiHandler df.dexKey df.vaultPdaKey }
        { sPre with cpiHandler := safeSplCpiHandler df.dexKey df.vaultPdaKey } _ hP7
      rwa [with_cpi_default hRes.2.2.1] at hC
    obtain ⟨d2, m2, r2, mi2, vp2, dt2, tp2, ix2, pid2, hP7b, hDWrtM, _⟩ := op21_dex_writable_and_mkt_magic hCall
    rw [hEqP7] at hP7b; cases hP7b
    obtain ⟨n', h0', hRD', hRM', _, _, hRV', hRDT', hRT'⟩ := UserSecurity.parseStrict7_reach hEqP7
    have ⟨ndD', ndM', _, _, ndV', ndDT', ndT'⟩ :
        sPre.mem dex' = ABI.nonDupMarker ∧ sPre.mem mkt' = ABI.nonDupMarker ∧ sPre.mem rew' = ABI.nonDupMarker ∧
        sPre.mem mint' = ABI.nonDupMarker ∧ sPre.mem vp' = ABI.nonDupMarker ∧ sPre.mem dt' = ABI.nonDupMarker ∧
        sPre.mem tp' = ABI.nonDupMarker := by
      unfold parseStrict7 at hEqP7
      obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, sa, _, ka⟩ := bind_ok_elim hEqP7
      obtain ⟨_, sb, hb, kb⟩ := bind_ok_elim ka; rw [AccountView.requireNonDup_ok_iff] at hb; rcases hb with ⟨d0, rfl⟩
      obtain ⟨_, sc, hc, kc⟩ := bind_ok_elim kb; rw [AccountView.requireNonDup_ok_iff] at hc; rcases hc with ⟨d1, rfl⟩
      obtain ⟨_, sd, hd, kd⟩ := bind_ok_elim kc; rw [AccountView.requireNonDup_ok_iff] at hd; rcases hd with ⟨d2, rfl⟩
      obtain ⟨_, se, he, ke⟩ := bind_ok_elim kd; rw [AccountView.requireNonDup_ok_iff] at he; rcases he with ⟨d3, rfl⟩
      obtain ⟨_, sf, hf, kf⟩ := bind_ok_elim ke; rw [AccountView.requireNonDup_ok_iff] at hf; rcases hf with ⟨d4, rfl⟩
      obtain ⟨_, sg, hg, kg⟩ := bind_ok_elim kf; rw [AccountView.requireNonDup_ok_iff] at hg; rcases hg with ⟨d5, rfl⟩
      obtain ⟨_, sh, hh, kh⟩ := bind_ok_elim kg; rw [AccountView.requireNonDup_ok_iff] at hh; rcases hh with ⟨d6, rfl⟩
      cases kh; exact ⟨d0, d1, d2, d3, d4, d5, d6⟩
    obtain ⟨jd', hjd', hDEq', _, hndDFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRD'
    obtain ⟨jm', hjm', hMEq', _, hndMFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRM'
    obtain ⟨jv', hjv', hVEq', _, hndVFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRV'
    obtain ⟨jdt', hjdt', hDTEq', _, hndDTFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRDT'
    obtain ⟨jt', hjt', hTEq', _, hndTFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRT'
    have hndD' := hndDFn' ndD'; have hndM' := hndMFn' ndM'; have hndV' := hndVFn' ndV'; have hndDT' := hndDTFn' ndDT'; have hndT' := hndTFn' ndT'
    subst hDEq'; subst hMEq'; subst hVEq'; subst hDTEq'; subst hTEq'
    rw [readU64_with_cpi] at hDLen' hMLen'
    simp only [user_readPubkey_with_cpi] at hVpLink' hDTNeVpK
    have hDSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd' hndD' hDLen'
    have hMSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm' hndM' hMLen'
    have hEq0 := h0.symm.trans h0'; injection hEq0 with hTup
    have hDexPtrEq : accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd' = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd :=
      (congrArg (fun t => t.2.1) hTup).symm
    have hDexEq' : (metas[jd']'hjd').key = df.dexKey := by
      have hId' := slotInfo c metas signers ix df.percProgId hB hjd' hndD'
      rw [← hId'.2.2.2.1, hDexPtrEq, hId.2.2.2.1]; exact hDexEq
    have hVpL := readPubkey_eq_of_user hVpLink'
    obtain ⟨hVpKey', hVSz', _, _, _⟩ := spl_slot_info_of_chainDex df c metas signers ix hB hDex0 hjd' hjv' hndD' hndV' hDexEq' hVpL
    have hDNeM : jd' ≠ jm' := fun h => by subst h; rw [hDSz'] at hMSz'; exact absurd hMSz' (by decide)
    have hDNeV : jd' ≠ jv' := fun h => by subst h; rw [hDSz'] at hVSz'; exact absurd hVSz' (by decide)
    have hMNeV' : jm' ≠ jv' := fun h => by subst h; rw [hMSz'] at hVSz'; exact absurd hVSz' (by decide)
    have hDTNeV : jdt' ≠ jv' := fun h => by subst h; exact hDTNeVpK hVpLink'
    have hVBD := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjd' hndD' (sz := DexOff.size) (by rw [hDSz']; decide)
    have hVBM := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjm' hndM' (sz := MktOff.size) (by rw [hMSz']; decide)
    have hVBT0 := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjt' hndT' (sz := 0) (Nat.zero_le _)
    have hVBV0 := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjv' hndV' (sz := 0) (Nat.zero_le _)
    have hVBDT0 := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjdt' hndDT' (sz := 0) (Nat.zero_le _)
    have ⟨_, ⟨_, hDTSZ⟩⟩ := hTokAcc hVBD hVBM hVBT0 hVBV0 hVBDT0
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjt' hjd' hndT' hndD' (Nat.le_of_eq hDSz'.symm))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjt' hjm' hndT' hndM' (Nat.le_of_eq hMSz'.symm))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjv' hjd' hndV' hndD' (Nat.le_of_eq hDSz'.symm))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjv' hjm' hndV' hndM' (Nat.le_of_eq hMSz'.symm))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjdt' hjd' hndDT' hndD' (Nat.le_of_eq hDSz'.symm))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjdt' hjm' hndDT' hndM' (Nat.le_of_eq hMSz'.symm))
    rw [readU64_with_cpi] at hDTSZ
    have hDTSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjdt' hndDT' hDTSZ
    have hDNeDT : jd' ≠ jdt' := fun h => by subst h; rw [hDSz'] at hDTSz'; exact absurd hDTSz' (by decide)
    have hMNeDT' : jm' ≠ jdt' := fun h => by subst h; rw [hMSz'] at hDTSz'; exact absurd hDTSz' (by decide)
    have hVBV := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjv' hndV' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hVSz']; decide)
    have hVBDT := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjdt' hndDT' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hDTSz']; decide)
    obtain ⟨hAmtSpl, hAmtVb, _, _, hSpl', hVb', _, _, hFive', _, _, _, _, hDMag', _, hDVp', _, _, _, _, _, _, _, _, hFrame'⟩ :=
      hBody hVBD hVBM hVBV hVBDT hVBT0
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjm' hDNeM hndD' hndM' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hMSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjv' hDNeV hndD' hndV' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hVSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjdt' hDNeDT hndD' hndDT' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hDTSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjm' hjv' hMNeV' hndM' hndV' (Nat.le_of_eq hMSz'.symm) (Nat.le_of_eq hVSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjm' hjdt' hMNeDT' hndM' hndDT' (Nat.le_of_eq hMSz'.symm) (Nat.le_of_eq hDTSz'.symm))
        (slot_keyDisj_any c metas signers ix df.percProgId hB hjt' hjd' hndT' hndD' (Nat.le_of_eq hDSz'.symm))
        (slot_keyDisj_any c metas signers ix df.percProgId hB hjt' hjm' hndT' hndM' (Nat.le_of_eq hMSz'.symm))
    simp only [readU64_with_cpi, readU32_with_cpi, user_readPubkey_with_cpi, splBalance_with_cpi, dexFiveSum_with_cpi] at hAmtSpl hAmtVb hSpl' hVb' hFive' hDMag' hDVp' hFrame'
    have hHdrAll : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
        (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
        (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) := fun j hj hnd => by
      have hNB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1
      have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) →
          sPost.mem x = sPre.mem x := fun x hx => by
        have hb := hNB x hx
        have hNotF : ∀ (k : Nat) (hk : k < metas.length) (hndK : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false)
            (off len : UInt64), off.toNat + len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size →
            ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + off) len x := fun k hk hndK off len hfit hin => by
          have hIk := slotInfo c metas signers ix df.percProgId hB hk hndK
          have hPDk := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) (by omega)
          have hpo := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) (b := off) (by rw [hPDk]; omega)
          unfold UserSecurity.inSpan at hin; rw [hpo, hPDk] at hin
          by_cases hjk : j = k
          · subst hjk; omega
          · have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hk hjk hnd hndK; rcases hD with d | d <;> omega
        exact hFrame' x hb.1
          (hNotF jm' hjm' hndM' MktOff.rewardAccrued 8 (by rw [hMSz']; decide))
          (hNotF jd' hjd' hndD' DexOff.totalRewards 8 (by rw [hDSz']; decide))
          (hNotF jd' hjd' hndD' DexOff.vaultBalance 8 (by rw [hDSz']; decide))
          (hNotF jv' hjv' hndV' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide))
          (hNotF jdt' hjdt' hndDT' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hDTSz']; decide))
      exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
    have hVNonAmt : ∀ x : UInt64, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv')) 165 x →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') + 64) 8 x →
        sPost.mem x = sPre.mem x := fun x hx hNot64 => by
      have hIv := slotInfo c metas signers ix df.percProgId hB hjv' hndV'
      have hPDv := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') (by omega)
      have hNotF : ∀ (k : Nat) (hk : k < metas.length) (hndK : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false),
          jv' ≠ k → ∀ (off len : UInt64), off.toNat + len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size →
          ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + off) len x := fun k hk hndK hne off len hfit hin => by
        have hIk := slotInfo c metas signers ix df.percProgId hB hk hndK
        have hPDk := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) (by omega)
        have hpo := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) (b := off) (by rw [hPDk]; omega)
        have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hjv' hk hne hndV' hndK
        unfold inSpanNat at hx; rw [hPDv] at hx; unfold UserSecurity.inSpan at hin; rw [hpo, hPDk] at hin; rw [hVSz'] at hD
        rcases hD with d | d <;> omega
      have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
      exact hFrame' x (by unfold inSpanNat at hx; rw [hPDv] at hx; omega)
        (hNotF jm' hjm' hndM' hMNeV'.symm MktOff.rewardAccrued 8 (by rw [hMSz']; decide))
        (hNotF jd' hjd' hndD' hDNeV.symm DexOff.totalRewards 8 (by rw [hDSz']; decide))
        (hNotF jd' hjd' hndD' hDNeV.symm DexOff.vaultBalance 8 (by rw [hDSz']; decide))
        hNot64
        (hNotF jdt' hjdt' hndDT' hDTNeV.symm UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hDTSz']; decide))
    have hWrtD : metaIsWritable metas df.dexKey := by
      rw [← hDexEq']; exact metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB hjd' hndD' hDWrtM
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
            hRdD DexOff.totalRewards (by decide), hRdD DexOff.vaultBalance (by decide)]
        exact hFive0
      have hBackPre : (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd') + DexOff.vaultBalance)).toNat ≤
          UserSecurity.splBalance sPre (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') := by
        rw [hRdD DexOff.vaultBalance (by decide)]
        have hSplPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjv' hndV' 64 (by rw [hOrV, hVInit.2.1]; decide)
        rw [hOrV, show UInt64.ofNat 64 = (64 : UInt64) from rfl] at hSplPre
        unfold UserSecurity.splBalance UserSecurity.SPL_TOKEN_AMOUNT_OFF; rw [hSplPre]; exact hBack0
      dsimp only [sPre] at hFivePre hBackPre
      exact ⟨by rw [hFive', hVb', hFivePre], by rw [hVb', hSpl']; omega⟩
    have hDexPost := commitTx_dex_vault_pair_conserved df c metas signers ix sPost hB hDex0 hjd' hjv' hndD' hndV' hDexEq' hVpKey'
      hWrtD (Or.inr (by rw [hVb']; omega)) (hHdrAll jd' hjd' hndD') (hHdrAll jv' hjv' hndV') hVNonAmt hDMag' hDVp' hBalRel
    exact ⟨⟨hDexPost,
      ⟨pA', hP', hPO.trans hPOwn, by rw [hPD]; exact hPSz0, by rw [hPD]; exact hPMag,
        by rw [hPD]; exact hPDex, by rw [hPD]; exact hPOwner, by rw [hPD]; exact hPMCtx,
        fun idx hlt => by rw [hPD]; exact hPLegs idx hlt⟩,
      hMktPost,
      ⟨rA', hR', hRO.trans hROwn, by rw [hRD]; exact hRSz0, by rw [hRD]; exact hRMag,
        by rw [hRD]; exact hROwner, by rw [hRD]; exact hRMkt⟩,
      hRewOut⟩,
      by unfold chainPflCapital Chain.acctOrEmpty; rw [hP', hPAcc, hPD]; exact Nat.le_refl _,
      hNav,
      by unfold chainInsReceiptShares Chain.acctOrEmpty; rw [hR', hRAcc, hRD]⟩
  · -- BRANCH B: Foreign DEX (`dex.key ≠ df.dexKey`)
    obtain ⟨dexA, vA, hVpEq, hDAcc, hVAcc, hDOwn, hDSz0, hDMag, hDVp, hVInit, hVOwn, hVDel, hVNat, hFive, hBacked⟩ := hDex0
    have hVpNeV : (metas[jv]'hjv).key ≠ df.vaultTokKey :=
      foreign_vault_not_pda_src df tcb c metas signers ix hSign hB hInv0.1 hjd hjv hndD hndV hDexEq
        (hTcb df.percProgId df.dexKey df.vaultPdaKey vaultBump tcb)
    obtain ⟨dexA', hD', hDO, hDD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost df.dexKey dexA hB hDAcc
      fun j hj hkj hnd => by
        have hOr : c.acctOrEmpty (metas[j]'hj).key = dexA := by unfold Chain.acctOrEmpty; rw [hkj, hDAcc]
        have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
        have ⟨a1, a2, a3⟩ := hUnchOf4 j hj hnd (fun h => by subst h; exact hDexEq hkj)
          (fun h => by subst h; rw [hOr, hDSz0] at hMSz; exact absurd hMSz (by decide))
          (fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hDOwn)).symm.trans hVpOwnPre))
          (fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hDOwn)).symm.trans hDTOwnPre))
        exact ⟨a1, a2, fun x hx => a3 x (by rw [hOr]; exact hx)⟩
    have hVaultPost : ∃ vA', (commitTx c metas signers sPost).accts df.vaultTokKey = some vA' ∧
        vA'.isInitSplTokenV1 ∧ vA'.splOwner = vA.splOwner ∧ vA'.splDelegateOpt = vA.splDelegateOpt ∧
        vA'.splIsNative = vA.splIsNative ∧ vA.splAmount.toNat ≤ vA'.splAmount.toNat := by
      apply commitTx_spl_credit_preserves c metas signers ix df.percProgId sPost df.vaultTokKey vA hB hVAcc hVInit
      intro j hj hkj hnd
      have hOr : c.acctOrEmpty (metas[j]'hj).key = vA := by unfold Chain.acctOrEmpty; rw [hkj, hVAcc]
      have hNeD : j ≠ jd := fun h => by subst h; rw [hOr, hVInit.2.1] at hDSz; exact absurd hDSz (by decide)
      have hNeM : j ≠ jm := fun h => by subst h; rw [hOr, hVInit.2.1] at hMSz; exact absurd hMSz (by decide)
      have hNeV : j ≠ jv := fun h => by subst h; exact hVpNeV hkj
      by_cases hEqDT : j = jdt
      · subst hEqDT
        have hNat0 : sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 109) = 0 := by
          have h := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd 109 (by rw [hOr, hVInit.2.1]; decide)
          rw [hOr, show UInt64.ofNat 109 = (109 : UInt64) from rfl] at h; exact h.trans hVNat
        have hDTNeD : accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd := fun h => by
          have h1 := (slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.1
          have h2 := (slotInfo c metas signers ix df.percProgId hB hjd hndD).2.2.2.1
          rw [h, h2] at h1; exact txAccSpecs_nonDup_key_ne c metas signers hj hjd hNeD hnd hndD h1.symm
        have hDTNeM : accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm := fun h => by
          have h1 := (slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.1
          have h2 := (slotInfo c metas signers ix df.percProgId hB hjm hndM).2.2.2.1
          rw [h, h2] at h1; exact txAccSpecs_nonDup_key_ne c metas signers hj hjm hNeM hnd hndM h1.symm
        exact hDTCredit hNat0 hDTNeD hDTNeM
      · have hI := slotInfo c metas signers ix df.percProgId hB hj hnd; rw [hOr, hVInit.2.1] at hI
        have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
        have h64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 64 := by
          rw [u64_add_toNat_noWrap (by rw [hPD]; have : (64 : UInt64).toNat = 64 := rfl; omega), hPD]; rfl
        have hAll253 : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 253 x → sPost.mem x = sPre.mem x := fun x hx => by
          unfold inSpanNat at hx
          exact hGenFrame x (by omega)
            (by have h := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD x (by omega) (by rw [hOr, hVInit.2.1]; omega)).1; rw [hDSz] at h; exact h)
            (fun hin => by unfold inSpanNat at hin; rw [hMRewAcc, hPDm] at hin; have : MktOff.rewardAccrued.toNat = 360 := rfl; have : MktOff.size.toNat = 416 := rfl; have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hjm hNeM hnd hndM; rw [hMSz, hOr, hVInit.2.1] at hD; rcases hD with d | d <;> omega)
            (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv hNeV hnd hndV x (by omega) (by rw [hOr, hVInit.2.1]; omega)).2.2.1
            (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjdt hEqDT hnd hndDT x (by omega) (by rw [hOr, hVInit.2.1]; omega)).2.2.1
        refine ⟨by unfold UserSecurity.splBalance UserSecurity.SPL_TOKEN_AMOUNT_OFF; rw [readU64_eq_of_memEqRange (s1 := sPost) (s2 := sPre) (by rw [h64]; omega) fun x hx => hAll253 x (by unfold inSpan at hx; unfold inSpanNat; rw [h64] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)]; exact Nat.le_refl _, fun x hx _ => hAll253 x hx⟩
    obtain ⟨vA', hV', hVInit', hVOwn', hVDel', hVNat', hVAmtLe⟩ := hVaultPost
    exact ⟨⟨⟨dexA', vA', hVpEq, hD', hV', hDO.trans hDOwn, by rw [hDD]; exact hDSz0, by rw [hDD]; exact hDMag,
        by rw [hDD]; exact hDVp, hVInit', hVOwn'.trans hVOwn, hVDel'.trans hVDel, hVNat'.trans hVNat,
        by rw [hDD]; exact hFive, by rw [hDD]; exact Nat.le_trans hBacked hVAmtLe⟩,
      ⟨pA', hP', hPO.trans hPOwn, by rw [hPD]; exact hPSz0, by rw [hPD]; exact hPMag,
        by rw [hPD]; exact hPDex, by rw [hPD]; exact hPOwner, by rw [hPD]; exact hPMCtx,
        fun idx hlt => by rw [hPD]; exact hPLegs idx hlt⟩,
      hMktPost,
      ⟨rA', hR', hRO.trans hROwn, by rw [hRD]; exact hRSz0, by rw [hRD]; exact hRMag,
        by rw [hRD]; exact hROwner, by rw [hRD]; exact hRMkt⟩,
      hRewOut⟩,
      by unfold chainPflCapital Chain.acctOrEmpty; rw [hP', hPAcc, hPD]; exact Nat.le_refl _,
      hNav,
      by unfold chainInsReceiptShares Chain.acctOrEmpty; rw [hR', hRAcc, hRD]⟩

end Percolator.Verify.ChainTargetSpl

