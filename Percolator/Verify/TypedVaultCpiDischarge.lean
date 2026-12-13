import Percolator.Verify.TypedCoreCpiDischarge
import Percolator.Core.Dispatch
import Percolator.Verify.TypedInsWithdrawPayment
import Percolator.Verify.TypedVaultWithdrawFinal
import Percolator.Verify.TypedVaultSpecs
import Percolator.Verify.TypedChainComposition
import LeanSVM.Verify.CpiCommitted
import LeanSVM.Verify.CpiStaging
import LeanSVM.Verify.SplTransport
import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.ConstructiveAuto


/-!
Part 2 of #101: compiled Core collateral withdrawal, committed payment,
and composition with the flat vault withdrawal proof.
-/
namespace Percolator.Verify.TypedVaultCpiDischarge
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe
  getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiCommitted LeanSVM.Verify.SplTransport
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.TxForward
open Percolator Percolator.Core Percolator.Core.VaultOps Percolator.InsuranceModule
open Percolator.Verify.TypedInsCpiForward Percolator.Verify.TypedInsWithdrawExists
open Percolator.Verify.TypedInsWithdrawPayment
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawCpi
open Percolator.Verify.TypedVaultWithdrawFinal

open Percolator.Verify.TypedCoreCpiDischarge
open Percolator.PercolatorVault

/-- Caller memory facts for op 7. Here `mkt` is the vault portfolio and `pool` its PDA authority. -/
structure CoreVaultCpiPremises (s : SvmState)
    (percProg dex mkt pool destTok mint vault tokProg : AccountView) (amount : UInt64) : Prop where
  txAlloc : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC
  mems : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], inAccMem a 88
  nodup : ([dex, mkt, pool, destTok, mint, vault, tokProg].map (accKey s)).Nodup
  lens : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
    a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
    s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN
  slotsDisj : ([dex, mkt, pool, destTok, mint, vault, tokProg]).Pairwise fun a b =>
    a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
    b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat
  dexOwn : accOwner s dex = accKey s percProg
  dexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size
  dexMagic : s.readU32 (AccountView.dataPtr dex + DexOff.magic) = MAGIC_DEX
  dexMint : accKey s mint = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint)
  dexVault : accKey s vault = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda)
  mktOwn : accOwner s mkt = accKey s percProg
  mktLen : s.readU64 (mkt + ABI.accDataLenOffset) = PflOff.size
  mktMagic : s.readU32 (AccountView.dataPtr mkt + PflOff.magic) = MAGIC_PORTFOLIO
  mktDex : accKey s dex = readPubkey s (AccountView.dataPtr mkt + PflOff.dex)
  authEq : accKey s pool = readPubkey s (AccountView.dataPtr mkt + PflOff.owner)
  amtPos : amount > 0
  capGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr mkt + PflOff.capital)).toNat
  totGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat
  flat : ∀ j : Fin 8, s.mem (AccountView.dataPtr mkt + 144 + UInt64.ofNat j.val * 104) = 0
  imZero : s.readU64 (AccountView.dataPtr mkt + PflOff.totalIm) = 0
  lockedZero : s.readU64 (AccountView.dataPtr mkt + PflOff.totalLockedMm) = 0
  vBalGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat
  tokId : accKey s tokProg = splTokenProgId
  vaultSz : s.readU64 (vault + ABI.accDataLenOffset) = 165
  mintSz : s.readU64 (mint + ABI.accDataLenOffset) = 82
  destSz : s.readU64 (destTok + ABI.accDataLenOffset) = 165
  vaultOwn : accOwner s vault = splTokenProgId
  mintOwn : accOwner s mint = splTokenProgId
  destOwn : accOwner s destTok = splTokenProgId
  mintInit : s.mem (AccountView.dataPtr mint + 45) = 1
  mintDec : s.mem (AccountView.dataPtr mint + 44) = s.mem (AccountView.dataPtr dex + DexOff.decimals)
  vaultInit : s.mem (AccountView.dataPtr vault + 108) = 1
  destInit : s.mem (AccountView.dataPtr destTok + 108) = 1
  vaultMint : readPubkey s (AccountView.dataPtr vault) = accKey s mint
  destMint : readPubkey s (AccountView.dataPtr destTok) = accKey s mint
  vaultNN : s.readU32 (AccountView.dataPtr vault + 109) = 0
  destNN : s.readU32 (AccountView.dataPtr destTok + 109) = 0
  vaultAuth : readPubkey s (AccountView.dataPtr vault + 32) = accKey s vault
  noDel : s.readU32 (AccountView.dataPtr vault + 72) ≠ 1 ∨
    readPubkey s (AccountView.dataPtr vault + 76) ≠ accKey s vault
  debit : amount.toNat ≤ (splBalance s vault).toNat
  credit : (splBalance s destTok).toNat + amount.toNat < 2 ^ 64
  pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey s dex) (s.mem (AccountView.dataPtr dex + DexOff.vaultBump)))
    (pubkeyToBytes (accKey s percProg)) = pubkeyToBytes (accKey s vault)
  offCurve : ConcreteIsOffCurvePda (accKey s vault)


private theorem cpi7_vault_spl_token_data {s u : SvmState}
    {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {amount : UInt64} {cs : SvmState}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (P : CoreVaultCpiPremises s percProg dex mkt pool destTok mint vault tokProg amount)
    (wire : CpiInvokeSpec s u call percProg ix
      [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, mkt, pool, destTok, mint, vault, tokProg])
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hM : marshalCpiCalleeState (accKey s percProg) u.mem (call.inv u) = some cs) :
    let specs := cpiCalleeAccSpecs u.mem (call.inv u)
    let c0 := accPtr ACC_MEM_LO specs 0
    let c3 := accPtr ACC_MEM_LO specs 3
    let c4 := accPtr ACC_MEM_LO specs 4
    let c5 := accPtr ACC_MEM_LO specs 5
    cs.mem (AccountView.dataPtr c4 + 45) = 1 ∧
    cs.mem (AccountView.dataPtr c4 + 44) = cs.mem (AccountView.dataPtr c0 + DexOff.decimals) ∧
    cs.mem (AccountView.dataPtr c5 + 108) = 1 ∧
    cs.mem (AccountView.dataPtr c3 + 108) = 1 ∧
    readPubkey cs (AccountView.dataPtr c5) = accKey cs c4 ∧
    readPubkey cs (AccountView.dataPtr c3) = accKey cs c4 ∧
    cs.readU32 (AccountView.dataPtr c5 + 109) = 0 ∧
    cs.readU32 (AccountView.dataPtr c3 + 109) = 0 ∧
    readPubkey cs (AccountView.dataPtr c5 + 32) = accKey cs c5 ∧
    (cs.readU32 (AccountView.dataPtr c5 + 72) ≠ 1 ∨
      readPubkey cs (AccountView.dataPtr c5 + 76) ≠ accKey cs c5) ∧
    amount.toNat ≤ (cs.readU64 (AccountView.dataPtr c5 + SPL_TOKEN_AMOUNT_OFF)).toNat ∧
    (cs.readU64 (AccountView.dataPtr c3 + SPL_TOKEN_AMOUNT_OFF)).toNat + amount.toNat < 2 ^ 64 := by
  intro specs c0 c3 c4 c5
  have hWins : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], AccWindow a := fun a ha =>
    AccWindow.of_inAccMem88 (P.mems a ha)
  obtain ⟨_, _, _, _, hInfos⟩ := cpi7_resolve_positional wire hHi hWins P.nodup
  have hIAll : (call.inv u).infos[0]? = some (expectedCpiInfo s call.infosPtr dex) ∧
      (call.inv u).infos[1]? = some (expectedCpiInfo s (call.infosPtr + 56) mkt) ∧
      (call.inv u).infos[2]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56) pool) ∧
      (call.inv u).infos[3]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56) destTok) ∧
      (call.inv u).infos[4]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56 + 56) mint) ∧
      (call.inv u).infos[5]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56 + 56 + 56) vault) ∧
      (call.inv u).infos[6]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56 + 56 + 56 + 56) tokProg) := by
    rw [hInfos]
    exact expectedInfos_get
  obtain ⟨_, hKeys, _, _, _, _, _, _, _, _, _, _⟩ := cpi7_valid_slot_meta wire hHi hWins P.nodup hPriv hM
  have hDsz : DexOff.size.toNat = 136 := rfl
  have hDM : dex.dataPtr.toNat + 136 ≤ 2 ^ 64 := by
    have := (P.lens dex (by simp)).1
    have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    rw [P.dexLen] at this
    omega
  have hMV : vault.dataPtr.toNat + 165 ≤ 2 ^ 64 := by
    have := (P.lens vault (by simp)).1
    have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    rw [P.vaultSz] at this
    omega
  have hMMt : mint.dataPtr.toNat + 82 ≤ 2 ^ 64 := by
    have := (P.lens mint (by simp)).1
    have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    rw [P.mintSz] at this
    omega
  have hMD : destTok.dataPtr.toNat + 165 ≤ 2 ^ 64 := by
    have := (P.lens destTok (by simp)).1
    have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    rw [P.destSz] at this
    omega
  have hDexDec1 : DexOff.decimals.toNat + 1 ≤ 136 := by decide
  have hSplAmt : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ 165 := by decide
  have h45 : (45 : UInt64).toNat = 45 := rfl
  have h44 : (44 : UInt64).toNat = 44 := rfl
  have h108 : (108 : UInt64).toNat = 108 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl
  have h76 : (76 : UInt64).toNat = 76 := rfl
  have h109 : (109 : UInt64).toNat = 109 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h0 : (0 : UInt64).toNat = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (cpi7_data_byte wire hHi P.mems P.nodup hM 4 (by decide) rfl hIAll.2.2.2.2.1
      (by
          rw [P.mintSz]
          decide) (by omega)).trans P.mintInit
  · exact (cpi7_data_byte wire hHi P.mems P.nodup hM 4 (by decide) rfl hIAll.2.2.2.2.1
      (by
          rw [P.mintSz]
          decide) (by omega)).trans (P.mintDec.trans
      (cpi7_data_byte wire hHi P.mems P.nodup hM 0 (by decide) rfl hIAll.1
        (by
            rw [P.dexLen]
            decide) (by omega)).symm)
  · exact (cpi7_data_byte wire hHi P.mems P.nodup hM 5 (by decide) rfl hIAll.2.2.2.2.2.1
      (by
          rw [P.vaultSz]
          decide) (by omega)).trans P.vaultInit
  · exact (cpi7_data_byte wire hHi P.mems P.nodup hM 3 (by decide) rfl hIAll.2.2.2.1
      (by
          rw [P.destSz]
          decide) (by omega)).trans P.destInit
  · have hVM := cpi7_readPubkey_data wire hHi P.mems P.nodup hM 5 (by decide) rfl hIAll.2.2.2.2.2.1
      (off := 0) (by
          rw [P.vaultSz]
          decide) (by omega)
    rw [UInt64.add_zero, UInt64.add_zero] at hVM
    exact hVM.trans (P.vaultMint.trans hKeys.2.2.2.2.1.symm)
  · have hDMt := cpi7_readPubkey_data wire hHi P.mems P.nodup hM 3 (by decide) rfl hIAll.2.2.2.1
      (off := 0) (by
          rw [P.destSz]
          decide) (by omega)
    rw [UInt64.add_zero, UInt64.add_zero] at hDMt
    exact hDMt.trans (P.destMint.trans hKeys.2.2.2.2.1.symm)
  · exact (cpi7_readU32_data wire hHi P.mems P.nodup hM 5 (by decide) rfl hIAll.2.2.2.2.2.1
      (by
          rw [P.vaultSz]
          decide) (by omega)).trans P.vaultNN
  · exact (cpi7_readU32_data wire hHi P.mems P.nodup hM 3 (by decide) rfl hIAll.2.2.2.1
      (by
          rw [P.destSz]
          decide) (by omega)).trans P.destNN
  · exact (cpi7_readPubkey_data wire hHi P.mems P.nodup hM 5 (by decide) rfl hIAll.2.2.2.2.2.1
      (by
          rw [P.vaultSz]
          decide) (by omega)).trans (P.vaultAuth.trans hKeys.2.2.2.2.2.1.symm)
  · rw [cpi7_readU32_data wire hHi P.mems P.nodup hM 5 (by decide) rfl hIAll.2.2.2.2.2.1
      (by
          rw [P.vaultSz]
          decide) (by omega),
      cpi7_readPubkey_data wire hHi P.mems P.nodup hM 5 (by decide) rfl hIAll.2.2.2.2.2.1
      (by
          rw [P.vaultSz]
          decide) (by omega), hKeys.2.2.2.2.2.1]
    exact P.noDel
  · change amount.toNat ≤ (cs.readU64 (AccountView.dataPtr c5 + SPL_TOKEN_AMOUNT_OFF)).toNat
    rw [cpi7_readU64_data wire hHi P.mems P.nodup hM 5 (by decide) rfl hIAll.2.2.2.2.2.1
      (by
          rw [P.vaultSz]
          decide) (by omega)]
    exact P.debit
  · change (cs.readU64 (AccountView.dataPtr c3 + SPL_TOKEN_AMOUNT_OFF)).toNat + amount.toNat < 2 ^ 64
    rw [cpi7_readU64_data wire hHi P.mems P.nodup hM 3 (by decide) rfl hIAll.2.2.2.1
      (by
          rw [P.destSz]
          decide) (by omega)]
    exact P.credit

private theorem cpi7_vault_spl_facts {s u : SvmState}
    {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {amount : UInt64} {cs : SvmState}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (P : CoreVaultCpiPremises s percProg dex mkt pool destTok mint vault tokProg amount)
    (hInvTx : (call.inv u).txDataAllocated = s.txDataAllocated)
    (wire : CpiInvokeSpec s u call percProg ix
      [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, mkt, pool, destTok, mint, vault, tokProg])
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hM : marshalCpiCalleeState (accKey s percProg) u.mem (call.inv u) = some cs) :
    let specs := cpiCalleeAccSpecs u.mem (call.inv u)
    CoreSplFacts cs (accPtr ACC_MEM_LO specs 0) (accPtr ACC_MEM_LO specs 6)
      (accPtr ACC_MEM_LO specs 5) (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 3) amount := by
  intro specs
  have hWins : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], AccWindow a := fun a ha =>
    AccWindow.of_inAccMem88 (P.mems a ha)
  obtain ⟨hSLen, hIAll, hSlotSpan, hSlotStr, hDisjSlot, hStr88⟩ :=
    cpi7_slot_str_disj hHi hWins P.nodup hM wire
  obtain ⟨hND, hKeys, hOwns, hLens, _, _, _, _, _, hCW3, hCW5, hSlotCaller⟩ :=
    cpi7_valid_slot_meta wire hHi hWins P.nodup hPriv hM
  have hFields := marshalCpiCalleeState_fields hM
  let c0 := accPtr ACC_MEM_LO specs 0
  let c3 := accPtr ACC_MEM_LO specs 3
  let c4 := accPtr ACC_MEM_LO specs 4
  let c5 := accPtr ACC_MEM_LO specs 5
  let c6 := accPtr ACC_MEM_LO specs 6
  have hZero88 : ∀ (k : Nat) (hk : k < 7), (88 + (0 : UInt64).toNat) ≤ (specs[k]'(by
      rw [hSLen]
      exact hk)).stride.toNat :=
    fun k hk => hStr88 k hk
  have hS0 : 88 + DexOff.size.toNat ≤ (specs[0]'(by
      rw [hSLen]
      decide)).stride.toNat :=
    hSlotStr 0 (by decide) dex DexOff.size rfl P.dexLen
  have hS3 : 88 + (165 : UInt64).toNat ≤ (specs[3]'(by
      rw [hSLen]
      decide)).stride.toNat :=
    hSlotStr 3 (by decide) destTok 165 rfl P.destSz
  have hS4 : 88 + (82 : UInt64).toNat ≤ (specs[4]'(by
      rw [hSLen]
      decide)).stride.toNat :=
    hSlotStr 4 (by decide) mint 82 rfl P.mintSz
  have hS5 : 88 + (165 : UInt64).toNat ≤ (specs[5]'(by
      rw [hSLen]
      decide)).stride.toNat :=
    hSlotStr 5 (by decide) vault 165 rfl P.vaultSz
  have hSp0 : inAccMem c0 224 := hSlotSpan 0 (by decide) DexOff.size hS0
  have hSp3 : inAccMem c3 253 := hSlotSpan 3 (by decide) 165 hS3
  have hSp4 : inAccMem c4 170 := hSlotSpan 4 (by decide) 82 hS4
  have hSp5 : inAccMem c5 253 := hSlotSpan 5 (by decide) 165 hS5
  have hSp6 : inAccMem c6 88 := hSlotSpan 6 (by decide) 0 (hZero88 6 (by decide))
  have hDjBal : spansDisjoint (AccountView.dataPtr c5 + 64) 8 (AccountView.dataPtr c3 + 64) 8 := by
    have hV2 := hSp5.2
    have hD2 := hSp3.2
    have hVD := dataPtr_toNat_of_lt (a := c5) (by omega)
    have hDD := dataPtr_toNat_of_lt (a := c3) (by omega)
    have h64 : (64 : UInt64).toNat = 64 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hV64 : (AccountView.dataPtr c5 + 64).toNat = c5.toNat + 152 := by
      rw [u64_add_toNat_noWrap (by
          rw [hVD, h64]
          omega), hVD, h64]
    have hD64 : (AccountView.dataPtr c3 + 64).toNat = c3.toNat + 152 := by
      rw [u64_add_toNat_noWrap (by
          rw [hDD, h64]
          omega), hDD, h64]
    have hDj53 := hDisjSlot (by decide : 5 < 7) (by decide : 3 < 7) (by decide) hS5 hS3
    unfold spansDisjoint at hDj53 ⊢
    have h88_165 : (88 + (165 : UInt64)).toNat = 253 := rfl
    rw [h88_165] at hDj53
    rw [hV64, hD64, h8]
    dsimp only [c5, c3, specs] at hV64 hD64 hVD hDD hDj53
    dsimp only [c5, c3, specs]
    rcases hDj53 with hl | hr
    · left
      omega
    · right
      omega
  have hNodupS := P.nodup
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNodupS
  have hDsz : DexOff.size.toNat = 136 := rfl
  have hDM : dex.dataPtr.toNat + 136 ≤ 2 ^ 64 := by
    have := (P.lens dex (by simp)).1
    have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    rw [P.dexLen] at this
    omega
  have hDexQm32 : DexOff.quoteMint.toNat + 32 ≤ 136 := by decide
  have hDexVp32 : DexOff.vaultPda.toNat + 32 ≤ 136 := by decide
  have hDexDec1 : DexOff.decimals.toNat + 1 ≤ 136 := by decide
  have hDexVb1 : DexOff.vaultBump.toNat + 1 ≤ 136 := by decide
  have hSplAmt : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ 165 := by decide
  have hMV : vault.dataPtr.toNat + 165 ≤ 2 ^ 64 := by
    have := (P.lens vault (by simp)).1
    have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    rw [P.vaultSz] at this
    omega
  have hMMt : mint.dataPtr.toNat + 82 ≤ 2 ^ 64 := by
    have := (P.lens mint (by simp)).1
    have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    rw [P.mintSz] at this
    omega
  have hMD : destTok.dataPtr.toNat + 165 ≤ 2 ^ 64 := by
    have := (P.lens destTok (by simp)).1
    have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    rw [P.destSz] at this
    omega
  have hTkData := cpi7_vault_spl_token_data hHi P wire hPriv hM
  exact
    { handler := hFields.2.2.2.2.2
      budget := by
        rw [hFields.2.2.2.2.1, hInvTx]
        exact P.txAlloc
      directMode := by
        have : cs.linkedCalleeProgs = [] := by
          unfold marshalCpiCalleeState marshalCpiCalleeStateWith at hM
          split at hM
          · cases hM
            rfl
          · cases hM
        rw [this]
        decide
      callerLen := by
          rw [hFields.2.2.2.1]
          simp [pubkeyToBytes, u64ToLeBytes]
      dexSpan := hSp0, tokSpan := hSp6, vaultSpan := hSp5, mintSpan := hSp4, destSpan := hSp3
      disjDV := hDisjSlot (by decide) (by decide) (by decide) hS0 hS5
      disjDM := hDisjSlot (by decide) (by decide) (by decide) hS0 hS4
      disjDD := hDisjSlot (by decide) (by decide) (by decide) hS0 hS3
      disjDT := hDisjSlot (by decide) (by decide) (by decide) hS0 (hZero88 6 (by decide))
      disjVD := hDisjSlot (by decide) (by decide) (by decide) hS5 hS3
      disjVM := hDisjSlot (by decide) (by decide) (by decide) hS5 hS4
      disjDMt := hDisjSlot (by decide) (by decide) (by decide) hS3 hS4
      disjBal := hDjBal
      tokNonDup := (hND 6).1
      mintNonDup := (hND 4).1
      vaultNonDup := (hND 5).1
      tokKey := hKeys.2.2.2.2.2.2.trans P.tokId
      dexMint := (hKeys.2.2.2.2.1.trans P.dexMint).trans
        (cpi7_readPubkey_data wire hHi P.mems P.nodup hM 0 (by decide) rfl hIAll.1
          (by
              rw [P.dexLen]
              decide) (by omega)).symm
      dexVault := (hKeys.2.2.2.2.2.1.trans P.dexVault).trans
        (cpi7_readPubkey_data wire hHi P.mems P.nodup hM 0 (by decide) rfl hIAll.1
          (by
              rw [P.dexLen]
              decide) (by omega)).symm
      destNeVault := fun he => by
        rw [hKeys.2.2.2.1, hKeys.2.2.2.2.2.1] at he
        exact hNodupS.2.2.2.1.2.1 he
      mintNeDest := fun he => by
        rw [hKeys.2.2.2.2.1, hKeys.2.2.2.1] at he
        exact hNodupS.2.2.2.1.1 he.symm
      vaultNeMint := fun he => by
        rw [hKeys.2.2.2.2.2.1, hKeys.2.2.2.2.1] at he
        exact hNodupS.2.2.2.2.1.1 he.symm
      vaultOwn := hOwns.2.2.2.2.trans P.vaultOwn
      mintOwn := hOwns.2.2.2.1.trans P.mintOwn
      destOwn := hOwns.2.2.1.trans P.destOwn
      vaultSz := hLens.2.2.2.2.trans P.vaultSz
      mintSz := hLens.2.2.2.1.trans P.mintSz
      destSz := hLens.2.2.1.trans P.destSz
      vaultWritable := hCW5
      destWritable := hCW3
      mintInit := hTkData.1
      mintDec := hTkData.2.1
      vaultInit := hTkData.2.2.1
      destInit := hTkData.2.2.2.1
      vaultMint := hTkData.2.2.2.2.1
      destMint := hTkData.2.2.2.2.2.1
      vaultNN := hTkData.2.2.2.2.2.2.1
      destNN := hTkData.2.2.2.2.2.2.2.1
      vaultAuth := hTkData.2.2.2.2.2.2.2.2.1
      noDel := hTkData.2.2.2.2.2.2.2.2.2.1
      debit := hTkData.2.2.2.2.2.2.2.2.2.2.1
      credit := hTkData.2.2.2.2.2.2.2.2.2.2.2
      slots := fun a ha => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · exact hSlotCaller ⟨5, by decide⟩
        · exact hSlotCaller ⟨4, by decide⟩
        · exact hSlotCaller ⟨3, by decide⟩
      pda := by
        rw [hFields.2.2.2.1, hKeys.1, hKeys.2.2.2.2.2.1,
          cpi7_data_byte wire hHi P.mems P.nodup hM 0 (by decide) rfl hIAll.1
            (by
                rw [P.dexLen]
                decide) (by omega)]
        exact P.pda
      offCurve := by
        rw [hKeys.2.2.2.2.2.1]
        exact P.offCurve }

private theorem cpi7_vault_hdr_keep {calleeId : Pubkey} {u : SvmState} {inv : CpiInvocation}
    {cs cs' : SvmState} {mCashOff dTotOff : UInt64}
    (hM : marshalCpiCalleeState calleeId u.mem inv = some cs)
    (hSLen : (cpiCalleeAccSpecs u.mem inv).length = 7)
    (hStr88 : ∀ k (hk : k < 7),
      88 ≤ ((cpiCalleeAccSpecs u.mem inv)[k]'(by
          rw [hSLen]
          exact hk)).stride.toNat)
    (hDisjSlot : ∀ {i j : Nat} (hi : i < 7) (hj : j < 7) (_hne : i ≠ j) {lenI lenJ : UInt64},
      88 + lenI.toNat ≤ ((cpiCalleeAccSpecs u.mem inv)[i]'(by
          rw [hSLen]
          exact hi)).stride.toNat →
      88 + lenJ.toNat ≤ ((cpiCalleeAccSpecs u.mem inv)[j]'(by
          rw [hSLen]
          exact hj)).stride.toNat →
      spansDisjoint (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) i) (88 + lenI)
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) j) (88 + lenJ))
    (hS0 : 88 + DexOff.size.toNat ≤ ((cpiCalleeAccSpecs u.mem inv)[0]'(by
        rw [hSLen]
        decide)).stride.toNat)
    (hS1 : 88 + PflOff.size.toNat ≤ ((cpiCalleeAccSpecs u.mem inv)[1]'(by
        rw [hSLen]
        decide)).stride.toNat)
    (hS3 : 88 + (165 : UInt64).toNat ≤ ((cpiCalleeAccSpecs u.mem inv)[3]'(by
        rw [hSLen]
        decide)).stride.toNat)
    (hS5 : 88 + (165 : UInt64).toNat ≤ ((cpiCalleeAccSpecs u.mem inv)[5]'(by
        rw [hSLen]
        decide)).stride.toNat)
    (hm1 : 88 ≤ mCashOff.toNat) (hm2 : mCashOff.toNat + 8 ≤ PflOff.size.toNat)
    (hd1 : 88 ≤ dTotOff.toNat) (hd2 : dTotOff.toNat + 8 ≤ DexOff.size.toNat)
    (hFr : MemStackOr cs cs' (fun x =>
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 1) + mCashOff) 8 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0) + dTotOff) 8 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0) + DexOff.vaultBalance) 8 x ∨
      transferBalanceWrites (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 5)
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 3) x)) :
    ∀ k, k < 7 →
      let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k
      cs'.readU64 (slot + ABI.accLamportsOffset) = cs.readU64 (slot + ABI.accLamportsOffset) ∧
      cs'.readU64 (slot + ABI.accDataLenOffset) = cs.readU64 (slot + ABI.accDataLenOffset) ∧
      (∀ m : Nat, m < 32 → cs'.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m) =
        cs.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m)) := by
  intro k hk slot
  have hv := marshalCpiCalleeState_valid_input hM
  have hNoW := hv.noWrap
  have hSlotSpan : ∀ (j : Nat) (hj : j < 7) (len : UInt64),
      88 + len.toNat ≤ ((cpiCalleeAccSpecs u.mem inv)[j]'(by
          rw [hSLen]
          exact hj)).stride.toNat →
      inAccMem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) j) (88 + len.toNat) := fun j hj len hLe => by
    have hjS : j < (cpiCalleeAccSpecs u.mem inv).length := by
        rw [hSLen]
        exact hj
    have hP : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) j).toNat =
        ACC_MEM_LO.toNat + 8 + accOffsetNat (cpiCalleeAccSpecs u.mem inv) j :=
      hv.accPtr_toNat (Nat.le_of_lt hjS)
    have hTot := accOffsetNat_add_stride_le_total hjS
    have hLim : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    exact ⟨by omega, by omega⟩
  have hkS : k < (cpiCalleeAccSpecs u.mem inv).length := by
      rw [hSLen]
      exact hk
  have hPk : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k).toNat =
      ACC_MEM_LO.toNat + 8 + accOffsetNat (cpiCalleeAccSpecs u.mem inv) k :=
    hv.accPtr_toNat (Nat.le_of_lt hkS)
  have hTk : accOffsetNat (cpiCalleeAccSpecs u.mem inv) k +
      ((cpiCalleeAccSpecs u.mem inv)[k]'hkS).stride.toNat ≤ totalAccsBytes (cpiCalleeAccSpecs u.mem inv) :=
    accOffsetNat_add_stride_le_total hkS
  have hSk := hStr88 k hk
  have hLimLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSlotNW : slot.toNat + 88 < 2 ^ 64 := by
    dsimp only [slot]
    omega
  have hSlotLo : STACK_MEM_HI.toNat ≤ slot.toNat := by
    dsimp only [slot]
    omega
  have h0Sp : inAccMem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0) 224 :=
    hSlotSpan 0 (by decide) DexOff.size hS0
  have h1Sp : inAccMem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 1) 1064 :=
    hSlotSpan 1 (by decide) PflOff.size hS1
  have h3Sp : inAccMem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 3) 253 :=
    hSlotSpan 3 (by decide) 165 hS3
  have h5Sp : inAccMem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 5) 253 :=
    hSlotSpan 5 (by decide) 165 hS5
  have hD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0) (by
      have := h0Sp.2
      omega)
  have hD1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 1) (by
      have := h1Sp.2
      omega)
  have hD3 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 3) (by
      have := h3Sp.2
      omega)
  have hD5 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 5) (by
      have := h5Sp.2
      omega)
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hVb : DexOff.vaultBalance.toNat = 88 := rfl
  have hDsz : DexOff.size.toNat = 136 := rfl
  have hMsz : PflOff.size.toNat = 976 := rfl
  have hP53 : (253 : UInt64).toNat = 253 := rfl
  have hP24 : (224 : UInt64).toNat = 224 := rfl
  have hMcNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 1) + mCashOff).toNat =
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 1).toNat + 88 + mCashOff.toNat := by
    rw [u64_add_toNat_noWrap (by
        have := h1Sp.2
        omega), hD1]
  have hDtNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0) + dTotOff).toNat =
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0).toNat + 88 + dTotOff.toNat := by
    rw [u64_add_toNat_noWrap (by
        have := h0Sp.2
        omega), hD0]
  have hVbNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0) + DexOff.vaultBalance).toNat =
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0).toNat + 176 := by
    rw [u64_add_toNat_noWrap (by
        have := h0Sp.2
        omega), hD0, hVb]
  have h5NW : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 5) + 64).toNat =
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 5).toNat + 152 := by
    rw [u64_add_toNat_noWrap (by
        have := h5Sp.2
        omega), hD5, h64]
  have h3NW : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 3) + 64).toNat =
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 3).toNat + 152 := by
    rw [u64_add_toNat_noWrap (by
        have := h3Sp.2
        omega), hD3, h64]
  have h88_0 : (88 + (0 : UInt64)).toNat = 88 := rfl
  have hDj0 : k = 0 ∨ spansDisjoint slot 88 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0) 224 := by
    by_cases h0 : k = 0
    · exact Or.inl h0
    · right
      have hd := hDisjSlot hk (by decide : 0 < 7) h0 (show 88 + (0 : UInt64).toNat ≤ _ from hStr88 k hk) hS0
      unfold spansDisjoint at hd ⊢
      rw [h88_0, show (88 + DexOff.size).toNat = 224 from by decide] at hd
      dsimp only [slot]
      rcases hd with hl | hr
      · left
        omega
      · right
        omega
  have hDj1 : k = 1 ∨ spansDisjoint slot 88 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 1) (88 + PflOff.size) := by
    by_cases h1 : k = 1
    · exact Or.inl h1
    · right
      have hd := hDisjSlot hk (by decide : 1 < 7) h1 (show 88 + (0 : UInt64).toNat ≤ _ from hStr88 k hk) hS1
      unfold spansDisjoint at hd ⊢
      rw [h88_0] at hd
      have h1064 : (88 + PflOff.size).toNat = 1064 := by decide
      rw [h1064]
      dsimp only [slot]
      rcases hd with hl | hr
      · left
        omega
      · right
        omega
  have hDj3 : k = 3 ∨ spansDisjoint slot 88 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 3) 253 := by
    by_cases h3 : k = 3
    · exact Or.inl h3
    · right
      have hd := hDisjSlot hk (by decide : 3 < 7) h3 (show 88 + (0 : UInt64).toNat ≤ _ from hStr88 k hk) hS3
      unfold spansDisjoint at hd ⊢
      rw [h88_0, show (88 + (165 : UInt64)).toNat = 253 from by decide] at hd
      dsimp only [slot]
      rcases hd with hl | hr
      · left
        omega
      · right
        omega
  have hDj5 : k = 5 ∨ spansDisjoint slot 88 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 5) 253 := by
    by_cases h5 : k = 5
    · exact Or.inl h5
    · right
      have hd := hDisjSlot hk (by decide : 5 < 7) h5 (show 88 + (0 : UInt64).toNat ≤ _ from hStr88 k hk) hS5
      unfold spansDisjoint at hd ⊢
      rw [h88_0, show (88 + (165 : UInt64)).toNat = 253 from by decide] at hd
      dsimp only [slot]
      rcases hd with hl | hr
      · left
        omega
      · right
        omega
  have hAvHdr : ∀ x : Ptr, slot.toNat ≤ x.toNat → x.toNat < slot.toNat + 88 →
      cs'.mem x = cs.mem x := fun x hx1 hx2 => by
    dsimp only [slot] at hx1 hx2
    refine hFr x fun hSR => ?_
    unfold stackOrRegion at hSR
    rcases hSR with hStk | hW
    · omega
    · rcases hW with hw | hw | hw | hw
      · unfold inSpan at hw
        rcases hDj1 with rfl | hd
        · omega
        · unfold spansDisjoint at hd
          have h1064 : (88 + PflOff.size).toNat = 1064 := by decide
          rw [h1064] at hd
          dsimp only [slot] at hd
          rcases hd with hl | hr
          · omega
          · omega
      · unfold inSpan at hw
        rcases hDj0 with rfl | hd
        · omega
        · unfold spansDisjoint at hd
          dsimp only [slot] at hd
          rcases hd with hl | hr
          · omega
          · omega
      · unfold inSpan at hw
        rcases hDj0 with rfl | hd
        · omega
        · unfold spansDisjoint at hd
          dsimp only [slot] at hd
          rcases hd with hl | hr
          · omega
          · omega
      · unfold transferBalanceWrites inSpan at hw
        rcases hw with hw | hw
        · rcases hDj5 with rfl | hd
          · omega
          · unfold spansDisjoint at hd
            dsimp only [slot] at hd
            rcases hd with hl | hr
            · omega
            · omega
        · rcases hDj3 with rfl | hd
          · omega
          · unfold spansDisjoint at hd
            dsimp only [slot] at hd
            rcases hd with hl | hr
            · omega
            · omega
  have hS72 : (slot + ABI.accLamportsOffset).toNat = slot.toNat + 72 :=
    u64_add_toNat_noWrap (by omega)
  have hS80 : (slot + ABI.accDataLenOffset).toNat = slot.toNat + 80 :=
    u64_add_toNat_noWrap (by omega)
  have hS40 : (slot + ABI.accOwnerOffset).toNat = slot.toNat + 40 :=
    u64_add_toNat_noWrap (by omega)
  refine ⟨?_, ?_, fun m hm => ?_⟩
  · refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
    unfold inSpan at hx
    exact hAvHdr x (by omega) (by omega)
  · refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
    unfold inSpan at hx
    exact hAvHdr x (by omega) (by omega)
  · have hSm : (slot + ABI.accOwnerOffset + UInt64.ofNat m).toNat = slot.toNat + 40 + m := by
      rw [u64_add_ofNat_toNat_noWrap (by omega), hS40]
    exact hAvHdr _ (by omega) (by omega)


private theorem cpi7_vault_dispatch {s u : SvmState}
    {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {amount : UInt64} {cs : SvmState}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (P : CoreVaultCpiPremises s percProg dex mkt pool destTok mint vault tokProg amount)
    (hIxLen : ix.len = 9)
    (wire : CpiInvokeSpec s u call percProg ix
      [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, mkt, pool, destTok, mint, vault, tokProg])
    (hBytes : memReadBytes u.mem (call.inv u).dataPtr 9 = [IxOp.withdrawCollateral] ++ u64ToLeBytes amount)
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hM : marshalCpiCalleeState (accKey s percProg) u.mem (call.inv u) = some cs)
    (hSpl : CoreSplFacts cs
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 6)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 5)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 4)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 3) amount) :
    ∃ cs', Core.dispatch ACC_MEM_LO cs = .ok () cs' ∧
      cs'.readU64 (AccountView.dataPtr
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1) + PflOff.capital) =
        cs.readU64 (AccountView.dataPtr
          (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1) + PflOff.capital) - amount ∧
      splBalance cs' (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 5) =
        splBalance cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 5) - amount ∧
      splBalance cs' (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 3) =
        splBalance cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 3) + amount ∧
      GateWords cs'.readU64 (AccountView.dataPtr
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1)) ∧
      (cs.cpiBaselineMem.isSome = true → cs'.cpiBaselineMem = some cs'.mem) ∧
      (∀ k, k < 7 →
        let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k
        cs'.readU64 (slot + ABI.accLamportsOffset) = cs.readU64 (slot + ABI.accLamportsOffset) ∧
        cs'.readU64 (slot + ABI.accDataLenOffset) = cs.readU64 (slot + ABI.accDataLenOffset) ∧
        (∀ m : Nat, m < 32 → cs'.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m) =
          cs.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m))) := by
  let inv := call.inv u
  let specs := cpiCalleeAccSpecs u.mem inv
  let c0 := accPtr ACC_MEM_LO specs 0
  let c1 := accPtr ACC_MEM_LO specs 1
  let c2 := accPtr ACC_MEM_LO specs 2
  let c3 := accPtr ACC_MEM_LO specs 3
  let c4 := accPtr ACC_MEM_LO specs 4
  let c5 := accPtr ACC_MEM_LO specs 5
  let c6 := accPtr ACC_MEM_LO specs 6
  have hWins : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], AccWindow a := fun a ha =>
    AccWindow.of_inAccMem88 (P.mems a ha)
  have hv := marshalCpiCalleeState_valid_input hM
  obtain ⟨hSLen, hIAll, hSlotSpan, hSlotStr, hDisjSlot, hStr88⟩ :=
    cpi7_slot_str_disj hHi hWins P.nodup hM wire
  obtain ⟨hND, hKeys, hOwns, hLens, hW0, hW1, hW3, hW5, hSg2, _, _, _⟩ :=
    cpi7_valid_slot_meta wire hHi hWins P.nodup hPriv hM
  obtain ⟨hPix, _, hUnp⟩ := valid7_parse_and_unpack hv hSLen (fun k => (hND k).2)
  have hInvLen : (call.inv u).dataLen = 9 := wire.dataLen.trans hIxLen
  rw [hInvLen] at hPix hUnp
  obtain ⟨hOp, hAmt⟩ := cpi7_ix_read wire (by rw [wire.dataLen, hIxLen]) hBytes hM
  have hFields := marshalCpiCalleeState_fields hM
  have hDM : dex.dataPtr.toNat + 136 ≤ 2 ^ 64 := by
    have := (P.lens dex (by simp)).1
    have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    have hDsz : DexOff.size.toNat = 136 := rfl
    rw [P.dexLen] at this
    omega
  have hMM : mkt.dataPtr.toNat + 976 ≤ 2 ^ 64 := by
    have := (P.lens mkt (by simp)).1
    have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    have hMsz : PflOff.size.toNat = 976 := rfl
    rw [P.mktLen] at this
    omega
  have hDexMag4 : DexOff.magic.toNat + 4 ≤ 136 := by decide
  have hDexQm32 : DexOff.quoteMint.toNat + 32 ≤ 136 := by decide
  have hDexVp32 : DexOff.vaultPda.toNat + 32 ≤ 136 := by decide
  have hDexVb8 : DexOff.vaultBalance.toNat + 8 ≤ 136 := by decide
  have hMktMag4 : PflOff.magic.toNat + 4 ≤ 976 := by decide
  have hMktDx32 : PflOff.dex.toNat + 32 ≤ 976 := by decide
  have hPidEq : readPubkey cs (afterAccsPtr ACC_MEM_LO specs + 8 + 9) = accKey s percProg := by
    have h := marshalCpiCalleeState_progId hM
    rwa [wire.dataLen, hIxLen] at h
  have hS0 : 88 + DexOff.size.toNat ≤ (specs[0]'(by
      rw [hSLen]
      decide)).stride.toNat :=
    hSlotStr 0 (by decide) dex DexOff.size rfl P.dexLen
  have hS1 : 88 + PflOff.size.toNat ≤ (specs[1]'(by
      rw [hSLen]
      decide)).stride.toNat :=
    hSlotStr 1 (by decide) mkt PflOff.size rfl P.mktLen
  have hS3 : 88 + (165 : UInt64).toNat ≤ (specs[3]'(by
      rw [hSLen]
      decide)).stride.toNat :=
    hSlotStr 3 (by decide) destTok 165 rfl P.destSz
  have hS4 : 88 + (82 : UInt64).toNat ≤ (specs[4]'(by
      rw [hSLen]
      decide)).stride.toNat :=
    hSlotStr 4 (by decide) mint 82 rfl P.mintSz
  have hS5 : 88 + (165 : UInt64).toNat ≤ (specs[5]'(by
      rw [hSLen]
      decide)).stride.toNat :=
    hSlotStr 5 (by decide) vault 165 rfl P.vaultSz
  have hZero88 : ∀ (k : Nat) (hk : k < 7), (88 + (0 : UInt64).toNat) ≤ (specs[k]'(by
      rw [hSLen]
      exact hk)).stride.toNat :=
    fun k hk => hStr88 k hk
  have hSp1 : inAccMem c1 (88 + PflOff.size.toNat) := hSlotSpan 1 (by decide) PflOff.size hS1
  have hBaseOk : CoreBaselineOk cs c0 c1 PflOff.size :=
    cpi7_baseline_ok wire hHi hWins P.nodup hPriv hM P.dexOwn P.mktOwn P.dexLen P.mktLen (by decide)
  have ownerFit : PflOff.owner.toNat + 32 ≤ 976 := by decide
  have totFit : DexOff.totalCapital.toNat + 8 ≤ 136 := by decide
  have rdP (off : UInt64) (fit : off.toNat + 8 ≤ 976) :
      cs.readU64 (AccountView.dataPtr c1 + off) = s.readU64 (AccountView.dataPtr mkt + off) :=
    cpi7_readU64_data wire hHi P.mems P.nodup hM 1 (by decide) rfl hIAll.2.1
      (by rw [P.mktLen]
          exact fit) (by omega)
  have hH : CoreCollateralHyps cs ACC_MEM_LO c0 c1 c2 c3 c4 c5 c6
      (accPtr ACC_MEM_LO specs 7) 0 ⟨afterAccsPtr ACC_MEM_LO specs + 8, 9⟩
      (afterAccsPtr ACC_MEM_LO specs + 8 + 9) amount := by
    exact
      { spl := hSpl
        parse := hUnp
        pflSpan := hSp1
        disjDP := hDisjSlot (by decide) (by decide) (by decide) hS0 hS1
        disjPV := hDisjSlot (by decide) (by decide) (by decide) hS1 hS5
        disjPM := hDisjSlot (by decide) (by decide) (by decide) hS1 hS4
        disjPD := hDisjSlot (by decide) (by decide) (by decide) hS1 hS3
        disjPT := hDisjSlot (by decide) (by decide) (by decide) hS1 (hZero88 6 (by decide))
        ixLen := UInt64.le_refl 9
        amtLoad := hAmt
        amtPos := P.amtPos
        ownerSig := hSg2
        dexWr := hW0
        pflWr := hW1
        dexOwn := (hOwns.1.trans P.dexOwn).trans hPidEq.symm
        dexLen := hLens.1.trans P.dexLen
        dexMagic := (cpi7_readU32_data wire hHi P.mems P.nodup hM 0 (by decide) rfl hIAll.1
          (by
              rw [P.dexLen]
              decide) (by omega)).trans P.dexMagic
        pflOwn := (hOwns.2.1.trans P.mktOwn).trans hPidEq.symm
        pflLen := hLens.2.1.trans P.mktLen
        pflMagic := (cpi7_readU32_data wire hHi P.mems P.nodup hM 1 (by decide) rfl hIAll.2.1
          (by
              rw [P.mktLen]
              decide) (by omega)).trans P.mktMagic
        pflDex := (hKeys.1.trans P.mktDex).trans
          (cpi7_readPubkey_data wire hHi P.mems P.nodup hM 1 (by decide) rfl hIAll.2.1
            (by
                rw [P.mktLen]
                decide) (by omega)).symm
        pflOwner := (hKeys.2.2.1.trans P.authEq).trans
          (cpi7_readPubkey_data wire hHi P.mems P.nodup hM 1 (by decide) rfl hIAll.2.1
            (by rw [P.mktLen]
                decide) (by omega)).symm
        tokND := (hND 6).1, mintND := (hND 4).1, vaultND := (hND 5).1
        tokId := hKeys.2.2.2.2.2.2.trans P.tokId
        dexMint := (hKeys.2.2.2.2.1.trans P.dexMint).trans
          (cpi7_readPubkey_data wire hHi P.mems P.nodup hM 0 (by decide) rfl hIAll.1
            (by
                rw [P.dexLen]
                decide) (by omega)).symm
        dexVault := (hKeys.2.2.2.2.2.1.trans P.dexVault).trans
          (cpi7_readPubkey_data wire hHi P.mems P.nodup hM 0 (by decide) rfl hIAll.1
            (by
                rw [P.dexLen]
                decide) (by omega)).symm
        destNeVault := hSpl.destNeVault
        capGe := by
          rw [rdP PflOff.capital (by decide)]
          exact P.capGe
        noOvTot := by
          rw [rdP PflOff.capital (by decide), rdP PflOff.totalLockedMm (by decide), P.lockedZero]
          have := UInt64.toNat_lt (s.readU64 (AccountView.dataPtr mkt + PflOff.capital))
          simp only [UInt64.toNat_zero]
          omega
        imOk := by
          rw [rdP PflOff.totalIm (by decide), P.imZero]
          exact Nat.zero_le _
        totCapGe := by
          rw [cpi7_readU64_data wire hHi P.mems P.nodup hM 0 (by decide) rfl hIAll.1
            (by rw [P.dexLen]
                decide) (by omega)]
          exact P.totGe
        vBalGe := by
          rw [cpi7_readU64_data wire hHi P.mems P.nodup hM 0 (by decide) rfl hIAll.1
            (by
                rw [P.dexLen]
                decide) (by omega)]
          exact P.vBalGe
        room := ⟨by
            rw [hFields.2.2.1]
            decide, by
            rw [hFields.2.2.1]
            exact Nat.le_refl _⟩
        align := by rw [hFields.2.2.1]
                    decide
        baseOk := hBaseOk }
  have hFlat : ∀ j : UInt64, j.toNat < 8 →
      cs.mem (Core.Kernels.legPtrAt (AccountView.dataPtr c1) j + LegOff.active) = 0 ∨
      cs.mem (Core.Kernels.legPtrAt (AccountView.dataPtr c1) j + LegOff.side) = SIDE_FLAT := by
    intro j hj
    left
    have jEq : UInt64.ofNat j.toNat = j := UInt64.ofNat_toNat
    have offFit : (144 + j * 104 : UInt64).toNat < 976 := by
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]
      have mulLt : j.toNat * 104 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt mulLt, Nat.mod_eq_of_lt (by omega)]
      omega
    have eq1 : Core.Kernels.legPtrAt (AccountView.dataPtr c1) j + LegOff.active =
        AccountView.dataPtr c1 + (144 + j * 104) := by
      simp [Core.Kernels.legPtrAt, slotAddr, PortfolioHeader.size, Leg.size, LegOff.active, u64_add_assoc]
    rw [eq1, cpi7_data_byte wire hHi P.mems P.nodup hM 1 (by decide) rfl hIAll.2.1
      (by rw [P.mktLen]
          exact offFit) (by omega)]
    have hp := P.flat ⟨j.toNat, hj⟩
    simpa only [jEq, u64_add_assoc] using hp
  obtain ⟨cs', run, cap, _, _, vb, db, fr, bs⟩ := core_dispatch_withdrawCollateral_flat hPix hOp hH hFlat
  have hdr := cpi7_vault_hdr_keep hM hSLen hStr88
    (fun {_ _} hi hj hne {_ _} hLI hLJ => hDisjSlot hi hj hne hLI hLJ)
    hS0 hS1 hS3 hS5 (mCashOff := PflOff.capital) (dTotOff := DexOff.totalCapital)
    (by decide) (by decide) (by decide) (by decide) fr
  have gate : GateWords cs'.readU64 (AccountView.dataPtr c1) := by
    change inAccMem c1 1064 at hSp1
    have ds : inAccMem c0 224 := hSpl.dexSpan
    have vs : inAccMem c5 253 := hSpl.vaultSpan
    have ts : inAccMem c3 253 := hSpl.destSpan
    have pLo := hSp1.1
    have pHi := hSp1.2
    have pDat := dataPtr_toNat_of_lt (a := c1) (by omega)
    have dp := hH.disjDP
    have pv := hH.disjPV
    have pd := hH.disjPD
    change spansDisjoint c0 224 c1 1064 at dp
    change spansDisjoint c1 1064 c5 253 at pv
    change spansDisjoint c1 1064 c3 253 at pd
    have dLo := ds.1
    have dHi := ds.2
    have vLo := vs.1
    have vHi := vs.2
    have tLo := ts.1
    have tHi := ts.2
    have dDat := dataPtr_toNat_of_lt (a := c0) (by omega)
    have vDat := dataPtr_toNat_of_lt (a := c5) (by omega)
    have tDat := dataPtr_toNat_of_lt (a := c3) (by omega)
    have kept (off : UInt64) (ho : off = PflOff.totalIm ∨ off = PflOff.totalLockedMm) :
        cs'.readU64 (AccountView.dataPtr c1 + off) = cs.readU64 (AccountView.dataPtr c1 + off) := by
      apply readU64_outside_writes fr
      · rcases ho with rfl | rfl
        all_goals
          exact inAccMem_sub (show inAccMem (AccountView.dataPtr c1) 976 from ⟨by omega, by omega⟩)
            (by decide)
      · intro x hx hw
        rcases ho with rfl | rfl
        all_goals
          change inSpan (AccountView.dataPtr c1 + PflOff.capital) 8 x ∨
            inSpan (AccountView.dataPtr c0 + DexOff.totalCapital) 8 x ∨
            inSpan (AccountView.dataPtr c0 + DexOff.vaultBalance) 8 x ∨
            transferBalanceWrites c5 c3 x at hw
          simp only [transferBalanceWrites] at hw
          simp only [inSpan, PflOff.capital, PflOff.totalIm, PflOff.totalLockedMm,
            DexOff.totalCapital, DexOff.vaultBalance, PortfolioHeader.capitalOff, PortfolioHeader.totalImOff,
            PortfolioHeader.totalLockedMmOff, Dex.totalCapitalOff, Dex.vaultBalanceOff,
            UInt64.reduceToNat] at hx hw dp pv pd
          simp only [UInt64.toNat_add, UInt64.reduceToNat, pDat, dDat, vDat, tDat,
            spansDisjoint] at hx hw dp pv pd
          omega
    have im : cs'.readU64 (AccountView.dataPtr c1 + PflOff.totalIm) = 0 :=
      (kept _ (Or.inl rfl)).trans ((rdP _ (by decide)).trans P.imZero)
    have lm : cs'.readU64 (AccountView.dataPtr c1 + PflOff.totalLockedMm) = 0 :=
      (kept _ (Or.inr rfl)).trans ((rdP _ (by decide)).trans P.lockedZero)
    refine ⟨Or.inl im, ?_⟩
    rw [lm]
    simp only [UInt64.toNat_zero, Nat.add_zero]
    exact UInt64.toNat_lt _
  exact ⟨cs', run, cap, vb, db, gate, bs, hdr⟩

/-- Read a writable account word from the linked callee's committed proposal. -/
theorem committed_word {s u cs cs' : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex pfl auth destTok mint vault tokProg : AccountView} {amount : UInt64}
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (P : CoreVaultCpiPremises s percProg dex pfl auth destTok mint vault tokProg amount)
    (wire : CpiInvokeSpec s u call percProg ix
      [(dex, 1, 0), (pfl, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, pfl, auth, destTok, mint, vault, tokProg])
    (hm : marshalCpiCalleeState (accKey s percProg) u.mem (call.inv u) = some cs)
    (priv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (k : Nat) (hk : k < 7) (v : AccountView)
    (idx : [dex, pfl, auth, destTok, mint, vault, tokProg][k]? = some v)
    (kw : k = 0 ∨ k = 1 ∨ k = 3 ∨ k = 5)
    (off : UInt64) (fit : off.toNat + 8 ≤ (s.readU64 (v + ABI.accDataLenOffset)).toNat) :
    memReadU64 (commitCpiCalleeWritable u.mem (call.inv u) cs') (v.dataPtr + off) =
      cs'.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + off) := by
  have wins : ∀ a ∈ [dex, pfl, auth, destTok, mint, vault, tokProg], AccWindow a :=
    fun a ha => AccWindow.of_inAccMem88 (P.mems a ha)
  obtain ⟨res, len, _, nd, infos⟩ := cpi7_resolve_positional wire hi wins P.nodup
  obtain ⟨sh, dj, _⟩ := cpi7_views_geom hi P.mems P.lens P.slotsDisj wire len infos
  have ki : k < (call.inv u).infos.length := by omega
  have iw : cpiMetaAllowsWrite u.mem (call.inv u) ((call.inv u).infos[k]'ki) = true := by
    have metas := wire.metas
    rcases kw with rfl | rfl | rfl | rfl
    all_goals
      apply cpi7_slot_allows_write wire hi wins P.nodup priv (by decide)
      · rw [metas]
        rfl
      · rw [infos]
        rfl
  have rb := (commitCpiCalleeWritable_slot_readback (cs' := cs')
    (views := [dex, pfl, auth, destTok, mint, vault, tokProg]) hm res
    (by simpa using len) nd sh dj ki iw).2.2.2.2
  have ve : [dex, pfl, auth, destTok, mint, vault, tokProg][k]'hk = v :=
    Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans idx)
  have dp : ((call.inv u).infos[k]'ki).dataPtr = v.dataPtr := by
    rw [(sh k ki).dataEq, ve]
  have dl : ((call.inv u).infos[k]'ki).dataLen = s.readU64 (v + ABI.accDataLenOffset) := by
    have get := (List.getElem?_eq_getElem ki).symm.trans (congrArg (·[k]?) infos)
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at idx
      subst v
      rw [Option.some.inj get]
      rfl
  apply memReadU64_eq_of_8bytes_ptrs
  intro j hj
  have add (p : UInt64) : p + off + UInt64.ofNat j = p + UInt64.ofNat (off.toNat + j) := by
    rw [u64_add_assoc, UInt64.ofNat_add, UInt64.ofNat_toNat]
  rw [add, add, ← dp]
  exact rb (off.toNat + j) (by
    rw [dl]
    omega)

/-- Account words are unchanged by the caller's stack marshalling. -/
theorem wire_word {s u : SvmState} {call : CpiCallArgs} {program : AccountView} {ix : LeanSVM.ByteSlice}
    {entries : List (AccountView × UInt8 × UInt8)} {views : List AccountView}
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (wire : CpiInvokeSpec s u call program ix entries views)
    {p : Ptr} (mem : inAccMem p 8) : memReadU64 u.mem p = s.readU64 p := by
  rw [memReadU64_eq_readU64 u]
  exact readU64_eq_of_memEqRange (by
    have := mem.2
    omega) fun x hx => wire.above x (by
    unfold inSpan at hx
    have := mem.1
    omega)

private theorem vault_commit_tail {s u : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView}
    {fallback : VerifyCpiHandler}
    {cs cs' : SvmState}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hProgMem : inAccMem percProg 88)
    (hHandler : s.cpiHandler = calleeLinkedProgramCpiHandler (accKey s percProg) Core.dispatch fallback)
    (hTxAlloc : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hMems : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], inAccMem a 88)
    (hNodup : ([dex, mkt, pool, destTok, mint, vault, tokProg].map (accKey s)).Nodup)
    (hLens : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (hSlotsDisj : ([dex, mkt, pool, destTok, mint, vault, tokProg]).Pairwise fun a b =>
      a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
      b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat)
    (wire : CpiInvokeSpec s u call percProg ix
      [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, mkt, pool, destTok, mint, vault, tokProg])
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hM : marshalCpiCalleeState (accKey s percProg) u.mem (call.inv u) = some cs)
    (hDisp : Core.dispatch ACC_MEM_LO cs = .ok () cs')
    (hBs : cs.cpiBaselineMem.isSome = true → cs'.cpiBaselineMem = some cs'.mem)
    (hUnch : ∀ k, k < 7 →
      let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k
      cs'.readU64 (slot + ABI.accLamportsOffset) = cs.readU64 (slot + ABI.accLamportsOffset) ∧
      cs'.readU64 (slot + ABI.accDataLenOffset) = cs.readU64 (slot + ABI.accDataLenOffset) ∧
      (∀ m : Nat, m < 32 → cs'.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m) =
        cs.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m))) :
    ∃ prop, cpiDataLensValid u.mem prop (call.inv u) (call.inv u).infos = true ∧
      s.cpiHandler u.mem (call.inv u) = (0, prop) ∧
      (cpiModeOf u (call.inv u) == .committed → cpiCommittedWritebackOk u.mem prop (call.inv u) = true) ∧
      s.txDataAllocated ≤ s.txDataAllocated + cpiTotalDataIncrease u.mem prop (call.inv u) (call.inv u).infos ∧
      s.txDataAllocated + cpiTotalDataIncrease u.mem prop (call.inv u) (call.inv u).infos ≤ MAX_TX_DATA_ALLOC ∧
      prop = commitCpiCalleeWritable u.mem (call.inv u) cs' := by
  have hWins : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], AccWindow a := fun a ha =>
    AccWindow.of_inAccMem88 (hMems a ha)
  have hLenMax : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN := fun a ha => (hLens a ha).2
  obtain ⟨hRes, hLenI, hSpecs, hNdI, hInfos⟩ := cpi7_resolve_positional wire hHi hWins hNodup
  obtain ⟨hND, _, _, _, _, _, _, _, _, _, _, _⟩ := cpi7_valid_slot_meta wire hHi hWins hNodup hPriv hM
  have hInfoMax : ∀ info ∈ (call.inv u).infos, info.dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
    intro info hMem
    have hIn : info ∈ expectedCpiInfosList s call.infosPtr
        [dex, mkt, pool, destTok, mint, vault, tokProg] := hInfos ▸ hMem
    simp only [expectedCpiInfosList, List.mem_cons, List.mem_nil_iff, or_false] at hIn
    rcases hIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hLenMax dex (by simp)
    · exact hLenMax mkt (by simp)
    · exact hLenMax pool (by simp)
    · exact hLenMax destTok (by simp)
    · exact hLenMax mint (by simp)
    · exact hLenMax vault (by simp)
    · exact hLenMax tokProg (by simp)
  have hDiff : cpiDirectDiffValid (cs'.cpiBaselineMem.getD cs.mem) cs'.mem
      (pubkeyToBytes (accKey s percProg)) cs.cpiBaselineSlots = true :=
    cpi7_diff_ok hM hRes hLenI hSpecs (fun k => (hND k).2) hInfoMax hBs fun k hk => (hUnch k hk).2.1
  have hCalOk := cpi7_callee_succeeds hHi hProgMem hHandler wire hPriv hM hDisp hDiff
  obtain ⟨hSh, hDisjViews, hOrigLen⟩ := cpi7_views_geom hHi hMems hLens hSlotsDisj wire hLenI hInfos
  have hUnch' := cpi7_unch_adapt hM hRes hLenI hSpecs (fun k => (hND k).2) hUnch
  let views := [dex, mkt, pool, destTok, mint, vault, tokProg]
  let prop := commitCpiCalleeWritable u.mem (call.inv u) cs'
  obtain ⟨hDataLens, hWbOk, hZeroInc⟩ :=
    agave_commit_checks_ok (views := views) hM hRes rfl (by
        change (call.inv u).infos.length = 7
        exact hLenI)
      hNdI hSh hDisjViews hOrigLen hUnch'
  refine ⟨prop, hDataLens, hCalOk, fun _ => hWbOk, ?_, ?_, rfl⟩
  · rw [hZeroInc, UInt64.add_zero]
    exact UInt64.le_refl _
  · rw [hZeroInc, UInt64.add_zero]
    exact hTxAlloc

/-- Direct #82-B discharge from caller memory facts, through real Core op 7 and SPL. -/
theorem core_discharges_CoreVaultWithdrawPaymentContract {s : SvmState}
    {percProg dex pfl auth destTok mint vault tokProg : AccountView} {amount : UInt64}
    {fallback : VerifyCpiHandler}
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (pm : inAccMem percProg 88)
    (handler : s.cpiHandler = calleeLinkedProgramCpiHandler (accKey s percProg) Core.dispatch fallback)
    (P : CoreVaultCpiPremises s percProg dex pfl auth destTok mint vault tokProg amount) :
    CoreVaultWithdrawPaymentContract s percProg dex pfl auth destTok mint vault tokProg amount := by
  intro u tx wire bytes priv
  have wins : ∀ a ∈ [dex, pfl, auth, destTok, mint, vault, tokProg], AccWindow a :=
    fun a ha => AccWindow.of_inAccMem88 (P.mems a ha)
  obtain ⟨cs, hm⟩ := cpi7_marshal_some wire hi wins P.nodup (fun a ha => (P.lens a ha).2) rfl
    (accKey s percProg)
  have spl := cpi7_vault_spl_facts hi P tx wire priv hm
  obtain ⟨cs', run, _, vb, db, gate, bs, hdr⟩ := cpi7_vault_dispatch hi P rfl wire bytes priv hm spl
  obtain ⟨prop, lens, hand, wb, allocLo, allocHi, pe⟩ :=
    vault_commit_tail hi pm handler P.txAlloc P.mems P.nodup P.lens P.slotsDisj wire priv hm run bs hdr
  subst prop
  have readback := committed_word (cs' := cs') hi P wire hm priv
  obtain ⟨_, _, _, _, infos⟩ := cpi7_resolve_positional wire hi wins P.nodup
  have rd (k : Nat) (hk : k < 7) (a : AccountView)
      (idxV : [dex, pfl, auth, destTok, mint, vault, tokProg][k]? = some a) (p : Ptr)
      (idx : ((VL s dex pfl auth destTok mint vault tokProg).call.inv u).infos[k]? =
        some (expectedCpiInfo s p a)) (off : UInt64)
      (fit : off.toNat + 8 ≤ (s.readU64 (a + ABI.accDataLenOffset)).toNat)
      (nw : a.dataPtr.toNat + off.toNat + 8 ≤ 2 ^ 64) :
      cs.readU64 (AccountView.dataPtr
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem
          ((VL s dex pfl auth destTok mint vault tokProg).call.inv u)) k) + off) =
        s.readU64 (a.dataPtr + off) :=
    cpi7_readU64_data wire hi P.mems P.nodup hm k hk idxV idx fit nw
  have idx1 := congrArg (·[1]?) infos
  have idx3 := congrArg (·[3]?) infos
  have idx5 := congrArg (·[5]?) infos
  have fit3 : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (s.readU64 (destTok + ABI.accDataLenOffset)).toNat := by
    rw [P.destSz]
    decide
  have fit5 : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (s.readU64 (vault + ABI.accDataLenOffset)).toNat := by
    rw [P.vaultSz]
    decide
  have nw (a : AccountView) (ha : a ∈ [dex, pfl, auth, destTok, mint, vault, tokProg])
      (off : UInt64) (fit : off.toNat + 8 ≤ (s.readU64 (a + ABI.accDataLenOffset)).toNat) :
      a.dataPtr.toNat + off.toNat + 8 ≤ 2 ^ 64 := by
    have := (P.lens a ha).1
    omega
  have wm (a : AccountView) (ha : a ∈ [dex, pfl, auth, destTok, mint, vault, tokProg])
      (off : UInt64) (fit : off.toNat + 8 ≤ (s.readU64 (a + ABI.accDataLenOffset)).toNat) :
      memReadU64 u.mem (a.dataPtr + off) = s.readU64 (a.dataPtr + off) := by
    apply wire_word hi wire
    have geom := (P.lens a ha).1
    have h := inAccMem_dataPtr_ge (P.mems a ha)
    have nw1 := nw a ha off fit
    have add := u64_add_toNat_noWrap (a := a.dataPtr) (b := off) (by omega)
    exact ⟨by omega, by omega⟩
  have rb3 := readback 3 (by decide) destTok rfl (Or.inr (Or.inr (Or.inl rfl))) _ fit3
  have rb5 := readback 5 (by decide) vault rfl (Or.inr (Or.inr (Or.inr rfl))) _ fit5
  have r3 := rd 3 (by decide) destTok rfl _ idx3 _ fit3 (nw _ (by simp) _ fit3)
  have r5 := rd 5 (by decide) vault rfl _ idx5 _ fit5 (nw _ (by simp) _ fit5)
  have gfit (off : UInt64) (fit : off.toNat + 8 ≤ PflOff.size.toNat) :
      off.toNat + 8 ≤ (s.readU64 (pfl + ABI.accDataLenOffset)).toNat := by
    rw [P.mktLen]
    exact fit
  have rg (off : UInt64) (fit : off.toNat + 8 ≤ PflOff.size.toNat) :=
    readback 1 (by decide) pfl rfl (Or.inr (Or.inl rfl)) off (gfit off fit)
  refine ⟨_, lens, hand, wb, allocLo, allocHi, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rb3]
    change splBalance cs' _ = _
    rw [db]
    change cs.readU64 _ + amount = _
    rw [r3, wm _ (by simp) _ fit3]
  · rw [rb5]
    change splBalance cs' _ = _
    rw [vb]
    change cs.readU64 _ - amount = _
    rw [r5, wm _ (by simp) _ fit5]
  · rw [wm _ (by simp) _ fit3]
    exact P.credit
  · rw [wm _ (by simp) _ fit5]
    exact P.debit
  · unfold GateWords at gate ⊢
    rw [rg _ (by decide), rg _ (by decide), rg _ (by decide)]
    exact gate


/-- Initial account spans read by Core avoid the vault's share and receipt writes. -/
def CoreClear (a : Accs) : Prop :=
  ∀ x ∈ Seven a ++ [a.percProg], Clear (Wall a) x 1064

private theorem corePremises_frame {a : Accs} {s t : SvmState} {pay : UInt64}
    (H : CoreVaultCpiPremises s a.percProg a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
      a.dexVault a.tokProg pay) (clear : CoreClear a) (fr : MemStackOr s t (Wall a)) (pl : Plain s t) :
    CoreVaultCpiPremises t a.percProg a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg pay := by
  have c (v : AccountView) (hv : v ∈ Seven a ++ [a.percProg]) (off len : UInt64)
      (fit : off.toNat + len.toNat ≤ 1064) : Clear (Wall a) (v + off) len.toNat :=
    (clear v hv).sub off len.toNat fit
  have r64 (v : AccountView) (hv : v ∈ Seven a ++ [a.percProg]) (off : UInt64)
      (fit : off.toNat + 8 ≤ 1064) : t.readU64 (v + off) = s.readU64 (v + off) :=
    rd64 fr (c v hv off 8 fit)
  have r32 (v : AccountView) (hv : v ∈ Seven a ++ [a.percProg]) (off : UInt64)
      (fit : off.toNat + 4 ≤ 1064) : t.readU32 (v + off) = s.readU32 (v + off) :=
    readU32_eq_of_mem_eq_outside (Nat.le_of_lt (c v hv off 4 fit).1.2) fr
      (fun _ hx hr => (c v hv off 4 fit).notStack hx hr)
  have r8 (v : AccountView) (hv : v ∈ Seven a ++ [a.percProg]) (off : UInt64)
      (fit : off.toNat + 1 ≤ 1064) : t.mem (v + off) = s.mem (v + off) :=
    rd8 fr (c v hv off 1 fit)
  have rpk (v : AccountView) (hv : v ∈ Seven a ++ [a.percProg]) (off : UInt64)
      (fit : off.toNat + 32 ≤ 1064) : readPubkey t (v + off) = readPubkey s (v + off) :=
    rdPk fr (c v hv off 32 fit)
  have key (v : AccountView) (hv : v ∈ Seven a ++ [a.percProg]) : accKey t v = accKey s v :=
    rpk v hv ABI.accKeyOffset (by decide)
  have own (v : AccountView) (hv : v ∈ Seven a ++ [a.percProg]) : accOwner t v = accOwner s v :=
    rpk v hv ABI.accOwnerOffset (by decide)
  have keys : (Seven a).map (accKey t) = (Seven a).map (accKey s) :=
    List.map_congr_left (fun x hx => key x (List.mem_append_left _ hx))
  have tx : t.txDataAllocated = s.txDataAllocated := by
    obtain ⟨m, sp, rfl⟩ := pl
    rfl
  refine {
    txAlloc := by
      rw [tx]
      exact H.txAlloc
    mems := by
      exact H.mems
    nodup := by
      exact keys.symm ▸ H.nodup
    lens := by
      intro v hv
      rw [r64 v (List.mem_append_left _ hv) _ (by decide)]
      exact H.lens v hv
    slotsDisj := by
      have eq (x : AccountView) (hx : x ∈ Seven a) :
          t.readU64 (x + ABI.accDataLenOffset) = s.readU64 (x + ABI.accDataLenOffset) :=
        r64 x (List.mem_append_left _ hx) _ (by decide)
      have pair : ∀ (l : List AccountView), (∀ x ∈ l, x ∈ Seven a) →
          l.Pairwise (fun x y => x.toNat + 88 + (s.readU64 (x + ABI.accDataLenOffset)).toNat ≤ y.toNat ∨
            y.toNat + 88 + (s.readU64 (y + ABI.accDataLenOffset)).toNat ≤ x.toNat) →
          l.Pairwise (fun x y => x.toNat + 88 + (t.readU64 (x + ABI.accDataLenOffset)).toNat ≤ y.toNat ∨
            y.toNat + 88 + (t.readU64 (y + ABI.accDataLenOffset)).toNat ≤ x.toNat) := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          intro mem h
          rw [List.pairwise_cons] at h ⊢
          refine ⟨fun y hy => ?_, ih (fun y hy => mem y (List.mem_cons_of_mem _ hy)) h.2⟩
          rw [eq x (mem x (by simp)), eq y (mem y (by simp [hy]))]
          exact h.1 y hy
      exact pair (Seven a) (fun _ h => h) H.slotsDisj
    dexOwn := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.dexOwn
    dexLen := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.dexLen
    dexMagic := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.dexMagic
    dexMint := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.dexMint
    dexVault := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.dexVault
    mktOwn := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.mktOwn
    mktLen := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.mktLen
    mktMagic := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.mktMagic
    mktDex := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.mktDex
    authEq := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.authEq
    amtPos := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.amtPos
    capGe := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.capGe
    totGe := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.totGe
    flat := by
      intro j
      have fit : (88 + 144 + UInt64.ofNat j.val * 104 : UInt64).toNat + 1 ≤ 1064 := by
        have hj := j.isLt
        simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.reduceToNat]
        rw [Nat.mod_eq_of_lt (by omega : j.val < 2 ^ 64)]
        have mulLt : j.val * 104 < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt mulLt, Nat.mod_eq_of_lt (by omega)]
        omega
      have eq := r8 a.vaultPfl (by simp [Seven]) (88 + 144 + UInt64.ofNat j.val * 104) fit
      simpa only [AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd] using
        eq.trans (by
          simpa only [AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd] using H.flat j)
    imZero := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.imZero
    lockedZero := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.lockedZero
    vBalGe := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.vBalGe
    tokId := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.tokId
    vaultSz := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.vaultSz
    mintSz := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.mintSz
    destSz := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.destSz
    vaultOwn := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.vaultOwn
    mintOwn := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.mintOwn
    destOwn := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.destOwn
    mintInit := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.mintInit
    mintDec := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.mintDec
    vaultInit := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.vaultInit
    destInit := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.destInit
    vaultMint := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.vaultMint
    destMint := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.destMint
    vaultNN := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.vaultNN
    destNN := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.destNN
    vaultAuth := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.vaultAuth
    noDel := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.noDel
    debit := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.debit
    credit := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.credit
    pda := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.pda
    offCurve := by
      simpa (disch := first | assumption | decide | simp [Seven]) only [accKey, accOwner, AccountView.keyPtr,
        AccountView.ownerPtr,
        splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd,
        r64, r32,
        r8, rpk] using H.offCurve
  }

/-- Pure serialized input and the eleven concrete account positions. -/
def VaultInput (input : Ptr) (a : Accs) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState) : Prop :=
  ∃ specs : List SerializedAccSpec, ValidSerializedInput s input specs ix.len ∧ specs.length = 11 ∧
    a.vault = accPtr input specs 0 ∧
    a.receipt = accPtr input specs 1 ∧
    a.owner = accPtr input specs 2 ∧
    a.destTok = accPtr input specs 3 ∧
    a.dex = accPtr input specs 4 ∧
    a.vaultPfl = accPtr input specs 5 ∧
    a.vaultAuthPda = accPtr input specs 6 ∧
    a.mint = accPtr input specs 7 ∧
    a.dexVault = accPtr input specs 8 ∧
    a.tokProg = accPtr input specs 9 ∧
    a.percProg = accPtr input specs 10 ∧
    ix.ptr = afterAccsPtr input specs + 8 ∧ progId = afterAccsPtr input specs + 8 + ix.len

/-- Read-only vault and receipt checks at entry, without any parser execution assumptions. -/
structure VaultHeaderChecks (a : Accs) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState) : Prop where
  g0 : (decide (11 ≥ 11) && decide (ix.len ≥ 9)) = true
  g1 : (s.readU8 a.vault == ABI.nonDupMarker) = true
  g2 : (s.readU8 a.receipt == ABI.nonDupMarker) = true
  g3 : (s.readU8 a.owner == ABI.nonDupMarker) = true
  g4 : (s.readU8 a.destTok == ABI.nonDupMarker) = true
  g5 : (s.readU8 a.dex == ABI.nonDupMarker) = true
  g6 : (s.readU8 a.vaultPfl == ABI.nonDupMarker) = true
  g7 : (s.readU8 a.vaultAuthPda == ABI.nonDupMarker) = true
  g8 : (s.readU8 a.mint == ABI.nonDupMarker) = true
  g9 : (s.readU8 a.dexVault == ABI.nonDupMarker) = true
  g10 : (s.readU8 a.tokProg == ABI.nonDupMarker) = true
  g11 : (s.readU8 a.percProg == ABI.nonDupMarker) = true
  g12 : (s.readU8 (a.owner + ABI.accIsSignerOffset) != 0) = true
  g13 : (s.readU8 (a.vault + ABI.accIsWritableOffset) != 0) = true
  g14 : (s.readU8 (a.receipt + ABI.accIsWritableOffset) != 0) = true
  g15 : (s.readU8 (a.owner + ABI.accIsWritableOffset) != 0) = true
  g16 : (!decide (readPubkey s a.receipt.keyPtr = readPubkey s a.owner.keyPtr)) = true
  g17 : decide (readPubkey s a.vault.ownerPtr = readPubkey s progId) = true
  g18 : (s.readU64 (a.vault + ABI.accDataLenOffset) == PvOff.size) = true
  g19 : (s.readU32 (a.vault.dataPtr + PvOff.magic) == MAGIC_PVAULT) = true
  g20 : decide (readPubkey s a.percProg.keyPtr = readPubkey s (a.vault.dataPtr + PvOff.percProg)) = true
  g21 : decide (readPubkey s a.dex.keyPtr = readPubkey s (a.vault.dataPtr + PvOff.dex)) = true
  g22 : (s.readU64 (a.tokProg.keyPtr + 0) == SPL_TOK_W0 && s.readU64 (a.tokProg.keyPtr + 8) == SPL_TOK_W1 &&
    s.readU64 (a.tokProg.keyPtr + 16) == SPL_TOK_W2 && s.readU64 (a.tokProg.keyPtr + 24) == SPL_TOK_W3) = true
  g23 : decide (readPubkey s a.receipt.ownerPtr = readPubkey s progId) = true
  g24 : (s.readU64 (a.receipt + ABI.accDataLenOffset) == PvRecOff.size) = true
  g25 : (s.readU32 (a.receipt.dataPtr + PvRecOff.magic) == MAGIC_PVREC) = true
  g26 : decide (readPubkey s (a.receipt.dataPtr + PvRecOff.vault) = readPubkey s a.vault.keyPtr) = true
  g27 : decide (readPubkey s (a.receipt.dataPtr + PvRecOff.owner) = readPubkey s a.owner.keyPtr) = true


private theorem vaultInput_header {input : Ptr} {a : Accs} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    {s : SvmState} (wire : VaultInput input a ix progId s) (checks : VaultHeaderChecks a ix progId s) :
    Hdr input a ix progId s := by
  obtain ⟨specs, valid, len, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, ptr, pid⟩ := wire
  refine {
    hp := by
      have pe : ix.ptr + ix.len = progId := by rw [ptr, pid]
      have h := valid.parseIxOnly_valid
      have eta : LeanSVM.ByteSlice.mk ix.ptr ix.len = ix := by
        cases ix
        rfl
      have num : UInt64.ofNat 11 = (11 : UInt64) := by decide
      simpa only [len, ← a0, ← ptr, pe, eta, num] using h
    c1 := by
      simpa only [← a0, ← a1] using valid.nextCursor_at (k := 0) (by omega)
    c2 := by
      simpa only [← a1, ← a2] using valid.nextCursor_at (k := 1) (by omega)
    c3 := by
      simpa only [← a2, ← a3] using valid.nextCursor_at (k := 2) (by omega)
    c4 := by
      simpa only [← a3, ← a4] using valid.nextCursor_at (k := 3) (by omega)
    c5 := by
      simpa only [← a4, ← a5] using valid.nextCursor_at (k := 4) (by omega)
    c6 := by
      simpa only [← a5, ← a6] using valid.nextCursor_at (k := 5) (by omega)
    c7 := by
      simpa only [← a6, ← a7] using valid.nextCursor_at (k := 6) (by omega)
    c8 := by
      simpa only [← a7, ← a8] using valid.nextCursor_at (k := 7) (by omega)
    c9 := by
      simpa only [← a8, ← a9] using valid.nextCursor_at (k := 8) (by omega)
    c10 := by
      simpa only [← a9, ← a10] using valid.nextCursor_at (k := 9) (by omega)
    g0 := checks.g0
    g1 := checks.g1
    g2 := checks.g2
    g3 := checks.g3
    g4 := checks.g4
    g5 := checks.g5
    g6 := checks.g6
    g7 := checks.g7
    g8 := checks.g8
    g9 := checks.g9
    g10 := checks.g10
    g11 := checks.g11
    g12 := checks.g12
    g13 := checks.g13
    g14 := checks.g14
    g15 := checks.g15
    g16 := checks.g16
    g17 := checks.g17
    g18 := checks.g18
    g19 := checks.g19
    g20 := checks.g20
    g21 := checks.g21
    g22 := checks.g22
    g23 := checks.g23
    g24 := checks.g24
    g25 := checks.g25
    g26 := checks.g26
    g27 := checks.g27
  }

/-- Pure initial-state preconditions for the flat vault-to-Core-to-SPL withdrawal. -/
structure EndToEndVaultHyps (input : Ptr) (a : Accs) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (s : SvmState) : Prop where
  wire : VaultInput input a ix progId s
  checks : VaultHeaderChecks a ix progId s
  room : StackRoom s 2000
  align : s.stackSp.toNat % 8 = 0
  lay : Lay a ix
  nav : NavHyp a ix s.slot s
  fresh : FreshHyp a s
  burn : B1Hyp a ix (capOf a s) s
  balances : BalHyps a
  payment : PayHyps a ix s
  clear : CoreClear a
  handler : ∃ fallback, s.cpiHandler =
    calleeLinkedProgramCpiHandler (accKey s a.percProg) Core.dispatch fallback
  core : 0 < (payoutOf a ix s).toNat →
    CoreVaultCpiPremises s a.percProg a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault
      a.tokProg (payoutOf a ix s)

/-- Flat vault withdrawal with no assumed CPI contracts or residual execution premises. -/
theorem handleWithdrawVault_end_to_end {input : Ptr} {a : Accs} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    {s : SvmState} (H : EndToEndVaultHyps input a ix progId s) :
    ∃ v, PercolatorVault.handleWithdrawVault input s = .ok () v ∧
      TypedVaultWithdrawFinal.WithdrawPost a ix s v
        (fun x => Wall a x ∨ TypedVaultWithdrawCpi.CpiFoot s (Seven a) x) := by
  apply handleWithdrawVault_flat_exists input a ix progId s (vaultInput_header H.wire H.checks)
    H.room H.align H.lay H.nav H.fresh H.burn
    H.balances (fun _ => H.payment)
  intro pos t fr pl step
  have ct := corePremises_frame (H.core pos) H.clear fr pl
  have hi : t.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have := H.room.2
    unfold StackStep at step
    omega
  have pk : accKey t a.percProg = accKey s a.percProg :=
    rdPk fr ((H.clear a.percProg (by simp)).sub ABI.accKeyOffset 32 (by decide))
  obtain ⟨fb, handler⟩ := H.handler
  have ht : t.cpiHandler = calleeLinkedProgramCpiHandler (accKey t a.percProg) Core.dispatch fb := by
    have cfg : t.cpiHandler = s.cpiHandler := by
      obtain ⟨m, sp, rfl⟩ := pl
      rfl
    rw [cfg, pk, handler]
  exact core_discharges_CoreVaultWithdrawPaymentContract hi (H.payment.mem _ (by simp [Hdrs])) ht ct

/-- The compiled vault entrypoint dispatches op 3 to the discharged withdrawal. -/
theorem vault_withdraw_dispatch_end_to_end {input : Ptr} {a : Accs} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    {s : SvmState} (H : EndToEndVaultHyps input a ix progId s)
    (op : s.readU8 ix.ptr = 3) :
    ∃ v, PercolatorVault.dispatch input s = .ok () v ∧
      TypedVaultWithdrawFinal.WithdrawPost a ix s v
        (fun x => Wall a x ∨ TypedVaultWithdrawCpi.CpiFoot s (Seven a) x) := by
  obtain ⟨v, run, post⟩ := handleWithdrawVault_end_to_end H
  refine ⟨v, ?_, post⟩
  unfold PercolatorVault.dispatch
  rw [bind_run (vaultInput_header H.wire H.checks).hp]
  have len : ix.len ≥ 1 := by
    have h := H.checks.g0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact UInt64.le_trans (by decide : (1 : UInt64) ≤ 9) h.2
  refine bind_step (guard (decide_eq_true len)) ?_
  refine bind_step ((loadU8_ok_iff ..).mpr ⟨by simpa only [UInt64.add_zero] using op.symm, rfl⟩) ?_
  change PercolatorVault.handleWithdrawVault input s = .ok () v
  exact run

/-! Concrete positive-payout regression inputs. Account images are serialized exactly as runtime inputs. -/
private instance (p : Ptr) (n : Nat) : Decidable (inAccMem p n) :=
  inferInstanceAs (Decidable (_ ∧ _))
private instance (p n q m : UInt64) : Decidable (spansDisjoint p n q m) :=
  inferInstanceAs (Decidable (_ ∨ _))
private instance (s : SvmState) (n : Nat) : Decidable (StackRoom s n) :=
  inferInstanceAs (Decidable (_ ∧ _))
private instance (s : SvmState) (a : AccountView) : Decidable (CallerAccount s a) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))
private instance (pk : Pubkey) : Decidable (ConcreteIsOffCurvePda pk) :=
  inferInstanceAs (Decidable (ed25519IsOffCurve pk = true))
private instance (s : SvmState) (p : Ptr) (spec : SerializedAccSpec) : Decidable (ValidAccSlot s p spec) := by
  unfold ValidAccSlot
  infer_instance

private def pkCore : Pubkey := ⟨100, 0, 0, 0⟩
private def pkDex : Pubkey := ⟨101, 0, 0, 0⟩
private def pkMarket : Pubkey := ⟨102, 0, 0, 0⟩
private def pkOwner : Pubkey := ⟨103, 0, 0, 0⟩
private def pkDest : Pubkey := ⟨104, 0, 0, 0⟩
private def pkMint : Pubkey := ⟨105, 0, 0, 0⟩
private def pkReceipt : Pubkey := ⟨106, 0, 0, 0⟩
private def pkVault : Pubkey := ⟨107, 0, 0, 0⟩
private def pkPortfolio : Pubkey := ⟨108, 0, 0, 0⟩
private def pkIns : Pubkey := ⟨200, 0, 0, 0⟩
private def pkPv : Pubkey := ⟨201, 0, 0, 0⟩
private def pkTokenVault : Pubkey :=
  ⟨11267170378617438388, 10543857819829831814, 17078339113764362306, 6863667260965273150⟩
private def pkPool (kind : UInt8) : Pubkey :=
  if kind == 0 then ⟨9489718147160650906, 4218328964676077537, 12696625935865390396, 8860290273203341270⟩
  else ⟨16908630496319026849, 16319216020110525484, 1158100330320911923, 3402103403193637063⟩
private def pkAuth : Pubkey :=
  ⟨5559518776992631330, 686612855286280691, 14459653417167796088, 11332368465602039124⟩

private def dataImage (words : List (UInt64 × UInt64 × Nat)) (keys : List (UInt64 × Pubkey))
    (n : Nat) : UInt8 :=
  match keys.find? (fun kv => kv.1.toNat ≤ n && n < kv.1.toNat + 32) with
  | some kv => pubkeyByte kv.2 (n - kv.1.toNat)
  | none =>
    match words.find? (fun kv => kv.1.toNat ≤ n && n < kv.1.toNat + kv.2.2) with
    | some kv => u64Byte kv.2.1 (n - kv.1.toNat)
    | none => 0

private def dexImage : Nat → UInt8 :=
  dataImage [(DexOff.magic, MAGIC_DEX.toUInt64, 4), (DexOff.decimals, 6, 1),
    (DexOff.totalCapital, 2000, 8), (DexOff.vaultBalance, 2000, 8),
    (DexOff.totalInsurance, 2000, 8), (DexOff.totalBuffer, 2000, 8)]
    [(DexOff.quoteMint, pkMint), (DexOff.vaultPda, pkTokenVault)]
private def tokImage (auth : Pubkey) (bal : UInt64) : Nat → UInt8 :=
  dataImage [(64, bal, 8), (108, 1, 1)] [(0, pkMint), (32, auth)]
private def mintImage : Nat → UInt8 := dataImage [(44, 6, 1), (45, 1, 1)] []
private def poolImage (kind : UInt8) : Nat → UInt8 :=
  dataImage [(InsPoolOff.poolKind, kind.toUInt64, 1), (InsPoolOff.magic, MAGIC_INS_POOL.toUInt64, 4),
    (InsPoolOff.totalShares, 2000, 8)]
    [(InsPoolOff.percolatorProg, pkCore), (InsPoolOff.dex, pkDex), (InsPoolOff.market, pkMarket),
      (InsPoolOff.quoteMint, pkMint)]
private def insReceiptImage (kind : UInt8) : Nat → UInt8 :=
  dataImage [(InsRecOff.magic, MAGIC_INS_RECPT.toUInt64, 4), (InsRecOff.shares, 100, 8)]
    [(InsRecOff.pool, pkPool kind), (InsRecOff.owner, pkOwner)]
private def marketImage (kind : UInt8) : Nat → UInt8 :=
  dataImage [(MktOff.magic, MAGIC_MARKET.toUInt64, 4), (poolCashOff kind, 2000, 8)]
    [(MktOff.dex, pkDex), (poolAuthOff kind, pkPool kind)]
private def vaultImage : Nat → UInt8 :=
  dataImage [(PvOff.magic, MAGIC_PVAULT.toUInt64, 4), (PvOff.pdaBump, 3, 1),
    (PvOff.totalShares, 2000, 8)]
    [(PvOff.percProg, pkCore), (PvOff.dex, pkDex), (PvOff.vaultPortfolio, pkPortfolio)]
private def pvReceiptImage : Nat → UInt8 :=
  dataImage [(PvRecOff.magic, MAGIC_PVREC.toUInt64, 4), (PvRecOff.shares, 100, 8)]
    [(PvRecOff.vault, pkVault), (PvRecOff.owner, pkOwner)]
private def portfolioImage : Nat → UInt8 :=
  dataImage [(PflOff.magic, MAGIC_PORTFOLIO.toUInt64, 4), (PflOff.capital, 2000, 8)]
    [(PflOff.dex, pkDex), (PflOff.owner, pkAuth)]

private structure FixtureAcc where
  spec : SerializedAccSpec
  data : Nat → UInt8
private def fixtureAcc (key owner : Pubkey) (len : UInt64) (data : Nat → UInt8 := fun _ => 0)
    (signer : UInt8 := 0) : FixtureAcc :=
  ⟨{ key, owner, dataLen := len, lamports := 1000, isSigner := signer, isWritable := 1 }, data⟩
private def insAccounts (kind : UInt8) : List FixtureAcc :=
  [fixtureAcc (pkPool kind) pkIns InsPoolOff.size (poolImage kind),
    fixtureAcc pkReceipt pkIns InsRecOff.size (insReceiptImage kind),
    fixtureAcc pkOwner systemProgId 0 (fun _ => 0) 1,
    fixtureAcc pkDex pkCore DexOff.size dexImage,
    fixtureAcc pkMarket pkCore MktOff.size (marketImage kind),
    fixtureAcc pkDest splTokenProgId 165 (tokImage pkOwner 100),
    fixtureAcc pkMint splTokenProgId 82 mintImage,
    fixtureAcc pkTokenVault splTokenProgId 165 (tokImage pkTokenVault 2000),
    fixtureAcc splTokenProgId systemProgId 0, fixtureAcc pkCore systemProgId 0]
private def pvAccounts : List FixtureAcc :=
  [fixtureAcc pkVault pkPv PvOff.size vaultImage, fixtureAcc pkReceipt pkPv PvRecOff.size pvReceiptImage,
    fixtureAcc pkOwner systemProgId 0 (fun _ => 0) 1,
    fixtureAcc pkDest splTokenProgId 165 (tokImage pkOwner 100), fixtureAcc pkDex pkCore DexOff.size dexImage,
    fixtureAcc pkPortfolio pkCore PflOff.size portfolioImage, fixtureAcc pkAuth systemProgId 0,
    fixtureAcc pkMint splTokenProgId 82 mintImage,
    fixtureAcc pkTokenVault splTokenProgId 165 (tokImage pkTokenVault 2000),
    fixtureAcc splTokenProgId systemProgId 0, fixtureAcc pkCore systemProgId 0]
private def fixtureSpecs (accs : List FixtureAcc) : List SerializedAccSpec := accs.map (·.spec)
private def fixtureByte (a : FixtureAcc) (rel : Nat) : UInt8 :=
  cpiSlotByte (fun p => a.data p.toNat) a.spec ⟨0, 0, 0, a.spec.dataLen, 0, 0, false, false⟩ rel
private def insMem (kind : UInt8) (addr : Ptr) : UInt8 :=
  let n := addr.toNat
  if n < 17179869184 then 0
  else if n < 17179869192 then u64Byte 10 (n - 17179869184)
  else if n < 17179879696 then
    fixtureByte (fixtureAcc (pkPool kind) pkIns InsPoolOff.size (poolImage kind)) (n - 17179869192)
  else if n < 17179890168 then
    fixtureByte (fixtureAcc pkReceipt pkIns InsRecOff.size (insReceiptImage kind)) (n - 17179879696)
  else if n < 17179900504 then fixtureByte (fixtureAcc pkOwner systemProgId 0 (fun _ => 0) 1) (n - 17179890168)
  else if n < 17179910976 then fixtureByte (fixtureAcc pkDex pkCore DexOff.size dexImage) (n - 17179900504)
  else if n < 17179921776 then fixtureByte (fixtureAcc pkMarket pkCore MktOff.size (marketImage kind)) (n - 17179910976)
  else if n < 17179932280 then
    fixtureByte (fixtureAcc pkDest splTokenProgId 165 (tokImage pkOwner 100)) (n - 17179921776)
  else if n < 17179942704 then fixtureByte (fixtureAcc pkMint splTokenProgId 82 mintImage) (n - 17179932280)
  else if n < 17179953208 then
    fixtureByte (fixtureAcc pkTokenVault splTokenProgId 165 (tokImage pkTokenVault 2000)) (n - 17179942704)
  else if n < 17179963544 then fixtureByte (fixtureAcc splTokenProgId systemProgId 0) (n - 17179953208)
  else if n < 17179973880 then fixtureByte (fixtureAcc pkCore systemProgId 0) (n - 17179963544)
  else if n < 17179973888 then u64Byte 9 (n - 17179973880)
  else if n == 17179973888 then 2
  else if n < 17179973897 then u64Byte 1 (n - 17179973889)
  else if n < 17179973929 then pubkeyByte pkIns (n - 17179973897)
  else 0
private def insState (kind : UInt8) : SvmState :=
  { mem := insMem kind, stackSp := STACK_MEM_HI, callerProgramId := pubkeyToBytes pkIns,
    cpiHandler := calleeLinkedProgramCpiHandler pkCore Core.dispatch defaultCpiHandler,
    linkedCalleeProgs := [pubkeyToBytes pkCore] }
private abbrev insAcc (_kind : UInt8) (k : Nat) : AccountView :=
  match k with
  | 0 => 17179869192
  | 1 => 17179879696
  | 2 => 17179890168
  | 3 => 17179900504
  | 4 => 17179910976
  | 5 => 17179921776
  | 6 => 17179932280
  | 7 => 17179942704
  | 8 => 17179953208
  | 9 => 17179963544
  | _ => 17179973880
private abbrev insIx (_kind : UInt8) : LeanSVM.ByteSlice := ⟨17179973888, 9⟩
private abbrev insPid (_kind : UInt8) : Ptr := 17179973897
private def pvMem (addr : Ptr) : UInt8 :=
  let n := addr.toNat
  if n < 17179869184 then 0
  else if n < 17179869192 then u64Byte 11 (n - 17179869184)
  else if n < 17179879832 then fixtureByte (fixtureAcc pkVault pkPv PvOff.size vaultImage) (n - 17179869192)
  else if n < 17179890320 then fixtureByte (fixtureAcc pkReceipt pkPv PvRecOff.size pvReceiptImage) (n - 17179879832)
  else if n < 17179900656 then fixtureByte (fixtureAcc pkOwner systemProgId 0 (fun _ => 0) 1) (n - 17179890320)
  else if n < 17179911160 then
    fixtureByte (fixtureAcc pkDest splTokenProgId 165 (tokImage pkOwner 100)) (n - 17179900656)
  else if n < 17179921632 then fixtureByte (fixtureAcc pkDex pkCore DexOff.size dexImage) (n - 17179911160)
  else if n < 17179932944 then fixtureByte (fixtureAcc pkPortfolio pkCore PflOff.size portfolioImage) (n - 17179921632)
  else if n < 17179943280 then fixtureByte (fixtureAcc pkAuth systemProgId 0) (n - 17179932944)
  else if n < 17179953704 then fixtureByte (fixtureAcc pkMint splTokenProgId 82 mintImage) (n - 17179943280)
  else if n < 17179964208 then
    fixtureByte (fixtureAcc pkTokenVault splTokenProgId 165 (tokImage pkTokenVault 2000)) (n - 17179953704)
  else if n < 17179974544 then fixtureByte (fixtureAcc splTokenProgId systemProgId 0) (n - 17179964208)
  else if n < 17179984880 then fixtureByte (fixtureAcc pkCore systemProgId 0) (n - 17179974544)
  else if n < 17179984888 then u64Byte 9 (n - 17179984880)
  else if n == 17179984888 then 3
  else if n < 17179984897 then u64Byte 1 (n - 17179984889)
  else if n < 17179984929 then pubkeyByte pkPv (n - 17179984897)
  else 0
private def pvState : SvmState :=
  { mem := pvMem, stackSp := STACK_MEM_HI, callerProgramId := pubkeyToBytes pkPv,
    cpiHandler := calleeLinkedProgramCpiHandler pkCore Core.dispatch defaultCpiHandler,
    linkedCalleeProgs := [pubkeyToBytes pkCore] }
private abbrev pvAcc (k : Nat) : AccountView :=
  match k with
  | 0 => 17179869192
  | 1 => 17179879832
  | 2 => 17179890320
  | 3 => 17179900656
  | 4 => 17179911160
  | 5 => 17179921632
  | 6 => 17179932944
  | 7 => 17179943280
  | 8 => 17179953704
  | 9 => 17179964208
  | 10 => 17179974544
  | _ => 17179984880
private abbrev pvIx : LeanSVM.ByteSlice := ⟨17179984888, 9⟩
private abbrev pvPid : Ptr := 17179984897
private def pvAccs : Accs :=
  ⟨pvAcc 0, pvAcc 1, pvAcc 2, pvAcc 3, pvAcc 4, pvAcc 5, pvAcc 6, pvAcc 7, pvAcc 8, pvAcc 9, pvAcc 10⟩
private theorem ins0_coreFacts_txAlloc :
    (insState 0).txDataAllocated ≤ MAX_TX_DATA_ALLOC := by
  decide +kernel

private theorem ins0_coreFacts_mems :
    ∀ a ∈ [(insAcc 0 3), (insAcc 0 4), (insAcc 0 0), (insAcc 0 5), (insAcc 0 6), (insAcc 0 7), (insAcc 0 8)],
    inAccMem a 88 := by
  simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
  decide +kernel

private theorem ins0_coreFacts_nodup :
    ([(insAcc 0 3), (insAcc 0 4), (insAcc 0 0), (insAcc 0 5), (insAcc 0 6), (insAcc 0 7), (insAcc 0 8)].map
    (accKey (insState 0))).Nodup := by
  decide +kernel

private theorem ins0_coreFacts_lens :
    ∀ a ∈ [(insAcc 0 3), (insAcc 0 4), (insAcc 0 0), (insAcc 0 5), (insAcc 0 6), (insAcc 0 7), (insAcc 0 8)],
    a.dataPtr.toNat + ((insState 0).readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat
    < 2 ^ 64 ∧ (insState 0).readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN := by
  simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
  decide +kernel

private theorem ins0_coreFacts_slotsDisj :
    ([(insAcc 0 3), (insAcc 0 4), (insAcc 0 0), (insAcc 0 5), (insAcc 0 6), (insAcc 0 7), (insAcc 0 8)]).Pairwise
    fun a b => a.toNat + 88 + ((insState 0).readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨ b.toNat + 88 +
    ((insState 0).readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat := by
  decide +kernel

private theorem ins0_coreFacts_dexOwn :
    accOwner (insState 0) (insAcc 0 3) = accKey (insState 0) (insAcc 0 9) := by
  decide +kernel

private theorem ins0_coreFacts_dexLen :
    (insState 0).readU64 ((insAcc 0 3) + ABI.accDataLenOffset) = DexOff.size := by
  decide +kernel

private theorem ins0_coreFacts_dexMagic :
    (insState 0).readU32 (AccountView.dataPtr (insAcc 0 3) + DexOff.magic) = MAGIC_DEX := by
  decide +kernel

private theorem ins0_coreFacts_dexMint :
    accKey (insState 0) (insAcc 0 6) = readPubkey (insState 0) (AccountView.dataPtr (insAcc 0 3) +
    DexOff.quoteMint) := by
  decide +kernel

private theorem ins0_coreFacts_dexVault :
    accKey (insState 0) (insAcc 0 7) = readPubkey (insState 0) (AccountView.dataPtr (insAcc 0 3) +
    DexOff.vaultPda) := by
  decide +kernel

private theorem ins0_coreFacts_mktOwn :
    accOwner (insState 0) (insAcc 0 4) = accKey (insState 0) (insAcc 0 9) := by
  decide +kernel

private theorem ins0_coreFacts_mktLen :
    (insState 0).readU64 ((insAcc 0 4) + ABI.accDataLenOffset) = MktOff.size := by
  decide +kernel

private theorem ins0_coreFacts_mktMagic :
    (insState 0).readU32 (AccountView.dataPtr (insAcc 0 4) + MktOff.magic) = MAGIC_MARKET := by
  decide +kernel

private theorem ins0_coreFacts_mktDex :
    accKey (insState 0) (insAcc 0 3) = readPubkey (insState 0) (AccountView.dataPtr (insAcc 0 4) + MktOff.dex) := by
  decide +kernel

private theorem ins0_coreFacts_authNZ :
    readPubkey (insState 0) (AccountView.dataPtr (insAcc 0 4) + poolAuthOff 0) ≠ Pubkey.zero := by
  decide +kernel

private theorem ins0_coreFacts_authEq :
    accKey (insState 0) (insAcc 0 0) = readPubkey (insState 0) (AccountView.dataPtr (insAcc 0 4) + poolAuthOff 0) := by
  decide +kernel

private theorem ins0_coreFacts_amtPos :
    (1 : UInt64) > 0 := by
  decide +kernel

private theorem ins0_coreFacts_cashGe :
    (1 : UInt64).toNat ≤ ((insState 0).readU64 (AccountView.dataPtr (insAcc 0 4) + poolCashOff 0)).toNat := by
  decide +kernel

private theorem ins0_coreFacts_totGe :
    (1 : UInt64).toNat ≤ ((insState 0).readU64 (AccountView.dataPtr (insAcc 0 3) + (if 0 == 0 then
    DexOff.totalInsurance else
    DexOff.totalBuffer))).toNat := by
  decide +kernel

private theorem ins0_coreFacts_vBalGe :
    (1 : UInt64).toNat ≤ ((insState 0).readU64 (AccountView.dataPtr (insAcc 0 3) + DexOff.vaultBalance)).toNat := by
  decide +kernel

private theorem ins0_coreFacts_tokId :
    accKey (insState 0) (insAcc 0 8) = splTokenProgId := by
  decide +kernel

private theorem ins0_coreFacts_vaultSz :
    (insState 0).readU64 ((insAcc 0 7) + ABI.accDataLenOffset) = 165 := by
  decide +kernel

private theorem ins0_coreFacts_mintSz :
    (insState 0).readU64 ((insAcc 0 6) + ABI.accDataLenOffset) = 82 := by
  decide +kernel

private theorem ins0_coreFacts_destSz :
    (insState 0).readU64 ((insAcc 0 5) + ABI.accDataLenOffset) = 165 := by
  decide +kernel

private theorem ins0_coreFacts_vaultOwn :
    accOwner (insState 0) (insAcc 0 7) = splTokenProgId := by
  decide +kernel

private theorem ins0_coreFacts_mintOwn :
    accOwner (insState 0) (insAcc 0 6) = splTokenProgId := by
  decide +kernel

private theorem ins0_coreFacts_destOwn :
    accOwner (insState 0) (insAcc 0 5) = splTokenProgId := by
  decide +kernel

private theorem ins0_coreFacts_mintInit :
    (insState 0).mem (AccountView.dataPtr (insAcc 0 6) + 45) = 1 := by
  decide +kernel

private theorem ins0_coreFacts_mintDec :
    (insState 0).mem (AccountView.dataPtr (insAcc 0 6) + 44) = (insState 0).mem (AccountView.dataPtr (insAcc 0 3)
    + DexOff.decimals) := by
  decide +kernel

private theorem ins0_coreFacts_vaultInit :
    (insState 0).mem (AccountView.dataPtr (insAcc 0 7) + 108) = 1 := by
  decide +kernel

private theorem ins0_coreFacts_destInit :
    (insState 0).mem (AccountView.dataPtr (insAcc 0 5) + 108) = 1 := by
  decide +kernel

private theorem ins0_coreFacts_vaultMint :
    readPubkey (insState 0) (AccountView.dataPtr (insAcc 0 7)) = accKey (insState 0) (insAcc 0 6) := by
  decide +kernel

private theorem ins0_coreFacts_destMint :
    readPubkey (insState 0) (AccountView.dataPtr (insAcc 0 5)) = accKey (insState 0) (insAcc 0 6) := by
  decide +kernel

private theorem ins0_coreFacts_vaultNN :
    (insState 0).readU32 (AccountView.dataPtr (insAcc 0 7) + 109) = 0 := by
  decide +kernel

private theorem ins0_coreFacts_destNN :
    (insState 0).readU32 (AccountView.dataPtr (insAcc 0 5) + 109) = 0 := by
  decide +kernel

private theorem ins0_coreFacts_vaultAuth :
    readPubkey (insState 0) (AccountView.dataPtr (insAcc 0 7) + 32) = accKey (insState 0) (insAcc 0 7) := by
  decide +kernel

private theorem ins0_coreFacts_noDel :
    (insState 0).readU32 (AccountView.dataPtr (insAcc 0 7) + 72) ≠ 1 ∨ readPubkey (insState 0)
    (AccountView.dataPtr (insAcc 0 7) + 76) ≠ accKey (insState 0) (insAcc 0 7) := by
  decide +kernel

private theorem ins0_coreFacts_debit :
    (1 : UInt64).toNat ≤ (splBalance (insState 0) (insAcc 0 7)).toNat := by
  decide +kernel

private theorem ins0_coreFacts_credit :
    (splBalance (insState 0) (insAcc 0 5)).toNat + (1 : UInt64).toNat < 2 ^ 64 := by
  decide +kernel

private theorem ins0_coreFacts_pda :
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey (insState 0) (insAcc 0 3)) ((insState 0).mem
    (AccountView.dataPtr (insAcc 0 3) + DexOff.vaultBump))) (pubkeyToBytes (accKey (insState 0) (insAcc 0 9))) =
    pubkeyToBytes (accKey (insState 0) (insAcc 0 7)) := by
  decide +kernel

private theorem ins0_coreFacts_offCurve :
    ConcreteIsOffCurvePda (accKey (insState 0) (insAcc 0 7)) := by
  decide +kernel

private theorem ins0_coreFacts : CorePoolCpiPremises 0 (insState 0) (insAcc 0 9) (insAcc 0 3) (insAcc 0 4)
    (insAcc 0 0) (insAcc 0 5) (insAcc 0 6) (insAcc 0 7) (insAcc 0 8) 1 := by
  exact {
    txAlloc := ins0_coreFacts_txAlloc
    mems := ins0_coreFacts_mems
    nodup := ins0_coreFacts_nodup
    lens := ins0_coreFacts_lens
    slotsDisj := ins0_coreFacts_slotsDisj
    dexOwn := ins0_coreFacts_dexOwn
    dexLen := ins0_coreFacts_dexLen
    dexMagic := ins0_coreFacts_dexMagic
    dexMint := ins0_coreFacts_dexMint
    dexVault := ins0_coreFacts_dexVault
    mktOwn := ins0_coreFacts_mktOwn
    mktLen := ins0_coreFacts_mktLen
    mktMagic := ins0_coreFacts_mktMagic
    mktDex := ins0_coreFacts_mktDex
    authNZ := ins0_coreFacts_authNZ
    authEq := ins0_coreFacts_authEq
    amtPos := ins0_coreFacts_amtPos
    cashGe := ins0_coreFacts_cashGe
    totGe := ins0_coreFacts_totGe
    vBalGe := ins0_coreFacts_vBalGe
    tokId := ins0_coreFacts_tokId
    vaultSz := ins0_coreFacts_vaultSz
    mintSz := ins0_coreFacts_mintSz
    destSz := ins0_coreFacts_destSz
    vaultOwn := ins0_coreFacts_vaultOwn
    mintOwn := ins0_coreFacts_mintOwn
    destOwn := ins0_coreFacts_destOwn
    mintInit := ins0_coreFacts_mintInit
    mintDec := ins0_coreFacts_mintDec
    vaultInit := ins0_coreFacts_vaultInit
    destInit := ins0_coreFacts_destInit
    vaultMint := ins0_coreFacts_vaultMint
    destMint := ins0_coreFacts_destMint
    vaultNN := ins0_coreFacts_vaultNN
    destNN := ins0_coreFacts_destNN
    vaultAuth := ins0_coreFacts_vaultAuth
    noDel := ins0_coreFacts_noDel
    debit := ins0_coreFacts_debit
    credit := ins0_coreFacts_credit
    pda := ins0_coreFacts_pda
    offCurve := ins0_coreFacts_offCurve
  }

private theorem ins1_coreFacts_txAlloc :
    (insState 1).txDataAllocated ≤ MAX_TX_DATA_ALLOC := by
  decide +kernel

private theorem ins1_coreFacts_mems :
    ∀ a ∈ [(insAcc 1 3), (insAcc 1 4), (insAcc 1 0), (insAcc 1 5), (insAcc 1 6), (insAcc 1 7), (insAcc 1 8)],
    inAccMem a 88 := by
  simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
  decide +kernel

private theorem ins1_coreFacts_nodup :
    ([(insAcc 1 3), (insAcc 1 4), (insAcc 1 0), (insAcc 1 5), (insAcc 1 6), (insAcc 1 7), (insAcc 1 8)].map
    (accKey (insState 1))).Nodup := by
  decide +kernel

private theorem ins1_coreFacts_lens :
    ∀ a ∈ [(insAcc 1 3), (insAcc 1 4), (insAcc 1 0), (insAcc 1 5), (insAcc 1 6), (insAcc 1 7), (insAcc 1 8)],
    a.dataPtr.toNat + ((insState 1).readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat
    < 2 ^ 64 ∧ (insState 1).readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN := by
  simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
  decide +kernel

private theorem ins1_coreFacts_slotsDisj :
    ([(insAcc 1 3), (insAcc 1 4), (insAcc 1 0), (insAcc 1 5), (insAcc 1 6), (insAcc 1 7), (insAcc 1 8)]).Pairwise
    fun a b => a.toNat + 88 + ((insState 1).readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨ b.toNat + 88 +
    ((insState 1).readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat := by
  decide +kernel

private theorem ins1_coreFacts_dexOwn :
    accOwner (insState 1) (insAcc 1 3) = accKey (insState 1) (insAcc 1 9) := by
  decide +kernel

private theorem ins1_coreFacts_dexLen :
    (insState 1).readU64 ((insAcc 1 3) + ABI.accDataLenOffset) = DexOff.size := by
  decide +kernel

private theorem ins1_coreFacts_dexMagic :
    (insState 1).readU32 (AccountView.dataPtr (insAcc 1 3) + DexOff.magic) = MAGIC_DEX := by
  decide +kernel

private theorem ins1_coreFacts_dexMint :
    accKey (insState 1) (insAcc 1 6) = readPubkey (insState 1) (AccountView.dataPtr (insAcc 1 3) +
    DexOff.quoteMint) := by
  decide +kernel

private theorem ins1_coreFacts_dexVault :
    accKey (insState 1) (insAcc 1 7) = readPubkey (insState 1) (AccountView.dataPtr (insAcc 1 3) +
    DexOff.vaultPda) := by
  decide +kernel

private theorem ins1_coreFacts_mktOwn :
    accOwner (insState 1) (insAcc 1 4) = accKey (insState 1) (insAcc 1 9) := by
  decide +kernel

private theorem ins1_coreFacts_mktLen :
    (insState 1).readU64 ((insAcc 1 4) + ABI.accDataLenOffset) = MktOff.size := by
  decide +kernel

private theorem ins1_coreFacts_mktMagic :
    (insState 1).readU32 (AccountView.dataPtr (insAcc 1 4) + MktOff.magic) = MAGIC_MARKET := by
  decide +kernel

private theorem ins1_coreFacts_mktDex :
    accKey (insState 1) (insAcc 1 3) = readPubkey (insState 1) (AccountView.dataPtr (insAcc 1 4) + MktOff.dex) := by
  decide +kernel

private theorem ins1_coreFacts_authNZ :
    readPubkey (insState 1) (AccountView.dataPtr (insAcc 1 4) + poolAuthOff 1) ≠ Pubkey.zero := by
  decide +kernel

private theorem ins1_coreFacts_authEq :
    accKey (insState 1) (insAcc 1 0) = readPubkey (insState 1) (AccountView.dataPtr (insAcc 1 4) + poolAuthOff 1) := by
  decide +kernel

private theorem ins1_coreFacts_amtPos :
    (1 : UInt64) > 0 := by
  decide +kernel

private theorem ins1_coreFacts_cashGe :
    (1 : UInt64).toNat ≤ ((insState 1).readU64 (AccountView.dataPtr (insAcc 1 4) + poolCashOff 1)).toNat := by
  decide +kernel

private theorem ins1_coreFacts_totGe :
    (1 : UInt64).toNat ≤ ((insState 1).readU64 (AccountView.dataPtr (insAcc 1 3) + (if 1 == 0 then
    DexOff.totalInsurance else
    DexOff.totalBuffer))).toNat := by
  decide +kernel

private theorem ins1_coreFacts_vBalGe :
    (1 : UInt64).toNat ≤ ((insState 1).readU64 (AccountView.dataPtr (insAcc 1 3) + DexOff.vaultBalance)).toNat := by
  decide +kernel

private theorem ins1_coreFacts_tokId :
    accKey (insState 1) (insAcc 1 8) = splTokenProgId := by
  decide +kernel

private theorem ins1_coreFacts_vaultSz :
    (insState 1).readU64 ((insAcc 1 7) + ABI.accDataLenOffset) = 165 := by
  decide +kernel

private theorem ins1_coreFacts_mintSz :
    (insState 1).readU64 ((insAcc 1 6) + ABI.accDataLenOffset) = 82 := by
  decide +kernel

private theorem ins1_coreFacts_destSz :
    (insState 1).readU64 ((insAcc 1 5) + ABI.accDataLenOffset) = 165 := by
  decide +kernel

private theorem ins1_coreFacts_vaultOwn :
    accOwner (insState 1) (insAcc 1 7) = splTokenProgId := by
  decide +kernel

private theorem ins1_coreFacts_mintOwn :
    accOwner (insState 1) (insAcc 1 6) = splTokenProgId := by
  decide +kernel

private theorem ins1_coreFacts_destOwn :
    accOwner (insState 1) (insAcc 1 5) = splTokenProgId := by
  decide +kernel

private theorem ins1_coreFacts_mintInit :
    (insState 1).mem (AccountView.dataPtr (insAcc 1 6) + 45) = 1 := by
  decide +kernel

private theorem ins1_coreFacts_mintDec :
    (insState 1).mem (AccountView.dataPtr (insAcc 1 6) + 44) = (insState 1).mem (AccountView.dataPtr (insAcc 1 3)
    + DexOff.decimals) := by
  decide +kernel

private theorem ins1_coreFacts_vaultInit :
    (insState 1).mem (AccountView.dataPtr (insAcc 1 7) + 108) = 1 := by
  decide +kernel

private theorem ins1_coreFacts_destInit :
    (insState 1).mem (AccountView.dataPtr (insAcc 1 5) + 108) = 1 := by
  decide +kernel

private theorem ins1_coreFacts_vaultMint :
    readPubkey (insState 1) (AccountView.dataPtr (insAcc 1 7)) = accKey (insState 1) (insAcc 1 6) := by
  decide +kernel

private theorem ins1_coreFacts_destMint :
    readPubkey (insState 1) (AccountView.dataPtr (insAcc 1 5)) = accKey (insState 1) (insAcc 1 6) := by
  decide +kernel

private theorem ins1_coreFacts_vaultNN :
    (insState 1).readU32 (AccountView.dataPtr (insAcc 1 7) + 109) = 0 := by
  decide +kernel

private theorem ins1_coreFacts_destNN :
    (insState 1).readU32 (AccountView.dataPtr (insAcc 1 5) + 109) = 0 := by
  decide +kernel

private theorem ins1_coreFacts_vaultAuth :
    readPubkey (insState 1) (AccountView.dataPtr (insAcc 1 7) + 32) = accKey (insState 1) (insAcc 1 7) := by
  decide +kernel

private theorem ins1_coreFacts_noDel :
    (insState 1).readU32 (AccountView.dataPtr (insAcc 1 7) + 72) ≠ 1 ∨ readPubkey (insState 1)
    (AccountView.dataPtr (insAcc 1 7) + 76) ≠ accKey (insState 1) (insAcc 1 7) := by
  decide +kernel

private theorem ins1_coreFacts_debit :
    (1 : UInt64).toNat ≤ (splBalance (insState 1) (insAcc 1 7)).toNat := by
  decide +kernel

private theorem ins1_coreFacts_credit :
    (splBalance (insState 1) (insAcc 1 5)).toNat + (1 : UInt64).toNat < 2 ^ 64 := by
  decide +kernel

private theorem ins1_coreFacts_pda :
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey (insState 1) (insAcc 1 3)) ((insState 1).mem
    (AccountView.dataPtr (insAcc 1 3) + DexOff.vaultBump))) (pubkeyToBytes (accKey (insState 1) (insAcc 1 9))) =
    pubkeyToBytes (accKey (insState 1) (insAcc 1 7)) := by
  decide +kernel

private theorem ins1_coreFacts_offCurve :
    ConcreteIsOffCurvePda (accKey (insState 1) (insAcc 1 7)) := by
  decide +kernel

private theorem ins1_coreFacts : CorePoolCpiPremises 1 (insState 1) (insAcc 1 9) (insAcc 1 3) (insAcc 1 4)
    (insAcc 1 0) (insAcc 1 5) (insAcc 1 6) (insAcc 1 7) (insAcc 1 8) 1 := by
  exact {
    txAlloc := ins1_coreFacts_txAlloc
    mems := ins1_coreFacts_mems
    nodup := ins1_coreFacts_nodup
    lens := ins1_coreFacts_lens
    slotsDisj := ins1_coreFacts_slotsDisj
    dexOwn := ins1_coreFacts_dexOwn
    dexLen := ins1_coreFacts_dexLen
    dexMagic := ins1_coreFacts_dexMagic
    dexMint := ins1_coreFacts_dexMint
    dexVault := ins1_coreFacts_dexVault
    mktOwn := ins1_coreFacts_mktOwn
    mktLen := ins1_coreFacts_mktLen
    mktMagic := ins1_coreFacts_mktMagic
    mktDex := ins1_coreFacts_mktDex
    authNZ := ins1_coreFacts_authNZ
    authEq := ins1_coreFacts_authEq
    amtPos := ins1_coreFacts_amtPos
    cashGe := ins1_coreFacts_cashGe
    totGe := ins1_coreFacts_totGe
    vBalGe := ins1_coreFacts_vBalGe
    tokId := ins1_coreFacts_tokId
    vaultSz := ins1_coreFacts_vaultSz
    mintSz := ins1_coreFacts_mintSz
    destSz := ins1_coreFacts_destSz
    vaultOwn := ins1_coreFacts_vaultOwn
    mintOwn := ins1_coreFacts_mintOwn
    destOwn := ins1_coreFacts_destOwn
    mintInit := ins1_coreFacts_mintInit
    mintDec := ins1_coreFacts_mintDec
    vaultInit := ins1_coreFacts_vaultInit
    destInit := ins1_coreFacts_destInit
    vaultMint := ins1_coreFacts_vaultMint
    destMint := ins1_coreFacts_destMint
    vaultNN := ins1_coreFacts_vaultNN
    destNN := ins1_coreFacts_destNN
    vaultAuth := ins1_coreFacts_vaultAuth
    noDel := ins1_coreFacts_noDel
    debit := ins1_coreFacts_debit
    credit := ins1_coreFacts_credit
    pda := ins1_coreFacts_pda
    offCurve := ins1_coreFacts_offCurve
  }

private theorem pv_coreFacts_txAlloc :
    pvState.txDataAllocated ≤ MAX_TX_DATA_ALLOC := by
  decide +kernel

private theorem pv_coreFacts_mems :
    ∀ pvAccs ∈ [(pvAcc 4), (pvAcc 5), (pvAcc 6), (pvAcc 3), (pvAcc 7), (pvAcc 8), (pvAcc 9)], inAccMem pvAccs 88 := by
  simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
  decide +kernel

private theorem pv_coreFacts_nodup :
    ([(pvAcc 4), (pvAcc 5), (pvAcc 6), (pvAcc 3), (pvAcc 7), (pvAcc 8), (pvAcc 9)].map (accKey pvState)).Nodup := by
  decide +kernel

private theorem pv_coreFacts_lens :
    ∀ pvAccs ∈ [(pvAcc 4), (pvAcc 5), (pvAcc 6), (pvAcc 3), (pvAcc 7), (pvAcc 8), (pvAcc 9)], pvAccs.dataPtr.toNat
    + (pvState.readU64 (pvAccs + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
    pvState.readU64 (pvAccs + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN := by
  simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
  decide +kernel

private theorem pv_coreFacts_slotsDisj :
    ([(pvAcc 4), (pvAcc 5), (pvAcc 6), (pvAcc 3), (pvAcc 7), (pvAcc 8), (pvAcc 9)]).Pairwise fun pvAccs b =>
    pvAccs.toNat + 88 + (pvState.readU64 (pvAccs + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨ b.toNat + 88 +
    (pvState.readU64 (b + ABI.accDataLenOffset)).toNat ≤ pvAccs.toNat := by
  decide +kernel

private theorem pv_coreFacts_dexOwn :
    accOwner pvState (pvAcc 4) = accKey pvState (pvAcc 10) := by
  decide +kernel

private theorem pv_coreFacts_dexLen :
    pvState.readU64 ((pvAcc 4) + ABI.accDataLenOffset) = DexOff.size := by
  decide +kernel

private theorem pv_coreFacts_dexMagic :
    pvState.readU32 (AccountView.dataPtr (pvAcc 4) + DexOff.magic) = MAGIC_DEX := by
  decide +kernel

private theorem pv_coreFacts_dexMint :
    accKey pvState (pvAcc 7) = readPubkey pvState (AccountView.dataPtr (pvAcc 4) + DexOff.quoteMint) := by
  decide +kernel

private theorem pv_coreFacts_dexVault :
    accKey pvState (pvAcc 8) = readPubkey pvState (AccountView.dataPtr (pvAcc 4) + DexOff.vaultPda) := by
  decide +kernel

private theorem pv_coreFacts_mktOwn :
    accOwner pvState (pvAcc 5) = accKey pvState (pvAcc 10) := by
  decide +kernel

private theorem pv_coreFacts_mktLen :
    pvState.readU64 ((pvAcc 5) + ABI.accDataLenOffset) = PflOff.size := by
  decide +kernel

private theorem pv_coreFacts_mktMagic :
    pvState.readU32 (AccountView.dataPtr (pvAcc 5) + PflOff.magic) = MAGIC_PORTFOLIO := by
  decide +kernel

private theorem pv_coreFacts_mktDex :
    accKey pvState (pvAcc 4) = readPubkey pvState (AccountView.dataPtr (pvAcc 5) + PflOff.dex) := by
  decide +kernel

private theorem pv_coreFacts_authEq :
    accKey pvState (pvAcc 6) = readPubkey pvState (AccountView.dataPtr (pvAcc 5) + PflOff.owner) := by
  decide +kernel

private theorem pv_coreFacts_amtPos :
    (1 : UInt64) > 0 := by
  decide +kernel

private theorem pv_coreFacts_capGe :
    (1 : UInt64).toNat ≤ (pvState.readU64 (AccountView.dataPtr (pvAcc 5) + PflOff.capital)).toNat := by
  decide +kernel

private theorem pv_coreFacts_totGe :
    (1 : UInt64).toNat ≤ (pvState.readU64 (AccountView.dataPtr (pvAcc 4) + DexOff.totalCapital)).toNat := by
  decide +kernel

private theorem pv_coreFacts_flat :
    ∀ j : Fin 8, pvState.mem (AccountView.dataPtr (pvAcc 5) + 144 + UInt64.ofNat j.val * 104) = 0 := by
  decide +kernel

private theorem pv_coreFacts_imZero :
    pvState.readU64 (AccountView.dataPtr (pvAcc 5) + PflOff.totalIm) = 0 := by
  decide +kernel

private theorem pv_coreFacts_lockedZero :
    pvState.readU64 (AccountView.dataPtr (pvAcc 5) + PflOff.totalLockedMm) = 0 := by
  decide +kernel

private theorem pv_coreFacts_vBalGe :
    (1 : UInt64).toNat ≤ (pvState.readU64 (AccountView.dataPtr (pvAcc 4) + DexOff.vaultBalance)).toNat := by
  decide +kernel

private theorem pv_coreFacts_tokId :
    accKey pvState (pvAcc 9) = splTokenProgId := by
  decide +kernel

private theorem pv_coreFacts_vaultSz :
    pvState.readU64 ((pvAcc 8) + ABI.accDataLenOffset) = 165 := by
  decide +kernel

private theorem pv_coreFacts_mintSz :
    pvState.readU64 ((pvAcc 7) + ABI.accDataLenOffset) = 82 := by
  decide +kernel

private theorem pv_coreFacts_destSz :
    pvState.readU64 ((pvAcc 3) + ABI.accDataLenOffset) = 165 := by
  decide +kernel

private theorem pv_coreFacts_vaultOwn :
    accOwner pvState (pvAcc 8) = splTokenProgId := by
  decide +kernel

private theorem pv_coreFacts_mintOwn :
    accOwner pvState (pvAcc 7) = splTokenProgId := by
  decide +kernel

private theorem pv_coreFacts_destOwn :
    accOwner pvState (pvAcc 3) = splTokenProgId := by
  decide +kernel

private theorem pv_coreFacts_mintInit :
    pvState.mem (AccountView.dataPtr (pvAcc 7) + 45) = 1 := by
  decide +kernel

private theorem pv_coreFacts_mintDec :
    pvState.mem (AccountView.dataPtr (pvAcc 7) + 44) = pvState.mem (AccountView.dataPtr (pvAcc 4) +
    DexOff.decimals) := by
  decide +kernel

private theorem pv_coreFacts_vaultInit :
    pvState.mem (AccountView.dataPtr (pvAcc 8) + 108) = 1 := by
  decide +kernel

private theorem pv_coreFacts_destInit :
    pvState.mem (AccountView.dataPtr (pvAcc 3) + 108) = 1 := by
  decide +kernel

private theorem pv_coreFacts_vaultMint :
    readPubkey pvState (AccountView.dataPtr (pvAcc 8)) = accKey pvState (pvAcc 7) := by
  decide +kernel

private theorem pv_coreFacts_destMint :
    readPubkey pvState (AccountView.dataPtr (pvAcc 3)) = accKey pvState (pvAcc 7) := by
  decide +kernel

private theorem pv_coreFacts_vaultNN :
    pvState.readU32 (AccountView.dataPtr (pvAcc 8) + 109) = 0 := by
  decide +kernel

private theorem pv_coreFacts_destNN :
    pvState.readU32 (AccountView.dataPtr (pvAcc 3) + 109) = 0 := by
  decide +kernel

private theorem pv_coreFacts_vaultAuth :
    readPubkey pvState (AccountView.dataPtr (pvAcc 8) + 32) = accKey pvState (pvAcc 8) := by
  decide +kernel

private theorem pv_coreFacts_noDel :
    pvState.readU32 (AccountView.dataPtr (pvAcc 8) + 72) ≠ 1 ∨ readPubkey pvState (AccountView.dataPtr (pvAcc 8) +
    76) ≠ accKey pvState (pvAcc 8) := by
  decide +kernel

private theorem pv_coreFacts_debit :
    (1 : UInt64).toNat ≤ (splBalance pvState (pvAcc 8)).toNat := by
  decide +kernel

private theorem pv_coreFacts_credit :
    (splBalance pvState (pvAcc 3)).toNat + (1 : UInt64).toNat < 2 ^ 64 := by
  decide +kernel

private theorem pv_coreFacts_pda :
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey pvState (pvAcc 4)) (pvState.mem (AccountView.dataPtr (pvAcc 4)
    + DexOff.vaultBump))) (pubkeyToBytes (accKey pvState (pvAcc 10))) = pubkeyToBytes (accKey pvState (pvAcc 8)) := by
  decide +kernel

private theorem pv_coreFacts_offCurve :
    ConcreteIsOffCurvePda (accKey pvState (pvAcc 8)) := by
  decide +kernel

private theorem pv_coreFacts : CoreVaultCpiPremises pvState (pvAcc 10) (pvAcc 4) (pvAcc 5) (pvAcc 6) (pvAcc 3)
    (pvAcc 7) (pvAcc 8) (pvAcc 9) 1 := by
  exact {
    txAlloc := pv_coreFacts_txAlloc
    mems := pv_coreFacts_mems
    nodup := pv_coreFacts_nodup
    lens := pv_coreFacts_lens
    slotsDisj := pv_coreFacts_slotsDisj
    dexOwn := pv_coreFacts_dexOwn
    dexLen := pv_coreFacts_dexLen
    dexMagic := pv_coreFacts_dexMagic
    dexMint := pv_coreFacts_dexMint
    dexVault := pv_coreFacts_dexVault
    mktOwn := pv_coreFacts_mktOwn
    mktLen := pv_coreFacts_mktLen
    mktMagic := pv_coreFacts_mktMagic
    mktDex := pv_coreFacts_mktDex
    authEq := pv_coreFacts_authEq
    amtPos := pv_coreFacts_amtPos
    capGe := pv_coreFacts_capGe
    totGe := pv_coreFacts_totGe
    flat := pv_coreFacts_flat
    imZero := pv_coreFacts_imZero
    lockedZero := pv_coreFacts_lockedZero
    vBalGe := pv_coreFacts_vBalGe
    tokId := pv_coreFacts_tokId
    vaultSz := pv_coreFacts_vaultSz
    mintSz := pv_coreFacts_mintSz
    destSz := pv_coreFacts_destSz
    vaultOwn := pv_coreFacts_vaultOwn
    mintOwn := pv_coreFacts_mintOwn
    destOwn := pv_coreFacts_destOwn
    mintInit := pv_coreFacts_mintInit
    mintDec := pv_coreFacts_mintDec
    vaultInit := pv_coreFacts_vaultInit
    destInit := pv_coreFacts_destInit
    vaultMint := pv_coreFacts_vaultMint
    destMint := pv_coreFacts_destMint
    vaultNN := pv_coreFacts_vaultNN
    destNN := pv_coreFacts_destNN
    vaultAuth := pv_coreFacts_vaultAuth
    noDel := pv_coreFacts_noDel
    debit := pv_coreFacts_debit
    credit := pv_coreFacts_credit
    pda := pv_coreFacts_pda
    offCurve := pv_coreFacts_offCurve
  }

private theorem ins0_valid : ValidSerializedInput (insState 0) ACC_MEM_LO (fixtureSpecs (insAccounts 0)) 9 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  intro k hk
  have allSlots : ∀ j : Fin 10, ValidAccSlot (insState 0) (accPtr ACC_MEM_LO (fixtureSpecs (insAccounts 0)) j.val)
      ((fixtureSpecs (insAccounts 0))[j.val]'(by exact j.isLt)) := by decide +kernel
  exact allSlots ⟨k, hk⟩

private theorem ins1_valid : ValidSerializedInput (insState 1) ACC_MEM_LO (fixtureSpecs (insAccounts 1)) 9 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  intro k hk
  have allSlots : ∀ j : Fin 10, ValidAccSlot (insState 1) (accPtr ACC_MEM_LO (fixtureSpecs (insAccounts 1)) j.val)
      ((fixtureSpecs (insAccounts 1))[j.val]'(by exact j.isLt)) := by decide +kernel
  exact allSlots ⟨k, hk⟩

private theorem pv_valid : ValidSerializedInput (pvState) ACC_MEM_LO (fixtureSpecs (pvAccounts)) 9 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  intro k hk
  have allSlots : ∀ j : Fin 11, ValidAccSlot (pvState) (accPtr ACC_MEM_LO (fixtureSpecs (pvAccounts)) j.val)
      ((fixtureSpecs (pvAccounts))[j.val]'(by exact j.isLt)) := by decide +kernel
  exact allSlots ⟨k, hk⟩

private theorem ins0_parsed_parse :
    Input.parseIxOnly ACC_MEM_LO (insState 0) = .ok (10, (insAcc 0 0), (insIx 0), (insPid 0)) (insState 0) := by
  exact ins0_valid.parseIxOnly_valid

private theorem ins0_parsed_ok :
    (decide (10 ≥ 10) && decide ((insIx 0).len ≥ 9)) = true := by
  decide +kernel

private theorem ins0_parsed_c1 :
    AccountView.nextCursor (insAcc 0 0) (insState 0) = .ok (insAcc 0 1) (insState 0) := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem ins0_parsed_c2 :
    AccountView.nextCursor (insAcc 0 1) (insState 0) = .ok (insAcc 0 2) (insState 0) := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem ins0_parsed_c3 :
    AccountView.nextCursor (insAcc 0 2) (insState 0) = .ok (insAcc 0 3) (insState 0) := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem ins0_parsed_c4 :
    AccountView.nextCursor (insAcc 0 3) (insState 0) = .ok (insAcc 0 4) (insState 0) := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem ins0_parsed_c5 :
    AccountView.nextCursor (insAcc 0 4) (insState 0) = .ok (insAcc 0 5) (insState 0) := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem ins0_parsed_c6 :
    AccountView.nextCursor (insAcc 0 5) (insState 0) = .ok (insAcc 0 6) (insState 0) := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem ins0_parsed_c7 :
    AccountView.nextCursor (insAcc 0 6) (insState 0) = .ok (insAcc 0 7) (insState 0) := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem ins0_parsed_c8 :
    AccountView.nextCursor (insAcc 0 7) (insState 0) = .ok (insAcc 0 8) (insState 0) := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem ins0_parsed_c9 :
    AccountView.nextCursor (insAcc 0 8) (insState 0) = .ok (insAcc 0 9) (insState 0) := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem ins0_parsed : Parsed10 (insState 0) ACC_MEM_LO 10
    (insAcc 0 0) (insAcc 0 1) (insAcc 0 2) (insAcc 0 3) (insAcc 0 4)
    (insAcc 0 5) (insAcc 0 6) (insAcc 0 7) (insAcc 0 8) (insAcc 0 9)
    (insPid 0) (insIx 0) := by
  exact {
    parse := ins0_parsed_parse
    ok := ins0_parsed_ok
    c1 := ins0_parsed_c1
    c2 := ins0_parsed_c2
    c3 := ins0_parsed_c3
    c4 := ins0_parsed_c4
    c5 := ins0_parsed_c5
    c6 := ins0_parsed_c6
    c7 := ins0_parsed_c7
    c8 := ins0_parsed_c8
    c9 := ins0_parsed_c9
  }

private theorem ins1_parsed_parse :
    Input.parseIxOnly ACC_MEM_LO (insState 1) = .ok (10, (insAcc 1 0), (insIx 1), (insPid 1)) (insState 1) := by
  exact ins1_valid.parseIxOnly_valid

private theorem ins1_parsed_ok :
    (decide (10 ≥ 10) && decide ((insIx 1).len ≥ 9)) = true := by
  decide +kernel

private theorem ins1_parsed_c1 :
    AccountView.nextCursor (insAcc 1 0) (insState 1) = .ok (insAcc 1 1) (insState 1) := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem ins1_parsed_c2 :
    AccountView.nextCursor (insAcc 1 1) (insState 1) = .ok (insAcc 1 2) (insState 1) := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem ins1_parsed_c3 :
    AccountView.nextCursor (insAcc 1 2) (insState 1) = .ok (insAcc 1 3) (insState 1) := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem ins1_parsed_c4 :
    AccountView.nextCursor (insAcc 1 3) (insState 1) = .ok (insAcc 1 4) (insState 1) := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem ins1_parsed_c5 :
    AccountView.nextCursor (insAcc 1 4) (insState 1) = .ok (insAcc 1 5) (insState 1) := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem ins1_parsed_c6 :
    AccountView.nextCursor (insAcc 1 5) (insState 1) = .ok (insAcc 1 6) (insState 1) := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem ins1_parsed_c7 :
    AccountView.nextCursor (insAcc 1 6) (insState 1) = .ok (insAcc 1 7) (insState 1) := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem ins1_parsed_c8 :
    AccountView.nextCursor (insAcc 1 7) (insState 1) = .ok (insAcc 1 8) (insState 1) := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem ins1_parsed_c9 :
    AccountView.nextCursor (insAcc 1 8) (insState 1) = .ok (insAcc 1 9) (insState 1) := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem ins1_parsed : Parsed10 (insState 1) ACC_MEM_LO 10
    (insAcc 1 0) (insAcc 1 1) (insAcc 1 2) (insAcc 1 3) (insAcc 1 4)
    (insAcc 1 5) (insAcc 1 6) (insAcc 1 7) (insAcc 1 8) (insAcc 1 9)
    (insPid 1) (insIx 1) := by
  exact {
    parse := ins1_parsed_parse
    ok := ins1_parsed_ok
    c1 := ins1_parsed_c1
    c2 := ins1_parsed_c2
    c3 := ins1_parsed_c3
    c4 := ins1_parsed_c4
    c5 := ins1_parsed_c5
    c6 := ins1_parsed_c6
    c7 := ins1_parsed_c7
    c8 := ins1_parsed_c8
    c9 := ins1_parsed_c9
  }

private theorem ins0_guards_nd :
    ∀ a ∈ [(insAcc 0 0), (insAcc 0 1), (insAcc 0 2), (insAcc 0 3), (insAcc 0 4), (insAcc 0 5), (insAcc 0 6),
    (insAcc 0 7), (insAcc 0 8), (insAcc 0 9)], InsuranceModule.requireNonDup a (insState 0) = .ok () (insState 0) := by
  intro a ha
  apply (requireNonDup_ok_iff ..).mpr
  refine ⟨?_, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem ins0_guards_poolW :
    ((insState 0).readU8 ((insAcc 0 0) + ABI.accIsWritableOffset) != 0) = true := by
  decide +kernel

private theorem ins0_guards_recW :
    ((insState 0).readU8 ((insAcc 0 1) + ABI.accIsWritableOffset) != 0) = true := by
  decide +kernel

private theorem ins0_guards_ownerS :
    ((insState 0).readU8 ((insAcc 0 2) + ABI.accIsSignerOffset) != 0) = true := by
  decide +kernel

private theorem ins0_guards_poolOwn :
    readPubkey (insState 0) (AccountView.ownerPtr (insAcc 0 0)) = readPubkey (insState 0) (insPid 0) := by
  decide +kernel

private theorem ins0_guards_poolLen :
    InsPoolOff.size ≤ (insState 0).readU64 ((insAcc 0 0) + ABI.accDataLenOffset) := by
  decide +kernel

private theorem ins0_guards_poolMag :
    (insState 0).readU32 (AccountView.dataPtr (insAcc 0 0) + InsPoolOff.magic) = MAGIC_INS_POOL := by
  decide +kernel

private theorem ins0_guards_percKey :
    readPubkey (insState 0) (AccountView.keyPtr (insAcc 0 9)) = readPubkey (insState 0) (AccountView.dataPtr
    (insAcc 0 0) + InsPoolOff.percolatorProg) := by
  decide +kernel

private theorem ins0_guards_dexKey :
    readPubkey (insState 0) (AccountView.keyPtr (insAcc 0 3)) = readPubkey (insState 0) (AccountView.dataPtr
    (insAcc 0 0) + InsPoolOff.dex) := by
  decide +kernel

private theorem ins0_guards_mktKey :
    readPubkey (insState 0) (AccountView.keyPtr (insAcc 0 4)) = readPubkey (insState 0) (AccountView.dataPtr
    (insAcc 0 0) + InsPoolOff.market) := by
  decide +kernel

private theorem ins0_guards_mintKey :
    readPubkey (insState 0) (AccountView.keyPtr (insAcc 0 6)) = readPubkey (insState 0) (AccountView.dataPtr
    (insAcc 0 0) + InsPoolOff.quoteMint) := by
  decide +kernel

private theorem ins0_guards_recOwn :
    readPubkey (insState 0) (AccountView.ownerPtr (insAcc 0 1)) = readPubkey (insState 0) (insPid 0) := by
  decide +kernel

private theorem ins0_guards_recLen :
    (insState 0).readU64 ((insAcc 0 1) + ABI.accDataLenOffset) = InsRecOff.size := by
  decide +kernel

private theorem ins0_guards_recMag :
    (insState 0).readU32 (AccountView.dataPtr (insAcc 0 1) + InsRecOff.magic) = MAGIC_INS_RECPT := by
  decide +kernel

private theorem ins0_guards_recPool :
    readPubkey (insState 0) (AccountView.dataPtr (insAcc 0 1) + InsRecOff.pool) = readPubkey (insState 0)
    (AccountView.keyPtr (insAcc 0 0)) := by
  decide +kernel

private theorem ins0_guards_recOwner :
    readPubkey (insState 0) (AccountView.dataPtr (insAcc 0 1) + InsRecOff.owner) = readPubkey (insState 0)
    (AccountView.keyPtr (insAcc 0 2)) := by
  decide +kernel

private theorem ins0_guards_burnPos :
    0 < (insState 0).readU64 ((insIx 0).ptr + 1) := by
  decide +kernel

private theorem ins0_guards_curLeTot :
    (insState 0).readU64 (AccountView.dataPtr (insAcc 0 1) + InsRecOff.shares) ≤ (insState 0).readU64
    (AccountView.dataPtr (insAcc 0 0) + InsPoolOff.totalShares) := by
  decide +kernel

private theorem ins0_guards_burnLeCur :
    (insState 0).readU64 ((insIx 0).ptr + 1) ≤ (insState 0).readU64 (AccountView.dataPtr (insAcc 0 1) +
    InsRecOff.shares) := by
  decide +kernel

private theorem ins0_guards_totPos :
    0 < (insState 0).readU64 (AccountView.dataPtr (insAcc 0 0) + InsPoolOff.totalShares) := by
  decide +kernel

private theorem ins0_guards : WdGuards (insState 0)
    (insAcc 0 0) (insAcc 0 1) (insAcc 0 2) (insAcc 0 3) (insAcc 0 4)
    (insAcc 0 5) (insAcc 0 6) (insAcc 0 7) (insAcc 0 8) (insAcc 0 9)
    (insPid 0) (insIx 0) := by
  exact {
    nd := ins0_guards_nd
    poolW := ins0_guards_poolW
    recW := ins0_guards_recW
    ownerS := ins0_guards_ownerS
    poolOwn := ins0_guards_poolOwn
    poolLen := ins0_guards_poolLen
    poolMag := ins0_guards_poolMag
    percKey := ins0_guards_percKey
    dexKey := ins0_guards_dexKey
    mktKey := ins0_guards_mktKey
    mintKey := ins0_guards_mintKey
    recOwn := ins0_guards_recOwn
    recLen := ins0_guards_recLen
    recMag := ins0_guards_recMag
    recPool := ins0_guards_recPool
    recOwner := ins0_guards_recOwner
    burnPos := ins0_guards_burnPos
    curLeTot := ins0_guards_curLeTot
    burnLeCur := ins0_guards_burnLeCur
    totPos := ins0_guards_totPos
  }

private theorem ins1_guards_nd :
    ∀ a ∈ [(insAcc 1 0), (insAcc 1 1), (insAcc 1 2), (insAcc 1 3), (insAcc 1 4), (insAcc 1 5), (insAcc 1 6),
    (insAcc 1 7), (insAcc 1 8), (insAcc 1 9)], InsuranceModule.requireNonDup a (insState 1) = .ok () (insState 1) := by
  intro a ha
  apply (requireNonDup_ok_iff ..).mpr
  refine ⟨?_, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem ins1_guards_poolW :
    ((insState 1).readU8 ((insAcc 1 0) + ABI.accIsWritableOffset) != 0) = true := by
  decide +kernel

private theorem ins1_guards_recW :
    ((insState 1).readU8 ((insAcc 1 1) + ABI.accIsWritableOffset) != 0) = true := by
  decide +kernel

private theorem ins1_guards_ownerS :
    ((insState 1).readU8 ((insAcc 1 2) + ABI.accIsSignerOffset) != 0) = true := by
  decide +kernel

private theorem ins1_guards_poolOwn :
    readPubkey (insState 1) (AccountView.ownerPtr (insAcc 1 0)) = readPubkey (insState 1) (insPid 1) := by
  decide +kernel

private theorem ins1_guards_poolLen :
    InsPoolOff.size ≤ (insState 1).readU64 ((insAcc 1 0) + ABI.accDataLenOffset) := by
  decide +kernel

private theorem ins1_guards_poolMag :
    (insState 1).readU32 (AccountView.dataPtr (insAcc 1 0) + InsPoolOff.magic) = MAGIC_INS_POOL := by
  decide +kernel

private theorem ins1_guards_percKey :
    readPubkey (insState 1) (AccountView.keyPtr (insAcc 1 9)) = readPubkey (insState 1) (AccountView.dataPtr
    (insAcc 1 0) + InsPoolOff.percolatorProg) := by
  decide +kernel

private theorem ins1_guards_dexKey :
    readPubkey (insState 1) (AccountView.keyPtr (insAcc 1 3)) = readPubkey (insState 1) (AccountView.dataPtr
    (insAcc 1 0) + InsPoolOff.dex) := by
  decide +kernel

private theorem ins1_guards_mktKey :
    readPubkey (insState 1) (AccountView.keyPtr (insAcc 1 4)) = readPubkey (insState 1) (AccountView.dataPtr
    (insAcc 1 0) + InsPoolOff.market) := by
  decide +kernel

private theorem ins1_guards_mintKey :
    readPubkey (insState 1) (AccountView.keyPtr (insAcc 1 6)) = readPubkey (insState 1) (AccountView.dataPtr
    (insAcc 1 0) + InsPoolOff.quoteMint) := by
  decide +kernel

private theorem ins1_guards_recOwn :
    readPubkey (insState 1) (AccountView.ownerPtr (insAcc 1 1)) = readPubkey (insState 1) (insPid 1) := by
  decide +kernel

private theorem ins1_guards_recLen :
    (insState 1).readU64 ((insAcc 1 1) + ABI.accDataLenOffset) = InsRecOff.size := by
  decide +kernel

private theorem ins1_guards_recMag :
    (insState 1).readU32 (AccountView.dataPtr (insAcc 1 1) + InsRecOff.magic) = MAGIC_INS_RECPT := by
  decide +kernel

private theorem ins1_guards_recPool :
    readPubkey (insState 1) (AccountView.dataPtr (insAcc 1 1) + InsRecOff.pool) = readPubkey (insState 1)
    (AccountView.keyPtr (insAcc 1 0)) := by
  decide +kernel

private theorem ins1_guards_recOwner :
    readPubkey (insState 1) (AccountView.dataPtr (insAcc 1 1) + InsRecOff.owner) = readPubkey (insState 1)
    (AccountView.keyPtr (insAcc 1 2)) := by
  decide +kernel

private theorem ins1_guards_burnPos :
    0 < (insState 1).readU64 ((insIx 1).ptr + 1) := by
  decide +kernel

private theorem ins1_guards_curLeTot :
    (insState 1).readU64 (AccountView.dataPtr (insAcc 1 1) + InsRecOff.shares) ≤ (insState 1).readU64
    (AccountView.dataPtr (insAcc 1 0) + InsPoolOff.totalShares) := by
  decide +kernel

private theorem ins1_guards_burnLeCur :
    (insState 1).readU64 ((insIx 1).ptr + 1) ≤ (insState 1).readU64 (AccountView.dataPtr (insAcc 1 1) +
    InsRecOff.shares) := by
  decide +kernel

private theorem ins1_guards_totPos :
    0 < (insState 1).readU64 (AccountView.dataPtr (insAcc 1 0) + InsPoolOff.totalShares) := by
  decide +kernel

private theorem ins1_guards : WdGuards (insState 1)
    (insAcc 1 0) (insAcc 1 1) (insAcc 1 2) (insAcc 1 3) (insAcc 1 4)
    (insAcc 1 5) (insAcc 1 6) (insAcc 1 7) (insAcc 1 8) (insAcc 1 9)
    (insPid 1) (insIx 1) := by
  exact {
    nd := ins1_guards_nd
    poolW := ins1_guards_poolW
    recW := ins1_guards_recW
    ownerS := ins1_guards_ownerS
    poolOwn := ins1_guards_poolOwn
    poolLen := ins1_guards_poolLen
    poolMag := ins1_guards_poolMag
    percKey := ins1_guards_percKey
    dexKey := ins1_guards_dexKey
    mktKey := ins1_guards_mktKey
    mintKey := ins1_guards_mintKey
    recOwn := ins1_guards_recOwn
    recLen := ins1_guards_recLen
    recMag := ins1_guards_recMag
    recPool := ins1_guards_recPool
    recOwner := ins1_guards_recOwner
    burnPos := ins1_guards_burnPos
    curLeTot := ins1_guards_curLeTot
    burnLeCur := ins1_guards_burnLeCur
    totPos := ins1_guards_totPos
  }

private theorem ins0_initial_parsed :
    Parsed10 (insState 0) ACC_MEM_LO 10 (insAcc 0 0) (insAcc 0 1) (insAcc 0 2) (insAcc 0 3) (insAcc 0 4) (insAcc 0
    5) (insAcc 0 6) (insAcc 0 7) (insAcc 0 8) (insAcc 0 9) (insPid 0) (insIx 0) := by
  exact ins0_parsed

private theorem ins0_initial_guards :
    WdGuards (insState 0) (insAcc 0 0) (insAcc 0 1) (insAcc 0 2) (insAcc 0 3) (insAcc 0 4) (insAcc 0 5) (insAcc 0
    6) (insAcc 0 7) (insAcc 0 8) (insAcc 0 9) (insPid 0) (insIx 0) := by
  exact ins0_guards

private theorem ins0_initial_room :
    StackRoom (insState 0) (96 + 56 + 736 + 1) := by
  decide +kernel

private theorem ins0_initial_align :
    (insState 0).stackSp.toNat % 8 = 0 := by
  decide +kernel

private theorem ins0_initial_receiptMem :
    inAccMem (AccountView.dataPtr (insAcc 0 1)) 136 := by
  decide +kernel

private theorem ins0_initial_poolHdr :
    inAccMem (insAcc 0 0) 88 := by
  decide +kernel

private theorem ins0_initial_poolMem :
    inAccMem (AccountView.dataPtr (insAcc 0 0)) 168 := by
  decide +kernel

private theorem ins0_initial_cooled :
    (insState 0).readU64 (AccountView.dataPtr (insAcc 0 0) + InsPoolOff.cooldownSlots) > 0 → ((insState 0).readU64
    (AccountView.dataPtr (insAcc 0 1) + InsRecOff.lastDepositSlot)).toNat + ((insState 0).readU64
    (AccountView.dataPtr (insAcc 0 0) + InsPoolOff.cooldownSlots)).toNat < 2 ^ 64 ∧ (insState 0).readU64
    (AccountView.dataPtr (insAcc 0 1) + InsRecOff.lastDepositSlot) + (insState 0).readU64 (AccountView.dataPtr
    (insAcc 0 0) + InsPoolOff.cooldownSlots) ≤ (insState 0).slot := by
  intro h
  have zero : (insState 0).readU64 ((insAcc 0 0).dataPtr + InsPoolOff.cooldownSlots) = 0 := by decide +kernel
  rw [zero] at h
  exact (UInt64.not_lt_zero h).elim

private theorem ins0_initial_delayed :
    (insState 0).readU64 (AccountView.dataPtr (insAcc 0 0) + InsPoolOff.withdrawDelaySlots) > 0 → 0 < (insState
    0).readU64 (AccountView.dataPtr (insAcc 0 1) + InsRecOff.pendingWithdrawShares) ∧ (insState 0).readU64 ((insIx
    0).ptr + 1) ≤ (insState 0).readU64 (AccountView.dataPtr (insAcc 0 1) + InsRecOff.pendingWithdrawShares) ∧
    (insState 0).readU64 (AccountView.dataPtr (insAcc 0 1) + InsRecOff.withdrawUnlockSlot) ≤ (insState 0).slot := by
  intro h
  have zero : (insState 0).readU64 ((insAcc 0 0).dataPtr + InsPoolOff.withdrawDelaySlots) = 0 := by decide +kernel
  rw [zero] at h
  exact (UInt64.not_lt_zero h).elim

private theorem ins0_initial_mktHdr :
    inAccMem (insAcc 0 4) 88 := by
  decide +kernel

private theorem ins0_initial_mktMem :
    inAccMem (AccountView.dataPtr (insAcc 0 4)) MktOff.size.toNat := by
  decide +kernel

private theorem ins0_initial_mktPoolDisj :
    spansDisjoint (insAcc 0 4) (88 + MktOff.size) (insAcc 0 0) (88 + InsPoolOff.size) := by
  decide +kernel

private theorem ins0_initial_mktOwn :
    readPubkey (insState 0) (AccountView.ownerPtr (insAcc 0 4)) = readPubkey (insState 0) (insAcc 0 9).keyPtr := by
  decide +kernel

private theorem ins0_initial_mktLen :
    MktOff.size ≤ (insState 0).readU64 ((insAcc 0 4) + ABI.accDataLenOffset) := by
  decide +kernel

private theorem ins0_initial_mktMagic :
    (insState 0).readU32 (AccountView.dataPtr (insAcc 0 4) + MktOff.magic) = MAGIC_MARKET := by
  decide +kernel

private theorem ins0_initial_mktId :
    (insState 0).readU64 (AccountView.dataPtr (insAcc 0 4) + MktOff.marketId) = (insState 0).readU64
    (AccountView.dataPtr (insAcc 0 0) + InsPoolOff.marketId) := by
  decide +kernel

private theorem ins0_initial_mktCash :
    (insState 0).readU64 (AccountView.dataPtr (insAcc 0 4) + poolCashOff 0) = 2000 := by
  decide +kernel

private theorem ins0_initial_percMem :
    inAccMem (insAcc 0 9) 88 := by
  decide +kernel

private theorem ins0_initial_handler :
    ∃ fallback, (insState 0).cpiHandler = calleeLinkedProgramCpiHandler (accKey (insState 0) (insAcc 0 9))
    Core.dispatch fallback := by
  exact ⟨defaultCpiHandler, rfl⟩

private theorem ins0_initial_link :
    (insState 0).linkedCalleeProgs.contains (pubkeyToBytes (accKey (insState 0) (insAcc 0 9))) = true := by
  decide +kernel

private theorem ins0_initial_callerLen :
    (insState 0).callerProgramId.length = 32 := by
  decide +kernel

private theorem ins0_initial_noBase :
    (insState 0).cpiBaselineMem = none := by
  decide +kernel

private theorem ins0_initial_callerSlots :
    ∀ a ∈ [(insAcc 0 3), (insAcc 0 4), (insAcc 0 0), (insAcc 0 5), (insAcc 0 6), (insAcc 0 7), (insAcc 0 8)],
    CallerAccount (insState 0) a := by
  simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
  decide +kernel

private theorem ins0_initial_wDex :
    ((insState 0).readU8 ((insAcc 0 3) + ABI.accIsWritableOffset) != 0) = true := by
  decide +kernel

private theorem ins0_initial_wMkt :
    ((insState 0).readU8 ((insAcc 0 4) + ABI.accIsWritableOffset) != 0) = true := by
  decide +kernel

private theorem ins0_initial_wDest :
    ((insState 0).readU8 ((insAcc 0 5) + ABI.accIsWritableOffset) != 0) = true := by
  decide +kernel

private theorem ins0_initial_wVault :
    ((insState 0).readU8 ((insAcc 0 7) + ABI.accIsWritableOffset) != 0) = true := by
  decide +kernel

private theorem ins0_initial_wCallerDex :
    SplTokenSpecs.accCallerWritable (insState 0) (insAcc 0 3) = true := by
  decide +kernel

private theorem ins0_initial_wCallerMkt :
    SplTokenSpecs.accCallerWritable (insState 0) (insAcc 0 4) = true := by
  decide +kernel

private theorem ins0_initial_wCallerDest :
    SplTokenSpecs.accCallerWritable (insState 0) (insAcc 0 5) = true := by
  decide +kernel

private theorem ins0_initial_wCallerVault :
    SplTokenSpecs.accCallerWritable (insState 0) (insAcc 0 7) = true := by
  decide +kernel

private theorem ins0_initial_poolPda :
    pdaDerive (insSeedBytes (poolTag 0) (readPubkey (insState 0) (AccountView.keyPtr (insAcc 0 4))) ((insState
    0).readU64 (AccountView.dataPtr (insAcc 0 0) + InsPoolOff.cooldownSlots)) ((insState 0).readU64
    (AccountView.dataPtr (insAcc 0 0) + InsPoolOff.withdrawDelaySlots)) ((insState 0).readU8 (AccountView.dataPtr
    (insAcc 0 0) + InsPoolOff.bump))) (insState 0).callerProgramId = pubkeyToBytes (accKey (insState 0) (insAcc 0
    0)) := by
  decide +kernel

private theorem ins0_initial_poolOffCurve :
    ConcreteIsOffCurvePda (accKey (insState 0) (insAcc 0 0)) := by
  decide +kernel

private theorem ins0_initial_recOut :
    ∀ a ∈ [(insAcc 0 3), (insAcc 0 4), (insAcc 0 0), (insAcc 0 5), (insAcc 0 6), (insAcc 0 7), (insAcc 0 8)],
    (AccountView.dataPtr (insAcc 0 1)).toNat + 136 ≤ a.toNat ∨ a.dataPtr.toNat + ((insState 0).readU64 (a +
    ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ (AccountView.dataPtr (insAcc 0 1)).toNat := by
  simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
  decide +kernel

private theorem ins0_initial_poolOut :
    ∀ a ∈ [(insAcc 0 3), (insAcc 0 4), (insAcc 0 5), (insAcc 0 6), (insAcc 0 7), (insAcc 0 8)],
    (AccountView.dataPtr (insAcc 0 0) + InsPoolOff.totalShares).toNat + 8 ≤ a.toNat ∨ a.dataPtr.toNat + ((insState
    0).readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ (AccountView.dataPtr
    (insAcc 0 0) + InsPoolOff.totalShares).toNat := by
  simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
  decide +kernel

private theorem ins0_initial_percClear :
    ((AccountView.dataPtr (insAcc 0 1)).toNat + 136 ≤ (insAcc 0 9).keyPtr.toNat ∨ (insAcc 0 9).keyPtr.toNat + 32 ≤
    (AccountView.dataPtr (insAcc 0 1)).toNat) ∧ ((AccountView.dataPtr (insAcc 0 0) + InsPoolOff.totalShares).toNat
    + 8 ≤ (insAcc 0 9).keyPtr.toNat ∨ (insAcc 0 9).keyPtr.toNat + 32 ≤ (AccountView.dataPtr (insAcc 0 0) +
    InsPoolOff.totalShares).toNat) := by
  decide +kernel

private theorem ins0_initial_coreCpi :
    ∀ payout : UInt64, payout.toNat = wdPayNat (insState 0) (insIx 0) (AccountView.dataPtr (insAcc 0 0))
    (AccountView.dataPtr (insAcc 0 1)) 2000 → payout > 0 → CorePoolCpiPremises 0 (insState 0) (insAcc 0 9) (insAcc
    0 3) (insAcc 0 4) (insAcc 0 0) (insAcc 0 5) (insAcc 0 6) (insAcc 0 7) (insAcc 0 8) payout := by
  intro payout hp _
  have value : wdPayNat (insState 0) (insIx 0) (insAcc 0 0).dataPtr
      (insAcc 0 1).dataPtr 2000 = 1 := by decide +kernel
  have eq : payout = 1 := UInt64.toNat_inj.mp (hp.trans value)
  subst payout
  exact ins0_coreFacts

private theorem ins0_initial : EndToEndPoolHyps 0 (insState 0) ACC_MEM_LO 10
    (insAcc 0 0) (insAcc 0 1) (insAcc 0 2) (insAcc 0 3) (insAcc 0 4) (insAcc 0 5)
    (insAcc 0 6) (insAcc 0 7) (insAcc 0 8) (insAcc 0 9) (insPid 0) (insIx 0) 2000 := by
  exact {
    parsed := ins0_initial_parsed
    guards := ins0_initial_guards
    minOk := wdMinOk_legacy _ _ _ _ _ (by decide)
    room := ins0_initial_room
    align := ins0_initial_align
    receiptMem := ins0_initial_receiptMem
    poolHdr := ins0_initial_poolHdr
    poolMem := ins0_initial_poolMem
    cooled := ins0_initial_cooled
    delayed := ins0_initial_delayed
    mktHdr := ins0_initial_mktHdr
    mktMem := ins0_initial_mktMem
    mktPoolDisj := ins0_initial_mktPoolDisj
    mktOwn := ins0_initial_mktOwn
    mktLen := ins0_initial_mktLen
    mktMagic := ins0_initial_mktMagic
    mktId := ins0_initial_mktId
    mktCash := ins0_initial_mktCash
    percMem := ins0_initial_percMem
    handler := ins0_initial_handler
    link := ins0_initial_link
    callerLen := ins0_initial_callerLen
    noBase := ins0_initial_noBase
    callerSlots := ins0_initial_callerSlots
    wDex := ins0_initial_wDex
    wMkt := ins0_initial_wMkt
    wDest := ins0_initial_wDest
    wVault := ins0_initial_wVault
    wCallerDex := ins0_initial_wCallerDex
    wCallerMkt := ins0_initial_wCallerMkt
    wCallerDest := ins0_initial_wCallerDest
    wCallerVault := ins0_initial_wCallerVault
    poolPda := ins0_initial_poolPda
    poolOffCurve := ins0_initial_poolOffCurve
    recOut := ins0_initial_recOut
    poolOut := ins0_initial_poolOut
    percClear := ins0_initial_percClear
    coreCpi := ins0_initial_coreCpi
  }

private theorem ins1_initial_parsed :
    Parsed10 (insState 1) ACC_MEM_LO 10 (insAcc 1 0) (insAcc 1 1) (insAcc 1 2) (insAcc 1 3) (insAcc 1 4) (insAcc 1
    5) (insAcc 1 6) (insAcc 1 7) (insAcc 1 8) (insAcc 1 9) (insPid 1) (insIx 1) := by
  exact ins1_parsed

private theorem ins1_initial_guards :
    WdGuards (insState 1) (insAcc 1 0) (insAcc 1 1) (insAcc 1 2) (insAcc 1 3) (insAcc 1 4) (insAcc 1 5) (insAcc 1
    6) (insAcc 1 7) (insAcc 1 8) (insAcc 1 9) (insPid 1) (insIx 1) := by
  exact ins1_guards

private theorem ins1_initial_room :
    StackRoom (insState 1) (96 + 56 + 736 + 1) := by
  decide +kernel

private theorem ins1_initial_align :
    (insState 1).stackSp.toNat % 8 = 0 := by
  decide +kernel

private theorem ins1_initial_receiptMem :
    inAccMem (AccountView.dataPtr (insAcc 1 1)) 136 := by
  decide +kernel

private theorem ins1_initial_poolHdr :
    inAccMem (insAcc 1 0) 88 := by
  decide +kernel

private theorem ins1_initial_poolMem :
    inAccMem (AccountView.dataPtr (insAcc 1 0)) 168 := by
  decide +kernel

private theorem ins1_initial_cooled :
    (insState 1).readU64 (AccountView.dataPtr (insAcc 1 0) + InsPoolOff.cooldownSlots) > 0 → ((insState 1).readU64
    (AccountView.dataPtr (insAcc 1 1) + InsRecOff.lastDepositSlot)).toNat + ((insState 1).readU64
    (AccountView.dataPtr (insAcc 1 0) + InsPoolOff.cooldownSlots)).toNat < 2 ^ 64 ∧ (insState 1).readU64
    (AccountView.dataPtr (insAcc 1 1) + InsRecOff.lastDepositSlot) + (insState 1).readU64 (AccountView.dataPtr
    (insAcc 1 0) + InsPoolOff.cooldownSlots) ≤ (insState 1).slot := by
  intro h
  have zero : (insState 1).readU64 ((insAcc 1 0).dataPtr + InsPoolOff.cooldownSlots) = 0 := by decide +kernel
  rw [zero] at h
  exact (UInt64.not_lt_zero h).elim

private theorem ins1_initial_delayed :
    (insState 1).readU64 (AccountView.dataPtr (insAcc 1 0) + InsPoolOff.withdrawDelaySlots) > 0 → 0 < (insState
    1).readU64 (AccountView.dataPtr (insAcc 1 1) + InsRecOff.pendingWithdrawShares) ∧ (insState 1).readU64 ((insIx
    1).ptr + 1) ≤ (insState 1).readU64 (AccountView.dataPtr (insAcc 1 1) + InsRecOff.pendingWithdrawShares) ∧
    (insState 1).readU64 (AccountView.dataPtr (insAcc 1 1) + InsRecOff.withdrawUnlockSlot) ≤ (insState 1).slot := by
  intro h
  have zero : (insState 1).readU64 ((insAcc 1 0).dataPtr + InsPoolOff.withdrawDelaySlots) = 0 := by decide +kernel
  rw [zero] at h
  exact (UInt64.not_lt_zero h).elim

private theorem ins1_initial_mktHdr :
    inAccMem (insAcc 1 4) 88 := by
  decide +kernel

private theorem ins1_initial_mktMem :
    inAccMem (AccountView.dataPtr (insAcc 1 4)) MktOff.size.toNat := by
  decide +kernel

private theorem ins1_initial_mktPoolDisj :
    spansDisjoint (insAcc 1 4) (88 + MktOff.size) (insAcc 1 0) (88 + InsPoolOff.size) := by
  decide +kernel

private theorem ins1_initial_mktOwn :
    readPubkey (insState 1) (AccountView.ownerPtr (insAcc 1 4)) = readPubkey (insState 1) (insAcc 1 9).keyPtr := by
  decide +kernel

private theorem ins1_initial_mktLen :
    MktOff.size ≤ (insState 1).readU64 ((insAcc 1 4) + ABI.accDataLenOffset) := by
  decide +kernel

private theorem ins1_initial_mktMagic :
    (insState 1).readU32 (AccountView.dataPtr (insAcc 1 4) + MktOff.magic) = MAGIC_MARKET := by
  decide +kernel

private theorem ins1_initial_mktId :
    (insState 1).readU64 (AccountView.dataPtr (insAcc 1 4) + MktOff.marketId) = (insState 1).readU64
    (AccountView.dataPtr (insAcc 1 0) + InsPoolOff.marketId) := by
  decide +kernel

private theorem ins1_initial_mktCash :
    (insState 1).readU64 (AccountView.dataPtr (insAcc 1 4) + poolCashOff 1) = 2000 := by
  decide +kernel

private theorem ins1_initial_percMem :
    inAccMem (insAcc 1 9) 88 := by
  decide +kernel

private theorem ins1_initial_handler :
    ∃ fallback, (insState 1).cpiHandler = calleeLinkedProgramCpiHandler (accKey (insState 1) (insAcc 1 9))
    Core.dispatch fallback := by
  exact ⟨defaultCpiHandler, rfl⟩

private theorem ins1_initial_link :
    (insState 1).linkedCalleeProgs.contains (pubkeyToBytes (accKey (insState 1) (insAcc 1 9))) = true := by
  decide +kernel

private theorem ins1_initial_callerLen :
    (insState 1).callerProgramId.length = 32 := by
  decide +kernel

private theorem ins1_initial_noBase :
    (insState 1).cpiBaselineMem = none := by
  decide +kernel

private theorem ins1_initial_callerSlots :
    ∀ a ∈ [(insAcc 1 3), (insAcc 1 4), (insAcc 1 0), (insAcc 1 5), (insAcc 1 6), (insAcc 1 7), (insAcc 1 8)],
    CallerAccount (insState 1) a := by
  simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
  decide +kernel

private theorem ins1_initial_wDex :
    ((insState 1).readU8 ((insAcc 1 3) + ABI.accIsWritableOffset) != 0) = true := by
  decide +kernel

private theorem ins1_initial_wMkt :
    ((insState 1).readU8 ((insAcc 1 4) + ABI.accIsWritableOffset) != 0) = true := by
  decide +kernel

private theorem ins1_initial_wDest :
    ((insState 1).readU8 ((insAcc 1 5) + ABI.accIsWritableOffset) != 0) = true := by
  decide +kernel

private theorem ins1_initial_wVault :
    ((insState 1).readU8 ((insAcc 1 7) + ABI.accIsWritableOffset) != 0) = true := by
  decide +kernel

private theorem ins1_initial_wCallerDex :
    SplTokenSpecs.accCallerWritable (insState 1) (insAcc 1 3) = true := by
  decide +kernel

private theorem ins1_initial_wCallerMkt :
    SplTokenSpecs.accCallerWritable (insState 1) (insAcc 1 4) = true := by
  decide +kernel

private theorem ins1_initial_wCallerDest :
    SplTokenSpecs.accCallerWritable (insState 1) (insAcc 1 5) = true := by
  decide +kernel

private theorem ins1_initial_wCallerVault :
    SplTokenSpecs.accCallerWritable (insState 1) (insAcc 1 7) = true := by
  decide +kernel

private theorem ins1_initial_poolPda :
    pdaDerive (insSeedBytes (poolTag 1) (readPubkey (insState 1) (AccountView.keyPtr (insAcc 1 4))) ((insState
    1).readU64 (AccountView.dataPtr (insAcc 1 0) + InsPoolOff.cooldownSlots)) ((insState 1).readU64
    (AccountView.dataPtr (insAcc 1 0) + InsPoolOff.withdrawDelaySlots)) ((insState 1).readU8 (AccountView.dataPtr
    (insAcc 1 0) + InsPoolOff.bump))) (insState 1).callerProgramId = pubkeyToBytes (accKey (insState 1) (insAcc 1
    0)) := by
  decide +kernel

private theorem ins1_initial_poolOffCurve :
    ConcreteIsOffCurvePda (accKey (insState 1) (insAcc 1 0)) := by
  decide +kernel

private theorem ins1_initial_recOut :
    ∀ a ∈ [(insAcc 1 3), (insAcc 1 4), (insAcc 1 0), (insAcc 1 5), (insAcc 1 6), (insAcc 1 7), (insAcc 1 8)],
    (AccountView.dataPtr (insAcc 1 1)).toNat + 136 ≤ a.toNat ∨ a.dataPtr.toNat + ((insState 1).readU64 (a +
    ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ (AccountView.dataPtr (insAcc 1 1)).toNat := by
  simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
  decide +kernel

private theorem ins1_initial_poolOut :
    ∀ a ∈ [(insAcc 1 3), (insAcc 1 4), (insAcc 1 5), (insAcc 1 6), (insAcc 1 7), (insAcc 1 8)],
    (AccountView.dataPtr (insAcc 1 0) + InsPoolOff.totalShares).toNat + 8 ≤ a.toNat ∨ a.dataPtr.toNat + ((insState
    1).readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ (AccountView.dataPtr
    (insAcc 1 0) + InsPoolOff.totalShares).toNat := by
  simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
  decide +kernel

private theorem ins1_initial_percClear :
    ((AccountView.dataPtr (insAcc 1 1)).toNat + 136 ≤ (insAcc 1 9).keyPtr.toNat ∨ (insAcc 1 9).keyPtr.toNat + 32 ≤
    (AccountView.dataPtr (insAcc 1 1)).toNat) ∧ ((AccountView.dataPtr (insAcc 1 0) + InsPoolOff.totalShares).toNat
    + 8 ≤ (insAcc 1 9).keyPtr.toNat ∨ (insAcc 1 9).keyPtr.toNat + 32 ≤ (AccountView.dataPtr (insAcc 1 0) +
    InsPoolOff.totalShares).toNat) := by
  decide +kernel

private theorem ins1_initial_coreCpi :
    ∀ payout : UInt64, payout.toNat = wdPayNat (insState 1) (insIx 1) (AccountView.dataPtr (insAcc 1 0))
    (AccountView.dataPtr (insAcc 1 1)) 2000 → payout > 0 → CorePoolCpiPremises 1 (insState 1) (insAcc 1 9) (insAcc
    1 3) (insAcc 1 4) (insAcc 1 0) (insAcc 1 5) (insAcc 1 6) (insAcc 1 7) (insAcc 1 8) payout := by
  intro payout hp _
  have value : wdPayNat (insState 1) (insIx 1) (insAcc 1 0).dataPtr
      (insAcc 1 1).dataPtr 2000 = 1 := by decide +kernel
  have eq : payout = 1 := UInt64.toNat_inj.mp (hp.trans value)
  subst payout
  exact ins1_coreFacts

private theorem ins1_initial : EndToEndPoolHyps 1 (insState 1) ACC_MEM_LO 10
    (insAcc 1 0) (insAcc 1 1) (insAcc 1 2) (insAcc 1 3) (insAcc 1 4) (insAcc 1 5)
    (insAcc 1 6) (insAcc 1 7) (insAcc 1 8) (insAcc 1 9) (insPid 1) (insIx 1) 2000 := by
  exact {
    parsed := ins1_initial_parsed
    guards := ins1_initial_guards
    minOk := wdMinOk_legacy _ _ _ _ _ (by decide)
    room := ins1_initial_room
    align := ins1_initial_align
    receiptMem := ins1_initial_receiptMem
    poolHdr := ins1_initial_poolHdr
    poolMem := ins1_initial_poolMem
    cooled := ins1_initial_cooled
    delayed := ins1_initial_delayed
    mktHdr := ins1_initial_mktHdr
    mktMem := ins1_initial_mktMem
    mktPoolDisj := ins1_initial_mktPoolDisj
    mktOwn := ins1_initial_mktOwn
    mktLen := ins1_initial_mktLen
    mktMagic := ins1_initial_mktMagic
    mktId := ins1_initial_mktId
    mktCash := ins1_initial_mktCash
    percMem := ins1_initial_percMem
    handler := ins1_initial_handler
    link := ins1_initial_link
    callerLen := ins1_initial_callerLen
    noBase := ins1_initial_noBase
    callerSlots := ins1_initial_callerSlots
    wDex := ins1_initial_wDex
    wMkt := ins1_initial_wMkt
    wDest := ins1_initial_wDest
    wVault := ins1_initial_wVault
    wCallerDex := ins1_initial_wCallerDex
    wCallerMkt := ins1_initial_wCallerMkt
    wCallerDest := ins1_initial_wCallerDest
    wCallerVault := ins1_initial_wCallerVault
    poolPda := ins1_initial_poolPda
    poolOffCurve := ins1_initial_poolOffCurve
    recOut := ins1_initial_recOut
    poolOut := ins1_initial_poolOut
    percClear := ins1_initial_percClear
    coreCpi := ins1_initial_coreCpi
  }

private theorem pv_hdr_hp :
    Input.parseIxOnly ACC_MEM_LO pvState = .ok (11, pvAccs.vault, pvIx, pvPid) pvState := by
  exact pv_valid.parseIxOnly_valid

private theorem pv_hdr_c1 :
    AccountView.nextCursor pvAccs.vault pvState = .ok pvAccs.receipt pvState := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem pv_hdr_c2 :
    AccountView.nextCursor pvAccs.receipt pvState = .ok pvAccs.owner pvState := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem pv_hdr_c3 :
    AccountView.nextCursor pvAccs.owner pvState = .ok pvAccs.destTok pvState := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem pv_hdr_c4 :
    AccountView.nextCursor pvAccs.destTok pvState = .ok pvAccs.dex pvState := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem pv_hdr_c5 :
    AccountView.nextCursor pvAccs.dex pvState = .ok pvAccs.vaultPfl pvState := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem pv_hdr_c6 :
    AccountView.nextCursor pvAccs.vaultPfl pvState = .ok pvAccs.vaultAuthPda pvState := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem pv_hdr_c7 :
    AccountView.nextCursor pvAccs.vaultAuthPda pvState = .ok pvAccs.mint pvState := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem pv_hdr_c8 :
    AccountView.nextCursor pvAccs.mint pvState = .ok pvAccs.dexVault pvState := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem pv_hdr_c9 :
    AccountView.nextCursor pvAccs.dexVault pvState = .ok pvAccs.tokProg pvState := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem pv_hdr_c10 :
    AccountView.nextCursor pvAccs.tokProg pvState = .ok pvAccs.percProg pvState := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem pv_hdr_g0 :
    (decide (11 ≥ 11) && decide (pvIx.len ≥ 9)) = true := by
  decide +kernel

private theorem pv_hdr_g1 :
    (pvState.readU8 pvAccs.vault == ABI.nonDupMarker) = true := by
  decide +kernel

private theorem pv_hdr_g2 :
    (pvState.readU8 pvAccs.receipt == ABI.nonDupMarker) = true := by
  decide +kernel

private theorem pv_hdr_g3 :
    (pvState.readU8 pvAccs.owner == ABI.nonDupMarker) = true := by
  decide +kernel

private theorem pv_hdr_g4 :
    (pvState.readU8 pvAccs.destTok == ABI.nonDupMarker) = true := by
  decide +kernel

private theorem pv_hdr_g5 :
    (pvState.readU8 pvAccs.dex == ABI.nonDupMarker) = true := by
  decide +kernel

private theorem pv_hdr_g6 :
    (pvState.readU8 pvAccs.vaultPfl == ABI.nonDupMarker) = true := by
  decide +kernel

private theorem pv_hdr_g7 :
    (pvState.readU8 pvAccs.vaultAuthPda == ABI.nonDupMarker) = true := by
  decide +kernel

private theorem pv_hdr_g8 :
    (pvState.readU8 pvAccs.mint == ABI.nonDupMarker) = true := by
  decide +kernel

private theorem pv_hdr_g9 :
    (pvState.readU8 pvAccs.dexVault == ABI.nonDupMarker) = true := by
  decide +kernel

private theorem pv_hdr_g10 :
    (pvState.readU8 pvAccs.tokProg == ABI.nonDupMarker) = true := by
  decide +kernel

private theorem pv_hdr_g11 :
    (pvState.readU8 pvAccs.percProg == ABI.nonDupMarker) = true := by
  decide +kernel

private theorem pv_hdr_g12 :
    (pvState.readU8 (pvAccs.owner + ABI.accIsSignerOffset) != 0) = true := by
  decide +kernel

private theorem pv_hdr_g13 :
    (pvState.readU8 (pvAccs.vault + ABI.accIsWritableOffset) != 0) = true := by
  decide +kernel

private theorem pv_hdr_g14 :
    (pvState.readU8 (pvAccs.receipt + ABI.accIsWritableOffset) != 0) = true := by
  decide +kernel

private theorem pv_hdr_g15 :
    (pvState.readU8 (pvAccs.owner + ABI.accIsWritableOffset) != 0) = true := by
  decide +kernel

private theorem pv_hdr_g16 :
    (!decide (readPubkey pvState pvAccs.receipt.keyPtr = readPubkey pvState pvAccs.owner.keyPtr)) = true := by
  decide +kernel

private theorem pv_hdr_g17 :
    decide (readPubkey pvState pvAccs.vault.ownerPtr = readPubkey pvState pvPid) = true := by
  decide +kernel

private theorem pv_hdr_g18 :
    (pvState.readU64 (pvAccs.vault + ABI.accDataLenOffset) == PvOff.size) = true := by
  decide +kernel

private theorem pv_hdr_g19 :
    (pvState.readU32 (pvAccs.vault.dataPtr + PvOff.magic) == MAGIC_PVAULT) = true := by
  decide +kernel

private theorem pv_hdr_g20 :
    decide (readPubkey pvState pvAccs.percProg.keyPtr = readPubkey pvState (pvAccs.vault.dataPtr +
    PvOff.percProg)) = true := by
  decide +kernel

private theorem pv_hdr_g21 :
    decide (readPubkey pvState pvAccs.dex.keyPtr = readPubkey pvState (pvAccs.vault.dataPtr +
    PvOff.dex)) = true := by
  decide +kernel

private theorem pv_hdr_g22 :
    (pvState.readU64 (pvAccs.tokProg.keyPtr + 0) == SPL_TOK_W0 && pvState.readU64 (pvAccs.tokProg.keyPtr + 8)
    == SPL_TOK_W1 && pvState.readU64 (pvAccs.tokProg.keyPtr + 16) == SPL_TOK_W2 && pvState.readU64
    (pvAccs.tokProg.keyPtr + 24) == SPL_TOK_W3) = true := by
  decide +kernel

private theorem pv_hdr_g23 :
    decide (readPubkey pvState pvAccs.receipt.ownerPtr = readPubkey pvState pvPid) = true := by
  decide +kernel

private theorem pv_hdr_g24 :
    (pvState.readU64 (pvAccs.receipt + ABI.accDataLenOffset) == PvRecOff.size) = true := by
  decide +kernel

private theorem pv_hdr_g25 :
    (pvState.readU32 (pvAccs.receipt.dataPtr + PvRecOff.magic) == MAGIC_PVREC) = true := by
  decide +kernel

private theorem pv_hdr_g26 :
    decide (readPubkey pvState (pvAccs.receipt.dataPtr + PvRecOff.vault) = readPubkey pvState
    pvAccs.vault.keyPtr) = true := by
  decide +kernel

private theorem pv_hdr_g27 :
    decide (readPubkey pvState (pvAccs.receipt.dataPtr + PvRecOff.owner) = readPubkey pvState pvAccs.owner.keyPtr)
    = true := by
  decide +kernel

private theorem pv_hdr : Hdr ACC_MEM_LO pvAccs pvIx pvPid pvState := by
  exact {
    hp := pv_hdr_hp
    c1 := pv_hdr_c1
    c2 := pv_hdr_c2
    c3 := pv_hdr_c3
    c4 := pv_hdr_c4
    c5 := pv_hdr_c5
    c6 := pv_hdr_c6
    c7 := pv_hdr_c7
    c8 := pv_hdr_c8
    c9 := pv_hdr_c9
    c10 := pv_hdr_c10
    g0 := pv_hdr_g0
    g1 := pv_hdr_g1
    g2 := pv_hdr_g2
    g3 := pv_hdr_g3
    g4 := pv_hdr_g4
    g5 := pv_hdr_g5
    g6 := pv_hdr_g6
    g7 := pv_hdr_g7
    g8 := pv_hdr_g8
    g9 := pv_hdr_g9
    g10 := pv_hdr_g10
    g11 := pv_hdr_g11
    g12 := pv_hdr_g12
    g13 := pv_hdr_g13
    g14 := pv_hdr_g14
    g15 := pv_hdr_g15
    g16 := pv_hdr_g16
    g17 := pv_hdr_g17
    g18 := pv_hdr_g18
    g19 := pv_hdr_g19
    g20 := pv_hdr_g20
    g21 := pv_hdr_g21
    g22 := pv_hdr_g22
    g23 := pv_hdr_g23
    g24 := pv_hdr_g24
    g25 := pv_hdr_g25
    g26 := pv_hdr_g26
    g27 := pv_hdr_g27
  }

private theorem pv_lay : Lay pvAccs pvIx := by
  refine {
    mI := by
      decide +kernel
    mV := by
      decide +kernel
    mR := by
      decide +kernel
    mHr := by
      decide +kernel
    mHo := by
      decide +kernel
    mP := by
      decide +kernel
    mHp := by
      decide +kernel
    mHg := by
      decide +kernel
    d1 := by
      decide +kernel
    dRP := by
      decide +kernel
    dOP := by
      decide +kernel
    dVR := by
      decide +kernel
    dVO := by
      decide +kernel
    dVP := by
      decide +kernel
    dIV := by
      decide +kernel
    dVHp := by
      decide +kernel
    dVHg := by
      decide +kernel
  }

private theorem pv_nav : NavHyp pvAccs pvIx pvState.slot pvState := by
  refine {
    fitU := by
      decide +kernel
    lock := by
      decide +kernel
    pre := by
      decide +kernel
    pend := by
      decide +kernel
  }

private theorem pv_burn : B1Hyp pvAccs pvIx (capOf pvAccs pvState) pvState := by
  refine {
    hb := by
      decide +kernel
    hdel := by
      decide +kernel
    fitL := by
      intro _
      decide +kernel
    fit := by
      decide +kernel
  }

private theorem pv_fresh : FreshHyp pvAccs pvState := by
  refine {
    k1 := by
      decide +kernel
    k2 := by
      decide +kernel
    k3 := by
      decide +kernel
    k4 := by
      decide +kernel
    flat := by
      decide +kernel
    inact := by
      intro j hj
      have fin : ∀ k : Fin 8, pvState.readU8 (pvAccs.vaultPfl.dataPtr + PflOff.headerSize +
          UInt64.ofNat k.val * PflOff.legStride + LegOff.active) = 0 := by decide +kernel
      simpa only [UInt64.ofNat_toNat] using fin ⟨j.toNat, hj⟩
  }
private theorem avoids_wall {a : Accs} {p len : UInt64}
    (r : spansDisjoint p len a.receipt 240) (o : spansDisjoint p len a.owner 88)
    (t : spansDisjoint p len (a.vault.dataPtr + PvOff.totalShares) 8)
    (q : spansDisjoint p len (a.vault.dataPtr + PvOff.totalPendingShares) 8) :
    CpiBufAuto.Avoids p len (Wall a) := by
  intro x hx hw
  rcases hw with ((hr | ho) | ht) | hq
  · exact not_inSpan_of_spansDisjoint r hr hx
  · exact not_inSpan_of_spansDisjoint o ho hx
  · exact not_inSpan_of_spansDisjoint t ht hx
  · exact not_inSpan_of_spansDisjoint q hq hx

private theorem pv_clear : CoreClear pvAccs := by
  have sep : ∀ v ∈ Seven pvAccs ++ [pvAccs.percProg],
      inAccMem v 1064 ∧ spansDisjoint v 1064 pvAccs.receipt 240 ∧
      spansDisjoint v 1064 pvAccs.owner 88 ∧
      spansDisjoint v 1064 (pvAccs.vault.dataPtr + PvOff.totalShares) 8 ∧
      spansDisjoint v 1064 (pvAccs.vault.dataPtr + PvOff.totalPendingShares) 8 := by
    simp only [Seven, List.forall_mem_append, List.forall_mem_cons,
      List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel
  intro v hv
  obtain ⟨mem, r, o, t, q⟩ := sep v hv
  exact ⟨mem, avoids_wall r o t q⟩

private theorem pv_balances : BalHyps pvAccs := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  all_goals apply avoids_wall
  all_goals decide +kernel

private theorem pv_payment : PayHyps pvAccs pvIx pvState := by
  refine {
    mem := by
      simp only [Hdrs, Seven, List.forall_mem_append, List.forall_mem_cons,
        List.mem_nil_iff, false_implies, implies_true, and_true]
      decide +kernel
    slots := by
      simp only [Seven, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      decide +kernel
    mems := ?_
    callerLen := by decide +kernel
    noBase := rfl
    avW := ?_
    avF := ?_
  }
  · refine {
      nodup := pv_coreFacts.nodup
      wDex := by decide +kernel
      wPfl := by decide +kernel
      wDest := by decide +kernel
      wDexV := by decide +kernel
      pdaEq := by decide +kernel
      offCurve := by decide +kernel
      link := by decide +kernel
      geom := ?_
    }
    refine ⟨?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
    all_goals
      simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      decide +kernel
  · have sep : ∀ v ∈ Hdrs pvAccs,
        spansDisjoint v 88 pvAccs.receipt 240 ∧ spansDisjoint v 88 pvAccs.owner 88 ∧
        spansDisjoint v 88 (pvAccs.vault.dataPtr + PvOff.totalShares) 8 ∧
        spansDisjoint v 88 (pvAccs.vault.dataPtr + PvOff.totalPendingShares) 8 := by
      simp only [Hdrs, Seven, List.forall_mem_append, List.forall_mem_cons,
        List.mem_nil_iff, false_implies, implies_true, and_true]
      decide +kernel
    intro v hv
    obtain ⟨r, o, t, q⟩ := sep v hv
    exact avoids_wall r o t q
  · have sep : ∀ v ∈ Seven pvAccs,
        pvAccs.receipt.toNat + 240 ≤ v.toNat ∧ pvAccs.owner.toNat + 88 ≤ v.toNat ∧
        pvAccs.vault.dataPtr.toNat + PvOff.size.toNat ≤ v.toNat := by
      simp only [Seven, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      decide +kernel
    intro x hx
    obtain ⟨v, hv, lo, _⟩ := hx
    obtain ⟨r, o, t⟩ := sep v hv
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have upper : x.toNat < pvAccs.receipt.toNat + 240 := h.2
      omega
    · intro h
      have upper : x.toNat < pvAccs.owner.toNat + 88 := h.2
      omega
    · intro h
      have upper : x.toNat < pvAccs.vault.dataPtr.toNat + PvOff.size.toNat := h.2
      omega

private theorem pv_wire : VaultInput ACC_MEM_LO pvAccs pvIx pvPid pvState := by
  exact ⟨fixtureSpecs pvAccounts, pv_valid, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem pv_checks : VaultHeaderChecks pvAccs pvIx pvPid pvState := by
  exact ⟨pv_hdr.g0, pv_hdr.g1, pv_hdr.g2, pv_hdr.g3, pv_hdr.g4, pv_hdr.g5,
    pv_hdr.g6, pv_hdr.g7, pv_hdr.g8, pv_hdr.g9, pv_hdr.g10, pv_hdr.g11,
    pv_hdr.g12, pv_hdr.g13, pv_hdr.g14, pv_hdr.g15, pv_hdr.g16, pv_hdr.g17,
    pv_hdr.g18, pv_hdr.g19, pv_hdr.g20, pv_hdr.g21, pv_hdr.g22, pv_hdr.g23,
    pv_hdr.g24, pv_hdr.g25, pv_hdr.g26, pv_hdr.g27⟩

private theorem pv_initial : EndToEndVaultHyps ACC_MEM_LO pvAccs pvIx pvPid pvState := by
  refine {
    wire := pv_wire
    checks := pv_checks
    room := by decide +kernel
    align := by decide +kernel
    lay := pv_lay
    nav := pv_nav
    fresh := pv_fresh
    burn := pv_burn
    balances := pv_balances
    payment := pv_payment
    clear := pv_clear
    handler := ⟨defaultCpiHandler, rfl⟩
    core := ?_
  }
  intro _
  have pay : payoutOf pvAccs pvIx pvState = 1 := by decide +kernel
  rw [pay]
  exact pv_coreFacts

private theorem ins0_witness : ∃ v,
    InsuranceModule.dispatch ACC_MEM_LO (insState 0) = .ok () v ∧
    splBalance v (insAcc 0 5) = 101 ∧ splBalance v (insAcc 0 7) = 1999 ∧
    v.readU64 ((insAcc 0 0).dataPtr + InsPoolOff.totalShares) = 1999 ∧
    v.readU64 ((insAcc 0 1).dataPtr + InsRecOff.shares) = 99 := by
  obtain ⟨v, run, ps, rs, pay⟩ := handleWithdraw_end_to_end ins0_initial (by decide +kernel)
  have value : wdPayNat (insState 0) (insIx 0) (insAcc 0 0).dataPtr
      (insAcc 0 1).dataPtr 2000 = 1 := by decide +kernel
  obtain ⟨amount, amountEq, db, vb, _⟩ := pay (by
    rw [value]
    decide)
  have amountOne : amount = 1 := UInt64.toNat_inj.mp (amountEq.trans value)
  subst amount
  refine ⟨v, ?_, ?_, ?_, ?_, ?_⟩
  · unfold InsuranceModule.dispatch
    rw [bind_run ins0_parsed.parse]
    refine bind_step (guard (by decide : decide ((insIx 0).len ≥ 1) = true)) ?_
    refine bind_step ((loadU8_ok_iff (insIx 0).ptr 0 2 (insState 0) (insState 0)).mpr ⟨?_, rfl⟩) ?_
    · change (2 : UInt8) = (insState 0).readU8 ((insIx 0).ptr + 0)
      decide +kernel
    · change InsuranceModule.handleWithdraw ACC_MEM_LO (insState 0) = .ok () v
      exact run
  · rw [db]
    decide +kernel
  · rw [vb]
    decide +kernel
  · rw [ps]
    decide +kernel
  · rw [rs]
    decide +kernel

private theorem ins1_witness : ∃ v,
    InsuranceModule.dispatch ACC_MEM_LO (insState 1) = .ok () v ∧
    splBalance v (insAcc 1 5) = 101 ∧ splBalance v (insAcc 1 7) = 1999 ∧
    v.readU64 ((insAcc 1 0).dataPtr + InsPoolOff.totalShares) = 1999 ∧
    v.readU64 ((insAcc 1 1).dataPtr + InsRecOff.shares) = 99 := by
  obtain ⟨v, run, ps, rs, pay⟩ := handleWithdraw_end_to_end ins1_initial (by decide +kernel)
  have value : wdPayNat (insState 1) (insIx 1) (insAcc 1 0).dataPtr
      (insAcc 1 1).dataPtr 2000 = 1 := by decide +kernel
  obtain ⟨amount, amountEq, db, vb, _⟩ := pay (by
    rw [value]
    decide)
  have amountOne : amount = 1 := UInt64.toNat_inj.mp (amountEq.trans value)
  subst amount
  refine ⟨v, ?_, ?_, ?_, ?_, ?_⟩
  · unfold InsuranceModule.dispatch
    rw [bind_run ins1_parsed.parse]
    refine bind_step (guard (by decide : decide ((insIx 1).len ≥ 1) = true)) ?_
    refine bind_step ((loadU8_ok_iff (insIx 1).ptr 0 2 (insState 1) (insState 1)).mpr ⟨?_, rfl⟩) ?_
    · change (2 : UInt8) = (insState 1).readU8 ((insIx 1).ptr + 0)
      decide +kernel
    · change InsuranceModule.handleWithdraw ACC_MEM_LO (insState 1) = .ok () v
      exact run
  · rw [db]
    decide +kernel
  · rw [vb]
    decide +kernel
  · rw [ps]
    decide +kernel
  · rw [rs]
    decide +kernel

/-- Permanent positive-payout regressions: insurance and buffer each pay exactly one token,
    through module dispatch, the public end-to-end theorem, linked Core, and real SPL. -/
theorem ins_withdraw_end_to_end_witness :
    (∃ v, InsuranceModule.dispatch ACC_MEM_LO (insState 0) = .ok () v ∧
      splBalance v (insAcc 0 5) = 101 ∧ splBalance v (insAcc 0 7) = 1999 ∧
      v.readU64 ((insAcc 0 0).dataPtr + InsPoolOff.totalShares) = 1999 ∧
      v.readU64 ((insAcc 0 1).dataPtr + InsRecOff.shares) = 99) ∧
    (∃ v, InsuranceModule.dispatch ACC_MEM_LO (insState 1) = .ok () v ∧
      splBalance v (insAcc 1 5) = 101 ∧ splBalance v (insAcc 1 7) = 1999 ∧
      v.readU64 ((insAcc 1 0).dataPtr + InsPoolOff.totalShares) = 1999 ∧
      v.readU64 ((insAcc 1 1).dataPtr + InsRecOff.shares) = 99) ∧
    wdPayNat (insState 0) (insIx 0) (insAcc 0 0).dataPtr (insAcc 0 1).dataPtr 2000 = 1 ∧
    wdPayNat (insState 1) (insIx 1) (insAcc 1 0).dataPtr (insAcc 1 1).dataPtr 2000 = 1 ∧
    0 < wdPayNat (insState 0) (insIx 0) (insAcc 0 0).dataPtr (insAcc 0 1).dataPtr 2000 ∧
    0 < wdPayNat (insState 1) (insIx 1) (insAcc 1 0).dataPtr (insAcc 1 1).dataPtr 2000 := by
  exact ⟨ins0_witness, ins1_witness, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- Permanent positive-payout vault regression: burn one share and pay exactly one token
    through real vault dispatch and `handleWithdrawVault_end_to_end`. -/
theorem vault_withdraw_end_to_end_witness :
    payoutOf pvAccs pvIx pvState = 1 ∧ (payoutOf pvAccs pvIx pvState).toNat > 0 ∧
    ∃ v, PercolatorVault.dispatch ACC_MEM_LO pvState = .ok () v ∧
      splBalance v pvAccs.destTok = 101 ∧ splBalance v pvAccs.dexVault = 1999 ∧
      v.readU64 (pvAccs.vault.dataPtr + PvOff.totalShares) = 1999 ∧
      v.readU64 (pvAccs.receipt.dataPtr + PvRecOff.shares) = 99 := by
  have pay : payoutOf pvAccs pvIx pvState = 1 := by decide +kernel
  obtain ⟨v, run, post⟩ := handleWithdrawVault_end_to_end pv_initial
  obtain ⟨_, total, _, receipt, db, vb, _, _⟩ := post
  have pos : (payoutOf pvAccs pvIx pvState).toNat > 0 := by
    rw [pay]
    decide
  refine ⟨pay, pos, v, ?_, ?_, ?_, ?_, ?_⟩
  · unfold PercolatorVault.dispatch
    rw [bind_run pv_hdr.hp]
    refine bind_step (guard (by decide : decide (pvIx.len ≥ 1) = true)) ?_
    refine bind_step ((loadU8_ok_iff pvIx.ptr 0 3 pvState pvState).mpr ⟨?_, rfl⟩) ?_
    · change (3 : UInt8) = pvState.readU8 (pvIx.ptr + 0)
      decide +kernel
    · change PercolatorVault.handleWithdrawVault ACC_MEM_LO pvState = .ok () v
      exact run
  · rw [db, pay]
    decide +kernel
  · rw [vb, pay]
    decide +kernel
  · rw [total]
    decide +kernel
  · exact (receipt.1 (by decide +kernel)).trans (by decide +kernel)

end Percolator.Verify.TypedVaultCpiDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultCpiDischarge."
