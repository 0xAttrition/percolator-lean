import Percolator.Verify.TypedComposition
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.TypedGenesisReachable

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math
open Percolator Percolator.TypedAccounts Percolator.Core.SimpleOps
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedSimpleSpecs (zeroDex handleInitDex_spec)
open LeanSVM.Verify.SplTokenSpecs

-- Reuse the pinned proof modules' private implementation lemmas without changing their API.
open Lean in
local elab "wire% " id:ident : term =>
  pure (mkConst (mkPrivateNameCore `Percolator.Verify.TypedSimpleWire
    (`Percolator.Verify.TypedSimpleWire ++ id.getId)))

open Lean in
local elab "spec% " id:ident : term =>
  pure (mkConst (mkPrivateNameCore `Percolator.Verify.TypedSimpleSpecs
    (`Percolator.Verify.TypedSimpleSpecs ++ id.getId)))

open Lean in
local elab "spl% " id:ident : term =>
  pure (mkConst (mkPrivateNameCore `LeanSVM.Verify.SplTokenSpecs
    (`LeanSVM.Verify.SplTokenSpecs ++ id.getId)))

open Lean in
local elab "cpi% " id:ident : term =>
  pure (mkConst (mkPrivateNameCore `LeanSVM.Verify.TypedCpiExt
    (`LeanSVM.Verify.TxSlotBundle ++ id.getId)))

private theorem initialize_closeAuthority_zero
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg acc mint : AccountView} {ownerKeyPtr : Ptr} {s0 s1 : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 224 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64) (hTokId : accKey s0 tokProg = splTokenProgId)
    (hAccLo : ACC_MEM_LO.toNat ≤ acc.toNat) (hAccNW : acc.toNat + 253 < 2 ^ 64)
    (hOwnLo : ACC_MEM_LO.toNat ≤ ownerKeyPtr.toNat) (hOwnNW : ownerKeyPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.tokenInitializeAccount3 tokProg acc mint ownerKeyPtr s0 = .ok () s1) :
    s1.readU32 (AccountView.dataPtr acc + 129) = 0 := by
  unfold CPI.tokenInitializeAccount3 at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨b, sA, hAlloc, hOk⟩
  have h224 : (224 : UInt64).toNat = 224 := rfl; have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have ⟨hBufEq, hBufHi, hsA⟩ := (spl% stackAlloc_ok) (n := 224) (by decide) (by omega) hAlloc
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sD0, hD0, hOk⟩; have hsD0 := (spl% storeU8_ok_elim) hD0
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sD1, hD1, hOk⟩; rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sM0, hM0, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sM1, hM1, hOk⟩; rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sI0, hI0, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sI1, hI1, hOk⟩; rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sPrep, hIx, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨rc, s1', hSys, hReq⟩
  rcases (spl% require_ok_elim) hReq with ⟨hRc0, hEq1⟩; subst hEq1; have hRcEq : rc = 0 := beq_iff_eq.mp hRc0; subst hRcEq
  have h40 := (spl% ptr_add) (b := b) 40 40 (by omega); have h56 : (b + 40 + 16).toNat = b.toNat + 56 := by rw [(spl% ptr_add) 16 16 (by omega), h40]
  have h72 := (spl% ptr_add) (b := b) 72 72 (by omega); have h128 : (b + 72 + 56).toNat = b.toNat + 128 := by rw [(spl% ptr_add) 56 56 (by omega), h72]
  have h184 := (spl% ptr_add) (b := b) 184 184 (by omega); have h185 : (b + 184 + 1).toNat = b.toNat + 185 := by rw [(spl% ptr_add) 1 1 (by omega), h184]
  have hsD1 := (pubkeyCopy_ok_iff (b + 184 + 1) ownerKeyPtr sD0 sD1 (by unfold spansDisjoint; have : (32 : UInt64).toNat = 32 := rfl; left; omega) (by omega) (by omega)).mp hD1
  have hS_M0 := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hM0; have hS_M1 := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hM1
  have hS_I0 := writeAccountInfo_ok_spec _ _ _ _ (by omega) hI0; have hS_I1 := writeAccountInfo_ok_spec _ _ _ _ (by omega) hI1
  have hS_Ix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hIx
  have hWD : ∀ x, ¬ inSpanNat (b + 184) 33 x → sD1.mem x = s0.mem x := fun x hx => by
    rw [hsD1, mem_writePubkey_outside_span _ _ x _ (by omega) (fun hin => hx ⟨by unfold inSpan at hin; omega, by unfold inSpan at hin; have : (32 : UInt64).toNat = 32 := rfl; omega⟩),
        hsD0, hsA, u64_add_0, mem_writeU8_ne _ _ x _ (fun h => hx ⟨by rw [h]; omega, by rw [h]; omega⟩)]
  have hAbvM1 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sM1.mem x = s0.mem x := fun x hx => by
    rw [hS_M1.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega), hS_M0.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
        hWD x (fun hin => by unfold inSpanNat at hin; omega)]
  have hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega), hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega), hAbvM1 x hx]
  have hRS0 := (spl% accHeader_eq_of_above) hAccLo (by omega) hAbvM1
  have hInfo0 := (spl% decodeOneInfo_eq) (sPrep := sPrep) (sInfo := sI0) (s0 := s0) (ptr := b + 72) (acc := acc) (by omega)
    (fun x hx => by rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega), hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega)])
    hS_I0.2.2.2.2.1 hS_I0.2.2.2.2.2.1 (hS_I0.2.2.2.2.2.2.1.trans hRS0.1) hS_I0.2.2.2.2.2.2.2.1 hS_I0.2.2.2.2.2.2.2.2.1
    (hS_I0.2.2.2.2.2.2.2.2.2.1.trans hRS0.2.1) (hS_I0.2.2.2.2.2.2.2.2.2.2.1.trans hRS0.2.2)
  have hInfo1 := (spl% decodeOneInfo_eq) (sPrep := sPrep) (sInfo := sI1) (s0 := sI0) (ptr := b + 72 + 56) (acc := mint) (by omega)
    (fun x hx => hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega))
    hS_I1.2.2.2.2.1 hS_I1.2.2.2.2.2.1 hS_I1.2.2.2.2.2.2.1 hS_I1.2.2.2.2.2.2.2.1 hS_I1.2.2.2.2.2.2.2.2.1
    hS_I1.2.2.2.2.2.2.2.2.2.1 hS_I1.2.2.2.2.2.2.2.2.2.2.1
  have hDataEq : ∀ x, inSpanNat (b + 184) 33 x → sPrep.mem x = sD1.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega), hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega),
        hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega), hS_M1.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega),
        hS_M0.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega)]
  have hOp18 : sPrep.mem (b + 184) = 18 := by
    rw [hDataEq _ ⟨Nat.le_refl _, by omega⟩, hsD1, mem_writePubkey_outside_span _ _ _ _ (by omega) (fun hin => by unfold inSpan at hin; omega), hsD0, u64_add_0, mem_writeU8_same]
  obtain ⟨_, _, _, proposedMem, hHandCall, _, _, _, _, hMem1⟩ := sysInvokeSignedC_ok0_elim b (b + 72) 2 0 0 sPrep s1 hSys
  have hPrepHand : sPrep.cpiHandler = hCpi := by rw [hS_Ix.2.1, hS_I1.2.1, hS_I0.2.1, hS_M1.2.1, hS_M0.2.1, hsD1, hsD0, hsA]; exact hHand
  let inv := decodeCpiInvocation sPrep.mem b (b + 72) 2 0 0 sPrep.callerProgramId sPrep.txDataAllocated
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr tokProg := hS_Ix.2.2.2.2.1
  have hInvDP : inv.dataPtr = b + 184 := hS_Ix.2.2.2.2.2.2.2.1
  have hInvDL : inv.dataLen = 33 := hS_Ix.2.2.2.2.2.2.2.2.1
  have hInvInfos : inv.infos = [
      ({ infoPtr := b + 72, keyPtr := AccountView.keyPtr acc, lamportsPtr := acc + ABI.accLamportsOffset,
         dataLen := s0.readU64 (acc + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr acc, ownerPtr := AccountView.ownerPtr acc,
         isSigner := s0.mem (acc + ABI.accIsSignerOffset) != 0, isWritable := s0.mem (acc + ABI.accIsWritableOffset) != 0 } : CpiAccountInfo),
      { infoPtr := b + 72 + 56, keyPtr := AccountView.keyPtr mint, lamportsPtr := mint + ABI.accLamportsOffset,
        dataLen := sI0.readU64 (mint + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr mint, ownerPtr := AccountView.ownerPtr mint,
        isSigner := sI0.mem (mint + ABI.accIsSignerOffset) != 0, isWritable := sI0.mem (mint + ABI.accIsWritableOffset) != 0 }] := by
    show decodeCpiInfos sPrep.mem (b + 72) 2 = _
    unfold decodeCpiInfos; rw [hInfo0]; unfold decodeCpiInfos; rw [hInfo1]; rfl
  have hProgSpl : isSplTokenV1Inv sPrep.mem inv := by
    rw [isSplTokenV1Inv_iff_readPubkey sPrep inv, hInvProg]; exact ((spl% key_eq_abv) tokProg hTokLo hTokNW hAbv).trans hTokId
  have hDefOk : defaultCpiHandler sPrep.mem inv = (0, proposedMem) := by
    rw [hPrepHand] at hHandCall; exact (hPol.1 sPrep.mem inv (Or.inl hProgSpl)).symm.trans hHandCall
  have hAccD := dataPtr_toNat_of_lt (a := acc) (by omega)
  rcases defaultCpiHandler_splInitializeAccount3_ok sPrep.mem proposedMem inv _ _ [] hProgSpl (by rw [hInvDL]; decide) (by rw [hInvDP]; exact hOp18) hInvInfos hDefOk with
    ⟨hW0, hAccOwn, _, hAccSz, _, _, _, _, hRest⟩
  rcases hRest (by dsimp only; omega) with ⟨_, _, _, hZero, _, _, _⟩
  have hWrtMeta := cpiMetaAllowsWrite_of_calleeWritable sPrep.mem inv 0 _ hW0
  have hInAcc : ∀ x, inSpanNat (AccountView.dataPtr acc) 165 x → s1.mem x = proposedMem x := fun x hx => by
    rw [hMem1 x]; have hIn : x - AccountView.dataPtr acc < 165 := by
      unfold inSpanNat at hx; exact UInt64.lt_iff_toNat_lt.mpr (by rw [u64_sub_toNat_noWrap (by omega)]; have : (165 : UInt64).toNat = 165 := rfl; omega)
    rw [cpiAddrWritable_of_owned_data sPrep.mem proposedMem inv _ x (by rw [hInvInfos]; simp) hWrtMeta hAccOwn (by rw [hAccSz]; decide) (by rw [hAccSz]; exact hIn)]; rfl
  have h72 : (AccountView.dataPtr acc + 72).toNat = acc.toNat + 160 := by
    rw [(spl% ptr_add) 72 72 (by omega), hAccD]
  have h108 : (AccountView.dataPtr acc + 108).toNat = acc.toNat + 196 := by
    rw [(spl% ptr_add) 108 108 (by omega), hAccD]
  have h129 : (AccountView.dataPtr acc + 129).toNat = acc.toNat + 217 := by
    rw [(spl% ptr_add) 129 129 (by omega), hAccD]
  change ∀ x, inSpanNat (AccountView.dataPtr acc + 72) 93 x →
    x ≠ AccountView.dataPtr acc + 108 → proposedMem x = 0 at hZero
  let empty : SvmState := { SvmState.empty with mem := fun _ => 0 }
  have hRead := readU32_eq_of_memEqRange (s1 := s1) (s2 := empty)
    (a := AccountView.dataPtr acc + 129) (by omega) (fun x hx => by
      have hFour : (4 : UInt64).toNat = 4 := rfl
      unfold inSpan at hx
      rw [hInAcc x (by unfold inSpanNat; omega)]
      exact hZero x (by unfold inSpanNat; omega) (by intro he; rw [he] at hx; omega))
  rw [hRead]
  simp [empty, SvmState.readU32]

/-- The account state before InitDex. `tryFindPda` models the canonical address and bump
search for the two vault seeds. -/
structure CleanGenesis (w : TypedWorld) (c : Chain) (mintKey payer : Pubkey) : Prop where
  dex : ∃ a, c.accts w.dexKey = some a ∧ a.owner = w.progId ∧
    a.data = ByteArray.mk (Array.replicate Dex.size.toNat 0)
  vault : (c.acctOrEmpty w.vaultKey).owner = systemProgId ∧
    (c.acctOrEmpty w.vaultKey).data.size = 0
  vaultAddress : tryFindPda (u32ToLeBytes TAG_DEX_VAULT ++ pubkeyToBytes w.dexKey)
    (pubkeyToBytes w.progId) = some (pubkeyToBytes w.vaultKey, w.vaultBump)
  mint : ∃ a, c.accts mintKey = some a ∧ a.owner = splTokenProgId ∧
    a.data.size = 82 ∧ byteArrayRead a.data 45 = 1
  payerFunds : (2_039_280 : UInt64) ≤ (c.acctOrEmpty payer).lamports
  noMarket : ∀ k a, c.accts k = some a → ¬ IsMktAcct w.progId a
  noPortfolio : ∀ k a, c.accts k = some a → ¬ IsPflAcct w.progId a

/-- Fields and account exclusions specific to the state immediately after InitDex. -/
structure GenesisFields (w : TypedWorld) (c : Chain) (mintKey : Pubkey) : Prop where
  quoteMint : (dexOf (c.acctOrEmpty w.dexKey)).quoteMint = mintKey
  nextMarketId : (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId = 1
  vaultBalance : (dexOf (c.acctOrEmpty w.dexKey)).vaultBalance = 0
  capital : (dexOf (c.acctOrEmpty w.dexKey)).totalCapital = 0
  insurance : (dexOf (c.acctOrEmpty w.dexKey)).totalInsurance = 0
  residual : (dexOf (c.acctOrEmpty w.dexKey)).totalResidual = 0
  rewards : (dexOf (c.acctOrEmpty w.dexKey)).totalRewards = 0
  buffer : (dexOf (c.acctOrEmpty w.dexKey)).totalBuffer = 0
  vaultMint : (c.acctOrEmpty w.vaultKey).splMint = mintKey
  vaultAmount : (c.acctOrEmpty w.vaultKey).splAmount = 0
  vaultCloseAuthority : (c.acctOrEmpty w.vaultKey).splCloseAuthOpt = 0
  noMarket : ∀ k a, c.accts k = some a → ¬ IsMktAcct w.progId a
  noPortfolio : ∀ k a, c.accts k = some a → ¬ IsPflAcct w.progId a

/-- Account keys in the deployment-specific positions of InitDex. -/
structure InitDexKeys (w : TypedWorld) (metas : List TxAccMeta) (mintKey payer : Pubkey) : Prop where
  dex : metas[0]?.map TxAccMeta.key = some w.dexKey
  payer : metas[1]?.map TxAccMeta.key = some payer
  mint : metas[2]?.map TxAccMeta.key = some mintKey
  vault : metas[3]?.map TxAccMeta.key = some w.vaultKey

local macro "step " h:ident " into " val:rcasesPat ", " st:rcasesPat ", " pf:rcasesPat : tactic =>
  `(tactic| obtain ⟨$val:rcasesPat, $st:rcasesPat, $pf:rcasesPat, $h:ident⟩ :=
    (bind_ok_iff ..).mp $h:ident)

private theorem ptr_add_genesis {base : Ptr} (off : UInt64) (n : Nat)
    (h : base.toNat + n < 2 ^ 64) (hoff : off.toNat = n := by rfl) :
    (base + off).toNat = base.toNat + n := (spl% ptr_add) off n h hoff

private theorem dex_readback (s : SvmState) (key : Pubkey) (slot : Ptr) (exec : Bool)
    (hLen : (s.readU64 (slot + ABI.accDataLenOffset)).toNat = Dex.size.toNat)
    (hBound : (AccountView.dataPtr slot).toNat + Dex.size.toNat < 2 ^ 64) :
    dexOf (readChainAcctFromSlot s key slot exec) = Dex.read s (AccountView.dataPtr slot) := by
  have hBound' : (AccountView.dataPtr slot).toNat +
      (s.readU64 (slot + ABI.accDataLenOffset)).toNat < 2 ^ 64 := by omega
  have hByte (off : Nat) (hFit : off < Dex.size.toNat) :
      byteArrayRead (readChainAcctFromSlot s key slot exec).data off =
        s.readU8 (AccountView.dataPtr slot + UInt64.ofNat off) :=
    readChainAcctFromSlot_byte s key slot exec off (by omega)
  have hWord (off : Nat) (hFit : off + 4 ≤ Dex.size.toNat) :=
    readChainAcctFromSlot_readU32 s key slot exec off (by omega) hBound'
  have hLong (off : Nat) (hFit : off + 8 ≤ Dex.size.toNat) :=
    readChainAcctFromSlot_readU64 s key slot exec off (by omega) (by omega)
  have hKey (off : Nat) (hFit : off + 32 ≤ Dex.size.toNat) :=
    readChainAcctFromSlot_readPubkey s key slot exec off (by omega) hBound'
  unfold dexOf Dex.readBytes Dex.read
  simp (discharger := decide) only [hByte, hWord, hLong, hKey]
  rfl

local macro "peelPureID " h:ident " using " pf:term : tactic =>
  `(tactic| (rw [bind_ok_iff] at $h:ident;
             obtain ⟨_, _, hTmpID, $h:ident⟩ := $h:ident;
             rw [PureM.eq_state $pf hTmpID] at $h:ident))

local macro "peelReqID " h:ident : tactic =>
  `(tactic| (rw [bind_ok_iff] at $h:ident;
             obtain ⟨_, _, hTmpReqID, $h:ident⟩ := $h:ident;
             rw [((require_ok_iff ..).mp hTmpReqID).2] at $h:ident))


private def finishDex (b : Lifecycle.InitDexAccs.Bundle c metas signers ix progId)
    (bump decimals freeze : UInt8) : SolanaM Unit := do
  zeroWordsRun b.dexData (Dex.size >>> 3)
  Dex.set_magic b.dexData MAGIC_DEX
  Dex.set_vaultBump b.dexData bump
  Dex.set_decimals b.dexData decimals
  Dex.set_allowFreeze b.dexData freeze
  Dex.copy_quoteMint b.dexData (AccountView.keyPtr b.mintPtr)
  Dex.copy_vaultPda b.dexData (AccountView.keyPtr b.vaultPdaPtr)
  Dex.set_nextMarketId b.dexData 1

private structure InitDexCalls (b : Lifecycle.InitDexAccs.Bundle c metas signers ix progId)
    (hCpi : VerifyCpiHandler) (sPost : SvmState) where
  oldDex : ChainAcct
  oldLookup : c.accts b.dexKey = some oldDex
  oldOwner : oldDex.owner = progId
  oldSize : oldDex.data.size = Dex.size.toNat
  dexSpan : SpanValid b.dexData Dex.size
  dexWritable : metaIsWritable metas b.dexKey = true
  vaultWritable : metaIsWritable metas b.vaultPdaKey = true
  systemKey : b.tx.key (5 : Fin 6) = systemProgId
  tokenKey : b.tx.key (4 : Fin 6) = splTokenProgId
  bump : UInt8
  decimals : UInt8
  freeze : UInt8
  top : SvmState
  allocated : SvmState
  assigned : SvmState
  initialized : SvmState
  topHandler : top.cpiHandler = hCpi
  topStackLow : 1024 ≤ top.stackSp.toNat
  topStackHigh : top.stackSp.toNat ≤ STACK_MEM_HI.toNat
  topFrame : MemStackOr b.tx.sPre top (fun x =>
    inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
    inSpan (b.tx.slotPtr 3 + ABI.accLamportsOffset) 8 x)
  allocate : CPI.systemAllocateSigned b.sysProgPtr b.vaultPdaPtr 165 TAG_DEX_VAULT
    (AccountView.keyPtr b.dexPtr) bump top = .ok () allocated
  assign : CPI.systemAssignSigned b.sysProgPtr b.vaultPdaPtr (AccountView.keyPtr b.tokProgPtr)
    TAG_DEX_VAULT (AccountView.keyPtr b.dexPtr) bump allocated = .ok () assigned
  initToken : CPI.tokenInitializeAccount3 b.tokProgPtr b.vaultPdaPtr b.mintPtr
    (AccountView.keyPtr b.vaultPdaPtr) assigned = .ok () initialized
  finish : finishDex b bump decimals freeze initialized = .ok () sPost

private theorem initDex_prefix {c : Chain} {p : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave p hCpi)
    (hB : AgaveTxBounds c metas signers ix) {sPost : SvmState}
    (hRun : handleInitDex ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) =
      .ok () sPost) :
    ∃ b : Lifecycle.InitDexAccs.Bundle c metas signers ix p, Nonempty (InitDexCalls b hCpi sPost) := by
  let s0 := serializeTxWithCpi c metas signers ix p hCpi
  change handleInitDex ACC_MEM_LO s0 = .ok () sPost at hRun
  have hs0Def : { s0 with cpiHandler := defaultCpiHandler } = serializeTx c metas signers ix p := by
    have hr := (serializeTx_resets_runtime c metas signers ix p).2.2.1
    change { serializeTxWithCpi c metas signers ix p hCpi with cpiHandler := defaultCpiHandler } =
      serializeTx c metas signers ix p
    unfold serializeTxWithCpi
    cases hs : serializeTx c metas signers ix p
    rw [hs] at hr; dsimp only at hr; subst hr; rfl
  unfold handleInitDex at hRun
  step hRun into ⟨_, _, _, _, _, _, _, _⟩, sUnp, hUnp
  have hsUnp := PureM.eq_state ((wire% pureM_unpack_initDex) _) hUnp
  have hUnp0 := (wire% cpiFree_unpack_initDex) ACC_MEM_LO defaultCpiHandler s0 sUnp _ hUnp
  rw [hsUnp, hs0Def] at hUnp0
  obtain ⟨_, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.InitDexAccs.unpack_sound hB hUnp0
  rw [hsUnp] at hRun
  have hs0PreMem : s0.mem = b.tx.sPre.mem := serializeTxWithCpi_mem c metas signers ix p hCpi
  have hs0Cpi : s0.cpiHandler = hCpi := rfl
  have hs0Sp : s0.stackSp = STACK_MEM_HI := rfl
  have hs0Slot : s0.slot = b.tx.sPre.slot := rfl
  have hs0Caller : s0.callerProgramId = b.tx.sPre.callerProgramId := rfl
  have nd := b.allNonDup
  let d : Fin 6 := 0; let a : Fin 6 := 1; let m : Fin 6 := 2
  let v : Fin 6 := 3; let tk : Fin 6 := 4; let sy : Fin 6 := 5
  peelReqID hRun
  peelPureID hRun using (PureM.requireSigner _)
  step hRun into ⟨⟩, sWV, hWV
  have hsWV := PureM.eq_state (PureM.requireWritable _) hWV
  rw [hsWV] at hWV hRun
  have hWVPre := (wire% cpiFree_requireWritable) _ defaultCpiHandler s0 s0 () hWV
  rw [hs0Def] at hWVPre
  have hWrtV : metaIsWritable metas b.vaultPdaKey = true := (b.tx.lift_checkWritable (nd v) hWVPre).1
  peelPureID hRun using (PureM.isSigner _)
  peelReqID hRun
  step hRun into ⟨⟩, sFD, hFD
  have hpFD : PureM (AccountView.requireWritable (b.tx.slotPtr 0) >>= fun _ =>
      checkOwned (b.tx.slotPtr 0) b.tx.progIdPtr Dex.size >>= fun _ =>
      checkUninitErr (b.tx.slotPtr 0)) :=
    PureM.bind (PureM.requireWritable _) fun _ =>
      PureM.bind ((wire% pureOwnedCM) _ _ _) fun _ => (wire% pureUninitCM) _ _
  have hsFD := PureM.eq_state hpFD hFD
  rw [hsFD] at hFD hRun
  have hFDPre := (wire% cpiFree_checkFresh) _ _ _ defaultCpiHandler s0 s0 () hFD
  rw [hs0Def] at hFDPre
  obtain ⟨wD, hFDPre⟩ := bind_pureM_unit_ok (PureM.requireWritable _) hFDPre
  have hWrtD : metaIsWritable metas b.dexKey = true := (b.tx.lift_checkWritable (nd d) wD).1
  obtain ⟨oD, hFDPre⟩ := bind_pureM_unit_ok ((wire% pureOwnedCM) _ _ _) hFDPre
  obtain ⟨_, oldD, hd, hDOwn, sd, vd⟩ := b.tx.lift_checkOwned (nd d) (by decide) oD
  change c.accts b.dexKey = some oldD at hd
  step hRun into ⟨⟩, sCT, hCT
  have hsCT := PureM.eq_state ((wire% pureM_coreTokenProg) _) hCT
  rw [hsCT] at hCT hRun
  have hTokId0 : accKey b.tx.sPre (b.tx.slotPtr 4) = splTokenProgId := by
    change readPubkey b.tx.sPre (AccountView.keyPtr (b.tx.slotPtr 4)) = splTokenProgId
    rw [← (wire% readPubkey_eq_of_mem_eq) hs0PreMem]
    exact ((wire% core_checkTokenProg_ok) hCT).1
  have hTokKey : b.tx.key tk = splTokenProgId := by
    have hK := b.tx.lift_read_keyPtr (nd tk)
    change readPubkey b.tx.sPre (AccountView.keyPtr (b.tx.slotPtr 4)) = b.tx.key tk at hK
    rw [← hK]; exact hTokId0
  step hRun into ⟨⟩, sCS, hCS
  have hsCS := PureM.eq_state ((wire% pureM_coreSysProg) _) hCS
  rw [hsCS] at hCS hRun
  have hSysId0 : accKey b.tx.sPre (b.tx.slotPtr 5) = systemProgId := by
    change readPubkey b.tx.sPre (AccountView.keyPtr (b.tx.slotPtr 5)) = systemProgId
    rw [← (wire% readPubkey_eq_of_mem_eq) hs0PreMem]
    exact ((wire% core_checkSysProg_ok) hCS).1
  have hSysIdS0 : accKey s0 (b.tx.slotPtr 5) = systemProgId := ((wire% core_checkSysProg_ok) hCS).1
  have hSysKey : b.tx.key sy = systemProgId := by
    have hK := b.tx.lift_read_keyPtr (nd sy)
    change readPubkey b.tx.sPre (AccountView.keyPtr (b.tx.slotPtr 5)) = b.tx.key sy at hK
    rw [← hK]; exact hSysId0
  step hRun into bump, sBump, hBump
  rw [PureM.eq_state (PureM.loadU8 _ _) hBump] at hRun
  step hRun into decimals, sDec, hDec
  rw [PureM.eq_state (PureM.loadU8 _ _) hDec] at hRun
  step hRun into freeze, sFreeze, hFreeze
  rw [PureM.eq_state (PureM.loadU8 _ _) hFreeze] at hRun
  peelPureID hRun using (PureM.loadU64 _ _)
  peelReqID hRun
  peelPureID hRun using (PureM.requireKeyEq _ _ _)
  peelPureID hRun using (PureM.dataLen _)
  peelReqID hRun
  peelPureID hRun using (PureM.loadU8 _ _)
  peelReqID hRun
  peelPureID hRun using (PureM.loadU8 _ _)
  peelReqID hRun
  obtain ⟨sFrz, hFrz, hRun⟩ := Percolator.Verify.KernelSpecs.do_if_jp_ok hRun
  have hsFrz : sFrz = s0 := by
    split at hFrz
    · exact ((require_ok_iff ..).mp hFrz).2
    · exact ((pure_ok_iff ..).mp hFrz).2
  rw [hsFrz] at hRun
  peelPureID hRun using (PureM.lamports _)
  obtain ⟨s1, hTr, hRun⟩ := Percolator.Verify.KernelSpecs.do_if_jp_ok hRun
  have hSysI := b.tx.slot_info (nd sy)
  have hAdmI := b.tx.slot_info (nd a)
  have hVaultI := b.tx.slot_info (nd v)
  have hMintI := b.tx.slot_info (nd m)
  have hTokI := b.tx.slot_info (nd tk)
  have hDexI := b.tx.slot_info (nd d)
  have hd0 : d.val = 0 := rfl; have ha1 : a.val = 1 := rfl; have hm2 : m.val = 2 := rfl
  have hv3 : v.val = 3 := rfl; have htk4 : tk.val = 4 := rfl; have hsy5 : sy.val = 5 := rfl
  rw [hsy5] at hSysI; rw [ha1] at hAdmI; rw [hv3] at hVaultI
  rw [hm2] at hMintI; rw [htk4] at hTokI; rw [hd0] at hDexI
  have hMax10240 : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hKeyOff : ABI.accKeyOffset.toNat = 8 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have h200 : (200 : UInt64).toNat = 200 := rfl
  have h224 : (224 : UInt64).toNat = 224 := rfl
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have hDisjAdmV : spansDisjoint (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8
      (b.tx.slotPtr 3 + ABI.accLamportsOffset) 8 := by
    have hD13 := (wire% bundle_nonDup_disj_slots) b.tx (by decide : a ≠ v) (nd a) (nd v)
    rw [ha1, hv3] at hD13
    have hP1 := u64_add_toNat_noWrap (a := b.tx.slotPtr 1) (b := ABI.accLamportsOffset) (by omega)
    have hP3 := u64_add_toNat_noWrap (a := b.tx.slotPtr 3) (b := ABI.accLamportsOffset) (by omega)
    unfold spansDisjoint; rw [hP1, hP3, h72, h8]
    rcases hD13 with hL | hR
    · left; omega
    · right; omega
  have hS1Prop : MemStackOr b.tx.sPre s1 (fun x =>
        inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
        inSpan (b.tx.slotPtr 3 + ABI.accLamportsOffset) 8 x) ∧
      s1.cpiHandler = hCpi ∧ s1.slot = b.tx.sPre.slot ∧ s1.callerProgramId = b.tx.sPre.callerProgramId ∧
      (s1.stackSp = STACK_MEM_HI ∨ s1.stackSp = STACK_MEM_HI - 200) := by
    split at hTr
    · obtain ⟨hSp1, hH1, hCal1, hSl1, _, _, _, _, _, _, _, hMem1⟩ :=
        systemTransfer_ok hPol hs0Cpi (by rw [hs0Sp]; decide) (by rw [hs0Sp]; exact Nat.le_refl _)
          hSysI.1 (by omega) hSysIdS0 hAdmI.1 (by omega) hVaultI.1 (by omega) hDisjAdmV hTr
      have hMem1' : MemStackOr b.tx.sPre s1 (fun x =>
          inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
          inSpan (b.tx.slotPtr 3 + ABI.accLamportsOffset) 8 x) := fun x hx =>
        (hMem1 x hx).trans (congrFun hs0PreMem x)
      exact ⟨hMem1', hH1.trans hs0Cpi, hSl1.trans hs0Slot, hCal1.trans hs0Caller, Or.inr (by rw [hSp1, hs0Sp])⟩
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hTr
      exact ⟨fun x _ => congrFun hs0PreMem x, hs0Cpi, hs0Slot, hs0Caller, Or.inl hs0Sp⟩
  obtain ⟨hMem1, hH1, hSl1, hCal1, hSp1⟩ := hS1Prop
  have hLow : 1024 ≤ s1.stackSp.toNat := by
    rcases hSp1 with h | h <;> rw [h] <;> decide
  have hHigh : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rcases hSp1 with h | h <;> rw [h] <;> decide
  step hRun into ⟨⟩, s2, hAlloc
  step hRun into ⟨⟩, s3, hAssign
  step hRun into ⟨⟩, s4, hInit
  exact ⟨b, ⟨⟨oldD, hd, hDOwn, sd, vd, hWrtD, hWrtV, hSysKey, hTokKey, bump, decimals,
    freeze, s1, s2, s3, s4, hH1, hLow, hHigh, hMem1, hAlloc, hAssign, hInit, hRun⟩⟩⟩

private structure VaultReady (b : Lifecycle.InitDexAccs.Bundle c metas signers ix progId)
    (s : SvmState) : Prop where
  frame : MemStackOr b.tx.sPre s (fun x =>
    inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨ b.tx.inDirtySlots [3] x)
  mintKey : readPubkey s (AccountView.keyPtr b.mintPtr) = b.mintKey
  vaultKey : readPubkey s (AccountView.keyPtr b.vaultPdaPtr) = b.vaultPdaKey
  programOwner : accOwner s b.vaultPdaPtr = splTokenProgId
  len : s.readU64 (b.vaultPdaPtr + ABI.accDataLenOffset) = 165
  mint : splMint s b.vaultPdaPtr = b.mintKey
  authority : splOwner s b.vaultPdaPtr = b.vaultPdaKey
  amount : splBalance s b.vaultPdaPtr = 0
  state : splState s b.vaultPdaPtr = 1
  delegate : s.readU32 (AccountView.dataPtr b.vaultPdaPtr + 72) = 0
  closeAuthority : s.readU32 (AccountView.dataPtr b.vaultPdaPtr + 129) = 0

private theorem slot_prefix {c m sg ix p k} (b : TxSlotBundle c m sg ix p k)
    {i : Fin k} (nd : b.nonDup i = true) {n : UInt64} (fit : n.toNat ≤ 10328) :
    SpanValid (b.slotPtr i.val) n := by
  have h := b.slot_info nd
  have sep : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have grow : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  exact ⟨by omega, by omega⟩

private theorem dirty_of_prefix {c m sg ix p k} (b : TxSlotBundle c m sg ix p k)
    {i : Fin k} (nd : b.nonDup i = true) {dirty : List Nat} (hi : i.val ∈ dirty)
    {n x : UInt64} (fit : n.toNat ≤ 10328) (hx : inSpan (b.slotPtr i.val) n x) :
    b.inDirtySlots dirty x := by
  refine ⟨i, hi, nd, ?_⟩
  change inSpanNat _ (88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat) _
  have grow : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  unfold inSpan at hx
  unfold inSpanNat
  omega

private def vaultCpiWrites (b : Lifecycle.InitDexAccs.Bundle c m sg ix p) (x : Ptr) : Prop :=
  inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨ inSpan (b.tx.slotPtr 3 + 40) 213 x

private theorem coarse_vault_frame {c m sg ix p}
    (b : Lifecycle.InitDexAccs.Bundle c m sg ix p) {x : Ptr} (h : vaultCpiWrites b x) :
    b.tx.inDirtySlots [1, 3] x := by
  rcases h with h | h
  · exact dirty_of_prefix b.tx (b.allNonDup (1 : Fin 6)) (by decide) (n := 80) (by decide)
      ((slot_prefix b.tx (b.allNonDup (1 : Fin 6)) (n := 80) (by decide)).inSpan_sub (by decide) h)
  · exact dirty_of_prefix b.tx (b.allNonDup (3 : Fin 6)) (by decide) (n := 253) (by decide)
      ((slot_prefix b.tx (b.allNonDup (3 : Fin 6)) (n := 253) (by decide)).inSpan_sub (by decide) h)

private theorem vault_header_key {c m sg ix p} (b : Lifecycle.InitDexAccs.Bundle c m sg ix p)
    {s : SvmState} (frame : MemStackOr b.tx.sPre s (vaultCpiWrites b)) :
    readPubkey s (AccountView.keyPtr b.vaultPdaPtr) = b.vaultPdaKey := by
  have nd := b.allNonDup
  let a : Fin 6 := 1
  let v : Fin 6 := 3
  have disj := (wire% bundle_nonDup_disj_slots) b.tx (by decide : a ≠ v) (nd a) (nd v)
  have ha := b.tx.slot_info (nd a)
  have hv := b.tx.slot_info (nd v)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have key := keyPtr_toNat_of_lt (a := b.tx.slotPtr v.val) (by omega)
  have payer := ptr_add_genesis (base := b.tx.slotPtr a.val) ABI.accLamportsOffset 72 (by omega)
  have rest := ptr_add_genesis (base := b.tx.slotPtr v.val) 40 40 (by omega)
  refine ((wire% readPubkey_eq_of_disj_W) (b.tx.keyPtr_spanValid (nd v)) frame ?_).trans
    (b.tx.lift_read_keyPtr (nd v))
  intro x hx hw
  unfold inSpan at hx
  rw [key, h32] at hx
  rcases hw with hl | hr
  · unfold inSpan at hl
    change (b.tx.slotPtr a.val + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
      x.toNat < (b.tx.slotPtr a.val + ABI.accLamportsOffset).toNat + (8 : UInt64).toNat at hl
    rw [payer, h8] at hl
    rcases disj with dl | dr <;> omega
  · unfold inSpan at hr
    change (b.tx.slotPtr v.val + 40).toNat ≤ x.toNat ∧ _ at hr
    rw [rest] at hr
    omega

private structure VaultAssigned (b : Lifecycle.InitDexAccs.Bundle c m sg ix p)
    (s : SvmState) (hCpi : VerifyCpiHandler) : Prop where
  frame : MemStackOr b.tx.sPre s (vaultCpiWrites b)
  handler : s.cpiHandler = hCpi
  stackLow : 224 ≤ s.stackSp.toNat
  stackHigh : s.stackSp.toNat ≤ STACK_MEM_HI.toNat

private theorem initDex_allocate_assign {c : Chain} {p : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    {b : Lifecycle.InitDexAccs.Bundle c metas signers ix p}
    (hPol : CpiPolicyAgave p hCpi) (r : InitDexCalls b hCpi sPost) :
    VaultAssigned b r.assigned hCpi := by
  let d : Fin 6 := 0
  let v : Fin 6 := 3
  let t : Fin 6 := 4
  let y : Fin 6 := 5
  have nd := b.allNonDup
  have hv := b.tx.slot_info (nd v)
  have hy := b.tx.slot_info (nd y)
  have hd := b.tx.keyPtr_spanValid (nd d)
  have ht := b.tx.keyPtr_spanValid (nd t)
  have hLoD : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr b.dexPtr).toNat := by
    have h := b.tx.slot_info (nd d)
    have hk := keyPtr_toNat_of_lt (a := b.tx.slotPtr d.val) (by omega)
    change ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.tx.slotPtr d.val)).toNat
    omega
  have hLoT : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr b.tokProgPtr).toNat := by
    have h := b.tx.slot_info (nd t)
    have hk := keyPtr_toNat_of_lt (a := b.tx.slotPtr t.val) (by omega)
    change ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.tx.slotPtr t.val)).toNat
    omega
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have h200 : (200 : UInt64).toNat = 200 := rfl
  have h224 : (224 : UInt64).toNat = 224 := rfl
  have h213 : (213 : UInt64).toNat = 213 := rfl
  have hv40 := ownerPtr_toNat_of_lt (a := b.tx.slotPtr v.val) (by omega)
  have hv72 := ptr_add_genesis (base := b.tx.slotPtr v.val) ABI.accLamportsOffset 72 (by omega)
  have hv80 := ptr_add_genesis (base := b.tx.slotPtr v.val) ABI.accDataLenOffset 80 (by omega)
  have hv88 := dataPtr_toNat_of_lt (a := b.tx.slotPtr v.val) (by omega)
  have hTop : MemStackOr b.tx.sPre r.top (vaultCpiWrites b) := r.topFrame.weaken fun x hx => by
    rcases hx with hp | hx
    · exact Or.inl hp
    · right
      unfold inSpan at hx ⊢
      change _ ≤ x.toNat ∧ _ at hx
      change (AccountView.ownerPtr (b.tx.slotPtr v.val)).toNat ≤ x.toNat ∧
        x.toNat < (AccountView.ownerPtr (b.tx.slotPtr v.val)).toNat + 213
      change (b.tx.slotPtr v.val + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
        x.toNat < (b.tx.slotPtr v.val + ABI.accLamportsOffset).toNat + 8 at hx
      omega
  have hSys {s : SvmState} (fr : MemStackOr b.tx.sPre s (vaultCpiWrites b)) :
      accKey s b.sysProgPtr = systemProgId :=
    ((b.tx.slot_hdr_info_of_unchanged (nd y)
      ((cpi% slot_hdr_unchanged_of_memStackOr) b.tx (fr.weaken (fun _ hx => coarse_vault_frame b hx))
        (nd y) (by decide))).1.trans r.systemKey)
  have hTopLo := r.topStackLow
  have hTopHi := r.topStackHigh
  have hVaultBound : b.vaultPdaPtr.toNat + 88 + (165 : UInt64).toNat < 2 ^ 64 := by
    change (b.tx.slotPtr v.val).toNat + 88 + 165 < 2 ^ 64
    have hGrow : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    omega
  obtain ⟨hSp2, _, hHand2, _, _, _, _, _, _, _, _, hAlloc⟩ :=
    systemAllocateSigned_memStackOr hPol r.topHandler (by omega) hTopHi hy.1
      (by change (b.tx.slotPtr y.val).toNat + 88 < 2 ^ 64; omega) (hSys hTop) hv.1
      hVaultBound hLoD hd.2 r.allocate
  have h2 : MemStackOr b.tx.sPre r.allocated (vaultCpiWrites b) :=
    hTop.trans_same (hAlloc.weaken fun x hx => by
      right
      unfold inSpan
      change (AccountView.ownerPtr (b.tx.slotPtr v.val)).toNat ≤ x.toNat ∧
        x.toNat < (AccountView.ownerPtr (b.tx.slotPtr v.val)).toNat + 213
      rcases hx with hLen | hData
      · unfold inSpan at hLen
        change (b.tx.slotPtr v.val + ABI.accDataLenOffset).toNat ≤ x.toNat ∧
          x.toNat < (b.tx.slotPtr v.val + ABI.accDataLenOffset).toNat + 8 at hLen
        omega
      · unfold inSpanNat at hData
        change (AccountView.dataPtr (b.tx.slotPtr v.val)).toNat ≤ x.toNat ∧
          x.toNat < (AccountView.dataPtr (b.tx.slotPtr v.val)).toNat + 165 at hData
        omega)
  have sp2Nat : r.allocated.stackSp.toNat = r.top.stackSp.toNat - 200 := by
    rw [hSp2, u64_sub_toNat_noWrap (by omega), h200]
  obtain ⟨hSp3, _, hHand3, _, _, _, hAssign⟩ :=
    systemAssignSigned_memStackOr hPol (hHand2.trans r.topHandler) (by omega) (by omega) hy.1
      (by change (b.tx.slotPtr y.val).toNat + 88 < 2 ^ 64; omega) (hSys h2) hv.1
      (by change (b.tx.slotPtr v.val).toNat + 88 < 2 ^ 64; omega)
      hLoT ht.2 hLoD hd.2 r.assign
  have sp3Nat : r.assigned.stackSp.toNat = r.allocated.stackSp.toNat - 224 := by
    rw [hSp3, u64_sub_toNat_noWrap (by omega), h224]
  refine ⟨h2.trans_same (hAssign.weaken ?_), hHand3.trans (hHand2.trans r.topHandler),
    by omega, by omega⟩
  intro x hx
  right
  unfold inSpanNat at hx
  unfold inSpan
  change (AccountView.ownerPtr (b.tx.slotPtr v.val)).toNat ≤ x.toNat ∧
    x.toNat < (AccountView.ownerPtr (b.tx.slotPtr v.val)).toNat + 213
  change (AccountView.ownerPtr (b.tx.slotPtr v.val)).toNat ≤ x.toNat ∧
    x.toNat < (AccountView.ownerPtr (b.tx.slotPtr v.val)).toNat + 32 at hx
  omega

private theorem initDex_vault {c : Chain} {p : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    {b : Lifecycle.InitDexAccs.Bundle c metas signers ix p}
    (hPol : CpiPolicyAgave p hCpi) (r : InitDexCalls b hCpi sPost) :
    VaultReady b r.initialized := by
  let v : Fin 6 := 3
  let t : Fin 6 := 4
  let m : Fin 6 := 2
  have nd := b.allNonDup
  have hv := b.tx.slot_info (nd v)
  have ht := b.tx.slot_info (nd t)
  have hm := b.tx.slot_info (nd m)
  have hGrow : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have ⟨pre, hand, lo, hi⟩ := initDex_allocate_assign hPol r
  have hPre := pre.weaken (fun _ hx => coarse_vault_frame b hx)
  have hTok : accKey r.assigned b.tokProgPtr = splTokenProgId :=
    ((b.tx.slot_hdr_info_of_unchanged (nd t)
      ((cpi% slot_hdr_unchanged_of_memStackOr) b.tx hPre (nd t) (by decide))).1.trans r.tokenKey)
  have hHasMint : accKey r.assigned b.mintPtr = b.mintKey :=
    (b.tx.slot_hdr_info_of_unchanged (nd m)
      ((cpi% slot_hdr_unchanged_of_memStackOr) b.tx hPre (nd m) (by decide))).1
  have hHasVault := vault_header_key b pre
  have hKL : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr b.vaultPdaPtr).toNat := by
    have hk := keyPtr_toNat_of_lt (a := b.tx.slotPtr v.val) (by omega)
    change ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.tx.slotPtr v.val)).toNat
    omega
  have hKN := (b.tx.keyPtr_spanValid (nd v)).2
  have hTokN : b.tokProgPtr.toNat + 88 < 2 ^ 64 := by
    change (b.tx.slotPtr t.val).toNat + 88 < 2 ^ 64
    omega
  have hVaultN : b.vaultPdaPtr.toNat + 253 < 2 ^ 64 := by
    change (b.tx.slotPtr v.val).toNat + 253 < 2 ^ 64
    omega
  have hMintN : b.mintPtr.toNat + 170 < 2 ^ 64 := by
    change (b.tx.slotPtr m.val).toNat + 170 < 2 ^ 64
    omega
  obtain ⟨_, _, _, _, hOwner, hLen, _, hMint, hAuthority, hAmount, hState, hDel, _, hInit⟩ :=
    tokenInitializeAccount3_memStackOr hPol hand lo hi ht.1 hTokN hTok hv.1 hVaultN hm.1
      hMintN hKL hKN r.initToken
  have hClose := initialize_closeAuthority_zero hPol hand lo hi ht.1 hTokN hTok hv.1
    hVaultN hKL hKN r.initToken
  have hData := dataPtr_toNat_of_lt (a := b.tx.slotPtr v.val) (by omega)
  have hOwnerPtr := ownerPtr_toNat_of_lt (a := b.tx.slotPtr v.val) (by omega)
  have fr := pre.trans_same (hInit.weaken fun x hx => by
    right
    unfold inSpanNat at hx
    unfold inSpan
    change (AccountView.dataPtr (b.tx.slotPtr v.val)).toNat ≤ x.toNat ∧
      x.toNat < (AccountView.dataPtr (b.tx.slotPtr v.val)).toNat + 165 at hx
    change (AccountView.ownerPtr (b.tx.slotPtr v.val)).toNat ≤ x.toNat ∧
      x.toNat < (AccountView.ownerPtr (b.tx.slotPtr v.val)).toNat + 213
    omega)
  have hxMint := (b.tx.slot_hdr_info_of_unchanged (nd m)
    ((cpi% slot_hdr_unchanged_of_memStackOr) b.tx
      (fr.weaken (fun _ hx => coarse_vault_frame b hx)) (nd m) (by decide))).1
  refine ⟨fr.weaken ?_, hxMint, vault_header_key b fr, hOwner, hLen, hMint.trans hHasMint,
    hAuthority.trans hHasVault, hAmount, hState, hDel, hClose⟩
  intro x hx
  rcases hx with hp | hx
  · exact Or.inl hp
  · exact Or.inr (dirty_of_prefix b.tx (nd v) (by decide) (n := 253) (by decide)
      ((slot_prefix b.tx (nd v) (n := 253) (by decide)).inSpan_sub (by decide) hx))

private theorem untouched_some_eq {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    {W : UInt64 → Prop} {DirtyKeys : Pubkey → Prop}
    (hB : AgaveTxBounds c metas signers ix)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x →
      sPost.mem x = (serializeTxWithCpi c metas signers ix progId hCpi).mem x)
    (hDisj : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ¬ DirtyKeys (metas[j]'hj).key →
      ∀ x : UInt64, inSlotHeaderOrData (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
        (c.acctOrEmpty (metas[j]'hj).key).data.size x → ¬ W x)
    {k : Pubkey} {a : ChainAcct} (hk : c.accts k = some a) (hClean : ¬ DirtyKeys k) :
    ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧
      a'.owner = a.owner ∧ a'.data = a.data ∧ a'.executable = a.executable :=
  commitTx_preserves_acct_outside_written_slots c metas signers ix progId hCpi sPost W k a hB hk
    hMem (fun j hj hnd hkj x hx =>
      hDisj j hj hnd (hkj ▸ hClean) x (by
        have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by
          unfold Chain.acctOrEmpty; rw [hkj, hk]
        rw [hOr]; exact hx))

private theorem untouched_none_size_zero {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    {W : UInt64 → Prop} {DirtyKeys : Pubkey → Prop}
    (hB : AgaveTxBounds c metas signers ix)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x →
      sPost.mem x = (serializeTxWithCpi c metas signers ix progId hCpi).mem x)
    (hDisj : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ¬ DirtyKeys (metas[j]'hj).key →
      ∀ x : UInt64, inSlotHeaderOrData (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
        (c.acctOrEmpty (metas[j]'hj).key).data.size x → ¬ W x)
    {k : Pubkey} (hk : c.accts k = none) (hClean : ¬ DirtyKeys k)
    {a' : ChainAcct} (hk' : (commitTx c metas signers sPost).accts k = some a') :
    a'.owner = Pubkey.zero ∧ a'.data.size = 0 :=
  commitTx_preserves_universal_acct_pred
    (fun k0 a => c.accts k0 = none → ¬ DirtyKeys k0 → a.owner = Pubkey.zero ∧ a.data.size = 0)
    (fun _ _ _ h hNone hCl => h hNone hCl)
    (fun _ _ _ _ => ⟨rfl, rfl⟩)
    c metas signers ix progId hCpi sPost W hB
    (fun k0 _ hSome hNone => by rw [hSome] at hNone; cases hNone)
    hMem
    (fun k0 j hj hkj hnd _ ⟨x, hx, hW⟩ _ hCl0 =>
      absurd hW (hDisj j hj hnd (hkj ▸ hCl0) x (hkj ▸ hx)))
    k a' hk' hk hClean

private theorem initDex_commit (w : TypedWorld) {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {mintKey payer : Pubkey}
    (g : CleanGenesis w c mintKey payer) (keys : InitDexKeys w metas mintKey payer)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave w.progId hCpi)
    (hB : AgaveTxBounds c metas signers ix) {sPost : SvmState}
    (hRun : handleInitDex ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) =
      .ok () sPost) :
    w.Inv (commitTx c metas signers sPost) ∧
      GenesisFields w (commitTx c metas signers sPost) mintKey := by
  obtain ⟨b, ⟨r⟩⟩ := initDex_prefix hPol hB hRun
  obtain ⟨hMem4Dirty, hMKey4, hVKey4, hOwn4, hDL4, hMint4, hSplOwner4,
    hBal4, hState4, hDel4, hClose4⟩ := initDex_vault hPol r
  let s4 := r.initialized
  let oldD := r.oldDex
  have hd := r.oldLookup
  have hDOwn := r.oldOwner
  have sd := r.oldSize
  have vd := r.dexSpan
  have hWrtD := r.dexWritable
  have hWrtV := r.vaultWritable
  let d : Fin 6 := 0
  let a : Fin 6 := 1
  let m : Fin 6 := 2
  let v : Fin 6 := 3
  have nd := b.allNonDup
  have hAdmI := b.tx.slot_info (nd a)
  have h88n : (88 : UInt64).toNat = 88 := rfl
  have hVaultI := b.tx.slot_info (nd v)
  have hDexI := b.tx.slot_info (nd d)
  have hd0 : d.val = 0 := rfl
  have ha1 : a.val = 1 := rfl
  have hv3 : v.val = 3 := rfl
  rw [ha1] at hAdmI
  rw [hv3] at hVaultI
  rw [hd0] at hDexI
  have hData3 := dataPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)
  have hData0 := dataPtr_toNat_of_lt (a := b.tx.slotPtr 0) (by omega)
  have hMax10240 : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have ds : Dex.size.toNat ≤ (b.tx.acct d).data.size := by
    unfold TxSlotBundle.acct; change Dex.size.toNat ≤ (c.acctOrEmpty b.dexKey).data.size
    rw [(wire% acctOrEmpty_some_eq) hd, sd]; exact Nat.le_refl _
  have hMintKI := b.tx.keyPtr_spanValid (nd m)
  have hVaultKI := b.tx.keyPtr_spanValid (nd v)
  have hDisjD2 := (spec% dataKeyDisj) b.tx (by decide : m ≠ d) (nd d) (nd m) ds
  have hDisjD3 := (spec% dataKeyDisj) b.tx (by decide : v ≠ d) (nd d) (nd v) ds
  obtain ⟨hRecord, hMemTail⟩ := (spec% genesisRecord) vd hMintKI hVaultKI hDisjD2 hDisjD3 r.finish
  let W : UInt64 → Prop := fun x =>
    inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
    inSpan b.dexData Dex.size x ∨
    b.tx.inDirtySlots [3] x
  have hFrame : MemStackOr b.tx.sPre sPost W :=
    (hMem4Dirty.trans hMemTail).weaken fun x hx => by
      rcases hx with (h1 | h3) | hx
      · exact Or.inl h1
      · exact Or.inr (Or.inr h3)
      · exact Or.inr (Or.inl hx)
  have hdPost := commitTx_writable_at_slot c metas signers sPost hWrtD
    (Nat.lt_of_lt_of_le d.isLt b.tx.hLen) rfl (b.tx.hNonDup d (nd d))
  have hvPost := commitTx_writable_at_slot c metas signers sPost hWrtV
    (Nat.lt_of_lt_of_le v.isLt b.tx.hLen) rfl (b.tx.hNonDup v (nd v))
  let dPost := readChainAcctFromSlot sPost b.dexKey (b.tx.slotPtr 0)
    (c.acctOrEmpty b.dexKey).executable
  let vPost := readChainAcctFromSlot sPost b.vaultPdaKey (b.tx.slotPtr 3)
    (c.acctOrEmpty b.vaultPdaKey).executable
  have hdPost' : (commitTx c metas signers sPost).accts b.dexKey = some dPost := hdPost
  have hvPost' : (commitTx c metas signers sPost).accts b.vaultPdaKey = some vPost := hvPost
  let DirtyKeys : Pubkey → Prop := fun k => k = b.dexKey ∨ k = b.vaultPdaKey
  have hDisjDirty : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ¬ DirtyKeys (metas[j]'hj).key →
      ∀ x : UInt64, inSlotHeaderOrData (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
        (c.acctOrEmpty (metas[j]'hj).key).data.size x → ¬ W x := fun j hj hnd hCl x hx hW => by
    rcases hW with h1 | hDex | hDirty
    · exact absurd h1 ((wire% lamports_disj_inSlotHeaderOrData) b.tx (nd a) j hj hnd x hx)
    · have hD0 : b.tx.inDirtyDataSlots [0] x :=
        (wire% inDirtyDataSlots_sub) b.tx (nd d) (by rw [hd0]; simp) ds hDex
      exact absurd hD0 ((wire% disj_of_inDirtyDataSlots) b.tx DirtyKeys (fun i hi => by
        left; have : i = d := Fin.ext (List.mem_singleton.mp hi); subst this; rfl) j hj hnd hCl x hx)
    · exact absurd hDirty ((wire% disj_of_inDirtySlots) b.tx DirtyKeys (fun i hi => by
        right; have : i = v := Fin.ext (List.mem_singleton.mp hi); subst this; rfl) j hj hnd hCl x hx)
  have hKeyAt (i : Fin 6) : (metas[i.val]?.map TxAccMeta.key) = some (b.tx.key i) := by
    rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le i.isLt b.tx.hLen)]
    rfl
  have hDKey : b.dexKey = w.dexKey := Option.some.inj ((hKeyAt d).symm.trans keys.dex)
  have hVKey : b.vaultPdaKey = w.vaultKey := Option.some.inj ((hKeyAt v).symm.trans keys.vault)
  have hMKey : b.mintKey = mintKey := Option.some.inj ((hKeyAt m).symm.trans keys.mint)
  have hDJV := (wire% bundle_nonDup_disj_slots) b.tx (by decide : d ≠ v) (nd d) (nd v)
  rw [hd0, hv3] at hDJV
  have h253 : (253 : UInt64).toNat = 253 := rfl
  have hTailV : SpanValid (b.tx.slotPtr 3) 253 := slot_prefix b.tx (nd v) (by decide)
  have hVAgree : AccMemUnchanged s4 sPost (b.tx.slotPtr 3) 253 := by
    apply hMemTail.accMemUnchanged hTailV
    intro x hx hxD
    unfold inSpan at hx hxD
    change (AccountView.dataPtr (b.tx.slotPtr 0)).toNat ≤ x.toNat ∧
      x.toNat < (AccountView.dataPtr (b.tx.slotPtr 0)).toNat + Dex.size.toNat at hxD
    rw [hData0] at hxD
    rcases hDJV with h | h <;> omega
  have hDexHead : SpanValid (b.tx.slotPtr 0) 88 := slot_prefix b.tx (nd d) (by decide)
  have hDexHdrAgree : AccMemUnchanged b.tx.sPre sPost (b.tx.slotPtr 0) 88 := by
    apply hFrame.accMemUnchanged hDexHead
    intro x hx hw
    unfold inSpan at hx
    rcases hw with hLam | hDex | ⟨i, hi, hnd, hSlot⟩
    · have hDA := (wire% bundle_nonDup_disj_slots) b.tx (by decide : d ≠ a) (nd d) (nd a)
      rw [hd0, ha1] at hDA
      unfold inSpan at hLam
      rw [ptr_add_genesis (base := b.tx.slotPtr 1) ABI.accLamportsOffset 72 (by omega), h8] at hLam
      rcases hDA with hl | hr <;> omega
    · unfold inSpan at hDex
      change (AccountView.dataPtr (b.tx.slotPtr 0)).toNat ≤ x.toNat ∧ _ at hDex
      rw [hData0] at hDex
      omega
    · have hi' : i = v := Fin.ext (List.mem_singleton.mp hi)
      subst i
      change inSpanNat (b.tx.slotPtr 3)
        (88 + (b.tx.acct v).data.size + ABI.maxPermittedDataIncrease.toNat) x at hSlot
      unfold inSpanNat at hSlot
      rcases hDJV with hl | hr <;> omega
  have hDPostOwn : dPost.owner = w.progId := by
    have hh := (b.tx.slot_hdr_info_of_unchanged (nd d) hDexHdrAgree).2.1
    change accOwner sPost (b.tx.slotPtr 0) = (c.acctOrEmpty b.dexKey).owner at hh
    rw [(wire% acctOrEmpty_some_eq) hd] at hh
    exact hh.trans hDOwn
  have hDLPostD : sPost.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = UInt64.ofNat Dex.size.toNat := by
    have hh := (b.tx.slot_hdr_info_of_unchanged (nd d) hDexHdrAgree).2.2.1
    change sPost.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty b.dexKey).data.size at hh
    rwa [(wire% acctOrEmpty_some_eq) hd, sd] at hh
  have hDLPostV : sPost.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) = 165 :=
    (hVAgree.readU64 (off := ABI.accDataLenOffset) hTailV (by decide)).symm.trans hDL4
  have hdPostSz : dPost.data.size = Dex.size.toNat := by
    rw [readChainAcctFromSlot_size, hDLPostD]; rfl
  have hvPostSz : vPost.data.size = 165 := by
    rw [readChainAcctFromSlot_size, hDLPostV]; rfl
  have hDLenNat : (sPost.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset)).toNat =
      Dex.size.toNat := by rw [hDLPostD]; rfl
  have hDPostRec := dex_readback sPost b.dexKey (b.tx.slotPtr 0)
    (c.acctOrEmpty b.dexKey).executable hDLenNat vd.2
  change dexOf dPost = Dex.read sPost b.dexData at hDPostRec
  rw [hRecord] at hDPostRec
  have hReadMint : readPubkey r.initialized (AccountView.keyPtr (b.tx.slotPtr m.val)) = mintKey :=
    hMKey4.trans hMKey
  have hReadVault : readPubkey r.initialized (AccountView.keyPtr (b.tx.slotPtr v.val)) = w.vaultKey :=
    hVKey4.trans hVKey
  rw [hReadMint, hReadVault] at hDPostRec
  have hDPostInv : IsDexAcct w.progId dPost := ⟨hDPostOwn, hdPostSz, by rw [hDPostRec]⟩
  have hVLenNat : (sPost.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset)).toNat = 165 := by
    rw [hDLPostV]; rfl
  have hVReadBound : (AccountView.dataPtr (b.tx.slotPtr 3)).toNat +
      (sPost.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset)).toNat < 2 ^ 64 := by
    rw [hVLenNat, hData3]; omega
  have hVPostOwn : vPost.owner = splTokenProgId := by
    change accOwner sPost (b.tx.slotPtr 3) = _
    unfold accOwner
    exact (hVAgree.readPubkey (off := ABI.accOwnerOffset) hTailV (by decide)).symm.trans hOwn4
  have hVPostState : vPost.splState = 1 := by
    unfold ChainAcct.splState
    rw [readChainAcctFromSlot_byte _ _ _ _ 108 (by change 108 < _; rw [hVLenNat]; decide)]
    change sPost.readU8 (b.tx.slotPtr 3 + 88 + 108) = _
    rw [UInt64.add_assoc]
    have hState : s4.readU8 (b.tx.slotPtr 3 + 88 + 108) = 1 := hState4
    rw [UInt64.add_assoc] at hState
    exact (hVAgree.readU8 (off := 196) hTailV (by decide)).symm.trans hState
  have hVPostMint : vPost.splMint = mintKey := by
    unfold ChainAcct.splMint
    rw [readChainAcctFromSlot_readPubkey _ _ _ _ 0
      (by change 32 ≤ _; rw [hVLenNat]; decide) hVReadBound]
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0]
    have hMint : readPubkey s4 (b.tx.slotPtr 3 + 88) = b.mintKey := by
      unfold splMint SPL_TOKEN_MINT_OFF at hMint4
      rw [u64_add_0] at hMint4
      exact hMint4
    exact (hVAgree.readPubkey (off := 88) hTailV (by decide)).symm.trans (hMint.trans hMKey)
  have hVPostAuthority : vPost.splOwner = w.vaultKey := by
    unfold ChainAcct.splOwner
    rw [readChainAcctFromSlot_readPubkey _ _ _ _ 32
      (by change 64 ≤ _; rw [hVLenNat]; decide) hVReadBound]
    change readPubkey sPost (b.tx.slotPtr 3 + 88 + 32) = _
    rw [UInt64.add_assoc]
    have hAuthority : readPubkey s4 (b.tx.slotPtr 3 + 88 + 32) = b.vaultPdaKey := hSplOwner4
    rw [UInt64.add_assoc] at hAuthority
    exact (hVAgree.readPubkey (off := 120) hTailV (by decide)).symm.trans
      (hAuthority.trans hVKey)
  have hVPostBalance : vPost.splAmount = 0 := by
    unfold ChainAcct.splAmount
    rw [readChainAcctFromSlot_readU64 _ _ _ _ 64
      (by change 72 ≤ _; rw [hVLenNat]; decide) (by rw [hData3]; omega)]
    change sPost.readU64 (b.tx.slotPtr 3 + 88 + 64) = _
    rw [UInt64.add_assoc]
    have field : s4.readU64 (b.tx.slotPtr 3 + 88 + 64) = 0 := hBal4
    rw [UInt64.add_assoc] at field
    exact (hVAgree.readU64 (off := 152) hTailV (by decide)).symm.trans field
  have hVPostDelegate : vPost.splDelegateOpt = 0 := by
    unfold ChainAcct.splDelegateOpt
    rw [readChainAcctFromSlot_readU32 _ _ _ _ 72
      (by change 76 ≤ _; rw [hVLenNat]; decide) hVReadBound]
    change sPost.readU32 (b.tx.slotPtr 3 + 88 + 72) = _
    rw [UInt64.add_assoc]
    have field : s4.readU32 (b.tx.slotPtr 3 + 88 + 72) = 0 := hDel4
    rw [UInt64.add_assoc] at field
    exact (hVAgree.readU32 (off := 160) hTailV (by decide)).symm.trans field
  have hVPostClose : vPost.splCloseAuthOpt = 0 := by
    unfold ChainAcct.splCloseAuthOpt
    rw [readChainAcctFromSlot_readU32 _ _ _ _ 129
      (by change 133 ≤ _; rw [hVLenNat]; decide) hVReadBound]
    change sPost.readU32 (b.tx.slotPtr 3 + 88 + 129) = _
    rw [UInt64.add_assoc]
    have field : s4.readU32 (b.tx.slotPtr 3 + 88 + 129) = 0 := hClose4
    rw [UInt64.add_assoc] at field
    exact (hVAgree.readU32 (off := 217) hTailV (by decide)).symm.trans field
  have hNoAccount (classify : ChainAcct → Prop)
      (hBytes : ∀ a a', a'.owner = a.owner → a'.data = a.data → classify a' → classify a)
      (hSize : ∀ a, classify a → a.data.size ≠ 0 ∧ a.data.size ≠ Dex.size.toNat ∧ a.data.size ≠ 165)
      (hNone : ∀ k a, c.accts k = some a → ¬ classify a) :
      ∀ k a', (commitTx c metas signers sPost).accts k = some a' → ¬ classify a' := by
    intro k a' hk hClass
    by_cases hDirty : DirtyKeys k
    · rcases hDirty with rfl | rfl
      · rw [hdPost'] at hk
        cases hk
        exact (hSize _ hClass).2.1 hdPostSz
      · rw [hvPost'] at hk
        cases hk
        exact (hSize _ hClass).2.2 hvPostSz
    · cases hOld : c.accts k with
      | none =>
        exact (hSize _ hClass).1 (untouched_none_size_zero (hCpi := defaultCpiHandler)
          hB ((wire% memStackOr_accMem) hFrame) hDisjDirty hOld hDirty hk).2
      | some old =>
        obtain ⟨kept, hKept, hOwner, hData, _⟩ :=
          untouched_some_eq (hCpi := defaultCpiHandler)
            hB ((wire% memStackOr_accMem) hFrame) hDisjDirty hOld hDirty
        rw [hKept] at hk
        cases hk
        exact hNone k old hOld (hBytes old _ hOwner hData hClass)
  have hNoMarket := hNoAccount (IsMktAcct w.progId)
    (by intro a a' ho hd hh; simpa only [IsMktAcct, mktOf, ho, hd] using hh)
    (by intro a ha; rw [ha.2.1]; decide) g.noMarket
  have hNoPortfolio := hNoAccount (IsPflAcct w.progId)
    (by intro a a' ho hd hh; simpa only [IsPflAcct, pflOf, ho, hd] using hh)
    (by intro a ha; rw [ha.2.1]; decide) g.noPortfolio
  rw [hDKey] at hdPost'
  rw [hVKey] at hvPost'
  refine ⟨⟨dPost, vPost, hdPost', hDPostInv, ?_, ?_, hvPost',
    ⟨hVPostOwn, hvPostSz, hVPostState⟩, ?_, hVPostAuthority, hVPostDelegate, ?_, ?_, ?_⟩, ?_⟩
  · rw [hDPostRec]
  · rw [hDPostRec]; change (0 : Nat) = 0; rfl
  · rw [hDPostRec]; exact hVPostMint
  · rw [hDPostRec, hVPostBalance]; exact Nat.le_refl _
  · exact fun k a h ha _ => (hNoMarket k a h ha).elim
  · exact fun k a h ha _ => (hNoPortfolio k a h ha).elim
  · have hPostD := (wire% acctOrEmpty_some_eq) hdPost'
    have hPostV := (wire% acctOrEmpty_some_eq) hvPost'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hNoMarket, hNoPortfolio⟩ <;>
      simp only [hPostD, hPostV, hDPostRec, hVPostMint, hVPostBalance, hVPostClose] <;> rfl

private theorem dispatch_initDex {c : Chain} {p : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = IxOp.initDex) :
    Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) =
      handleInitDex ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) := by
  have hSize : (UInt64.ofNat ix.size).toNat = ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := bounds.2.2; omega)]
  rw [dispatch_eq_route
    (serializeTxWithCpi_valid_input_of_bounds c metas signers ix p hCpi bounds).parseIxOnly_valid
    (by change 1 ≤ (UInt64.ofNat ix.size).toNat; rw [hSize]; omega)]
  have hByte := serializeTx_ix_byte c metas signers ix p bounds.2.2 (i := 0) nonempty
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at hByte
  change route ((serializeTx c metas signers ix p).mem
    (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8)) ACC_MEM_LO _ = _
  rw [hByte, opcode]
  simp only [route, beq_self_eq_true, ↓reduceIte]

/-- A successful opcode-0 program transaction. Its instruction and successful ABI run
identify the InitDex execution within the Agave step relation. -/
inductive InitDexStep (w : TypedWorld) (c : Chain) (signers : List Pubkey)
    (mintKey payer : Pubkey) : Chain → Prop where
  | committed {metas : List TxAccMeta} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
      (keys : InitDexKeys w metas mintKey payer)
      (bounds : AgaveTxBounds c metas signers ix)
      (signerPolicy : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
      (payerSigned : payer ∈ signers)
      (cpiPolicy : CpiPolicyAgave w.progId hCpi)
      (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = IxOp.initDex)
      (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) =
        .ok () post) :
      InitDexStep w c signers mintKey payer (commitTx c metas signers post)

/-- A successful top-level InitDex under the standard runtime produces an InitDex step.
The handler specification supplies the payer's signature. -/
theorem InitDexStep.ofTargetTx (w : TypedWorld) {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {mintKey payer : Pubkey} {post : SvmState}
    (keys : InitDexKeys w metas mintKey payer) (bounds : AgaveTxBounds c metas signers ix)
    (signerPolicy : ∀ k ∈ signers, w.allowedSigners k ∧ ¬ w.isOffCurve k)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = IxOp.initDex)
    (run : Core.dispatch ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () post) :
    InitDexStep w c signers mintKey payer
      (executeChainTxnWithCpi c w.progId Core.dispatch metas signers ix defaultCpiHandler) := by
  have exec : Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId defaultCpiHandler) = .ok () post := by
    rwa [serializeTxWithCpi_default]
  have handler := exec
  rw [dispatch_initDex bounds nonempty opcode, serializeTxWithCpi_default] at handler
  obtain ⟨b, signed, _⟩ := handleInitDex_spec bounds handler
  have payerKey : b.adminKey = payer := by
    have hIndex : 1 < metas.length := Nat.lt_of_lt_of_le (by decide : 1 < 6) b.tx.hLen
    have hKey := keys.payer
    rw [List.getElem?_eq_getElem hIndex] at hKey
    exact Option.some.inj hKey
  rw [payerKey] at signed
  simp only [executeChainTxnWithCpi, exec]
  exact .committed keys bounds (fun k hk => Or.inl (signerPolicy k hk)) signed
    (defaultCpiHandler_satisfies_cpiPolicyAgave _) nonempty opcode exec

theorem InitDexStep.toAgaveStep {w : TypedWorld} {c c' : Chain} {signers : List Pubkey}
    {mintKey payer : Pubkey} (h : InitDexStep w c signers mintKey payer c') :
    w.Step c c' signers := by
  cases h with
  | @committed metas ix hCpi post _ bounds signerPolicy _ cpiPolicy _ _ run =>
    have agave : w.Step c (executeChainTxnWithCpi c w.progId Core.dispatch metas signers ix hCpi) signers :=
      ProgramAgaveStep.matcherTx c metas signers ix hCpi cpiPolicy trivial bounds signerPolicy
    simpa only [executeChainTxnWithCpi, run] using agave

/-- The transaction's ABI exits successfully with the same state used by the commit. -/
theorem InitDexStep.entrypoint_ok {w : TypedWorld} {c c' : Chain} {signers : List Pubkey}
    {mintKey payer : Pubkey} (h : InitDexStep w c signers mintKey payer c') :
    ∃ metas ix hCpi post,
      InitDexKeys w metas mintKey payer ∧ byteArrayRead ix 0 = IxOp.initDex ∧
      Core.entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = (0, post) ∧
      c' = commitTx c metas signers post := by
  cases h with
  | committed keys _ _ _ _ _ opcode run =>
    exact ⟨_, _, _, _, keys, opcode, entrypoint_of_dispatch_ok run, rfl⟩

/-- A successful InitDex establishes the chain invariant and the initial ledger and vault fields. -/
theorem genesis_initDex_establishes_globalInv (w : TypedWorld) {c0 c1 : Chain}
    {signers : List Pubkey} {mintKey payer : Pubkey}
    (genesis : CleanGenesis w c0 mintKey payer) (step : InitDexStep w c0 signers mintKey payer c1) :
    w.Inv c1 ∧ GenesisFields w c1 mintKey := by
  cases step with
  | committed keys bounds _ _ cpiPolicy nonempty opcode run =>
    rw [dispatch_initDex bounds nonempty opcode] at run
    exact initDex_commit w genesis keys cpiPolicy bounds run

/-- Every subsequent Agave trace preserves the global invariant and freezes authorities and rules
from the initialized state. -/
theorem from_genesis_initDex_agaveTrace_preserves_globalInv (w : TypedWorld) {c0 c1 cN : Chain}
    {signers : List Pubkey} {mintKey payer : Pubkey}
    (genesis : CleanGenesis w c0 mintKey payer) (step : InitDexStep w c0 signers mintKey payer c1)
    (trace : ProgramAgaveTrace w.progId Core.dispatch w.isOffCurve (fun k => k = w.vaultKey)
      w.allowedSigners w.allowedInboundPdas (fun _ => True) c1 cN) :
    w.Inv cN ∧ TypedChainGlobalInv cN w.dexKey ∧ w.Frozen c1 cN := by
  have start := (genesis_initDex_establishes_globalInv w genesis step).1
  obtain ⟨inv, frozen⟩ := TypedComposition.programAgaveTrace_preserves_globalInv w trace start
  exact ⟨inv, TypedChainGlobalInvAt.toInv inv, frozen⟩

end Percolator.Verify.TypedGenesisReachable

#print axioms Percolator.Verify.TypedGenesisReachable.genesis_initDex_establishes_globalInv
#print axioms Percolator.Verify.TypedGenesisReachable.from_genesis_initDex_agaveTrace_preserves_globalInv
