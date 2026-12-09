import Percolator.Verify.TypedComposition
import LeanSVM.Verify.TxForward
import LeanSVM.Verify.StructFrameAuto
import LeanSVM.Verify.SymExec

namespace Percolator.Verify.TypedGenesisReachable

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math
open Percolator Percolator.TypedAccounts Percolator.Core.SimpleOps
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedSimpleSpecs (zeroDex handleInitDex_spec)
open LeanSVM.Verify.SplTokenSpecs
open TxForward FrameAuto TxCommitFrame HandlerAuto WireAuto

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

local macro "step " h:ident " into " val:rcasesPat ", " st:rcasesPat ", " pf:rcasesPat : tactic =>
  `(tactic| obtain ⟨$val:rcasesPat, $st:rcasesPat, $pf:rcasesPat, $h:ident⟩ :=
    (bind_ok_iff ..).mp $h:ident)

private theorem initialize_closeAuthority_zero
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg acc mint : AccountView} {ownerKeyPtr : Ptr} {s0 s1 : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 224 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hTokId : accKey s0 tokProg = splTokenProgId)
    (hAccNW : acc.toNat + 253 < 2 ^ 64)
    (hOwnLo : ACC_MEM_LO.toNat ≤ ownerKeyPtr.toNat) (hOwnNW : ownerKeyPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.tokenInitializeAccount3 tokProg acc mint ownerKeyPtr s0 = .ok () s1) :
    s1.readU32 (AccountView.dataPtr acc + 129) = 0 := by
  unfold CPI.tokenInitializeAccount3 at hOk
  step hOk into b, sA, hAlloc
  step hOk into _, sD0, hD0
  step hOk into _, sD1, hD1
  step hOk into _, sM0, hM0
  step hOk into _, sM1, hM1
  step hOk into _, sI0, hI0
  step hOk into _, sI1, hI1
  step hOk into _, sPrep, hIx
  step hOk into rc, s1', hSys
  obtain ⟨hRc0, hEq1⟩ := (spl% require_ok_elim) hOk
  subst s1'
  have hRcEq : rc = 0 := beq_iff_eq.mp hRc0
  subst rc
  have h224 : (224 : UInt64).toNat = 224 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  obtain ⟨_, _, hsA⟩ := (spl% stackAlloc_ok) (n := 224) (by decide) (by omega) hAlloc
  have h40 := (spl% ptr_add) (b := b) 40 40 (by omega)
  have h56 : (b + 40 + 16).toNat = b.toNat + 56 := by rw [(spl% ptr_add) 16 16 (by omega), h40]
  have h72 := (spl% ptr_add) (b := b) 72 72 (by omega)
  have h128 : (b + 72 + 56).toNat = b.toNat + 128 := by rw [(spl% ptr_add) 56 56 (by omega), h72]
  have h184 := (spl% ptr_add) (b := b) 184 184 (by omega)
  have h185 : (b + 184 + 1).toNat = b.toNat + 185 := by rw [(spl% ptr_add) 1 1 (by omega), h184]
  have hsD0 := (spl% storeU8_ok_elim) hD0
  have hsD1 := (pubkeyCopy_ok_iff (b + 184 + 1) ownerKeyPtr sD0 sD1
    (by unfold spansDisjoint; left; omega) (by omega) (by omega)).mp hD1
  obtain ⟨_, mHand0, _, _, _, _, _, meta0⟩ := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hM0
  obtain ⟨_, mHand1, _, _, _, _, _, meta1⟩ := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hM1
  obtain ⟨_, iHand0, _, _, key0, lam0, size0, data0, owner0, signer0, writable0, info0⟩ :=
    writeAccountInfo_ok_spec _ _ _ _ (by omega) hI0
  obtain ⟨_, iHand1, _, _, key1, lam1, size1, data1, owner1, signer1, writable1, info1⟩ :=
    writeAccountInfo_ok_spec _ _ _ _ (by omega) hI1
  obtain ⟨_, ixHand, _, _, prog, _, _, data, len, ixFrame⟩ :=
    writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hIx
  change memEqOutside sM0.mem sD1.mem (inSpanNat (b + 40) 10) at meta0
  change memEqOutside sM1.mem sM0.mem (inSpanNat (b + 40 + 16) 10) at meta1
  change memEqOutside sI0.mem sM1.mem (inSpanNat (b + 72) 51) at info0
  change memEqOutside sI1.mem sI0.mem (inSpanNat (b + 72 + 56) 51) at info1
  change memEqOutside sPrep.mem sI1.mem (inSpanNat b 40) at ixFrame
  rw [u64_add_0] at hsD0
  have prepFrame : MemStackOr s0 sPrep (fun _ => False) := by svm_frame_close
  have above (x : Ptr) (hx : ACC_MEM_LO.toNat ≤ x.toNat) : sPrep.mem x = s0.mem x :=
    prepFrame x (fun h => h.elim (by omega) False.elim)
  have decode0 := (spl% decodeOneInfo_eq) (sPrep := sPrep) (sInfo := sI0) (s0 := sM1)
    (ptr := b + 72) (acc := acc) (by omega) (fun x hx => by
      unfold inSpanNat at hx
      rw [ixFrame x (by unfold inSpanNat; omega), info1 x (by unfold inSpanNat; omega)])
    key0 lam0 size0 data0 owner0 signer0 writable0
  have decode1 := (spl% decodeOneInfo_eq) (sPrep := sPrep) (sInfo := sI1) (s0 := sI0)
    (ptr := b + 72 + 56) (acc := mint) (by omega)
    (fun x hx => ixFrame x (by unfold inSpanNat at hx ⊢; omega)) key1 lam1 size1 data1 owner1 signer1 writable1
  have dataEq (x : Ptr) (hx : inSpanNat (b + 184) 33 x) : sPrep.mem x = sD1.mem x := by
    unfold inSpanNat at hx
    rw [ixFrame x (by unfold inSpanNat; omega), info1 x (by unfold inSpanNat; omega),
      info0 x (by unfold inSpanNat; omega), meta1 x (by unfold inSpanNat; omega),
      meta0 x (by unfold inSpanNat; omega)]
  have opCode : sPrep.mem (b + 184) = 18 := by
    rw [dataEq _ ⟨Nat.le_refl _, by omega⟩, hsD1,
      mem_writePubkey_outside_span _ _ _ _ (by omega) (by unfold inSpan; omega),
      hsD0, mem_writeU8_same]
  obtain ⟨_, _, _, proposedMem, call, _, _, _, _, postMem⟩ :=
    sysInvokeSignedC_ok0_elim b (b + 72) 2 0 0 sPrep s1 hSys
  have handler : sPrep.cpiHandler = hCpi := by
    rw [ixHand, iHand1, iHand0, mHand1, mHand0, hsD1, hsD0, hsA]
    exact hHand
  let inv := decodeCpiInvocation sPrep.mem b (b + 72) 2 0 0 sPrep.callerProgramId sPrep.txDataAllocated
  let info (st : SvmState) (ptr : Ptr) (a : AccountView) : CpiAccountInfo :=
    { infoPtr := ptr, keyPtr := a.keyPtr, lamportsPtr := a + ABI.accLamportsOffset,
      dataLen := st.readU64 (a + ABI.accDataLenOffset), dataPtr := a.dataPtr, ownerPtr := a.ownerPtr,
      isSigner := st.mem (a + ABI.accIsSignerOffset) != 0, isWritable := st.mem (a + ABI.accIsWritableOffset) != 0 }
  have infos : inv.infos = [info sM1 (b + 72) acc, info sI0 (b + 72 + 56) mint] := by
    show decodeCpiInfos sPrep.mem (b + 72) 2 = _
    unfold decodeCpiInfos
    rw [decode0]
    unfold decodeCpiInfos
    rw [decode1]
    rfl
  have spl : isSplTokenV1Inv sPrep.mem inv := by
    rw [isSplTokenV1Inv_iff_readPubkey sPrep inv, show inv.progKeyPtr = tokProg.keyPtr from prog]
    exact ((spl% key_eq_abv) tokProg hTokLo hTokNW above).trans hTokId
  have cpi : defaultCpiHandler sPrep.mem inv = (0, proposedMem) :=
    (hPol.1 sPrep.mem inv (Or.inl spl)).symm.trans (handler ▸ call)
  have accData := dataPtr_toNat_of_lt (a := acc) (by omega)
  obtain ⟨wr, own, _, sz, _, _, _, _, fields⟩ :=
    defaultCpiHandler_splInitializeAccount3_ok sPrep.mem proposedMem inv _ _ [] spl
      (by change inv.dataLen = _ at len; rw [len]; decide)
      (by change inv.dataPtr = _ at data; rw [data]; exact opCode) infos cpi
  obtain ⟨_, _, _, zero, _, _, _⟩ := fields (by dsimp only [info]; omega)
  have writable := cpiMetaAllowsWrite_of_calleeWritable sPrep.mem inv 0 _ wr
  have dataBytes (x : Ptr) (hx : inSpanNat acc.dataPtr 165 x) : s1.mem x = proposedMem x := by
    have offset : x - acc.dataPtr < 165 := by
      unfold inSpanNat at hx
      exact UInt64.lt_iff_toNat_lt.mpr (by
        rw [u64_sub_toNat_noWrap (by omega)]
        have : (165 : UInt64).toNat = 165 := rfl
        omega)
    rw [postMem x, cpiAddrWritable_of_owned_data sPrep.mem proposedMem inv _ x
      (by rw [infos]; simp) writable own (by rw [sz]; decide) (by rw [sz]; exact offset)]
    rfl
  have addr (off : UInt64) (h : off.toNat ≤ 129) : (acc.dataPtr + off).toNat = acc.toNat + 88 + off.toNat := by
    rw [u64_add_toNat_noWrap (by omega), accData]
  have h72 : (acc.dataPtr + 72).toNat = acc.toNat + 160 := addr 72 (by decide)
  have h108 : (acc.dataPtr + 108).toNat = acc.toNat + 196 := addr 108 (by decide)
  have h129 : (acc.dataPtr + 129).toNat = acc.toNat + 217 := addr 129 (by decide)
  change ∀ x, inSpanNat (acc.dataPtr + 72) 93 x → x ≠ acc.dataPtr + 108 → proposedMem x = 0 at zero
  let empty : SvmState := { SvmState.empty with mem := fun _ => 0 }
  rw [readU32_eq_of_memEqRange (s2 := empty) (by omega) (fun x hx => by
    have : (4 : UInt64).toNat = 4 := rfl
    unfold inSpan at hx
    rw [dataBytes x (by unfold inSpanNat; omega)]
    exact zero x (by unfold inSpanNat; omega) (by intro he; rw [he] at hx; omega))]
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

local macro "peelPureID " h:ident " using " pf:term : tactic =>
  `(tactic| (rw [bind_ok_iff] at $h:ident;
             obtain ⟨_, _, hTmpID, $h:ident⟩ := $h:ident;
             rw [PureM.eq_state $pf hTmpID] at $h:ident))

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

private theorem initDex_vault {c : Chain} {p : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (b : Lifecycle.InitDexAccs.Bundle c metas signers ix p)
    (hPol : CpiPolicyAgave p hCpi) (systemKey : b.tx.key 5 = systemProgId)
    (tokenKey : b.tx.key 4 = splTokenProgId) (bump : UInt8) {topState s2 s3 s4 : SvmState}
    (topHandler : topState.cpiHandler = hCpi) (topLo : 1024 ≤ topState.stackSp.toNat)
    (topHi : topState.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (topFrame : MemStackOr b.tx.sPre topState (fun x =>
      inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
      inSpan (b.tx.slotPtr 3 + ABI.accLamportsOffset) 8 x))
    (allocate : CPI.systemAllocateSigned b.sysProgPtr b.vaultPdaPtr 165 TAG_DEX_VAULT
      (AccountView.keyPtr b.dexPtr) bump topState = .ok () s2)
    (assign : CPI.systemAssignSigned b.sysProgPtr b.vaultPdaPtr (AccountView.keyPtr b.tokProgPtr)
      TAG_DEX_VAULT (AccountView.keyPtr b.dexPtr) bump s2 = .ok () s3)
    (initToken : CPI.tokenInitializeAccount3 b.tokProgPtr b.vaultPdaPtr b.mintPtr
      (AccountView.keyPtr b.vaultPdaPtr) s3 = .ok () s4) :
    VaultReady b s4 := by
  let nd := b.allNonDup
  have vault := b.tx.slot_info (nd 3)
  have tok := b.tx.slot_info (nd 4)
  have sys := b.tx.slot_info (nd 5)
  have mint := b.tx.slot_info (nd 2)
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have base (i : Fin 6) := (b.tx.slot_info (nd i)).1
  have bound (i : Fin 6) := (b.tx.slot_info (nd i)).2.1
  have keyAddr (i : Fin 6) :
      (AccountView.keyPtr (b.tx.slotPtr i.val)).toNat = (b.tx.slotPtr i.val).toNat + 8 :=
    keyPtr_toNat_of_lt (by have := bound i; omega)
  have keyLo (i : Fin 6) : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.tx.slotPtr i.val)).toNat := by
    rw [keyAddr]
    have := base i
    omega
  have keyValid (i : Fin 6) := b.tx.keyPtr_spanValid (nd i)
  let payerLam := inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8
  let vaultWrite := inSpan (AccountView.ownerPtr b.vaultPdaPtr) 213
  let W := fun x => payerLam x ∨ vaultWrite x
  have vaultBound : b.vaultPdaPtr.toNat + 10328 < 2 ^ 64 := by
    change (b.tx.slotPtr (3 : Fin 6).val).toNat + 10328 < _
    have := bound (3 : Fin 6)
    omega
  have allocWidth : (165 : UInt64).toNat = 165 := rfl
  have allocSpent : (200 : UInt64).toNat = 200 := rfl
  have assignSpent : (224 : UInt64).toNat = 224 := rfl
  have addr (off : UInt64) (hf : off.toNat ≤ 253) :
      (b.vaultPdaPtr + off).toNat = b.vaultPdaPtr.toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have off40 : (AccountView.ownerPtr b.vaultPdaPtr).toNat = b.vaultPdaPtr.toNat + 40 := by
    exact addr 40 (by decide)
  have off88 : (AccountView.dataPtr b.vaultPdaPtr).toNat = b.vaultPdaPtr.toNat + 88 := by
    exact addr 88 (by decide)
  have balance : (b.vaultPdaPtr + ABI.accLamportsOffset).toNat = b.vaultPdaPtr.toNat + 72 := by
    exact addr ABI.accLamportsOffset (by decide)
  have size : (b.vaultPdaPtr + ABI.accDataLenOffset).toNat = b.vaultPdaPtr.toNat + 80 := by
    exact addr ABI.accDataLenOffset (by decide)
  have hPayer : WithinSlot b.tx (1 : Fin 6) (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 :=
    slot_subspan (nd 1) (by simp [slotSize, ABI.accLamportsOffset, ABI.maxPermittedDataIncrease])
  have hVault : WithinSlot b.tx (3 : Fin 6) (AccountView.ownerPtr b.vaultPdaPtr) 213 :=
    slot_subspan (nd 3) (by simp [slotSize, ABI.accOwnerOffset, ABI.maxPermittedDataIncrease])
  have frameSlots {s : SvmState} (fr : MemStackOr b.tx.sPre s W) :
      MemStackOr b.tx.sPre s (b.tx.inDirtySlots [1, 3]) :=
    fr.weaken fun x hx => hx.elim
      (fun h => ⟨1, by decide, nd 1, (wire% withinSlot_full) hPayer h⟩)
      (fun h => ⟨3, by decide, nd 3, (wire% withinSlot_full) hVault h⟩)
  have headerKey {s : SvmState} (fr : MemStackOr b.tx.sPre s W) (i : Fin 6) (h : i.val ∉ [1, 3]) :
      accKey s (b.tx.slotPtr i.val) = b.tx.key i :=
    (b.tx.slot_hdr_info_of_unchanged (nd i)
      ((cpi% slot_hdr_unchanged_of_memStackOr) b.tx (frameSlots fr) (nd i) h)).1
  have top : MemStackOr b.tx.sPre topState W := topFrame.weaken fun x h => by
    refine h.elim Or.inl fun hx => Or.inr ?_
    change inSpan (b.vaultPdaPtr + ABI.accLamportsOffset) 8 x at hx
    change inSpan (AccountView.ownerPtr b.vaultPdaPtr) 213 x
    unfold inSpan at hx ⊢
    rw [balance] at hx
    rw [off40]
    have : (8 : UInt64).toNat = 8 := rfl
    have : (213 : UInt64).toNat = 213 := rfl
    omega
  have sysKey {s} (fr : MemStackOr b.tx.sPre s W) : accKey s b.sysProgPtr = systemProgId :=
    (headerKey fr 5 (by decide)).trans systemKey
  obtain ⟨allocSp, _, allocHandler, _, _, _, _, _, _, _, _, allocFrame⟩ :=
    systemAllocateSigned_memStackOr hPol topHandler (by omega) topHi sys.1 (by omega)
      (sysKey top) vault.1 (by omega) (keyLo 0) (keyValid 0).2 allocate
  have inVault {x : Ptr} : vaultWrite x ↔
      b.vaultPdaPtr.toNat + 40 ≤ x.toNat ∧ x.toNat < b.vaultPdaPtr.toNat + 253 := by
    change (AccountView.ownerPtr b.vaultPdaPtr).toNat ≤ _ ∧ _ ↔ _
    rw [off40]
    rfl
  have allocated := top.trans_same (allocFrame.weaken (w2 := W) fun x h => Or.inr (by
    apply inVault.mpr
    rcases h with h | h
    · change inSpan (b.vaultPdaPtr + ABI.accDataLenOffset) 8 x at h
      have : (8 : UInt64).toNat = 8 := rfl
      simp only [inSpan, size] at h
      omega
    · change inSpanNat (AccountView.dataPtr b.vaultPdaPtr) 165 x at h
      simp only [inSpanNat, off88] at h
      omega))
  have allocStack : s2.stackSp.toNat = topState.stackSp.toNat - 200 := by
    rw [allocSp, u64_sub_toNat_noWrap (by omega), allocSpent]
  obtain ⟨assignSp, _, assignHandler, _, _, _, assignFrame⟩ :=
    systemAssignSigned_memStackOr hPol (allocHandler.trans topHandler) (by omega) (by omega)
      sys.1 (by omega) (sysKey allocated) vault.1 (by omega)
      (keyLo 4) (keyValid 4).2 (keyLo 0) (keyValid 0).2 assign
  have assigned := allocated.trans_same (assignFrame.weaken (w2 := W) fun x hx => Or.inr (by
    apply inVault.mpr
    change inSpanNat (AccountView.ownerPtr b.vaultPdaPtr) 32 x at hx
    simp only [inSpanNat, off40] at hx
    omega))
  have assignedStack : s3.stackSp.toNat = s2.stackSp.toNat - 224 := by
    rw [assignSp, u64_sub_toNat_noWrap (by omega), assignSpent]
  have tokKey := (headerKey assigned 4 (by decide)).trans tokenKey
  have handler := assignHandler.trans (allocHandler.trans topHandler)
  obtain ⟨_, _, _, _, own, len, _, min, auth, bal, state, del, _, init⟩ :=
    tokenInitializeAccount3_memStackOr hPol handler (by omega) (by omega) tok.1 (by omega)
      tokKey vault.1 (by omega) mint.1 (by omega) (keyLo 3) (keyValid 3).2 initToken
  have close := initialize_closeAuthority_zero hPol handler (by omega) (by omega)
    tok.1 (by omega) tokKey (by omega) (keyLo 3) (keyValid 3).2 initToken
  have initialized := assigned.trans_same (init.weaken (w2 := W) fun x hx => Or.inr (by
    apply inVault.mpr
    change inSpanNat (AccountView.dataPtr b.vaultPdaPtr) 165 x at hx
    simp only [inSpanNat, off88] at hx
    omega))
  have vaultKey {s} (fr : MemStackOr b.tx.sPre s W) :
      readPubkey s (AccountView.keyPtr b.vaultPdaPtr) = b.vaultPdaKey := by
    have keySlot : WithinSlot b.tx (3 : Fin 6) (AccountView.keyPtr b.vaultPdaPtr) 32 :=
      slot_subspan (nd 3) (by simp [slotSize, ABI.accKeyOffset, ABI.maxPermittedDataIncrease])
    have disj := slots_disjoint keySlot hPayer (by decide) (nd 3) (nd 1)
    refine ((wire% readPubkey_eq_of_disj_W) (keyValid 3) fr ?_).trans (b.tx.lift_read_keyPtr (nd 3))
    intro x hKey h
    rcases h with hl | hv
    · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm disj) hKey hl
    · change inSpan (AccountView.keyPtr b.vaultPdaPtr) 32 x at hKey
      have eqKey : (AccountView.keyPtr b.vaultPdaPtr).toNat = b.vaultPdaPtr.toNat + 8 :=
        keyAddr (3 : Fin 6)
      have : (32 : UInt64).toNat = 32 := rfl
      simp only [inSpan, eqKey] at hKey
      have := inVault.mp hv
      omega
  refine ⟨initialized.weaken ?_, headerKey initialized 2 (by decide), vaultKey initialized, own, len,
    min.trans (headerKey assigned 2 (by decide)), auth.trans (vaultKey assigned), bal, state, del, close⟩
  exact fun x h => h.elim Or.inl (fun hx => Or.inr
    ⟨3, by decide, nd 3, (wire% withinSlot_full) hVault hx⟩)

svm_layout_ctx InitDexLayout (dex : Dex) (vault : Ptr, size := 253)

private theorem initDex_commit (w : TypedWorld) {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {mintKey payer : Pubkey}
    (g : CleanGenesis w c mintKey payer) (keys : InitDexKeys w metas mintKey payer)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave w.progId hCpi)
    (hB : AgaveTxBounds c metas signers ix) {sPost : SvmState}
    (hRun : handleInitDex ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) =
      .ok () sPost) :
    w.Inv (commitTx c metas signers sPost) ∧
      GenesisFields w (commitTx c metas signers sPost) mintKey := by
  let s0 := serializeTxWithCpi c metas signers ix w.progId hCpi
  change handleInitDex ACC_MEM_LO s0 = .ok () sPost at hRun
  have hs0Def : { s0 with cpiHandler := defaultCpiHandler } = serializeTx c metas signers ix w.progId :=
    serializeTxWithCpi_default c metas signers ix w.progId
  unfold handleInitDex at hRun
  step hRun into ⟨_, _, _, _, _, _, _, _⟩, sUnp, hUnp
  have hsUnp := PureM.eq_state ((wire% pureM_unpack_initDex) _) hUnp
  have hUnp0 := (wire% cpiFree_unpack_initDex) ACC_MEM_LO defaultCpiHandler s0 sUnp _ hUnp
  rw [hsUnp, hs0Def] at hUnp0
  obtain ⟨_, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.InitDexAccs.unpack_sound hB hUnp0
  rw [hsUnp] at hRun
  have preMem : s0.mem = b.tx.sPre.mem := serializeTxWithCpi_mem c metas signers ix w.progId hCpi
  have nd := b.allNonDup
  let d : Fin 6 := 0
  let a : Fin 6 := 1
  let v : Fin 6 := 3
  let tok : Fin 6 := 4
  let sys : Fin 6 := 5
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  peelPureID hRun using (PureM.requireSigner _)
  step hRun into ⟨⟩, sWV, hWV
  have hsWV := PureM.eq_state (PureM.requireWritable _) hWV
  rw [hsWV] at hWV hRun
  have hWVPre := (wire% cpiFree_requireWritable) _ defaultCpiHandler s0 s0 () hWV
  rw [hs0Def] at hWVPre
  have hWrtV : metaIsWritable metas b.vaultPdaKey = true := (b.tx.lift_checkWritable (nd v) hWVPre).1
  peelPureID hRun using (PureM.isSigner _)
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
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
  step hRun into ⟨⟩, sCS, hCS
  rw [PureM.eq_state ((wire% pureM_coreSysProg) _) hCS] at hRun
  have tokId : accKey s0 b.tokProgPtr = splTokenProgId := ((wire% core_checkTokenProg_ok) hCT).1
  have sysId : accKey s0 b.sysProgPtr = systemProgId := ((wire% core_checkSysProg_ok) hCS).1
  have tokKey : b.tx.key tok = splTokenProgId := by
    rw [← b.tx.lift_read_keyPtr (nd tok), ← (wire% readPubkey_eq_of_mem_eq) preMem]
    exact tokId
  have sysKey : b.tx.key sys = systemProgId := by
    rw [← b.tx.lift_read_keyPtr (nd sys), ← (wire% readPubkey_eq_of_mem_eq) preMem]
    exact sysId
  svm_peel_fast hRun
  simp only [SplMintHeader.get_isInitialized, SplMintHeader.get_decimals] at hRun
  svm_peel_fast hRun
  obtain ⟨sf, freeze, hRun⟩ := Percolator.Verify.KernelSpecs.do_if_jp_ok hRun
  have hf : sf = s0 := by
    split at freeze
    · exact ((require_ok_iff ..).mp freeze).2
    · exact ((pure_ok_iff ..).mp freeze).2
  subst sf
  svm_peel_fast hRun
  obtain ⟨top, transfer, hRun⟩ := Percolator.Verify.KernelSpecs.do_if_jp_ok hRun
  have sysInfo := b.tx.slot_info (nd sys)
  have adminInfo := b.tx.slot_info (nd a)
  have vaultInfo := b.tx.slot_info (nd v)
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have fits (i : Fin 6) :
      WithinSlot b.tx i (b.tx.slotPtr i.val + ABI.accLamportsOffset) 8 :=
    slot_subspan (nd i) (by simp [slotSize, ABI.accLamportsOffset, ABI.maxPermittedDataIncrease])
  have disj := slots_disjoint (fits a) (fits v) (by decide : a ≠ v) (nd a) (nd v)
  have preStack : s0.stackSp = STACK_MEM_HI := rfl
  have topFrame : MemStackOr b.tx.sPre top (fun x =>
      inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
      inSpan (b.tx.slotPtr 3 + ABI.accLamportsOffset) 8 x) ∧
      top.cpiHandler = hCpi ∧ 1024 ≤ top.stackSp.toNat ∧ top.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    split at transfer
    · obtain ⟨stack, handler, _, _, _, _, _, _, _, _, _, mem⟩ := systemTransfer_ok hPol (rfl : s0.cpiHandler = _)
        (by rw [preStack]; decide) (by rw [preStack]; exact Nat.le_refl _)
        sysInfo.1 (by omega) sysId adminInfo.1 (by omega)
        vaultInfo.1 (by omega) disj transfer
      rw [stack, preStack]
      exact ⟨fun x hx => (mem x hx).trans (congrFun preMem x), handler, by decide, by decide⟩
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp transfer
      exact ⟨fun x _ => congrFun preMem x, rfl, by rw [preStack]; decide, by rw [preStack]; exact Nat.le_refl _⟩
  obtain ⟨hMem1, hH1, hLow, hHigh⟩ := topFrame
  step hRun into ⟨⟩, s2, hAlloc
  step hRun into ⟨⟩, s3, hAssign
  step hRun into ⟨⟩, s4, hInit
  obtain ⟨cpiFrame, mintRead, vaultRead, owner, len, mint, authority, amount, state, delegate, close⟩ :=
    initDex_vault b hPol sysKey tokKey _ hH1 hLow hHigh hMem1 hAlloc hAssign hInit
  let m : Fin 6 := 2
  have fit : Dex.size.toNat ≤ (b.tx.acct d).data.size := by
    change Dex.size.toNat ≤ (c.acctOrEmpty b.dexKey).data.size
    rw [(wire% acctOrEmpty_some_eq) hd, sd]
    exact Nat.le_refl _
  have vaultSlot : WithinSlot b.tx v (b.tx.slotPtr 3) 253 :=
    slot_base_span (by simp [slotSize, ABI.maxPermittedDataIncrease])
  have dexSlot : WithinSlot b.tx d b.dexData Dex.size :=
    slot_data_span (nd d) (Nat.le_trans fit (Nat.le_add_right ..))
  have vaultValid := FrameAuto.slot_spanValid vaultSlot (nd v)
  have layout : InitDexLayout b.dexData (b.tx.slotPtr 3) :=
    ⟨vd, vd.1, slots_disjoint dexSlot vaultSlot (by decide) (nd d) (nd v),
      vaultValid, vaultValid.1⟩
  obtain ⟨record, tailFrame⟩ := (spec% genesisRecord) vd (b.tx.keyPtr_spanValid (nd m))
    (b.tx.keyPtr_spanValid (nd v)) ((spec% dataKeyDisj) b.tx (by decide : m ≠ d) (nd d) (nd m) fit)
    ((spec% dataKeyDisj) b.tx (by decide : v ≠ d) (nd d) (nd v) fit) hRun
  have vaultSame := layout.preserves_vault_of_write_dex tailFrame
  have cpiSlots : MemStackOr b.tx.sPre s4 (b.tx.inDirtySlots [1, 3]) :=
    cpiFrame.weaken fun x hx => by
      rcases hx with h | ⟨j, hj, hnd, range⟩
      · exact ⟨a, by decide, nd a, (wire% withinSlot_full)
          (fits a) h⟩
      · exact ⟨j, List.mem_cons_of_mem _ hj, hnd, range⟩
  have cpiHeader := (cpi% slot_hdr_unchanged_of_memStackOr) b.tx cpiSlots (nd d) (by decide)
  have dexHeader : AccMemUnchanged b.tx.sPre sPost (b.tx.slotPtr 0) 88 := by
    refine cpiHeader.trans (tailFrame.accMemUnchanged
      (FrameAuto.slot_spanValid (slot_base_span (by simp [slotSize, ABI.maxPermittedDataIncrease])) (nd d)) ?_)
    intro x hx hw
    change inSpan (b.tx.slotPtr 0) 88 x at hx
    have bound := (b.tx.slot_info (nd d)).2.1
    change (b.tx.slotPtr 0).toNat + 88 + (b.tx.acct d).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at bound
    have dataAddr := dataPtr_toNat_of_lt (a := b.tx.slotPtr 0)
      (by omega)
    change inSpan (AccountView.dataPtr (b.tx.slotPtr 0)) Dex.size x at hw
    simp only [inSpan, dataAddr, UInt64.toNat_ofNat] at hx hw
    omega
  have dRead := (readback_of_header (b := b.tx) (i := d) ⟨nd d, hWrtD⟩ dexHeader).1
  let dPost := postAcct b.tx sPost d
  let vPost := readChainAcctFromSlot sPost b.vaultPdaKey (b.tx.slotPtr 3) (b.tx.acct v).executable
  have hdPost : (commitTx c metas signers sPost).accts b.dexKey = some dPost := dRead.lookup
  have hvPost : (commitTx c metas signers sPost).accts b.vaultPdaKey = some vPost :=
    commitTx_writable_at_slot c metas signers sPost hWrtV
      (Nat.lt_of_lt_of_le v.isLt b.tx.hLen) rfl (b.tx.hNonDup v (nd v))
  have old : b.tx.acct d = oldD := (wire% acctOrEmpty_some_eq) hd
  have dSize : dPost.data.size = Dex.size.toNat :=
    (commitSlot_dataSize dRead).trans ((congrArg (·.data.size) old).trans sd)
  have dOwn : dPost.owner = w.progId := dRead.owner_eq.trans ((congrArg ChainAcct.owner old).trans hDOwn)
  have keyAt (i : Fin 6) : metas[i.val]?.map TxAccMeta.key = some (b.tx.key i) := by
    rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le i.isLt b.tx.hLen)]
    rfl
  have dKey : b.dexKey = w.dexKey := Option.some.inj ((keyAt d).symm.trans keys.dex)
  have vKey : b.vaultPdaKey = w.vaultKey := Option.some.inj ((keyAt v).symm.trans keys.vault)
  have mKey : b.mintKey = mintKey := Option.some.inj ((keyAt m).symm.trans keys.mint)
  have dRecord : dexOf dPost = Dex.read sPost b.dexData := commitSlot_readStruct dRead (svm_codec Percolator.Dex) fit
  change readPubkey s4 (AccountView.keyPtr (b.tx.slotPtr m.val)) = b.mintKey at mintRead
  change readPubkey s4 (AccountView.keyPtr (b.tx.slotPtr v.val)) = b.vaultPdaKey at vaultRead
  change dexOf dPost = Dex.read sPost (b.tx.dataPtr d.val) at dRecord
  rw [record, mintRead, vaultRead, mKey, vKey] at dRecord
  change s4.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) = 165 at len
  have vLen : (sPost.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset)).toNat = 165 := by
    rw [← vaultSame.readU64 (off := ABI.accDataLenOffset) vaultValid (by decide), len]
    rfl
  have vSize : vPost.data.size = 165 := (readChainAcctFromSlot_size ..).trans vLen
  have dataValid := FrameAuto.slot_spanValid
    (slot_data_span (w := 165) (nd v) (by simp [ABI.maxPermittedDataIncrease])) (nd v)
  have vBound : (AccountView.dataPtr (b.tx.slotPtr 3)).toNat +
      (sPost.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset)).toNat < 2 ^ 64 := by
    rw [vLen]
    exact dataValid.2
  have sameData := vaultSame.subspan vaultValid (off := 88) (subSz := 165) (by decide)
  have vOwn : vPost.owner = splTokenProgId :=
    (vaultSame.readPubkey (off := ABI.accOwnerOffset) vaultValid (by decide)).symm.trans owner
  have vState : vPost.splState = 1 :=
    (readChainAcctFromSlot_byte _ _ _ _ 108 (by simp [vLen])).trans
      ((sameData.readU8 (off := 108) dataValid (by decide)).symm.trans state)
  have vMint : vPost.splMint = mintKey :=
    (readChainAcctFromSlot_readPubkey _ _ _ _ 0 (by simp [vLen]) vBound).trans
      ((sameData.readPubkey (off := 0) dataValid (by decide)).symm.trans (mint.trans mKey))
  have vAuthority : vPost.splOwner = w.vaultKey :=
    (readChainAcctFromSlot_readPubkey _ _ _ _ 32 (by simp [vLen]) vBound).trans
      ((sameData.readPubkey (off := 32) dataValid (by decide)).symm.trans (authority.trans vKey))
  have amountBound : (AccountView.dataPtr (b.tx.slotPtr 3)).toNat + 64 + 8 ≤ 2 ^ 64 := by
    have := dataValid.2
    omega
  have vAmount : vPost.splAmount = 0 :=
    (readChainAcctFromSlot_readU64 _ _ _ _ 64 (by simp [vLen]) amountBound).trans
      ((sameData.readU64 (off := 64) dataValid (by decide)).symm.trans amount)
  have vDelegate : vPost.splDelegateOpt = 0 :=
    (readChainAcctFromSlot_readU32 _ _ _ _ 72 (by simp [vLen]) vBound).trans
      ((sameData.readU32 (off := 72) dataValid (by decide)).symm.trans delegate)
  have vClose : vPost.splCloseAuthOpt = 0 :=
    (readChainAcctFromSlot_readU32 _ _ _ _ 129 (by simp [vLen]) vBound).trans
      ((sameData.readU32 (off := 129) dataValid (by decide)).symm.trans close)
  let dirtyKeys : Pubkey → Prop := fun k => k = b.dexKey ∨ k = b.vaultPdaKey
  have frame := (wire% accountFrame_of_avoid) (p := w.progId) (D := dirtyKeys) hB
    (cpiFrame.trans tailFrame) (by
      intro j hj hnd clean x hx write
      rcases write with (payerWrite | vaultWrite) | dexWrite
      · exact (wire% lamports_disj_inSlotHeaderOrData) b.tx (nd a) j hj hnd x hx payerWrite
      · exact (wire% disj_of_inDirtySlots) b.tx dirtyKeys (fun i hi => Or.inr (by
          have : i = v := Fin.ext (List.mem_singleton.mp hi)
          subst i
          rfl)) j hj hnd clean x hx vaultWrite
      · exact (wire% disj_of_inDirtyDataSlots) b.tx dirtyKeys (fun i hi => Or.inl (by
          have : i = d := Fin.ext (List.mem_singleton.mp hi)
          subst i
          rfl)) j hj hnd clean x hx ((wire% inDirtyDataSlots_sub) b.tx (nd d) (by decide) fit dexWrite))
  have excludes (classify : ChainAcct → Prop)
      (copy : ∀ a a', a'.owner = a.owner → a'.data = a.data → classify a' → classify a)
      (size : ∀ a, classify a → a.data.size ≠ 0 ∧ a.data.size ≠ Dex.size.toNat ∧ a.data.size ≠ 165)
      (before : ∀ k a, c.accts k = some a → ¬ classify a) :
      ∀ k a', (commitTx c metas signers sPost).accts k = some a' → ¬ classify a' := by
    intro k a' hk hClass
    by_cases h : dirtyKeys k
    · rcases h with rfl | rfl
      · rw [hdPost] at hk
        cases hk
        exact (size _ hClass).2.1 dSize
      · rw [hvPost] at hk
        cases hk
        exact (size _ hClass).2.2 vSize
    · cases hOld : c.accts k with
      | none => exact (size _ hClass).1 ((wire% AccountFrame.absent) frame k h hOld a' hk).2
      | some old =>
        obtain ⟨kept, hKept, hOwner, hData⟩ := (wire% AccountFrame.present) frame k old h hOld
        rw [hKept] at hk
        cases hk
        exact before k old hOld (copy old _ hOwner hData hClass)
  have noMarket := excludes (IsMktAcct w.progId)
    (by intro a a' ho hd hh; simpa only [IsMktAcct, mktOf, ho, hd] using hh)
    (by intro a ha; rw [ha.2.1]; decide) g.noMarket
  have noPortfolio := excludes (IsPflAcct w.progId)
    (by intro a a' ho hd hh; simpa only [IsPflAcct, pflOf, ho, hd] using hh)
    (by intro a ha; rw [ha.2.1]; decide) g.noPortfolio
  rw [dKey] at hdPost
  rw [vKey] at hvPost
  have dInv : IsDexAcct w.progId dPost := ⟨dOwn, dSize, by rw [dRecord]⟩
  refine ⟨⟨dPost, vPost, hdPost, dInv, ?_, ?_, hvPost, ⟨vOwn, vSize, vState⟩,
    ?_, vAuthority, vDelegate, ?_, (fun k a h ha _ => (noMarket k a h ha).elim),
    (fun k a h ha _ => (noPortfolio k a h ha).elim)⟩, ?_⟩
  · rw [dRecord]
  · rw [dRecord]
    change (0 : Nat) = 0
    rfl
  · rw [dRecord]
    exact vMint
  · rw [dRecord, vAmount]
    exact Nat.le_refl _
  · have hd := (wire% acctOrEmpty_some_eq) hdPost
    have hv := (wire% acctOrEmpty_some_eq) hvPost
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, noMarket, noPortfolio⟩ <;>
      simp only [hd, hv, dRecord, vMint, vAmount, vClose] <;> rfl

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
