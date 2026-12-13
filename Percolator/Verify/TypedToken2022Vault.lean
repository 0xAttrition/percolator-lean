import Percolator.Verify.TypedToken2022Guard
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedTradeAndLiqSpecs
import Percolator.Layout
import LeanSVM.Verify
import LeanSVM.Verify.Token2022Specs
import LeanSVM.Verify.Token2022Cpi
import Percolator.Core.VaultOps

namespace Percolator.Verify.TypedToken2022Vault

open LeanSVM.Math (mulDiv64Ceil)
open LeanSVM.Verify.MathAuto (checkedAdd64_lift)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open TypedArrayAuto WireAuto.CpiBufAuto Percolator.Core.VaultOps
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Verify.TypedToken2022Guard

/-- The sum is in `Nat`, so conservation cannot hold by wrapping a bucket total. -/
def Conserves (d : Dex) : Prop := d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat +
    d.totalRewards.toNat + d.totalBuffer.toNat = d.vaultBalance.toNat

abbrev Slots (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) := TxSlotBundle c metas signers ix pid 7

/-- Wire slots for the counterparty token account, quote mint, and vault. -/
structure TransferSlots where
  counterparty : Fin 7
  mint : Fin 7
  vault : Fin 7

def vaultSlots : TransferSlots := ⟨3, 4, 5⟩
def rewardSlots : TransferSlots := ⟨5, 3, 4⟩

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}

/-- Scope of LeanSVM's balance readback for SPL Token v1 transfers. -/
structure StandardTransfer (b : Slots c metas signers ix pid) (src dst mint : Fin 7) : Prop where
  source : (b.acct src).isInitSplTokenV1
  destination : (b.acct dst).isInitSplTokenV1
  noDelegate : (b.acct src).splDelegateOpt = 0
  nonNative : (b.acct src).splIsNative = 0
  mintSize : 82 ≤ (b.acct mint).data.size

/-- Common authority and account bindings recovered from a successful handler. -/
structure Authorization (b : Slots c metas signers ix pid) (slots : TransferSlots) : Prop where
  signer : b.key 2 ∈ signers
  tokenProgram : b.key 6 = splTokenProgId ∨ b.key 6 = splToken2022ProgId
  quoteMint : b.key slots.mint = (Dex.read b.sPre (b.dataPtr 0)).quoteMint
  vault : b.key slots.vault = (Dex.read b.sPre (b.dataPtr 0)).vaultPda
  mintOwner : (b.acct slots.mint).owner = b.key 6
  vaultOwner : (b.acct slots.vault).owner = b.key 6
  distinctTokenAccounts : b.key slots.counterparty ≠ b.key slots.vault

/-- Record updates and token balances, read back from the successful transaction. -/
structure VaultPost {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (src dst : Fin 7) (amount : UInt64)
    (dexUpdate : Dex → Dex) (stateUpdate : α → α) (post : SvmState) : Prop where
  dex : Dex.read post (b.dataPtr 0) = dexUpdate (Dex.read b.sPre (b.dataPtr 0))
  state : codec.read post (b.dataPtr 1) = stateUpdate (codec.read b.sPre (b.dataPtr 1))
  conservation : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (Dex.read post (b.dataPtr 0))
  dexCommit : ∃ a, (commitTx c metas signers post).accts (b.key 0) = some a ∧
    Dex.readBytes a.data = dexUpdate (Dex.readBytes (b.acct 0).data)
  conservationCommit : Conserves (Dex.readBytes (b.acct 0).data) →
    ∃ a, (commitTx c metas signers post).accts (b.key 0) = some a ∧ Conserves (Dex.readBytes a.data)
  stateCommit : ∃ a, (commitTx c metas signers post).accts (b.key 1) = some a ∧
    codec.readBytes a.data = stateUpdate (codec.readBytes (b.acct 1).data)
  debit : ∃ a, (commitTx c metas signers post).accts (b.key src) = some a ∧
    amount.toNat ≤ (b.acct src).splAmount.toNat ∧ a.splAmount = (b.acct src).splAmount - amount
  credit : ∃ a, (commitTx c metas signers post).accts (b.key dst) = some a ∧
    (b.acct dst).splAmount.toNat + amount.toNat < 2 ^ 64 ∧ a.splAmount = (b.acct dst).splAmount + amount
  untouched : ∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → k ≠ b.key src → k ≠ b.key dst →
    c.accts k = some a → (commitTx c metas signers post).accts k = some a

structure StateSlot (b : Slots c metas signers ix pid) (i : Fin 7) (sz : UInt64) : Prop where
  present : c.accts (b.key i) = some (b.acct i)
  fits : sz.toNat ≤ (b.acct i).data.size
  span : SpanValid (b.dataPtr i.val) sz
  writable : metaIsWritable metas (b.key i) = true

theorem StateSlot.readPre {α : Type} (codec : TypedStructCodec α)
    {b : Slots c metas signers ix pid} {i : Fin 7} (slot : StateSlot b i codec.size) (nd : b.nonDup i = true) :
    codec.readBytes (b.acct i).data = codec.read b.sPre (b.dataPtr i.val) := codec.readBytes_eq slot.span fun j hj =>
    ((ConstructiveChainAuto.slotFacts b i.isLt nd).data j (Nat.lt_of_lt_of_le hj slot.fits)).symm

theorem StateSlot.keep {α : Type} (codec : TypedStructCodec α)
    {b : Slots c metas signers ix pid} {i j : Fin 7} (slot : StateSlot b i codec.size) (nd : b.nonDup i = true)
    {s t : SvmState} (hf : MemStackOr s t (TxCommitFrame.dirtyData b [j])) (hne : i ≠ j := by decide) :
    codec.read t (b.dataPtr i.val) = codec.read s (b.dataPtr i.val) :=
  codec.read_local slot.span (AgaveAuto.cleanSlot_unchanged (dirty := [j]) hf
    (FrameAuto.slot_data_span nd (Nat.le_trans slot.fits (Nat.le_add_right _ _))) nd (by simpa using hne))

theorem readCpi {α : Type} (read : SvmState → Ptr → α) (b : Slots c metas signers ix pid) (p : Ptr)
    (same : ∀ (s : SvmState) h p, read {s with cpiHandler := h} p = read s p := by
      intros
      rfl) : read (b.sPreCpi hCpi) p = read b.sPre p := same b.sPre hCpi p

theorem keyAt (b : Slots c metas signers ix pid) (i : Fin 7) (nd : b.nonDup i = true) :
    readPubkey (b.sPreCpi hCpi) (AccountView.keyPtr (b.slotPtr i.val)) = b.key i :=
  (b.sPreCpi_readPubkey hCpi _).trans (b.lift_read_keyPtr nd)

theorem linkKey {α : Type} (read : SvmState → Ptr → α) (fld : α → Pubkey)
    {b : Slots c metas signers ix pid} {i j : Fin 7} (nd : b.nonDup i = true)
    (eq : readPubkey (b.sPreCpi hCpi) (AccountView.keyPtr (b.slotPtr i.val)) =
      fld (read (b.sPreCpi hCpi) (b.dataPtr j.val)))
    (same : ∀ (s : SvmState) h p, read {s with cpiHandler := h} p = read s p := by
      intros
      rfl) : fld (read b.sPre (b.dataPtr j.val)) = b.key i :=
  (congrArg fld (readCpi read b (b.dataPtr j.val) same)).symm.trans (eq.symm.trans (keyAt b i nd))

theorem writes_join {b : Slots c metas signers ix pid} {s t u : SvmState}
    {xs ys : List (Fin 7)} (h : MemStackOr s t (TxCommitFrame.dirtyData b xs))
    (g : MemStackOr t u (TxCommitFrame.dirtyData b ys)) : MemStackOr s u (TxCommitFrame.dirtyData b (xs ++ ys)) :=
  (h.weaken fun _ ⟨i, hi, hn, hx⟩ => ⟨i, List.map_subset (f := Fin.val) (fun _ => List.mem_append_left _) hi, hn,
    hx⟩).trans_same (g.weaken fun _ ⟨i, hi, hn, hx⟩ =>
      ⟨i, List.map_subset (f := Fin.val) (fun _ => List.mem_append_right _) hi, hn, hx⟩)

theorem slotPrefix {b : Slots c metas signers ix pid} {i : Fin 7} {w : UInt64}
    (fits : w.toNat ≤ 88 + ABI.maxPermittedDataIncrease.toNat := by decide) :
    FrameAuto.WithinSlot b i (b.slotPtr i.val) w :=
  FrameAuto.slot_base_span (by
    unfold FrameAuto.slotSize
    omega)

theorem callerFlags (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true) (i : Fin 7)
    {s : SvmState} (priv : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges) :
    (accCallerSigner s (b.slotPtr i.val) = true ↔ b.key i ∈ signers) ∧
    (accCallerWritable s (b.slotPtr i.val) = true ↔ metaIsWritable metas (b.key i) = true) :=
  ⟨accCallerSigner_iff_mem_signers c metas signers ix pid b.hB priv (Nat.lt_of_lt_of_le i.isLt b.hLen)
      (b.hNonDup i (nd i)),
    accCallerWritable_iff_metaIsWritable c metas signers ix pid b.hB priv (Nat.lt_of_lt_of_le i.isLt b.hLen)
      (b.hNonDup i (nd i))⟩

/-- Canonical Token-2022 runtime guard: Token-2022 CPIs never grow account `data_len` past entry
    `info.dataLen` and never assign or reassign an account's `owner` to `progId`. -/
abbrev Token2022RuntimeGuard := Token2022NoOwnerEscalation

/-- A positive data length rules out the empty-account fallback at this key. -/
theorem present_of_data_size_pos {c : Chain} {k : Pubkey} (pos : 0 < (c.acctOrEmpty k).data.size) :
    c.accts k = some (c.acctOrEmpty k) := by
  cases old : c.accts k with
  | none => simp [Chain.acctOrEmpty, old] at pos
  | some a => simp [Chain.acctOrEmpty, old]

theorem token_slot_present {b : Slots c metas signers ix pid} {i : Fin 7}
    (h : (b.acct i).data.size = 165) : c.accts (b.key i) = some (b.acct i) :=
  present_of_data_size_pos (show 0 < (b.acct i).data.size from h ▸ by decide)

/-- Pre-state facts about the two state slots, common to all vault handlers. -/
structure PreGen {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (stSz : UInt64) (stMagic : UInt32) : Prop where
  dexOwner : (b.acct 0).owner = pid
  dexSize : (b.acct 0).data.size = Dex.size.toNat
  dexMagic : byteArrayReadU32 (b.acct 0).data 0 = MAGIC_DEX
  dexRead : Dex.readBytes (b.acct 0).data = Dex.read b.sPre (b.dataPtr 0)
  stOwner : (b.acct 1).owner = pid
  stSize : (b.acct 1).data.size = stSz.toNat
  stMagic : byteArrayReadU32 (b.acct 1).data 0 = stMagic
  stRead : codec.readBytes (b.acct 1).data = codec.read b.sPre (b.dataPtr 1)
  dexPresent : c.accts (b.key 0) = some (b.acct 0)
  stPresent : c.accts (b.key 1) = some (b.acct 1)

/-- SPL Token v1 specific pre/post account facts when `b.key 6 = splTokenProgId`. -/
structure SplPostGen (b : Slots c metas signers ix pid) (src dst mint : Fin 7) (amount : UInt64)
    (post : SvmState) : Prop where
  frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (b.inDirtyDataSlots [0, 1] x ∨ SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x) →
    post.mem x = b.sPre.mem x
  srcSize : (b.acct src).data.size = 165
  dstSize : (b.acct dst).data.size = 165
  srcOwner : (b.acct src).owner = splTokenProgId
  dstOwner : (b.acct dst).owner = splTokenProgId
  srcMintPre : (b.acct src).splMint = b.key mint
  dstMintPre : (b.acct dst).splMint = b.key mint
  srcCommit : ∃ a', (commitTx c metas signers post).accts (b.key src) = some a' ∧
    a'.owner = (b.acct src).owner ∧ a'.data.size = 165 ∧ a'.splMint = b.key mint ∧
    a'.splOwner = (b.acct src).splOwner ∧ a'.splState = 1 ∧ ((b.acct src).splDelegateOpt = 0 → a'.splDelegateOpt = 0) ∧
    amount.toNat ≤ (b.acct src).splAmount.toNat ∧ a'.splAmount = (b.acct src).splAmount - amount ∧
    byteArrayReadU32 a'.data 0 = byteArrayReadU32 (b.acct src).data 0
  dstCommit : ∃ a', (commitTx c metas signers post).accts (b.key dst) = some a' ∧
    a'.owner = (b.acct dst).owner ∧ a'.data.size = 165 ∧ a'.splMint = b.key mint ∧
    a'.splOwner = (b.acct dst).splOwner ∧ a'.splState = 1 ∧ a'.splDelegateOpt = (b.acct dst).splDelegateOpt ∧
    (b.acct dst).splAmount.toNat + amount.toNat < 2 ^ 64 ∧ a'.splAmount = (b.acct dst).splAmount + amount ∧
    byteArrayReadU32 a'.data 0 = byteArrayReadU32 (b.acct dst).data 0

/-- Token-2022 changes balances and the ordinary delegate allowance/option, never lamports. -/
def Token2022TransferFootprint (source dest : AccountView) (x : Ptr) : Prop :=
  inSpan (source.dataPtr + 64) 8 x ∨ inSpan (dest.dataPtr + 64) 8 x ∨
  inSpan (source.dataPtr + 72) 36 x ∨ inSpan (source.dataPtr + 121) 8 x

def CollateralTransferFootprint (tokenProg : Pubkey) (source dest : AccountView) (x : Ptr) : Prop :=
  if tokenProg = splToken2022ProgId then Token2022TransferFootprint source dest x
  else SplTransferFootprintGen source dest x

structure CollateralPostGen (tokenProg : Pubkey) (b : Slots c metas signers ix pid)
    (src dst mint : Fin 7) (amount : UInt64) (post : SvmState) : Prop where
  frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (b.inDirtyDataSlots [0, 1] x ∨ CollateralTransferFootprint tokenProg (b.slotPtr src.val) (b.slotPtr dst.val) x) →
    post.mem x = b.sPre.mem x
  srcSize : (b.acct src).data.size = 165
  dstSize : (b.acct dst).data.size = 165
  srcOwner : (b.acct src).owner = tokenProg
  dstOwner : (b.acct dst).owner = tokenProg
  srcMintPre : (b.acct src).splMint = b.key mint
  dstMintPre : (b.acct dst).splMint = b.key mint
  srcCommit : ∃ a', (commitTx c metas signers post).accts (b.key src) = some a' ∧
    a'.owner = (b.acct src).owner ∧ a'.data.size = 165 ∧ a'.splMint = b.key mint ∧
    a'.splOwner = (b.acct src).splOwner ∧ a'.splState = 1 ∧ ((b.acct src).splDelegateOpt = 0 → a'.splDelegateOpt = 0) ∧
    amount.toNat ≤ (b.acct src).splAmount.toNat ∧ a'.splAmount = (b.acct src).splAmount - amount ∧
    byteArrayReadU32 a'.data 0 = byteArrayReadU32 (b.acct src).data 0
  dstCommit : ∃ a', (commitTx c metas signers post).accts (b.key dst) = some a' ∧
    a'.owner = (b.acct dst).owner ∧ a'.data.size = 165 ∧ a'.splMint = b.key mint ∧
    a'.splOwner = (b.acct dst).splOwner ∧ a'.splState = 1 ∧ a'.splDelegateOpt = (b.acct dst).splDelegateOpt ∧
    (b.acct dst).splAmount.toNat + amount.toNat < 2 ^ 64 ∧ a'.splAmount = (b.acct dst).splAmount + amount ∧
    byteArrayReadU32 a'.data 0 = byteArrayReadU32 (b.acct dst).data 0

/-- The classic exact transfer theorem embeds without changing its public interface. -/
theorem SplPostGen.toCollateralPostGen
    {b : Slots c metas signers ix pid} {src dst mint : Fin 7} {amount : UInt64} {post : SvmState}
    (h : SplPostGen b src dst mint amount post) :
    CollateralPostGen splTokenProgId b src dst mint amount post :=
by
  have frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ (b.inDirtyDataSlots [0, 1] x ∨
        CollateralTransferFootprint splTokenProgId (b.slotPtr src.val) (b.slotPtr dst.val) x) →
      post.mem x = b.sPre.mem x := by
    simpa only [CollateralTransferFootprint, ite_eq_right (by decide : splTokenProgId ≠ splToken2022ProgId)]
      using h.frame
  exact ⟨frame, h.srcSize, h.dstSize, h.srcOwner, h.dstOwner,
    h.srcMintPre, h.dstMintPre, h.srcCommit, h.dstCommit⟩

/-- Caller readback for a token account. The balance is read from the callee snapshot,
    without assuming a debit or credit equation. -/
structure Token2022AccountReadback (b : Slots c metas signers ix pid) (i mint : Fin 7)
    (mem mem' : UInt64 → UInt8) (info : CpiAccountInfo) (post : SvmState) : Prop where
  size : (b.acct i).data.size = 165
  owner : (b.acct i).owner = splToken2022ProgId
  mintPre : (b.acct i).splMint = b.key mint
  amountPre : memReadU64 mem (info.dataPtr + 64) = (b.acct i).splAmount
  committed : ∃ a', (commitTx c metas signers post).accts (b.key i) = some a' ∧
    a'.owner = (b.acct i).owner ∧ a'.data.size = 165 ∧ a'.splMint = b.key mint ∧
    a'.splOwner = (b.acct i).splOwner ∧ a'.splState = 1 ∧
    ((b.acct i).splDelegateOpt = 0 → a'.splDelegateOpt = 0) ∧
    a'.splAmount = memReadU64 mem' (info.dataPtr + 64) ∧
    byteArrayReadU32 a'.data 0 = byteArrayReadU32 (b.acct i).data 0

/-- An actual CPI syscall and its decoded Token-2022 call, together with the outer caller frame.
    Unsigned and PDA-signed calls share this interface through the decoded seed fields. -/
structure Token2022TransferRun (b : Slots c metas signers ix pid) (src dst mint : Fin 7)
    (amount : UInt64) (h : VerifyCpiHandler) (post : SvmState) where
  before : SvmState
  after : SvmState
  ixPtr : UInt64
  infosPtr : UInt64
  infosLen : UInt64
  seedsPtr : UInt64
  seedsLen : UInt64
  inv : CpiInvocation
  propMem : UInt64 → UInt8
  srcInfo : CpiAccountInfo
  mintInfo : CpiAccountInfo
  dstInfo : CpiAccountInfo
  authInfo : CpiAccountInfo
  handler : before.cpiHandler = h
  decode : inv = decodeCpiInvocation before.mem ixPtr infosPtr infosLen seedsPtr seedsLen
    before.callerProgramId before.txDataAllocated before.callerSlotPrivileges
  syscall : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen before = .ok 0 after
  infos : inv.infos = [srcInfo, mintInfo, dstInfo, authInfo]
  token2022 : isToken2022Inv before.mem inv
  opcode : before.mem inv.dataPtr = 12
  amountEncoded : memReadU64 before.mem (inv.dataPtr + 1) = amount
  call : h before.mem inv = (0, propMem)
  source : Token2022AccountReadback b src mint before.mem propMem srcInfo post
  destination : Token2022AccountReadback b dst mint before.mem propMem dstInfo post
  destinationDelegate : ∀ a', (commitTx c metas signers post).accts (b.key dst) = some a' →
    a'.splDelegateOpt = (b.acct dst).splDelegateOpt
  frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (b.inDirtyDataSlots [0, 1] x ∨
      CollateralTransferFootprint splToken2022ProgId (b.slotPtr src.val) (b.slotPtr dst.val) x) →
    post.mem x = b.sPre.mem x

/-- Exact committed accounting follows from the Token-2022 policy and callee semantics.
    The run's caller readbacks contain no assumed balance change. -/
theorem transferChecked_token2022_commit
    {hCpi : VerifyCpiHandler} (hp : CpiPolicyAgaveToken2022 pid hCpi)
    (b : Slots c metas signers ix pid) (src dst mint : Fin 7) (amount : UInt64) (post : SvmState)
    (run : Token2022TransferRun b src dst mint amount hCpi post) :
    CollateralPostGen splToken2022ProgId b src dst mint amount post := by
  have canonical := cpiPolicyAgaveToken2022_agree hp _ _ _ run.token2022 run.call
  obtain ⟨source, mintInfo, dest, auth, infos, _, _, funded, room, debit, credit, _⟩ :=
    token2022_transferChecked_effect run.token2022 run.opcode canonical
  rw [run.infos] at infos
  simp only [List.cons.injEq, and_true] at infos
  obtain ⟨rfl, rfl, rfl, rfl⟩ := infos
  rw [run.amountEncoded, run.source.amountPre] at funded debit
  rw [run.amountEncoded, run.destination.amountPre] at room credit
  obtain ⟨a, foundA, ownerA, sizeA, mintA, walletA, stateA, delegateA, balanceA, magicA⟩ :=
    run.source.committed
  obtain ⟨d, foundD, ownerD, sizeD, mintD, walletD, stateD, _, balanceD, magicD⟩ :=
    run.destination.committed
  have debitWord : a.splAmount = (b.acct src).splAmount - amount := by
    apply UInt64.toNat_inj.mp
    rw [balanceA, debit, UInt64.toNat_sub_of_le]
    exact UInt64.le_iff_toNat_le.mpr funded
  have creditWord : d.splAmount = (b.acct dst).splAmount + amount := by
    apply UInt64.toNat_inj.mp
    rw [balanceD, credit, u64_add_toNat_noWrap room]
  exact ⟨run.frame, run.source.size, run.destination.size, run.source.owner, run.destination.owner,
    run.source.mintPre, run.destination.mintPre,
    ⟨a, foundA, ownerA, sizeA, mintA, walletA, stateA, delegateA, funded, debitWord, magicA⟩,
    ⟨d, foundD, ownerD, sizeD, mintD, walletD, stateD, run.destinationDelegate d foundD,
      room, creditWord, magicD⟩⟩

/-- Post-state facts of a vault handler covering both SPL Token v1 and Token-2022 transfers. -/
structure PostGen {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (src dst mint : Fin 7) (amount : UInt64)
    (dexUpdate : Dex → Dex) (stateUpdate : α → α) (hCpi : VerifyCpiHandler) (post : SvmState) : Prop where
  tokProg : b.key 6 = splTokenProgId ∨ b.key 6 = splToken2022ProgId
  frameSlots : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (b.inDirtyDataSlots [0, 1] x ∨ b.inDirtySlots [src.val, dst.val] x) →
    post.mem x = b.sPre.mem x
  dexCommit : ∃ a, (commitTx c metas signers post).accts (b.key 0) = some a ∧
    a.owner = (b.acct 0).owner ∧ a.data.size = (b.acct 0).data.size ∧
    Dex.readBytes a.data = dexUpdate (Dex.readBytes (b.acct 0).data)
  conservationCommit : Conserves (Dex.readBytes (b.acct 0).data) →
    ∃ a, (commitTx c metas signers post).accts (b.key 0) = some a ∧
      a.owner = (b.acct 0).owner ∧ a.data.size = (b.acct 0).data.size ∧ Conserves (Dex.readBytes a.data)
  stateCommit : ∃ a, (commitTx c metas signers post).accts (b.key 1) = some a ∧
    a.owner = (b.acct 1).owner ∧ a.data.size = (b.acct 1).data.size ∧
    codec.readBytes a.data = stateUpdate (codec.readBytes (b.acct 1).data)
  spl : b.key 6 = splTokenProgId → SplPostGen b src dst mint amount post
  tok22Keep : b.key 6 = splToken2022ProgId →
    ∀ i : Fin 7, i = src ∨ i = dst → (b.acct i).owner ≠ splToken2022ProgId →
      (∀ a, c.accts (b.key i) = some a → ∃ a', (commitTx c metas signers post).accts (b.key i) = some a' ∧
        a'.owner = a.owner ∧ a'.data = a.data) ∧
      (c.accts (b.key i) = none → ∀ a', (commitTx c metas signers post).accts (b.key i) = some a' →
        a'.owner = Pubkey.zero ∧ a'.data.size = 0)
  tok22NoEsc : b.key 6 = splToken2022ProgId → Token2022RuntimeGuard pid hCpi →
    ∀ i : Fin 7, i = src ∨ i = dst → (b.acct i).owner = splToken2022ProgId →
      ∀ a', (commitTx c metas signers post).accts (b.key i) = some a' → a'.owner ≠ pid
  others : ∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → k ≠ b.key src → k ≠ b.key dst → c.accts k = some a →
    ∃ a', (commitTx c metas signers post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data
  othersNone : ∀ k, k ≠ b.key 0 → k ≠ b.key 1 → k ≠ b.key src → k ≠ b.key dst → c.accts k = none →
    ∀ a', (commitTx c metas signers post).accts k = some a' → a'.owner = Pubkey.zero ∧ a'.data.size = 0

abbrev VaultResult {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (src dst mint : Fin 7) (amount : UInt64)
    (dexUpdate : Dex → Dex) (stateUpdate : α → α) (hCpi : VerifyCpiHandler) (post : SvmState) : Prop :=
  PostGen codec b src dst mint amount dexUpdate stateUpdate hCpi post ∧
    (b.key 6 = splTokenProgId → VaultPost codec b src dst amount dexUpdate stateUpdate post)

abbrev FrameSlots (b : Slots c metas signers ix pid) (src dst : Fin 7) (s t : SvmState) : Prop :=
  ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (b.inDirtyDataSlots [0, 1] x ∨ b.inDirtySlots [src.val, dst.val] x) →
    t.mem x = s.mem x

theorem core_readback_slots (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst i : Fin 7} {post : SvmState} (frame : FrameSlots b src dst b.sPre post)
    (hSrc : i ≠ src) (hDst : i ≠ dst) (hw : metaIsWritable metas (b.key i) = true) :
    TxCommitFrame.SlotReadback b post i := by
  refine (TxCommitFrame.readback_of_header ⟨nd i, hw⟩ ?_).1
  intro x hx
  apply (frame x (Nat.le_trans (b.slot_info (nd i)).1 hx.1) ?_).symm
  have hd : ¬ b.inDirtyDataSlots [0, 1] x := by
    rintro ⟨j, _, hj, inside⟩
    have base : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
      dataPtr_toNat_of_lt (FrameAuto.header_end_lt hj)
    unfold inSpanNat at inside
    change (b.slotPtr i.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr i.val).toNat + 88 at hx
    by_cases eq : i = j
    · subst j
      omega
    · rcases TxCommitFrame.slotDisjoint eq (nd i) hj with h | h
      all_goals omega
  have hs : ¬ b.inDirtySlots [src.val, dst.val] x := by
    rintro ⟨j, hj, ndj, inside⟩
    have hne : i ≠ j := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      intro eq
      rcases hj with hj | hj
      · exact hSrc (Fin.ext (by rw [eq, hj]))
      · exact hDst (Fin.ext (by rw [eq, hj]))
    rcases TxCommitFrame.slotDisjoint hne (nd i) ndj with hsep | hsep
    all_goals
      unfold inSlotFull at inside
      unfold inSpanNat at inside
      change (b.slotPtr i.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr i.val).toNat + 88 at hx
      omega
  exact not_or.mpr ⟨hd, hs⟩

theorem other_slots (b : Slots c metas signers ix pid)
    {src dst : Fin 7} {post : SvmState} (frame : FrameSlots b src dst b.sPre post)
    {k : Pubkey} (h0 : k ≠ b.key 0) (h1 : k ≠ b.key 1) (hs : k ≠ b.key src) (ht : k ≠ b.key dst) :
    (∀ a, c.accts k = some a → (commitTx c metas signers post).accts k = some a) ∧
    (c.accts k = none → ∀ a, (commitTx c metas signers post).accts k = some a →
      a.owner = Pubkey.zero ∧ a.data.size = 0) := by
  have frameSlots : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [0, 1, src.val, dst.val] x →
      post.mem x = b.sPre.mem x := fun x hlo hx => frame x hlo (fun hor => hx (hor.elim
    (fun h => let ⟨i, hi, hn, hm⟩ := b.inDirtyDataSlots_sub_inDirtySlots h
      ⟨i, List.mem_append_left [src.val, dst.val] hi, hn, hm⟩)
    (fun ⟨i, hi, hn, hm⟩ => ⟨i, List.mem_append_right [0, 1] hi, hn, hm⟩)))
  let D : Pubkey → Prop := fun p => p = b.key 0 ∨ p = b.key 1 ∨ p = b.key src ∨ p = b.key dst
  have memDirty (j : Nat) (hj : j < metas.length) (hm : j ∈ [0, 1, src.val, dst.val]) :
      D (metas[j]'hj).key := by
    have keyOf {i : Fin 7} (eq : j = i.val) : (metas[j]'hj).key = b.key i := by
      cases eq
      rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    exact hm.imp keyOf (Or.imp keyOf (Or.imp keyOf keyOf))
  have notDirty : ¬ D k := by simp [D, h0, h1, hs, ht]
  have avoid := AgaveAuto.SlotsAvoid.of_dirtySlots (b := b) (dirty := D) (slots := [0, 1, src.val, dst.val])
    fun i hi => memDirty i.val (Nat.lt_of_lt_of_le i.isLt b.hLen) hi
  refine ⟨fun a ha => ?_, fun absent a ha => ?_⟩
  · apply Eq.trans _ ha
    exact commitTx_untouched_of_not_in_dirtySlots_full c metas signers ix pid post [0, 1, src.val, dst.val] b.hB
      (fun x hlo h => frameSlots x hlo fun ⟨i, hi, hn, hx⟩ =>
        h _ (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i hn) hi hx)
      (fun j hj _ hk hm => notDirty (hk ▸ memDirty j hj hm)) (fun missing => by cases ha.symm.trans missing)
  · exact commitTx_preserves_universal_acct_pred
      (fun p a => c.accts p = none → ¬ D p → a.owner = Pubkey.zero ∧ a.data.size = 0)
      (fun _ _ _ h => h) (fun _ _ _ _ => ⟨rfl, rfl⟩)
      c metas signers ix pid defaultCpiHandler post _ b.hB (fun _ _ h e => nomatch h.symm.trans e)
      frameSlots (fun _ j hj hk nd _ ⟨x, hx, hw⟩ _ hc => (avoid j hj nd (hk ▸ hc) x (hk ▸ hx) hw).elim)
      k a ha absent notDirty
def VaultSigner (hCpi : VerifyCpiHandler) (pid : Pubkey)
    (priv : UInt64 → Option (Bool × Bool)) (s : SvmState) : Prop :=
  CpiPolicyAgave pid hCpi ∧ s.cpiHandler = hCpi ∧ s.callerProgramId = pubkeyToBytes pid ∧
    s.callerSlotPrivileges = priv ∧ StackRoom s 449
theorem VaultSigner.sub {s t : SvmState} (signer : VaultSigner hCpi pid priv s)
    {ptr off amount err value : UInt64}
    (run : subU64At ptr off amount err s = .ok value t) : VaultSigner hCpi pid priv t := by
  obtain ⟨-, -, -, rfl⟩ := (subU64At_ok_iff ..).mp run
  exact signer
theorem mirrorExecTransferChecked_ext_frame
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7} (hne : src ≠ dst) (hmSrc : mint ≠ src) (hmDst : mint ≠ dst)
    (haD : auth = src ∨ (auth ≠ src ∧ auth ≠ dst))
    (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {a signersPtr : Ptr} {amount : UInt64} {decimals : UInt8} {s0 sA sPost : SvmState}
    {dirty : List (Fin 7)} (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b dirty))
    (hHand0 : s0.cpiHandler = hCpi) (hAH : sA.cpiHandler = s0.cpiHandler)
    (hAC : sA.callerProgramId = s0.callerProgramId) (hAPriv : sA.callerSlotPrivileges = s0.callerSlotPrivileges)
    (hASp : sA.stackSp = a) (hALo : 344 ≤ a.toNat) (hAHi : a.toNat ≤ STACK_MEM_HI.toNat)
    (hAbvA : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x)
    (hA0 : sA.readU64 a = b.slotPtr src.val) (hA1 : sA.readU64 (a + 8) = b.slotPtr mint.val)
    (hA2 : sA.readU64 (a + 16) = b.slotPtr dst.val) (hA3 : sA.readU64 (a + 24) = b.slotPtr auth.val)
    (hTok22 : accKey s0 (b.slotPtr 6) = splToken2022ProgId)
    (hExec : mirrorExecTransferChecked (b.slotPtr 6) a amount decimals signersPtr sA = .ok () sPost) :
    sPost.stackSp = a - 344 ∧ sPost.cpiHandler = s0.cpiHandler ∧ sPost.callerProgramId = s0.callerProgramId ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [src.val, dst.val] x → sPost.mem x = s0.mem x) ∧
    (∀ j : Fin 7, accOwner s0 (b.slotPtr j.val) ≠ splToken2022ProgId →
      ∀ x : UInt64,
        (inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
          inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) →
        sPost.mem x = s0.mem x) ∧
    (Token2022RuntimeGuard pid hCpi →
      ∀ j : Fin 7, j = src ∨ j = dst → accOwner s0 (b.slotPtr j.val) = splToken2022ProgId →
        accOwner sPost (b.slotPtr j.val) ≠ pid) ∧
    (accCallerSigner s0 (b.slotPtr auth.val) = false →
      signersPtr ≠ 0 ∧ ∃ sPrep : SvmState, (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x) ∧
        (∀ x, a.toNat ≤ x.toNat → sPrep.mem x = sA.mem x) ∧
        cpiSignedBySeeds sPrep.mem s0.callerProgramId
          (AccountView.keyPtr (b.slotPtr auth.val)) signersPtr 1 = true) := by
  have infoOf (i : Fin 7) := b.slot_info (nd i)
  have hTok := infoOf 6
  have h6v : (6 : Fin 7).val = 6 := rfl
  rw [h6v] at hTok
  have hSrc := infoOf src
  have hDst := infoOf dst
  have hMint := infoOf mint
  have hAuth := infoOf auth
  dsimp only at hTok hSrc hDst hMint hAuth
  have hdrU (i : Fin 7) := b.hdr_unchanged_of_inDirtyDataSlots pre (nd i)
  have hdr (i : Fin 7) := b.slot_hdr_info_of_unchanged (nd i) (hdrU i)
  unfold mirrorExecTransferChecked at hExec
  obtain ⟨v0, sL0, hL0, hExec⟩ := (bind_ok_iff ..).mp hExec
  obtain ⟨rfl, hsL0⟩ := loadU64_ok_elim hL0
  obtain ⟨v1, sL1, hL1, hExec⟩ := (bind_ok_iff ..).mp hExec
  obtain ⟨rfl, hsL1⟩ := loadU64_ok_elim hL1
  obtain ⟨v2, sL2, hL2, hExec⟩ := (bind_ok_iff ..).mp hExec
  obtain ⟨rfl, hsL2⟩ := loadU64_ok_elim hL2
  obtain ⟨v3, sL3, hL3, hExec⟩ := (bind_ok_iff ..).mp hExec
  obtain ⟨rfl, hsL3⟩ := loadU64_ok_elim hL3
  rw [hsL3, hsL2, hsL1, hsL0, u64_add_0, hA0, hA1, hA2, hA3] at hExec
  obtain ⟨buf, s1, hAlloc, hExec⟩ := (bind_ok_iff ..).mp hExec
  have ⟨hBufEq, hBufHi, hs1Eq⟩ := stackAlloc_ok (n := 344) (by decide) (hASp ▸ hALo) hAlloc
  obtain ⟨_, sD0, hD0, hExec⟩ := (bind_ok_iff ..).mp hExec
  have hsD0 := storeU8_ok_elim hD0
  obtain ⟨_, sD1, hD1, hExec⟩ := (bind_ok_iff ..).mp hExec
  have hsD1 := storeU64_ok_elim hD1
  obtain ⟨_, sD2, hD2, hExec⟩ := (bind_ok_iff ..).mp hExec
  have hsD2 := storeU8_ok_elim hD2
  obtain ⟨_, sM0, hM0, hExec⟩ := (bind_ok_iff ..).mp hExec
  obtain ⟨_, sM1, hM1, hExec⟩ := (bind_ok_iff ..).mp hExec
  obtain ⟨_, sM2, hM2, hExec⟩ := (bind_ok_iff ..).mp hExec
  obtain ⟨_, sM3, hM3, hExec⟩ := (bind_ok_iff ..).mp hExec
  obtain ⟨_, sI0, hI0, hExec⟩ := (bind_ok_iff ..).mp hExec
  obtain ⟨_, sI1, hI1, hExec⟩ := (bind_ok_iff ..).mp hExec
  obtain ⟨_, sI2, hI2, hExec⟩ := (bind_ok_iff ..).mp hExec
  obtain ⟨_, sI3, hI3, hExec⟩ := (bind_ok_iff ..).mp hExec
  obtain ⟨_, sPrep, hIx, hExec⟩ := (bind_ok_iff ..).mp hExec
  obtain ⟨rc, sPost', hSys, hReq⟩ := (bind_ok_iff ..).mp hExec
  obtain ⟨hRc0, hEqPost⟩ := require_ok_elim hReq
  subst hEqPost
  have hRcEq : rc = 0 := beq_iff_eq.mp hRc0
  subst hRcEq
  simp only [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, show (40 : UInt64) + 32 = 72 from rfl,
    show (40 : UInt64) + 48 = 88 from rfl, show (104 : UInt64) + 56 = 160 from rfl,
    show (104 : UInt64) + 112 = 216 from rfl, show (104 : UInt64) + 168 = 272 from rfl] at hM1 hM2 hM3 hI1 hI2 hI3
  have hBufNW : buf.toNat + 344 ≤ STACK_MEM_HI.toNat := by
    have h344 : (344 : UInt64).toNat = 344 := rfl
    rw [← h344, hBufHi, hASp]
    exact hAHi
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h56 : (56 : UInt64).toNat = 56 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl
  have h80 : (80 : UInt64).toNat = 80 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h104 : (104 : UInt64).toNat = 104 := rfl
  have h160 : (160 : UInt64).toNat = 160 := rfl
  have h216 : (216 : UInt64).toNat = 216 := rfl
  have h272 : (272 : UInt64).toNat = 272 := rfl
  have h72Off : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
  have h40Off : ABI.accOwnerOffset.toNat = 40 := rfl
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hMaxPad : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have hP : ∀ c : UInt64, c.toNat ≤ 344 → (buf + c).toNat = buf.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  have h328 := ptr_add (b := buf) 328 328 (by omega)
  have h329 : (buf + 328 + 1).toNat = buf.toNat + 329 := by rw [ptr_add 1 1 (by omega), h328]
  have h337 : (buf + 328 + 9).toNat = buf.toNat + 337 := by rw [ptr_add 9 9 (by omega), h328]
  have hWData : ∀ x, ¬ inSpanNat (buf + 328) 10 x → sD2.mem x = sA.mem x := fun x hx => by
    rw [hsD2, hsD1, hsD0, hs1Eq, u64_add_0,
      mem_writeU8_ne _ _ x _ (fun h => hx ⟨by
          rw [h, h337]
          omega, by
          rw [h, h337]
          omega⟩),
      mem_writeU64_outside_span _ _ x _ (by omega)
        (fun hin => hx ⟨by
            have := hin.1
            omega, by
            have := hin.2
            have : (8 : UInt64).toNat = 8 := rfl
            omega⟩),
      mem_writeU8_ne _ _ x _ (fun h => hx ⟨by
          rw [h]
          omega, by
          rw [h]
          omega⟩)]
  have hS_M0 := writeMeta_ok_spec _ _ _ _ _ _ (by
    rw [ptr_add 40 40 (by omega)]
    omega) hM0
  have hS_M1 := writeMeta_ok_spec _ _ _ _ _ _ (by
    rw [ptr_add 56 56 (by omega)]
    omega) hM1
  have hS_M2 := writeMeta_ok_spec _ _ _ _ _ _ (by
    rw [ptr_add 72 72 (by omega)]
    omega) hM2
  have hS_M3 := writeMeta_ok_spec _ _ _ _ _ _ (by
    rw [ptr_add 88 88 (by omega)]
    omega) hM3
  have hS_I0 := writeAccountInfo_ok_spec _ _ _ _ (by
    rw [ptr_add 104 104 (by omega)]
    omega) hI0
  have hS_I1 := writeAccountInfo_ok_spec _ _ _ _ (by
    rw [ptr_add 160 160 (by omega)]
    omega) hI1
  have hS_I2 := writeAccountInfo_ok_spec _ _ _ _ (by
    rw [ptr_add 216 216 (by omega)]
    omega) hI2
  have hS_I3 := writeAccountInfo_ok_spec _ _ _ _ (by
    rw [ptr_add 272 272 (by omega)]
    omega) hI3
  have hS_Ix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hIx
  have hSub : ∀ (c : UInt64) (len : Nat) (x : UInt64), c.toNat + len ≤ 344 →
      ¬ inSpanNat buf 344 x → ¬ inSpanNat (buf + c) len x :=
    fun c len x hcl hx hin => hx ⟨by
        have := hin.1
        rw [hP c (by omega)] at this
        omega, by
        have := hin.2
        rw [hP c (by omega)] at this
        omega⟩
  have hPrepOut : ∀ x, ¬ inSpanNat buf 344 x → sPrep.mem x = sA.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => hx ⟨hin.1, by
        unfold inSpanNat at hin
        omega⟩),
      hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hSub 272 51 x (by decide) hx),
      hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hSub 216 51 x (by decide) hx),
      hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hSub 160 51 x (by decide) hx),
      hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hSub 104 51 x (by decide) hx),
      hS_M3.2.2.2.2.2.2.2 x (hSub 88 10 x (by decide) hx),
      hS_M2.2.2.2.2.2.2.2 x (hSub 72 10 x (by decide) hx),
      hS_M1.2.2.2.2.2.2.2 x (hSub 56 10 x (by decide) hx),
      hS_M0.2.2.2.2.2.2.2 x (hSub 40 10 x (by decide) hx),
      hWData x (hSub 328 10 x (by decide) hx)]
  have hAboveEq := stack_preserves_above_accLo hBufNW hPrepOut
  have hPrepAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x :=
    fun x hx => (hAboveEq x hx).trans (hAbvA x hx)
  have hStepAbv : ∀ (st1 st2 : SvmState) (c : UInt64) (len : Nat), c.toNat + len ≤ 344 →
      (∀ x, ¬ inSpanNat (buf + c) len x → st2.mem x = st1.mem x) →
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → st1.mem x = sA.mem x) →
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → st2.mem x = sA.mem x) := fun st1 st2 c len hcl h1 h2 x hx => by
    rw [h1 x fun hin => by
    unfold inSpanNat at hin
    rw [hP c (by omega)] at hin
    omega]
    exact h2 x hx
  have hAbvM3 := hStepAbv _ _ 88 10 (by decide) hS_M3.2.2.2.2.2.2.2
    (hStepAbv _ _ 72 10 (by decide) hS_M2.2.2.2.2.2.2.2
      (hStepAbv _ _ 56 10 (by decide) hS_M1.2.2.2.2.2.2.2
        (hStepAbv _ _ 40 10 (by decide) hS_M0.2.2.2.2.2.2.2 (stack_preserves_above_accLo (by omega) hWData))))
  have hAbvI0 := hStepAbv _ _ 104 51 (by decide) hS_I0.2.2.2.2.2.2.2.2.2.2.2 hAbvM3
  have hAbvI1 := hStepAbv _ _ 160 51 (by decide) hS_I1.2.2.2.2.2.2.2.2.2.2.2 hAbvI0
  have hAbvI2 := hStepAbv _ _ 216 51 (by decide) hS_I2.2.2.2.2.2.2.2.2.2.2.2 hAbvI1
  have hRS0 := accHeader_eq_of_above hSrc.1 (by omega) hAbvM3
  have hRS1 := accHeader_eq_of_above hMint.1 (by omega) hAbvI0
  have hRS2 := accHeader_eq_of_above hDst.1 (by omega) hAbvI1
  have hRS3 := accHeader_eq_of_above hAuth.1 (by omega) hAbvI2
  have hRSub : ∀ (c1 : UInt64) (l1 : Nat) (c2 : UInt64) (l2 : Nat), c1.toNat + l1 ≤ 344 →
      c2.toNat + l2 ≤ 344 → (c1.toNat + l1 ≤ c2.toNat ∨ c2.toNat + l2 ≤ c1.toNat) →
      ∀ x, inSpanNat (buf + c1) l1 x → ¬ inSpanNat (buf + c2) l2 x :=
    fun c1 l1 c2 l2 h1 h2 hd x hx hin => by
      unfold inSpanNat at hx hin
      rw [hP c1 (by omega)] at hx
      rw [hP c2 (by omega)] at hin
      omega
  have hInfo0 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI0) (s0 := sA) (ptr := buf + 104)
    (acc := b.slotPtr src.val) (by
      rw [ptr_add 104 104 (by omega)]
      omega)
    (fun x hx => by
      rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
          unfold inSpanNat at hx hin
          rw [ptr_add 104 104 (by omega)] at hx
          omega),
        hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 272 51 (by decide) (by decide) (by decide) x hx),
        hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 216 51 (by decide) (by decide) (by decide) x hx),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 160 51 (by decide) (by decide) (by decide) x hx)])
    hS_I0.2.2.2.2.1 hS_I0.2.2.2.2.2.1 (hS_I0.2.2.2.2.2.2.1.trans hRS0.1) hS_I0.2.2.2.2.2.2.2.1
    hS_I0.2.2.2.2.2.2.2.2.1 (hS_I0.2.2.2.2.2.2.2.2.2.1.trans hRS0.2.1)
    (hS_I0.2.2.2.2.2.2.2.2.2.2.1.trans hRS0.2.2)
  have hInfo1 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI1) (s0 := sA) (ptr := buf + 160)
    (acc := b.slotPtr mint.val) (by
      rw [ptr_add 160 160 (by omega)]
      omega)
    (fun x hx => by
      rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
          unfold inSpanNat at hx hin
          rw [ptr_add 160 160 (by omega)] at hx
          omega),
        hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 160 51 272 51 (by decide) (by decide) (by decide) x hx),
        hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 160 51 216 51 (by decide) (by decide) (by decide) x hx)])
    hS_I1.2.2.2.2.1 hS_I1.2.2.2.2.2.1 (hS_I1.2.2.2.2.2.2.1.trans hRS1.1) hS_I1.2.2.2.2.2.2.2.1
    hS_I1.2.2.2.2.2.2.2.2.1 (hS_I1.2.2.2.2.2.2.2.2.2.1.trans hRS1.2.1)
    (hS_I1.2.2.2.2.2.2.2.2.2.2.1.trans hRS1.2.2)
  have hInfo2 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI2) (s0 := sA) (ptr := buf + 216)
    (acc := b.slotPtr dst.val) (by
      rw [ptr_add 216 216 (by omega)]
      omega)
    (fun x hx => by
      rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
          unfold inSpanNat at hx hin
          rw [ptr_add 216 216 (by omega)] at hx
          omega),
        hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 216 51 272 51 (by decide) (by decide) (by decide) x hx)])
    hS_I2.2.2.2.2.1 hS_I2.2.2.2.2.2.1 (hS_I2.2.2.2.2.2.2.1.trans hRS2.1) hS_I2.2.2.2.2.2.2.2.1
    hS_I2.2.2.2.2.2.2.2.2.1 (hS_I2.2.2.2.2.2.2.2.2.2.1.trans hRS2.2.1)
    (hS_I2.2.2.2.2.2.2.2.2.2.2.1.trans hRS2.2.2)
  have hInfo3 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI3) (s0 := sA) (ptr := buf + 272)
    (acc := b.slotPtr auth.val) (by
      rw [ptr_add 272 272 (by omega)]
      omega)
    (fun x hx => hS_Ix.2.2.2.2.2.2.2.2.2 x
      (fun hin => by
          unfold inSpanNat at hx hin
          rw [ptr_add 272 272 (by omega)] at hx
          omega))
    hS_I3.2.2.2.2.1 hS_I3.2.2.2.2.2.1 (hS_I3.2.2.2.2.2.2.1.trans hRS3.1) hS_I3.2.2.2.2.2.2.2.1
    hS_I3.2.2.2.2.2.2.2.2.1 (hS_I3.2.2.2.2.2.2.2.2.2.1.trans hRS3.2.1)
    (hS_I3.2.2.2.2.2.2.2.2.2.2.1.trans hRS3.2.2)
  obtain ⟨_, _, hPrivOk, proposedMem, hHandCall, hSpPost, hHandPost, hCallerPost, _, hMemPost, _, _⟩ :=
    sysInvokeSignedC_ok0_elim buf (buf + 104) 4 signersPtr (if signersPtr == 0 then 0 else 1) sPrep sPost hSys
  have hPrepSp : sPrep.stackSp = buf := by
    rw [hS_Ix.1, hS_I3.1, hS_I2.1, hS_I1.1, hS_I0.1, hS_M3.1, hS_M2.1, hS_M1.1, hS_M0.1, hsD2, hsD1, hsD0, hs1Eq]
    rfl
  have hD2_st : sD2.cpiHandler = sA.cpiHandler ∧ sD2.callerProgramId = sA.callerProgramId ∧
      sD2.callerSlotPrivileges = sA.callerSlotPrivileges := by
    rw [hsD2, hsD1, hsD0, hs1Eq]
    exact ⟨rfl, rfl, rfl⟩
  have hPrepHand : sPrep.cpiHandler = hCpi := by
    rw [hS_Ix.2.1, hS_I3.2.1, hS_I2.2.1, hS_I1.2.1, hS_I0.2.1, hS_M3.2.1, hS_M2.2.1, hS_M1.2.1, hS_M0.2.1,
      hD2_st.1, hAH, hHand0]
  have hPrepCaller : sPrep.callerProgramId = s0.callerProgramId := by
    rw [hS_Ix.2.2.1, hS_I3.2.2.1, hS_I2.2.2.1, hS_I1.2.2.1, hS_I0.2.2.1, hS_M3.2.2.1, hS_M2.2.2.1, hS_M1.2.2.1,
      hS_M0.2.2.1, hD2_st.2.1, hAC]
  have hPrepPriv : sPrep.callerSlotPrivileges = s0.callerSlotPrivileges := by
    rw [writeInstruction_callerSlotPrivileges hIx, writeAccountInfo_callerSlotPrivileges hI3,
      writeAccountInfo_callerSlotPrivileges hI2, writeAccountInfo_callerSlotPrivileges hI1,
      writeAccountInfo_callerSlotPrivileges hI0, writeMeta_callerSlotPrivileges hM3,
      writeMeta_callerSlotPrivileges hM2, writeMeta_callerSlotPrivileges hM1,
      writeMeta_callerSlotPrivileges hM0, hD2_st.2.2, hAPriv]
  rw [hPrepHand] at hHandCall
  let inv := decodeCpiInvocation sPrep.mem buf (buf + 104) 4 signersPtr (if signersPtr == 0 then 0 else 1)
    sPrep.callerProgramId sPrep.txDataAllocated sPrep.callerSlotPrivileges
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr (b.slotPtr 6) := hS_Ix.2.2.2.2.1
  have hInvMetasPtr : inv.metasPtr = buf + 40 := hS_Ix.2.2.2.2.2.1
  have hInvMetasLen : inv.metasLen = 4 := hS_Ix.2.2.2.2.2.2.1
  have hInvInfos : inv.infos = [tcInfo sA (buf + 104) (b.slotPtr src.val),
      tcInfo sA (buf + 160) (b.slotPtr mint.val), tcInfo sA (buf + 216) (b.slotPtr dst.val),
      tcInfo sA (buf + 272) (b.slotPtr auth.val)] := by
    show decodeCpiInfos sPrep.mem (buf + 104) 4 = _
    unfold decodeCpiInfos
    rw [hInfo0, show buf + 104 + 56 = buf + 160 by
    rw [u64_add_assoc]
    rfl]
    unfold decodeCpiInfos
    rw [hInfo1, show buf + 160 + 56 = buf + 216 by
    rw [u64_add_assoc]
    rfl]
    unfold decodeCpiInfos
    rw [hInfo2, show buf + 216 + 56 = buf + 272 by
    rw [u64_add_assoc]
    rfl]
    unfold decodeCpiInfos
    rw [hInfo3]
    rfl
  have metaEq {sM : SvmState} {c : UInt64} {acc : AccountView} {w sg : UInt8}
      (hc : c.toNat + 10 ≤ 344) (hAg : ∀ x, inSpanNat (buf + c) 10 x → sPrep.mem x = sM.mem x)
      (hPk : sM.readU64 (buf + c) = AccountView.keyPtr acc) (hW : sM.mem (buf + c + 8) = w)
      (hS : sM.mem (buf + c + 9) = sg) :
      ({ pubkeyPtr := memReadU64 sPrep.mem (buf + c), isWritable := sPrep.mem (buf + c + 8) != 0,
         isSigner := sPrep.mem (buf + c + 9) != 0 } : CpiAccountMeta) =
        { pubkeyPtr := AccountView.keyPtr acc, isWritable := w != 0, isSigner := sg != 0 } := by
    have hpc := hP c (by omega)
    have r0 : memReadU64 sPrep.mem (buf + c) = AccountView.keyPtr acc :=
      (memReadU64_eq_readU64 ..).trans ((readU64_eq_of_memEqRange (by omega) fun x hx =>
        hAg x (by
            unfold inSpan at hx
            have : (8 : UInt64).toNat = 8 := rfl
            exact ⟨hx.1, by omega⟩)).trans hPk)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h9 : (9 : UInt64).toNat = 9 := rfl
    have hp8 : (buf + c + 8).toNat = (buf + c).toNat + 8 := u64_add_toNat_noWrap (by omega)
    have hp9 : (buf + c + 9).toNat = (buf + c).toNat + 9 := u64_add_toNat_noWrap (by omega)
    simp [r0, (hAg _ ⟨by omega, by omega⟩).trans hW, (hAg _ ⟨by omega, by omega⟩).trans hS]
  have hM0_eq : ∀ x, inSpanNat (buf + 40) 10 x → sPrep.mem x = sM0.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
    unfold inSpanNat at hx hin
    rw [hP 40 (by decide)] at hx
    omega),
      hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 40 10 272 51 (by decide) (by decide) (by decide) x hx),
      hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 40 10 216 51 (by decide) (by decide) (by decide) x hx),
      hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 40 10 160 51 (by decide) (by decide) (by decide) x hx),
      hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 40 10 104 51 (by decide) (by decide) (by decide) x hx),
      hS_M3.2.2.2.2.2.2.2 x (hRSub 40 10 88 10 (by decide) (by decide) (by decide) x hx),
      hS_M2.2.2.2.2.2.2.2 x (hRSub 40 10 72 10 (by decide) (by decide) (by decide) x hx),
      hS_M1.2.2.2.2.2.2.2 x (hRSub 40 10 56 10 (by decide) (by decide) (by decide) x hx)]
  have hM1_eq : ∀ x, inSpanNat (buf + 56) 10 x → sPrep.mem x = sM1.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
    unfold inSpanNat at hx hin
    rw [hP 56 (by decide)] at hx
    omega),
      hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 56 10 272 51 (by decide) (by decide) (by decide) x hx),
      hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 56 10 216 51 (by decide) (by decide) (by decide) x hx),
      hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 56 10 160 51 (by decide) (by decide) (by decide) x hx),
      hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 56 10 104 51 (by decide) (by decide) (by decide) x hx),
      hS_M3.2.2.2.2.2.2.2 x (hRSub 56 10 88 10 (by decide) (by decide) (by decide) x hx),
      hS_M2.2.2.2.2.2.2.2 x (hRSub 56 10 72 10 (by decide) (by decide) (by decide) x hx)]
  have hM2_eq : ∀ x, inSpanNat (buf + 72) 10 x → sPrep.mem x = sM2.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
    unfold inSpanNat at hx hin
    rw [hP 72 (by decide)] at hx
    omega),
      hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 72 10 272 51 (by decide) (by decide) (by decide) x hx),
      hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 72 10 216 51 (by decide) (by decide) (by decide) x hx),
      hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 72 10 160 51 (by decide) (by decide) (by decide) x hx),
      hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 72 10 104 51 (by decide) (by decide) (by decide) x hx),
      hS_M3.2.2.2.2.2.2.2 x (hRSub 72 10 88 10 (by decide) (by decide) (by decide) x hx)]
  have hM3_eq : ∀ x, inSpanNat (buf + 88) 10 x → sPrep.mem x = sM3.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
    unfold inSpanNat at hx hin
    rw [hP 88 (by decide)] at hx
    omega),
      hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 88 10 272 51 (by decide) (by decide) (by decide) x hx),
      hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 88 10 216 51 (by decide) (by decide) (by decide) x hx),
      hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 88 10 160 51 (by decide) (by decide) (by decide) x hx),
      hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 88 10 104 51 (by decide) (by decide) (by decide) x hx)]
  have hMetas : decodeCpiMetas sPrep.mem inv.metasPtr inv.metasLen.toNat =
      [{ pubkeyPtr := AccountView.keyPtr (b.slotPtr src.val), isWritable := true, isSigner := false },
       { pubkeyPtr := AccountView.keyPtr (b.slotPtr mint.val), isWritable := false, isSigner := false },
       { pubkeyPtr := AccountView.keyPtr (b.slotPtr dst.val), isWritable := true, isSigner := false },
       { pubkeyPtr := AccountView.keyPtr (b.slotPtr auth.val), isWritable := false, isSigner := true }] := by
    rw [show inv.metasPtr = buf + 40 from hS_Ix.2.2.2.2.2.1, show inv.metasLen = 4 from hS_Ix.2.2.2.2.2.2.1]
    change decodeCpiMetas sPrep.mem (buf + 40) 4 = _
    have me0 := metaEq (by decide) hM0_eq hS_M0.2.2.2.2.1 hS_M0.2.2.2.2.2.1 hS_M0.2.2.2.2.2.2.1
    have me1 := metaEq (by decide) hM1_eq hS_M1.2.2.2.2.1 hS_M1.2.2.2.2.2.1 hS_M1.2.2.2.2.2.2.1
    have me2 := metaEq (by decide) hM2_eq hS_M2.2.2.2.2.1 hS_M2.2.2.2.2.2.1 hS_M2.2.2.2.2.2.2.1
    have me3 := metaEq (by decide) hM3_eq hS_M3.2.2.2.2.1 hS_M3.2.2.2.2.2.1 hS_M3.2.2.2.2.2.2.1
    unfold decodeCpiMetas
    rw [me0, show buf + 40 + 16 = buf + 56 by
    rw [u64_add_assoc]
    rfl]
    unfold decodeCpiMetas
    rw [me1, show buf + 56 + 16 = buf + 72 by
    rw [u64_add_assoc]
    rfl]
    unfold decodeCpiMetas
    rw [me2, show buf + 72 + 16 = buf + 88 by
    rw [u64_add_assoc]
    rfl]
    unfold decodeCpiMetas
    rw [me3]
    simp [decodeCpiMetas]
  have hProgKey22 : readPubkey sPrep inv.progKeyPtr = splToken2022ProgId := by
    rw [hInvProg]
    have hkp := keyPtr_toNat_of_lt (a := b.slotPtr 6) (by omega)
    exact (readPubkey_eq_of_memEqRange (by omega) fun x hx =>
      hPrepAbv x (by
          unfold inSpan at hx
          omega)).trans hTok22
  have hNotSpl : ¬ isSplTokenV1Inv sPrep.mem inv := fun hSpl =>
    (by decide : splToken2022ProgId ≠ splTokenProgId)
      (hProgKey22.symm.trans ((isSplTokenV1Inv_iff_readPubkey sPrep inv).mp hSpl))
  have hNotSys : ¬ isSystemProgInv sPrep.mem inv := fun hSysInv =>
    (by decide : splToken2022ProgId ≠ systemProgId)
      (hProgKey22.symm.trans ((isSystemProgInv_iff_readPubkey sPrep inv).mp hSysInv))
  have hNotSelf : ¬ isProgInv pid sPrep.mem inv := fun hSelf =>
    hNe22 (((isProgInv_iff_readPubkey pid sPrep inv).mp hSelf).symm.trans hProgKey22)
  obtain ⟨hFr, _, _⟩ := hPol.2 sPrep.mem proposedMem inv hNotSpl hNotSys hNotSelf hHandCall
  have slotLenEq (i : Fin 7) : (sA.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (b.acct i).data.size := by
    have hi := infoOf i
    have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
    have h80 : (b.slotPtr i.val + ABI.accDataLenOffset).toNat = (b.slotPtr i.val).toNat + 80 :=
      u64_add_toNat_noWrap (by omega)
    rw [readU64_eq_of_memEqRange (by omega) fun x hx => hAbvA x (by
    unfold inSpan at hx
    omega)]
    rw [(hdr i).2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have wrtCase {w : CpiAccountInfo} (hw : w ∈ inv.infos) (hW : cpiMetaAllowsWrite sPrep.mem inv w = true) :
      (w.ownerPtr = AccountView.ownerPtr (b.slotPtr src.val) ∧
       w.lamportsPtr = b.slotPtr src.val + ABI.accLamportsOffset ∧
       w.dataPtr = b.dataPtr src.val ∧ w.dataLen.toNat = (b.acct src).data.size) ∨
      (w.ownerPtr = AccountView.ownerPtr (b.slotPtr dst.val) ∧
       w.lamportsPtr = b.slotPtr dst.val + ABI.accLamportsOffset ∧
       w.dataPtr = b.dataPtr dst.val ∧ w.dataLen.toNat = (b.acct dst).data.size) := by
    have keyOf (i : Fin 7) : readPubkey sPrep (AccountView.keyPtr (b.slotPtr i.val)) = b.key i := by
      have hi := infoOf i
      have hkp := keyPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
      exact (readPubkey_eq_of_memEqRange (by omega) fun x hx =>
        hPrepAbv x (by
            unfold inSpan at hx
            omega)).trans (hdr i).1
    have keyMemEq {i j : Fin 7} (ne : i ≠ j) :
        memEq32 sPrep.mem (AccountView.keyPtr (b.slotPtr i.val)) (AccountView.keyPtr (b.slotPtr j.val)) = false := by
      cases hq : memEq32 sPrep.mem (AccountView.keyPtr (b.slotPtr i.val)) (AccountView.keyPtr (b.slotPtr j.val))
      · rfl
      · exfalso
        have eq := (memEq32_iff_readPubkey sPrep _ _).mp hq
        rw [keyOf i, keyOf j] at eq
        exact b.key_ne ne (nd i) (nd j) eq
    unfold cpiMetaAllowsWrite at hW
    rw [hMetas] at hW
    simp only [Bool.not_eq_true', Bool.or_eq_true] at hW
    split at hW
    · cases hW
    · simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.true_and, Bool.false_and, Bool.false_or,
        Bool.or_eq_true] at hW
      rw [hInvInfos] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, rfl, rfl, slotLenEq src⟩
      · simp only [keyMemEq hmSrc, keyMemEq hmDst, Bool.false_eq_true, or_self] at hW
      · exact Or.inr ⟨rfl, rfl, rfl, slotLenEq dst⟩
      · rcases haD with rfl | ⟨haS, haD⟩
        · exact Or.inl ⟨rfl, rfl, rfl, slotLenEq auth⟩
        · simp only [keyMemEq haS, keyMemEq haD, Bool.false_eq_true, or_self] at hW
  have info16Of (x wPtr : Ptr) (hx : ACC_MEM_LO.toNat ≤ x.toNat) {c : UInt64} (hc : c.toNat + 56 ≤ 344)
      (hwEq : wPtr = buf + c) : ¬ inSpan (wPtr + 16) 8 x := fun h16 => by
    have hc' := hP c (by omega)
    have h16' := u64_add_toNat_noWrap (a := buf + c) (b := 16) (by omega)
    unfold inSpan at h16
    rw [hwEq] at h16
    omega
  have propOutside (x : Ptr) (hx : ACC_MEM_LO.toNat ≤ x.toNat) (hNot : ¬ b.inDirtySlots [src.val, dst.val] x) :
      sPost.mem x = s0.mem x := by
    have noW {i : Fin 7} (hi : i = src ∨ i = dst) : ¬ inSlotFull (b.slotPtr i.val) (b.acct i).data.size x :=
      fun hf => hNot ⟨i, by
          rcases hi with rfl | rfl
          all_goals simp, nd i, hf⟩
    have notInW (w : CpiAccountInfo) (hw : w ∈ inv.infos) (hW : cpiMetaAllowsWrite sPrep.mem inv w = true) :
        ¬ inSpanNat w.dataPtr (w.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x ∧
        ¬ inSpan w.lamportsPtr 8 x ∧ ¬ inSpan (w.infoPtr + 16) 8 x ∧
        ¬ inSpan (w.lamportsPtr + 8) 8 x ∧ ¬ inSpan w.ownerPtr 32 x := by
      have infoAt {i : Fin 7} (hi : i = src ∨ i = dst)
          (hEq : w.ownerPtr = AccountView.ownerPtr (b.slotPtr i.val) ∧
                 w.lamportsPtr = b.slotPtr i.val + ABI.accLamportsOffset ∧
                 w.dataPtr = b.dataPtr i.val ∧ w.dataLen.toNat = (b.acct i).data.size) :
          ¬ inSpanNat w.dataPtr (w.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x ∧
          ¬ inSpan w.lamportsPtr 8 x ∧ ¬ inSpan (w.lamportsPtr + 8) 8 x ∧ ¬ inSpan w.ownerPtr 32 x := by
        have hinfo := infoOf i
        have hd := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
        change (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 at hd
        have ho := ownerPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
        have bad := noW hi
        unfold inSlotFull at bad
        refine ⟨fun h => bad ?_, fun h => bad ?_, fun h => bad ?_, fun h => bad ?_⟩
        · unfold inSpanNat at h ⊢
          rw [hEq.2.2.1, hEq.2.2.2, hd] at h
          omega
        · unfold inSpan at h
          unfold inSpanNat
          rw [hEq.2.1] at h
          have h72S := u64_add_toNat_noWrap (a := b.slotPtr i.val) (b := ABI.accLamportsOffset) (by omega)
          omega
        · unfold inSpan at h
          unfold inSpanNat
          rw [hEq.2.1] at h
          have h72S := u64_add_toNat_noWrap (a := b.slotPtr i.val) (b := ABI.accLamportsOffset) (by omega)
          have h80S := u64_add_toNat_noWrap (a := b.slotPtr i.val + ABI.accLamportsOffset) (b := 8) (by omega)
          omega
        · unfold inSpan at h
          unfold inSpanNat
          rw [hEq.1, ho] at h
          omega
      have info16 : ¬ inSpan (w.infoPtr + 16) 8 x := by
        rw [hInvInfos] at hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact info16Of x (buf + 104) hx (by decide) rfl
        · exact info16Of x (buf + 160) hx (by decide) rfl
        · exact info16Of x (buf + 216) hx (by decide) rfl
        · exact info16Of x (buf + 272) hx (by decide) rfl
      rcases wrtCase hw hW with h | h
      · obtain ⟨a1, a2, a3, a4⟩ := infoAt (Or.inl rfl) h
        exact ⟨a1, a2, info16, a3, a4⟩
      · obtain ⟨a1, a2, a3, a4⟩ := infoAt (Or.inr rfl) h
        exact ⟨a1, a2, info16, a3, a4⟩
    have hProp : proposedMem x = sPrep.mem x :=
      hFr x (fun w hw hW _ h => (notInW w hw hW).1 h) (fun w hw hW h => (notInW w hw hW).2.1 h)
        (fun w hw hW _ => ⟨(notInW w hw hW).2.2.1, (notInW w hw hW).2.2.2.1⟩)
        (fun w hw hW _ _ h => (notInW w hw hW).2.2.2.2 h)
    rw [hMemPost x]
    by_cases hWr : cpiAddrWritable sPrep.mem proposedMem inv x (cpiModeOf sPrep inv) = true
    · rw [ite_eq_left hWr]
      exact hProp.trans (hPrepAbv x hx)
    · rw [ite_eq_right hWr]
      exact hPrepAbv x hx
  have ownKeep (j : Fin 7) (hNot : accOwner s0 (b.slotPtr j.val) ≠ splToken2022ProgId) (x : Ptr)
      (hx : inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
            inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) :
      sPost.mem x = s0.mem x := by
    have hj := infoOf j
    have xLo : ACC_MEM_LO.toNat ≤ x.toNat := by
      rcases hx with hx | hx
      · unfold inSpan at hx
        have ho := ownerPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
        omega
      · unfold inSpanNat at hx
        have h80J := u64_add_toNat_noWrap (a := b.slotPtr j.val) (b := ABI.accDataLenOffset) (by omega)
        omega
    by_cases hIn : j = src ∨ j = dst
    · have hNotCallee (i : Fin 7) (hi : j = i) :
          memEq32 sPrep.mem (AccountView.ownerPtr (b.slotPtr i.val)) inv.progKeyPtr = false := by
        subst hi
        cases hq : memEq32 sPrep.mem (AccountView.ownerPtr (b.slotPtr j.val)) inv.progKeyPtr
        · rfl
        · exfalso
          have eq := (memEq32_iff_readPubkey sPrep _ _).mp hq
          have ho := ownerPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
          have eqL : readPubkey sPrep (AccountView.ownerPtr (b.slotPtr j.val)) = accOwner s0 (b.slotPtr j.val) :=
            readPubkey_eq_of_memEqRange (by omega) fun y hy => hPrepAbv y (by
                unfold inSpan at hy
                omega)
          rw [eqL, hProgKey22] at eq
          exact hNot eq
      have hDisj (w : CpiAccountInfo) (hw : w ∈ inv.infos) (hW : cpiMetaAllowsWrite sPrep.mem inv w = true) :
          (memEq32 sPrep.mem w.ownerPtr inv.progKeyPtr = true →
            ¬ inSpanNat w.dataPtr (w.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x ∧
            ¬ inSpan (w.infoPtr + 16) 8 x ∧ ¬ inSpan (w.lamportsPtr + 8) 8 x ∧ ¬ inSpan w.ownerPtr 32 x) ∧
          ¬ inSpan w.lamportsPtr 8 x := by
        have disOf {k : Fin 7} (hk : k = src ∨ k = dst)
            (hEq : w.ownerPtr = AccountView.ownerPtr (b.slotPtr k.val) ∧
                   w.lamportsPtr = b.slotPtr k.val + ABI.accLamportsOffset ∧
                   w.dataPtr = b.dataPtr k.val ∧ w.dataLen.toNat = (b.acct k).data.size) :
            (memEq32 sPrep.mem w.ownerPtr inv.progKeyPtr = true →
              ¬ inSpanNat w.dataPtr (w.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x ∧
              ¬ inSpan (w.lamportsPtr + 8) 8 x ∧ ¬ inSpan w.ownerPtr 32 x) ∧
            ¬ inSpan w.lamportsPtr 8 x := by
          have hkInfo := infoOf k
          have hoJ := ownerPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
          have h80J := u64_add_toNat_noWrap (a := b.slotPtr j.val) (b := ABI.accDataLenOffset) (by omega)
          by_cases eqJK : j = k
          · refine ⟨fun hCal => absurd hCal (by
              rw [hEq.1, hNotCallee k eqJK]
              decide), fun hLam => ?_⟩
            rw [hEq.2.1, ← eqJK] at hLam
            have h72J := u64_add_toNat_noWrap (a := b.slotPtr j.val) (b := ABI.accLamportsOffset) (by omega)
            unfold inSpan at hLam
            rcases hx with hx | hx
            · unfold inSpan at hx
              omega
            · unfold inSpanNat at hx
              omega
          · have hdK := dataPtr_toNat_of_lt (a := b.slotPtr k.val) (by omega)
            change (b.dataPtr k.val).toNat = (b.slotPtr k.val).toNat + 88 at hdK
            have hoK := ownerPtr_toNat_of_lt (a := b.slotPtr k.val) (by omega)
            have hFullJ : inSlotFull (b.slotPtr j.val) (b.acct j).data.size x := by
              unfold inSlotFull inSpanNat
              rcases hx with hx | hx
              · unfold inSpan at hx
                omega
              · unfold inSpanNat at hx
                omega
            have nFullK : ¬ inSlotFull (b.slotPtr k.val) (b.acct k).data.size x := fun hK => by
              unfold inSlotFull inSpanNat at hFullJ hK
              rcases TxCommitFrame.slotDisjoint eqJK (nd j) (nd k) with hsep | hsep
              all_goals omega
            refine ⟨fun _ => ⟨fun h => nFullK ?_, fun h => nFullK ?_, fun h => nFullK ?_⟩,
              fun h => nFullK ?_⟩
            · unfold inSpanNat at h
              unfold inSlotFull inSpanNat
              rw [hEq.2.2.1, hEq.2.2.2, hdK] at h
              omega
            · unfold inSpan at h
              unfold inSlotFull inSpanNat
              rw [hEq.2.1] at h
              have h72K := u64_add_toNat_noWrap (a := b.slotPtr k.val) (b := ABI.accLamportsOffset) (by omega)
              have h80K := u64_add_toNat_noWrap (a := b.slotPtr k.val + ABI.accLamportsOffset) (b := 8) (by omega)
              omega
            · unfold inSpan at h
              unfold inSlotFull inSpanNat
              rw [hEq.1, hoK] at h
              omega
            · unfold inSpan at h
              unfold inSlotFull inSpanNat
              rw [hEq.2.1, u64_add_toNat_noWrap (by omega)] at h
              omega
        have info16 : ¬ inSpan (w.infoPtr + 16) 8 x := by
          rw [hInvInfos] at hw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl
          · exact info16Of x (buf + 104) xLo (by decide) rfl
          · exact info16Of x (buf + 160) xLo (by decide) rfl
          · exact info16Of x (buf + 216) xLo (by decide) rfl
          · exact info16Of x (buf + 272) xLo (by decide) rfl
        rcases wrtCase hw hW with h | h
        · obtain ⟨a1, a2⟩ := disOf (Or.inl rfl) h
          exact ⟨fun hc => ⟨(a1 hc).1, info16, (a1 hc).2.1, (a1 hc).2.2⟩, a2⟩
        · obtain ⟨a1, a2⟩ := disOf (Or.inr rfl) h
          exact ⟨fun hc => ⟨(a1 hc).1, info16, (a1 hc).2.1, (a1 hc).2.2⟩, a2⟩
      have hProp : proposedMem x = sPrep.mem x :=
        hFr x (fun w hw hW hO h => (hDisj w hw hW).1 hO |>.1 h)
          (fun w hw hW h => (hDisj w hw hW).2 h)
          (fun w hw hW hO => ⟨(hDisj w hw hW).1 hO |>.2.1, (hDisj w hw hW).1 hO |>.2.2.1⟩)
          (fun w hw hW hO _ h => (hDisj w hw hW).1 hO |>.2.2.2 h)
      rw [hMemPost x]
      by_cases hWr : cpiAddrWritable sPrep.mem proposedMem inv x (cpiModeOf sPrep inv) = true
      · rw [ite_eq_left hWr]
        exact hProp.trans (hPrepAbv x xLo)
      · rw [ite_eq_right hWr]
        exact hPrepAbv x xLo
    · apply propOutside x xLo
      rintro ⟨i, hi, _, hf⟩
      have hne : j ≠ i := fun eq => hIn (by
        subst eq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h))
      unfold inSlotFull inSpanNat at hf
      rcases TxCommitFrame.slotDisjoint hne (nd j) (nd i) with hsep | hsep
      all_goals
        rcases hx with hx | hx
        · unfold inSpan at hx
          have ho := ownerPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
          omega
        · unfold inSpanNat at hx
          have h80J := u64_add_toNat_noWrap (a := b.slotPtr j.val) (b := ABI.accDataLenOffset) (by omega)
          omega
  refine ⟨hSpPost.trans (hPrepSp.trans (hBufEq.trans (by rw [hASp]))),
    hHandPost.trans (hPrepHand.trans hHand0.symm), hCallerPost.trans hPrepCaller, propOutside, ownKeep,
    fun hGuard j hj hOwn22 eqPid => ?_, fun hNotSig => ?_⟩
  · have hjInfo := infoOf j
    have hoJ := ownerPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
    have hPrepOwn : accOwner sPrep (b.slotPtr j.val) = splToken2022ProgId :=
      (readPubkey_eq_of_memEqRange (by omega) fun y hy => hPrepAbv y (by
          unfold inSpan at hy
          omega)).trans hOwn22
    have hInv22 :
        memReadU64 sPrep.mem inv.progKeyPtr = CPI.TOKEN_2022_W0 ∧
        memReadU64 sPrep.mem (inv.progKeyPtr + 8) = CPI.TOKEN_2022_W1 ∧
        memReadU64 sPrep.mem (inv.progKeyPtr + 16) = CPI.TOKEN_2022_W2 ∧
        memReadU64 sPrep.mem (inv.progKeyPtr + 24) = CPI.TOKEN_2022_W3 := by
      have hk := hProgKey22
      unfold readPubkey splToken2022ProgId at hk
      simp only [Pubkey.mk.injEq] at hk
      exact hk
    let targetInfo : CpiAccountInfo :=
      if j = src then tcInfo sA (buf + 104) (b.slotPtr src.val) else tcInfo sA (buf + 216) (b.slotPtr dst.val)
    have hTargetMem : targetInfo ∈ inv.infos := by
      rw [hInvInfos]
      rcases hj with hJS | hJD
      · simp [targetInfo, hJS]
      · simp [targetInfo, hJD, hne.symm]
    have hTargetOwnerPtr : targetInfo.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val) := by
      rcases hj with hJS | hJD
      · simp [targetInfo, hJS]
      · simp [targetInfo, hJD, hne.symm]
    have hTargetOwned : memEq32 sPrep.mem targetInfo.ownerPtr inv.progKeyPtr = true := by
      rw [hTargetOwnerPtr]
      exact (memEq32_iff_readPubkey sPrep _ _).mpr (hPrepOwn.trans hProgKey22.symm)
    by_cases hMW : cpiMetaAllowsWrite sPrep.mem inv targetInfo = true
    · have hAll : ∀ y, inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 y →
          sPost.mem y = proposedMem y := fun y hy => by
        rw [hMemPost y]
        have hCW : cpiAccountWritable sPrep.mem proposedMem inv targetInfo y (cpiModeOf sPrep inv) = true := by
          unfold cpiAccountWritable cpiWriteWindowOf CpiWriteWindow.contains
          rw [hMW, hTargetOwned]
          have hSub : decide (y - AccountView.ownerPtr (b.slotPtr j.val) < 32) = true := by
            unfold inSpan at hy
            exact decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by
                rw [u64_sub_toNat_noWrap (by omega)]
                omega))
          simp [hTargetOwnerPtr, hSub, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Bool.true_or, Bool.or_true, Bool.true_and]
        have hAW : cpiAddrWritable sPrep.mem proposedMem inv y (cpiModeOf sPrep inv) = true :=
          List.any_eq_true.mpr ⟨targetInfo, hTargetMem, hCW⟩
        rw [hAW]
        simp only [↓reduceIte]
      have eqProp :
          memReadU64 proposedMem targetInfo.ownerPtr = pid.w0 ∧
          memReadU64 proposedMem (targetInfo.ownerPtr + 8) = pid.w1 ∧
          memReadU64 proposedMem (targetInfo.ownerPtr + 16) = pid.w2 ∧
          memReadU64 proposedMem (targetInfo.ownerPtr + 24) = pid.w3 := by
        have eqR := eqPid
        unfold accOwner readPubkey at eqR
        have rd8 (off : UInt64) (ho : off.toNat + 8 ≤ 32) :
            memReadU64 proposedMem (AccountView.ownerPtr (b.slotPtr j.val) + off) =
            sPost.readU64 (AccountView.ownerPtr (b.slotPtr j.val) + off) := by
          have hm := memReadU64_eq_readU64 { sPost with mem := proposedMem }
            (AccountView.ownerPtr (b.slotPtr j.val) + off)
          change memReadU64 proposedMem (AccountView.ownerPtr (b.slotPtr j.val) + off) =
            SvmState.readU64 { sPost with mem := proposedMem } (AccountView.ownerPtr (b.slotPtr j.val) + off) at hm
          rw [hm]
          have hOffNW := u64_add_toNat_noWrap (a := AccountView.ownerPtr (b.slotPtr j.val)) (b := off) (by omega)
          exact (readU64_eq_of_memEqRange (by omega) fun y hy => by
            unfold inSpan at hy
            exact (hAll y ⟨by omega, by omega⟩).symm)
        have rd0 : memReadU64 proposedMem targetInfo.ownerPtr =
            sPost.readU64 (AccountView.ownerPtr (b.slotPtr j.val)) := by
          rw [hTargetOwnerPtr]
          have hR0 := rd8 0 (by decide)
          rwa [u64_add_0] at hR0
        rw [rd0, hTargetOwnerPtr, rd8 8 (by decide), rd8 16 (by decide), rd8 24 (by decide)]
        exact ⟨congrArg Pubkey.w0 eqR, congrArg Pubkey.w1 eqR, congrArg Pubkey.w2 eqR, congrArg Pubkey.w3 eqR⟩
      have frame := hGuard sPrep.mem proposedMem inv hInv22 hHandCall
      have oldOwner : readPubkey { mem := sPrep.mem } targetInfo.ownerPtr ≠ pid := by
        change readPubkey sPrep targetInfo.ownerPtr ≠ pid
        rw [hTargetOwnerPtr]
        exact fun eq => hNe22 (eq.symm.trans hPrepOwn)
      have newOwner : readPubkey { mem := proposedMem } targetInfo.ownerPtr = pid := by
        unfold readPubkey
        cases pid
        apply (Pubkey.mk.injEq ..).mpr
        simpa only [← memReadU64_eq_readU64] using eqProp
      exact frame.owner_ne hTargetMem (by
        rw [hTargetOwnerPtr]
        omega) oldOwner newOwner
    · have hAll : ∀ y, inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 y →
          sPost.mem y = sPrep.mem y := fun y hy => by
        have hyLo : ACC_MEM_LO.toNat ≤ y.toNat := by
          unfold inSpan at hy
          omega
        have notW (w : CpiAccountInfo) (hw : w ∈ inv.infos) (hW : cpiMetaAllowsWrite sPrep.mem inv w = true) :
            ¬ inSpanNat w.dataPtr (w.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) y ∧
            ¬ inSpan w.lamportsPtr 8 y ∧ ¬ inSpan (w.infoPtr + 16) 8 y ∧
            ¬ inSpan (w.lamportsPtr + 8) 8 y ∧ ¬ inSpan w.ownerPtr 32 y := by
          have hNeW : ∀ {k : Fin 7}, (w.ownerPtr = AccountView.ownerPtr (b.slotPtr k.val) ∧
              w.lamportsPtr = b.slotPtr k.val + ABI.accLamportsOffset ∧
              w.dataPtr = b.dataPtr k.val ∧ w.dataLen.toNat = (b.acct k).data.size) →
              k ≠ j := by
            intro k hEq heq
            subst heq
            rcases hj with hJS | hJD
            · rw [hInvInfos] at hw
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl | rfl | rfl
              · have hSame : tcInfo sA (buf + 104) (b.slotPtr src.val) = targetInfo := by simp [targetInfo, hJS]
                rw [hSame] at hW
                exact hMW hW
              · exfalso
                have hOw := congrArg UInt64.toNat hEq.1
                dsimp only [tcInfo] at hOw
                have hk := infoOf mint
                have hm := ownerPtr_toNat_of_lt (a := b.slotPtr mint.val) (by omega)
                have hoK := ownerPtr_toNat_of_lt (a := b.slotPtr k.val) (by omega)
                rcases TxCommitFrame.slotDisjoint (hJS ▸ hmSrc) (nd mint) (nd k) with hsep | hsep
                all_goals omega
              · exfalso
                have hOw := congrArg UInt64.toNat hEq.1
                dsimp only [tcInfo] at hOw
                have hk := infoOf dst
                have hd := ownerPtr_toNat_of_lt (a := b.slotPtr dst.val) (by omega)
                have hoK := ownerPtr_toNat_of_lt (a := b.slotPtr k.val) (by omega)
                rcases TxCommitFrame.slotDisjoint (hJS ▸ hne.symm) (nd dst) (nd k) with hsep | hsep
                all_goals omega
              · rcases haD with hAS | ⟨haS, haD⟩
                · have hMW' : cpiMetaAllowsWrite sPrep.mem inv (tcInfo sA (buf + 272) (b.slotPtr auth.val)) =
                      cpiMetaAllowsWrite sPrep.mem inv targetInfo := by
                    simp only [targetInfo, cpiMetaAllowsWrite, cpiCallerPrivileges, tcInfo, hJS, hAS, ↓reduceIte]
                  rw [hMW'] at hW
                  exact hMW hW
                · exfalso
                  have hOw := congrArg UInt64.toNat hEq.1
                  dsimp only [tcInfo] at hOw
                  have hk := infoOf auth
                  have ha := ownerPtr_toNat_of_lt (a := b.slotPtr auth.val) (by omega)
                  have hoK := ownerPtr_toNat_of_lt (a := b.slotPtr k.val) (by omega)
                  rcases TxCommitFrame.slotDisjoint (hJS ▸ haS) (nd auth) (nd k) with hsep | hsep
                  all_goals omega
            · rw [hInvInfos] at hw
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl | rfl | rfl
              · exfalso
                have hOw := congrArg UInt64.toNat hEq.1
                dsimp only [tcInfo] at hOw
                have hk := infoOf src
                have hs := ownerPtr_toNat_of_lt (a := b.slotPtr src.val) (by omega)
                have hoK := ownerPtr_toNat_of_lt (a := b.slotPtr k.val) (by omega)
                rcases TxCommitFrame.slotDisjoint (hJD ▸ hne) (nd src) (nd k) with hsep | hsep
                all_goals omega
              · exfalso
                have hOw := congrArg UInt64.toNat hEq.1
                dsimp only [tcInfo] at hOw
                have hk := infoOf mint
                have hm := ownerPtr_toNat_of_lt (a := b.slotPtr mint.val) (by omega)
                have hoK := ownerPtr_toNat_of_lt (a := b.slotPtr k.val) (by omega)
                rcases TxCommitFrame.slotDisjoint (hJD ▸ hmDst) (nd mint) (nd k) with hsep | hsep
                all_goals omega
              · have hSame : tcInfo sA (buf + 216) (b.slotPtr dst.val) = targetInfo := by
                  simp [targetInfo, hJD, hne.symm]
                rw [hSame] at hW
                exact hMW hW
              · exfalso
                rcases haD with hAS | ⟨haS, haD⟩
                · have hOw := congrArg UInt64.toNat hEq.1
                  dsimp only [tcInfo] at hOw
                  have hk := infoOf auth
                  have ha := ownerPtr_toNat_of_lt (a := b.slotPtr auth.val) (by omega)
                  have hoK := ownerPtr_toNat_of_lt (a := b.slotPtr k.val) (by omega)
                  rcases TxCommitFrame.slotDisjoint (hJD ▸ hAS ▸ hne) (nd auth) (nd k) with hsep | hsep
                  all_goals omega
                · have hOw := congrArg UInt64.toNat hEq.1
                  dsimp only [tcInfo] at hOw
                  have hk := infoOf auth
                  have ha := ownerPtr_toNat_of_lt (a := b.slotPtr auth.val) (by omega)
                  have hoK := ownerPtr_toNat_of_lt (a := b.slotPtr k.val) (by omega)
                  rcases TxCommitFrame.slotDisjoint (hJD ▸ haD) (nd auth) (nd k) with hsep | hsep
                  all_goals omega
          have info16 : ¬ inSpan (w.infoPtr + 16) 8 y := by
            rw [hInvInfos] at hw
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl | rfl | rfl
            · exact info16Of y (buf + 104) hyLo (by decide) rfl
            · exact info16Of y (buf + 160) hyLo (by decide) rfl
            · exact info16Of y (buf + 216) hyLo (by decide) rfl
            · exact info16Of y (buf + 272) hyLo (by decide) rfl
          have disOf {k : Fin 7} (hk : k ≠ j)
              (hEq : w.ownerPtr = AccountView.ownerPtr (b.slotPtr k.val) ∧
                     w.lamportsPtr = b.slotPtr k.val + ABI.accLamportsOffset ∧
                     w.dataPtr = b.dataPtr k.val ∧ w.dataLen.toNat = (b.acct k).data.size) :
              ¬ inSpanNat w.dataPtr (w.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) y ∧
              ¬ inSpan w.lamportsPtr 8 y ∧ ¬ inSpan (w.lamportsPtr + 8) 8 y ∧ ¬ inSpan w.ownerPtr 32 y := by
            have hkInfo := infoOf k
            have hdK := dataPtr_toNat_of_lt (a := b.slotPtr k.val) (by omega)
            change (b.dataPtr k.val).toNat = (b.slotPtr k.val).toNat + 88 at hdK
            have hoK := ownerPtr_toNat_of_lt (a := b.slotPtr k.val) (by omega)
            have nFullK : ¬ inSlotFull (b.slotPtr k.val) (b.acct k).data.size y := fun hK => by
              unfold inSpan at hy
              unfold inSlotFull inSpanNat at hK
              rcases TxCommitFrame.slotDisjoint hk (nd k) (nd j) with hsep | hsep
              all_goals omega
            refine ⟨fun h => nFullK ?_, fun h => nFullK ?_, fun h => nFullK ?_, fun h => nFullK ?_⟩
            · unfold inSpanNat at h
              unfold inSlotFull inSpanNat
              rw [hEq.2.2.1, hEq.2.2.2, hdK] at h
              omega
            · unfold inSpan at h
              unfold inSlotFull inSpanNat
              rw [hEq.2.1, u64_add_toNat_noWrap (by omega)] at h
              omega
            · unfold inSpan at h
              unfold inSlotFull inSpanNat
              rw [hEq.2.1] at h
              have h72K := u64_add_toNat_noWrap (a := b.slotPtr k.val) (b := ABI.accLamportsOffset) (by omega)
              have h80K := u64_add_toNat_noWrap (a := b.slotPtr k.val + ABI.accLamportsOffset) (b := 8) (by omega)
              omega
            · unfold inSpan at h
              unfold inSlotFull inSpanNat
              rw [hEq.1, hoK] at h
              omega
          rcases wrtCase hw hW with h | h
          · obtain ⟨a1, a2, a3, a4⟩ := disOf (hNeW h) h
            exact ⟨a1, a2, info16, a3, a4⟩
          · obtain ⟨a1, a2, a3, a4⟩ := disOf (hNeW h) h
            exact ⟨a1, a2, info16, a3, a4⟩
        have hProp : proposedMem y = sPrep.mem y :=
          hFr y (fun w hw hW _ h => (notW w hw hW).1 h) (fun w hw hW h => (notW w hw hW).2.1 h)
            (fun w hw hW _ => ⟨(notW w hw hW).2.2.1, (notW w hw hW).2.2.2.1⟩)
            (fun w hw hW _ _ h => (notW w hw hW).2.2.2.2 h)
        rw [hMemPost y]
        by_cases hWr : cpiAddrWritable sPrep.mem proposedMem inv y (cpiModeOf sPrep inv) = true
        · rw [ite_eq_left hWr]
          exact hProp
        · rw [ite_eq_right hWr]
      have eqPost : accOwner sPost (b.slotPtr j.val) = accOwner sPrep (b.slotPtr j.val) :=
        readPubkey_eq_of_memEqRange (by omega) hAll
      exact hNe22 (eqPid.symm.trans (eqPost.trans hPrepOwn))
  · have hm4 : (inv.metasLen == 0) = false := by
      rw [hInvMetasLen]
      rfl
    have hmHi : (inv.metasLen > 255 || (inv.metasLen != 0 && inv.metasPtr == 0)) = false := by
      rw [hInvMetasLen, hInvMetasPtr]
      have hBNe : buf + 40 ≠ 0 := fun h => by
        have := congrArg UInt64.toNat h
        rw [hP 40 (by decide)] at this
        change buf.toNat + 40 = 0 at this
        omega
      simp [beq_false_of_ne hBNe]
    have hSeedsBad : (inv.seedsLen > MAX_CPI_SIGNERS || (inv.seedsLen != 0 && inv.seedsPtr == 0)) = false := by
      by_cases hq : (inv.seedsLen > MAX_CPI_SIGNERS || (inv.seedsLen != 0 && inv.seedsPtr == 0)) = true
      · unfold cpiPrivilegesValid at hPrivOk
        rw [hq] at hPrivOk
        simp at hPrivOk
      · exact Bool.eq_false_iff.mpr hq
    have hAllOk : (decodeCpiMetas sPrep.mem inv.metasPtr inv.metasLen.toNat).all (fun m =>
        match inv.infos.find? (fun info => memEq32 sPrep.mem info.keyPtr m.pubkeyPtr) with
        | none => false
        | some info =>
          let (origSigner, origWritable) := cpiCallerPrivileges inv.callerSlotPrivileges sPrep.mem info
          (!m.isWritable || origWritable) &&
          (!m.isSigner || origSigner ||
            cpiSignedBySeeds sPrep.mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen)) = true := by
      unfold cpiPrivilegesValid at hPrivOk
      rw [hSeedsBad, hmHi, hm4] at hPrivOk
      simp only [Bool.false_eq_true, ↓reduceIte] at hPrivOk
      exact hPrivOk
    rw [hMetas] at hAllOk
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hAllOk
    have hP3 := hAllOk.2.2.2
    cases hFind : inv.infos.find? (fun info =>
        memEq32 sPrep.mem info.keyPtr (AccountView.keyPtr (b.slotPtr auth.val))) with
    | none =>
      rw [hFind] at hP3
      cases hP3
    | some info =>
      rw [hFind] at hP3
      have hMemInfo := List.mem_of_find?_eq_some hFind
      have hKeyMatch := List.find?_some hFind
      have keyOf' (i : Fin 7) : readPubkey sPrep (AccountView.keyPtr (b.slotPtr i.val)) = b.key i := by
        have hi := infoOf i
        have hkp := keyPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
        exact (readPubkey_eq_of_memEqRange (by omega) fun x hx =>
          hPrepAbv x (by
              unfold inSpan at hx
              omega)).trans (hdr i).1
      have kInfoEq {k : Fin 7} (hKP : info.keyPtr = AccountView.keyPtr (b.slotPtr k.val)) : k = auth :=
        Classical.byContradiction fun hneK => by
          have eq := (memEq32_iff_readPubkey sPrep _ _).mp (hKP ▸ hKeyMatch)
          rw [keyOf' k, keyOf' auth] at eq
          exact b.key_ne hneK (nd k) (nd auth) eq
      have hInfoAt : info.keyPtr = AccountView.keyPtr (b.slotPtr auth.val) ∧
          info.lamportsPtr = b.slotPtr auth.val + ABI.accLamportsOffset := by
        rw [hInvInfos] at hMemInfo
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMemInfo
        rcases hMemInfo with rfl | rfl | rfl | rfl
        · have hk := kInfoEq (k := src) rfl
          rw [hk]
          exact ⟨rfl, rfl⟩
        · have hk := kInfoEq (k := mint) rfl
          rw [hk]
          exact ⟨rfl, rfl⟩
        · have hk := kInfoEq (k := dst) rfl
          rw [hk]
          exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
      have hNotSigPrep : (cpiCallerPrivileges inv.callerSlotPrivileges sPrep.mem info).1 = false := by
        change (cpiCallerPrivileges sPrep.callerSlotPrivileges sPrep.mem info).1 = false
        rw [hPrepPriv]
        have hAuthInfo := infoOf auth
        have hoS : (b.slotPtr auth.val + ABI.accIsSignerOffset).toNat = (b.slotPtr auth.val).toNat + 1 := by
          have : ABI.accIsSignerOffset.toNat = 1 := rfl
          exact u64_add_toNat_noWrap (by omega)
        have h72 : (b.slotPtr auth.val + ABI.accLamportsOffset).toNat = (b.slotPtr auth.val).toNat + 72 :=
          u64_add_toNat_noWrap (by omega)
        have h71 : b.slotPtr auth.val + ABI.accLamportsOffset - 71 = b.slotPtr auth.val + ABI.accIsSignerOffset := by
          apply UInt64.toNat_inj.mp
          have : (71 : UInt64).toNat = 71 := rfl
          rw [u64_sub_toNat_noWrap (by omega), h72, hoS]
          omega
        have hSgB : sPrep.mem (b.slotPtr auth.val + ABI.accIsSignerOffset) =
            s0.mem (b.slotPtr auth.val + ABI.accIsSignerOffset) := hPrepAbv _ (by omega)
        have hEqPriv : (cpiCallerPrivileges s0.callerSlotPrivileges sPrep.mem info).1 =
            accCallerSigner s0 (b.slotPtr auth.val) := by
          unfold cpiCallerPrivileges accCallerSigner
          rw [hInfoAt.1, hInfoAt.2, h71, hSgB]
          cases s0.callerSlotPrivileges (b.slotPtr auth.val + ABI.accLamportsOffset)
          · cases s0.callerSlotPrivileges (AccountView.keyPtr (b.slotPtr auth.val))
            · rfl
            · rfl
          · rfl
        exact hEqPriv.trans hNotSig
      simp only [Bool.not_true, Bool.false_or, hNotSigPrep, Bool.and_eq_true] at hP3
      have hSigned : cpiSignedBySeeds sPrep.mem s0.callerProgramId
          (AccountView.keyPtr (b.slotPtr auth.val)) signersPtr inv.seedsLen = true := by
        simpa only [inv, decodeCpiInvocation, hInfoAt.1, hPrepCaller] using hP3.2
      have hNz : signersPtr ≠ 0 := by
        intro hz
        have hSl0 : inv.seedsLen = 0 := by
          change (if signersPtr == 0 then (0 : UInt64) else 1) = 0
          rw [hz]
          rfl
        rw [hSl0] at hSigned
        unfold cpiSignedBySeeds at hSigned
        simp at hSigned
      have hSl1 : inv.seedsLen = 1 := by
        change (if signersPtr == 0 then (0 : UInt64) else 1) = 1
        rw [beq_false_of_ne hNz]
        rfl
      rw [hSl1] at hSigned
      refine ⟨hNz, sPrep, hPrepAbv, fun x hx => ?_, hSigned⟩
      have hBuf344 : buf.toNat + 344 = a.toNat := by
        have h344 : (344 : UInt64).toNat = 344 := rfl
        rw [← h344, hBufHi, hASp]
      exact hPrepOut x (fun hin => by
          unfold inSpanNat at hin
          omega)
theorem tokenTransferChecked_tok22_frame
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7} (hne : src ≠ dst) (hmSrc : mint ≠ src) (hmDst : mint ≠ dst)
    (haD : auth = src ∨ (auth ≠ src ∧ auth ≠ dst))
    (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {amount : UInt64} {dec : UInt8} {s0 t : SvmState} {dirty : List (Fin 7)}
    (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b dirty))
    (hHand : s0.cpiHandler = hCpi) (_hCaller : s0.callerProgramId = pubkeyToBytes pid)
    (hSpLo : 376 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTok22 : accKey s0 (b.slotPtr 6) = splToken2022ProgId)
    (run : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec s0 = .ok () t) :
    t.stackSp = s0.stackSp - 376 ∧ t.cpiHandler = s0.cpiHandler ∧ t.callerProgramId = s0.callerProgramId ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [src.val, dst.val] x → t.mem x = s0.mem x) ∧
    (∀ j : Fin 7, accOwner s0 (b.slotPtr j.val) ≠ splToken2022ProgId →
      ∀ x : UInt64,
        (inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
          inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) →
        t.mem x = s0.mem x) ∧
    (Token2022RuntimeGuard pid hCpi →
      ∀ j : Fin 7, j = src ∨ j = dst → accOwner s0 (b.slotPtr j.val) = splToken2022ProgId →
        accOwner t (b.slotPtr j.val) ≠ pid) := by
  have hDef : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec s0 =
      (do
        let accs4 ← stackAlloc 32
        storeU64 accs4 0 (b.slotPtr src.val)
        storeU64 accs4 8 (b.slotPtr mint.val)
        storeU64 accs4 16 (b.slotPtr dst.val)
        storeU64 accs4 24 (b.slotPtr auth.val)
        mirrorExecTransferChecked (b.slotPtr 6) accs4 amount dec 0) s0 := rfl
  rw [hDef] at run
  obtain ⟨a, s1, hAlloc, run⟩ := (bind_ok_iff ..).mp run
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  obtain ⟨hA4, hA4Hi, hs1⟩ := stackAlloc_ok (n := 32) (by decide) (by omega) hAlloc
  obtain ⟨_, s2, hW0, run⟩ := (bind_ok_iff ..).mp run
  have hs2 := storeU64_ok_elim hW0
  obtain ⟨_, s3, hW1, run⟩ := (bind_ok_iff ..).mp run
  have hs3 := storeU64_ok_elim hW1
  obtain ⟨_, s4, hW2, run⟩ := (bind_ok_iff ..).mp run
  have hs4 := storeU64_ok_elim hW2
  obtain ⟨_, sA, hW3, hExec⟩ := (bind_ok_iff ..).mp run
  have hsA := storeU64_ok_elim hW3
  have hsAEq : sA = writePubkey s1 a
      ⟨b.slotPtr src.val, b.slotPtr mint.val, b.slotPtr dst.val, b.slotPtr auth.val⟩ := by
    rw [hsA, hs4, hs3, hs2, u64_add_0]
    rfl
  have hS4 := store4_u64_spec (a := a) (v0 := b.slotPtr src.val) (v1 := b.slotPtr mint.val)
    (v2 := b.slotPtr dst.val) (v3 := b.slotPtr auth.val) (s := s1) (by omega)
  have hAbvA : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x := fun x hx => by
    rw [hsAEq, stack_preserves_above_accLo (by omega) hS4.2.2.2.2 x hx, hs1]
  have hAEqState : sA.cpiHandler = s0.cpiHandler ∧ sA.callerProgramId = s0.callerProgramId ∧
      sA.callerSlotPrivileges = s0.callerSlotPrivileges ∧ sA.stackSp = a := by
    rw [hsAEq, hs1]
    exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hSp, hH, hC, hFr, hKeep, hGuard, _⟩ := mirrorExecTransferChecked_ext_frame b nd hne hmSrc hmDst haD
    hPol hNe22 pre hHand hAEqState.1 hAEqState.2.1 hAEqState.2.2.1 hAEqState.2.2.2 (by omega) (by omega)
    hAbvA (hsAEq.symm ▸ hS4.1) (hsAEq.symm ▸ hS4.2.1) (hsAEq.symm ▸ hS4.2.2.1) (hsAEq.symm ▸ hS4.2.2.2.1)
    hTok22 hExec
  have hSpEq : a - 344 = s0.stackSp - 376 := by
    apply UInt64.toNat_inj.mp
    have : (344 : UInt64).toNat = 344 := rfl
    have : (376 : UInt64).toNat = 376 := rfl
    rw [u64_sub_toNat_noWrap (by omega), u64_sub_toNat_noWrap (by omega)]
    omega
  exact ⟨hSp.trans hSpEq, hH, hC, hFr, hKeep, hGuard⟩
theorem tcs_def (tokProg source mint dest pdaAuthority : AccountView) (amount : UInt64)
    (decimals : UInt8) (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) :
    CPI.tokenTransferCheckedSigned tokProg source mint dest pdaAuthority amount decimals tagU32 keySeedPtr bump =
      (do
        let sbuf ← stackAlloc 104
        storeU64 sbuf 0 source
        storeU64 sbuf 8 mint
        storeU64 sbuf 16 dest
        storeU64 sbuf 24 pdaAuthority
        storeU32 (sbuf + 32) 0 tagU32
        storeU8 (sbuf + 32) 4 bump
        storeU64 (sbuf + 40) 0 (sbuf + 32)
        storeU64 (sbuf + 40) 8 4
        storeU64 (sbuf + 40) 16 keySeedPtr
        storeU64 (sbuf + 40) 24 32
        storeU64 (sbuf + 40) 32 (sbuf + 32 + 4)
        storeU64 (sbuf + 40) 40 1
        storeU64 (sbuf + 88) 0 (sbuf + 40)
        storeU64 (sbuf + 88) 8 3
        mirrorExecTransferChecked tokProg sbuf amount decimals (sbuf + 88)) := rfl
theorem tokenTransferCheckedSigned_tok22_frame
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7} (hne : src ≠ dst) (hmSrc : mint ≠ src) (hmDst : mint ≠ dst)
    (haD : auth = src ∨ (auth ≠ src ∧ auth ≠ dst))
    (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {amount : UInt64} {dec : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    {s0 t : SvmState} {dirty : List (Fin 7)} (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b dirty))
    (hHand : s0.cpiHandler = hCpi) (hCaller : s0.callerProgramId = pubkeyToBytes pid)
    (hPriv : s0.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hTok22 : accKey s0 (b.slotPtr 6) = splToken2022ProgId)
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec tagU32 keySeedPtr bump s0 = .ok () t) :
    t.stackSp = s0.stackSp - 448 ∧ t.cpiHandler = s0.cpiHandler ∧ t.callerProgramId = s0.callerProgramId ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [src.val, dst.val] x → t.mem x = s0.mem x) ∧
    (∀ j : Fin 7, accOwner s0 (b.slotPtr j.val) ≠ splToken2022ProgId →
      ∀ x : UInt64,
        (inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
          inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) →
        t.mem x = s0.mem x) ∧
    (Token2022RuntimeGuard pid hCpi →
      ∀ j : Fin 7, j = src ∨ j = dst → accOwner s0 (b.slotPtr j.val) = splToken2022ProgId →
        accOwner t (b.slotPtr j.val) ≠ pid) ∧
    (b.key auth ∉ signers →
      pdaDerive (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump)
        (pubkeyToBytes pid) = pubkeyToBytes (b.key auth)) := by
  rw [tcs_def] at run
  obtain ⟨a, s1, hAlloc, run⟩ := (bind_ok_iff ..).mp run
  have h104 : (104 : UInt64).toNat = 104 := rfl
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  obtain ⟨hA, hAHi, hs1⟩ := stackAlloc_ok (n := 104) (by decide) (by omega) hAlloc
  obtain ⟨_, s2, hW0, run⟩ := (bind_ok_iff ..).mp run
  have hs2 := storeU64_ok_elim hW0
  obtain ⟨_, s3, hW1, run⟩ := (bind_ok_iff ..).mp run
  have hs3 := storeU64_ok_elim hW1
  obtain ⟨_, s4, hW2, run⟩ := (bind_ok_iff ..).mp run
  have hs4 := storeU64_ok_elim hW2
  obtain ⟨_, sA0, hW3, run⟩ := (bind_ok_iff ..).mp run
  have hsA0 := storeU64_ok_elim hW3
  have ha32 := ptr_add (b := a) 32 32 (by omega)
  rw [show a + 40 = a + 32 + 8 from (by
        rw [u64_add_assoc]
        rfl),
    show a + 88 = a + 32 + 56 from (by
        rw [u64_add_assoc]
        rfl)] at run
  obtain ⟨sA, hASp, hAH, hAC, _, _, hAPriv, hPdaBuf, hPdaOut, hExec⟩ := pda3_stores_bind_ok (by omega) run
  have hsA0Eq : sA0 = writePubkey s1 a
      ⟨b.slotPtr src.val, b.slotPtr mint.val, b.slotPtr dst.val, b.slotPtr auth.val⟩ := by
    rw [hsA0, hs4, hs3, hs2, u64_add_0]
    rfl
  have hS4 := store4_u64_spec (a := a) (v0 := b.slotPtr src.val) (v1 := b.slotPtr mint.val)
    (v2 := b.slotPtr dst.val) (v3 := b.slotPtr auth.val) (s := s1) (by omega)
  have hAOut : ∀ x, ¬ inSpanNat a 104 x → sA.mem x = s0.mem x := fun x hx => by
    rw [hPdaOut x (fun hin => hx ⟨by
          unfold inSpanNat at hin
          omega, by
          unfold inSpanNat at hin
          omega⟩),
      hsA0Eq, hS4.2.2.2.2 x (fun hin => hx ⟨hin.1, by
          unfold inSpanNat at hin
          omega⟩), hs1]
  have hAbvA := stack_preserves_above_accLo (by omega) hAOut
  have hEq0 : ∀ p, p.toNat + 8 ≤ a.toNat + 32 → sA.readU64 p = sA0.readU64 p := fun p hp =>
    readU64_eq_of_memEqRange (by omega) fun x hx =>
      hPdaOut x (fun hin => by
          unfold inSpan at hx
          unfold inSpanNat at hin
          have : (8 : UInt64).toNat = 8 := rfl
          omega)
  have hAEqState : sA.cpiHandler = s0.cpiHandler ∧ sA.callerProgramId = s0.callerProgramId ∧
      sA.callerSlotPrivileges = s0.callerSlotPrivileges ∧ sA.stackSp = a := by
    rw [hAH, hAC, hAPriv, hASp, hsA0Eq, hs1]
    exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hSp, hH, hC, hFr, hKeep, hGuard, hSignedPda⟩ := mirrorExecTransferChecked_ext_frame b nd hne hmSrc hmDst haD
    hPol hNe22 pre hHand hAEqState.1 hAEqState.2.1 hAEqState.2.2.1 hAEqState.2.2.2 (by omega) (by omega)
    hAbvA (by
        rw [hEq0 a (by omega), hsA0Eq]
        exact hS4.1)
    (by
        rw [hEq0 _ (by
          rw [ptr_add 8 8 (by omega)]
          omega), hsA0Eq]
        exact hS4.2.1)
    (by
        rw [hEq0 _ (by
          rw [ptr_add 16 16 (by omega)]
          omega), hsA0Eq]
        exact hS4.2.2.1)
    (by
        rw [hEq0 _ (by
          rw [ptr_add 24 24 (by omega)]
          omega), hsA0Eq]
        exact hS4.2.2.2.1)
    hTok22 hExec
  have hSpEq : a - 344 = s0.stackSp - 448 := by
    apply UInt64.toNat_inj.mp
    have : (344 : UInt64).toNat = 344 := rfl
    have : (448 : UInt64).toNat = 448 := rfl
    rw [u64_sub_toNat_noWrap (by omega), u64_sub_toNat_noWrap (by omega)]
    omega
  refine ⟨hSp.trans hSpEq, hH, hC, hFr, hKeep, hGuard, fun hNotMem => ?_⟩
  have hNotSig : accCallerSigner s0 (b.slotPtr auth.val) = false :=
    (Bool.not_eq_true _).mp (mt (callerFlags b nd auth hPriv).1.mp hNotMem)
  obtain ⟨_, sPrep, hPrepAbv, hPrepA, hSeeds⟩ := hSignedPda hNotSig
  have hBufPrep : Pda3BufAt sPrep (a + 32) tagU32 keySeedPtr bump :=
    pda3Buf_transfer (by omega) (fun x hx => hPrepA x (by
        unfold inSpanNat at hx
        omega)) hPdaBuf
  have hAuthInfo := b.slot_info (nd auth)
  have hKeyPtr := keyPtr_toNat_of_lt (a := b.slotPtr auth.val) (by omega)
  have hDerive := (pda3_derive_from_buf (s := sPrep) (s0 := s0) (by omega) (by omega) hSeedLo hSeedNW
    (by omega) (by omega) hPrepAbv hBufPrep (hCaller ▸ hSeeds)).1
  have hHdr := b.slot_hdr_info_of_unchanged (nd auth) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd auth))
  have hAuthKey : readPubkey s0 (AccountView.keyPtr (b.slotPtr auth.val)) = b.key auth := hHdr.1
  rw [hAuthKey] at hDerive
  exact hDerive
theorem finalizeTok22 {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 codec.size)
    {src dst mint : Fin 7} {amount : UInt64} {du : Dex → Dex} {au : α → α} {post : SvmState}
    (htok22 : b.key 6 = splToken2022ProgId) (hNe22 : pid ≠ splToken2022ProgId)
    (hsrcN : src.val ∉ [0, 1]) (hdstN : dst.val ∉ [0, 1])
    (frSlots : FrameSlots b src dst b.sPre post)
    (hKeep : ∀ i : Fin 7, i = src ∨ i = dst → (b.acct i).owner ≠ splToken2022ProgId →
      ∀ x : Ptr,
        (inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 32 x ∨
          inSpanNat (b.slotPtr i.val + ABI.accDataLenOffset) (8 + (b.acct i).data.size) x) →
        post.mem x = b.sPre.mem x)
    (hGuard : Token2022RuntimeGuard pid hCpi →
      ∀ i : Fin 7, i = src ∨ i = dst → (b.acct i).owner = splToken2022ProgId → accOwner post (b.slotPtr i.val) ≠ pid)
    (hd : Dex.read post (b.dataPtr 0) = du (Dex.read b.sPre (b.dataPtr 0)))
    (ha : codec.read post (b.dataPtr 1) = au (codec.read b.sPre (b.dataPtr 1)))
    (preserve : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (du (Dex.read b.sPre (b.dataPtr 0)))) :
    VaultResult codec b src dst mint amount du au hCpi post := by
  have hc : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (Dex.read post (b.dataPtr 0)) := hd ▸ preserve
  have dp : Dex.readBytes (b.acct 0).data = Dex.read b.sPre (b.dataPtr 0) := Dex.readBytes_eq_read_pre b (nd 0) d.fits
  have different {i j : Fin 7} (hi : i.val ∈ [0, 1]) (hj : j.val ∉ [0, 1]) : i ≠ j := fun h => hj (h ▸ hi)
  have rbD := core_readback_slots b nd frSlots (different (i := 0) (by decide) hsrcN)
    (different (i := 0) (by decide) hdstN) d.writable
  have rbA := core_readback_slots b nd frSlots (different (i := 1) (by decide) hsrcN)
    (different (i := 1) (by decide) hdstN) a.writable
  let d' := (commitTx c metas signers post).acctOrEmpty (b.key 0)
  let a' := (commitTx c metas signers post).acctOrEmpty (b.key 1)
  have hdr : Dex.readBytes d'.data = Dex.read post (b.dataPtr 0) := rbD.readStruct (svm_codec Dex) d.fits
  have dexRead := hdr.trans (hd.trans (congrArg du dp.symm))
  have stRead := (rbA.readStruct codec a.fits).trans (ha.trans (congrArg au (a.readPre codec (nd 1)).symm))
  have conRead (hOld : Conserves (Dex.readBytes (b.acct 0).data)) : Conserves (Dex.readBytes d'.data) :=
    hdr ▸ hc (dp ▸ hOld)
  have other k (h0 : k ≠ b.key 0) (h1 : k ≠ b.key 1) (hs : k ≠ b.key src) (ht : k ≠ b.key dst) :=
    other_slots b frSlots h0 h1 hs ht
  have untouched := fun k a h0 h1 hs ht => (other k h0 h1 hs ht).1 a
  refine ⟨⟨Or.inr htok22, frSlots, ⟨d', rbD.lookup, rbD.owner_eq, rbD.data_size_eq, dexRead⟩,
    fun h => ⟨d', rbD.lookup, rbD.owner_eq, rbD.data_size_eq, conRead h⟩,
    ⟨a', rbA.lookup, rbA.owner_eq, rbA.data_size_eq, stRead⟩,
    fun hSpl => absurd (hSpl.symm.trans htok22) (by decide), ?_, ?_,
    fun k old h0 h1 hs hd hk => ⟨old, untouched k old h0 h1 hs hd hk, rfl, rfl⟩,
    fun k h0 h1 hs ht => (other k h0 h1 hs ht).2⟩, fun hSpl => absurd (hSpl.symm.trans htok22) (by decide)⟩
  · intro _ i hi hNot22
    have hAg := hKeep i hi hNot22
    have hInfo := b.slot_info (nd i)
    have hDlen : post.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = UInt64.ofNat (b.acct i).data.size := by
      have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
      have h80 : (b.slotPtr i.val + ABI.accDataLenOffset).toNat = (b.slotPtr i.val).toNat + 80 :=
        u64_add_toNat_noWrap (by omega)
      exact (readU64_eq_of_memEqRange (by omega) fun x hx => hAg x (Or.inr (by
        unfold inSpan at hx
        unfold inSpanNat
        have : (8 : UInt64).toNat = 8 := rfl
        exact ⟨hx.1, by omega⟩))).trans
        hInfo.2.2.2.2.2.2.1
    have hOwn : accOwner post (b.slotPtr i.val) = (b.acct i).owner := by
      have ho := ownerPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
      exact (readPubkey_eq_of_memEqRange (by omega) fun x hx => hAg x (Or.inl hx)).trans hInfo.2.2.2.2.1
    have hDataAg : ∀ x, inSpanNat (b.dataPtr i.val) (b.acct i).data.size x →
        post.mem x = b.sPre.mem x := fun x hx => by
      have hd : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 :=
        dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
      have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
      have h80 : (b.slotPtr i.val + ABI.accDataLenOffset).toNat = (b.slotPtr i.val).toNat + 80 :=
        u64_add_toNat_noWrap (by omega)
      unfold inSpanNat at hx
      exact hAg x (Or.inr ⟨by omega, by omega⟩)
    refine ⟨fun a ha => ?_, fun hNone a' ha' => ?_⟩
    · have hW : metaIsWritable metas (b.key i) = true ∨ metaIsWritable metas (b.key i) = false := by
        cases metaIsWritable metas (b.key i)
        · exact Or.inr rfl
        · exact Or.inl rfl
      rcases hW with hw | hro
      · have rd := TxCommitFrame.readback_of_fields ⟨nd i, hw⟩ hOwn
          ((congrArg UInt64.toNat hDlen).trans (by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]))
        have hEqA : b.acct i = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
        have hDataEq : ((commitTx c metas signers post).acctOrEmpty (b.key i)).data = a.data := by
          rw [← hEqA, rd.data_eq]
          refine byteArray_ext_of_read_eq (readByteArray_size _ _ _) fun j hj => ?_
          have hj' : j < (b.acct i).data.size := by
            rw [readByteArray_size] at hj
            exact hj
          rw [byteArrayRead_readByteArray post _ _ j hj']
          have hPreJ := (ConstructiveChainAuto.slotFacts b i.isLt (nd i)).data j hj'
          have hdp := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
          change (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 at hdp
          have hNW := u64_add_ofNat_toNat_noWrap (a := b.dataPtr i.val) (k := j) (by omega)
          have hMem := hDataAg (b.dataPtr i.val + UInt64.ofNat j) ⟨by
            rw [hNW]
            omega, by
            rw [hNW]
            omega⟩
          exact hMem.trans hPreJ
        exact ⟨_, rd.lookup, rd.owner_eq.trans (congrArg ChainAcct.owner hEqA), hDataEq⟩
      · exact ⟨a, (commitTx_readOnly_eq c metas signers post hro).trans ha, rfl, rfl⟩
    · have hw : metaIsWritable metas (b.key i) = true :=
        Classical.byContradiction fun hro => by
          have hro' : metaIsWritable metas (b.key i) = false := Bool.eq_false_iff.mpr hro
          rw [commitTx_readOnly_eq c metas signers post hro', hNone] at ha'
          cases ha'
      have hSz0 : (b.acct i).data.size = 0 := by simp [TxSlotBundle.acct, Chain.acctOrEmpty, hNone]
      have hOwn0 : (b.acct i).owner = Pubkey.zero := by simp [TxSlotBundle.acct, Chain.acctOrEmpty, hNone]
      have rd := TxCommitFrame.readback_of_fields ⟨nd i, hw⟩ hOwn
        ((congrArg UInt64.toNat hDlen).trans (hSz0 ▸ rfl))
      cases ha'.symm.trans rd.lookup
      exact ⟨rd.owner_eq.trans hOwn0, rd.data_size_eq.trans hSz0⟩
  · intro _ hGuard' i hi hOwn22 a' ha'
    have hw : metaIsWritable metas (b.key i) = true ∨ metaIsWritable metas (b.key i) = false := by
      cases metaIsWritable metas (b.key i)
      · exact Or.inr rfl
      · exact Or.inl rfl
    rcases hw with hw | hro
    · have hPostOwn := hGuard hGuard' i hi hOwn22
      have hEq : a' = readChainAcctFromSlot post (b.key i) (b.slotPtr i.val) (b.acct i).executable :=
        Option.some.inj (ha'.symm.trans (commitTx_writable_at_slot c metas signers post hw
          (Nat.lt_of_lt_of_le i.isLt b.hLen) rfl (b.hNonDup i (nd i))))
      rw [hEq, readChainAcctFromSlot_owner]
      exact hPostOwn
    · rw [commitTx_readOnly_eq c metas signers post hro] at ha'
      cases hC : c.accts (b.key i) with
      | none =>
        rw [hC] at ha'
        cases ha'
      | some ac =>
        rw [hC] at ha'
        obtain rfl := Option.some.inj ha'
        have hEqA : b.acct i = ac := AgaveAuto.acctOrEmpty_eq_of_lookup hC
        have : ac.owner = splToken2022ProgId := hEqA ▸ hOwn22
        intro eqPid
        exact absurd (this.symm.trans eqPid) (fun hEq => hNe22 hEq.symm)
theorem dirty01_preserves_tokSlot (b : Slots c metas signers ix pid) (nd : ∀ k, b.nonDup k = true)
    {i : Fin 7} (hiN : i.val ∉ [0, 1]) {s t : SvmState} {dirty : List (Fin 7)}
    (tail : MemStackOr s t (TxCommitFrame.dirtyData b dirty)) (sub : ∀ n ∈ dirty, n ∈ [0, 1]) :
    ∀ x : Ptr,
      (inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 32 x ∨
        inSpanNat (b.slotPtr i.val + ABI.accDataLenOffset) (8 + (b.acct i).data.size) x) →
      t.mem x = s.mem x := by
  intro x hx
  have hiInfo := b.slot_info (nd i)
  have hoOff : ABI.accOwnerOffset.toNat = 40 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
  have ho := ownerPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have h80 := u64_add_toNat_noWrap (a := b.slotPtr i.val) (b := ABI.accDataLenOffset) (by omega)
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hMaxPad : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have hInI : inSlotFull (b.slotPtr i.val) (b.acct i).data.size x := by
    unfold inSlotFull inSpanNat
    rcases hx with hx | hx
    · unfold inSpan at hx
      omega
    · unfold inSpanNat at hx
      omega
  have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by
    unfold inSlotFull inSpanNat at hInI
    exact Nat.le_trans hiInfo.1 hInI.1
  have hStackLt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  refine tail x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans hStackLt hLo), ?_⟩)
  rintro ⟨j, hj, ndj, hd⟩
  obtain ⟨j', hj', hEq⟩ := List.mem_map.mp hj
  have hjEq : j = j' := Fin.ext hEq.symm
  have hj01 := hjEq ▸ sub j' hj'
  have hne : j ≠ i := fun eq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj01
    rcases hj01 with rfl | rfl
    all_goals exact hiN (by simp [← eq])
  have hdBase := dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by
    have := (b.slot_info ndj).2.1
    omega)
  change (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 at hdBase
  rcases TxCommitFrame.slotDisjoint hne ndj (nd i) with hsep | hsep
  all_goals
    unfold inSpanNat at hd
    unfold inSlotFull inSpanNat at hInI
    omega
theorem accOwner_eq_of_dirty01 (b : Slots c metas signers ix pid) (nd : ∀ k, b.nonDup k = true)
    {i : Fin 7} (hiN : i.val ∉ [0, 1]) {s : SvmState} {dirty : List (Fin 7)}
    (pre : MemStackOr b.sPre s (TxCommitFrame.dirtyData b dirty)) (sub : ∀ n ∈ dirty, n ∈ [0, 1]) :
    accOwner s (b.slotPtr i.val) = (b.acct i).owner := by
  have hiInfo := b.slot_info (nd i)
  have ho := ownerPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  exact (readPubkey_eq_of_memEqRange (by omega) fun x hx =>
    dirty01_preserves_tokSlot b nd hiN pre sub x (Or.inl hx)).trans hiInfo.2.2.2.2.1
theorem deposit_slots_frame (b : Slots c metas signers ix pid)
    {t post : SvmState}
    (hFr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [3, 5] x → t.mem x = b.sPre.mem x)
    {dirty : List (Fin 7)} (tail : MemStackOr t post (TxCommitFrame.dirtyData b dirty))
    (sub : ∀ n ∈ dirty, n ∈ [0, 1]) : FrameSlots b 3 5 b.sPre post := by
  have writes : MemStackOr t post (TxCommitFrame.dirtyData b [0, 1]) :=
    tail.weaken fun _ ⟨i, hi, hn, hx⟩ => ⟨i, List.map_subset (f := Fin.val) sub hi, hn, hx⟩
  intro x hx h
  exact (writes x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) hx),
    (not_or.mp h).1⟩)).trans (hFr x hx (not_or.mp h).2)
theorem withdraw_slots_frame (b : Slots c metas signers ix pid) {src dst : Fin 7} {s post : SvmState}
    (hFr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [src.val, dst.val] x → post.mem x = s.mem x)
    {dirty : List (Fin 7)} (pre : MemStackOr b.sPre s (TxCommitFrame.dirtyData b dirty))
    (sub : ∀ n ∈ dirty, n ∈ [0, 1]) : FrameSlots b src dst b.sPre post := fun x hx h =>
  (hFr x hx (not_or.mp h).2).trans ((pre.weaken fun _ ⟨i, hi, hn, hp⟩ =>
    ⟨i, List.map_subset (f := Fin.val) sub hi, hn, hp⟩) x
    (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) hx),
      (not_or.mp h).1⟩))
theorem xfer_slots_keeps_state {α : Type} (codec : TypedStructCodec α)
    {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    {src dst i : Fin 7} {s t : SvmState}
    (hFr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [src.val, dst.val] x → t.mem x = s.mem x)
    (d : StateSlot b i codec.size) (hs : i ≠ src) (ht : i ≠ dst) :
    codec.read t (b.dataPtr i.val) = codec.read s (b.dataPtr i.val) := by
  have within := FrameAuto.slot_data_span (w := codec.size) (nd i) (Nat.le_trans d.fits (Nat.le_add_right _ _))
  refine codec.read_local d.span fun x hx => (hFr x
    (Nat.le_trans (b.slot_info (nd i)).1 (Nat.le_trans within.1 hx.1)) ?_).symm
  rintro ⟨j, hj, ndj, hf⟩
  have hne : i ≠ j := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with h | h
    · exact fun eq => hs (Fin.ext (by rw [eq, h]))
    · exact fun eq => ht (Fin.ext (by rw [eq, h]))
  have hDP := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by
    have := (b.slot_info (nd i)).2.1
    omega)
  change (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 at hDP
  have hwithin : (b.dataPtr i.val).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr i.val).toNat + codec.size.toNat := hx
  have h10240 : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hMaxPad : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  rcases TxCommitFrame.slotDisjoint hne (nd i) ndj with hsep | hsep
  all_goals
    have hInI : inSlotFull (b.slotPtr i.val) (b.acct i).data.size x := by
      refine ⟨by omega, ?_⟩
      have := d.fits
      omega
    unfold inSlotFull inSpanNat at hInI hf
    omega

theorem pda_from_dex_key {b : Slots c metas signers ix pid} {s : SvmState} {dirty : List (Fin 7)}
    (nd : b.nonDup 0 = true) (frame : MemStackOr b.sPre s (TxCommitFrame.dirtyData b dirty))
    {src : Fin 7} {bump : UInt8}
    (hpda : b.key src ∉ signers → pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey s (b.slotPtr 0)) bump)
        (pubkeyToBytes pid) = pubkeyToBytes (b.key src)) : b.key src ∉ signers → ∃ bump : UInt8,
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) = pubkeyToBytes (b.key src) :=
  fun hn => ⟨bump, (b.slot_hdr_info_of_unchanged nd (b.hdr_unchanged_of_inDirtyDataSlots frame nd)).1 ▸ hpda hn⟩
abbrev legLayout := ArrayLayout.ofTypedStructArray portfolioLayout (by decide)
theorem legLens : StructArrayLens legLayout Leg.read :=
  StructArrayLens.ofStruct legLayout Leg.size (by decide) (by decide) Leg.read_congr
abbrev SameLegs (b : Slots c metas signers ix pid) (s t : SvmState) := ∀ j, j < legLayout.cap →
  Leg.read t (legLayout.elemPtr (b.dataPtr 1) j) = Leg.read s (legLayout.elemPtr (b.dataPtr 1) j)
theorem legs_of_clean {b : Slots c metas signers ix pid} {s t : SvmState} {dirty : List (Fin 7)}
    (nd : b.nonDup 1 = true) (fit : legLayout.totalSize ≤ (b.acct 1).data.size)
    (frame : MemStackOr s t (TxCommitFrame.dirtyData b dirty)) (clean : 1 ∉ dirty := by decide) : SameLegs b s t := by
  have span := FrameAuto.slot_data_span (w := legLayout.totalSizeU64) nd (by
    rw [legLayout.totalSizeU64_toNat]
    omega)
  exact fun j hj => legLens.readElem_eq_of_accMemUnchanged (FrameAuto.slot_spanValid span nd) hj
    (fun x hx => AgaveAuto.cleanSlot_unchanged frame span nd clean x
      (legLayout.elemSpan_sub_totalSpan (FrameAuto.slot_spanValid span nd) hj hx))
theorem legs_of_slots_transfer {b : Slots c metas signers ix pid} {s t : SvmState} {src dst : Fin 7}
    (nd : ∀ i, b.nonDup i = true) (fit : legLayout.totalSize ≤ (b.acct 1).data.size)
    (hFr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [src.val, dst.val] x → t.mem x = s.mem x)
    (hs : (1 : Fin 7) ≠ src := by decide) (hd : (1 : Fin 7) ≠ dst := by decide) : SameLegs b s t := by
  have span := FrameAuto.slot_data_span (w := legLayout.totalSizeU64) (nd 1) (by
    rw [legLayout.totalSizeU64_toNat]
    omega)
  have valid := FrameAuto.slot_spanValid span (nd 1)
  refine fun j hj => legLens.readElem_eq_of_accMemUnchanged valid hj fun x hx =>
    (hFr x (Nat.le_trans (b.slot_info (nd 1)).1 (Nat.le_trans span.1
      (legLayout.elemSpan_sub_totalSpan valid hj hx).1)) ?_).symm
  rintro ⟨k, hk, ndk, hf⟩
  have hne : (1 : Fin 7) ≠ k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with h | h
    · exact fun eq => hs (Fin.ext (by rw [eq, h]))
    · exact fun eq => hd (Fin.ext (by rw [eq, h]))
  have hInfo1 := b.slot_info (nd 1)
  have h1v : (1 : Fin 7).val = 1 := rfl
  rw [h1v] at hInfo1
  have hDP := dataPtr_toNat_of_lt (a := b.slotPtr 1) (by omega)
  have hsub := legLayout.elemSpan_sub_totalSpan valid hj hx
  rcases TxCommitFrame.slotDisjoint hne (nd 1) ndk with hsep | hsep
  all_goals
    rw [h1v] at hsep
    have hIn1 : inSlotFull (b.slotPtr 1) (b.acct 1).data.size x :=
      ⟨Nat.le_trans span.1 hsub.1, Nat.lt_of_lt_of_le hsub.2 span.2⟩
    unfold inSlotFull inSpanNat at hIn1 hf
    omega
theorem commit_legs {b : Slots c metas signers ix pid} {post : SvmState}
    (rd : TxCommitFrame.SlotReadback b post 1) (fit : legLayout.totalSize ≤ (b.acct 1).data.size)
    (same : SameLegs b b.sPre post) : ∃ a, (commitTx c metas signers post).accts (b.key 1) = some a ∧
      ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a.data j = portfolioLayout.readSlotBytes (b.acct 1).data j := by
  refine ⟨_, rd.lookup, fun j hj => ?_⟩
  have pre := StructArrayLens.readElem_serializeTx_codec (L := legLayout) (svm_codec Leg) b
    rd.writable.1 fit (by decide) hj
  exact ((rd.readArray portfolioLayout fit).2 j hj).trans ((same j hj).trans pre)

theorem marketWithdraw_tok22_res {sl : TransferSlots}
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 Market.size)
    (hTok22 : b.key 6 = splToken2022ProgId) (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {s1 s2 post : SvmState} {amount : UInt64} {du : Dex → Dex} {mu : Market → Market}
    (hs1 : sl.vault ≠ sl.counterparty) (hs2 : sl.mint ≠ sl.vault) (hs3 : sl.mint ≠ sl.counterparty)
    (hvN : sl.vault.val ∉ [0, 1]) (hcN : sl.counterparty.val ∉ [0, 1])
    (signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges s2)
    (fwCpi : MemStackOr (b.sPreCpi hCpi) s2 (TxCommitFrame.dirtyData b [1, 0]))
    (fw : MemStackOr b.sPre s2 (TxCommitFrame.dirtyData b [1, 0]))
    (midD : Dex.read s1 (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0))
    (midM : Market.read s2 (b.dataPtr 1) = Market.read s1 (b.dataPtr 1))
    (hd2 : Dex.read s2 (b.dataPtr 0) = du (Dex.read s1 (b.dataPtr 0)))
    (hm1 : Market.read s1 (b.dataPtr 1) = mu (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)))
    (hCon : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (du (Dex.read b.sPre (b.dataPtr 0))))
    (hXfer : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr sl.vault.val)
      (b.slotPtr sl.mint.val) (b.slotPtr sl.counterparty.val) (b.slotPtr sl.vault.val)
      amount (Dex.read s2 (b.dataPtr 0)).decimals TAG_DEX_VAULT
      (AccountView.keyPtr (b.slotPtr 0)) (Dex.read s2 (b.dataPtr 0)).vaultBump s2 = .ok () post) :
    (b.key sl.vault ∉ signers → ∃ bump : UInt8,
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) =
        pubkeyToBytes (b.key sl.vault)) ∧
    VaultResult (svm_codec Market) b sl.vault sl.counterparty sl.mint amount du mu hCpi post := by
  obtain ⟨_, hCpiS, hCalS, hPrivS, hSpLo, hSpHi⟩ := signer
  have hInfo0 := b.slot_info (nd 0)
  have h0v : (0 : Fin 7).val = 0 := rfl
  rw [h0v] at hInfo0
  have hKey0 := keyPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
  have hTokS : accKey _ (b.slotPtr 6) = splToken2022ProgId :=
    (b.slot_hdr_info_of_unchanged (nd 6) (b.hdr_unchanged_of_inDirtyDataSlots fwCpi (nd 6))).1.trans hTok22
  obtain ⟨_, _, _, hFr, hKeep, hGuard, hpda⟩ := tokenTransferCheckedSigned_tok22_frame b nd (src := sl.vault)
    (dst := sl.counterparty) (mint := sl.mint) (auth := sl.vault) hs1 hs2 hs3 (Or.inl rfl) hPol hNe22 fw
    hCpiS hCalS hPrivS hSpLo hSpHi (by omega) (by omega) hTokS hXfer
  have postD := xfer_slots_keeps_state (svm_codec Dex) nd hFr d (fun eq => hvN (by simp [← eq]))
    (fun eq => hcN (by simp [← eq]))
  have postM := xfer_slots_keeps_state (svm_codec Market) nd hFr a (fun eq => hvN (by simp [← eq]))
    (fun eq => hcN (by simp [← eq]))
  dsimp only [Fin.val_zero, Fin.val_one] at postD postM
  have frSlots := withdraw_slots_frame b hFr fw (by decide)
  have hKeepPost : ∀ i : Fin 7, i = sl.vault ∨ i = sl.counterparty → (b.acct i).owner ≠ splToken2022ProgId →
      ∀ x : Ptr, (inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 32 x ∨
        inSpanNat (b.slotPtr i.val + ABI.accDataLenOffset) (8 + (b.acct i).data.size) x) →
      post.mem x = b.sPre.mem x := fun i hi hNot22 x hx => by
    have hiN : i.val ∉ [0, 1] := by
      rcases hi with rfl | rfl
      · exact hvN
      · exact hcN
    have hPreOwn : accOwner s2 (b.slotPtr i.val) ≠ splToken2022ProgId := by
      rw [accOwner_eq_of_dirty01 b nd hiN fw (by decide)]
      exact hNot22
    exact (hKeep i hPreOwn x hx).trans (dirty01_preserves_tokSlot b nd hiN fw (by decide) x hx)
  have hGuardPost : Token2022RuntimeGuard pid hCpi →
      ∀ i : Fin 7, i = sl.vault ∨ i = sl.counterparty → (b.acct i).owner = splToken2022ProgId →
      accOwner post (b.slotPtr i.val) ≠ pid := fun hG i hi hOwn22 => by
    have hiN : i.val ∉ [0, 1] := by
      rcases hi with rfl | rfl
      · exact hvN
      · exact hcN
    have hPreOwn : accOwner s2 (b.slotPtr i.val) = splToken2022ProgId := by
      rw [accOwner_eq_of_dirty01 b nd hiN fw (by decide)]
      exact hOwn22
    exact hGuard hG i hi hPreOwn
  refine ⟨pda_from_dex_key (nd 0) fw hpda,
    finalizeTok22 (svm_codec Market) b nd d a hTok22 hNe22 hvN hcN frSlots hKeepPost hGuardPost ?_ ?_ hCon⟩
  · rw [postD, hd2, midD]
  · change Market.read post (b.dataPtr 1) = _
    rw [postM, midM, hm1, readCpi Market.read b (b.dataPtr 1)]

theorem deposit_tok22_common {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 codec.size)
    (hTok22 : b.key 6 = splToken2022ProgId) (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {t post : SvmState} {amount : UInt64} {du : Dex → Dex} {au : α → α} {dirty : List (Fin 7)}
    (hXfer : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4)
      (b.slotPtr 5) (b.slotPtr 2) amount (Dex.read (b.sPreCpi hCpi) (b.dataPtr 0)).decimals
      (b.sPreCpi hCpi) = .ok () t)
    (fwrites : MemStackOr t post (TxCommitFrame.dirtyData b dirty)) (sub : ∀ n ∈ dirty, n ∈ [0, 1])
    (hd : Dex.read post (b.dataPtr 0) = du (Dex.read t (b.dataPtr 0)))
    (ha : codec.read post (b.dataPtr 1) = au (codec.read t (b.dataPtr 1)))
    (hCon : Dex.read t (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) →
      Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (du (Dex.read b.sPre (b.dataPtr 0)))) :
    FrameSlots b 3 5 b.sPre post ∧
    (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [3, 5] x → t.mem x = (b.sPreCpi hCpi).mem x) ∧
    Dex.read t (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) ∧
    codec.read t (b.dataPtr 1) = codec.read b.sPre (b.dataPtr 1) ∧
    VaultResult codec b 3 5 4 amount du au hCpi post := by
  have hPreCpi : MemStackOr b.sPre (b.sPreCpi hCpi) (TxCommitFrame.dirtyData b []) :=
    fun x _ => congrFun (b.sPreCpi_mem hCpi) x
  have hTok22S : accKey (b.sPreCpi hCpi) (b.slotPtr 6) = splToken2022ProgId :=
    (keyAt b 6 (nd 6)).trans hTok22
  have hSpLoCpi : 376 ≤ (b.sPreCpi hCpi).stackSp.toNat := by
    rw [show (b.sPreCpi hCpi).stackSp = STACK_MEM_HI from (serializeTx_resets_runtime c metas signers ix pid).1]
    decide
  obtain ⟨_, _, _, hFr, hKeep, hGuard⟩ := tokenTransferChecked_tok22_frame b nd (src := 3) (dst := 5)
    (mint := 4) (auth := 2) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩) hPol hNe22
    hPreCpi rfl (serializeTx_resets_runtime c metas signers ix pid).2.2.2.2
    hSpLoCpi (by
      rw [show (b.sPreCpi hCpi).stackSp = STACK_MEM_HI from
        (serializeTx_resets_runtime c metas signers ix pid).1]
      exact Nat.le_refl _) hTok22S hXfer
  have frSlots := deposit_slots_frame b (fun x hx hn => (hFr x hx hn).trans (congrFun (b.sPreCpi_mem hCpi) x))
    fwrites sub
  have preD : Dex.read t (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) :=
    (xfer_slots_keeps_state (svm_codec Dex) nd hFr d (by decide) (by decide)).trans (readCpi Dex.read b _)
  have preA : codec.read t (b.dataPtr 1) = codec.read b.sPre (b.dataPtr 1) :=
    (xfer_slots_keeps_state codec nd hFr a (by decide) (by decide)).trans
      (codec.read_local a.span fun x _ => congrFun (b.sPreCpi_mem hCpi) x)
  have hKeepPost : ∀ i : Fin 7, i = 3 ∨ i = 5 → (b.acct i).owner ≠ splToken2022ProgId →
      ∀ x : Ptr, (inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 32 x ∨
        inSpanNat (b.slotPtr i.val + ABI.accDataLenOffset) (8 + (b.acct i).data.size) x) →
      post.mem x = b.sPre.mem x := fun i hi hNot22 x hx => by
    have hiN : i.val ∉ [0, 1] := by
      rcases hi with rfl | rfl
      all_goals decide
    have hPost := dirty01_preserves_tokSlot b nd hiN fwrites sub x hx
    have hPreOwn : accOwner (b.sPreCpi hCpi) (b.slotPtr i.val) ≠ splToken2022ProgId := by
      rw [accOwner_eq_of_dirty01 b nd hiN hPreCpi (by simp)]
      exact hNot22
    exact hPost.trans ((hKeep i hPreOwn x hx).trans (congrFun (b.sPreCpi_mem hCpi) x))
  have hGuardPost : Token2022RuntimeGuard pid hCpi →
      ∀ i : Fin 7, i = 3 ∨ i = 5 → (b.acct i).owner = splToken2022ProgId →
      accOwner post (b.slotPtr i.val) ≠ pid := fun hG i hi hOwn22 => by
    have hiN : i.val ∉ [0, 1] := by
      rcases hi with rfl | rfl
      all_goals decide
    have hInfo := b.slot_info (nd i)
    have ho := ownerPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
    have hPostOwn : accOwner post (b.slotPtr i.val) = accOwner t (b.slotPtr i.val) :=
      readPubkey_eq_of_memEqRange (by omega) fun x hx =>
        dirty01_preserves_tokSlot b nd hiN fwrites sub x (Or.inl hx)
    have hPreOwn : accOwner (b.sPreCpi hCpi) (b.slotPtr i.val) = splToken2022ProgId := by
      rw [accOwner_eq_of_dirty01 b nd hiN hPreCpi (by simp)]
      exact hOwn22
    rw [hPostOwn]
    exact hGuard hG i hi hPreOwn
  refine ⟨frSlots, hFr, preD, preA, finalizeTok22 codec b nd d a hTok22 hNe22 (by decide) (by decide) frSlots
    hKeepPost hGuardPost (hd.trans (congrArg du preD)) (ha.trans (congrArg au preA)) (hCon preD)⟩

theorem withdrawCollateral_tok22_res
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 PortfolioHeader.size)
    (hTok22 : b.key 6 = splToken2022ProgId) (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {s3 s4 post : SvmState} {amount : UInt64} {du : Dex → Dex} {pu : PortfolioHeader → PortfolioHeader}
    (signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges s4)
    (fw : MemStackOr b.sPre s4 (TxCommitFrame.dirtyData b [1, 0]))
    (preD : Dex.read s3 (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0))
    (preP : PortfolioHeader.read s3 (b.dataPtr 1) = PortfolioHeader.read b.sPre (b.dataPtr 1))
    (midP : PortfolioHeader.read s4 (b.dataPtr 1) = pu (PortfolioHeader.read s3 (b.dataPtr 1)))
    (hd4 : Dex.read s4 (b.dataPtr 0) = du (Dex.read s3 (b.dataPtr 0)))
    (hCon : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (du (Dex.read b.sPre (b.dataPtr 0))))
    (fit : legLayout.totalSize ≤ (b.acct 1).data.size)
    (hLegsPre : SameLegs b b.sPre s4)
    (hXfer : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4)
      (b.slotPtr 3) (b.slotPtr 5) amount (Dex.read s4 (b.dataPtr 0)).decimals TAG_DEX_VAULT
      (AccountView.keyPtr (b.slotPtr 0)) (Dex.read s4 (b.dataPtr 0)).vaultBump s4 = .ok () post) :
    (b.key 5 ∉ signers → ∃ bump : UInt8,
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) =
        pubkeyToBytes (b.key 5)) ∧
    VaultResult (svm_codec PortfolioHeader) b 5 3 4 amount du pu hCpi post ∧
    (∃ a', (commitTx c metas signers post).accts (b.key 1) = some a' ∧
      ∀ j : Nat, j < 8 →
        portfolioLayout.readSlotBytes a'.data j = portfolioLayout.readSlotBytes (b.acct 1).data j) := by
  obtain ⟨_, hCpiS, hCalS, hPrivS, hSpLo, hSpHi⟩ := signer
  have hInfo0 := b.slot_info (nd 0)
  have h0v : (0 : Fin 7).val = 0 := rfl
  rw [h0v] at hInfo0
  have hKey0 := keyPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
  have hTokS : accKey _ (b.slotPtr 6) = splToken2022ProgId :=
    (b.slot_hdr_info_of_unchanged (nd 6) (b.hdr_unchanged_of_inDirtyDataSlots fw (nd 6))).1.trans hTok22
  obtain ⟨_, _, _, hFr, hKeep, hGuard, hpda⟩ := tokenTransferCheckedSigned_tok22_frame b nd (src := 5)
    (dst := 3) (mint := 4) (auth := 5) (by decide) (by decide) (by decide)
    (Or.inl rfl) hPol hNe22 fw hCpiS hCalS hPrivS hSpLo hSpHi (by omega) (by omega) hTokS hXfer
  have postD := xfer_slots_keeps_state (svm_codec Dex) nd hFr d (by decide) (by decide)
  have postP := xfer_slots_keeps_state (svm_codec PortfolioHeader) nd hFr a (by decide) (by decide)
  dsimp only [Fin.val_zero, Fin.val_one] at postD postP
  have frSlots := withdraw_slots_frame b hFr fw (by decide)
  have hKeepPost : ∀ i : Fin 7, i = 5 ∨ i = 3 → (b.acct i).owner ≠ splToken2022ProgId →
      ∀ x : Ptr, (inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 32 x ∨
        inSpanNat (b.slotPtr i.val + ABI.accDataLenOffset) (8 + (b.acct i).data.size) x) →
      post.mem x = b.sPre.mem x := fun i hi hNot22 x hx => by
    have hiN : i.val ∉ [0, 1] := by
      rcases hi with rfl | rfl
      all_goals decide
    have hPreOwn : accOwner s4 (b.slotPtr i.val) ≠ splToken2022ProgId := by
      rw [accOwner_eq_of_dirty01 b nd hiN fw (by decide)]
      exact hNot22
    exact (hKeep i hPreOwn x hx).trans (dirty01_preserves_tokSlot b nd hiN fw (by decide) x hx)
  have hGuardPost : Token2022RuntimeGuard pid hCpi →
      ∀ i : Fin 7, i = 5 ∨ i = 3 → (b.acct i).owner = splToken2022ProgId →
      accOwner post (b.slotPtr i.val) ≠ pid := fun hG i hi hOwn22 => by
    have hiN : i.val ∉ [0, 1] := by
      rcases hi with rfl | rfl
      all_goals decide
    have hPreOwn : accOwner s4 (b.slotPtr i.val) = splToken2022ProgId := by
      rw [accOwner_eq_of_dirty01 b nd hiN fw (by decide)]
      exact hOwn22
    exact hGuard hG i hi hPreOwn
  refine ⟨pda_from_dex_key (nd 0) fw hpda,
    finalizeTok22 (svm_codec PortfolioHeader) b nd d a hTok22 hNe22 (by decide) (by decide) frSlots
      hKeepPost hGuardPost (postD.trans (hd4.trans (congrArg du preD)))
      (by
          change PortfolioHeader.read post (b.dataPtr 1) = _
          rw [postP, midP, preP]) hCon,
    commit_legs (core_readback_slots b nd frSlots (by decide) (by decide) a.writable) fit fun j hj =>
      (legs_of_slots_transfer nd fit hFr (by decide) (by decide) j hj).trans (hLegsPre j hj)⟩

/-- Recover the actual unsigned Token-2022 invocation and committed caller readbacks. -/
noncomputable def token2022TransferRun_of_unsigned
    (hp : CpiPolicyAgaveToken2022 pid hCpi)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7} (hsrcN : src.val ∉ [0, 1]) (hdstN : dst.val ∉ [0, 1])
    (hTok : b.key 6 = splToken2022ProgId) (_hNe22 : pid ≠ splToken2022ProgId)
    (srcSize : (b.acct src).data.size = 165) (dstSize : (b.acct dst).data.size = 165)
    (srcOwner : (b.acct src).owner = splToken2022ProgId)
    (dstOwner : (b.acct dst).owner = splToken2022ProgId)
    (srcMint : (b.acct src).splMint = b.key mint) (dstMint : (b.acct dst).splMint = b.key mint)
    (srcWrite : metaIsWritable metas (b.key src) = true)
    (dstWrite : metaIsWritable metas (b.key dst) = true)
    {amount : UInt64} {dec : UInt8} {s0 post : SvmState}
    (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b [0, 1]))
    (hHand0 : s0.cpiHandler = hCpi) (_hCaller : s0.callerProgramId = pubkeyToBytes pid)
    (hSpLo : 376 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec s0 = .ok () post) :
    Token2022TransferRun b src dst mint amount hCpi post := by
  classical
  apply Classical.choice
  as_aux_lemma =>
    have hDef : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
        (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec s0 =
        (do
          let accs4 ← stackAlloc 32
          storeU64 accs4 0 (b.slotPtr src.val)
          storeU64 accs4 8 (b.slotPtr mint.val)
          storeU64 accs4 16 (b.slotPtr dst.val)
          storeU64 accs4 24 (b.slotPtr auth.val)
          mirrorExecTransferChecked (b.slotPtr 6) accs4 amount dec 0) s0 := rfl
    rw [hDef] at run
    obtain ⟨a, s1, hAlloc, run⟩ := (bind_ok_iff ..).mp run
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    obtain ⟨hA4, hA4Hi, hs1⟩ := stackAlloc_ok (n := 32) (by decide) (by omega) hAlloc
    obtain ⟨_, s2, hW0, run⟩ := (bind_ok_iff ..).mp run
    have hs2 := storeU64_ok_elim hW0
    obtain ⟨_, s3, hW1, run⟩ := (bind_ok_iff ..).mp run
    have hs3 := storeU64_ok_elim hW1
    obtain ⟨_, s4, hW2, run⟩ := (bind_ok_iff ..).mp run
    have hs4 := storeU64_ok_elim hW2
    obtain ⟨_, sA, hW3, hExec⟩ := (bind_ok_iff ..).mp run
    have hsA := storeU64_ok_elim hW3
    have hsAEq : sA = writePubkey s1 a
        ⟨b.slotPtr src.val, b.slotPtr mint.val, b.slotPtr dst.val, b.slotPtr auth.val⟩ := by
      rw [hsA, hs4, hs3, hs2, u64_add_0]
      rfl
    have hS4 := store4_u64_spec (a := a) (v0 := b.slotPtr src.val) (v1 := b.slotPtr mint.val)
      (v2 := b.slotPtr dst.val) (v3 := b.slotPtr auth.val) (s := s1) (by omega)
    have hAbvA : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x := fun x hx => by
      rw [hsAEq, stack_preserves_above_accLo (by omega) hS4.2.2.2.2 x hx, hs1]
    have hAEqState : sA.cpiHandler = s0.cpiHandler ∧ sA.callerProgramId = s0.callerProgramId ∧
        sA.callerSlotPrivileges = s0.callerSlotPrivileges ∧ sA.stackSp = a := by
      rw [hsAEq, hs1]
      exact ⟨rfl, rfl, rfl, rfl⟩
    let signersPtr : Ptr := 0
    have hHand : sA.cpiHandler = hCpi := hAEqState.1.trans hHand0
    have hAH := hAEqState.1
    have hAC := hAEqState.2.1
    have hAPriv := hAEqState.2.2.1
    have hASp := hAEqState.2.2.2
    have hALo : 344 ≤ a.toNat := by omega
    have hAHi : a.toNat ≤ STACK_MEM_HI.toNat := by omega
    have hA0 := hsAEq.symm ▸ hS4.1
    have hA1 := hsAEq.symm ▸ hS4.2.1
    have hA2 := hsAEq.symm ▸ hS4.2.2.1
    have hA3 := hsAEq.symm ▸ hS4.2.2.2.1
    have hTok22 : accKey s0 (b.slotPtr 6) = splToken2022ProgId :=
      (b.slot_hdr_info_of_unchanged (nd 6) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd 6))).1.trans hTok
    have infoOf (i : Fin 7) := b.slot_info (nd i)
    have hTok := infoOf 6
    have h6v : (6 : Fin 7).val = 6 := rfl
    rw [h6v] at hTok
    have hSrc := infoOf src
    have hDst := infoOf dst
    have hMint := infoOf mint
    have hAuth := infoOf auth
    dsimp only at hTok hSrc hDst hMint hAuth
    have hdrU (i : Fin 7) := b.hdr_unchanged_of_inDirtyDataSlots pre (nd i)
    have hdr (i : Fin 7) := b.slot_hdr_info_of_unchanged (nd i) (hdrU i)
    unfold mirrorExecTransferChecked at hExec
    obtain ⟨v0, sL0, hL0, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨rfl, hsL0⟩ := loadU64_ok_elim hL0
    obtain ⟨v1, sL1, hL1, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨rfl, hsL1⟩ := loadU64_ok_elim hL1
    obtain ⟨v2, sL2, hL2, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨rfl, hsL2⟩ := loadU64_ok_elim hL2
    obtain ⟨v3, sL3, hL3, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨rfl, hsL3⟩ := loadU64_ok_elim hL3
    rw [hsL3, hsL2, hsL1, hsL0, u64_add_0, hA0, hA1, hA2, hA3] at hExec
    obtain ⟨buf, s1, hAlloc, hExec⟩ := (bind_ok_iff ..).mp hExec
    have ⟨hBufEq, hBufHi, hs1Eq⟩ := stackAlloc_ok (n := 344) (by decide) (hASp ▸ hALo) hAlloc
    obtain ⟨_, sD0, hD0, hExec⟩ := (bind_ok_iff ..).mp hExec
    have hsD0 := storeU8_ok_elim hD0
    obtain ⟨_, sD1, hD1, hExec⟩ := (bind_ok_iff ..).mp hExec
    have hsD1 := storeU64_ok_elim hD1
    obtain ⟨_, sD2, hD2, hExec⟩ := (bind_ok_iff ..).mp hExec
    have hsD2 := storeU8_ok_elim hD2
    obtain ⟨_, sM0, hM0, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨_, sM1, hM1, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨_, sM2, hM2, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨_, sM3, hM3, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨_, sI0, hI0, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨_, sI1, hI1, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨_, sI2, hI2, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨_, sI3, hI3, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨_, sPrep, hIx, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨rc, post', hSys, hReq⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨hRc0, hEqPost⟩ := require_ok_elim hReq
    subst hEqPost
    have hRcEq : rc = 0 := beq_iff_eq.mp hRc0
    subst hRcEq
    simp only [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, show (40 : UInt64) + 32 = 72 from rfl,
      show (40 : UInt64) + 48 = 88 from rfl, show (104 : UInt64) + 56 = 160 from rfl,
      show (104 : UInt64) + 112 = 216 from rfl, show (104 : UInt64) + 168 = 272 from rfl] at hM1 hM2 hM3 hI1 hI2 hI3
    have hBufNW : buf.toNat + 344 ≤ STACK_MEM_HI.toNat := by
      have h344 : (344 : UInt64).toNat = 344 := rfl
      rw [← h344, hBufHi, hASp]
      exact hAHi
    have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have h56 : (56 : UInt64).toNat = 56 := rfl
    have h72 : (72 : UInt64).toNat = 72 := rfl
    have h80 : (80 : UInt64).toNat = 80 := rfl
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have h104 : (104 : UInt64).toNat = 104 := rfl
    have h160 : (160 : UInt64).toNat = 160 := rfl
    have h216 : (216 : UInt64).toNat = 216 := rfl
    have h272 : (272 : UInt64).toNat = 272 := rfl
    have h72Off : ABI.accLamportsOffset.toNat = 72 := rfl
    have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
    have h40Off : ABI.accOwnerOffset.toNat = 40 := rfl
    have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hMaxPad : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    have hP : ∀ c : UInt64, c.toNat ≤ 344 → (buf + c).toNat = buf.toNat + c.toNat :=
      fun c hc => u64_add_toNat_noWrap (by omega)
    have h328 := ptr_add (b := buf) 328 328 (by omega)
    have h329 : (buf + 328 + 1).toNat = buf.toNat + 329 := by rw [ptr_add 1 1 (by omega), h328]
    have h337 : (buf + 328 + 9).toNat = buf.toNat + 337 := by rw [ptr_add 9 9 (by omega), h328]
    have hWData : ∀ x, ¬ inSpanNat (buf + 328) 10 x → sD2.mem x = sA.mem x := fun x hx => by
      rw [hsD2, hsD1, hsD0, hs1Eq, u64_add_0,
        mem_writeU8_ne _ _ x _ (fun h => hx ⟨by
            rw [h, h337]
            omega, by
            rw [h, h337]
            omega⟩),
        mem_writeU64_outside_span _ _ x _ (by omega)
          (fun hin => hx ⟨by
              have := hin.1
              omega, by
              have := hin.2
              have : (8 : UInt64).toNat = 8 := rfl
              omega⟩),
        mem_writeU8_ne _ _ x _ (fun h => hx ⟨by
            rw [h]
            omega, by
            rw [h]
            omega⟩)]
    have hS_M0 := writeMeta_ok_spec _ _ _ _ _ _ (by
      rw [ptr_add 40 40 (by omega)]
      omega) hM0
    have hS_M1 := writeMeta_ok_spec _ _ _ _ _ _ (by
      rw [ptr_add 56 56 (by omega)]
      omega) hM1
    have hS_M2 := writeMeta_ok_spec _ _ _ _ _ _ (by
      rw [ptr_add 72 72 (by omega)]
      omega) hM2
    have hS_M3 := writeMeta_ok_spec _ _ _ _ _ _ (by
      rw [ptr_add 88 88 (by omega)]
      omega) hM3
    have hS_I0 := writeAccountInfo_ok_spec _ _ _ _ (by
      rw [ptr_add 104 104 (by omega)]
      omega) hI0
    have hS_I1 := writeAccountInfo_ok_spec _ _ _ _ (by
      rw [ptr_add 160 160 (by omega)]
      omega) hI1
    have hS_I2 := writeAccountInfo_ok_spec _ _ _ _ (by
      rw [ptr_add 216 216 (by omega)]
      omega) hI2
    have hS_I3 := writeAccountInfo_ok_spec _ _ _ _ (by
      rw [ptr_add 272 272 (by omega)]
      omega) hI3
    have hS_Ix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hIx
    have hSub : ∀ (c : UInt64) (len : Nat) (x : UInt64), c.toNat + len ≤ 344 →
        ¬ inSpanNat buf 344 x → ¬ inSpanNat (buf + c) len x :=
      fun c len x hcl hx hin => hx ⟨by
          have := hin.1
          rw [hP c (by omega)] at this
          omega, by
          have := hin.2
          rw [hP c (by omega)] at this
          omega⟩
    have hPrepOut : ∀ x, ¬ inSpanNat buf 344 x → sPrep.mem x = sA.mem x := fun x hx => by
      rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => hx ⟨hin.1, by
          unfold inSpanNat at hin
          omega⟩),
        hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hSub 272 51 x (by decide) hx),
        hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hSub 216 51 x (by decide) hx),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hSub 160 51 x (by decide) hx),
        hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hSub 104 51 x (by decide) hx),
        hS_M3.2.2.2.2.2.2.2 x (hSub 88 10 x (by decide) hx),
        hS_M2.2.2.2.2.2.2.2 x (hSub 72 10 x (by decide) hx),
        hS_M1.2.2.2.2.2.2.2 x (hSub 56 10 x (by decide) hx),
        hS_M0.2.2.2.2.2.2.2 x (hSub 40 10 x (by decide) hx),
        hWData x (hSub 328 10 x (by decide) hx)]
    have hAboveEq := stack_preserves_above_accLo hBufNW hPrepOut
    have hPrepAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x :=
      fun x hx => (hAboveEq x hx).trans (hAbvA x hx)
    have hStepAbv : ∀ (st1 st2 : SvmState) (c : UInt64) (len : Nat), c.toNat + len ≤ 344 →
        (∀ x, ¬ inSpanNat (buf + c) len x → st2.mem x = st1.mem x) →
        (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → st1.mem x = sA.mem x) →
        (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → st2.mem x = sA.mem x) := fun st1 st2 c len hcl h1 h2 x hx => by
      rw [h1 x fun hin => by
      unfold inSpanNat at hin
      rw [hP c (by omega)] at hin
      omega]
      exact h2 x hx
    have hAbvM3 := hStepAbv _ _ 88 10 (by decide) hS_M3.2.2.2.2.2.2.2
      (hStepAbv _ _ 72 10 (by decide) hS_M2.2.2.2.2.2.2.2
        (hStepAbv _ _ 56 10 (by decide) hS_M1.2.2.2.2.2.2.2
          (hStepAbv _ _ 40 10 (by decide) hS_M0.2.2.2.2.2.2.2 (stack_preserves_above_accLo (by omega) hWData))))
    have hAbvI0 := hStepAbv _ _ 104 51 (by decide) hS_I0.2.2.2.2.2.2.2.2.2.2.2 hAbvM3
    have hAbvI1 := hStepAbv _ _ 160 51 (by decide) hS_I1.2.2.2.2.2.2.2.2.2.2.2 hAbvI0
    have hAbvI2 := hStepAbv _ _ 216 51 (by decide) hS_I2.2.2.2.2.2.2.2.2.2.2.2 hAbvI1
    have hRS0 := accHeader_eq_of_above hSrc.1 (by omega) hAbvM3
    have hRS1 := accHeader_eq_of_above hMint.1 (by omega) hAbvI0
    have hRS2 := accHeader_eq_of_above hDst.1 (by omega) hAbvI1
    have hRS3 := accHeader_eq_of_above hAuth.1 (by omega) hAbvI2
    have hRSub : ∀ (c1 : UInt64) (l1 : Nat) (c2 : UInt64) (l2 : Nat), c1.toNat + l1 ≤ 344 →
        c2.toNat + l2 ≤ 344 → (c1.toNat + l1 ≤ c2.toNat ∨ c2.toNat + l2 ≤ c1.toNat) →
        ∀ x, inSpanNat (buf + c1) l1 x → ¬ inSpanNat (buf + c2) l2 x :=
      fun c1 l1 c2 l2 h1 h2 hd x hx hin => by
        unfold inSpanNat at hx hin
        rw [hP c1 (by omega)] at hx
        rw [hP c2 (by omega)] at hin
        omega
    have hInfo0 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI0) (s0 := sA) (ptr := buf + 104)
      (acc := b.slotPtr src.val) (by
        rw [ptr_add 104 104 (by omega)]
        omega)
      (fun x hx => by
        rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
            unfold inSpanNat at hx hin
            rw [ptr_add 104 104 (by omega)] at hx
            omega),
          hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 272 51 (by decide) (by decide) (by decide) x hx),
          hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 216 51 (by decide) (by decide) (by decide) x hx),
          hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 160 51 (by decide) (by decide) (by decide) x hx)])
      hS_I0.2.2.2.2.1 hS_I0.2.2.2.2.2.1 (hS_I0.2.2.2.2.2.2.1.trans hRS0.1) hS_I0.2.2.2.2.2.2.2.1
      hS_I0.2.2.2.2.2.2.2.2.1 (hS_I0.2.2.2.2.2.2.2.2.2.1.trans hRS0.2.1)
      (hS_I0.2.2.2.2.2.2.2.2.2.2.1.trans hRS0.2.2)
    have hInfo1 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI1) (s0 := sA) (ptr := buf + 160)
      (acc := b.slotPtr mint.val) (by
        rw [ptr_add 160 160 (by omega)]
        omega)
      (fun x hx => by
        rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
            unfold inSpanNat at hx hin
            rw [ptr_add 160 160 (by omega)] at hx
            omega),
          hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 160 51 272 51 (by decide) (by decide) (by decide) x hx),
          hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 160 51 216 51 (by decide) (by decide) (by decide) x hx)])
      hS_I1.2.2.2.2.1 hS_I1.2.2.2.2.2.1 (hS_I1.2.2.2.2.2.2.1.trans hRS1.1) hS_I1.2.2.2.2.2.2.2.1
      hS_I1.2.2.2.2.2.2.2.2.1 (hS_I1.2.2.2.2.2.2.2.2.2.1.trans hRS1.2.1)
      (hS_I1.2.2.2.2.2.2.2.2.2.2.1.trans hRS1.2.2)
    have hInfo2 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI2) (s0 := sA) (ptr := buf + 216)
      (acc := b.slotPtr dst.val) (by
        rw [ptr_add 216 216 (by omega)]
        omega)
      (fun x hx => by
        rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
            unfold inSpanNat at hx hin
            rw [ptr_add 216 216 (by omega)] at hx
            omega),
          hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 216 51 272 51 (by decide) (by decide) (by decide) x hx)])
      hS_I2.2.2.2.2.1 hS_I2.2.2.2.2.2.1 (hS_I2.2.2.2.2.2.2.1.trans hRS2.1) hS_I2.2.2.2.2.2.2.2.1
      hS_I2.2.2.2.2.2.2.2.2.1 (hS_I2.2.2.2.2.2.2.2.2.2.1.trans hRS2.2.1)
      (hS_I2.2.2.2.2.2.2.2.2.2.2.1.trans hRS2.2.2)
    have hInfo3 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI3) (s0 := sA) (ptr := buf + 272)
      (acc := b.slotPtr auth.val) (by
        rw [ptr_add 272 272 (by omega)]
        omega)
      (fun x hx => hS_Ix.2.2.2.2.2.2.2.2.2 x
        (fun hin => by
            unfold inSpanNat at hx hin
            rw [ptr_add 272 272 (by omega)] at hx
            omega))
      hS_I3.2.2.2.2.1 hS_I3.2.2.2.2.2.1 (hS_I3.2.2.2.2.2.2.1.trans hRS3.1) hS_I3.2.2.2.2.2.2.2.1
      hS_I3.2.2.2.2.2.2.2.2.1 (hS_I3.2.2.2.2.2.2.2.2.2.1.trans hRS3.2.1)
      (hS_I3.2.2.2.2.2.2.2.2.2.2.1.trans hRS3.2.2)
    obtain ⟨_, _, hPrivOk, proposedMem, hHandCall, hSpPost, hHandPost, hCallerPost, _, hMemPost, _, _⟩ :=
      sysInvokeSignedC_ok0_elim buf (buf + 104) 4 signersPtr (if signersPtr == 0 then 0 else 1) sPrep post hSys
    have hPrepSp : sPrep.stackSp = buf := by
      rw [hS_Ix.1, hS_I3.1, hS_I2.1, hS_I1.1, hS_I0.1, hS_M3.1, hS_M2.1, hS_M1.1, hS_M0.1, hsD2, hsD1, hsD0, hs1Eq]
      rfl
    have hD2_st : sD2.cpiHandler = sA.cpiHandler ∧ sD2.callerProgramId = sA.callerProgramId ∧
        sD2.callerSlotPrivileges = sA.callerSlotPrivileges := by
      rw [hsD2, hsD1, hsD0, hs1Eq]
      exact ⟨rfl, rfl, rfl⟩
    have hPrepHand : sPrep.cpiHandler = hCpi := by
      rw [hS_Ix.2.1, hS_I3.2.1, hS_I2.2.1, hS_I1.2.1, hS_I0.2.1, hS_M3.2.1, hS_M2.2.1, hS_M1.2.1, hS_M0.2.1,
        hD2_st.1, hAH, hHand0]
    have hPrepCaller : sPrep.callerProgramId = s0.callerProgramId := by
      rw [hS_Ix.2.2.1, hS_I3.2.2.1, hS_I2.2.2.1, hS_I1.2.2.1, hS_I0.2.2.1, hS_M3.2.2.1, hS_M2.2.2.1, hS_M1.2.2.1,
        hS_M0.2.2.1, hD2_st.2.1, hAC]
    have hPrepPriv : sPrep.callerSlotPrivileges = s0.callerSlotPrivileges := by
      rw [writeInstruction_callerSlotPrivileges hIx, writeAccountInfo_callerSlotPrivileges hI3,
        writeAccountInfo_callerSlotPrivileges hI2, writeAccountInfo_callerSlotPrivileges hI1,
        writeAccountInfo_callerSlotPrivileges hI0, writeMeta_callerSlotPrivileges hM3,
        writeMeta_callerSlotPrivileges hM2, writeMeta_callerSlotPrivileges hM1,
        writeMeta_callerSlotPrivileges hM0, hD2_st.2.2, hAPriv]
    rw [hPrepHand] at hHandCall
    let inv := decodeCpiInvocation sPrep.mem buf (buf + 104) 4 signersPtr (if signersPtr == 0 then 0 else 1)
      sPrep.callerProgramId sPrep.txDataAllocated sPrep.callerSlotPrivileges
    have hInvProg : inv.progKeyPtr = AccountView.keyPtr (b.slotPtr 6) := hS_Ix.2.2.2.2.1
    have hInvMetasPtr : inv.metasPtr = buf + 40 := hS_Ix.2.2.2.2.2.1
    have hInvMetasLen : inv.metasLen = 4 := hS_Ix.2.2.2.2.2.2.1
    have hInvInfos : inv.infos = [tcInfo sA (buf + 104) (b.slotPtr src.val),
        tcInfo sA (buf + 160) (b.slotPtr mint.val), tcInfo sA (buf + 216) (b.slotPtr dst.val),
        tcInfo sA (buf + 272) (b.slotPtr auth.val)] := by
      show decodeCpiInfos sPrep.mem (buf + 104) 4 = _
      unfold decodeCpiInfos
      rw [hInfo0, show buf + 104 + 56 = buf + 160 by
      rw [u64_add_assoc]
      rfl]
      unfold decodeCpiInfos
      rw [hInfo1, show buf + 160 + 56 = buf + 216 by
      rw [u64_add_assoc]
      rfl]
      unfold decodeCpiInfos
      rw [hInfo2, show buf + 216 + 56 = buf + 272 by
      rw [u64_add_assoc]
      rfl]
      unfold decodeCpiInfos
      rw [hInfo3]
      rfl
    have hProgKey22 : readPubkey sPrep inv.progKeyPtr = splToken2022ProgId := by
      rw [hInvProg]
      have hkp := keyPtr_toNat_of_lt (a := b.slotPtr 6) (by omega)
      exact (readPubkey_eq_of_memEqRange (by omega) fun x hx =>
        hPrepAbv x (by
            unfold inSpan at hx
            omega)).trans hTok22
    have hDataEq : ∀ x, inSpanNat (buf + 328) 10 x → sPrep.mem x = sD2.mem x := fun x hx => by
      rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
            unfold inSpanNat at hx hin
            omega),
        hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 272 51 (by decide) (by decide) (by decide) x hx),
        hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 216 51 (by decide) (by decide) (by decide) x hx),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 160 51 (by decide) (by decide) (by decide) x hx),
        hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 104 51 (by decide) (by decide) (by decide) x hx),
        hS_M3.2.2.2.2.2.2.2 x (hRSub 328 10 88 10 (by decide) (by decide) (by decide) x hx),
        hS_M2.2.2.2.2.2.2.2 x (hRSub 328 10 72 10 (by decide) (by decide) (by decide) x hx),
        hS_M1.2.2.2.2.2.2.2 x (hRSub 328 10 56 10 (by decide) (by decide) (by decide) x hx),
        hS_M0.2.2.2.2.2.2.2 x (hRSub 328 10 40 10 (by decide) (by decide) (by decide) x hx)]
    have hOp12 : sPrep.mem (buf + 328) = 12 := by
      rw [hDataEq _ ⟨Nat.le_refl _, by omega⟩, hsD2, hsD1, hsD0, u64_add_0,
        mem_writeU8_ne _ _ _ _ (fun h => by
          have := congrArg UInt64.toNat h
          omega),
        mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => by
          unfold inSpan at hin
          omega), mem_writeU8_same]
    have hAmt : memReadU64 sPrep.mem (buf + 328 + 1) = amount := by
      rw [memReadU64_eq_readU64, readU64_eq_of_memEqRange (s1 := sPrep) (s2 := sD1) (by omega) (fun x hx => by
        unfold inSpan at hx
        have : (8 : UInt64).toNat = 8 := rfl
        rw [hDataEq x ⟨by omega, by omega⟩, hsD2, mem_writeU8_ne _ _ x _ (fun h => by
          subst h
          omega)]),
        hsD1, SvmState.readU64_writeU64_same]
    have h22 : isToken2022Inv sPrep.mem inv :=
      (isProgInv_iff_readPubkey splToken2022ProgId sPrep inv).mpr hProgKey22
    have hop : sPrep.mem inv.dataPtr = 12 := by
      rw [show inv.dataPtr = buf + 328 from hS_Ix.2.2.2.2.2.2.2.1]
      exact hOp12
    have hamount : memReadU64 sPrep.mem (inv.dataPtr + 1) = amount := by
      rw [show inv.dataPtr = buf + 328 from hS_Ix.2.2.2.2.2.2.2.1]
      exact hAmt
    have canonical := cpiPolicyAgaveToken2022_agree hp _ _ _ h22 hHandCall
    obtain ⟨si, mi, di, ai, infos, checks, proposed, funded, room, debit, credit,
      patchFrame, metadata, calleePrefix⟩ := token2022_transferChecked_effect h22 hop canonical
    clear funded room debit credit calleePrefix
    rw [hInvInfos] at infos
    simp only [List.cons.injEq, and_true] at infos
    obtain ⟨rfl, rfl, rfl, rfl⟩ := infos
    have fields := checks
    simp only [Token2022Cpi.transferChecks, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fields
    simp only [and_assoc] at fields
    obtain ⟨_, _, _, _, _, _, _, w0, w2, _, ownS, ownD, lenS, lenD, stS, stD, rest⟩ := fields
    clear rest
    have sizeOf (i : Fin 7) (hi : i = src ∨ i = dst) : (b.acct i).data.size = 165 := by
      rcases hi with rfl | rfl
      · exact srcSize
      · exact dstSize
    have ownerOf (i : Fin 7) (hi : i = src ∨ i = dst) : (b.acct i).owner = splToken2022ProgId := by
      rcases hi with rfl | rfl
      · exact srcOwner
      · exact dstOwner
    have mintOf (i : Fin 7) (hi : i = src ∨ i = dst) : (b.acct i).splMint = b.key mint := by
      rcases hi with rfl | rfl
      · exact srcMint
      · exact dstMint
    have cleanOf (i : Fin 7) (hi : i = src ∨ i = dst) : i.val ∉ [0, 1] := by
      rcases hi with rfl | rfl
      · exact hsrcN
      · exact hdstN
    have dpOff (i : Fin 7) (k : Nat) (hk : k ≤ 165) :
        (b.dataPtr i.val + UInt64.ofNat k).toNat = (b.slotPtr i.val).toNat + 88 + k := by
      have hi := infoOf i
      have hd := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
      change (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 at hd
      rw [u64_add_ofNat_toNat_noWrap (by omega), hd]
    have beforeData (i : Fin 7) (hi : i = src ∨ i = dst) (x : Ptr)
        (hx : inSpanNat (b.dataPtr i.val) 165 x) : sPrep.mem x = b.sPre.mem x := by
      have bounds := infoOf i
      have hd := dpOff i 0 (by decide)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at hd
      have h80 := ptr_add (b := b.slotPtr i.val) ABI.accDataLenOffset 80 (by omega)
      unfold inSpanNat at hx
      exact (hPrepAbv x (by omega)).trans
        (dirty01_preserves_tokSlot b nd (cleanOf i hi) pre (by decide) x (Or.inr ⟨by omega, by
          rw [sizeOf i hi]
          omega⟩))
    have preBytes (i : Fin 7) (hi : i = src ∨ i = dst) (k : Nat) (hk : k < 165) :
        byteArrayRead (b.acct i).data k = sPrep.mem (b.dataPtr i.val + UInt64.ofNat k) := by
      have kn : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
      have kp := dpOff i k (by omega)
      have hd := dpOff i 0 (by decide)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at hd
      have fit : k < (b.acct i).data.size := by
        rw [sizeOf i hi]
        exact hk
      have equal := (ConstructiveChainAuto.slotFacts b i.isLt (nd i)).data k fit
      change b.sPre.mem (b.dataPtr i.val + UInt64.ofNat k) = _ at equal
      exact equal.symm.trans (beforeData i hi _ ⟨by omega, by omega⟩).symm
    have propFrame (x : Ptr) (hx : ¬ Token2022TransferFootprint (b.slotPtr src.val) (b.slotPtr dst.val) x) :
        proposedMem x = sPrep.mem x := by
      apply patchFrame
      intro patch member
      unfold Token2022Cpi.transferPatches at member
      dsimp only at member
      split at member
      · split at member
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with (rfl | rfl) | (rfl | rfl)
          · exact fun h => hx (Or.inl h)
          · exact fun h => hx (Or.inr (Or.inl h))
          · exact fun h => hx (Or.inr (Or.inr (Or.inr h)))
          · exact fun h => hx (Or.inr (Or.inr (Or.inl h)))
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with (rfl | rfl) | rfl
          · exact fun h => hx (Or.inl h)
          · exact fun h => hx (Or.inr (Or.inl h))
          · exact fun h => hx (Or.inr (Or.inr (Or.inr h)))
      · simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact fun h => hx (Or.inl h)
        · exact fun h => hx (Or.inr (Or.inl h))
    have geometry : Token2022Cpi.transferGeometry
        (tcInfo sA (buf + 104) (b.slotPtr src.val)) (tcInfo sA (buf + 216) (b.slotPtr dst.val)) := by
      have f := checks
      simp only [Token2022Cpi.transferChecks, Bool.and_eq_true, decide_eq_true_eq] at f
      exact f.1.2
    have separated := geometry.2.2
    change Token2022Cpi.apart (b.dataPtr src.val) 165 (b.dataPtr dst.val) 165 at separated
    have stable (i : Fin 7) (hi : i = src ∨ i = dst) (x : Ptr)
        (hx : inSpan (b.dataPtr i.val) 64 x ∨ inSpan (b.dataPtr i.val + 108) 1 x ∨
          (i = dst ∧ inSpan (b.dataPtr i.val + 72) 4 x)) : proposedMem x = sPrep.mem x := by
      apply propFrame
      have s0 := dpOff src 0 (by decide)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at s0
      have s64 := dpOff src 64 (by decide)
      change (b.dataPtr src.val + 64).toNat = (b.slotPtr src.val).toNat + 88 + 64 at s64
      have s72 := dpOff src 72 (by decide)
      change (b.dataPtr src.val + 72).toNat = (b.slotPtr src.val).toNat + 88 + 72 at s72
      have s121 := dpOff src 121 (by decide)
      change (b.dataPtr src.val + 121).toNat = (b.slotPtr src.val).toNat + 88 + 121 at s121
      have d0 := dpOff dst 0 (by decide)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at d0
      have d64 := dpOff dst 64 (by decide)
      change (b.dataPtr dst.val + 64).toNat = (b.slotPtr dst.val).toNat + 88 + 64 at d64
      have i0 := dpOff i 0 (by decide)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at i0
      have i72 := dpOff i 72 (by decide)
      change (b.dataPtr i.val + 72).toNat = (b.slotPtr i.val).toNat + 88 + 72 at i72
      have i108 := dpOff i 108 (by decide)
      change (b.dataPtr i.val + 108).toNat = (b.slotPtr i.val).toNat + 88 + 108 at i108
      unfold Token2022Cpi.apart at separated
      change ¬ (inSpan (b.dataPtr src.val + 64) 8 x ∨ inSpan (b.dataPtr dst.val + 64) 8 x ∨
        inSpan (b.dataPtr src.val + 72) 36 x ∨ inSpan (b.dataPtr src.val + 121) 8 x)
      change ¬ ((_ ≤ _ ∧ _ < _ + 8) ∨ (_ ≤ _ ∧ _ < _ + 8) ∨
        (_ ≤ _ ∧ _ < _ + 36) ∨ (_ ≤ _ ∧ _ < _ + 8))
      change (_ ≤ _ ∧ _ < _ + 64) ∨ (_ ≤ _ ∧ _ < _ + 1) ∨
        (i = dst ∧ (_ ≤ _ ∧ _ < _ + 4)) at hx
      rcases hx with hx | hx | ⟨eq, hx⟩
      · rcases hi with rfl | rfl
        all_goals omega
      · rcases hi with rfl | rfl
        all_goals omega
      · subst i
        omega
    have postData (i : Fin 7) (hi : i = src ∨ i = dst) (x : Ptr)
        (hx : inSpanNat (b.dataPtr i.val) 165 x) : post.mem x = proposedMem x := by
      have hd := dpOff i 0 (by decide)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at hd
      have wr : cpiMetaAllowsWrite sPrep.mem inv (tcInfo sA (if i = src then buf + 104 else buf + 216)
          (b.slotPtr i.val)) = true := by
        rcases hi with hs | ht
        · subst i
          simpa only [↓reduceIte] using cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ w0
        · subst i
          by_cases he : dst = src
          · rw [he]
            simpa only [↓reduceIte] using cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ w0
          · simpa only [he, ↓reduceIte] using cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ w2
      have own : memEq32 sPrep.mem (AccountView.ownerPtr (b.slotPtr i.val)) inv.progKeyPtr = true := by
        rcases hi with rfl | rfl
        · exact ownS
        · exact ownD
      have len : (tcInfo sA (if i = src then buf + 104 else buf + 216) (b.slotPtr i.val)).dataLen = 165 := by
        rcases hi with hs | ht
        · subst i
          exact lenS
        · subst i
          exact lenD
      have member : tcInfo sA (if i = src then buf + 104 else buf + 216) (b.slotPtr i.val) ∈ inv.infos := by
        rw [hInvInfos]
        rcases hi with rfl | rfl
        · simp
        · split
          · rename_i he
            simp [he]
          · simp
      have allowed := cpiAddrWritable_of_owned_data sPrep.mem proposedMem inv _ x member wr own
        (by rw [len]
            decide) (by rw [len]
                        decide) (by
          rw [len, UInt64.lt_iff_toNat_lt, u64_sub_toNat_noWrap (by exact hx.1)]
          change x.toNat - (b.dataPtr i.val).toNat < 165
          have lower := hx.1
          have upper := hx.2
          omega)
      rw [hMemPost x, cpiAddrWritable_mono_mode _ _ _ _ _ allowed]
      rfl
    have metadataPost (i : Fin 7) (hi : i = src ∨ i = dst) :
        accOwner post (b.slotPtr i.val) = (b.acct i).owner ∧
        post.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165 := by
      have bounds := infoOf i
      have ho := ownerPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
      have h80 := ptr_add (b := b.slotPtr i.val) ABI.accDataLenOffset 80 (by omega)
      have member : tcInfo sA (if i = src then buf + 104 else buf + 216) (b.slotPtr i.val) ∈ inv.infos := by
        rw [hInvInfos]
        rcases hi with hs | ht
        · subst i
          simp
        · subst i
          split
          · rename_i he
            simp [he]
          · simp
      have md := metadata _ member
      have ownerKeep : ∀ x, inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 32 x →
          post.mem x = s0.mem x := by
        intro x hx
        have hm := md.1 x hx
        have low : ACC_MEM_LO.toNat ≤ x.toNat := by
          exact Nat.le_trans bounds.1 (Nat.le_trans (by omega) hx.1)
        rw [hMemPost x, hm, ite_self]
        exact hPrepAbv x low
      have addr : b.slotPtr i.val + ABI.accLamportsOffset + 8 =
          b.slotPtr i.val + ABI.accDataLenOffset := by
        rw [u64_add_assoc]
        rfl
      have lengthKeep : ∀ x, inSpan (b.slotPtr i.val + ABI.accDataLenOffset) 8 x →
          post.mem x = s0.mem x := by
        intro x hx
        have hm := md.2.2 x (addr.symm ▸ hx)
        have low : ACC_MEM_LO.toNat ≤ x.toNat := by
          exact Nat.le_trans bounds.1 (Nat.le_trans (by omega) hx.1)
        rw [hMemPost x, hm, ite_self]
        exact hPrepAbv x low
      refine ⟨(readPubkey_eq_of_memEqRange (by omega) ownerKeep).trans (hdr i).2.1, ?_⟩
      rw [readU64_eq_of_memEqRange (by omega) lengthKeep, (hdr i).2.2.1, sizeOf i hi]
      rfl
    have readback (i : Fin 7) (hi : i = src ∨ i = dst) :
        Token2022AccountReadback b i mint sPrep.mem proposedMem
          (tcInfo sA (if i = src then buf + 104 else buf + 216) (b.slotPtr i.val)) post ∧
        (i = dst → ∀ a', (commitTx c metas signers post).accts (b.key i) = some a' →
          a'.splDelegateOpt = (b.acct i).splDelegateOpt) := by
      have sz := sizeOf i hi
      have hd := dpOff i 0 (by decide)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at hd
      have bounds := infoOf i
      have valid : SpanValid (b.dataPtr i.val) 165 := by
        constructor
        · exact Nat.le_trans (by decide) (Nat.le_trans bounds.1 (by omega))
        · change (b.dataPtr i.val).toNat + 165 < 2 ^ 64
          omega
      have writable : metaIsWritable metas (b.key i) = true := by
        rcases hi with rfl | rfl
        · exact srcWrite
        · exact dstWrite
      have rd := TxCommitFrame.readback_of_fields ⟨nd i, writable⟩ (metadataPost i hi).1
        ((congrArg UInt64.toNat (metadataPost i hi).2).trans sz.symm)
      let account := (commitTx c metas signers post).acctOrEmpty (b.key i)
      have bytes (k : Nat) (hk : k < 165) :
          byteArrayRead account.data k = proposedMem (b.dataPtr i.val + UInt64.ofNat k) := by
        have kn : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
        have kp := dpOff i k (by omega)
        rw [rd.data_eq, byteArrayRead_readByteArray _ _ _ _ (by omega)]
        exact postData i hi _ ⟨by omega, by omega⟩
      have same (k : Nat) (hk : k < 165)
          (keep : proposedMem (b.dataPtr i.val + UInt64.ofNat k) =
            sPrep.mem (b.dataPtr i.val + UInt64.ofNat k)) :
          byteArrayRead account.data k = byteArrayRead (b.acct i).data k :=
        (bytes k hk).trans (keep.trans (preBytes i hi k hk).symm)
      have fieldPrefix (k : Nat) (hk : k < 64) :
          byteArrayRead account.data k = byteArrayRead (b.acct i).data k := by
        apply same k (by omega)
        apply stable i hi _ (Or.inl ?_)
        have kn : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
        have kp := dpOff i k (by omega)
        change _ ≤ _ ∧ _ < _ + 64
        exact ⟨by omega, by omega⟩
      have mintEq : account.splMint = b.key mint :=
        (byteArrayReadPubkey_eq_of_bytes fun k hk => fieldPrefix (0 + k) (by omega)).trans (mintOf i hi)
      have ownerEq : account.splOwner = (b.acct i).splOwner :=
        byteArrayReadPubkey_eq_of_bytes fun k hk => fieldPrefix (32 + k) (by omega)
      have stateEq : account.splState = 1 := by
        rw [ChainAcct.splState, bytes 108 (by decide), show UInt64.ofNat 108 = 108 from rfl]
        have eq : proposedMem (b.dataPtr i.val + 108) = sPrep.mem (b.dataPtr i.val + 108) :=
          stable i hi _ (Or.inr (Or.inl ⟨Nat.le_refl _, by
            change _ < _ + 1
            omega⟩))
        rw [eq]
        rcases hi with rfl | rfl
        · exact stS
        · exact stD
      have amountPre : memReadU64 sPrep.mem (b.dataPtr i.val + 64) = (b.acct i).splAmount := by
        have read := rb_u64_of_mem (s := sPrep) (ba := (b.acct i).data)
          (p := b.dataPtr i.val) (sz := 165) (off := 64) (preBytes i hi) valid (by decide)
        exact (memReadU64_eq_readU64 sPrep _).trans read.symm
      have amountPost : account.splAmount = memReadU64 proposedMem (b.dataPtr i.val + 64) := by
        have read := rb_u64_of_mem (s := { mem := proposedMem }) (ba := account.data)
          (p := b.dataPtr i.val) (sz := 165) (off := 64) bytes valid (by decide)
        exact read.trans (memReadU64_eq_readU64 { mem := proposedMem } _).symm
      have delegateEq (keep : ∀ k : Nat, 72 ≤ k → k < 76 →
          proposedMem (b.dataPtr i.val + UInt64.ofNat k) =
            sPrep.mem (b.dataPtr i.val + UInt64.ofNat k)) :
          account.splDelegateOpt = (b.acct i).splDelegateOpt := by
        apply byteArrayReadU32_eq_of_bytes
        intro k hk
        exact same (72 + k) (by omega) (keep (72 + k) (by omega) (by omega))
      have destinationDelegate (eq : i = dst) : account.splDelegateOpt = (b.acct i).splDelegateOpt := by
        apply delegateEq
        intro k hlo hhi
        have kn : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
        have kp := dpOff i k (by omega)
        have p72 := dpOff i 72 (by decide)
        change (b.dataPtr i.val + 72).toNat = (b.slotPtr i.val).toNat + 88 + 72 at p72
        have within : inSpan (b.dataPtr i.val + 72) 4 (b.dataPtr i.val + UInt64.ofNat k) := by
          change (b.dataPtr i.val + 72).toNat ≤ (b.dataPtr i.val + UInt64.ofNat k).toNat ∧
            (b.dataPtr i.val + UInt64.ofNat k).toNat < (b.dataPtr i.val + 72).toNat + 4
          omega
        exact stable i hi _ (Or.inr (Or.inr ⟨eq, within⟩))
      have delegateZero (zero : (b.acct i).splDelegateOpt = 0) : account.splDelegateOpt = 0 := by
        rcases hi with hs | ht
        · subst i
          have preZero : memReadU32 sPrep.mem (b.dataPtr src.val + 72) = 0 := by
            have eq := rb_u32_of_mem (s := sPrep) (ba := (b.acct src).data)
              (p := b.dataPtr src.val) (sz := 165) (off := 72) (preBytes src (Or.inl rfl)) valid (by decide)
            exact (memReadU32_eq_readU32 sPrep _).trans (eq.symm.trans zero)
          have notDelegated : Token2022Cpi.delegated sPrep.mem
              (tcInfo sA (buf + 104) (b.slotPtr src.val))
              (tcInfo sA (buf + 160) (b.slotPtr mint.val))
              (tcInfo sA (buf + 272) (b.slotPtr auth.val)) = false := by
            change ((!Token2022Cpi.permanentDelegate sPrep.mem
                (tcInfo sA (buf + 160) (b.slotPtr mint.val))
                (tcInfo sA (buf + 272) (b.slotPtr auth.val)) &&
              (memReadU32 sPrep.mem (b.dataPtr src.val + 72) == 1)) &&
              memEq32 sPrep.mem (b.dataPtr src.val + 76) (AccountView.keyPtr (b.slotPtr auth.val))) = false
            rw [preZero, show ((0 : UInt32) == 1) = false from rfl, Bool.and_false, Bool.false_and]
          apply Eq.trans (delegateEq ?_) zero
          intro k hlo hhi
          rw [proposed]
          apply Token2022Cpi.applyPatches_frame
          intro patch member
          simp only [Token2022Cpi.transferPatches, notDelegated, Bool.false_eq_true, ↓reduceIte,
            List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at member
          have kn : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
          have kp := dpOff src k (by omega)
          have s64 := dpOff src 64 (by decide)
          change (b.dataPtr src.val + 64).toNat = (b.slotPtr src.val).toNat + 88 + 64 at s64
          have d64 := dpOff dst 64 (by decide)
          change (b.dataPtr dst.val + 64).toNat = (b.slotPtr dst.val).toNat + 88 + 64 at d64
          have d0 := dpOff dst 0 (by decide)
          simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at d0
          have s0 := dpOff src 0 (by decide)
          simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at s0
          unfold Token2022Cpi.apart at separated
          rcases member with rfl | rfl
          · change ¬ ((b.dataPtr src.val + 64).toNat ≤ (b.dataPtr src.val + UInt64.ofNat k).toNat ∧
              (b.dataPtr src.val + UInt64.ofNat k).toNat < (b.dataPtr src.val + 64).toNat + 8)
            omega
          · change ¬ ((b.dataPtr dst.val + 64).toNat ≤ (b.dataPtr src.val + UInt64.ofNat k).toNat ∧
              (b.dataPtr src.val + UInt64.ofNat k).toNat < (b.dataPtr dst.val + 64).toNat + 8)
            omega
        · subst i
          exact (destinationDelegate rfl).trans zero
      refine ⟨⟨sz, ownerOf i hi, mintOf i hi, amountPre,
        ⟨account, rd.lookup, rd.owner_eq, rd.data_size_eq.trans sz, mintEq, ownerEq, stateEq, delegateZero,
          amountPost, byteArrayReadU32_eq_of_bytes fun k hk => fieldPrefix (0 + k) (by omega)⟩⟩, ?_⟩
      intro eq a' found
      have sameAccount : a' = account := Option.some.inj (found.symm.trans rd.lookup)
      rw [sameAccount]
      exact destinationDelegate eq
    have source := (readback src (Or.inl rfl)).1
    have destination := (readback dst (Or.inr rfl)).1
    have source' : Token2022AccountReadback b src mint sPrep.mem proposedMem
        (tcInfo sA (buf + 104) (b.slotPtr src.val)) post := by
      simpa only [↓reduceIte] using source
    have ne : dst ≠ src := by
      intro eq
      rw [eq] at separated
      unfold Token2022Cpi.apart at separated
      omega
    have destination' : Token2022AccountReadback b dst mint sPrep.mem proposedMem
        (tcInfo sA (buf + 216) (b.slotPtr dst.val)) post := by
      simpa only [ne, ↓reduceIte] using destination
    refine ⟨⟨sPrep, post, buf, buf + 104, 4, signersPtr, if signersPtr == 0 then 0 else 1,
      inv, proposedMem, _, _, _, _, hPrepHand, rfl, hSys, hInvInfos, h22, hop, hamount, hHandCall,
      source', destination', (readback dst (Or.inr rfl)).2 rfl, ?_⟩⟩
    intro x hx hn
    have outside : ¬ Token2022TransferFootprint (b.slotPtr src.val) (b.slotPtr dst.val) x := by
      intro h
      apply hn
      exact Or.inr h
    have eq := propFrame x outside
    rw [hMemPost x, eq, ite_self]
    exact (hPrepAbv x hx).trans (pre x (by
      refine not_or.mpr ⟨?_, ?_⟩
      · exact Nat.not_lt.mpr (Nat.le_trans (by decide) hx)
      · exact fun h => hn (Or.inl h)))

/-- Recover the actual PDA-signed Token-2022 invocation and committed caller readbacks. -/
noncomputable def token2022TransferRun_of_signed
    (hp : CpiPolicyAgaveToken2022 pid hCpi)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7} (hsrcN : src.val ∉ [0, 1]) (hdstN : dst.val ∉ [0, 1])
    (hTok : b.key 6 = splToken2022ProgId) (_hNe22 : pid ≠ splToken2022ProgId)
    (srcSize : (b.acct src).data.size = 165) (dstSize : (b.acct dst).data.size = 165)
    (srcOwner : (b.acct src).owner = splToken2022ProgId)
    (dstOwner : (b.acct dst).owner = splToken2022ProgId)
    (srcMint : (b.acct src).splMint = b.key mint) (dstMint : (b.acct dst).splMint = b.key mint)
    (srcWrite : metaIsWritable metas (b.key src) = true)
    (dstWrite : metaIsWritable metas (b.key dst) = true)
    {amount : UInt64} {dec : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    {s0 post : SvmState}
    (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b [0, 1]))
    (hHand0 : s0.cpiHandler = hCpi) (_hCaller : s0.callerProgramId = pubkeyToBytes pid)
    (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec tagU32 keySeedPtr bump s0 = .ok () post) :
    Token2022TransferRun b src dst mint amount hCpi post := by
  classical
  apply Classical.choice
  as_aux_lemma =>
    rw [tcs_def] at run
    obtain ⟨a, s1, hAlloc, run⟩ := (bind_ok_iff ..).mp run
    have h104 : (104 : UInt64).toNat = 104 := rfl
    have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    obtain ⟨hA, hAHi, hs1⟩ := stackAlloc_ok (n := 104) (by decide) (by omega) hAlloc
    obtain ⟨_, s2, hW0, run⟩ := (bind_ok_iff ..).mp run
    have hs2 := storeU64_ok_elim hW0
    obtain ⟨_, s3, hW1, run⟩ := (bind_ok_iff ..).mp run
    have hs3 := storeU64_ok_elim hW1
    obtain ⟨_, s4, hW2, run⟩ := (bind_ok_iff ..).mp run
    have hs4 := storeU64_ok_elim hW2
    obtain ⟨_, sA0, hW3, run⟩ := (bind_ok_iff ..).mp run
    have hsA0 := storeU64_ok_elim hW3
    have ha32 := ptr_add (b := a) 32 32 (by omega)
    rw [show a + 40 = a + 32 + 8 from (by
          rw [u64_add_assoc]
          rfl),
      show a + 88 = a + 32 + 56 from (by
          rw [u64_add_assoc]
          rfl)] at run
    obtain ⟨sA, hASp, hAH, hAC, _, _, hAPriv, hPdaBuf, hPdaOut, hExec⟩ := pda3_stores_bind_ok (by omega) run
    have hsA0Eq : sA0 = writePubkey s1 a
        ⟨b.slotPtr src.val, b.slotPtr mint.val, b.slotPtr dst.val, b.slotPtr auth.val⟩ := by
      rw [hsA0, hs4, hs3, hs2, u64_add_0]
      rfl
    have hS4 := store4_u64_spec (a := a) (v0 := b.slotPtr src.val) (v1 := b.slotPtr mint.val)
      (v2 := b.slotPtr dst.val) (v3 := b.slotPtr auth.val) (s := s1) (by omega)
    have hAOut : ∀ x, ¬ inSpanNat a 104 x → sA.mem x = s0.mem x := fun x hx => by
      rw [hPdaOut x (fun hin => hx ⟨by
            unfold inSpanNat at hin
            omega, by
            unfold inSpanNat at hin
            omega⟩),
        hsA0Eq, hS4.2.2.2.2 x (fun hin => hx ⟨hin.1, by
            unfold inSpanNat at hin
            omega⟩), hs1]
    have hAbvA := stack_preserves_above_accLo (by omega) hAOut
    have hEq0 : ∀ p, p.toNat + 8 ≤ a.toNat + 32 → sA.readU64 p = sA0.readU64 p := fun p hp =>
      readU64_eq_of_memEqRange (by omega) fun x hx =>
        hPdaOut x (fun hin => by
            unfold inSpan at hx
            unfold inSpanNat at hin
            have : (8 : UInt64).toNat = 8 := rfl
            omega)
    have hAEqState : sA.cpiHandler = s0.cpiHandler ∧ sA.callerProgramId = s0.callerProgramId ∧
        sA.callerSlotPrivileges = s0.callerSlotPrivileges ∧ sA.stackSp = a := by
      rw [hAH, hAC, hAPriv, hASp, hsA0Eq, hs1]
      exact ⟨rfl, rfl, rfl, rfl⟩
    let signersPtr : Ptr := a + 88
    rw [show a + 32 + 56 = a + 88 from (by
      rw [u64_add_assoc]
      rfl)] at hExec
    have hAH := hAEqState.1
    have hAC := hAEqState.2.1
    have hAPriv := hAEqState.2.2.1
    have hASp := hAEqState.2.2.2
    have hALo : 344 ≤ a.toNat := by omega
    have hAHi : a.toNat ≤ STACK_MEM_HI.toNat := by omega
    have hA0 : sA.readU64 a = b.slotPtr src.val := by
      rw [hEq0 a (by omega), hsA0Eq]
      exact hS4.1
    have hA1 : sA.readU64 (a + 8) = b.slotPtr mint.val := by
      rw [hEq0 _ (by
        rw [ptr_add 8 8 (by omega)]
        omega), hsA0Eq]
      exact hS4.2.1
    have hA2 : sA.readU64 (a + 16) = b.slotPtr dst.val := by
      rw [hEq0 _ (by
        rw [ptr_add 16 16 (by omega)]
        omega), hsA0Eq]
      exact hS4.2.2.1
    have hA3 : sA.readU64 (a + 24) = b.slotPtr auth.val := by
      rw [hEq0 _ (by
        rw [ptr_add 24 24 (by omega)]
        omega), hsA0Eq]
      exact hS4.2.2.2.1
    have hTok22 : accKey s0 (b.slotPtr 6) = splToken2022ProgId :=
      (b.slot_hdr_info_of_unchanged (nd 6) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd 6))).1.trans hTok
    have infoOf (i : Fin 7) := b.slot_info (nd i)
    have hTok := infoOf 6
    have h6v : (6 : Fin 7).val = 6 := rfl
    rw [h6v] at hTok
    have hSrc := infoOf src
    have hDst := infoOf dst
    have hMint := infoOf mint
    have hAuth := infoOf auth
    dsimp only at hTok hSrc hDst hMint hAuth
    have hdrU (i : Fin 7) := b.hdr_unchanged_of_inDirtyDataSlots pre (nd i)
    have hdr (i : Fin 7) := b.slot_hdr_info_of_unchanged (nd i) (hdrU i)
    unfold mirrorExecTransferChecked at hExec
    obtain ⟨v0, sL0, hL0, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨rfl, hsL0⟩ := loadU64_ok_elim hL0
    obtain ⟨v1, sL1, hL1, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨rfl, hsL1⟩ := loadU64_ok_elim hL1
    obtain ⟨v2, sL2, hL2, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨rfl, hsL2⟩ := loadU64_ok_elim hL2
    obtain ⟨v3, sL3, hL3, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨rfl, hsL3⟩ := loadU64_ok_elim hL3
    rw [hsL3, hsL2, hsL1, hsL0, u64_add_0, hA0, hA1, hA2, hA3] at hExec
    obtain ⟨buf, s1, hAlloc, hExec⟩ := (bind_ok_iff ..).mp hExec
    have ⟨hBufEq, hBufHi, hs1Eq⟩ := stackAlloc_ok (n := 344) (by decide) (hASp ▸ hALo) hAlloc
    obtain ⟨_, sD0, hD0, hExec⟩ := (bind_ok_iff ..).mp hExec
    have hsD0 := storeU8_ok_elim hD0
    obtain ⟨_, sD1, hD1, hExec⟩ := (bind_ok_iff ..).mp hExec
    have hsD1 := storeU64_ok_elim hD1
    obtain ⟨_, sD2, hD2, hExec⟩ := (bind_ok_iff ..).mp hExec
    have hsD2 := storeU8_ok_elim hD2
    obtain ⟨_, sM0, hM0, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨_, sM1, hM1, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨_, sM2, hM2, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨_, sM3, hM3, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨_, sI0, hI0, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨_, sI1, hI1, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨_, sI2, hI2, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨_, sI3, hI3, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨_, sPrep, hIx, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨rc, post', hSys, hReq⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨hRc0, hEqPost⟩ := require_ok_elim hReq
    subst hEqPost
    have hRcEq : rc = 0 := beq_iff_eq.mp hRc0
    subst hRcEq
    simp only [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, show (40 : UInt64) + 32 = 72 from rfl,
      show (40 : UInt64) + 48 = 88 from rfl, show (104 : UInt64) + 56 = 160 from rfl,
      show (104 : UInt64) + 112 = 216 from rfl, show (104 : UInt64) + 168 = 272 from rfl] at hM1 hM2 hM3 hI1 hI2 hI3
    have hBufNW : buf.toNat + 344 ≤ STACK_MEM_HI.toNat := by
      have h344 : (344 : UInt64).toNat = 344 := rfl
      rw [← h344, hBufHi, hASp]
      exact hAHi
    have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have h56 : (56 : UInt64).toNat = 56 := rfl
    have h72 : (72 : UInt64).toNat = 72 := rfl
    have h80 : (80 : UInt64).toNat = 80 := rfl
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have h104 : (104 : UInt64).toNat = 104 := rfl
    have h160 : (160 : UInt64).toNat = 160 := rfl
    have h216 : (216 : UInt64).toNat = 216 := rfl
    have h272 : (272 : UInt64).toNat = 272 := rfl
    have h72Off : ABI.accLamportsOffset.toNat = 72 := rfl
    have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
    have h40Off : ABI.accOwnerOffset.toNat = 40 := rfl
    have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hMaxPad : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    have hP : ∀ c : UInt64, c.toNat ≤ 344 → (buf + c).toNat = buf.toNat + c.toNat :=
      fun c hc => u64_add_toNat_noWrap (by omega)
    have h328 := ptr_add (b := buf) 328 328 (by omega)
    have h329 : (buf + 328 + 1).toNat = buf.toNat + 329 := by rw [ptr_add 1 1 (by omega), h328]
    have h337 : (buf + 328 + 9).toNat = buf.toNat + 337 := by rw [ptr_add 9 9 (by omega), h328]
    have hWData : ∀ x, ¬ inSpanNat (buf + 328) 10 x → sD2.mem x = sA.mem x := fun x hx => by
      rw [hsD2, hsD1, hsD0, hs1Eq, u64_add_0,
        mem_writeU8_ne _ _ x _ (fun h => hx ⟨by
            rw [h, h337]
            omega, by
            rw [h, h337]
            omega⟩),
        mem_writeU64_outside_span _ _ x _ (by omega)
          (fun hin => hx ⟨by
              have := hin.1
              omega, by
              have := hin.2
              have : (8 : UInt64).toNat = 8 := rfl
              omega⟩),
        mem_writeU8_ne _ _ x _ (fun h => hx ⟨by
            rw [h]
            omega, by
            rw [h]
            omega⟩)]
    have hS_M0 := writeMeta_ok_spec _ _ _ _ _ _ (by
      rw [ptr_add 40 40 (by omega)]
      omega) hM0
    have hS_M1 := writeMeta_ok_spec _ _ _ _ _ _ (by
      rw [ptr_add 56 56 (by omega)]
      omega) hM1
    have hS_M2 := writeMeta_ok_spec _ _ _ _ _ _ (by
      rw [ptr_add 72 72 (by omega)]
      omega) hM2
    have hS_M3 := writeMeta_ok_spec _ _ _ _ _ _ (by
      rw [ptr_add 88 88 (by omega)]
      omega) hM3
    have hS_I0 := writeAccountInfo_ok_spec _ _ _ _ (by
      rw [ptr_add 104 104 (by omega)]
      omega) hI0
    have hS_I1 := writeAccountInfo_ok_spec _ _ _ _ (by
      rw [ptr_add 160 160 (by omega)]
      omega) hI1
    have hS_I2 := writeAccountInfo_ok_spec _ _ _ _ (by
      rw [ptr_add 216 216 (by omega)]
      omega) hI2
    have hS_I3 := writeAccountInfo_ok_spec _ _ _ _ (by
      rw [ptr_add 272 272 (by omega)]
      omega) hI3
    have hS_Ix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hIx
    have hSub : ∀ (c : UInt64) (len : Nat) (x : UInt64), c.toNat + len ≤ 344 →
        ¬ inSpanNat buf 344 x → ¬ inSpanNat (buf + c) len x :=
      fun c len x hcl hx hin => hx ⟨by
          have := hin.1
          rw [hP c (by omega)] at this
          omega, by
          have := hin.2
          rw [hP c (by omega)] at this
          omega⟩
    have hPrepOut : ∀ x, ¬ inSpanNat buf 344 x → sPrep.mem x = sA.mem x := fun x hx => by
      rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => hx ⟨hin.1, by
          unfold inSpanNat at hin
          omega⟩),
        hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hSub 272 51 x (by decide) hx),
        hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hSub 216 51 x (by decide) hx),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hSub 160 51 x (by decide) hx),
        hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hSub 104 51 x (by decide) hx),
        hS_M3.2.2.2.2.2.2.2 x (hSub 88 10 x (by decide) hx),
        hS_M2.2.2.2.2.2.2.2 x (hSub 72 10 x (by decide) hx),
        hS_M1.2.2.2.2.2.2.2 x (hSub 56 10 x (by decide) hx),
        hS_M0.2.2.2.2.2.2.2 x (hSub 40 10 x (by decide) hx),
        hWData x (hSub 328 10 x (by decide) hx)]
    have hAboveEq := stack_preserves_above_accLo hBufNW hPrepOut
    have hPrepAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x :=
      fun x hx => (hAboveEq x hx).trans (hAbvA x hx)
    have hStepAbv : ∀ (st1 st2 : SvmState) (c : UInt64) (len : Nat), c.toNat + len ≤ 344 →
        (∀ x, ¬ inSpanNat (buf + c) len x → st2.mem x = st1.mem x) →
        (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → st1.mem x = sA.mem x) →
        (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → st2.mem x = sA.mem x) := fun st1 st2 c len hcl h1 h2 x hx => by
      rw [h1 x fun hin => by
      unfold inSpanNat at hin
      rw [hP c (by omega)] at hin
      omega]
      exact h2 x hx
    have hAbvM3 := hStepAbv _ _ 88 10 (by decide) hS_M3.2.2.2.2.2.2.2
      (hStepAbv _ _ 72 10 (by decide) hS_M2.2.2.2.2.2.2.2
        (hStepAbv _ _ 56 10 (by decide) hS_M1.2.2.2.2.2.2.2
          (hStepAbv _ _ 40 10 (by decide) hS_M0.2.2.2.2.2.2.2 (stack_preserves_above_accLo (by omega) hWData))))
    have hAbvI0 := hStepAbv _ _ 104 51 (by decide) hS_I0.2.2.2.2.2.2.2.2.2.2.2 hAbvM3
    have hAbvI1 := hStepAbv _ _ 160 51 (by decide) hS_I1.2.2.2.2.2.2.2.2.2.2.2 hAbvI0
    have hAbvI2 := hStepAbv _ _ 216 51 (by decide) hS_I2.2.2.2.2.2.2.2.2.2.2.2 hAbvI1
    have hRS0 := accHeader_eq_of_above hSrc.1 (by omega) hAbvM3
    have hRS1 := accHeader_eq_of_above hMint.1 (by omega) hAbvI0
    have hRS2 := accHeader_eq_of_above hDst.1 (by omega) hAbvI1
    have hRS3 := accHeader_eq_of_above hAuth.1 (by omega) hAbvI2
    have hRSub : ∀ (c1 : UInt64) (l1 : Nat) (c2 : UInt64) (l2 : Nat), c1.toNat + l1 ≤ 344 →
        c2.toNat + l2 ≤ 344 → (c1.toNat + l1 ≤ c2.toNat ∨ c2.toNat + l2 ≤ c1.toNat) →
        ∀ x, inSpanNat (buf + c1) l1 x → ¬ inSpanNat (buf + c2) l2 x :=
      fun c1 l1 c2 l2 h1 h2 hd x hx hin => by
        unfold inSpanNat at hx hin
        rw [hP c1 (by omega)] at hx
        rw [hP c2 (by omega)] at hin
        omega
    have hInfo0 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI0) (s0 := sA) (ptr := buf + 104)
      (acc := b.slotPtr src.val) (by
        rw [ptr_add 104 104 (by omega)]
        omega)
      (fun x hx => by
        rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
            unfold inSpanNat at hx hin
            rw [ptr_add 104 104 (by omega)] at hx
            omega),
          hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 272 51 (by decide) (by decide) (by decide) x hx),
          hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 216 51 (by decide) (by decide) (by decide) x hx),
          hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 160 51 (by decide) (by decide) (by decide) x hx)])
      hS_I0.2.2.2.2.1 hS_I0.2.2.2.2.2.1 (hS_I0.2.2.2.2.2.2.1.trans hRS0.1) hS_I0.2.2.2.2.2.2.2.1
      hS_I0.2.2.2.2.2.2.2.2.1 (hS_I0.2.2.2.2.2.2.2.2.2.1.trans hRS0.2.1)
      (hS_I0.2.2.2.2.2.2.2.2.2.2.1.trans hRS0.2.2)
    have hInfo1 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI1) (s0 := sA) (ptr := buf + 160)
      (acc := b.slotPtr mint.val) (by
        rw [ptr_add 160 160 (by omega)]
        omega)
      (fun x hx => by
        rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
            unfold inSpanNat at hx hin
            rw [ptr_add 160 160 (by omega)] at hx
            omega),
          hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 160 51 272 51 (by decide) (by decide) (by decide) x hx),
          hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 160 51 216 51 (by decide) (by decide) (by decide) x hx)])
      hS_I1.2.2.2.2.1 hS_I1.2.2.2.2.2.1 (hS_I1.2.2.2.2.2.2.1.trans hRS1.1) hS_I1.2.2.2.2.2.2.2.1
      hS_I1.2.2.2.2.2.2.2.2.1 (hS_I1.2.2.2.2.2.2.2.2.2.1.trans hRS1.2.1)
      (hS_I1.2.2.2.2.2.2.2.2.2.2.1.trans hRS1.2.2)
    have hInfo2 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI2) (s0 := sA) (ptr := buf + 216)
      (acc := b.slotPtr dst.val) (by
        rw [ptr_add 216 216 (by omega)]
        omega)
      (fun x hx => by
        rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
            unfold inSpanNat at hx hin
            rw [ptr_add 216 216 (by omega)] at hx
            omega),
          hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 216 51 272 51 (by decide) (by decide) (by decide) x hx)])
      hS_I2.2.2.2.2.1 hS_I2.2.2.2.2.2.1 (hS_I2.2.2.2.2.2.2.1.trans hRS2.1) hS_I2.2.2.2.2.2.2.2.1
      hS_I2.2.2.2.2.2.2.2.2.1 (hS_I2.2.2.2.2.2.2.2.2.2.1.trans hRS2.2.1)
      (hS_I2.2.2.2.2.2.2.2.2.2.2.1.trans hRS2.2.2)
    have hInfo3 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI3) (s0 := sA) (ptr := buf + 272)
      (acc := b.slotPtr auth.val) (by
        rw [ptr_add 272 272 (by omega)]
        omega)
      (fun x hx => hS_Ix.2.2.2.2.2.2.2.2.2 x
        (fun hin => by
            unfold inSpanNat at hx hin
            rw [ptr_add 272 272 (by omega)] at hx
            omega))
      hS_I3.2.2.2.2.1 hS_I3.2.2.2.2.2.1 (hS_I3.2.2.2.2.2.2.1.trans hRS3.1) hS_I3.2.2.2.2.2.2.2.1
      hS_I3.2.2.2.2.2.2.2.2.1 (hS_I3.2.2.2.2.2.2.2.2.2.1.trans hRS3.2.1)
      (hS_I3.2.2.2.2.2.2.2.2.2.2.1.trans hRS3.2.2)
    obtain ⟨_, _, hPrivOk, proposedMem, hHandCall, hSpPost, hHandPost, hCallerPost, _, hMemPost, _, _⟩ :=
      sysInvokeSignedC_ok0_elim buf (buf + 104) 4 signersPtr (if signersPtr == 0 then 0 else 1) sPrep post hSys
    have hPrepSp : sPrep.stackSp = buf := by
      rw [hS_Ix.1, hS_I3.1, hS_I2.1, hS_I1.1, hS_I0.1, hS_M3.1, hS_M2.1, hS_M1.1, hS_M0.1, hsD2, hsD1, hsD0, hs1Eq]
      rfl
    have hD2_st : sD2.cpiHandler = sA.cpiHandler ∧ sD2.callerProgramId = sA.callerProgramId ∧
        sD2.callerSlotPrivileges = sA.callerSlotPrivileges := by
      rw [hsD2, hsD1, hsD0, hs1Eq]
      exact ⟨rfl, rfl, rfl⟩
    have hPrepHand : sPrep.cpiHandler = hCpi := by
      rw [hS_Ix.2.1, hS_I3.2.1, hS_I2.2.1, hS_I1.2.1, hS_I0.2.1, hS_M3.2.1, hS_M2.2.1, hS_M1.2.1, hS_M0.2.1,
        hD2_st.1, hAH, hHand0]
    have hPrepCaller : sPrep.callerProgramId = s0.callerProgramId := by
      rw [hS_Ix.2.2.1, hS_I3.2.2.1, hS_I2.2.2.1, hS_I1.2.2.1, hS_I0.2.2.1, hS_M3.2.2.1, hS_M2.2.2.1, hS_M1.2.2.1,
        hS_M0.2.2.1, hD2_st.2.1, hAC]
    have hPrepPriv : sPrep.callerSlotPrivileges = s0.callerSlotPrivileges := by
      rw [writeInstruction_callerSlotPrivileges hIx, writeAccountInfo_callerSlotPrivileges hI3,
        writeAccountInfo_callerSlotPrivileges hI2, writeAccountInfo_callerSlotPrivileges hI1,
        writeAccountInfo_callerSlotPrivileges hI0, writeMeta_callerSlotPrivileges hM3,
        writeMeta_callerSlotPrivileges hM2, writeMeta_callerSlotPrivileges hM1,
        writeMeta_callerSlotPrivileges hM0, hD2_st.2.2, hAPriv]
    rw [hPrepHand] at hHandCall
    let inv := decodeCpiInvocation sPrep.mem buf (buf + 104) 4 signersPtr (if signersPtr == 0 then 0 else 1)
      sPrep.callerProgramId sPrep.txDataAllocated sPrep.callerSlotPrivileges
    have hInvProg : inv.progKeyPtr = AccountView.keyPtr (b.slotPtr 6) := hS_Ix.2.2.2.2.1
    have hInvMetasPtr : inv.metasPtr = buf + 40 := hS_Ix.2.2.2.2.2.1
    have hInvMetasLen : inv.metasLen = 4 := hS_Ix.2.2.2.2.2.2.1
    have hInvInfos : inv.infos = [tcInfo sA (buf + 104) (b.slotPtr src.val),
        tcInfo sA (buf + 160) (b.slotPtr mint.val), tcInfo sA (buf + 216) (b.slotPtr dst.val),
        tcInfo sA (buf + 272) (b.slotPtr auth.val)] := by
      show decodeCpiInfos sPrep.mem (buf + 104) 4 = _
      unfold decodeCpiInfos
      rw [hInfo0, show buf + 104 + 56 = buf + 160 by
      rw [u64_add_assoc]
      rfl]
      unfold decodeCpiInfos
      rw [hInfo1, show buf + 160 + 56 = buf + 216 by
      rw [u64_add_assoc]
      rfl]
      unfold decodeCpiInfos
      rw [hInfo2, show buf + 216 + 56 = buf + 272 by
      rw [u64_add_assoc]
      rfl]
      unfold decodeCpiInfos
      rw [hInfo3]
      rfl
    have hProgKey22 : readPubkey sPrep inv.progKeyPtr = splToken2022ProgId := by
      rw [hInvProg]
      have hkp := keyPtr_toNat_of_lt (a := b.slotPtr 6) (by omega)
      exact (readPubkey_eq_of_memEqRange (by omega) fun x hx =>
        hPrepAbv x (by
            unfold inSpan at hx
            omega)).trans hTok22
    have hDataEq : ∀ x, inSpanNat (buf + 328) 10 x → sPrep.mem x = sD2.mem x := fun x hx => by
      rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
            unfold inSpanNat at hx hin
            omega),
        hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 272 51 (by decide) (by decide) (by decide) x hx),
        hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 216 51 (by decide) (by decide) (by decide) x hx),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 160 51 (by decide) (by decide) (by decide) x hx),
        hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 104 51 (by decide) (by decide) (by decide) x hx),
        hS_M3.2.2.2.2.2.2.2 x (hRSub 328 10 88 10 (by decide) (by decide) (by decide) x hx),
        hS_M2.2.2.2.2.2.2.2 x (hRSub 328 10 72 10 (by decide) (by decide) (by decide) x hx),
        hS_M1.2.2.2.2.2.2.2 x (hRSub 328 10 56 10 (by decide) (by decide) (by decide) x hx),
        hS_M0.2.2.2.2.2.2.2 x (hRSub 328 10 40 10 (by decide) (by decide) (by decide) x hx)]
    have hOp12 : sPrep.mem (buf + 328) = 12 := by
      rw [hDataEq _ ⟨Nat.le_refl _, by omega⟩, hsD2, hsD1, hsD0, u64_add_0,
        mem_writeU8_ne _ _ _ _ (fun h => by
          have := congrArg UInt64.toNat h
          omega),
        mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => by
          unfold inSpan at hin
          omega), mem_writeU8_same]
    have hAmt : memReadU64 sPrep.mem (buf + 328 + 1) = amount := by
      rw [memReadU64_eq_readU64, readU64_eq_of_memEqRange (s1 := sPrep) (s2 := sD1) (by omega) (fun x hx => by
        unfold inSpan at hx
        have : (8 : UInt64).toNat = 8 := rfl
        rw [hDataEq x ⟨by omega, by omega⟩, hsD2, mem_writeU8_ne _ _ x _ (fun h => by
          subst h
          omega)]),
        hsD1, SvmState.readU64_writeU64_same]
    have h22 : isToken2022Inv sPrep.mem inv :=
      (isProgInv_iff_readPubkey splToken2022ProgId sPrep inv).mpr hProgKey22
    have hop : sPrep.mem inv.dataPtr = 12 := by
      rw [show inv.dataPtr = buf + 328 from hS_Ix.2.2.2.2.2.2.2.1]
      exact hOp12
    have hamount : memReadU64 sPrep.mem (inv.dataPtr + 1) = amount := by
      rw [show inv.dataPtr = buf + 328 from hS_Ix.2.2.2.2.2.2.2.1]
      exact hAmt
    have canonical := cpiPolicyAgaveToken2022_agree hp _ _ _ h22 hHandCall
    obtain ⟨si, mi, di, ai, infos, checks, proposed, funded, room, debit, credit,
      patchFrame, metadata, calleePrefix⟩ := token2022_transferChecked_effect h22 hop canonical
    clear funded room debit credit calleePrefix
    rw [hInvInfos] at infos
    simp only [List.cons.injEq, and_true] at infos
    obtain ⟨rfl, rfl, rfl, rfl⟩ := infos
    have fields := checks
    simp only [Token2022Cpi.transferChecks, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fields
    simp only [and_assoc] at fields
    obtain ⟨_, _, _, _, _, _, _, w0, w2, _, ownS, ownD, lenS, lenD, stS, stD, rest⟩ := fields
    clear rest
    have sizeOf (i : Fin 7) (hi : i = src ∨ i = dst) : (b.acct i).data.size = 165 := by
      rcases hi with rfl | rfl
      · exact srcSize
      · exact dstSize
    have ownerOf (i : Fin 7) (hi : i = src ∨ i = dst) : (b.acct i).owner = splToken2022ProgId := by
      rcases hi with rfl | rfl
      · exact srcOwner
      · exact dstOwner
    have mintOf (i : Fin 7) (hi : i = src ∨ i = dst) : (b.acct i).splMint = b.key mint := by
      rcases hi with rfl | rfl
      · exact srcMint
      · exact dstMint
    have cleanOf (i : Fin 7) (hi : i = src ∨ i = dst) : i.val ∉ [0, 1] := by
      rcases hi with rfl | rfl
      · exact hsrcN
      · exact hdstN
    have dpOff (i : Fin 7) (k : Nat) (hk : k ≤ 165) :
        (b.dataPtr i.val + UInt64.ofNat k).toNat = (b.slotPtr i.val).toNat + 88 + k := by
      have hi := infoOf i
      have hd := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
      change (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 at hd
      rw [u64_add_ofNat_toNat_noWrap (by omega), hd]
    have beforeData (i : Fin 7) (hi : i = src ∨ i = dst) (x : Ptr)
        (hx : inSpanNat (b.dataPtr i.val) 165 x) : sPrep.mem x = b.sPre.mem x := by
      have bounds := infoOf i
      have hd := dpOff i 0 (by decide)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at hd
      have h80 := ptr_add (b := b.slotPtr i.val) ABI.accDataLenOffset 80 (by omega)
      unfold inSpanNat at hx
      exact (hPrepAbv x (by omega)).trans
        (dirty01_preserves_tokSlot b nd (cleanOf i hi) pre (by decide) x (Or.inr ⟨by omega, by
          rw [sizeOf i hi]
          omega⟩))
    have preBytes (i : Fin 7) (hi : i = src ∨ i = dst) (k : Nat) (hk : k < 165) :
        byteArrayRead (b.acct i).data k = sPrep.mem (b.dataPtr i.val + UInt64.ofNat k) := by
      have kn : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
      have kp := dpOff i k (by omega)
      have hd := dpOff i 0 (by decide)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at hd
      have fit : k < (b.acct i).data.size := by
        rw [sizeOf i hi]
        exact hk
      have equal := (ConstructiveChainAuto.slotFacts b i.isLt (nd i)).data k fit
      change b.sPre.mem (b.dataPtr i.val + UInt64.ofNat k) = _ at equal
      exact equal.symm.trans (beforeData i hi _ ⟨by omega, by omega⟩).symm
    have propFrame (x : Ptr) (hx : ¬ Token2022TransferFootprint (b.slotPtr src.val) (b.slotPtr dst.val) x) :
        proposedMem x = sPrep.mem x := by
      apply patchFrame
      intro patch member
      unfold Token2022Cpi.transferPatches at member
      dsimp only at member
      split at member
      · split at member
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with (rfl | rfl) | (rfl | rfl)
          · exact fun h => hx (Or.inl h)
          · exact fun h => hx (Or.inr (Or.inl h))
          · exact fun h => hx (Or.inr (Or.inr (Or.inr h)))
          · exact fun h => hx (Or.inr (Or.inr (Or.inl h)))
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with (rfl | rfl) | rfl
          · exact fun h => hx (Or.inl h)
          · exact fun h => hx (Or.inr (Or.inl h))
          · exact fun h => hx (Or.inr (Or.inr (Or.inr h)))
      · simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact fun h => hx (Or.inl h)
        · exact fun h => hx (Or.inr (Or.inl h))
    have geometry : Token2022Cpi.transferGeometry
        (tcInfo sA (buf + 104) (b.slotPtr src.val)) (tcInfo sA (buf + 216) (b.slotPtr dst.val)) := by
      have f := checks
      simp only [Token2022Cpi.transferChecks, Bool.and_eq_true, decide_eq_true_eq] at f
      exact f.1.2
    have separated := geometry.2.2
    change Token2022Cpi.apart (b.dataPtr src.val) 165 (b.dataPtr dst.val) 165 at separated
    have stable (i : Fin 7) (hi : i = src ∨ i = dst) (x : Ptr)
        (hx : inSpan (b.dataPtr i.val) 64 x ∨ inSpan (b.dataPtr i.val + 108) 1 x ∨
          (i = dst ∧ inSpan (b.dataPtr i.val + 72) 4 x)) : proposedMem x = sPrep.mem x := by
      apply propFrame
      have s0 := dpOff src 0 (by decide)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at s0
      have s64 := dpOff src 64 (by decide)
      change (b.dataPtr src.val + 64).toNat = (b.slotPtr src.val).toNat + 88 + 64 at s64
      have s72 := dpOff src 72 (by decide)
      change (b.dataPtr src.val + 72).toNat = (b.slotPtr src.val).toNat + 88 + 72 at s72
      have s121 := dpOff src 121 (by decide)
      change (b.dataPtr src.val + 121).toNat = (b.slotPtr src.val).toNat + 88 + 121 at s121
      have d0 := dpOff dst 0 (by decide)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at d0
      have d64 := dpOff dst 64 (by decide)
      change (b.dataPtr dst.val + 64).toNat = (b.slotPtr dst.val).toNat + 88 + 64 at d64
      have i0 := dpOff i 0 (by decide)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at i0
      have i72 := dpOff i 72 (by decide)
      change (b.dataPtr i.val + 72).toNat = (b.slotPtr i.val).toNat + 88 + 72 at i72
      have i108 := dpOff i 108 (by decide)
      change (b.dataPtr i.val + 108).toNat = (b.slotPtr i.val).toNat + 88 + 108 at i108
      unfold Token2022Cpi.apart at separated
      change ¬ (inSpan (b.dataPtr src.val + 64) 8 x ∨ inSpan (b.dataPtr dst.val + 64) 8 x ∨
        inSpan (b.dataPtr src.val + 72) 36 x ∨ inSpan (b.dataPtr src.val + 121) 8 x)
      change ¬ ((_ ≤ _ ∧ _ < _ + 8) ∨ (_ ≤ _ ∧ _ < _ + 8) ∨
        (_ ≤ _ ∧ _ < _ + 36) ∨ (_ ≤ _ ∧ _ < _ + 8))
      change (_ ≤ _ ∧ _ < _ + 64) ∨ (_ ≤ _ ∧ _ < _ + 1) ∨
        (i = dst ∧ (_ ≤ _ ∧ _ < _ + 4)) at hx
      rcases hx with hx | hx | ⟨eq, hx⟩
      · rcases hi with rfl | rfl
        all_goals omega
      · rcases hi with rfl | rfl
        all_goals omega
      · subst i
        omega
    have postData (i : Fin 7) (hi : i = src ∨ i = dst) (x : Ptr)
        (hx : inSpanNat (b.dataPtr i.val) 165 x) : post.mem x = proposedMem x := by
      have hd := dpOff i 0 (by decide)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at hd
      have wr : cpiMetaAllowsWrite sPrep.mem inv (tcInfo sA (if i = src then buf + 104 else buf + 216)
          (b.slotPtr i.val)) = true := by
        rcases hi with hs | ht
        · subst i
          simpa only [↓reduceIte] using cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ w0
        · subst i
          by_cases he : dst = src
          · rw [he]
            simpa only [↓reduceIte] using cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ w0
          · simpa only [he, ↓reduceIte] using cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ w2
      have own : memEq32 sPrep.mem (AccountView.ownerPtr (b.slotPtr i.val)) inv.progKeyPtr = true := by
        rcases hi with rfl | rfl
        · exact ownS
        · exact ownD
      have len : (tcInfo sA (if i = src then buf + 104 else buf + 216) (b.slotPtr i.val)).dataLen = 165 := by
        rcases hi with hs | ht
        · subst i
          exact lenS
        · subst i
          exact lenD
      have member : tcInfo sA (if i = src then buf + 104 else buf + 216) (b.slotPtr i.val) ∈ inv.infos := by
        rw [hInvInfos]
        rcases hi with rfl | rfl
        · simp
        · split
          · rename_i he
            simp [he]
          · simp
      have allowed := cpiAddrWritable_of_owned_data sPrep.mem proposedMem inv _ x member wr own
        (by rw [len]
            decide) (by rw [len]
                        decide) (by
          rw [len, UInt64.lt_iff_toNat_lt, u64_sub_toNat_noWrap (by exact hx.1)]
          change x.toNat - (b.dataPtr i.val).toNat < 165
          have lower := hx.1
          have upper := hx.2
          omega)
      rw [hMemPost x, cpiAddrWritable_mono_mode _ _ _ _ _ allowed]
      rfl
    have metadataPost (i : Fin 7) (hi : i = src ∨ i = dst) :
        accOwner post (b.slotPtr i.val) = (b.acct i).owner ∧
        post.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165 := by
      have bounds := infoOf i
      have ho := ownerPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
      have h80 := ptr_add (b := b.slotPtr i.val) ABI.accDataLenOffset 80 (by omega)
      have member : tcInfo sA (if i = src then buf + 104 else buf + 216) (b.slotPtr i.val) ∈ inv.infos := by
        rw [hInvInfos]
        rcases hi with hs | ht
        · subst i
          simp
        · subst i
          split
          · rename_i he
            simp [he]
          · simp
      have md := metadata _ member
      have ownerKeep : ∀ x, inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 32 x →
          post.mem x = s0.mem x := by
        intro x hx
        have hm := md.1 x hx
        have low : ACC_MEM_LO.toNat ≤ x.toNat := by
          exact Nat.le_trans bounds.1 (Nat.le_trans (by omega) hx.1)
        rw [hMemPost x, hm, ite_self]
        exact hPrepAbv x low
      have addr : b.slotPtr i.val + ABI.accLamportsOffset + 8 =
          b.slotPtr i.val + ABI.accDataLenOffset := by
        rw [u64_add_assoc]
        rfl
      have lengthKeep : ∀ x, inSpan (b.slotPtr i.val + ABI.accDataLenOffset) 8 x →
          post.mem x = s0.mem x := by
        intro x hx
        have hm := md.2.2 x (addr.symm ▸ hx)
        have low : ACC_MEM_LO.toNat ≤ x.toNat := by
          exact Nat.le_trans bounds.1 (Nat.le_trans (by omega) hx.1)
        rw [hMemPost x, hm, ite_self]
        exact hPrepAbv x low
      refine ⟨(readPubkey_eq_of_memEqRange (by omega) ownerKeep).trans (hdr i).2.1, ?_⟩
      rw [readU64_eq_of_memEqRange (by omega) lengthKeep, (hdr i).2.2.1, sizeOf i hi]
      rfl
    have readback (i : Fin 7) (hi : i = src ∨ i = dst) :
        Token2022AccountReadback b i mint sPrep.mem proposedMem
          (tcInfo sA (if i = src then buf + 104 else buf + 216) (b.slotPtr i.val)) post ∧
        (i = dst → ∀ a', (commitTx c metas signers post).accts (b.key i) = some a' →
          a'.splDelegateOpt = (b.acct i).splDelegateOpt) := by
      have sz := sizeOf i hi
      have hd := dpOff i 0 (by decide)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at hd
      have bounds := infoOf i
      have valid : SpanValid (b.dataPtr i.val) 165 := by
        constructor
        · exact Nat.le_trans (by decide) (Nat.le_trans bounds.1 (by omega))
        · change (b.dataPtr i.val).toNat + 165 < 2 ^ 64
          omega
      have writable : metaIsWritable metas (b.key i) = true := by
        rcases hi with rfl | rfl
        · exact srcWrite
        · exact dstWrite
      have rd := TxCommitFrame.readback_of_fields ⟨nd i, writable⟩ (metadataPost i hi).1
        ((congrArg UInt64.toNat (metadataPost i hi).2).trans sz.symm)
      let account := (commitTx c metas signers post).acctOrEmpty (b.key i)
      have bytes (k : Nat) (hk : k < 165) :
          byteArrayRead account.data k = proposedMem (b.dataPtr i.val + UInt64.ofNat k) := by
        have kn : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
        have kp := dpOff i k (by omega)
        rw [rd.data_eq, byteArrayRead_readByteArray _ _ _ _ (by omega)]
        exact postData i hi _ ⟨by omega, by omega⟩
      have same (k : Nat) (hk : k < 165)
          (keep : proposedMem (b.dataPtr i.val + UInt64.ofNat k) =
            sPrep.mem (b.dataPtr i.val + UInt64.ofNat k)) :
          byteArrayRead account.data k = byteArrayRead (b.acct i).data k :=
        (bytes k hk).trans (keep.trans (preBytes i hi k hk).symm)
      have fieldPrefix (k : Nat) (hk : k < 64) :
          byteArrayRead account.data k = byteArrayRead (b.acct i).data k := by
        apply same k (by omega)
        apply stable i hi _ (Or.inl ?_)
        have kn : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
        have kp := dpOff i k (by omega)
        change _ ≤ _ ∧ _ < _ + 64
        exact ⟨by omega, by omega⟩
      have mintEq : account.splMint = b.key mint :=
        (byteArrayReadPubkey_eq_of_bytes fun k hk => fieldPrefix (0 + k) (by omega)).trans (mintOf i hi)
      have ownerEq : account.splOwner = (b.acct i).splOwner :=
        byteArrayReadPubkey_eq_of_bytes fun k hk => fieldPrefix (32 + k) (by omega)
      have stateEq : account.splState = 1 := by
        rw [ChainAcct.splState, bytes 108 (by decide), show UInt64.ofNat 108 = 108 from rfl]
        have eq : proposedMem (b.dataPtr i.val + 108) = sPrep.mem (b.dataPtr i.val + 108) :=
          stable i hi _ (Or.inr (Or.inl ⟨Nat.le_refl _, by
            change _ < _ + 1
            omega⟩))
        rw [eq]
        rcases hi with rfl | rfl
        · exact stS
        · exact stD
      have amountPre : memReadU64 sPrep.mem (b.dataPtr i.val + 64) = (b.acct i).splAmount := by
        have read := rb_u64_of_mem (s := sPrep) (ba := (b.acct i).data)
          (p := b.dataPtr i.val) (sz := 165) (off := 64) (preBytes i hi) valid (by decide)
        exact (memReadU64_eq_readU64 sPrep _).trans read.symm
      have amountPost : account.splAmount = memReadU64 proposedMem (b.dataPtr i.val + 64) := by
        have read := rb_u64_of_mem (s := { mem := proposedMem }) (ba := account.data)
          (p := b.dataPtr i.val) (sz := 165) (off := 64) bytes valid (by decide)
        exact read.trans (memReadU64_eq_readU64 { mem := proposedMem } _).symm
      have delegateEq (keep : ∀ k : Nat, 72 ≤ k → k < 76 →
          proposedMem (b.dataPtr i.val + UInt64.ofNat k) =
            sPrep.mem (b.dataPtr i.val + UInt64.ofNat k)) :
          account.splDelegateOpt = (b.acct i).splDelegateOpt := by
        apply byteArrayReadU32_eq_of_bytes
        intro k hk
        exact same (72 + k) (by omega) (keep (72 + k) (by omega) (by omega))
      have destinationDelegate (eq : i = dst) : account.splDelegateOpt = (b.acct i).splDelegateOpt := by
        apply delegateEq
        intro k hlo hhi
        have kn : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
        have kp := dpOff i k (by omega)
        have p72 := dpOff i 72 (by decide)
        change (b.dataPtr i.val + 72).toNat = (b.slotPtr i.val).toNat + 88 + 72 at p72
        have within : inSpan (b.dataPtr i.val + 72) 4 (b.dataPtr i.val + UInt64.ofNat k) := by
          change (b.dataPtr i.val + 72).toNat ≤ (b.dataPtr i.val + UInt64.ofNat k).toNat ∧
            (b.dataPtr i.val + UInt64.ofNat k).toNat < (b.dataPtr i.val + 72).toNat + 4
          omega
        exact stable i hi _ (Or.inr (Or.inr ⟨eq, within⟩))
      have delegateZero (zero : (b.acct i).splDelegateOpt = 0) : account.splDelegateOpt = 0 := by
        rcases hi with hs | ht
        · subst i
          have preZero : memReadU32 sPrep.mem (b.dataPtr src.val + 72) = 0 := by
            have eq := rb_u32_of_mem (s := sPrep) (ba := (b.acct src).data)
              (p := b.dataPtr src.val) (sz := 165) (off := 72) (preBytes src (Or.inl rfl)) valid (by decide)
            exact (memReadU32_eq_readU32 sPrep _).trans (eq.symm.trans zero)
          have notDelegated : Token2022Cpi.delegated sPrep.mem
              (tcInfo sA (buf + 104) (b.slotPtr src.val))
              (tcInfo sA (buf + 160) (b.slotPtr mint.val))
              (tcInfo sA (buf + 272) (b.slotPtr auth.val)) = false := by
            change ((!Token2022Cpi.permanentDelegate sPrep.mem
                (tcInfo sA (buf + 160) (b.slotPtr mint.val))
                (tcInfo sA (buf + 272) (b.slotPtr auth.val)) &&
              (memReadU32 sPrep.mem (b.dataPtr src.val + 72) == 1)) &&
              memEq32 sPrep.mem (b.dataPtr src.val + 76) (AccountView.keyPtr (b.slotPtr auth.val))) = false
            rw [preZero, show ((0 : UInt32) == 1) = false from rfl, Bool.and_false, Bool.false_and]
          apply Eq.trans (delegateEq ?_) zero
          intro k hlo hhi
          rw [proposed]
          apply Token2022Cpi.applyPatches_frame
          intro patch member
          simp only [Token2022Cpi.transferPatches, notDelegated, Bool.false_eq_true, ↓reduceIte,
            List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at member
          have kn : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
          have kp := dpOff src k (by omega)
          have s64 := dpOff src 64 (by decide)
          change (b.dataPtr src.val + 64).toNat = (b.slotPtr src.val).toNat + 88 + 64 at s64
          have d64 := dpOff dst 64 (by decide)
          change (b.dataPtr dst.val + 64).toNat = (b.slotPtr dst.val).toNat + 88 + 64 at d64
          have d0 := dpOff dst 0 (by decide)
          simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at d0
          have s0 := dpOff src 0 (by decide)
          simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at s0
          unfold Token2022Cpi.apart at separated
          rcases member with rfl | rfl
          · change ¬ ((b.dataPtr src.val + 64).toNat ≤ (b.dataPtr src.val + UInt64.ofNat k).toNat ∧
              (b.dataPtr src.val + UInt64.ofNat k).toNat < (b.dataPtr src.val + 64).toNat + 8)
            omega
          · change ¬ ((b.dataPtr dst.val + 64).toNat ≤ (b.dataPtr src.val + UInt64.ofNat k).toNat ∧
              (b.dataPtr src.val + UInt64.ofNat k).toNat < (b.dataPtr dst.val + 64).toNat + 8)
            omega
        · subst i
          exact (destinationDelegate rfl).trans zero
      refine ⟨⟨sz, ownerOf i hi, mintOf i hi, amountPre,
        ⟨account, rd.lookup, rd.owner_eq, rd.data_size_eq.trans sz, mintEq, ownerEq, stateEq, delegateZero,
          amountPost, byteArrayReadU32_eq_of_bytes fun k hk => fieldPrefix (0 + k) (by omega)⟩⟩, ?_⟩
      intro eq a' found
      have sameAccount : a' = account := Option.some.inj (found.symm.trans rd.lookup)
      rw [sameAccount]
      exact destinationDelegate eq
    have source := (readback src (Or.inl rfl)).1
    have destination := (readback dst (Or.inr rfl)).1
    have source' : Token2022AccountReadback b src mint sPrep.mem proposedMem
        (tcInfo sA (buf + 104) (b.slotPtr src.val)) post := by
      simpa only [↓reduceIte] using source
    have ne : dst ≠ src := by
      intro eq
      rw [eq] at separated
      unfold Token2022Cpi.apart at separated
      omega
    have destination' : Token2022AccountReadback b dst mint sPrep.mem proposedMem
        (tcInfo sA (buf + 216) (b.slotPtr dst.val)) post := by
      simpa only [ne, ↓reduceIte] using destination
    refine ⟨⟨sPrep, post, buf, buf + 104, 4, signersPtr, if signersPtr == 0 then 0 else 1,
      inv, proposedMem, _, _, _, _, hPrepHand, rfl, hSys, hInvInfos, h22, hop, hamount, hHandCall,
      source', destination', (readback dst (Or.inr rfl)).2 rfl, ?_⟩⟩
    intro x hx hn
    have outside : ¬ Token2022TransferFootprint (b.slotPtr src.val) (b.slotPtr dst.val) x := by
      intro h
      apply hn
      exact Or.inr h
    have eq := propFrame x outside
    rw [hMemPost x, eq, ite_self]
    exact (hPrepAbv x hx).trans (pre x (by
      refine not_or.mpr ⟨?_, ?_⟩
      · exact Nat.not_lt.mpr (Nat.le_trans (by decide) hx)
      · exact fun h => hn (Or.inl h)))

/-- Compose the actual helper execution with exact Token-2022 committed accounting. -/
theorem tokenTransferChecked_token2022_commit
    (hp : CpiPolicyAgaveToken2022 pid hCpi)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7} (hsrcN : src.val ∉ [0, 1]) (hdstN : dst.val ∉ [0, 1])
    (hTok : b.key 6 = splToken2022ProgId) (hNe22 : pid ≠ splToken2022ProgId)
    (srcSize : (b.acct src).data.size = 165) (dstSize : (b.acct dst).data.size = 165)
    (srcOwner : (b.acct src).owner = splToken2022ProgId)
    (dstOwner : (b.acct dst).owner = splToken2022ProgId)
    (srcMint : (b.acct src).splMint = b.key mint) (dstMint : (b.acct dst).splMint = b.key mint)
    (srcWrite : metaIsWritable metas (b.key src) = true)
    (dstWrite : metaIsWritable metas (b.key dst) = true)
    {amount : UInt64} {dec : UInt8} {s0 post : SvmState}
    (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b [0, 1]))
    (hHand0 : s0.cpiHandler = hCpi) (hCaller : s0.callerProgramId = pubkeyToBytes pid)
    (hSpLo : 376 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec s0 = .ok () post) :
    CollateralPostGen splToken2022ProgId b src dst mint amount post := by
  exact transferChecked_token2022_commit hp b src dst mint amount post
    (token2022TransferRun_of_unsigned hp b nd hsrcN hdstN hTok hNe22 srcSize dstSize
      srcOwner dstOwner srcMint dstMint srcWrite dstWrite pre hHand0 hCaller hSpLo hSpHi run)

/-- Compose the actual helper execution with exact Token-2022 committed accounting. -/
theorem tokenTransferCheckedSigned_token2022_commit
    (hp : CpiPolicyAgaveToken2022 pid hCpi)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7} (hsrcN : src.val ∉ [0, 1]) (hdstN : dst.val ∉ [0, 1])
    (hTok : b.key 6 = splToken2022ProgId) (hNe22 : pid ≠ splToken2022ProgId)
    (srcSize : (b.acct src).data.size = 165) (dstSize : (b.acct dst).data.size = 165)
    (srcOwner : (b.acct src).owner = splToken2022ProgId)
    (dstOwner : (b.acct dst).owner = splToken2022ProgId)
    (srcMint : (b.acct src).splMint = b.key mint) (dstMint : (b.acct dst).splMint = b.key mint)
    (srcWrite : metaIsWritable metas (b.key src) = true)
    (dstWrite : metaIsWritable metas (b.key dst) = true)
    {amount : UInt64} {dec : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    {s0 post : SvmState}
    (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b [0, 1]))
    (hHand0 : s0.cpiHandler = hCpi) (hCaller : s0.callerProgramId = pubkeyToBytes pid)
    (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec tagU32 keySeedPtr bump s0 = .ok () post) :
    CollateralPostGen splToken2022ProgId b src dst mint amount post := by
  exact transferChecked_token2022_commit hp b src dst mint amount post
    (token2022TransferRun_of_signed hp b nd hsrcN hdstN hTok hNe22 srcSize dstSize
      srcOwner dstOwner srcMint dstMint srcWrite dstWrite pre hHand0 hCaller hSpLo hSpHi run)


end Percolator.Verify.TypedToken2022Vault

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedToken2022Vault."
