/-
  Percolator.Verify.TypedTradeWire2

  File 3 of the `handleLiquidate_pres` plan (Op 12): `handleLiquidate_pres (w : TypedWorld) : HandlerPres w .liquidate`,
  unconditionally.  Assembles `TypedLiqPhases` / `TypedLiqMode1` / `TypedLiqId` / `TypedLiqEnv4` / `TypedLiqMeta`.

  * A. `prefix_chain`: entry → fee block input as one `TxCert` (+ victim `active`, `vaultBalance`, `capital` /
       `lockedMm`).
  * B. fee SPL slots: `gen_pre_core`, `fee_spl_present` (the CPI success itself gives the presence, 165-byte size and
       SPL ownership of slots 3 / 5, no `SplTransferSlotsGen` assumed), `fee_spl_out` (`FeeSplOut` via `VaultXferGen`).
       `Dex.size = 136 ≠ 165` separates the dex from the SPL slots; `hProgNeSpl` is gone (`Env4.yRet`).
  * C. `PostFee` / `postFee_zero` / `postFee_pos` / `FeeStage` (`fee_stage_zero/_pos`): the state after the fee block.
       `hSPhdr` is `spl_hdr_pos` (the CPI footprint `src.data[64..129) ∪ dst.data[64..72) ∪ lamports` misses owner,
       `dataLen` and data head of slots 3 / 5), `hdr_clear`, `dlen_fee`, `commit_transport_key`, `feeSplOut_c2`.
  * D. `mode0_keeps_mkt`: mode 0 keeps `MktGlobalInv` / authority keys without `PflMmExactRead`.
  * E. `handleLiquidate_pres`: mode 0 → `liq_stepFacts_of_cert`, mode 1 (taker slot 7) → `liq_stepFacts_of_cert_tk`.
       The victim leg's `active ≠ 0` comes from `findLegLoop_active` (exported by `LiqPrefix`), the runtime fields
       `cpiHandler` / `callerProgramId` at the fee CPI from `TypedLiqMeta` (`MPq`), everything goes through `GSum`
       (no `InactiveLegsClean`, no `PflMmExactRead`).
-/
import Percolator.Verify.TypedVaultSpecs
import LeanSVM
import LeanSVM.Verify.WireAuto
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedTradeWire1
import Percolator.Verify.TypedLiqPhases
import Percolator.Verify.TypedLiqMode1
import Percolator.Verify.TypedLiqId
import Percolator.Verify.TypedLiqMeta
import Percolator.Verify.TypedLiqEnv4

namespace Percolator.Verify.TypedTradeWire2

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedKernelInvPfl Percolator.Verify.TypedLiqPhases
open Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedLiqId Percolator.Verify.TypedLiqEnv4
open Percolator.Verify.TypedLiqMeta (MPq)
open Percolator.Core.Kernels.Specs.InvMkt
open LeanSVM.Verify.SplTokenSpecs

/-! ## A. The prefix chain `s0 ⟶ sFeeIn` as one certificate -/

/-- The entry state up to the fee block (clock, victim settle, market array / freshness context, freshness loop,
pre-fee reads) as a single `TxCert`, together with the victim leg's `active` flag, the unchanged `vaultBalance`, and
the header / leg records that feed the fee block (`capital`, `lockedMm`). -/
theorem prefix_chain {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    {s sIn sSettle sFresh sFeeIn : SvmState} {mid curSlot shortfall : UInt64} {ab : Bool}
    (hSp : StackRoom s 2048)
    (hIn : Stk s sIn 40)
    (hLoc : findLegLoop p mid 0 sIn = .ok slotIdx sIn)
    (hSettle : settleAndRefreshLeg d m p slotIdx curSlot ab sIn = .ok shortfall sSettle)
    (hFr : Stk sSettle sFresh (48 + 192))
    (hSt : StepOK sFresh sFeeIn 56) :
    TxCert s sFeeIn d m p ∧ (Leg.read sFeeIn (legPtrAt p slotIdx)).active ≠ 0 ∧
      PortfolioHeader.read sFeeIn p = PortfolioHeader.read sSettle p ∧
      Leg.read sFeeIn (legPtrAt p slotIdx) = Leg.read sSettle (legPtrAt p slotIdx) ∧
      (Dex.read sFeeIn d).vaultBalance = (Dex.read s d).vaultBalance := by
  have hSpIn : StackRoom sIn 56 := StackStep.room_after (need := 56) (k := 40) (hSp.mono (by omega)) hIn.2
  have hA : (Leg.read sIn (legPtrAt p slotIdx)).active ≠ 0 :=
    findLegLoop_active p mid _ 0 slotIdx sIn sIn rfl hLoc hi
  obtain ⟨c2, -, hact⟩ := o13_settle_cert pf hi hSpIn hA hSettle
  have hMem : MemStackOr sSettle sFeeIn (fun _ => False) := MemStackOr.trans_same hFr.1 hSt.2.1
  have hP := pfl_read_frame pf hMem (fun _ _ h => h)
  have hVb : (Dex.read sFeeIn d).vaultBalance = (Dex.read s d).vaultBalance := by
    obtain ⟨hSF, hRW⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p slotIdx ab
    obtain ⟨⟨D', M', H', L', _, _, _, _, _, c, -, -, hV, -⟩, -, -⟩ :=
      settleAndRefreshLeg_spec pf hi curSlot ab sIn sSettle shortfall rfl rfl rfl rfl hSpIn hSF hRW hSettle
    rw [Dex.read_eq_of_memStackOr pf.vd hMem (fun _ _ h => h), c.rd, hV,
      Dex.read_eq_of_memStackOr pf.vd hIn.1 (fun _ _ h => h)]
  exact ⟨(((o13_stack_cert pf hIn.1).trans c2).trans (o13_stack_cert pf hFr.1)).trans (o13_stack_cert pf hSt.2.1),
    by rwa [hP.2 slotIdx hi, hact], hP.1, hP.2 slotIdx hi, hVb⟩

/-! ## B. SPL fee slots: preconditions without a pre-existing `SplTransferSlotsGen` -/

section Spl

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

/-- The canonical slot `i` of the transaction is not a duplicate. -/
abbrev NdSlot (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (i : Nat) (hi : i < metas.length) :
    Prop :=
  ((txAccSpecs c metas signers)[i]'(by rwa [txAccSpecs_length])).isDup = false

/-- `sMid` agrees with the serialized input on the first `n` bytes of canonical slot `i`. -/
abbrev SlotAgrees (sMid : SvmState) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (i n : Nat) : Prop :=
  ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) n x →
    sMid.mem x = (serializeTx c metas signers ix progId).mem x

private theorem slot_geo (hB : AgaveTxBounds c metas signers ix) {i : Nat} (hi : i < metas.length)
    (hnd : NdSlot c metas signers i hi) :
    ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat ∧
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size +
        10240 < 2 ^ 64 :=
  (serializeTx_slot_info c metas signers ix Pubkey.zero hB hi hnd).imp_right And.left

/-- A window `[p + off, p + off + n)` inside the full extent of slot `i` lies above `ACC_MEM_LO` and in `inSlotFull`. -/
private theorem win_full (hB : AgaveTxBounds c metas signers ix) {i : Nat} (hi : i < metas.length)
    (hnd : NdSlot c metas signers i hi) {off : UInt64} {n : Nat} {x : Ptr}
    (hn : off.toNat + n ≤ 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size + 10240)
    (hx : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + off) n x) :
    ACC_MEM_LO.toNat ≤ x.toNat ∧
      inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x := by
  have := slot_geo hB hi hnd
  unfold inSlotFull
  svm_wire_arith

/-- The full extent of a non-duplicate slot outside `ds` misses `DF ds`. -/
private theorem not_DF (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : NdSlot c metas signers j hj) {ds : List Nat} (hjd : j ∉ ds) {x : Ptr}
    (hx : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x) :
    ¬ DF c metas signers ds x := fun ⟨_, hi, hid, hndi, hf⟩ =>
  inSlotFull_disjoint_of_ne c metas signers ix Pubkey.zero hB hi hj (fun e => hjd (e ▸ hid)) hndi hnd hx hf

private theorem lt3 {j : Nat} (h : j ∈ [0, 1, 2]) : j < 3 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

private theorem nmem012 {i : Nat} (h : 3 ≤ i) : i ∉ [0, 1, 2] := fun hm => absurd (lt3 hm) (by omega)

private theorem bnd {progId : Pubkey} {n : Nat} (b : TxSlotBundle c metas signers ix progId n)
    (hnd : ∀ i, b.nonDup i = true) (i : Nat) (hi : i < n) :
    NdSlot c metas signers i (Nat.lt_of_lt_of_le hi b.hLen) :=
  b.hNonDup ⟨i, hi⟩ (hnd ⟨i, hi⟩)

/-- Extending a "no slot of key `k` lies in `ds`" callback by one more slot `i` that does not carry `k`. -/
private theorem off_cons {k : Pubkey} {P : (j : Nat) → j < metas.length → Prop} {i : Nat} {ds : List Nat}
    (hi : ∀ h, (metas[i]'h).key ≠ k)
    (h : ∀ (j : Nat) (hj : j < metas.length), P j hj → (metas[j]'hj).key = k → j ∉ ds) :
    ∀ (j : Nat) (hj : j < metas.length), P j hj → (metas[j]'hj).key = k → j ∉ i :: ds := by
  intro j hj hp hk hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hi hj hk
  · exact h j hj hp hk hm

private theorem off3 {k : Pubkey} {P : (j : Nat) → j < metas.length → Prop}
    (h0 : ∀ h, (metas[0]'h).key ≠ k) (h1 : ∀ h, (metas[1]'h).key ≠ k) (h2 : ∀ h, (metas[2]'h).key ≠ k) :
    ∀ (j : Nat) (hj : j < metas.length), P j hj → (metas[j]'hj).key = k → j ∉ [0, 1, 2] :=
  off_cons h0 (off_cons h1 (off_cons h2 fun _ _ _ _ => List.not_mem_nil))

theorem gen_pre_core (hB : AgaveTxBounds c metas signers ix) {sMid : SvmState}
    {iTok iSrc iMint iDst iAuth : Nat} (hiTok : iTok < metas.length) (hiSrc : iSrc < metas.length)
    (hiMint : iMint < metas.length) (hiDst : iDst < metas.length) (hiAuth : iAuth < metas.length)
    (hNeSD : iSrc ≠ iDst)
    (hNdTok : NdSlot c metas signers iTok hiTok)
    (hNdSrc : NdSlot c metas signers iSrc hiSrc)
    (hNdMint : NdSlot c metas signers iMint hiMint)
    (hNdDst : NdSlot c metas signers iDst hiDst)
    (hNdAuth : NdSlot c metas signers iAuth hiAuth)
    (hTokKey : (metas[iTok]'hiTok).key = splTokenProgId)
    (hAgreeTok : SlotAgrees sMid c metas signers ix progId iTok 88)
    (hAgreeSrc : SlotAgrees sMid c metas signers ix progId iSrc 253)
    (hAgreeDst : SlotAgrees sMid c metas signers ix progId iDst 253) :
    let tokP := accPtr ACC_MEM_LO (txAccSpecs c metas signers) iTok
    let srcP := accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc
    let mintP := accPtr ACC_MEM_LO (txAccSpecs c metas signers) iMint
    let dstP := accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst
    let authP := accPtr ACC_MEM_LO (txAccSpecs c metas signers) iAuth
    ACC_MEM_LO.toNat ≤ tokP.toNat ∧ tokP.toNat + 88 < 2 ^ 64 ∧ accKey sMid tokP = splTokenProgId ∧
    ACC_MEM_LO.toNat ≤ srcP.toNat ∧
    srcP.toNat + 88 + (sMid.readU64 (srcP + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64 ∧
    ACC_MEM_LO.toNat ≤ dstP.toNat ∧
    dstP.toNat + 88 + (sMid.readU64 (dstP + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64 ∧
    ACC_MEM_LO.toNat ≤ mintP.toNat ∧ mintP.toNat + 170 < 2 ^ 64 ∧
    ACC_MEM_LO.toNat ≤ authP.toNat ∧ authP.toNat + 88 < 2 ^ 64 ∧
    accKey sMid srcP ≠ accKey sMid dstP ∧ spansDisjoint srcP 253 dstP 253 ∧
    (sMid.readU64 (srcP + ABI.accDataLenOffset)).toNat = (c.acctOrEmpty (metas[iSrc]'hiSrc).key).data.size ∧
    (sMid.readU64 (dstP + ABI.accDataLenOffset)).toNat = (c.acctOrEmpty (metas[iDst]'hiDst).key).data.size := by
  obtain ⟨hTLo, hTNW⟩ := slot_geo hB hiTok hNdTok
  obtain ⟨hSLo, hSNW⟩ := slot_geo hB hiSrc hNdSrc
  obtain ⟨hMLo, hMNW⟩ := slot_geo hB hiMint hNdMint
  obtain ⟨hDLo, hDNW⟩ := slot_geo hB hiDst hNdDst
  obtain ⟨hALo, hANW⟩ := slot_geo hB hiAuth hNdAuth
  have hDS := serializeTx_nonDup_disj_slots c metas signers ix progId hB hiSrc hiDst hNeSD hNdSrc hNdDst
  have hLen : ∀ (i : Nat) (hi : i < metas.length), NdSlot c metas signers i hi →
      SlotAgrees sMid c metas signers ix progId i 253 →
      (sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + ABI.accDataLenOffset)).toNat =
        (c.acctOrEmpty (metas[i]'hi).key).data.size := fun i hi hnd hAg =>
    (slot_hdr_intact hB (W := fun x => ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) 88 x)
      (fun x _ hn => hAg x ⟨(Classical.not_not.mp hn).1, Nat.lt_of_lt_of_le (Classical.not_not.mp hn).2 (by omega)⟩)
      hi hnd fun _ hx h => h hx).2
  have hLS := hLen iSrc hiSrc hNdSrc hAgreeSrc
  have hLD := hLen iDst hiDst hNdDst hAgreeDst
  refine ⟨hTLo, by omega, (slot_key_eq_agree hB hiTok hNdTok (by decide) hAgreeTok).trans hTokKey, hSLo, by omega,
    hDLo, by omega, hMLo, by omega, hALo, by omega, ?_, by svm_wire_arith, hLS, hLD⟩
  rw [slot_key_eq_agree hB hiSrc hNdSrc (by decide) hAgreeSrc, slot_key_eq_agree hB hiDst hNdDst (by decide) hAgreeDst]
  exact txAccSpecs_nonDup_key_ne c metas signers hiSrc hiDst hNeSD hNdSrc hNdDst

/-- Existence of a present account from a positive data size of `acctOrEmpty`. -/
theorem acct_some_of_size {k : Pubkey} (h : (c.acctOrEmpty k).data.size ≠ 0) : ∃ a, c.accts k = some a :=
  Option.ne_none_iff_exists'.mp fun hc => h (by simp [Chain.acctOrEmpty, hc])

theorem acctOrEmpty_of_some {k : Pubkey} {a : ChainAcct} (h : c.accts k = some a) : c.acctOrEmpty k = a := by
  rw [Chain.acctOrEmpty, h]

/-- **The fee CPI's source / destination are present SPL-owned 165-byte accounts**, derived from the successful
vault-signed `TransferChecked` itself (no `SplTransferSlotsGen` is assumed). -/
theorem fee_spl_present {w : TypedWorld} {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave w.progId hCpi) {sMid sF : SvmState}
    {iTok iSrc iMint iDst iAuth : Nat} (hiTok : iTok < metas.length) (hiSrc : iSrc < metas.length)
    (hiMint : iMint < metas.length) (hiDst : iDst < metas.length) (hiAuth : iAuth < metas.length)
    (hNeSD : iSrc ≠ iDst)
    (hNdTok : NdSlot c metas signers iTok hiTok)
    (hNdSrc : NdSlot c metas signers iSrc hiSrc)
    (hNdMint : NdSlot c metas signers iMint hiMint)
    (hNdDst : NdSlot c metas signers iDst hiDst)
    (hNdAuth : NdSlot c metas signers iAuth hiAuth)
    (hTokKey : (metas[iTok]'hiTok).key = splTokenProgId)
    (hAgreeTok : SlotAgrees sMid c metas signers ix w.progId iTok 88)
    (hAgreeSrc : SlotAgrees sMid c metas signers ix w.progId iSrc 253)
    (hAgreeDst : SlotAgrees sMid c metas signers ix w.progId iDst 253)
    (hHand : sMid.cpiHandler = hCpi) (hSpLo : 449 ≤ sMid.stackSp.toNat)
    (hSpHi : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {amount : UInt64} {dec : UInt8} {keySeedPtr : Ptr} {bump : UInt8}
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.tokenTransferCheckedSigned (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iTok)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iMint)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iAuth)
        amount dec TAG_DEX_VAULT keySeedPtr bump sMid = .ok () sF) :
    (∃ a, c.accts (metas[iSrc]'hiSrc).key = some a ∧ a.data.size = 165 ∧ a.owner = splTokenProgId) ∧
    (∃ a, c.accts (metas[iDst]'hiDst).key = some a ∧ a.data.size = 165 ∧ a.owner = splTokenProgId) ∧
    sF.stackSp = sMid.stackSp - 448 ∧ Percolator.Verify.TypedLiqMeta.MPq sMid sF ∧
    (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ SplTransferFootprintGen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst) x → sF.mem x = sMid.mem x) := by
  obtain ⟨hTokLo, hTokNW, hTokId, hSrcLo, hSrcNW, hDstLo, hDstNW, hMintLo, hMintNW, hAuthLo, hAuthNW, hDist,
    hDisj, hLS, hLD⟩ := gen_pre_core (progId := w.progId) hB hiTok hiSrc hiMint hiDst hiAuth hNeSD hNdTok hNdSrc
      hNdMint hNdDst hNdAuth hTokKey hAgreeTok hAgreeSrc hAgreeDst
  obtain ⟨hsp1, hch, hcp, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hFr, -, h30, h31, h32,
    h33, -, -⟩ := tokenTransferCheckedSigned_general_ok_spec hPol hHand hSpLo hSpHi hTokLo hTokNW hTokId
      hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW hSeedLo hSeedNW hDist hDisj hOk
  have z1 : (c.acctOrEmpty (metas[iSrc]'hiSrc).key).data.size = 165 := hLS.symm.trans (congrArg UInt64.toNat h32)
  have z2 : (c.acctOrEmpty (metas[iDst]'hiDst).key).data.size = 165 := hLD.symm.trans (congrArg UInt64.toNat h33)
  obtain ⟨a1, e1⟩ := acct_some_of_size (c := c) (k := (metas[iSrc]'hiSrc).key) (by omega)
  obtain ⟨a2, e2⟩ := acct_some_of_size (c := c) (k := (metas[iDst]'hiDst).key) (by omega)
  have o1 := slot_owner_eq_agree (progId := w.progId) hB hiSrc hNdSrc (by decide : 88 ≤ 253) hAgreeSrc
  have o2 := slot_owner_eq_agree (progId := w.progId) hB hiDst hNdDst (by decide : 88 ≤ 253) hAgreeDst
  exact ⟨⟨a1, e1, acctOrEmpty_of_some e1 ▸ z1, acctOrEmpty_of_some e1 ▸ o1.symm.trans h30⟩,
    ⟨a2, e2, acctOrEmpty_of_some e2 ▸ z2, acctOrEmpty_of_some e2 ▸ o2.symm.trans h31⟩, hsp1, ⟨hch, hcp⟩, hFr⟩

/-- Agreement of a state with the serialized input on a window of a slot that is not in the dirty list `ds0`. -/
theorem agree_slot (hB : AgaveTxBounds c metas signers ix) {i : Nat} (hi : i < metas.length)
    (hnd : NdSlot c metas signers i hi)
    {ds0 : List Nat} (hnot : i ∉ ds0) {n : Nat} (hn : n ≤ 253) {W : Ptr → Prop}
    (hW : ∀ x, W x → DF c metas signers ds0 x) {sD : SvmState}
    (hAgr : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x →
      sD.mem x = (serializeTx c metas signers ix progId).mem x) :
    ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) n x →
      sD.mem x = (serializeTx c metas signers ix progId).mem x := by
  intro x hx
  have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  refine hAgr x (Nat.le_trans (slot_geo hB hi hnd).1 hx.1) fun hWx => not_DF hB hi hnd hnot ?_ (hW x hWx)
  exact ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (by omega)⟩

open Percolator.Verify.TypedCommitAndSplBridge (MidAgrees) in
/-- `MidAgrees` for a key whose nondup slots all lie outside the dirty list `ds0`. -/
theorem mid_agrees (hB : AgaveTxBounds c metas signers ix) {ds0 : List Nat} {W : Ptr → Prop}
    (hW : ∀ x, W x → DF c metas signers ds0 x) {sD : SvmState}
    (hAgr : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x →
      sD.mem x = (serializeTx c metas signers ix progId).mem x)
    {k : Pubkey} {a : ChainAcct} (hk : c.accts k = some a)
    (hkne : ∀ (j : Nat) (hj : j < metas.length), j ∈ ds0 →
      NdSlot c metas signers j hj →
      (metas[j]'hj).key ≠ k) :
    MidAgrees c metas signers ix progId sD k a := by
  intro j hj hkj hnd x hx
  have hsz : (c.acctOrEmpty (metas[j]'hj).key).data.size = a.data.size := by rw [hkj, acctOrEmpty_of_some hk]
  have h40 : (40 : UInt64).toNat = 40 := rfl
  obtain ⟨hLo, hf⟩ := win_full hB hj hnd (by omega) hx
  exact hAgr x hLo fun hWx => not_DF hB hj hnd (fun hm => hkne j hj hm hnd hkj) hf (hW x hWx)

private theorem key_ne_size {k k' : Pubkey} {a a' : ChainAcct} (e : c.accts k = some a) (e' : c.accts k' = some a')
    (h : a.data.size ≠ a'.data.size) : k ≠ k' := by
  rintro rfl
  rw [e, Option.some.injEq] at e'
  exact h (by rw [e'])

/-- The program-owned slots `0, 1, 2` (and the taker slot `7`) never carry the vault key, and never the dex key
unless they are slot `0`: their accounts have the `Dex` / `Market` / portfolio size, the vault has 165 bytes and the
dex has `Dex.size`. -/
theorem prog_keys_ne (w : TypedWorld) (hInv : w.Inv c) {k0 k1 k2 : Pubkey} {a0 a1 a2 : ChainAcct}
    (e0 : c.accts k0 = some a0) (z0 : a0.data.size = Dex.size.toNat)
    (e1 : c.accts k1 = some a1) (z1 : a1.data.size = Market.size.toNat)
    (e2 : c.accts k2 = some a2) (z2 : a2.data.size = PflOff.size.toNat) :
    k0 ≠ w.vaultKey ∧ k1 ≠ w.vaultKey ∧ k2 ≠ w.vaultKey ∧ k1 ≠ w.dexKey ∧ k2 ≠ w.dexKey := by
  obtain ⟨dA, vA, hdA, hDexA, -, -, hvA, hvI, -⟩ := id hInv
  have c136 : Dex.size.toNat = 136 := rfl
  have c464 : Market.size.toNat = 464 := rfl
  have c976 : PflOff.size.toNat = 976 := rfl
  have h165 : vA.data.size = 165 := hvI.2.1
  have h136 := hDexA.2.1
  exact ⟨key_ne_size e0 hvA (by omega), key_ne_size e1 hvA (by omega), key_ne_size e2 hvA (by omega),
    key_ne_size e1 hdA (by omega), key_ne_size e2 hdA (by omega)⟩

theorem taker_key_ne (w : TypedWorld) (hInv : w.Inv c) {k7 : Pubkey} {a7 : ChainAcct}
    (e7 : c.accts k7 = some a7) (z7 : a7.data.size = PflOff.size.toNat) :
    k7 ≠ w.vaultKey ∧ k7 ≠ w.dexKey := by
  obtain ⟨dA, vA, hdA, hDexA, -, -, hvA, hvI, -⟩ := id hInv
  have c136 : Dex.size.toNat = 136 := rfl
  have c976 : PflOff.size.toNat = 976 := rfl
  have h165 : vA.data.size = 165 := hvI.2.1
  have h136 := hDexA.2.1
  exact ⟨key_ne_size e7 hvA (by omega), key_ne_size e7 hdA (by omega)⟩

/-- Chain-level outcome of the vault-signed fee transfer (`sD ⟶ sF`): `FeeSplOut` at `commitTx … sF`, plus the facts
that slots 5 (vault) and 3 (`liqTok`) of the bundle are present SPL-owned 165-byte accounts. -/
theorem fee_spl_out (w : TypedWorld) {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave w.progId hCpi)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers) (hInv : w.Inv c)
    (b : TxSlotBundle c metas signers ix w.progId 7) (hnd : ∀ i, b.nonDup i = true) {sD sF : SvmState}
    (hAgr : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtyDataSlots [0, 1, 2] x →
      sD.mem x = b.sPre.mem x)
    (hHand : sD.cpiHandler = hCpi) (hCaller : sD.callerProgramId = pubkeyToBytes w.progId)
    (hSpLo : 449 ≤ sD.stackSp.toNat) (hSpHi : sD.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTok : b.key 6 = splTokenProgId)
    (o0 : ∃ a, c.accts (b.key 0) = some a ∧ a.data.size = Dex.size.toNat)
    (o1 : ∃ a, c.accts (b.key 1) = some a ∧ a.data.size = Market.size.toNat)
    (o2 : ∃ a, c.accts (b.key 2) = some a ∧ a.data.size = PflOff.size.toNat)
    {amount : UInt64} {dec : UInt8} {bump : UInt8}
    (hOk : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (b.slotPtr 5)
      amount dec TAG_DEX_VAULT (AccountView.keyPtr (b.slotPtr 0)) bump sD = .ok () sF)
    (hAuthA : b.key 0 = w.dexKey → b.key 5 = w.vaultKey) :
    FeeSplOut w c (commitTx c metas signers sF) amount.toNat (b.key 0 = w.dexKey) ∧
    (∃ a, c.accts (b.key 5) = some a ∧ a.data.size = 165 ∧ a.owner = splTokenProgId) ∧
    (∃ a, c.accts (b.key 3) = some a ∧ a.data.size = 165 ∧ a.owner = splTokenProgId) ∧
    sF.stackSp = sD.stackSp - 448 ∧ Percolator.Verify.TypedLiqMeta.MPq sD sF ∧
    (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprintGen (b.slotPtr 5) (b.slotPtr 3) x →
      sF.mem x = sD.mem x) := by
  have hL := b.hLen
  have hW : ∀ x, b.inDirtyDataSlots [0, 1, 2] x → DF c metas signers [0, 1, 2] x := fun x h =>
    inDirtySlots_sub_DF b (b.inDirtyDataSlots_sub_inDirtySlots h)
  have nd := bnd b hnd
  have ag : ∀ (i : Nat) (hi : i < 7) (n : Nat), 3 ≤ i → n ≤ 253 →
      SlotAgrees sD c metas signers ix w.progId i n := fun i hi n h3 hn =>
    agree_slot hB (by omega) (nd i hi) (nmem012 h3) hn hW hAgr
  obtain ⟨hLo0, hNW0⟩ := slot_geo hB (i := 0) (by omega) (nd 0 (by omega))
  have hK0 : (AccountView.keyPtr (b.slotPtr 0)).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 8 :=
    keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by omega)
  obtain ⟨⟨a5, e5, z5, w5⟩, ⟨a3, e3, z3, w3⟩, hstk, hmeta, hfrm⟩ := fee_spl_present (w := w) hB hPol (iTok := 6)
    (iSrc := 5) (iMint := 4) (iDst := 3) (iAuth := 5) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (nd 6 (by omega)) (nd 5 (by omega)) (nd 4 (by omega)) (nd 3 (by omega)) (nd 5 (by omega)) hTok
    (ag 6 (by omega) 88 (by omega) (by omega)) (ag 5 (by omega) 253 (by omega) (by omega))
    (ag 3 (by omega) 253 (by omega) (by omega)) hHand hSpLo hSpHi (by omega) (by omega) hOk
  -- the bundle slots as an `SplTransferSlotsGen`
  let S : SplTransferSlotsGen c metas signers ix w.progId sD :=
    { iTok := 6, iSrc := 5, iMint := 4, iDst := 3, iAuth := 5
      hiTok := by omega, hiSrc := by omega, hiMint := by omega, hiDst := by omega, hiAuth := by omega
      hNeSD := by omega
      hNdTok := nd 6 (by omega), hNdSrc := nd 5 (by omega), hNdMint := nd 4 (by omega)
      hNdDst := nd 3 (by omega), hNdAuth := nd 5 (by omega)
      hTokKey := hTok
      srcAcct := a5, dstAcct := a3, hSrcGet := e5, hDstGet := e3
      hAgreeTok := ag 6 (by omega) 88 (by omega) (by omega)
      hAgreeSrc := ag 5 (by omega) 253 (by omega) (by omega)
      hAgreeMint := ag 4 (by omega) 170 (by omega) (by omega)
      hAgreeDst := ag 3 (by omega) 253 (by omega) (by omega)
      hAgreeAuth := ag 5 (by omega) 88 (by omega) (by omega) }
  let X : VaultXferGen w c metas signers ix hCpi sD sF :=
    { hB := hB, hPol := hPol, hSig := hSig, S := S, hHand := hHand, hCaller := hCaller
      hSpLo := hSpLo, hSpHi := hSpHi, amount := amount, dec := dec
      keySeedPtr := AccountView.keyPtr (b.slotPtr 0), bump := bump
      hSeedLo := by omega, hSeedNW := by omega, hOk := hOk, hSrcAuth := rfl }
  -- the seed pointer reads the key of slot 0
  have hk0 : readPubkey sD (AccountView.keyPtr (b.slotPtr 0)) = b.key 0 :=
    slot_key_eq_agree (progId := w.progId) hB (i := 0) (by omega) (nd 0 (by omega)) (Nat.le_refl 88) fun x hx =>
      hAgr x (Nat.le_trans hLo0 hx.1) (hdr_not_dirtyData b (i := 0) (hnd 0) x ⟨hx.1, hx.2⟩)
  obtain ⟨a0, e0, s0z⟩ := o0
  obtain ⟨a1, e1, s1z⟩ := o1
  obtain ⟨a2, e2, s2z⟩ := o2
  obtain ⟨n0, n1, n2, n1d, n2d⟩ := prog_keys_ne w hInv e0 s0z e1 s1z e2 s2z
  have hMid : readPubkey sD X.keySeedPtr ≠ w.dexKey → ∀ (k : Pubkey) (a : ChainAcct),
      (k = w.vaultKey ∨ k = w.dexKey) → c.accts k = some a →
      Percolator.Verify.TypedCommitAndSplBridge.MidAgrees c metas signers ix w.progId sD k a := by
    rintro hne k a (rfl | rfl) hka
    · exact mid_agrees hB hW hAgr hka fun j hj hjm _ hjk =>
        off3 (P := fun _ _ => True) (fun _ => n0) (fun _ => n1) (fun _ => n2) j hj trivial hjk hjm
    · exact mid_agrees hB hW hAgr hka fun j hj hjm _ hjk =>
        off3 (P := fun _ _ => True) (fun _ h => hne (hk0.trans h)) (fun _ => n1d) (fun _ => n2d) j hj trivial hjk hjm
  exact ⟨hk0 ▸ liq_fee_spl_gen_bridge_pos (w := w) X hInv hMid amount.toNat rfl
    (fun h => hAuthA ((hk0.symm.trans h : b.key 0 = _))), ⟨a5, e5, z5, w5⟩, ⟨a3, e3, z3, w3⟩, hstk, hmeta, hfrm⟩

end Spl

/-! ## C. The fee-block / CPI step on the typed records -/

/-- A write footprint `W` that misses the `Dex`, `Market` and portfolio spans leaves every typed record (and the
guarded sum) untouched. -/
theorem frame_all {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState} {W : Ptr → Prop}
    (hW : MemStackOr s s' W) (hD : ∀ x, inSpan d Dex.size x → ¬ W x) (hM : ∀ x, inSpan m Market.size x → ¬ W x)
    (hP : ∀ x, inSpan p PflOff.size x → ¬ W x) :
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧
      PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
      (GSum s p → GSum s' p) :=
  ⟨Dex.read_eq_of_memStackOr pf.vd hW hD, Market.read_eq_of_memStackOr pf.vm hW hM,
    (pfl_read_frame pf hW hP).1, (pfl_read_frame pf hW hP).2, gsum_frame pf hW hP⟩

/-- Everything the tail / `commitTx` assembly needs to know about the state `sFee` right after the fee block
(`FeeCert`), relative to the entry state `s0`.  `SP` is the footprint of the fee CPI. -/
structure PostFee (d m p : Ptr) (s0 sFee : SvmState) (slotIdx : UInt64) (fee : Nat) (SP : Ptr → Prop) : Prop where
  foot : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ (PflFoot d m p x ∨ SP x) → sFee.mem x = s0.mem x
  id : DMId s0 sFee d m p
  inv : MktGlobalInv (Market.read s0 m) → DexBucketsConserved (Dex.read s0 d) →
    MktGlobalInv (Market.read sFee m) ∧ DexBucketsConserved (Dex.read sFee d) ∧
      mktFrozenFields (Market.read sFee m) = mktFrozenFields (Market.read s0 m)
  keep : MktGlobalInv (Market.read s0 m) → DexBucketsConserved (Dex.read s0 d) → GSum s0 p →
    MktGlobalInv (Market.read sFee m) ∧ DexBucketsConserved (Dex.read sFee d) ∧ GSum sFee p ∧
      mktFrozenFields (Market.read sFee m) = mktFrozenFields (Market.read s0 m)
  auth : MktGlobalInv (Market.read s0 m) → DexBucketsConserved (Dex.read s0 d) →
    (Dex.read sFee d).quoteMint = (Dex.read s0 d).quoteMint ∧ (Dex.read sFee d).vaultPda = (Dex.read s0 d).vaultPda
  vbal : (Dex.read sFee d).vaultBalance.toNat + fee = (Dex.read s0 d).vaultBalance.toNat
  act : (Leg.read sFee (legPtrAt p slotIdx)).active ≠ 0

/-- `liqFee = 0`: the fee block is a no-op. -/
theorem postFee_zero {d m p : Ptr} {s0 sFeeIn : SvmState} {slotIdx : UInt64} {SP : Ptr → Prop}
    (hC : TxCert s0 sFeeIn d m p) (hAct : (Leg.read sFeeIn (legPtrAt p slotIdx)).active ≠ 0)
    (hVb : (Dex.read sFeeIn d).vaultBalance = (Dex.read s0 d).vaultBalance) :
    PostFee d m p s0 sFeeIn slotIdx 0 SP := by
  obtain ⟨hF, hI, hK⟩ := hC
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact ⟨fun x hx hn => hF x fun h => h.elim (fun h => absurd h (by omega)) (hn ∘ Or.inl), hI,
    fun a b => ⟨(hK a b).1.1, (hK a b).1.2.2.2.2.2, (hK a b).1.2.1⟩,
    fun a b g => ⟨(hK a b).1.1, (hK a b).1.2.2.2.2.2, (hK a b).2 g, (hK a b).1.2.1⟩,
    fun a b => ⟨(hK a b).1.2.2.1, (hK a b).1.2.2.2.1⟩, congrArg UInt64.toNat hVb, hAct⟩

/-- `liqFee > 0`: the fee block (pre-CPI stores + the vault-signed CPI with footprint `SP`). -/
theorem postFee_pos {d m p : Ptr} (pf : PFrame d m p) {s0 sFeeIn sD sFee : SvmState} {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) {SP : Ptr → Prop} {liqFee : UInt64}
    (hDlo : ACC_MEM_LO.toNat ≤ d.toNat) (hMlo : ACC_MEM_LO.toNat ≤ m.toNat) (hPlo : ACC_MEM_LO.toNat ≤ p.toNat)
    (hC : TxCert s0 sFeeIn d m p) (hAct : (Leg.read sFeeIn (legPtrAt p slotIdx)).active ≠ 0)
    (hVb : (Dex.read sFeeIn d).vaultBalance = (Dex.read s0 d).vaultBalance)
    (hDMId : DMId sFeeIn sD d m p) (hDex : Dex.read sD d = feeDex (Dex.read sFeeIn d) liqFee)
    (hMkt : Market.read sD m = Market.read sFeeIn m)
    (hActD : (Leg.read sD (legPtrAt p slotIdx)).active = (Leg.read sFeeIn (legPtrAt p slotIdx)).active)
    (hMemFee : MemStackOr sFeeIn sD (PflFoot d m p))
    (hC' : (Dex.read sD d).totalCapital.toNat + liqFee.toNat = (Dex.read sFeeIn d).totalCapital.toNat)
    (hV' : (Dex.read sD d).vaultBalance.toNat + liqFee.toNat = (Dex.read sFeeIn d).vaultBalance.toNat)
    (hG : (Leg.read sFeeIn (legPtrAt p slotIdx)).active ≠ 0 → GSum sFeeIn p → GSum sD p)
    (hCPI : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SP x → sFee.mem x = sD.mem x)
    (hSPd : ∀ x, SP x → ¬ inSpan d Dex.size x) (hSPm : ∀ x, SP x → ¬ inSpan m Market.size x)
    (hSPp : ∀ x, SP x → ¬ inSpan p PflOff.size x) :
    PostFee d m p s0 sFee slotIdx liqFee.toNat SP := by
  obtain ⟨hF, hI, hK⟩ := hC
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hW : MemStackOr sD sFee (fun x => SP x ∨ x.toNat < ACC_MEM_LO.toNat) := fun x hx =>
    hCPI x (Nat.le_of_not_lt fun h => hx (Or.inr (Or.inr h))) (fun h => hx (Or.inr (Or.inl h)))
  have hdisj : ∀ (b : Ptr) (n : UInt64), (∀ x, SP x → ¬ inSpan b n x) → ACC_MEM_LO.toNat ≤ b.toNat →
      ∀ x, inSpan b n x → ¬ (SP x ∨ x.toNat < ACC_MEM_LO.toNat) := fun b n hQ hb x hQx hx' =>
    hx'.elim (hQ x · hQx) fun h => absurd hQx.1 (by omega)
  obtain ⟨eD, eM, eH, eL, eG⟩ := frame_all pf hW (hdisj d _ hSPd hDlo) (hdisj m _ hSPm hMlo) (hdisj p _ hSPp hPlo)
  have eMk : Market.read sFee m = Market.read sFeeIn m := eM.trans hMkt
  have eDf : Dex.read sFee d = feeDex (Dex.read sFeeIn d) liqFee := eD.trans hDex
  have hDB : DexBucketsConserved (Dex.read sFeeIn d) → DexBucketsConserved (Dex.read sFee d) := fun k6 => by
    simp only [DexBucketsConserved, feeDex, eDf, hDex] at k6 hC' hV' ⊢
    omega
  have hVbN := congrArg UInt64.toNat hVb
  have hVbD : (Dex.read sFee d).vaultBalance.toNat = (Dex.read sD d).vaultBalance.toNat := by rw [eD]
  refine ⟨fun x hx hn => ?_, hI.trans (hDMId.trans (dmid_of_reads eD eM eH)),
    fun a b => ⟨eMk ▸ (hK a b).1.1, hDB (hK a b).1.2.2.2.2.2, eMk ▸ (hK a b).1.2.1⟩,
    fun a b g => ⟨eMk ▸ (hK a b).1.1, hDB (hK a b).1.2.2.2.2.2, eG (hG hAct ((hK a b).2 g)), eMk ▸ (hK a b).1.2.1⟩,
    fun a b => eDf ▸ ⟨(hK a b).1.2.2.1, (hK a b).1.2.2.2.1⟩, by omega, by rwa [eL slotIdx hi, hActD]⟩
  have hnS : ¬ x.toNat < STACK_MEM_HI.toNat := by omega
  exact (hCPI x hx (hn ∘ Or.inr)).trans ((hMemFee x (·.elim hnS (hn ∘ Or.inl))).trans (hF x (·.elim hnS (hn ∘ Or.inl))))

open LeanSVM.Verify.DoStep in
/-- **Key-wise commit transport** across a step whose footprint lies in `DF ds`: if the (unique) non-duplicate slot of
`k` is not in `ds` and its `dataLen` is intact at `sFee`, the committed account of `k` is the same at `sPost` as at
`sFee`. -/
theorem commit_transport_key (hB : AgaveTxBounds c metas signers ix) {sFee sPost : SvmState} {ds : List Nat}
    (hMem : MemStackOr sFee sPost (DF c metas signers ds)) {k : Pubkey}
    (hkne : ∀ (j : Nat) (hj : j < metas.length),
      NdSlot c metas signers j hj →
      (metas[j]'hj).key = k → j ∉ ds)
    (hn : ∀ (j : Nat) (hj : j < metas.length),
      NdSlot c metas signers j hj →
      (metas[j]'hj).key = k →
      (sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset)).toNat =
        (c.acctOrEmpty (metas[j]'hj).key).data.size) :
    (commitTx c metas signers sPost).accts k = (commitTx c metas signers sFee).accts k := by
  by_cases hw : metaIsWritable metas k = true
  · obtain ⟨j, hj, hkj, hnd, -⟩ := commitTx_writable_slot c metas signers sPost hw
    subst hkj
    exact commitTx_transport_df hB hj hnd (hkne j hj hnd rfl) hw hMem (hn j hj hnd rfl)
  · rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hw),
      commitTx_readOnly_eq c metas signers sFee (Bool.eq_false_iff.mpr hw)]

section Chain2

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {w : TypedWorld} (hB : AgaveTxBounds c metas signers ix)
  (b : TxSlotBundle c metas signers ix w.progId 7) (hnd : ∀ i, b.nonDup i = true)
  {dsS : List Nat} {SP : Ptr → Prop} (hdsS : ∀ j, j ∈ dsS → j = 3 ∨ j = 5)
  (hSPsub : ∀ x, SP x → DF c metas signers dsS x)
  (hSPhdr : ∀ j : Nat, j < 7 → j ∈ dsS → ∀ x, SP x →
    ¬ inSpanNat (b.slotPtr j + 40) 32 x ∧ ¬ inSpanNat (b.slotPtr j + 80) 8 x ∧
      ¬ inSpanNat (b.slotPtr j + 88) 4 x)

include hB b hnd hdsS hSPsub hSPhdr

/-- The header fields (`owner`, `dataLen`) of **any** non-duplicate slot `j` are outside the footprint
`b.inDirtyDataSlots [0,1,2] ∪ SP` of everything up to the fee CPI (`SP ⊆ DF dsS`, missing the owner/`dataLen`/head
spans of its own slots). -/
theorem hdr_clear
    {j : Nat} (hj : j < metas.length)
    (hndj : NdSlot c metas signers j hj)
    {x : Ptr}
    (hx : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨
      inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) :
    ¬ (b.inDirtyDataSlots [0, 1, 2] x ∨ SP x) := by
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h80 : (80 : UInt64).toNat = 80 := rfl
  have hxf : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
      (c.acctOrEmpty (metas[j]'hj).key).data.size x :=
    hx.elim (fun h => (win_full hB hj hndj (by omega) h).2) fun h => (win_full hB hj hndj (by omega) h).2
  rintro (hA | hS)
  · by_cases hj3 : j < 3
    · refine hdr_not_dirtyData b (dirty := [0, 1, 2]) (i := ⟨j, by omega⟩) (hnd ⟨j, by omega⟩) x ?_ hA
      have := slot_geo hB hj hndj
      show inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 88 x
      svm_wire_arith
    · exact not_DF hB hj hndj (nmem012 (by omega)) hxf
        (inDirtySlots_sub_DF b (b.inDirtyDataSlots_sub_inDirtySlots hA))
  · obtain ⟨i, hi, hid, hndi, hfull⟩ := hSPsub x hS
    by_cases hij : i = j
    · subst hij
      have := hSPhdr i (by rcases hdsS i hid with h | h <;> omega) hid x hS
      exact hx.elim this.1 this.2.1
    · exact inSlotFull_disjoint_of_ne c metas signers ix w.progId hB hi hj hij hndi hndj hxf hfull

/-- `dataLen` of **any** non-duplicate slot at the post-fee state is the serialized one. -/
theorem dlen_fee
    {sFee : SvmState}
    (hfoot : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ (b.inDirtyDataSlots [0, 1, 2] x ∨ SP x) →
      sFee.mem x = (serializeTx c metas signers ix w.progId).mem x)
    {j : Nat} (hj : j < metas.length)
    (hndj : NdSlot c metas signers j hj) :
    (sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset)).toNat =
      (c.acctOrEmpty (metas[j]'hj).key).data.size :=
  (slot_hdr_intact_split (progId := w.progId) hB (W := fun x => b.inDirtyDataSlots [0, 1, 2] x ∨ SP x) hfoot hj
    hndj (fun _ hx => hdr_clear hB b hnd hdsS hSPsub hSPhdr hj hndj (Or.inl hx))
    (fun _ hx => hdr_clear hB b hnd hdsS hSPsub hSPhdr hj hndj (Or.inr hx))).2

/-- Transport of the fee `FeeSplOut` across the mode tail (footprint `DF dsT`), for the vault and the (foreign) dex
key, whose slots lie outside the tail's dirty slots. -/
theorem feeSplOut_c2
    {sFee sPost : SvmState} {dsT : List Nat} {fee : Nat} {sameDex : Prop}
    (hfoot : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ (b.inDirtyDataSlots [0, 1, 2] x ∨ SP x) →
      sFee.mem x = (serializeTx c metas signers ix w.progId).mem x)
    (hMem : MemStackOr sFee sPost (DF c metas signers dsT))
    (hOut : FeeSplOut w c (commitTx c metas signers sFee) fee sameDex)
    (hV : ∀ (j : Nat) (hj : j < metas.length),
      NdSlot c metas signers j hj →
      (metas[j]'hj).key = w.vaultKey → j ∉ dsT)
    (hD : ¬ sameDex → ∀ (j : Nat) (hj : j < metas.length),
      NdSlot c metas signers j hj →
      (metas[j]'hj).key = w.dexKey → j ∉ dsT) :
    FeeSplOut w c (commitTx c metas signers sPost) fee sameDex := by
  have tV := commit_transport_key hB hMem (k := w.vaultKey) hV
    (fun j hj hndj _ => dlen_fee hB b hnd hdsS hSPsub hSPhdr hfoot hj hndj)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨vA, vA', h1, h2, h3⟩ := hOut.1 h
    exact ⟨vA, vA', h1, tV.trans h2, h3⟩
  · obtain ⟨⟨vA, vA', h1, h2, h3⟩, hd⟩ := hOut.2 h
    exact ⟨⟨vA, vA', h1, tV.trans h2, h3⟩, (commit_transport_key hB hMem (hD h)
      (fun j hj hndj _ => dlen_fee hB b hnd hdsS hSPsub hSPhdr hfoot hj hndj)).trans hd⟩

end Chain2

/-! ## D. Mode 0 without `PflMmExactRead`: market invariant and authority keys -/

section Mode0

/-- Mode-0 dispatch (`WINDDOWN` close or active ADL, then victim debit / free) preserves `MktGlobalInv` and the market
authority keys under the market / dex invariants only (no `PflMmExactRead`). -/
theorem mode0_keeps_mkt {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (side : UInt8) (rawClose curSlot : UInt64) {s s' : SvmState} (hSp : StackRoom s 128)
    (h : mode0Phase m p slotIdx side rawClose curSlot s = .ok () s')
    (hI : MktGlobalInv (Market.read s m)) (hC : DexBucketsConserved (Dex.read s d)) :
    MktGlobalInv (Market.read s' m) ∧ mktFrozenFields (Market.read s' m) = mktFrozenFields (Market.read s m) := by
  unfold mode0Phase at h
  obtain ⟨st, s1, hk1, h1⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hv1, hs1⟩ := (Market.get_status_ok_iff _ _ _ _).mp hk1
  subst s1
  have fin : ∀ {sB : SvmState}, MktGlobalInv (Market.read sB m) →
      mktFrozenFields (Market.read sB m) = mktFrozenFields (Market.read s m) → StackStep s sB 48 →
      debitFreeK m p slotIdx rawClose curSlot sB = .ok () s' →
      MktGlobalInv (Market.read s' m) ∧ mktFrozenFields (Market.read s' m) = mktFrozenFields (Market.read s m) := by
    intro sB hI1 hk1 hst h2
    obtain ⟨-, -, -, -, hm, hkeys, -⟩ := debitFree_id_frame_gsum pf hi rawClose curSlot
      (StackStep.room_after (need := 40) (k := 48) (hSp.mono (by omega)) hst) h2
    exact ⟨hm hI1, hkeys.trans hk1⟩
  have arm : ∀ (sideLong : Bool) {sB : SvmState} {u : Unit},
      (if sideLong then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
       else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true) s
        = .ok u sB → debitFreeK m p slotIdx rawClose curSlot sB = .ok () s' →
      MktGlobalInv (Market.read s' m) ∧ mktFrozenFields (Market.read s' m) = mktFrozenFields (Market.read s m) := by
    intro sideLong sB u hc h2
    obtain ⟨M', c2, hK, -⟩ := closeSingleLegSide_preserves_inv pf hi sideLong rawClose true s sB rfl rfl rfl rfl
      (hSp.mono (by omega)) hI hC hc
    refine fin (c2.rm ▸ hK.1) (c2.rm ▸ hK.2.1) ?_ h2
    split at hc <;> exact StackStep.mono' (closeSingleLegSide_stack _ _ _ _ _ _ (hSp.mono (by omega)) hc) (by omega)
  split at h1
  · split at h1 <;> obtain ⟨u, sB, hkc, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h1 <;>
      first | exact arm true hkc h2 | exact arm false hkc h2
  · obtain ⟨u, sB, hkc, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h1
    obtain ⟨M', c2, hM', hA', stA⟩ :=
      adlActive_inv pf hi (Ctx.init (s := s)) (hSp.mono (by omega)) hI hC side rawClose hkc
    exact fin (c2.rm ▸ hM') (c2.rm ▸ hA') (StackStep.mono' stA (by omega)) h2

end Mode0

/-! ## E0. Bundle key facts -/

/-- The token-program slot of the vault / mint guard carries the SPL token program key. -/
theorem checkVault_tok {d : Ptr} {mint vault tok : AccountView} {s s' : SvmState}
    (h : checkDexVaultAndMint d mint vault tok s = .ok () s') : accKey s tok = splTokenProgId := by
  have e : s' = s := PureM.eq_state (vaultMint_pure d mint vault tok) h
  subst e
  unfold checkDexVaultAndMint AccountView.requireNonDup at h
  iterate 3
    obtain ⟨_, _, h0, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨_, _, hL, hR⟩ := (bind_ok_iff _ _ _ _ _).mp h0
    obtain ⟨rfl, rfl⟩ := (rawLoadU8_ok_iff ..).mp hL
    obtain ⟨_, rfl⟩ := (require_ok_iff ..).mp hR
  obtain ⟨⟨⟩, _, hT, -⟩ := (bind_ok_iff _ _ _ _ _).mp h
  exact ((Percolator.Verify.TypedVaultSpecs.kernel_checkToken_iff tok _ _).mp hT).1

section KeyFacts

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}

/-- Same-dex case: the vault guard identifies slot 5 with the real vault PDA. -/
theorem vault_key_of_dex (w : TypedWorld) {hCpi : VerifyCpiHandler} (hInv : w.Inv c)
    (b : TxSlotBundle c metas signers ix w.progId 7) (hnd : ∀ i, b.nonDup i = true)
    (hv : accKey (serializeTxWithCpi c metas signers ix w.progId hCpi) (b.slotPtr 5) =
      (Dex.read (serializeTxWithCpi c metas signers ix w.progId hCpi) (b.dataPtr 0)).vaultPda)
    {oD : ChainAcct} (e0 : c.accts (b.key 0) = some oD) (s0z : oD.data.size = Dex.size.toNat) :
    b.key 0 = w.dexKey → b.key 5 = w.vaultKey := by
  intro h0
  obtain ⟨dA, vA, hdA, hDexA, hVk, -⟩ := id hInv
  have hAD : b.acct 0 = oD := acctOrEmpty_of_some e0
  rw [h0, hdA, Option.some.injEq] at e0
  subst e0
  have h1 := Dex.readBytes_eq_read_pre b (hnd 0) (Nat.le_of_eq (by rw [hAD, s0z]))
  rw [hAD] at h1
  exact (keyPtr_read_cpi b hCpi (i := 5) (hnd 5)).symm.trans (hv.trans ((congrArg Dex.vaultPda
    ((dmp_dex_mem (serializeTxWithCpi_mem c metas signers ix w.progId hCpi) _).trans h1.symm)).trans hVk))
end KeyFacts

section FeeStage2

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}

/-- Output of the fee stage (relative to the entry state `s0 = serializeTxWithCpi …`): the SPL footprint data
`dsS / SP` and the post-fee certificate. -/
structure FeeStage (w : TypedWorld) (hCpi : VerifyCpiHandler)
    (b : TxSlotBundle c metas signers ix w.progId 7) (sFee : SvmState) (slotIdx : UInt64)
    (dsS : List Nat) (SP : Ptr → Prop) (fee : Nat) : Prop where
  hdsS : ∀ j, j ∈ dsS → j = 3 ∨ j = 5
  hSPsub : ∀ x, SP x → DF c metas signers dsS x
  hSPhdr : ∀ j : Nat, j < 7 → j ∈ dsS → ∀ x, SP x →
    ¬ inSpanNat (b.slotPtr j + 40) 32 x ∧ ¬ inSpanNat (b.slotPtr j + 80) 8 x ∧ ¬ inSpanNat (b.slotPtr j + 88) 4 x
  hSplTy : ∀ (j : Nat) (hj : j < 7), j ∈ dsS → ∀ o : ChainAcct, c.accts (b.key ⟨j, hj⟩) = some o →
    o.owner = splTokenProgId ∧ o.data.size = 165
  pf : PostFee (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (serializeTxWithCpi c metas signers ix w.progId hCpi) sFee
    slotIdx fee SP
  out1 : FeeSplOut w c (commitTx c metas signers sFee) fee (b.key 0 = w.dexKey)
  room : StackRoom sFee 328

private theorem size_le {progId : Pubkey} {n : Nat} {b : TxSlotBundle c metas signers ix progId n} {i : Fin n}
    {a : ChainAcct} {N : Nat} (e : c.accts (b.key i) = some a) (z : a.data.size = N) : N ≤ (b.acct i).data.size :=
  Nat.le_of_eq (by rw [← z, show b.acct i = a from acctOrEmpty_of_some e])

/-- `PflFoot` of the three program accounts lies in the dirty data slots `0, 1, 2`. -/
theorem foot_conv {w : TypedWorld} (b : TxSlotBundle c metas signers ix w.progId 7) (hnd : ∀ i, b.nonDup i = true)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (ds : Dex.size.toNat ≤ (b.acct 0).data.size) (ms : Market.size.toNat ≤ (b.acct 1).data.size)
    (fs : PflOff.size.toNat ≤ (b.acct 2).data.size) {SP : Ptr → Prop} {s0 s1 : SvmState}
    (h : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ (PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x ∨ SP x) →
      s1.mem x = s0.mem x) :
    ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ (b.inDirtyDataSlots [0, 1, 2] x ∨ SP x) → s1.mem x = s0.mem x :=
  fun x hx hn => h x hx (fun h' => hn (h'.imp_left (pflFoot_inDirty b hnd pf ds ms fs)))

open Percolator.Verify.TypedKernelInvPfl in
/-- Fee stage for `liqFee = 0`: nothing happens, the SPL data is empty. -/
theorem fee_stage_zero (w : TypedWorld) (hCpi : VerifyCpiHandler) (hB : AgaveTxBounds c metas signers ix)
    (hInv : w.Inv c) (b : TxSlotBundle c metas signers ix w.progId 7) (hnd : ∀ i, b.nonDup i = true)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (o0 : ∃ a, c.accts (b.key 0) = some a ∧ a.data.size = Dex.size.toNat)
    (o1 : ∃ a, c.accts (b.key 1) = some a ∧ a.data.size = Market.size.toNat)
    (o2 : ∃ a, c.accts (b.key 2) = some a ∧ a.data.size = PflOff.size.toNat)
    {slotIdx : UInt64} {sFresh sFeeIn : SvmState}
    (hC : TxCert (serializeTxWithCpi c metas signers ix w.progId hCpi) sFeeIn (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hAct : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).active ≠ 0)
    (hVb : (Dex.read sFeeIn (b.dataPtr 0)).vaultBalance =
      (Dex.read (serializeTxWithCpi c metas signers ix w.progId hCpi) (b.dataPtr 0)).vaultBalance)
    (hSp : StackRoom (serializeTxWithCpi c metas signers ix w.progId hCpi) (336 + 56 + 448 + 328))
    (hStAll : StackStep (serializeTxWithCpi c metas signers ix w.progId hCpi) sFresh 336)
    (hSt : StepOK sFresh sFeeIn 56) :
    FeeStage w hCpi b sFeeIn slotIdx [] (fun _ => False) 0 := by
  obtain ⟨a0, e0, z0⟩ := o0
  obtain ⟨a1, e1, z1⟩ := o1
  obtain ⟨a2, e2, z2⟩ := o2
  obtain ⟨n0, n1, n2, n1d, n2d⟩ := prog_keys_ne w hInv e0 z0 e1 z1 e2 z2
  have hPF := postFee_zero (SP := fun _ => False) hC hAct hVb
  have hfoot := foot_conv b hnd pf (size_le e0 z0) (size_le e1 z1) (size_le e2 z2) hPF.foot
  have hfoot' : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtyDataSlots [0, 1, 2] x →
      sFeeIn.mem x = (serializeTx c metas signers ix w.progId).mem x := fun x hx hn =>
    hfoot x hx (fun h => hn (h.elim id False.elim))
  have hWsub : ∀ x, b.inDirtyDataSlots [0, 1, 2] x → DF c metas signers [0, 1, 2] x := fun x h =>
    inDirtySlots_sub_DF b (b.inDirtyDataSlots_sub_inDirtySlots h)
  obtain ⟨dA, vA, hdA, -, -, -, hvA, -⟩ := id hInv
  exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => h.elim, fun _ _ h => absurd h List.not_mem_nil,
    fun _ _ h => absurd h List.not_mem_nil, hPF,
    liq_fee_spl_gen_bridge_zero hInv (liq_untouched hB hfoot' hWsub (off3 (fun _ => n0) (fun _ => n1) (fun _ => n2))
      fun h => by simp [h] at hvA) _ fun hne => liq_untouched hB hfoot' hWsub
      (off3 (fun _ => hne) (fun _ => n1d) (fun _ => n2d)) fun h => by simp [h] at hdA,
    (liq_fee_room hSp hStAll hSt rfl (Or.inl rfl)).2.2⟩

/-- The fee-CPI footprint (`src = slot 5`, `dst = slot 3`) misses the owner, `dataLen` and data head of slots 3 / 5. -/
theorem spl_hdr_pos {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix) (h7 : 7 ≤ metas.length)
    (nd5 : NdSlot c metas signers 5 (by omega))
    (nd3 : NdSlot c metas signers 3 (by omega)) :
    ∀ j : Nat, j ∈ [3, 5] → ∀ x, SplTransferFootprintGen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) x →
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∧
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x ∧
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 88) 4 x := by
  intro j hjm x hx
  have h5 := (slot_geo hB (i := 5) (by omega) nd5).2
  have h3 := (slot_geo hB (i := 3) (by omega) nd3).2
  have hDS := serializeTx_nonDup_disj_slots c metas signers ix progId hB (i := 5) (j := 3)
    (by omega) (by omega) (by omega) nd5 nd3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hjm
  unfold SplTransferFootprintGen at hx
  rcases hjm with rfl | rfl <;> svm_wire_arith

/-- A data span of a non-duplicate slot (within the account's data size) lies in the slot's full extent. -/
theorem dataspan_full (hB : AgaveTxBounds c metas signers ix) {progId : Pubkey} {i : Nat} (hi : i < metas.length)
    (hnd : NdSlot c metas signers i hi)
    {n : UInt64} (hn : n.toNat ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size) {x : Ptr}
    (hx : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) n x) :
    inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x := by
  have := (serializeTx_slot_info c metas signers ix progId hB hi hnd).2.1
  unfold inSlotFull
  svm_wire_arith

/-- The SPL footprint misses the data span of one of the program slots `0, 1, 2`. -/
theorem sp_clear {w : TypedWorld} (hB : AgaveTxBounds c metas signers ix)
    (b : TxSlotBundle c metas signers ix w.progId 7) (hnd : ∀ i, b.nonDup i = true)
    {dsS : List Nat} {SP : Ptr → Prop} (hdsS : ∀ j, j ∈ dsS → j = 3 ∨ j = 5)
    (hSPsub : ∀ x, SP x → DF c metas signers dsS x) {i : Nat} (hi3 : i < 3) {n : UInt64}
    (hn : n.toNat ≤ (b.acct ⟨i, by omega⟩).data.size) :
    ∀ x, SP x → ¬ inSpan (b.dataPtr i) n x := by
  have hL := b.hLen
  have hndi := b.hNonDup ⟨i, by omega⟩ (hnd ⟨i, by omega⟩)
  exact fun x hS hx => not_DF hB (by omega) hndi (fun h => absurd (hdsS i h) (by omega))
    (dataspan_full (progId := w.progId) hB (by omega) hndi hn hx) (hSPsub x hS)

open Percolator.Verify.TypedKernelInvPfl in
/-- Fee stage for `liqFee > 0`: the vault-signed CPI with footprint `SplTransferFootprintGen slot5 slot3`. -/
theorem fee_stage_pos (w : TypedWorld) (hCpi : VerifyCpiHandler) (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave w.progId hCpi)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (hInv : w.Inv c) (b : TxSlotBundle c metas signers ix w.progId 7) (hnd : ∀ i, b.nonDup i = true)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (o0 : ∃ a, c.accts (b.key 0) = some a ∧ a.data.size = Dex.size.toNat)
    (o1 : ∃ a, c.accts (b.key 1) = some a ∧ a.data.size = Market.size.toNat)
    (o2 : ∃ a, c.accts (b.key 2) = some a ∧ a.data.size = PflOff.size.toNat)
    {slotIdx : UInt64} (hi : slotIdx.toNat < 8) {sFresh sFeeIn sD sFee : SvmState} {liqFee : UInt64}
    (hC : TxCert (serializeTxWithCpi c metas signers ix w.progId hCpi) sFeeIn (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hAct : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).active ≠ 0)
    (hVb : (Dex.read sFeeIn (b.dataPtr 0)).vaultBalance =
      (Dex.read (serializeTxWithCpi c metas signers ix w.progId hCpi) (b.dataPtr 0)).vaultBalance)
    (hMPs : MPq (serializeTxWithCpi c metas signers ix w.progId hCpi) sFeeIn)
    (hMPfee : MPq sFeeIn sFee) (hMPcpi : MPq sD sFee)
    (hSp : StackRoom (serializeTxWithCpi c metas signers ix w.progId hCpi) (336 + 56 + 448 + 328))
    (hStAll : StackStep (serializeTxWithCpi c metas signers ix w.progId hCpi) sFresh 336)
    (hSt : StepOK sFresh sFeeIn 56)
    (hv : accKey (serializeTxWithCpi c metas signers ix w.progId hCpi) (b.slotPtr 5) =
      (Dex.read (serializeTxWithCpi c metas signers ix w.progId hCpi) (b.dataPtr 0)).vaultPda)
    (hVM : checkDexVaultAndMint (AccountView.dataPtr (b.slotPtr 0)) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      (serializeTxWithCpi c metas signers ix w.progId hCpi) =
        .ok () (serializeTxWithCpi c metas signers ix w.progId hCpi))
    (hDM : DMId sFeeIn sD (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hDex : Dex.read sD (b.dataPtr 0) = feeDex (Dex.read sFeeIn (b.dataPtr 0)) liqFee)
    (hMkt : Market.read sD (b.dataPtr 1) = Market.read sFeeIn (b.dataPtr 1))
    (hActD : (Leg.read sD (legPtrAt (b.dataPtr 2) slotIdx)).active =
      (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).active)
    (hMemFee : MemStackOr sFeeIn sD (PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)))
    (hspD : sD.stackSp = sFeeIn.stackSp)
    (hCapD : (Dex.read sD (b.dataPtr 0)).totalCapital.toNat + liqFee.toNat =
      (Dex.read sFeeIn (b.dataPtr 0)).totalCapital.toNat)
    (hVD : (Dex.read sD (b.dataPtr 0)).vaultBalance.toNat + liqFee.toNat =
      (Dex.read sFeeIn (b.dataPtr 0)).vaultBalance.toNat)
    (hGD : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).active ≠ 0 →
      GSum sFeeIn (b.dataPtr 2) → GSum sD (b.dataPtr 2))
    (hCPI : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (b.slotPtr 5)
      liqFee (Dex.read sFeeIn (b.dataPtr 0)).decimals TAG_DEX_VAULT (AccountView.keyPtr (b.slotPtr 0))
      (Dex.read sFeeIn (b.dataPtr 0)).vaultBump sD = .ok () sFee) :
    FeeStage w hCpi b sFee slotIdx [3, 5] (SplTransferFootprintGen (b.slotPtr 5) (b.slotPtr 3)) liqFee.toNat := by
  have hL := b.hLen
  obtain ⟨a0, e0, z0⟩ := o0
  obtain ⟨a1, e1, z1⟩ := o1
  obtain ⟨a2, e2, z2⟩ := o2
  have hds := size_le e0 z0
  have hms := size_le e1 z1
  have hfs := size_le e2 z2
  have nd := bnd b hnd
  -- runtime fields at `sD`
  have hHandD : sD.cpiHandler = hCpi := hMPcpi.1.symm.trans (hMPfee.1.trans hMPs.1)
  have hCallerD : sD.callerProgramId = pubkeyToBytes w.progId := hMPcpi.2.symm.trans (hMPfee.2.trans
    (hMPs.2.trans (serializeTx_resets_runtime c metas signers ix w.progId).2.2.2.2))
  have hb := liq_fee_sp_bounds (hSp.mono (by omega) : StackRoom _ (336 + 56 + 449)) hStAll hSt hspD
  -- `sD` agrees with the entry state outside the dirty data slots
  have hSt0 : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hAgr : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtyDataSlots [0, 1, 2] x →
      sD.mem x = b.sPre.mem x := fun x hx hn => by
    have hnS : ¬ (x.toNat < STACK_MEM_HI.toNat ∨ PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) :=
      (·.elim (fun h => by omega) fun h => hn (pflFoot_inDirty b hnd pf hds hms hfs h))
    exact (hMemFee x hnS).trans (hC.1 x hnS)
  have hTok : b.key 6 = splTokenProgId := (keyPtr_read_cpi b hCpi (i := 6) (hnd 6)).symm.trans (checkVault_tok hVM)
  obtain ⟨hout, ⟨a5, e5, z5, w5⟩, ⟨a3, e3, z3, w3⟩, hstk, hmeta, hfrm⟩ :=
    fee_spl_out w hB hPol hSig hInv b hnd hAgr hHandD hCallerD hb.1 hb.2 hTok ⟨a0, e0, z0⟩ ⟨a1, e1, z1⟩ ⟨a2, e2, z2⟩
      hCPI (vault_key_of_dex w hInv b hnd hv e0 z0)
  have hdsS : ∀ j, j ∈ [3, 5] → j = 3 ∨ j = 5 := fun j h => by simpa using h
  have hSPsub : ∀ x, SplTransferFootprintGen (b.slotPtr 5) (b.slotPtr 3) x → DF c metas signers [3, 5] x :=
    fun x hx => DF_mono (fun j hj => by simpa [or_comm] using hj) (splFoot_sub_df hB (by omega) (by omega)
      (nd 5 (by omega)) (nd 3 (by omega)) (acctOrEmpty_of_some e5 ▸ z5) (acctOrEmpty_of_some e3 ▸ z3) hx)
  have hlo : ∀ i : Nat, i < 7 → ACC_MEM_LO.toNat ≤ (b.dataPtr i).toNat := fun i hi => by
    have := slot_geo hB (by omega) (nd i hi)
    show ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)).toNat
    svm_wire_arith
  have hPF := postFee_pos pf hi (SP := SplTransferFootprintGen (b.slotPtr 5) (b.slotPtr 3)) (liqFee := liqFee)
    (hlo 0 (by omega)) (hlo 1 (by omega)) (hlo 2 (by omega)) hC hAct hVb hDM hDex hMkt hActD hMemFee hCapD hVD hGD hfrm
    (sp_clear hB b hnd hdsS hSPsub (i := 0) (by omega) hds) (sp_clear hB b hnd hdsS hSPsub (i := 1) (by omega) hms)
    (sp_clear hB b hnd hdsS hSPsub (i := 2) (by omega) hfs)
  refine ⟨hdsS, hSPsub, fun j _ => spl_hdr_pos (progId := w.progId) hB hL (nd 5 (by omega)) (nd 3 (by omega)) j,
    fun j hj hjm o ho => ?_, hPF, hout, (liq_fee_room hSp hStAll hSt hspD (Or.inr hstk)).2.2⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hjm
  rcases hjm with rfl | rfl
  · exact Option.some.inj (ho.symm.trans e3) ▸ ⟨w3, z3⟩
  · exact Option.some.inj (ho.symm.trans e5) ▸ ⟨w5, z5⟩

end FeeStage2

/-! ## E1. Runtime-metadata preservation of the fee block -/

theorem mp_liqFeeBlock (dData fData lp freeCap legLock liqFee t1 t2 t3 t4 t5 : UInt64) :
    SvmMetaPres (liqFeeBlock dData fData lp freeCap legLock liqFee t1 t2 t3 t4 t5) := by
  unfold liqFeeBlock
  ikunf
  repeat' (first | mps | exact Percolator.Verify.TypedLiqMeta.mp_cpi _ _ _ _ _ _ _ _ _ _)


/-! ## E. Main assembly -/

theorem handleLiquidate_pres (w : TypedWorld) : HandlerPres w .liquidate := by
  intro c metas signers ix hCpi sPost hB hInv hPol hSig hRun
  obtain ⟨b, slice, mode, side, n, reqQty, rawB, slotIdx, curSlot, mid, shortfall, freshCtx, sIn, sSettle, sFresh,
    hnd, pf, W0, W1, W2, o0, o1, o2, mdex, pdex, k35, hm, hv, hP⟩ :=
    liq_prefix_settle_fresh_preserves hB hCpi hRun
  obtain ⟨hU, hN, hDMP, hMD, hPD, hVM, hKN, hmode, hi, hside, hrawB, hcur, hIn, hLoc, hSettle, hFr, hStAll, -,
    liqFee, sFeeIn, sFee, hSt, hMP, hLe, hmsf, hFeeBlk, hTail⟩ := hP
  have hSp0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi (k := 2048)
    (by omega)
  obtain ⟨hC, hAct, hHdr, hLeg, hVb⟩ := prefix_chain pf hi hSp0 hIn hLoc hSettle hFr hSt
  obtain ⟨a0, e0, ow0, z0, mg0⟩ := o0
  obtain ⟨a1, e1, ow1, z1, mg1⟩ := o1
  obtain ⟨a2, e2, ow2, z2, mg2⟩ := o2
  obtain ⟨dsS, SP, fee, FS⟩ : ∃ (dsS : List Nat) (SP : Ptr → Prop) (fee : Nat),
      FeeStage w hCpi b sFee slotIdx dsS SP fee := by
    rcases liqFeeBlock_id_frame_gsum pf hi _ _ liqFee _ _ _ _ _ (congrArg PortfolioHeader.capital hHdr)
      (congrArg Leg.lockedMm hLeg) hLe hFeeBlk with
      ⟨hz, rfl⟩ | ⟨hpos, sD, hDM, hDex, hMkt, hActD, hMemFee, hspD, hCapD, hVD, hGD, -, -, hCPI⟩
    · exact ⟨[], fun _ => False, 0, fee_stage_zero w hCpi hB hInv b hnd pf ⟨_, e0, z0⟩ ⟨_, e1, z1⟩ ⟨_, e2, z2⟩ hC
        hAct hVb (hSp0.mono (by omega)) hStAll hSt⟩
    · exact ⟨[3, 5], _, liqFee.toNat, fee_stage_pos w hCpi hB hPol hSig hInv b hnd pf ⟨_, e0, z0⟩ ⟨_, e1, z1⟩
        ⟨_, e2, z2⟩ hi hC hAct hVb hMP (MPq.of_pres (mp_liqFeeBlock _ _ _ _ _ _ _ _ _ _ _) hFeeBlk)
        (MPq.of_pres (Percolator.Verify.TypedLiqMeta.mp_cpi _ _ _ _ _ _ _ _ _ _) hCPI)
        (hSp0.mono (by omega)) hStAll hSt hv hVM hDM hDex hMkt hActD hMemFee hspD hCapD hVD hGD hCPI⟩
  have hds := size_le e0 z0
  have hms := size_le e1 z1
  have hfs := size_le e2 z2
  have hL := b.hLen
  have hSt0 : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hPD : ∀ x, PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x → DF c metas signers [0, 1, 2] x := fun x hx =>
    inDirtySlots_sub_DF b (b.inDirtyDataSlots_sub_inDirtySlots (pflFoot_inDirty b hnd pf hds hms hfs hx))
  -- footprint of everything up to and including the fee block, relative to the serialized input
  have hfoot := foot_conv b hnd pf hds hms hfs FS.pf.foot
  obtain ⟨n0, n1, n2, n1d, n2d⟩ := prog_keys_ne w hInv e0 z0 e1 z1 e2 z2
  by_cases hm1 : mode = 1
  · -- mode 1
    subst hm1
    obtain ⟨hn9, lq, lo, hlq, hlo, hG⟩ := liqTail_mode1_guards _ _ _ _ _ _ _ _ _ _ _ _ _ hTail
    obtain ⟨hNum, hlen⟩ := liq_numAccounts (progId := w.progId) hB hCpi
    have h9 : 9 ≤ metas.length := by
      have := UInt64.le_iff_toNat_le.mp hn9
      rwa [(SvmStep.ok.inj (hN.symm.trans hNum)).1, hlen] at this
    have nd := bnd b hnd
    have hWfoot : ∀ x : Ptr, PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x ∨ SP x →
        x.toNat < (b.slotPtr 6).toNat := fun x hx => hx.elim
      (fun hx => df_below_ptr hB (by omega) (fun j hj => Nat.lt_of_lt_of_le (lt3 hj) (by decide)) (hPD x hx))
      fun hx => df_below_ptr hB (by omega) (fun j hj => by rcases FS.hdsS j hj with h | h <;> omega) (FS.hSPsub x hx)
    have hK0 : ∀ x, inSpan (AccountView.keyPtr (b.slotPtr 0)) 32 x →
        ¬ (PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x ∨ SP x) := by
      intro x hx
      have := slot_geo hB (i := 0) (by omega) (nd 0 (by omega))
      change inSpan (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) 32 x at hx
      have hx88 : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 88 x := by svm_wire_arith
      rintro (hW | hW)
      · exact hdr_not_dirtyData b (i := 0) (hnd 0) x hx88 (pflFoot_inDirty b hnd pf hds hms hfs hW)
      · exact not_DF hB (by omega) (nd 0 (by omega)) (fun h => by rcases FS.hdsS 0 h with h | h <;> omega)
          ⟨hx88.1, Nat.lt_of_lt_of_le hx88.2 (by omega)⟩ (FS.hSPsub x hW)
    have tkGen := fun (lq' lo' : AccountView) h1 h2 hg' => liq_taker_cursor_slots_acc hB hCpi b hnd
      (W := fun x => PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x ∨ SP x) FS.pf.foot hWfoot hK0 h9 pf hds hms
      hfs (lq := lq') (lo := lo') h1 h2 hg'
    obtain ⟨lq2, hlq2, hO⟩ := mode1_id_frame_gsum pf hi (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) (b.slotPtr 6)
      b.progIdPtr n shortfall side _ curSlot mid freshCtx rfl rfl rfl FS.room (fun lq' lo' h1 h2 hg' =>
        match (tkGen lq' lo' h1 h2 hg').2 with | ⟨g1, g2, g3, g4⟩ => ⟨g1, g2, g3, g4⟩) hTail
    have e := (SvmStep.ok.inj (hlq2.symm.trans hlq)).1
    subst e
    obtain ⟨ts, tg⟩ := tkGen lq2 lo hlq hlo hG
    obtain rfl := ts.lq_eq
    obtain ⟨oQ, eQ, owQ, zQ, mgQ⟩ := ts.acct7
    obtain ⟨n7, n7d⟩ := taker_key_ne w hInv eQ zQ
    have hz7 : (c.acctOrEmpty (metas[7]'(by omega)).key).data.size = PflOff.size.toNat := acctOrEmpty_of_some eQ ▸ zQ
    have hq7 := fun x =>
      dataspan_full (progId := w.progId) hB (i := 7) (by omega) ts.nd7 (Nat.le_of_eq hz7.symm) (x := x)
    have hWmem : MemStackOr (serializeTxWithCpi c metas signers ix w.progId hCpi) sFee
        (fun x => (PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x ∨ SP x) ∨ x.toNat < ACC_MEM_LO.toNat) :=
      fun x hx => FS.pf.foot x (Nat.le_of_not_lt fun h => hx (Or.inr (Or.inr h))) (fun h => hx (Or.inr (Or.inl h)))
    have hqclear : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) PflOff.size x →
        ¬ ((PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x ∨ SP x) ∨ x.toNat < ACC_MEM_LO.toNat) := by
      rintro x hx ((hW | hW) | hW)
      · exact pflFoot_disj tg.pf (spansDisjoint_symm tg.disj) x hx hW
      · exact not_DF hB (by omega) ts.nd7 (fun h => by rcases FS.hdsS 7 h with h | h <;> omega) (hq7 _ hx)
          (FS.hSPsub x hW)
      · exact absurd hW (Nat.not_lt.mpr (Nat.le_trans (slot_geo hB (by omega) ts.nd7).1 (hq7 _ hx).1))
    have hQrd := pfl_read_frame tg.pf hWmem hqclear
    obtain ⟨hU2, hK2, -, hVg, hQgs⟩ := hO
    have hMemT : MemStackOr sFee sPost (DF c metas signers [7, 0, 1, 2]) := by
      refine MemStackOr.weaken (fun x hx => ?_) hU2.2.2.2
      have hsub := DF_mono (c := c) (metas := metas) (signers := signers) (x := x) fun j hj =>
        List.mem_cons_of_mem 7 (l := [0, 1, 2]) hj
      exact hx.elim (hsub ∘ hPD x) (·.elim (hsub ∘ hPD x ∘ Or.inl) (·.elim (hsub ∘ hPD x ∘ Or.inr ∘ Or.inl)
        fun hx => ⟨7, by omega, by decide, ts.nd7, hq7 _ hx⟩))
    refine liq_stepFacts_of_cert_tk w hCpi hB hInv b hnd (s0 := serializeTxWithCpi c metas signers ix w.progId hCpi)
      (sPost := sPost) rfl ⟨e0, ow0, z0, mg0⟩ ⟨e1, ow1, z1, mg1⟩ ⟨e2, ow2, z2, mg2⟩ W0 W1 W2 pf mdex pdex
      (FS.pf.id.trans hU2.1) fee (by omega) ts.nd7 ts.w7 ⟨eQ, owQ, zQ, mgQ⟩ ts.sv7 ts.dex7
      ⟨hU2.2.1.2.2.2.1.trans (congrArg PortfolioHeader.magic hQrd.1),
        hU2.2.1.2.2.2.2.trans (congrArg PortfolioHeader.dex hQrd.1)⟩ (fun _ hM hC' hG hGq => ?_)
      (fun _ hM hC' => ?_) ((congrArg (·.toNat + fee) hU2.2.2.1).trans FS.pf.vbal) FS.hdsS SP FS.hSPsub FS.hSPhdr
      (fun x hx hn => ?_) FS.hSplTy
      (feeSplOut_c2 hB b hnd FS.hdsS FS.hSPsub FS.hSPhdr hfoot hMemT FS.out1
        (off_cons (fun _ => n7) (off3 (fun _ => n0) (fun _ => n1) (fun _ => n2)))
        fun hne => off_cons (fun _ => n7d) (off3 (fun _ => hne) (fun _ => n1d) (fun _ => n2d)))
    · obtain ⟨m1, c1, g1, k1⟩ := FS.pf.keep hM hC' hG
      obtain ⟨m2, c2, k2, -, -⟩ := hK2 m1 c1
      exact ⟨m2, c2, hVg FS.pf.act g1, k2.trans k1, hQgs m1 c1 (gsum_frame tg.pf hWmem hqclear hGq)⟩
    · obtain ⟨m1, c1, -⟩ := FS.pf.inv hM hC'
      obtain ⟨-, -, -, qm, vp⟩ := hK2 m1 c1
      exact ⟨qm.trans (FS.pf.auth hM hC').1, vp.trans (FS.pf.auth hM hC').2⟩
    · have hnS : ¬ x.toNat < STACK_MEM_HI.toNat := by omega
      have hnP : ¬ PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x := fun h =>
        hn (Or.inl (pflFoot_inDirty b hnd pf hds hms hfs h))
      exact (hU2.2.2.2 x fun h => h.elim hnS (·.elim hnP (·.elim (hnP ∘ Or.inl) (·.elim (hnP ∘ Or.inr ∘ Or.inl)
        fun h => hn (Or.inr (Or.inl ⟨h.1, Nat.lt_of_lt_of_le h.2 (by omega)⟩)))))).trans
        (hfoot x hx fun h => hn (h.imp_right Or.inr))
  · -- mode 0
    rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ slotIdx hm1] at hTail
    obtain ⟨tId, tDex, tMem, -, tG⟩ := mode0_id_frame_gsum pf hi side _ curSlot (FS.room.mono (by omega)) hTail
    refine liq_stepFacts_of_cert w hCpi hB hInv b hnd (s0 := serializeTxWithCpi c metas signers ix w.progId hCpi)
      (sPost := sPost) rfl ⟨e0, ow0, z0, mg0⟩ ⟨e1, ow1, z1, mg1⟩ ⟨e2, ow2, z2, mg2⟩ W0 W1 W2 pf mdex pdex
      (FS.pf.id.trans tId) fee (fun _ hM hC' hG => ?_)
      (fun _ hM hC' => (congrArg (fun D => D.quoteMint = _ ∧ D.vaultPda = _) tDex).mpr (FS.pf.auth hM hC'))
      ((congrArg (·.vaultBalance.toNat + fee) tDex).trans FS.pf.vbal) FS.hdsS SP FS.hSPsub FS.hSPhdr
      (fun x hx hn => ?_) FS.hSplTy
      (feeSplOut_c2 hB b hnd FS.hdsS FS.hSPsub FS.hSPhdr hfoot (MemStackOr.weaken hPD tMem) FS.out1
        (off3 (fun _ => n0) (fun _ => n1) (fun _ => n2)) fun hne => off3 (fun _ => hne) (fun _ => n1d) (fun _ => n2d))
    · obtain ⟨m1, c1, g1, k1⟩ := FS.pf.keep hM hC' hG
      obtain ⟨m2, k2⟩ := mode0_keeps_mkt pf hi side _ curSlot (FS.room.mono (by omega)) hTail m1 c1
      exact ⟨m2, tDex ▸ c1, tG FS.pf.act g1, k2.trans k1⟩
    · have hnS : ¬ x.toNat < STACK_MEM_HI.toNat := by omega
      exact (tMem x fun h => h.elim hnS fun h => hn (Or.inl (pflFoot_inDirty b hnd pf hds hms hfs h))).trans
        (hfoot x hx hn)

#print axioms handleLiquidate_pres

end Percolator.Verify.TypedTradeWire2
