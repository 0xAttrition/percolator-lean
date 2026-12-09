/-
  Percolator.Verify.TypedTradeWire2

  File 3 of the `handleLiquidate_pres` plan (Op 12): `handleLiquidate_pres (w : TypedWorld) : HandlerPres w .liquidate`,
  unconditionally.  Assembles `TypedLiqPhases` / `TypedLiqMode1` / `TypedLiqId` / `TypedLiqEnv4` / `TypedLiqMeta`.

  * A. `prefix_chain`: entry → fee block input as one `TxCert` (+ victim `active`, `vaultBalance`, `capital` / `lockedMm`).
  * B. fee SPL slots: `gen_pre_core`, `fee_spl_present` (the CPI success itself gives the presence, 165-byte size and SPL
       ownership of slots 3 / 5, no `SplTransferSlotsGen` assumed), `fee_spl_out` (`FeeSplOut` via `VaultXferGen`).
       `Dex.size = 136 ≠ 165` separates the dex from the SPL slots; `hProgNeSpl` is gone (`Env4.yRet`).
  * C. `PostFee` / `postFee_zero` / `postFee_pos` / `FeeStage` (`fee_stage_zero/_pos`): the state after the fee block.
       `hSPhdr` is `spl_hdr_pos` (the CPI footprint `src.data[64..129) ∪ dst.data[64..72) ∪ lamports` misses owner, `dataLen`
       and data head of slots 3 / 5), `hdr_clear`, `dlen_fee`, `commit_transport_key`, `feeSplOut_c2`.
  * D. `mode0_keeps_mkt`: mode 0 keeps `MktGlobalInv` / authority keys without `PflMmExactRead`.
  * E. `handleLiquidate_pres`: mode 0 → `liq_stepFacts_of_cert`, mode 1 (taker slot 7) → `liq_stepFacts_of_cert_tk`.
       The victim leg's `active ≠ 0` comes from `findLegLoop_active` (exported by `LiqPrefix`), the runtime fields
       `cpiHandler` / `callerProgramId` at the fee CPI from `TypedLiqMeta` (`MPq`), everything goes through `GSum`
       (no `InactiveLegsClean`, no `PflMmExactRead`).
-/
import Percolator.Verify.TypedVaultSpecs
import LeanSVM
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
  have c1 : TxCert s sIn d m p := o13_stack_cert pf hIn.1
  have c3 : TxCert sSettle sFresh d m p := o13_stack_cert pf hFr.1
  have c4 : TxCert sFresh sFeeIn d m p := o13_stack_cert pf hSt.2.1
  have hMem : MemStackOr sSettle sFeeIn (fun _ => False) := MemStackOr.trans_same hFr.1 hSt.2.1
  have hP := pfl_read_frame pf hMem (fun _ _ h => h)
  have hVb : (Dex.read sFeeIn d).vaultBalance = (Dex.read s d).vaultBalance := by
    obtain ⟨hSF, hRW⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p slotIdx ab
    obtain ⟨⟨D', M', H', L', M1, g, c, -, hV, -⟩, -, -⟩ :=
      settleAndRefreshLeg_spec pf hi curSlot ab sIn sSettle shortfall rfl rfl rfl rfl hSpIn hSF hRW hSettle
    have e1 : Dex.read sIn d = Dex.read s d := Dex.read_eq_of_memStackOr pf.vd hIn.1 (fun _ _ h => h)
    have e2 : Dex.read sFeeIn d = Dex.read sSettle d := Dex.read_eq_of_memStackOr pf.vd hMem (fun _ _ h => h)
    rw [e2, c.rd, hV, e1]
  refine ⟨((c1.trans c2).trans c3).trans c4, ?_, hP.1, hP.2 slotIdx hi, hVb⟩
  rw [hP.2 slotIdx hi, hact]; exact hA

/-! ## B. SPL fee slots: preconditions without a pre-existing `SplTransferSlotsGen` -/

section Spl

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

theorem gen_pre_core (hB : AgaveTxBounds c metas signers ix) {sMid : SvmState}
    {iTok iSrc iMint iDst iAuth : Nat} (hiTok : iTok < metas.length) (hiSrc : iSrc < metas.length)
    (hiMint : iMint < metas.length) (hiDst : iDst < metas.length) (hiAuth : iAuth < metas.length)
    (hNeSD : iSrc ≠ iDst)
    (hNdTok : ((txAccSpecs c metas signers)[iTok]'(by rw [txAccSpecs_length]; exact hiTok)).isDup = false)
    (hNdSrc : ((txAccSpecs c metas signers)[iSrc]'(by rw [txAccSpecs_length]; exact hiSrc)).isDup = false)
    (hNdMint : ((txAccSpecs c metas signers)[iMint]'(by rw [txAccSpecs_length]; exact hiMint)).isDup = false)
    (hNdDst : ((txAccSpecs c metas signers)[iDst]'(by rw [txAccSpecs_length]; exact hiDst)).isDup = false)
    (hNdAuth : ((txAccSpecs c metas signers)[iAuth]'(by rw [txAccSpecs_length]; exact hiAuth)).isDup = false)
    (hTokKey : (metas[iTok]'hiTok).key = splTokenProgId)
    (hAgreeTok : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iTok) 88 x →
      sMid.mem x = (serializeTx c metas signers ix progId).mem x)
    (hAgreeSrc : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) 253 x →
      sMid.mem x = (serializeTx c metas signers ix progId).mem x)
    (hAgreeDst : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst) 253 x →
      sMid.mem x = (serializeTx c metas signers ix progId).mem x) :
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
  have hIT := serializeTx_slot_info c metas signers ix progId hB hiTok hNdTok
  have hIS := serializeTx_slot_info c metas signers ix progId hB hiSrc hNdSrc
  have hIM := serializeTx_slot_info c metas signers ix progId hB hiMint hNdMint
  have hID := serializeTx_slot_info c metas signers ix progId hB hiDst hNdDst
  have hIA := serializeTx_slot_info c metas signers ix progId hB hiAuth hNdAuth
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDS := serializeTx_nonDup_disj_slots c metas signers ix progId hB hiSrc hiDst hNeSD hNdSrc hNdDst
  have hLenOf : ∀ (i : Nat) (hi : i < metas.length)
      (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false),
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) 253 x →
        sMid.mem x = (serializeTx c metas signers ix progId).mem x) →
      (sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + ABI.accDataLenOffset)).toNat =
        (c.acctOrEmpty (metas[i]'hi).key).data.size := by
    intro i hi hnd hAg
    have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
    have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 80 := by
      have : ABI.accDataLenOffset.toNat = 80 := rfl
      rw [u64_add_toNat_noWrap (by have := hI.2.1; omega), this]
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [readU64_eq_of_memEqRange (s1 := sMid) (s2 := serializeTx c metas signers ix progId)
      (by have := hI.2.1; omega)
      (fun x hx => hAg x ⟨by unfold inSpan at hx; omega, by unfold inSpan at hx; omega⟩),
      hI.2.2.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hI.2.1; omega)]
  have hLS := hLenOf iSrc hiSrc hNdSrc hAgreeSrc
  have hLD := hLenOf iDst hiDst hNdDst hAgreeDst
  have h253 : (253 : UInt64).toNat = 253 := rfl
  refine ⟨hIT.1, by have := hIT.2.1; omega,
    (slot_key_eq_agree hB hiTok hNdTok (by decide) hAgreeTok).trans hTokKey,
    hIS.1, by have := hIS.2.1; omega, hID.1, by have := hID.2.1; omega, hIM.1, by have := hIM.2.1; omega,
    hIA.1, by have := hIA.2.1; omega,
    by rw [slot_key_eq_agree hB hiSrc hNdSrc (by decide) hAgreeSrc,
        slot_key_eq_agree hB hiDst hNdDst (by decide) hAgreeDst]
       exact txAccSpecs_nonDup_key_ne c metas signers hiSrc hiDst hNeSD hNdSrc hNdDst,
    by unfold spansDisjoint; omega, hLS, hLD⟩

/-- Existence of a present account from a positive data size of `acctOrEmpty`. -/
theorem acct_some_of_size {k : Pubkey} (h : (c.acctOrEmpty k).data.size ≠ 0) : ∃ a, c.accts k = some a := by
  cases hc : c.accts k with
  | none => unfold Chain.acctOrEmpty at h; rw [hc] at h; exact absurd rfl h
  | some a => exact ⟨a, rfl⟩

theorem acctOrEmpty_of_some {k : Pubkey} {a : ChainAcct} (h : c.accts k = some a) : c.acctOrEmpty k = a := by
  unfold Chain.acctOrEmpty; rw [h]

/-- **The fee CPI's source / destination are present SPL-owned 165-byte accounts**, derived from the successful
vault-signed `TransferChecked` itself (no `SplTransferSlotsGen` is assumed). -/
theorem fee_spl_present {w : TypedWorld} {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave w.progId hCpi) {sMid sF : SvmState}
    {iTok iSrc iMint iDst iAuth : Nat} (hiTok : iTok < metas.length) (hiSrc : iSrc < metas.length)
    (hiMint : iMint < metas.length) (hiDst : iDst < metas.length) (hiAuth : iAuth < metas.length)
    (hNeSD : iSrc ≠ iDst)
    (hNdTok : ((txAccSpecs c metas signers)[iTok]'(by rw [txAccSpecs_length]; exact hiTok)).isDup = false)
    (hNdSrc : ((txAccSpecs c metas signers)[iSrc]'(by rw [txAccSpecs_length]; exact hiSrc)).isDup = false)
    (hNdMint : ((txAccSpecs c metas signers)[iMint]'(by rw [txAccSpecs_length]; exact hiMint)).isDup = false)
    (hNdDst : ((txAccSpecs c metas signers)[iDst]'(by rw [txAccSpecs_length]; exact hiDst)).isDup = false)
    (hNdAuth : ((txAccSpecs c metas signers)[iAuth]'(by rw [txAccSpecs_length]; exact hiAuth)).isDup = false)
    (hTokKey : (metas[iTok]'hiTok).key = splTokenProgId)
    (hAgreeTok : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iTok) 88 x →
      sMid.mem x = (serializeTx c metas signers ix w.progId).mem x)
    (hAgreeSrc : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) 253 x →
      sMid.mem x = (serializeTx c metas signers ix w.progId).mem x)
    (hAgreeDst : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst) 253 x →
      sMid.mem x = (serializeTx c metas signers ix w.progId).mem x)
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
  have hsp := tokenTransferCheckedSigned_general_ok_spec hPol hHand hSpLo hSpHi hTokLo hTokNW hTokId
    hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW hSeedLo hSeedNW hDist hDisj hOk
  obtain ⟨hsp1, hch, hcp, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hFr, -, h30, h31, h32, h33, -, -⟩ := hsp
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have z1 : (c.acctOrEmpty (metas[iSrc]'hiSrc).key).data.size = 165 := by
    rw [← hLS, congrArg UInt64.toNat h32, h165]
  have z2 : (c.acctOrEmpty (metas[iDst]'hiDst).key).data.size = 165 := by
    rw [← hLD, congrArg UInt64.toNat h33, h165]
  obtain ⟨a1, e1⟩ := acct_some_of_size (c := c) (k := (metas[iSrc]'hiSrc).key) (by rw [z1]; decide)
  obtain ⟨a2, e2⟩ := acct_some_of_size (c := c) (k := (metas[iDst]'hiDst).key) (by rw [z2]; decide)
  have o1 := slot_owner_eq_agree (progId := w.progId) hB hiSrc hNdSrc (by decide : 88 ≤ 253) hAgreeSrc
  have o2 := slot_owner_eq_agree (progId := w.progId) hB hiDst hNdDst (by decide : 88 ≤ 253) hAgreeDst
  refine ⟨⟨a1, e1, by rw [acctOrEmpty_of_some e1] at z1; exact z1, ?_⟩,
    ⟨a2, e2, by rw [acctOrEmpty_of_some e2] at z2; exact z2, ?_⟩, hsp1, ⟨hch, hcp⟩, hFr⟩
  · rw [acctOrEmpty_of_some e1] at o1; rw [← o1]; exact h30
  · rw [acctOrEmpty_of_some e2] at o2; rw [← o2]; exact h31

/-- Agreement of a state with the serialized input on a window of a slot that is not in the dirty list `ds0`. -/
theorem agree_slot (hB : AgaveTxBounds c metas signers ix) {i : Nat} (hi : i < metas.length)
    (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    {ds0 : List Nat} (hnot : i ∉ ds0) {n : Nat} (hn : n ≤ 253) {W : Ptr → Prop}
    (hW : ∀ x, W x → DF c metas signers ds0 x) {sD : SvmState}
    (hAgr : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x → sD.mem x = (serializeTx c metas signers ix progId).mem x) :
    ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) n x →
      sD.mem x = (serializeTx c metas signers ix progId).mem x := by
  intro x hx
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
  have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hxf : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
      (c.acctOrEmpty (metas[i]'hi).key).data.size x := by
    unfold inSlotFull inSpanNat; unfold inSpanNat at hx; omega
  refine hAgr x (by unfold inSpanNat at hx; have := hI.1; omega) (fun hWx => ?_)
  obtain ⟨j, hj, hjd, hndj, hfull⟩ := hW x hWx
  exact inSlotFull_disjoint_of_ne c metas signers ix progId hB hj hi (fun e => hnot (e ▸ hjd)) hndj hnd hxf hfull

open Percolator.Verify.TypedCommitAndSplBridge (MidAgrees) in
/-- `MidAgrees` for a key whose nondup slots all lie outside the dirty list `ds0`. -/
theorem mid_agrees (hB : AgaveTxBounds c metas signers ix) {ds0 : List Nat} {W : Ptr → Prop}
    (hW : ∀ x, W x → DF c metas signers ds0 x) {sD : SvmState}
    (hAgr : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x → sD.mem x = (serializeTx c metas signers ix progId).mem x)
    {k : Pubkey} {a : ChainAcct} (hk : c.accts k = some a)
    (hkne : ∀ (j : Nat) (hj : j < metas.length), j ∈ ds0 →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      (metas[j]'hj).key ≠ k) :
    MidAgrees c metas signers ix progId sD k a := by
  intro j hj hkj hnd x hx
  have hnot : j ∉ ds0 := fun hm => hkne j hj hm hnd hkj
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 :=
    u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; have := hI.2.1; omega)
  have hxf : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
      (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
    rw [hkj, acctOrEmpty_of_some hk]
    unfold inSlotFull inSpanNat; unfold inSpanNat at hx; rw [h40] at hx; omega
  refine hAgr x (by unfold inSpanNat at hx; rw [h40] at hx; have := hI.1; omega) (fun hWx => ?_)
  obtain ⟨i, hi, hid, hndi, hfull⟩ := hW x hWx
  exact inSlotFull_disjoint_of_ne c metas signers ix progId hB hi hj (fun e => hnot (e ▸ hid)) hndi hnd hxf hfull

/-- Chain-level outcome of the vault-signed fee transfer (`sD ⟶ sF`): `FeeSplOut` at `commitTx … sF`, plus the facts that
slots 5 (vault) and 3 (`liqTok`) of the bundle are present SPL-owned 165-byte accounts. -/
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
  have ag : ∀ (i : Nat) (hi : i < 7) (n : Nat), 3 ≤ i → n ≤ 253 →
      ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) n x →
        sD.mem x = (serializeTx c metas signers ix w.progId).mem x := fun i hi n h3 hn =>
    agree_slot hB (by omega) (b.hNonDup ⟨i, hi⟩ (hnd ⟨i, hi⟩)) (by simp; omega) hn hW hAgr
  have nd : ∀ (i : Nat) (hi : i < 7),
      ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; omega)).isDup = false := fun i hi =>
    b.hNonDup ⟨i, hi⟩ (hnd ⟨i, hi⟩)
  have hI0 := serializeTx_slot_info c metas signers ix w.progId hB (j := 0) (by omega) (nd 0 (by omega))
  have hK0 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
    (by have := hI0.2.1; omega)
  have hSeedLo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.slotPtr 0)).toNat := by
    have e0 : b.slotPtr 0 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 := rfl
    rw [e0, hK0]; have := hI0.1; omega
  have hSeedNW : (AccountView.keyPtr (b.slotPtr 0)).toNat + 32 < 2 ^ 64 := by
    have e0 : b.slotPtr 0 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 := rfl
    rw [e0, hK0]; have := hI0.2.1; omega
  obtain ⟨⟨a5, e5, z5, w5⟩, ⟨a3, e3, z3, w3⟩, hstk, hmeta, hfrm⟩ := fee_spl_present (w := w) hB hPol (iTok := 6) (iSrc := 5)
    (iMint := 4) (iDst := 3) (iAuth := 5) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (nd 6 (by omega)) (nd 5 (by omega)) (nd 4 (by omega)) (nd 3 (by omega)) (nd 5 (by omega)) hTok
    (ag 6 (by omega) 88 (by omega) (by omega)) (ag 5 (by omega) 253 (by omega) (by omega))
    (ag 3 (by omega) 253 (by omega) (by omega)) hHand hSpLo hSpHi
    hSeedLo hSeedNW hOk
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
      hSeedLo := hSeedLo, hSeedNW := hSeedNW, hOk := hOk, hSrcAuth := rfl }
  -- the seed pointer reads the key of slot 0
  have hk0 : readPubkey sD (AccountView.keyPtr (b.slotPtr 0)) = b.key 0 := by
    have e0 : b.slotPtr 0 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 := rfl
    have := slot_key_eq_agree (progId := w.progId) (sMid := sD) hB (i := 0) (by omega) (nd 0 (by omega))
      (n := 88) (by omega) (fun x hx => hAgr x (by unfold inSpanNat at hx; have := hI0.1; omega)
        (hdr_not_dirtyData b (dirty := [0, 1, 2]) (i := 0) (hnd 0) x (by
          show inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 88 x
          have h88 : (88 : UInt64).toNat = 88 := rfl
          unfold inSpan; unfold inSpanNat at hx; omega)))
    exact this
  obtain ⟨dA, vA, hdA, hDexA, -, -, hvA, hvI, -, -, hvDel, -, -, -⟩ := id hInv
  obtain ⟨a0, e0, s0z⟩ := o0
  obtain ⟨a1, e1, s1z⟩ := o1
  obtain ⟨a2, e2, s2z⟩ := o2
  have c136 : Dex.size.toNat = 136 := rfl
  have c464 : Market.size.toNat = 464 := rfl
  have c976 : PflOff.size.toNat = 976 := rfl
  have hMid : readPubkey sD X.keySeedPtr ≠ w.dexKey → ∀ (k : Pubkey) (a : ChainAcct),
      (k = w.vaultKey ∨ k = w.dexKey) → c.accts k = some a →
      Percolator.Verify.TypedCommitAndSplBridge.MidAgrees c metas signers ix w.progId sD k a := by
    intro hne k a hk hka
    refine mid_agrees hB (W := b.inDirtyDataSlots [0, 1, 2]) hW hAgr hka ?_
    intro j hj hjm hndj hjk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hjm
    have hne0 : b.key 0 ≠ w.dexKey := fun h => hne (by
      show readPubkey sD (AccountView.keyPtr (b.slotPtr 0)) = _; rw [hk0]; exact h)
    have same : ∀ (aj : ChainAcct), c.accts (metas[j]'hj).key = some aj → a = aj := fun aj h => by
      rw [hjk, hka] at h; exact Option.some.inj h
    have h165 : vA.data.size = 165 := hvI.2.1
    have h136 : dA.data.size = 136 := by have := hDexA.2.1; omega
    have eA : (k = w.vaultKey → a = vA) := fun hv => by rw [hv, hvA] at hka; exact (Option.some.inj hka).symm
    have eD : (k = w.dexKey → a = dA) := fun hv => by rw [hv, hdA] at hka; exact (Option.some.inj hka).symm
    rcases hjm with h | h | h <;> subst h
    · have hs := same a0 e0
      rcases hk with hv | hv
      · have h1 : a0.data.size = 165 := by rw [← hs, eA hv]; exact h165
        omega
      · exact hne0 (hjk.trans hv)
    · have hs := same a1 e1
      rcases hk with hv | hv
      · have h1 : a1.data.size = 165 := by rw [← hs, eA hv]; exact h165
        omega
      · have h1 : a1.data.size = 136 := by rw [← hs, eD hv]; exact h136
        omega
    · have hs := same a2 e2
      rcases hk with hv | hv
      · have h1 : a2.data.size = 165 := by rw [← hs, eA hv]; exact h165
        omega
      · have h1 : a2.data.size = 136 := by rw [← hs, eD hv]; exact h136
        omega
  have hbr := liq_fee_spl_gen_bridge_pos (w := w) X hInv hMid amount.toNat rfl
    (fun h => hAuthA ((hk0.symm.trans h : b.key 0 = _)))
  have hbr' : FeeSplOut w c (commitTx c metas signers sF) amount.toNat
      (readPubkey sD (AccountView.keyPtr (b.slotPtr 0)) = w.dexKey) := hbr
  rw [hk0] at hbr'
  exact ⟨hbr', ⟨a5, e5, z5, w5⟩, ⟨a3, e3, z3, w3⟩, hstk, hmeta, hfrm⟩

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
  refine ⟨fun x hx hn => ?_, hI, fun a b => ?_, fun a b g => ?_, fun a b => ?_, ?_, hAct⟩
  · exact hF x (fun h => by rcases h with h | h; omega; exact hn (Or.inl h))
  · obtain ⟨⟨k1, k2, -, -, -, k6⟩, -⟩ := hK a b
    exact ⟨k1, k6, k2⟩
  · obtain ⟨⟨k1, k2, -, -, -, k6⟩, hg⟩ := hK a b
    exact ⟨k1, k6, hg g, k2⟩
  · obtain ⟨⟨-, -, k3, k4, -, -⟩, -⟩ := hK a b
    exact ⟨k3, k4⟩
  · rw [hVb]; rfl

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
      ∀ x, inSpan b n x → ¬ (SP x ∨ x.toNat < ACC_MEM_LO.toNat) := by
    intro b n hQ hb x hQx hx'
    rcases hx' with h | h
    · exact hQ x h hQx
    · have := hQx.1; omega
  obtain ⟨eD, eM, eH, eL, eG⟩ := frame_all pf hW (hdisj d _ hSPd hDlo) (hdisj m _ hSPm hMlo) (hdisj p _ hSPp hPlo)
  refine ⟨fun x hx hn => ?_, hI.trans (hDMId.trans (dmid_of_reads eD eM eH)), fun a b => ?_, fun a b g => ?_, fun a b => ?_, ?_, ?_⟩
  · have hnS : ¬ x.toNat < STACK_MEM_HI.toNat := by omega
    have h1 := hCPI x hx (fun h => hn (Or.inr h))
    have h2 := hMemFee x (fun h => by rcases h with h | h; exact hnS h; exact hn (Or.inl h))
    have h3 := hF x (fun h => by rcases h with h | h; exact hnS h; exact hn (Or.inl (by exact h)))
    exact h1.trans (h2.trans h3)
  · obtain ⟨⟨k1, k2, -, -, -, k6⟩, -⟩ := hK a b
    refine ⟨by rw [eM, hMkt]; exact k1, ?_, by rw [eM, hMkt]; exact k2⟩
    rw [eD]
    unfold DexBucketsConserved at k6 ⊢
    rw [hDex] at hC' hV' ⊢
    unfold feeDex at hC' hV' ⊢
    simp only at hC' hV' ⊢
    omega
  · obtain ⟨⟨k1, k2, -, -, -, k6⟩, hg⟩ := hK a b
    refine ⟨by rw [eM, hMkt]; exact k1, ?_, eG (hG hAct (hg g)), by rw [eM, hMkt]; exact k2⟩
    rw [eD]
    unfold DexBucketsConserved at k6 ⊢
    rw [hDex] at hC' hV' ⊢
    unfold feeDex at hC' hV' ⊢
    simp only at hC' hV' ⊢
    omega
  · obtain ⟨⟨-, -, k3, k4, -, -⟩, -⟩ := hK a b
    rw [eD, hDex]
    exact ⟨k3, k4⟩
  · rw [eD]; have := congrArg UInt64.toNat hVb; omega
  · rw [eL slotIdx hi, hActD]; exact hAct

open LeanSVM.Verify.DoStep in
/-- **Key-wise commit transport** across a step whose footprint lies in `DF ds`: if the (unique) non-duplicate slot of
`k` is not in `ds` and its `dataLen` is intact at `sFee`, the committed account of `k` is the same at `sPost` as at
`sFee`. -/
theorem commit_transport_key (hB : AgaveTxBounds c metas signers ix) {sFee sPost : SvmState} {ds : List Nat}
    (hMem : MemStackOr sFee sPost (DF c metas signers ds)) {k : Pubkey}
    (hkne : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      (metas[j]'hj).key = k → j ∉ ds)
    (hn : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      (metas[j]'hj).key = k →
      (sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset)).toNat =
        (c.acctOrEmpty (metas[j]'hj).key).data.size) :
    (commitTx c metas signers sPost).accts k = (commitTx c metas signers sFee).accts k := by
  by_cases hw : metaIsWritable metas k = true
  · obtain ⟨j, hj, hkj, hnd, -⟩ := commitTx_writable_slot c metas signers sPost hw
    have h := commitTx_transport_df hB hj hnd (hkne j hj hnd hkj) (by rw [hkj]; exact hw) hMem (hn j hj hnd hkj)
    rw [hkj] at h; exact h
  · rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hw),
      commitTx_readOnly_eq c metas signers sFee (Bool.eq_false_iff.mpr hw)]

section Chain2

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}

/-- The header fields (`owner`, `dataLen`) of **any** non-duplicate slot `j` are outside the footprint
`b.inDirtyDataSlots [0,1,2] ∪ SP` of everything up to the fee CPI (`SP ⊆ DF dsS`, missing the owner/`dataLen`/head
spans of its own slots). -/
theorem hdr_clear {w : TypedWorld} (hB : AgaveTxBounds c metas signers ix)
    (b : TxSlotBundle c metas signers ix w.progId 7) (hnd : ∀ i, b.nonDup i = true)
    {dsS : List Nat} {SP : Ptr → Prop} (hdsS : ∀ j, j ∈ dsS → j = 3 ∨ j = 5)
    (hSPsub : ∀ x, SP x → DF c metas signers dsS x)
    (hSPhdr : ∀ j : Nat, j < 7 → j ∈ dsS → ∀ x, SP x →
      ¬ inSpanNat (b.slotPtr j + 40) 32 x ∧ ¬ inSpanNat (b.slotPtr j + 80) 8 x ∧
        ¬ inSpanNat (b.slotPtr j + 88) 4 x)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {x : Ptr}
    (hx : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨
      inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) :
    ¬ (b.inDirtyDataSlots [0, 1, 2] x ∨ SP x) := by
  have hI := serializeTx_slot_info c metas signers ix w.progId hB hj hndj
  have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 :=
    u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; have := hI.2.1; omega)
  have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 :=
    u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; have := hI.2.1; omega)
  have hxf : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
      (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
    unfold inSlotFull inSpanNat
    rcases hx with hx | hx <;> (unfold inSpanNat at hx; omega)
  rintro (hA | hS)
  · by_cases hj3 : j < 3
    · refine hdr_not_dirtyData b (dirty := [0, 1, 2]) (i := ⟨j, by omega⟩) (hnd ⟨j, by omega⟩) x ?_ hA
      show inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 88 x
      have h88 : (88 : UInt64).toNat = 88 := rfl
      unfold inSpan; rcases hx with hx | hx <;> (unfold inSpanNat at hx; omega)
    · obtain ⟨i, hi, hid, hndi, hfull⟩ := inDirtySlots_sub_DF b (b.inDirtyDataSlots_sub_inDirtySlots hA)
      have hij : i ≠ j := by simp at hid; omega
      exact inSlotFull_disjoint_of_ne c metas signers ix w.progId hB hi hj hij hndi hndj hxf hfull
  · obtain ⟨i, hi, hid, hndi, hfull⟩ := hSPsub x hS
    by_cases hij : i = j
    · subst hij
      have hi7 : i < 7 := by rcases hdsS i hid with h | h <;> omega
      have := hSPhdr i hi7 hid x hS
      rcases hx with hx | hx
      · exact this.1 (by have e : b.slotPtr i = accPtr ACC_MEM_LO (txAccSpecs c metas signers) i := rfl
                         rw [e]; exact hx)
      · exact this.2.1 (by have e : b.slotPtr i = accPtr ACC_MEM_LO (txAccSpecs c metas signers) i := rfl
                           rw [e]; exact hx)
    · exact inSlotFull_disjoint_of_ne c metas signers ix w.progId hB hi hj hij hndi hndj hxf hfull

/-- `dataLen` of **any** non-duplicate slot at the post-fee state is the serialized one. -/
theorem dlen_fee {w : TypedWorld} (hB : AgaveTxBounds c metas signers ix)
    (b : TxSlotBundle c metas signers ix w.progId 7) (hnd : ∀ i, b.nonDup i = true)
    {dsS : List Nat} {SP : Ptr → Prop} (hdsS : ∀ j, j ∈ dsS → j = 3 ∨ j = 5)
    (hSPsub : ∀ x, SP x → DF c metas signers dsS x)
    (hSPhdr : ∀ j : Nat, j < 7 → j ∈ dsS → ∀ x, SP x →
      ¬ inSpanNat (b.slotPtr j + 40) 32 x ∧ ¬ inSpanNat (b.slotPtr j + 80) 8 x ∧
        ¬ inSpanNat (b.slotPtr j + 88) 4 x)
    {sFee : SvmState}
    (hfoot : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ (b.inDirtyDataSlots [0, 1, 2] x ∨ SP x) →
      sFee.mem x = (serializeTx c metas signers ix w.progId).mem x)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    (sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset)).toNat =
      (c.acctOrEmpty (metas[j]'hj).key).data.size :=
  (slot_hdr_intact_split (progId := w.progId) hB (W := fun x => b.inDirtyDataSlots [0, 1, 2] x ∨ SP x) hfoot hj hndj
    (fun _ hx => hdr_clear hB b hnd hdsS hSPsub hSPhdr hj hndj (Or.inl hx))
    (fun _ hx => hdr_clear hB b hnd hdsS hSPsub hSPhdr hj hndj (Or.inr hx))).2

/-- Transport of the fee `FeeSplOut` across the mode tail (footprint `DF dsT`), for the vault and the (foreign) dex
key, whose slots lie outside the tail's dirty slots. -/
theorem feeSplOut_c2 {w : TypedWorld} (hB : AgaveTxBounds c metas signers ix)
    (b : TxSlotBundle c metas signers ix w.progId 7) (hnd : ∀ i, b.nonDup i = true)
    {dsS : List Nat} {SP : Ptr → Prop} (hdsS : ∀ j, j ∈ dsS → j = 3 ∨ j = 5)
    (hSPsub : ∀ x, SP x → DF c metas signers dsS x)
    (hSPhdr : ∀ j : Nat, j < 7 → j ∈ dsS → ∀ x, SP x →
      ¬ inSpanNat (b.slotPtr j + 40) 32 x ∧ ¬ inSpanNat (b.slotPtr j + 80) 8 x ∧
        ¬ inSpanNat (b.slotPtr j + 88) 4 x)
    {sFee sPost : SvmState} {dsT : List Nat} {fee : Nat} {sameDex : Prop}
    (hfoot : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ (b.inDirtyDataSlots [0, 1, 2] x ∨ SP x) →
      sFee.mem x = (serializeTx c metas signers ix w.progId).mem x)
    (hMem : MemStackOr sFee sPost (DF c metas signers dsT))
    (hOut : FeeSplOut w c (commitTx c metas signers sFee) fee sameDex)
    (hV : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      (metas[j]'hj).key = w.vaultKey → j ∉ dsT)
    (hD : ¬ sameDex → ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      (metas[j]'hj).key = w.dexKey → j ∉ dsT) :
    FeeSplOut w c (commitTx c metas signers sPost) fee sameDex := by
  have tV := commit_transport_key hB hMem (k := w.vaultKey) hV
    (fun j hj hndj _ => dlen_fee hB b hnd hdsS hSPsub hSPhdr hfoot hj hndj)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨vA, vA', h1, h2, h3, h4, h5, h6, h7⟩ := hOut.1 h
    exact ⟨vA, vA', h1, by rw [tV]; exact h2, h3, h4, h5, h6, h7⟩
  · obtain ⟨⟨vA, vA', h1, h2, h3, h4, h5, h6, h7⟩, hd⟩ := hOut.2 h
    have tD := commit_transport_key hB hMem (k := w.dexKey) (hD h)
      (fun j hj hndj _ => dlen_fee hB b hnd hdsS hSPsub hSPhdr hfoot hj hndj)
    exact ⟨⟨vA, vA', h1, by rw [tV]; exact h2, h3, h4, h5, h6, h7⟩, tD.trans hd⟩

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
  have f := pf.leg hi
  unfold mode0Phase at h
  obtain ⟨st, s1, hk1, h1⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hv1, hs1⟩ := (Market.get_status_ok_iff _ _ _ _).mp hk1
  have hs1' := hs1.symm; subst hs1'
  have fin : ∀ {sB : SvmState}, MktGlobalInv (Market.read sB m) →
      mktFrozenFields (Market.read sB m) = mktFrozenFields (Market.read s m) → StackStep s sB 48 →
      debitFreeK m p slotIdx rawClose curSlot sB = .ok () s' →
      MktGlobalInv (Market.read s' m) ∧ mktFrozenFields (Market.read s' m) = mktFrozenFields (Market.read s m) := by
    intro sB hI1 hk1 hst h2
    obtain ⟨-, -, -, -, hm, hkeys, -⟩ := debitFree_id_frame_gsum pf hi rawClose curSlot
      (StackStep.room_after (need := 40) (k := 48) (hSp.mono (by omega)) hst) h2
    exact ⟨hm hI1, hkeys.trans hk1⟩
  have closeArm : ∀ (sideLong : Bool) {sB : SvmState},
      (if sideLong then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
       else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true) s
        = .ok () sB → MktGlobalInv (Market.read sB m) ∧
          mktFrozenFields (Market.read sB m) = mktFrozenFields (Market.read s m) ∧ StackStep s sB 48 := by
    intro sideLong sB hc
    obtain ⟨M', c2, hK, -⟩ := closeSingleLegSide_preserves_inv pf hi sideLong rawClose true s sB rfl rfl rfl rfl
      (hSp.mono (by omega)) hI hC hc
    refine ⟨by rw [c2.rm]; exact hK.1, by rw [c2.rm]; exact hK.2.1, ?_⟩
    cases sideLong
    · have := closeSingleLegSide_stack _ _ _ _ _ _ (hSp.mono (by omega)) hc
      exact ⟨by have := this.1; omega, this.2⟩
    · have := closeSingleLegSide_stack _ _ _ _ _ _ (hSp.mono (by omega)) hc
      exact ⟨by have := this.1; omega, this.2⟩
  by_cases hw : (st == STATUS_WINDDOWN) = true
  · simp only [hw, ↓reduceIte] at h1
    by_cases hl : (side == SIDE_LONG) = true
    · simp only [hl, ↓reduceIte] at h1
      obtain ⟨u, sB, hkc, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h1
      obtain ⟨a, b', c'⟩ := closeArm true (sB := sB) hkc
      exact fin a b' c' h2
    · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨u, sB, hkc, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h1
      obtain ⟨a, b', c'⟩ := closeArm false (sB := sB) hkc
      exact fin a b' c' h2
  · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨u, sB, hkc, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h1
    obtain ⟨M', c2, hM', hA', stA⟩ := adlActive_inv pf hi (Ctx.init (s := s)) (hSp.mono (by omega)) hI hC side rawClose hkc
    exact fin (by rw [c2.rm]; exact hM') (by rw [c2.rm]; exact hA') ⟨by have := stA.1; omega, stA.2⟩ h2

end Mode0

/-! ## E0. Bundle key facts -/

/-- The token-program slot of the vault / mint guard carries the SPL token program key. -/
theorem checkVault_tok {d : Ptr} {mint vault tok : AccountView} {s s' : SvmState}
    (h : checkDexVaultAndMint d mint vault tok s = .ok () s') : accKey s tok = splTokenProgId := by
  have e : s' = s := PureM.eq_state (vaultMint_pure d mint vault tok) h
  subst e
  unfold checkDexVaultAndMint AccountView.requireNonDup at h
  rw [bind_ok_iff] at h; rcases h with ⟨_, s1, h0, h⟩
  rw [bind_ok_iff] at h0; rcases h0 with ⟨_, _, hL, hR⟩
  rcases (rawLoadU8_ok_iff ..).mp hL with ⟨rfl, rfl⟩
  rcases (require_ok_iff ..).mp hR with ⟨_, rfl⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, s1, h0, h⟩
  rw [bind_ok_iff] at h0; rcases h0 with ⟨_, _, hL, hR⟩
  rcases (rawLoadU8_ok_iff ..).mp hL with ⟨rfl, rfl⟩
  rcases (require_ok_iff ..).mp hR with ⟨_, rfl⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, s1, h0, h⟩
  rw [bind_ok_iff] at h0; rcases h0 with ⟨_, _, hL, hR⟩
  rcases (rawLoadU8_ok_iff ..).mp hL with ⟨rfl, rfl⟩
  rcases (require_ok_iff ..).mp hR with ⟨_, rfl⟩
  rw [bind_ok_iff] at h; rcases h with ⟨⟨⟩, s1, hT, h⟩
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
  have hoD : oD = dA := by
    rw [h0] at e0; rw [hdA] at e0; exact (Option.some.inj e0).symm
  have hAD : b.acct 0 = oD := by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [e0]
  have hdsz : Dex.size.toNat ≤ (b.acct 0).data.size := by rw [hAD, s0z]; exact Nat.le_refl _
  have h1 := Dex.readBytes_eq_read_pre b (hnd 0) hdsz
  rw [hAD] at h1
  have hk5 : readPubkey (serializeTxWithCpi c metas signers ix w.progId hCpi) (AccountView.keyPtr (b.slotPtr 5)) =
      b.key 5 := keyPtr_read_cpi b hCpi (i := 5) (hnd 5)
  have hv' : readPubkey (serializeTxWithCpi c metas signers ix w.progId hCpi) (AccountView.keyPtr (b.slotPtr 5)) =
      (Dex.read (serializeTxWithCpi c metas signers ix w.progId hCpi) (b.dataPtr 0)).vaultPda := hv
  have hd0 : Dex.read (serializeTxWithCpi c metas signers ix w.progId hCpi) (b.dataPtr 0) =
      Dex.read b.sPre (b.dataPtr 0) :=
    Percolator.Verify.TypedTradeWire1.dmp_dex_mem (serializeTxWithCpi_mem c metas signers ix w.progId hCpi) _
  have h1' : Dex.readBytes oD.data = Dex.read b.sPre (b.dataPtr 0) := h1
  have hf : (Dex.read b.sPre (b.dataPtr 0)).vaultPda = w.vaultKey := by
    rw [← h1', hoD]; exact hVk
  exact hk5.symm.trans (hv'.trans (by rw [hd0]; exact hf))

end KeyFacts

section FeeStage

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}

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
  have h136 : dA.data.size = 136 := by have := hDexA.2.1; omega
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h, hvA] at e0; have := Option.some.inj e0; subst this; omega
  · rw [h, hvA] at e1; have := Option.some.inj e1; subst this; omega
  · rw [h, hvA] at e2; have := Option.some.inj e2; subst this; omega
  · rw [h, hdA] at e1; have := Option.some.inj e1; subst this; omega
  · rw [h, hdA] at e2; have := Option.some.inj e2; subst this; omega

theorem taker_key_ne (w : TypedWorld) (hInv : w.Inv c) {k7 : Pubkey} {a7 : ChainAcct}
    (e7 : c.accts k7 = some a7) (z7 : a7.data.size = PflOff.size.toNat) :
    k7 ≠ w.vaultKey ∧ k7 ≠ w.dexKey := by
  obtain ⟨dA, vA, hdA, hDexA, -, -, hvA, hvI, -⟩ := id hInv
  have c136 : Dex.size.toNat = 136 := rfl
  have c976 : PflOff.size.toNat = 976 := rfl
  have h165 : vA.data.size = 165 := hvI.2.1
  have h136 : dA.data.size = 136 := by have := hDexA.2.1; omega
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, hvA] at e7; have := Option.some.inj e7; subst this; omega
  · rw [h, hdA] at e7; have := Option.some.inj e7; subst this; omega

end FeeStage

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

/-- `PflFoot` of the three program accounts lies in the dirty data slots `0, 1, 2`. -/
theorem foot_conv {w : TypedWorld} (b : TxSlotBundle c metas signers ix w.progId 7) (hnd : ∀ i, b.nonDup i = true)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (ds : Dex.size.toNat ≤ (b.acct 0).data.size) (ms : Market.size.toNat ≤ (b.acct 1).data.size)
    (fs : PflOff.size.toNat ≤ (b.acct 2).data.size) {SP : Ptr → Prop} {s0 s1 : SvmState}
    (h : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ (PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x ∨ SP x) →
      s1.mem x = s0.mem x) :
    ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ (b.inDirtyDataSlots [0, 1, 2] x ∨ SP x) → s1.mem x = s0.mem x :=
  fun x hx hn => h x hx (fun h' => hn (by
    rcases h' with h' | h'
    · exact Or.inl (pflFoot_inDirty b hnd pf ds ms fs h')
    · exact Or.inr h'))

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
  have hPF : PostFee (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (serializeTxWithCpi c metas signers ix w.progId hCpi)
      sFeeIn slotIdx 0 (fun _ => False) := postFee_zero hC hAct hVb
  have hAc : ∀ (i : Fin 7) (a : ChainAcct), c.accts (b.key i) = some a → b.acct i = a := fun i a h => by
    unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [h]
  have hfoot := foot_conv b hnd pf (by rw [hAc 0 a0 e0, z0]; exact Nat.le_refl _)
    (by rw [hAc 1 a1 e1, z1]; exact Nat.le_refl _) (by rw [hAc 2 a2 e2, z2]; exact Nat.le_refl _) hPF.foot
  have hfoot' : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtyDataSlots [0, 1, 2] x →
      sFeeIn.mem x = (serializeTx c metas signers ix w.progId).mem x := fun x hx hn =>
    hfoot x hx (fun h => hn (h.elim id (fun f => f.elim)))
  have hWsub : ∀ x, b.inDirtyDataSlots [0, 1, 2] x → DF c metas signers [0, 1, 2] x := fun x h =>
    inDirtySlots_sub_DF b (b.inDirtyDataSlots_sub_inDirtySlots h)
  obtain ⟨dA, vA, hdA, -, -, -, hvA, -⟩ := id hInv
  have hUntV := liq_untouched hB (progId := w.progId) hfoot' hWsub (k := w.vaultKey)
    (fun j hj hndj hkj hjd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hjd
      rcases hjd with rfl | rfl | rfl
      · exact n0 hkj
      · exact n1 hkj
      · exact n2 hkj) (fun h => by rw [hvA] at h; cases h)
  refine ⟨fun j h => by simp at h, fun x h => h.elim, fun j _ h => by simp at h, fun j _ h => by simp at h, hPF, ?_, ?_⟩
  · refine liq_fee_spl_gen_bridge_zero hInv hUntV _ (fun hne => ?_)
    refine liq_untouched hB (progId := w.progId) hfoot' hWsub (k := w.dexKey)
      (fun j hj hndj hkj hjd => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hjd
        rcases hjd with rfl | rfl | rfl
        · exact hne hkj
        · exact n1d hkj
        · exact n2d hkj) (fun h => by rw [hdA] at h; cases h)
  · exact (liq_fee_room hSp hStAll hSt rfl (Or.inl rfl)).2.2

/-- The fee-CPI footprint (`src = slot 5`, `dst = slot 3`) misses the owner, `dataLen` and data head of slots 3 / 5. -/
theorem spl_hdr_pos {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix) (h7 : 7 ≤ metas.length)
    (nd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    (nd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; omega)).isDup = false) :
    ∀ j : Nat, j ∈ [3, 5] → ∀ x, SplTransferFootprintGen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) x →
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∧
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x ∧
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 88) 4 x := by
  intro j hjm x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hjm
  have hI5 := serializeTx_slot_info c metas signers ix progId hB (j := 5) (by omega) nd5
  have hI3 := serializeTx_slot_info c metas signers ix progId hB (j := 3) (by omega) nd3
  have hDS := serializeTx_nonDup_disj_slots c metas signers ix progId hB (i := 5) (j := 3)
    (by omega) (by omega) (by omega) nd5 nd3
  have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hD5 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (by have := hI5.2.1; omega)
  have hD3 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (by have := hI3.2.1; omega)
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h65 : (65 : UInt64).toNat = 65 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h80 : (80 : UInt64).toNat = 80 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hL : ABI.accLamportsOffset.toNat = 72 := rfl
  have s64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 88 + 64 := by
    have := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5))
      (b := 64) (by rw [hD5, h64]; have := hI5.2.1; omega)
    rw [this, h64, hD5]
  have d64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat + 88 + 64 := by
    have := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3))
      (b := 64) (by rw [hD3, h64]; have := hI3.2.1; omega)
    rw [this, h64, hD3]
  have l5 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accLamportsOffset).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 72 := by
    have := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (b := ABI.accLamportsOffset)
      (by rw [hL]; have := hI5.2.1; omega)
    rw [this, hL]
  have l3 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accLamportsOffset).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat + 72 := by
    have := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (b := ABI.accLamportsOffset)
      (by rw [hL]; have := hI3.2.1; omega)
    rw [this, hL]
  have a5 : ∀ k : UInt64, k.toNat ≤ 88 → ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + k).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + k.toNat := fun k hk =>
    u64_add_toNat_noWrap (by have := hI5.2.1; omega)
  have a3 : ∀ k : UInt64, k.toNat ≤ 88 → ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + k).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat + k.toNat := fun k hk =>
    u64_add_toNat_noWrap (by have := hI3.2.1; omega)
  have hDS' : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 253 ≤
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat ∨
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat + 253 ≤
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat := by
    unfold spansDisjoint at hDS; omega
  unfold SplTransferFootprintGen at hx
  rcases hjm with rfl | rfl
  · refine ⟨fun hh => ?_, fun hh => ?_, fun hh => ?_⟩ <;> unfold inSpanNat at hh <;>
      (rw [a3 _ (by omega)] at hh <;> (try rw [h40] at hh) <;> (try rw [h80] at hh) <;> (try rw [h88] at hh)) <;>
      rcases hx with hx | hx | hx | hx <;> unfold inSpan at hx <;> omega
  · refine ⟨fun hh => ?_, fun hh => ?_, fun hh => ?_⟩ <;> unfold inSpanNat at hh <;>
      (rw [a5 _ (by omega)] at hh <;> (try rw [h40] at hh) <;> (try rw [h80] at hh) <;> (try rw [h88] at hh)) <;>
      rcases hx with hx | hx | hx | hx <;> unfold inSpan at hx <;> omega

/-- The SPL footprint misses the data span of one of the program slots `0, 1, 2`. -/
theorem sp_clear {w : TypedWorld} (hB : AgaveTxBounds c metas signers ix)
    (b : TxSlotBundle c metas signers ix w.progId 7) (hnd : ∀ i, b.nonDup i = true)
    {dsS : List Nat} {SP : Ptr → Prop} (hdsS : ∀ j, j ∈ dsS → j = 3 ∨ j = 5)
    (hSPsub : ∀ x, SP x → DF c metas signers dsS x) {i : Nat} (hi3 : i < 3) {n : UInt64}
    (hn : n.toNat ≤ (b.acct ⟨i, by omega⟩).data.size) :
    ∀ x, SP x → ¬ inSpan (b.dataPtr i) n x := by
  intro x hS hx
  obtain ⟨j, hj, hjd, hndj, hfull⟩ := hSPsub x hS
  have hj35 := hdsS j hjd
  have hL := b.hLen
  have hndi := b.hNonDup ⟨i, by omega⟩ (hnd ⟨i, by omega⟩)
  have hI := serializeTx_slot_info c metas signers ix w.progId hB (j := i) (by omega) hndi
  have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hD := dataPtr_toNat_of_lt (a := b.slotPtr i) (by
    have e : b.slotPtr i = accPtr ACC_MEM_LO (txAccSpecs c metas signers) i := rfl
    rw [e]; have := hI.2.1; omega)
  have e : b.slotPtr i = accPtr ACC_MEM_LO (txAccSpecs c metas signers) i := rfl
  have hacct : (b.acct ⟨i, by omega⟩).data.size = (c.acctOrEmpty (metas[i]'(by omega)).key).data.size := rfl
  have hxi : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
      (c.acctOrEmpty (metas[i]'(by omega)).key).data.size x := by
    unfold inSlotFull inSpanNat
    unfold inSpan at hx
    have hD' : (b.dataPtr i).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 88 := by
      show (AccountView.dataPtr (b.slotPtr i)).toNat = _
      rw [hD, e]
    rw [hD'] at hx
    omega
  exact inSlotFull_disjoint_of_ne c metas signers ix w.progId hB (i := j) (j := i) hj (by omega) (by omega) hndj
    hndi hxi hfull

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
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () (serializeTxWithCpi c metas signers ix w.progId hCpi))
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
  have hAc : ∀ (i : Fin 7) (a : ChainAcct), c.accts (b.key i) = some a → b.acct i = a := fun i a h => by
    unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [h]
  have hds : Dex.size.toNat ≤ (b.acct 0).data.size := by rw [hAc 0 a0 e0, z0]; exact Nat.le_refl _
  have hms : Market.size.toNat ≤ (b.acct 1).data.size := by rw [hAc 1 a1 e1, z1]; exact Nat.le_refl _
  have hfs : PflOff.size.toNat ≤ (b.acct 2).data.size := by rw [hAc 2 a2 e2, z2]; exact Nat.le_refl _
  -- runtime fields at `sD`
  have hHandD : sD.cpiHandler = hCpi := by
    have h1 := hMPcpi.1; have h2 := hMPfee.1; have h3 := hMPs.1
    rw [← h1, h2, h3]; rfl
  have hCallerD : sD.callerProgramId = pubkeyToBytes w.progId := by
    have h1 := hMPcpi.2; have h2 := hMPfee.2; have h3 := hMPs.2
    rw [← h1, h2, h3]
    exact (serializeTx_resets_runtime c metas signers ix w.progId).2.2.2.2
  have hb := liq_fee_sp_bounds (hSp.mono (by omega) : StackRoom _ (336 + 56 + 449)) hStAll hSt hspD
  -- `sD` agrees with the entry state outside the dirty data slots
  have hAgr : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtyDataSlots [0, 1, 2] x →
      sD.mem x = b.sPre.mem x := by
    intro x hx hn
    have hnS : ¬ x.toNat < STACK_MEM_HI.toNat := by
      have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega
    have hnP : ¬ PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x := fun h => hn (pflFoot_inDirty b hnd pf hds hms hfs h)
    have h1 := hMemFee x (fun h => by rcases h with h | h; exact hnS h; exact hnP h)
    have h2 := hC.1 x (fun h => by rcases h with h | h; exact hnS h; exact hnP h)
    exact h1.trans (h2.trans (serializeTxWithCpi_mem c metas signers ix w.progId hCpi ▸ rfl))
  have hTok : b.key 6 = splTokenProgId := by
    have h1 := checkVault_tok hVM
    have h2 : readPubkey (serializeTxWithCpi c metas signers ix w.progId hCpi) (AccountView.keyPtr (b.slotPtr 6)) =
        b.key 6 := keyPtr_read_cpi b hCpi (i := 6) (hnd 6)
    exact h2.symm.trans h1
  have hAuthA := vault_key_of_dex w hInv b hnd hv e0 z0
  obtain ⟨hout, ⟨a5, e5, z5, w5⟩, ⟨a3, e3, z3, w3⟩, hstk, hmeta, hfrm⟩ :=
    fee_spl_out w hB hPol hSig hInv b hnd hAgr hHandD hCallerD hb.1 hb.2 hTok ⟨a0, e0, z0⟩ ⟨a1, e1, z1⟩ ⟨a2, e2, z2⟩
      hCPI hAuthA
  have nd : ∀ (i : Nat) (hi : i < 7),
      ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; omega)).isDup = false := fun i hi =>
    b.hNonDup ⟨i, hi⟩ (hnd ⟨i, hi⟩)
  have hz5 : (c.acctOrEmpty (metas[5]'(by omega)).key).data.size = 165 := by
    have e5' : c.accts (metas[5]'(by omega)).key = some a5 := e5
    rw [acctOrEmpty_of_some e5']; exact z5
  have hz3 : (c.acctOrEmpty (metas[3]'(by omega)).key).data.size = 165 := by
    have e3' : c.accts (metas[3]'(by omega)).key = some a3 := e3
    rw [acctOrEmpty_of_some e3']; exact z3
  have hdsS : ∀ j, j ∈ [3, 5] → j = 3 ∨ j = 5 := fun j h => by simpa using h
  have hSPsub : ∀ x, SplTransferFootprintGen (b.slotPtr 5) (b.slotPtr 3) x → DF c metas signers [3, 5] x := fun x hx =>
    DF_mono (fun j hj => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; omega)
      (splFoot_sub_df hB (by omega) (by omega) (nd 5 (by omega)) (nd 3 (by omega)) hz5 hz3 hx)
  have hlo : ∀ i : Nat, i < 7 → ACC_MEM_LO.toNat ≤ (b.dataPtr i).toNat := fun i hi => by
    have hI := serializeTx_slot_info c metas signers ix w.progId hB (j := i) (by omega) (nd i hi)
    have e : b.slotPtr i = accPtr ACC_MEM_LO (txAccSpecs c metas signers) i := rfl
    have hD := dataPtr_toNat_of_lt (a := b.slotPtr i) (by rw [e]; have := hI.2.1; omega)
    show ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (b.slotPtr i)).toNat
    rw [hD, e]; have := hI.1; omega
  have hPF := postFee_pos pf hi (SP := SplTransferFootprintGen (b.slotPtr 5) (b.slotPtr 3)) (liqFee := liqFee)
    (hlo 0 (by omega)) (hlo 1 (by omega)) (hlo 2 (by omega)) hC hAct hVb hDM hDex hMkt hActD hMemFee hCapD hVD hGD hfrm
    (sp_clear hB b hnd hdsS hSPsub (i := 0) (by omega) hds) (sp_clear hB b hnd hdsS hSPsub (i := 1) (by omega) hms)
    (sp_clear hB b hnd hdsS hSPsub (i := 2) (by omega) hfs)
  refine ⟨hdsS, hSPsub, fun j hj hjm x hx => spl_hdr_pos (progId := w.progId) hB hL (nd 5 (by omega)) (nd 3 (by omega)) j hjm x hx,
    fun j hj hjm o ho => ?_, hPF, hout, (liq_fee_room hSp hStAll hSt hspD (Or.inr hstk)).2.2⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hjm
  rcases hjm with rfl | rfl
  · rw [show b.key ⟨3, hj⟩ = b.key 3 from rfl, e3] at ho; cases ho; exact ⟨w3, z3⟩
  · rw [show b.key ⟨5, hj⟩ = b.key 5 from rfl, e5] at ho; cases ho; exact ⟨w5, z5⟩

/-- A data span of a non-duplicate slot (within the account's data size) lies in the slot's full extent. -/
theorem dataspan_full (hB : AgaveTxBounds c metas signers ix) {progId : Pubkey} {i : Nat} (hi : i < metas.length)
    (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    {n : UInt64} (hn : n.toNat ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size) {x : Ptr}
    (hx : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) n x) :
    inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
  have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (by have := hI.2.1; omega)
  unfold inSlotFull inSpanNat; unfold inSpan at hx; rw [hD] at hx; omega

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
  change Percolator.Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi)
    = .ok () sPost at hRun
  obtain ⟨b, slice, mode, side, n, reqQty, rawB, slotIdx, curSlot, mid, shortfall, freshCtx, sIn, sSettle, sFresh,
    hnd, pf, W0, W1, W2, o0, o1, o2, mdex, pdex, k35, hm, hv, hP⟩ :=
    liq_prefix_settle_fresh_preserves hB hCpi hRun
  unfold LiqPrefix at hP
  obtain ⟨hU, hN, hDMP, hMD, hPD, hVM, hKN, hmode, hi, hside, hrawB, hcur, hIn, hLoc, hSettle, hFr, hStAll, -,
    liqFee, sFeeIn, sFee, hSt, hMP, hLe, hmsf, hFeeBlk, hTail⟩ := hP
  have hSp0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi (k := 2048)
    (by omega)
  have hSpFee : StackRoom (serializeTxWithCpi c metas signers ix w.progId hCpi) (336 + 56 + 448 + 328) :=
    hSp0.mono (by omega)
  obtain ⟨hC, hAct, hHdr, hLeg, hVb⟩ := prefix_chain pf hi hSp0 hIn hLoc hSettle hFr hSt
  obtain ⟨a0, e0, ow0, z0, mg0⟩ := o0
  obtain ⟨a1, e1, ow1, z1, mg1⟩ := o1
  obtain ⟨a2, e2, ow2, z2, mg2⟩ := o2
  have o0' : ∃ a, c.accts (b.key 0) = some a ∧ a.data.size = Dex.size.toNat := ⟨a0, e0, z0⟩
  have o1' : ∃ a, c.accts (b.key 1) = some a ∧ a.data.size = Market.size.toNat := ⟨a1, e1, z1⟩
  have o2' : ∃ a, c.accts (b.key 2) = some a ∧ a.data.size = PflOff.size.toNat := ⟨a2, e2, z2⟩
  obtain ⟨dsS, SP, fee, FS⟩ : ∃ (dsS : List Nat) (SP : Ptr → Prop) (fee : Nat),
      FeeStage w hCpi b sFee slotIdx dsS SP fee := by
    have hFee := liqFeeBlock_id_frame_gsum pf hi _ _ liqFee _ _ _ _ _
      (congrArg PortfolioHeader.capital hHdr) (congrArg Leg.lockedMm hLeg) hLe hFeeBlk
    rcases hFee with ⟨hz, hsF⟩ | ⟨hpos, sD, hDM, hDex, hMkt, hActD, hMemFee, hspD, hCapD, hVD, hGD, -, -, hCPI⟩
    · subst hsF
      exact ⟨[], fun _ => False, 0, fee_stage_zero w hCpi hB hInv b hnd pf o0' o1' o2' hC hAct hVb hSpFee hStAll hSt⟩
    · exact ⟨[3, 5], _, liqFee.toNat, fee_stage_pos w hCpi hB hPol hSig hInv b hnd pf o0' o1' o2' hi hC hAct hVb hMP
        (MPq.of_pres (mp_liqFeeBlock _ _ _ _ _ _ _ _ _ _ _) hFeeBlk)
        (MPq.of_pres (Percolator.Verify.TypedLiqMeta.mp_cpi _ _ _ _ _ _ _ _ _ _) hCPI)
        hSpFee hStAll hSt hv hVM hDM hDex hMkt hActD hMemFee hspD hCapD hVD hGD hCPI⟩
  have hAc : ∀ (i : Fin 7) (a : ChainAcct), c.accts (b.key i) = some a → b.acct i = a := fun i a h => by
    unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [h]
  have hds : Dex.size.toNat ≤ (b.acct 0).data.size := by rw [hAc 0 a0 e0, z0]; exact Nat.le_refl _
  have hms : Market.size.toNat ≤ (b.acct 1).data.size := by rw [hAc 1 a1 e1, z1]; exact Nat.le_refl _
  have hfs : PflOff.size.toNat ≤ (b.acct 2).data.size := by rw [hAc 2 a2 e2, z2]; exact Nat.le_refl _
  have hSt0 : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  -- footprint of everything up to and including the fee block, relative to the serialized input
  have hfoot : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ (b.inDirtyDataSlots [0, 1, 2] x ∨ SP x) →
      sFee.mem x = (serializeTx c metas signers ix w.progId).mem x := fun x hx hn =>
    (foot_conv b hnd pf hds hms hfs FS.pf.foot) x hx hn
  have hSp328 : StackRoom sFee 328 := FS.room
  by_cases hm1 : mode = 1
  · -- mode 1
    subst hm1
    obtain ⟨hn9, lq, lo, hlq, hlo, hG⟩ := liqTail_mode1_guards _ _ _ _ _ _ _ _ _ _ _ _ _ hTail
    have hnum : n = UInt64.ofNat metas.length := by
      have h1 := (liq_numAccounts (progId := w.progId) hB hCpi).1
      have h2 := hN.symm.trans h1
      injection h2
    have hlen : (UInt64.ofNat metas.length).toNat = metas.length := (liq_numAccounts (progId := w.progId) hB hCpi).2
    have h9 : 9 ≤ metas.length := by
      have := UInt64.le_iff_toNat_le.mp hn9
      rw [hnum, hlen] at this
      have h9' : (9 : UInt64).toNat = 9 := rfl
      omega
    have nd : ∀ (i : Nat) (hi : i < 7),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; omega)).isDup = false := fun i hi =>
      b.hNonDup ⟨i, hi⟩ (hnd ⟨i, hi⟩)
    have hWfoot : ∀ x : Ptr, PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x ∨ SP x →
        x.toNat < (b.slotPtr 6).toNat := by
      intro x hx
      have e6 : b.slotPtr 6 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6 := rfl
      rw [e6]
      rcases hx with hx | hx
      · exact df_below_ptr hB (ds := [0, 1, 2]) (by omega) (fun j hj => by simp at hj; omega)
          (inDirtySlots_sub_DF b (b.inDirtyDataSlots_sub_inDirtySlots (pflFoot_inDirty b hnd pf hds hms hfs hx)))
      · exact df_below_ptr hB (ds := dsS) (by omega) (fun j hj => by have := FS.hdsS j hj; omega) (FS.hSPsub x hx)
    have hK0 : ∀ x, inSpan (AccountView.keyPtr (b.slotPtr 0)) 32 x →
        ¬ (PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x ∨ SP x) := by
      intro x hx hW
      have hI0 := serializeTx_slot_info c metas signers ix w.progId hB (j := 0) (by omega) (nd 0 (by omega))
      have e0' : b.slotPtr 0 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 := rfl
      have hK := keyPtr_toNat_of_lt (a := b.slotPtr 0) (by rw [e0']; have := hI0.2.1; omega)
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have h88 : (88 : UInt64).toNat = 88 := rfl
      have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      rcases hW with hW | hW
      · refine hdr_not_dirtyData b (dirty := [0, 1, 2]) (i := 0) (hnd 0) x ?_
          (pflFoot_inDirty b hnd pf hds hms hfs hW)
        show inSpan (b.slotPtr 0) 88 x
        unfold inSpan; unfold inSpan at hx; rw [hK] at hx; omega
      · obtain ⟨j, hj, hjd, hndj, hfull⟩ := FS.hSPsub x hW
        have hj35 := FS.hdsS j hjd
        have hxf : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
            (c.acctOrEmpty (metas[0]'(by omega)).key).data.size x := by
          unfold inSlotFull inSpanNat; unfold inSpan at hx; rw [hK, e0'] at hx; omega
        exact inSlotFull_disjoint_of_ne c metas signers ix w.progId hB hj (by omega) (by omega) hndj
          (nd 0 (by omega)) hxf hfull
    have tkGen : ∀ lq' lo' : AccountView, AccountView.nextCursor (b.slotPtr 6) sFee = .ok lq' sFee →
        AccountView.nextCursor lq' sFee = .ok lo' sFee →
        TakerGuards (b.slotPtr 0) (b.slotPtr 2) lq' lo' b.progIdPtr sFee →
        TakerSlots c metas signers ix w.progId hCpi h9 lq' lo' ∧
        TakerGeom (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (AccountView.dataPtr lq')
          (AccountView.keyPtr (b.slotPtr 1)) := fun lq' lo' h1 h2 hg' =>
      liq_taker_cursor_slots_acc hB hCpi b hnd (W := fun x => PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x ∨ SP x)
        FS.pf.foot hWfoot hK0 h9 pf hds hms hfs h1 h2 hg'
    have hTk : ∀ lq' lo' : AccountView, AccountView.nextCursor (b.slotPtr 6) sFee = .ok lq' sFee →
        AccountView.nextCursor lq' sFee = .ok lo' sFee →
        TakerGuards (b.slotPtr 0) (b.slotPtr 2) lq' lo' b.progIdPtr sFee →
        TakerFrameU (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (AccountView.dataPtr lq')
          (AccountView.keyPtr (b.slotPtr 1)) := fun lq' lo' h1 h2 hg' => by
      have g := (tkGen lq' lo' h1 h2 hg').2
      exact ⟨g.pf, g.disj, g.keyDisj, g.keyNW⟩
    obtain ⟨lq2, hlq2, hO⟩ := mode1_id_frame_gsum pf hi (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) (b.slotPtr 6) b.progIdPtr n
      shortfall side _ curSlot mid freshCtx rfl rfl rfl hSp328 hTk hTail
    have hlqeq : lq2 = lq := by
      have := hlq.symm.trans hlq2
      injection this with h; exact h.symm
    subst hlqeq
    obtain ⟨ts, tg⟩ := tkGen lq2 lo hlq hlo hG
    have hq7 := ts.lq_eq
    subst hq7
    obtain ⟨oQ, eQ, owQ, zQ, mgQ⟩ := ts.acct7
    have h8 : 8 ≤ metas.length := by omega
    have hI7 := serializeTx_slot_info c metas signers ix w.progId hB (j := 7) (by omega) ts.nd7
    have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hz7 : (c.acctOrEmpty (metas[7]'(by omega)).key).data.size = PflOff.size.toNat := by
      rw [acctOrEmpty_of_some eQ]; exact zQ
    have hqclear : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) PflOff.size x →
        ¬ ((PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x ∨ SP x) ∨ x.toNat < ACC_MEM_LO.toNat) := by
      intro x hx hW
      have hxf := dataspan_full (progId := w.progId) hB (i := 7) (by omega) ts.nd7 (by rw [hz7]; exact Nat.le_refl _) hx
      have hD7 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)
        (by have := hI7.2.1; omega)
      rcases hW with (hW | hW) | hW
      · exact pflFoot_disj tg.pf (spansDisjoint_symm tg.disj) x hx hW
      · obtain ⟨j, hj, hjd, hndj, hfull⟩ := FS.hSPsub x hW
        have hj35 := FS.hdsS j hjd
        exact inSlotFull_disjoint_of_ne c metas signers ix w.progId hB hj (by omega) (by omega) hndj ts.nd7 hxf hfull
      · unfold inSpan at hx; rw [hD7] at hx; have := hI7.1; omega
    have hWmem : MemStackOr (serializeTxWithCpi c metas signers ix w.progId hCpi) sFee
        (fun x => (PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x ∨ SP x) ∨ x.toNat < ACC_MEM_LO.toNat) :=
      fun x hx => FS.pf.foot x (Nat.le_of_not_lt fun h => hx (Or.inr (Or.inr h))) (fun h => hx (Or.inr (Or.inl h)))
    have hQrd := pfl_read_frame tg.pf hWmem hqclear
    have hQg := gsum_frame tg.pf hWmem hqclear
    obtain ⟨hU2, hK2, -, hVg, hQgs⟩ := hO
    have hVbal := hU2.2.2.1
    have hTmem := hU2.2.2.2
    have hDMq := hU2.2.1
    -- the taker header / guarded sum are untouched by everything up to the fee block
    have hKeep : b.key 0 = w.dexKey →
        MktGlobalInv (Market.read (serializeTxWithCpi c metas signers ix w.progId hCpi) (b.dataPtr 1)) →
        DexBucketsConserved (Dex.read (serializeTxWithCpi c metas signers ix w.progId hCpi) (b.dataPtr 0)) →
        GSum (serializeTxWithCpi c metas signers ix w.progId hCpi) (b.dataPtr 2) →
        GSum (serializeTxWithCpi c metas signers ix w.progId hCpi)
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) →
        MktGlobalInv (Market.read sPost (b.dataPtr 1)) ∧ DexBucketsConserved (Dex.read sPost (b.dataPtr 0)) ∧
        GSum sPost (b.dataPtr 2) ∧ mktFrozenFields (Market.read sPost (b.dataPtr 1)) =
          mktFrozenFields (Market.read (serializeTxWithCpi c metas signers ix w.progId hCpi) (b.dataPtr 1)) ∧
        GSum sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) := by
      intro _ hM hC' hG hGq
      obtain ⟨m1, c1, g1, k1⟩ := FS.pf.keep hM hC' hG
      obtain ⟨m2, c2, k2, -, -⟩ := hK2 m1 c1
      exact ⟨m2, c2, hVg FS.pf.act g1, k2.trans k1, hQgs m1 c1 (hQg hGq)⟩
    have hDexAuth : b.key 0 = w.dexKey →
        MktGlobalInv (Market.read (serializeTxWithCpi c metas signers ix w.progId hCpi) (b.dataPtr 1)) →
        DexBucketsConserved (Dex.read (serializeTxWithCpi c metas signers ix w.progId hCpi) (b.dataPtr 0)) →
        (Dex.read sPost (b.dataPtr 0)).quoteMint =
          (Dex.read (serializeTxWithCpi c metas signers ix w.progId hCpi) (b.dataPtr 0)).quoteMint ∧
        (Dex.read sPost (b.dataPtr 0)).vaultPda =
          (Dex.read (serializeTxWithCpi c metas signers ix w.progId hCpi) (b.dataPtr 0)).vaultPda := by
      intro _ hM hC'
      obtain ⟨m1, c1, -⟩ := FS.pf.inv hM hC'
      obtain ⟨-, -, -, qm, vp⟩ := hK2 m1 c1
      have au := FS.pf.auth hM hC'
      exact ⟨qm.trans au.1, vp.trans au.2⟩
    have hV : (Dex.read sPost (b.dataPtr 0)).vaultBalance.toNat + fee =
        (Dex.read (serializeTxWithCpi c metas signers ix w.progId hCpi) (b.dataPtr 0)).vaultBalance.toNat := by
      have := congrArg UInt64.toNat hVbal
      have h2 := FS.pf.vbal
      omega
    have hIdQ : (PortfolioHeader.read sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))).magic =
          (PortfolioHeader.read (serializeTxWithCpi c metas signers ix w.progId hCpi)
            (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))).magic ∧
        (PortfolioHeader.read sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))).dex =
          (PortfolioHeader.read (serializeTxWithCpi c metas signers ix w.progId hCpi)
            (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))).dex := by
      obtain ⟨-, -, -, mq, dq⟩ := hDMq
      rw [mq, dq, hQrd.1]; exact ⟨rfl, rfl⟩
    have hDMs : DMId (serializeTxWithCpi c metas signers ix w.progId hCpi) sPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) :=
      FS.pf.id.trans hU2.1
    have hD7 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)
      (by have := hI7.2.1; omega)
    -- the taker data span lies in the `DDq` window (data + realloc padding)
    have hqDDq : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) PflOff.size x →
        inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))
          ((c.acctOrEmpty (metas[7]'(by omega)).key).data.size + 10240) x := fun x hx => by
      unfold inSpanNat; unfold inSpan at hx; omega
    have hTailSub : ∀ x, (PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x ∨
        PflFoot (b.dataPtr 0) (b.dataPtr 1) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) x) →
        b.inDirtyDataSlots [0, 1, 2] x ∨ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))
          ((c.acctOrEmpty (metas[7]'(by omega)).key).data.size + 10240) x := by
      intro x hx
      rcases hx with hx | hx
      · exact Or.inl (pflFoot_inDirty b hnd pf hds hms hfs hx)
      · rcases hx with hx | hx | hx
        · exact Or.inl (pflFoot_inDirty b hnd pf hds hms hfs (Or.inl hx))
        · exact Or.inl (pflFoot_inDirty b hnd pf hds hms hfs (Or.inr (Or.inl hx)))
        · exact Or.inr (hqDDq x hx)
    have hFoot : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ (b.inDirtyDataSlots [0, 1, 2] x ∨
          inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))
            ((c.acctOrEmpty (metas[7]'(by omega)).key).data.size + 10240) x ∨ SP x) →
        sPost.mem x = b.sPre.mem x := by
      intro x hx hn
      have hnS : ¬ x.toNat < STACK_MEM_HI.toNat := by omega
      have h1 := hTmem x (fun h => by
        rcases h with h | h
        · exact hnS h
        · rcases hTailSub x h with h' | h'
          · exact hn (Or.inl h')
          · exact hn (Or.inr (Or.inl h')))
      exact h1.trans (hfoot x hx (fun h => hn (by
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h))))
    obtain ⟨n0, n1, n2, n1d, n2d⟩ := prog_keys_ne w hInv e0 z0 e1 z1 e2 z2
    obtain ⟨n7, n7d⟩ := taker_key_ne w hInv eQ zQ
    have hMemT : MemStackOr sFee sPost (DF c metas signers [0, 1, 2, 7]) := by
      refine MemStackOr.weaken (fun x hx => ?_) hTmem
      rcases hTailSub x hx with h | h
      · exact DF_mono (fun j hj => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; omega)
          (inDirtySlots_sub_DF b (b.inDirtyDataSlots_sub_inDirtySlots h))
      · exact ⟨7, by omega, by simp, ts.nd7, by
          unfold inSlotFull inSpanNat; unfold inSpanNat at h; omega⟩
    have hSpl := feeSplOut_c2 hB b hnd FS.hdsS FS.hSPsub FS.hSPhdr (fee := fee) hfoot hMemT FS.out1
      (fun j hj hndj hjk hjd => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hjd
        rcases hjd with rfl | rfl | rfl | rfl
        · exact n0 hjk
        · exact n1 hjk
        · exact n2 hjk
        · exact n7 hjk)
      (fun hne j hj hndj hjk hjd => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hjd
        rcases hjd with rfl | rfl | rfl | rfl
        · exact hne hjk
        · exact n1d hjk
        · exact n2d hjk
        · exact n7d hjk)
    exact liq_stepFacts_of_cert_tk w hCpi hB hInv b hnd (s0 := serializeTxWithCpi c metas signers ix w.progId hCpi)
      (sPost := sPost) rfl ⟨e0, ow0, z0, mg0⟩ ⟨e1, ow1, z1, mg1⟩ ⟨e2, ow2, z2, mg2⟩ W0 W1 W2 pf mdex pdex hDMs fee
      h8 ts.nd7 ts.w7 ⟨eQ, owQ, zQ, mgQ⟩ ts.sv7 ts.dex7 hIdQ hKeep hDexAuth hV FS.hdsS SP FS.hSPsub FS.hSPhdr hFoot
      FS.hSplTy hSpl
  · -- mode 0
    rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ slotIdx hm1] at hTail
    obtain ⟨tId, tDex, tMem, -, tG⟩ := mode0_id_frame_gsum pf hi side _ curSlot (hSp328.mono (by omega)) hTail
    have hDMs : DMId (serializeTxWithCpi c metas signers ix w.progId hCpi) sPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) :=
      FS.pf.id.trans tId
    have hKeep : b.key 0 = w.dexKey → MktGlobalInv (Market.read (serializeTxWithCpi c metas signers ix w.progId hCpi) (b.dataPtr 1)) →
        DexBucketsConserved (Dex.read (serializeTxWithCpi c metas signers ix w.progId hCpi) (b.dataPtr 0)) →
        GSum (serializeTxWithCpi c metas signers ix w.progId hCpi) (b.dataPtr 2) →
        MktGlobalInv (Market.read sPost (b.dataPtr 1)) ∧ DexBucketsConserved (Dex.read sPost (b.dataPtr 0)) ∧
        GSum sPost (b.dataPtr 2) ∧ mktFrozenFields (Market.read sPost (b.dataPtr 1)) =
          mktFrozenFields (Market.read (serializeTxWithCpi c metas signers ix w.progId hCpi) (b.dataPtr 1)) := by
      intro _ hM hC' hG
      obtain ⟨m1, c1, g1, k1⟩ := FS.pf.keep hM hC' hG
      obtain ⟨m2, k2⟩ := mode0_keeps_mkt pf hi side _ curSlot (hSp328.mono (by omega)) hTail m1 c1
      exact ⟨m2, by rw [tDex]; exact c1, tG FS.pf.act g1, k2.trans k1⟩
    have hDexAuth : b.key 0 = w.dexKey →
        MktGlobalInv (Market.read (serializeTxWithCpi c metas signers ix w.progId hCpi) (b.dataPtr 1)) →
        DexBucketsConserved (Dex.read (serializeTxWithCpi c metas signers ix w.progId hCpi) (b.dataPtr 0)) →
        (Dex.read sPost (b.dataPtr 0)).quoteMint =
          (Dex.read (serializeTxWithCpi c metas signers ix w.progId hCpi) (b.dataPtr 0)).quoteMint ∧
        (Dex.read sPost (b.dataPtr 0)).vaultPda =
          (Dex.read (serializeTxWithCpi c metas signers ix w.progId hCpi) (b.dataPtr 0)).vaultPda := fun _ hM hC' => by
      rw [tDex]; exact FS.pf.auth hM hC'
    have hV : (Dex.read sPost (b.dataPtr 0)).vaultBalance.toNat + fee =
        (Dex.read (serializeTxWithCpi c metas signers ix w.progId hCpi) (b.dataPtr 0)).vaultBalance.toNat := by
      rw [tDex]; exact FS.pf.vbal
    have hFoot : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ (b.inDirtyDataSlots [0, 1, 2] x ∨ SP x) →
        sPost.mem x = b.sPre.mem x := by
      intro x hx hn
      have hnS : ¬ x.toNat < STACK_MEM_HI.toNat := by omega
      have hnP : ¬ PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x := fun h => hn (Or.inl (pflFoot_inDirty b hnd pf hds hms hfs h))
      have h1 := tMem x (fun h => by rcases h with h | h; exact hnS h; exact hnP h)
      exact h1.trans (hfoot x hx hn)
    -- the fee transfer outcome at the final chain
    obtain ⟨n0, n1, n2, n1d, n2d⟩ := prog_keys_ne w hInv e0 z0 e1 z1 e2 z2
    have hMemT : MemStackOr sFee sPost (DF c metas signers [0, 1, 2]) :=
      MemStackOr.weaken (fun x hx => inDirtySlots_sub_DF b (b.inDirtyDataSlots_sub_inDirtySlots
        (pflFoot_inDirty b hnd pf hds hms hfs hx))) tMem
    have hSpl := feeSplOut_c2 hB b hnd FS.hdsS FS.hSPsub FS.hSPhdr (fee := fee) hfoot hMemT FS.out1
      (fun j hj hndj hjk hjd => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hjd
        rcases hjd with rfl | rfl | rfl
        · exact n0 hjk
        · exact n1 hjk
        · exact n2 hjk)
      (fun hne j hj hndj hjk hjd => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hjd
        rcases hjd with rfl | rfl | rfl
        · exact hne hjk
        · exact n1d hjk
        · exact n2d hjk)
    exact liq_stepFacts_of_cert w hCpi hB hInv b hnd (s0 := serializeTxWithCpi c metas signers ix w.progId hCpi)
      (sPost := sPost) rfl ⟨e0, ow0, z0, mg0⟩ ⟨e1, ow1, z1, mg1⟩ ⟨e2, ow2, z2, mg2⟩ W0 W1 W2 pf mdex pdex hDMs fee
      hKeep hDexAuth hV FS.hdsS SP FS.hSPsub FS.hSPhdr hFoot FS.hSplTy hSpl

#print axioms handleLiquidate_pres

end Percolator.Verify.TypedTradeWire2
