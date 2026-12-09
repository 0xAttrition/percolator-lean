import LeanSVM
import LeanSVM.Verify.SplTokenSpecs
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedCommitAndSplBridge
import Percolator.Verify.TypedTradeWire1
import Percolator.Verify.TypedLiqMode1

/-!
# TypedLiqEnv4 -- 4-account + fee-SPL environment and cursor / SPL bridge layer for `handleLiquidate`

File 2 of the `handleLiquidate_pres` plan (kernel `_id/_frame/_gsum` lemmas live in File 1, the final assembly in
File 3).  Imports are typed-only: `TypedChainComposition`, `TypedCommitAndSplBridge`, `TypedTradeWire1`,
lean-svm's `SplTokenSpecs`, and `TypedLiqMode1` (only for `TakerGuards`, `TakerFrame`, `keyPtr_read_cpi`).

## 3. Slots 7-8 (`nextCursor`) bundle geometry (`Cursor` section)
* `liq_numAccounts`: `numAccounts` of the serialized input is `metas.length`.
* `liq_cursor_steps`, `liq_taker_cursor_slots` (+ `_acc`): through any footprint below slot 6 the cursor lands on
  `accPtr 7` / `accPtr 8`; the eight `TakerGuards` give slot-7/8 metadata (`TakerSlots`: non-dup, writable, signer,
  distinct keys, owned/magic/exact-size chain account, `.dex`/`.owner` readbacks) and the pure geometry `TakerGeom`
  (`PFrame d m q`, disjointness from the victim portfolio and the market-key span).  `TakerGeom.toFrame` adds
  `mm` / `clean` -- **those two are NOT derivable from `w.Inv`** (the chain invariant carries only the guarded leg sum),
  so File 3 must route the taker through `GSum` (`liq_stepFacts_of_cert_tk` does), not through `TakerFrame.mm/clean`.
  `LiquidateBaseAccs.unpack` is `parseStrict7`, not `parseStrict7Trail`.

## 2. Unconditional `SplTransferSlotsGen` vault fee-CPI bridge (`SplGen` section)
* `liq_fee_stack` / `liq_fee_room`: `StackRoom sFee 328`.  `449 <= sD.stackSp` plus `sFee.stackSp = sD.stackSp - 448`
  only gives `1 <= sFee.stackSp`; the premise is `776 <= sD.stackSp`, derived from the entry room in `liq_fee_room`.
* `VaultXferGen` (+ `sizes`, `owners`, `seed_eq`, `debit`, `credit_or_untouched`): port of the `SplTransferSlots`
  bridge to `SplTransferSlotsGen` via `commitTx_tokenTransferCheckedSigned_general_ok` and
  `tokenTransferCheckedSigned_general_ok_spec` (preconditions re-derived: the lean-svm lemma is private).
* `liq_fee_spl_gen_bridge_pos` / `_zero` (`liqFee > 0` / `liqFee = 0`), `FeeSplOut`, and the transport of the vault
  facts across the mode tail (`commitTx_transport`, `commitTx_transport_df`, `feeSplOut_transport_vault`).
  The foreign-dex hypotheses (`MidAgrees`, dex untouched) are guarded by the foreign-dex condition: in the same-dex case
  slot 0 is already debited at `sD`.

## 1. 4-account + fee-SPL `StepFacts` assembly (`Core` / `Glue` sections)
* `Env3` / `Env4` (abstract over the chain: three program keys, optional extra program portfolio family `X`, SPL
  family `Y`), `liq_stepFacts_of_env4` (pure chain logic; `liquidate` is an outflow opcode so the "no SPL debit"
  clause is vacuous).
* `liq_env3`, `liq_taker_env`, `liq_untouched`, `liq_univ`, `readChainAcct_congr`, `slot_hdr_intact(_split)`: the
  `commitTx` side, proved from the single `ACC_MEM_LO`-relative footprint hypothesis
  `forall x >= ACC_MEM_LO, not W x -> sPost.mem x = sPre.mem x`, which (unlike `MemStackOr`) survives the CPI.
* `liq_stepFacts_of_cert` (mode 0) and `liq_stepFacts_of_cert_tk` (mode 1, taker slot 7): `StepFacts w (.live .liquidate)`
  for the committed chain, for both `tx.dex = w.dexKey` and a foreign dex.

## Premises that stay named (supplied by File 1 / File 3, not hidden)
* the state-level certificate: `DMId`, `hKeep` (kernels preserve `MktGlobalInv`, `DexBucketsConserved`, `GSum`,
  authority keys), `hDexAuth` (dex `quoteMint` / `vaultPda` untouched), `hV` (`V' + fee = V`), taker header identity;
* `hSPhdr`: the fee-CPI footprint misses the owner / `dataLen` / first-four-data-bytes spans of slots 3 and 5
  (`SplTransferFootprintGen` only touches `data[64..)` and `lamports`);
* (no `hProgNeSpl`: the `IsRetiredAcct` clause of `AuthFrozen` at the SPL slots is discharged by preservation of
  owner / `dataLen` / first four data bytes, `Env4.yRet` / `liq_yRet_of_split`);
* `hSpl : FeeSplOut ...` at the final chain (compose `liq_fee_spl_gen_bridge_pos/_zero` with the transport lemmas).
-/

namespace Percolator.Verify.TypedLiqEnv4

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition
open LeanSVM.Verify.SplTokenSpecs
open Percolator.Verify.TypedCommitAndSplBridge (MidAgrees)

section Cursor

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

/-- Full-slot dirty predicate (index based, bundle free): the union of the full serialized extents of the
non-duplicate slots in `ds`. -/
def DF (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ds : List Nat) (x : Ptr) : Prop :=
  ∃ (i : Nat) (hi : i < metas.length), i ∈ ds ∧
    ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false ∧
    inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x

/-- `numAccounts` of the serialized transaction input is `metas.length`. -/
theorem liq_numAccounts (hB : AgaveTxBounds c metas signers ix) (hCpi : VerifyCpiHandler) :
    Input.numAccounts ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) =
      .ok (UInt64.ofNat metas.length) (serializeTxWithCpi c metas signers ix progId hCpi) ∧
    (UInt64.ofNat metas.length).toNat = metas.length := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi hB
  have hL : metas.length < 2 ^ 64 := by have := hv.lenLt64; rwa [txAccSpecs_length] at this
  refine ⟨?_, by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hL]⟩
  unfold Input.numAccounts
  rw [rawLoadU64_ok_iff]
  refine ⟨?_, rfl⟩
  rw [hv.numAccsEq, txAccSpecs_length]

/-- A non-duplicate slot `j` lies entirely below the pointer of every later slot `i`. -/
theorem full_lt_accPtr (hB : AgaveTxBounds c metas signers ix)
    {j i : Nat} (hj : j < metas.length) (hji : j < i) (hi : i ≤ metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) {x : Ptr}
    (hx : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x) :
    x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat := by
  have hv := serializeTx_valid_input_of_bounds c metas signers ix Pubkey.zero hB
  have hj' : j < (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact hj
  have hi' : i ≤ (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact hi
  have hS := hv.slotsValid j hj'
  unfold ValidAccSlot at hS
  simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hS
  have hStr : ((txAccSpecs c metas signers)[j]'hj').stride =
      (((txAccSpecs c metas signers)[j]'hj').dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    unfold SerializedAccSpec.stride; simp [hnd]
  have hBnd := accStride_bounds ((txAccSpecs c metas signers)[j]'hj').dataLen hS.2.2.2.2.2.2.2.2
  rw [← hStr] at hBnd
  have hF := txAccSpecs_nonDup_fields c metas signers hj hnd
  have hSz := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
  have hDN : ((txAccSpecs c metas signers)[j]'hj').dataLen.toNat = (c.acctOrEmpty (metas[j]'hj).key).data.size := by
    rw [hF.2.2.2.2.2.2, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)]
  have h1 := accOffsetNat_succ hj'
  have h2 := accOffsetNat_mono (accs := txAccSpecs c metas signers) (i := j + 1) (j := i) hji hi'
  have p1 := hv.accPtr_toNat (Nat.le_of_lt hj')
  have p2 := hv.accPtr_toNat hi'
  unfold inSlotFull inSpanNat at hx
  have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  omega

/-- Every address of a slot-`i` header lies at or after `accPtr i`, hence above every dirty slot below `i`. -/
theorem df_below_ptr (hB : AgaveTxBounds c metas signers ix)
    {ds : List Nat} {i : Nat} (hi : i ≤ metas.length) (hds : ∀ j ∈ ds, j < i) {x : Ptr}
    (hx : DF c metas signers ds x) : x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat := by
  obtain ⟨j, hj, hjd, hnd, hfull⟩ := hx
  exact full_lt_accPtr hB hj (hds j hjd) hi hnd hfull

/-- Everything a write footprint `W` that lies strictly below slot 6 leaves untouched: all memory at or above
`accPtr 6` (slots 6, 7, 8 and the trailing accounts) agrees with the entry state. -/
theorem agree_above6 (hCpi : VerifyCpiHandler) {sF : SvmState} {W : Ptr → Prop}
    (hMem : MemStackOr (serializeTxWithCpi c metas signers ix progId hCpi) sF W)
    (hW : ∀ x, W x → x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat)
    (h6 : 6 ≤ metas.length) (hB : AgaveTxBounds c metas signers ix) {x : Ptr}
    (hx : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat ≤ x.toNat) :
    sF.mem x = (serializeTxWithCpi c metas signers ix progId hCpi).mem x := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi hB
  have hlo := hv.aboveAccLo
  have hp6 := hv.accPtr_toNat (k := 6) (by rw [txAccSpecs_length]; exact h6)
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  apply hMem x
  rintro (hs | hw)
  · omega
  · have := hW x hw; omega

theorem accPtr_ge6 (hB : AgaveTxBounds c metas signers ix) {i : Nat}
    (h6 : 6 ≤ i) (hi : i ≤ metas.length) :
    (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat := by
  have hv := serializeTx_valid_input_of_bounds c metas signers ix Pubkey.zero hB
  have hi' : i ≤ (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact hi
  have p1 := hv.accPtr_toNat (k := 6) (by omega)
  have p2 := hv.accPtr_toNat hi'
  have := accOffsetNat_mono (accs := txAccSpecs c metas signers) h6 hi'
  omega

/-- **Cursor stepping through slots 6, 7, 8** at any state `sF` reached from the entry state by a write footprint
`W` lying strictly below slot 6: the cursor lands on `accPtr 7` and `accPtr 8`, and the dup markers read at `sF`
decide the `isDup` flags of the entry-state account specs. -/
theorem liq_cursor_steps (hB : AgaveTxBounds c metas signers ix) (hCpi : VerifyCpiHandler)
    {sF : SvmState} {W : Ptr → Prop}
    (hMem : MemStackOr (serializeTxWithCpi c metas signers ix progId hCpi) sF W)
    (hW : ∀ x, W x → x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat)
    (h9 : 9 ≤ metas.length) :
    AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) sF =
      .ok (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) sF ∧
    AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) sF =
      .ok (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 8) sF ∧
    (sF.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) = ABI.nonDupMarker ↔
      ((txAccSpecs c metas signers)[7]'(by rw [txAccSpecs_length]; omega)).isDup = false) ∧
    (sF.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 8) = ABI.nonDupMarker ↔
      ((txAccSpecs c metas signers)[8]'(by rw [txAccSpecs_length]; omega)).isDup = false) := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi hB
  have key : ∀ i (hi : i < metas.length), 6 ≤ i →
      AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) sF =
        .ok (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (i + 1)) sF ∧
      (sF.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) = ABI.nonDupMarker ↔
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false) := by
    intro i hi h6
    have hi' : i < (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact hi
    have r := MemStackOr.validInput_cursor_readback (input := ACC_MEM_LO) (specs := txAccSpecs c metas signers)
      hv hMem hi' (W := W) (by
        intro x hx hWx
        have := hW x hWx
        have hge := accPtr_ge6 hB h6 (Nat.le_of_lt hi)
        have : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat ≤ x.toNat := hx.1
        omega)
    exact ⟨r.1, r.2.2.2.1⟩
  obtain ⟨a6, -⟩ := key 6 (by omega) (by omega)
  obtain ⟨a7, m7⟩ := key 7 (by omega) (by omega)
  obtain ⟨a8, m8⟩ := key 8 (by omega) (by omega)
  exact ⟨a6, a7, m7, m8⟩

/-- Slot `i ≥ 6` (non-duplicate) is byte-for-byte unchanged between the entry state and any state `sF` reached by a
footprint `W` lying below slot 6: header and entire data region. -/
theorem slot_unchanged (hB : AgaveTxBounds c metas signers ix) (hCpi : VerifyCpiHandler)
    {sF : SvmState} {W : Ptr → Prop}
    (hMem : MemStackOr (serializeTxWithCpi c metas signers ix progId hCpi) sF W)
    (hW : ∀ x, W x → x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat)
    {i : Nat} (h6 : 6 ≤ i) (hi : i < metas.length)
    (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false) :
    SpanValid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
      (UInt64.ofNat (88 + (c.acctOrEmpty (metas[i]'hi).key).data.size)) ∧
    AccMemUnchanged (serializeTxWithCpi c metas signers ix progId hCpi) sF
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
      (UInt64.ofNat (88 + (c.acctOrEmpty (metas[i]'hi).key).data.size)) ∧
    (UInt64.ofNat (88 + (c.acctOrEmpty (metas[i]'hi).key).data.size)).toNat =
      88 + (c.acctOrEmpty (metas[i]'hi).key).data.size := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
  have hge := accPtr_ge6 hB h6 (Nat.le_of_lt hi)
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hN : (UInt64.ofNat (88 + (c.acctOrEmpty (metas[i]'hi).key).data.size)).toNat =
      88 + (c.acctOrEmpty (metas[i]'hi).key).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
    have := hI.2.1; omega
  have hv : SpanValid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
      (UInt64.ofNat (88 + (c.acctOrEmpty (metas[i]'hi).key).data.size)) := by
    refine ⟨?_, ?_⟩
    · have := hI.1; omega
    · rw [hN]; have := hI.2.1; omega
  refine ⟨hv, ?_, hN⟩
  intro x hx
  exact (agree_above6 hCpi hMem hW (by omega) hB (by have := hx.1; omega)).symm

open Percolator.Verify.TypedKernelInvPfl in
/-- Pure geometry of the takeover portfolio `q` relative to the victim triple: everything of `TakerFrame` that
does not depend on the chain invariant (`mm`, `clean` are *not* derivable from the geometry). -/
structure TakerGeom (d m p q mktKeyPtr : Ptr) : Prop where
  pf : PFrame d m q
  disj : spansDisjoint p PflOff.size q PflOff.size
  keyDisj : spansDisjoint mktKeyPtr 32 q PflOff.size
  keyNW : mktKeyPtr.toNat + 32 ≤ 2 ^ 64

open Percolator.Verify.TypedKernelInvPfl in
theorem TakerGeom.toFrame {d m p q k : Ptr} {s : SvmState} (g : TakerGeom d m p q k)
    (mm : PflMmExactRead s q) (clean : InactiveLegsClean s q) :
    Percolator.Verify.TypedLiqMode1.TakerFrame d m p q k s :=
  ⟨g.pf, g.disj, g.keyDisj, g.keyNW, mm, clean⟩

/-- Facts about bundle slots 7 (`takerPfl`) and 8 (`takerOwner`) extracted from the cursor steps and the
`TakerGuards` of the mode-1 arm of `liqTail`. -/
structure TakerSlots (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (progId : Pubkey) (hCpi : VerifyCpiHandler) (h9 : 9 ≤ metas.length) (lq lo : Ptr) : Prop where
  lq_eq : lq = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7
  lo_eq : lo = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 8
  nd7 : ((txAccSpecs c metas signers)[7]'(by rw [txAccSpecs_length]; omega)).isDup = false
  nd8 : ((txAccSpecs c metas signers)[8]'(by rw [txAccSpecs_length]; omega)).isDup = false
  w7 : metaIsWritable metas (metas[7]'(by omega)).key = true
  sig8 : (metas[8]'(by omega)).key ∈ signers
  ne7 : ∀ (i : Nat) (hi : i < 7), (metas[i]'(by omega)).key ≠ (metas[7]'(by omega)).key
  ne8 : ∀ (i : Nat) (hi : i < 7), (metas[i]'(by omega)).key ≠ (metas[8]'(by omega)).key
  ne78 : (metas[7]'(by omega)).key ≠ (metas[8]'(by omega)).key
  acct7 : ∃ a : ChainAcct, c.accts (metas[7]'(by omega)).key = some a ∧ a.owner = progId ∧
    a.data.size = PflOff.size.toNat ∧ byteArrayReadU32 a.data 0 = MAGIC_PORTFOLIO
  sv7 : SpanValid (AccountView.dataPtr lq) PflOff.size
  dex7 : (PortfolioHeader.read (serializeTxWithCpi c metas signers ix progId hCpi) (AccountView.dataPtr lq)).dex =
    (metas[0]'(by omega)).key
  own7 : (PortfolioHeader.read (serializeTxWithCpi c metas signers ix progId hCpi) (AccountView.dataPtr lq)).owner =
    (metas[8]'(by omega)).key

/-- The program-id pointer lies above slot 6. -/
theorem progIdPtr_ge6 (hB : AgaveTxBounds c metas signers ix) (h6 : 6 ≤ metas.length) :
    (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat ≤
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size).toNat ∧
    (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size).toNat + 32 ≤ 2 ^ 64 := by
  have hv := serializeTx_valid_input_of_bounds c metas signers ix Pubkey.zero hB
  have hl : 6 ≤ (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact h6
  have p1 := hv.accPtr_toNat (k := 6) hl
  have p2 := hv.accPtr_toNat (k := (txAccSpecs c metas signers).length) (Nat.le_refl _)
  have m := accOffsetNat_mono (accs := txAccSpecs c metas signers) (i := 6)
    (j := (txAccSpecs c metas signers).length) hl (Nat.le_refl _)
  have hno := hv.noWrap
  have hT : totalAccsBytes (txAccSpecs c metas signers) =
      accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have e1 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat =
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat + 8 :=
    u64_add_toNat_noWrap (by unfold afterAccsPtr; rw [h8]; omega)
  have e2 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size).toNat =
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat + (UInt64.ofNat ix.size).toNat :=
    u64_add_toNat_noWrap (by rw [e1]; unfold afterAccsPtr; omega)
  rw [e2, e1]
  unfold afterAccsPtr
  omega

/-- Key of a non-duplicate slot `i ≥ 6` read at `sF` is the transaction meta key. -/
theorem slot_key_at (hB : AgaveTxBounds c metas signers ix) (hCpi : VerifyCpiHandler)
    {sF : SvmState} {W : Ptr → Prop}
    (hMem : MemStackOr (serializeTxWithCpi c metas signers ix progId hCpi) sF W)
    (hW : ∀ x, W x → x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat)
    {i : Nat} (h6 : 6 ≤ i) (hi : i < metas.length)
    (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false) :
    readPubkey sF (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) = (metas[i]'hi).key := by
  obtain ⟨hv, hU, hN⟩ := slot_unchanged hB hCpi hMem hW h6 hi hnd
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
  have := hU.readPubkey hv (off := ABI.accKeyOffset) (by
    rw [hN]; have : ABI.accKeyOffset.toNat + 32 ≤ 88 := by decide
    omega)
  have h2 := hI.2.2.2.1
  rw [← serializeTxWithCpi_readPubkey c metas signers ix progId hCpi] at h2
  exact this.symm.trans h2

/-- Geometry of the takeover portfolio (slot 7): `PFrame d m q`, disjointness from the victim portfolio and from
the market key span. -/
theorem taker_geom (hB : AgaveTxBounds c metas signers ix)
    (b : TxSlotBundle c metas signers ix progId 7) (hnd : ∀ i, b.nonDup i = true)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hS0 : Dex.size.toNat ≤ (b.acct 0).data.size) (hS1 : Market.size.toNat ≤ (b.acct 1).data.size)
    (hS2 : PflOff.size.toNat ≤ (b.acct 2).data.size) (h8 : 8 ≤ metas.length)
    (nd7 : ((txAccSpecs c metas signers)[7]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    (sz7 : (c.acctOrEmpty (metas[7]'(by omega)).key).data.size = PflOff.size.toNat)
    (hSv7 : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) PflOff.size) :
    TakerGeom (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) (AccountView.keyPtr (b.slotPtr 1)) := by
  have nd : ∀ i : Fin 8, ((txAccSpecs c metas signers)[i.val]'(by
      rw [txAccSpecs_length]; have := i.isLt; omega)).isDup = false := by
    intro ⟨i, hi⟩
    by_cases h7 : i < 7
    · exact b.hNonDup ⟨i, h7⟩ (hnd ⟨i, h7⟩)
    · have : i = 7 := by omega
      subst this; exact nd7
  let b8 : TxSlotBundle c metas signers ix progId 8 := mkStrictBundle hB h8 nd
  have hnd8 : ∀ i, b8.nonDup i = true := fun _ => rfl
  have hS7 : PflOff.size.toNat ≤ (b8.acct 7).data.size := by
    show PflOff.size.toNat ≤ (c.acctOrEmpty (metas[7]'(by omega)).key).data.size
    rw [sz7]; exact Nat.le_refl _
  have hD7 : spansDisjoint (b8.dataPtr 0) Dex.size (b8.dataPtr 7) PflOff.size :=
    b8.lift_disj_data (i := 0) (j := 7) (by decide) (hnd8 0) (hnd8 7) hS0 hS7
  have hM7 : spansDisjoint (b8.dataPtr 1) Market.size (b8.dataPtr 7) PflOff.size :=
    b8.lift_disj_data (i := 1) (j := 7) (by decide) (hnd8 1) (hnd8 7) hS1 hS7
  have hP7 : spansDisjoint (b8.dataPtr 2) PflOff.size (b8.dataPtr 7) PflOff.size :=
    b8.lift_disj_data (i := 2) (j := 7) (by decide) (hnd8 2) (hnd8 7) hS2 hS7
  have nd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; omega)).isDup = false :=
    b.hNonDup 1 (hnd 1)
  have hI1 := serializeTx_slot_info c metas signers ix progId hB (j := 1) (by omega) nd1
  have hD1 := serializeTx_nonDup_disj_slots c metas signers ix progId hB (i := 1) (j := 7) (by omega) (by omega)
    (by omega) nd1 nd7
  have hKI : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat + 8 :=
    keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; omega)
  have hdp : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7).toNat + 88 :=
    dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) (by
      have := (serializeTx_slot_info c metas signers ix progId hB (j := 7) (by omega) nd7).2.1; omega)
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hP : PflOff.size.toNat = 976 := rfl
  have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have e1 : b.slotPtr 1 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1 := rfl
  refine ⟨⟨pf.vd, pf.vm, hSv7, pf.dm, hD7, hM7⟩, hP7, ?_, ?_⟩
  · unfold spansDisjoint
    rw [e1, h32, hP, hKI, hdp]
    rcases hD1 with h | h
    · left; omega
    · right; rw [sz7, hP] at h; omega
  · rw [e1, hKI]; have := hI1.2.1; omega
open Percolator.Verify.TypedLiqMode1 (TakerGuards) in
/-- **Slots 7–8 (`nextCursor`) bundle geometry.**  From the entry state `serializeTxWithCpi …`, the cursor steps of
`liqTail`'s mode-1 arm (`tokProg → takerPfl → takerOwner`) evaluated at any state `sF` reached through a write
footprint `W` below slot 6 land on exact slots 7 and 8; the eight `TakerGuards` then yield the slot-7/8
metadata (`TakerSlots`: non-duplicate, writable, signer, distinct keys, program-owned/magic/exact-size chain
account, `.dex`/`.owner` readbacks) and the pure geometry `TakerGeom` (`PFrame d m q`, disjointness from the victim
portfolio, from the market-key span). -/
theorem liq_taker_cursor_slots (hB : AgaveTxBounds c metas signers ix) (hCpi : VerifyCpiHandler)
    (b : TxSlotBundle c metas signers ix progId 7) (hnd : ∀ i, b.nonDup i = true)
    {sF : SvmState} {W : Ptr → Prop}
    (hMem : MemStackOr (serializeTxWithCpi c metas signers ix progId hCpi) sF W)
    (hW : ∀ x, W x → x.toNat < (b.slotPtr 6).toNat)
    (hK0 : ∀ x, inSpan (AccountView.keyPtr (b.slotPtr 0)) 32 x → ¬ W x)
    (h9 : 9 ≤ metas.length)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hS0 : Dex.size.toNat ≤ (b.acct 0).data.size) (hS1 : Market.size.toNat ≤ (b.acct 1).data.size)
    (hS2 : PflOff.size.toNat ≤ (b.acct 2).data.size)
    {lq lo : AccountView}
    (hc1 : AccountView.nextCursor (b.slotPtr 6) sF = .ok lq sF)
    (hc2 : AccountView.nextCursor lq sF = .ok lo sF)
    (hg : TakerGuards (b.slotPtr 0) (b.slotPtr 2) lq lo b.progIdPtr sF) :
    TakerSlots c metas signers ix progId hCpi h9 lq lo ∧
    TakerGeom (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (AccountView.dataPtr lq)
      (AccountView.keyPtr (b.slotPtr 1)) := by
  have hW' : ∀ x, W x → x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat := hW
  obtain ⟨a6, a7, m7, m8⟩ := liq_cursor_steps hB hCpi hMem hW' h9
  have e7 : lq = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7 := by
    have := hc1.symm.trans a6
    injection this
  subst e7
  have e8 : lo = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 8 := by
    have := hc2.symm.trans a7
    injection this
  subst e8
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hg
  have nd7 := m7.mp ((requireNonDup_ok_iff _ _ _ _).mp g1).1
  have nd8 := m8.mp ((requireNonDup_ok_iff _ _ _ _).mp g2).1
  have nd : ∀ i : Fin 9, ((txAccSpecs c metas signers)[i.val]'(by
      rw [txAccSpecs_length]; have := i.isLt; omega)).isDup = false := by
    intro ⟨i, hi⟩
    by_cases h7 : i < 7
    · exact b.hNonDup ⟨i, h7⟩ (hnd ⟨i, h7⟩)
    · have : i = 7 ∨ i = 8 := by omega
      rcases this with rfl | rfl
      · exact nd7
      · exact nd8
  let b9 : TxSlotBundle c metas signers ix progId 9 := mkStrictBundle hB h9 nd
  have hnd9 : ∀ i, b9.nonDup i = true := fun _ => rfl
  obtain ⟨sv7', hU7, hN7⟩ := slot_unchanged hB hCpi hMem hW' (i := 7) (by omega) (by omega) nd7
  obtain ⟨sv8', hU8, hN8⟩ := slot_unchanged hB hCpi hMem hW' (i := 8) (by omega) (by omega) nd8
  have hI7 := serializeTx_slot_info c metas signers ix progId hB (j := 7) (by omega) nd7
  have hge7 := accPtr_ge6 hB (i := 7) (by omega) (by omega)
  have hge8 := accPtr_ge6 hB (i := 8) (by omega) (by omega)
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  -- owned-magic guard of slot 7
  obtain ⟨ho, hl, hm, -⟩ := Percolator.Verify.TypedTradeWire1.dmp_checkOwnedMagic_ok g6
  obtain ⟨hpge, hpnw⟩ := progIdPtr_ge6 hB (c := c) (metas := metas) (signers := signers) (ix := ix) (by omega)
  have hpge' : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat ≤ b.progIdPtr.toNat := hpge
  have hpnw' : b.progIdPtr.toNat + 32 ≤ 2 ^ 64 := hpnw
  have hPid : readPubkey sF b.progIdPtr = progId := by
    have hp : readPubkey sF b.progIdPtr = readPubkey (serializeTxWithCpi c metas signers ix progId hCpi) b.progIdPtr :=
      Percolator.Verify.TypedTradeWire1.rdPk_eq hpnw' (fun x hx =>
        agree_above6 hCpi hMem hW' (by omega) hB (by have := hx.1; omega))
    rw [hp]; exact b.lift_progId
  have hAgree7 : ∀ x : UInt64, inSpanNat (b9.slotPtr 7) 92 x → sF.mem x = b9.sPre.mem x := fun x hx =>
    agree_above6 hCpi hMem hW' (by omega) hB (by have := hx.1; have : (b9.slotPtr 7).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7).toNat := rfl; omega)
  obtain ⟨a7c, hGet7, hOw7, hSz7, hMg7, hSv7⟩ := b9.unpack_owned_magic_slot_of_agree (i := 7) (hnd9 7)
    (by decide) hAgree7 (ho.trans hPid) hl hm
  have hacc7 : b9.acct 7 = a7c := by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hGet7]
  have hS7 : PflOff.size.toNat ≤ (b9.acct 7).data.size := by rw [hacc7, hSz7]; exact Nat.le_refl _
  -- writable (slot 7) and signer (slot 8) guards
  have hfitW : ABI.accIsWritableOffset.toNat + 1 ≤
      (UInt64.ofNat (88 + (c.acctOrEmpty (metas[7]'(by omega)).key).data.size)).toNat := by
    rw [hN7]; have : ABI.accIsWritableOffset.toNat + 1 ≤ 88 := by decide
    omega
  have hAgW : sF.readU8 (b9.slotPtr 7 + ABI.accIsWritableOffset) =
      b9.sPre.readU8 (b9.slotPtr 7 + ABI.accIsWritableOffset) := (hU7.readU8 sv7' hfitW).symm
  have w7 := (b9.unpack_requireWritable_meta_of_eq (i := 7) (hnd9 7) hAgW g4).1
  have hfitS : ABI.accIsSignerOffset.toNat + 1 ≤
      (UInt64.ofNat (88 + (c.acctOrEmpty (metas[8]'(by omega)).key).data.size)).toNat := by
    rw [hN8]; have : ABI.accIsSignerOffset.toNat + 1 ≤ 88 := by decide
    omega
  have hAgS : sF.readU8 (b9.slotPtr 8 + ABI.accIsSignerOffset) =
      b9.sPre.readU8 (b9.slotPtr 8 + ABI.accIsSignerOffset) := (hU8.readU8 sv8' hfitS).symm
  have sig8 := (b9.unpack_requireSigner_meta_of_eq (i := 8) (hnd9 8) hAgS g3).1
  -- `.dex` / `.owner` of the taker header
  have hdp : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7).toNat + 88 :=
    dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) (by have := hI7.2.1; omega)
  have hSvH : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))
      PortfolioHeader.size := hSv7.mono (by decide)
  have hrd := PortfolioHeader.read_eq_of_memStackOr hSvH hMem (fun x hx hWx => by
    have h1 := hW' x hWx; have h2 := hx.1; omega)
  have hU0 := hMem.accMemUnchanged (b.keyPtr_spanValid (hnd 0)) hK0
  have key0 : readPubkey (serializeTxWithCpi c metas signers ix progId hCpi) (AccountView.keyPtr (b.slotPtr 0)) =
      readPubkey sF (AccountView.keyPtr (b.slotPtr 0)) := by
    have := hU0.readPubkey (b.keyPtr_spanValid (hnd 0)) (off := 0) (by decide)
    rw [u64_add_0] at this
    exact this
  have key0' := Percolator.Verify.TypedLiqMode1.keyPtr_read_cpi b hCpi (i := 0) (hnd 0)
  have g7' := ((PortfolioHeader.require_dex_ok_iff _ _ _ _ _).mp g7).1
  have g8' := ((PortfolioHeader.require_owner_ok_iff _ _ _ _ _).mp g8).1
  have dex7 : (PortfolioHeader.read (serializeTxWithCpi c metas signers ix progId hCpi)
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))).dex = (metas[0]'(by omega)).key := by
    rw [← hrd, g7', ← key0]; exact key0'
  have own7 : (PortfolioHeader.read (serializeTxWithCpi c metas signers ix progId hCpi)
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))).owner = (metas[8]'(by omega)).key := by
    rw [← hrd, g8']; exact slot_key_at hB hCpi hMem hW' (i := 8) (by omega) (by omega) nd8
  have sz7 : (c.acctOrEmpty (metas[7]'(by omega)).key).data.size = PflOff.size.toNat := by
    have := congrArg (fun a => a.data.size) hacc7
    exact this.trans hSz7
  have slots : TakerSlots c metas signers ix progId hCpi h9 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 8) :=
    ⟨rfl, rfl, nd7, nd8, w7, sig8,
    fun i hi => b9.key_ne (i := ⟨i, by omega⟩) (j := ⟨7, by omega⟩) (fun h => by
      have := congrArg Fin.val h; simp at this; omega) (hnd9 _) (hnd9 _),
    fun i hi => b9.key_ne (i := ⟨i, by omega⟩) (j := ⟨8, by omega⟩) (fun h => by
      have := congrArg Fin.val h; simp at this; omega) (hnd9 _) (hnd9 _),
    b9.key_ne (i := ⟨7, by omega⟩) (j := ⟨8, by omega⟩) (fun h => by
      have := congrArg Fin.val h; simp at this) (hnd9 _) (hnd9 _),
    ⟨a7c, hGet7, hOw7, hSz7, hMg7⟩, hSv7, dex7, own7⟩
  exact ⟨slots, taker_geom hB b hnd pf hS0 hS1 hS2 (by omega) nd7 sz7 hSv7⟩

/-! ### Piece 2: the unconditional (`SplTransferSlotsGen`) vault fee-CPI bridge -/

section SplGen

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

/-- **Stack room at `sFee`.**  From `448 + 328 ≤ sD.stackSp` (the entry budget of the fee CPI plus the 328 bytes of
the mode tail), the vault-signed transfer's `stackSp - 448` leaves `StackRoom sFee 328`.  When `liqFee = 0` there
is no CPI and `sFee = sD`.  (Deviation from the brief: `449 ≤ sD.stackSp` alone only yields `1 ≤ sFee.stackSp`;
the premise must be `776 ≤ sD.stackSp`, which `liq_fee_room` derives from the entry room.) -/
theorem liq_fee_stack (sD sFee : SvmState) (hSpHi : sD.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRoom : 448 + 328 ≤ sD.stackSp.toNat)
    (h : sFee = sD ∨ sFee.stackSp = sD.stackSp - 448) : StackRoom sFee 328 := by
  rcases h with rfl | hs
  · exact ⟨by omega, hSpHi⟩
  · have h448 : (448 : UInt64).toNat = 448 := rfl
    have : sFee.stackSp.toNat = sD.stackSp.toNat - 448 := by
      rw [hs, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h448]; omega), h448]
    exact ⟨by omega, by omega⟩

/-- Entry-room form: `336 + 56` bytes of prefix/settle/freshness/pre-fee stack use, then `449` for the fee CPI and
`328` for the tail: `StackRoom s (336 + 56 + 448 + 328)` suffices. -/
theorem liq_fee_room {s sFresh sFeeIn sD sFee : SvmState} (hSp : StackRoom s (336 + 56 + 448 + 328))
    (h1 : StackStep s sFresh 336) (h2 : StepOK sFresh sFeeIn 56) (h3 : sD.stackSp = sFeeIn.stackSp)
    (h : sFee = sD ∨ sFee.stackSp = sD.stackSp - 448) :
    449 ≤ sD.stackSp.toNat ∧ sD.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ StackRoom sFee 328 := by
  have a := hSp.1; have b := hSp.2; have c1 := h1.1; have c2 := h1.2; have d1 := h2.1.1; have d2 := h2.1.2
  have hb : 448 + 328 ≤ sD.stackSp.toNat ∧ sD.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [h3]; constructor <;> omega
  exact ⟨by omega, hb.2, liq_fee_stack sD sFee hb.2 hb.1 h⟩

/-- `readChainAcctFromSlot` only depends on the owner / lamports / `dataLen` / data window `[p + 40, p + 88 + n)`. -/
theorem readChainAcct_congr {s s' : SvmState} {k : Pubkey} {p : Ptr} {exec : Bool} {n : Nat}
    (hn : (s.readU64 (p + ABI.accDataLenOffset)).toNat = n)
    (hnw : p.toNat + 88 + n < 2 ^ 64)
    (h : ∀ x, inSpanNat (p + 40) (48 + n) x → s'.mem x = s.mem x) :
    readChainAcctFromSlot s' k p exec = readChainAcctFromSlot s k p exec := by
  have h40 : (p + 40).toNat = p.toNat + 40 := u64_add_toNat_noWrap (by
    have : (40 : UInt64).toNat = 40 := rfl; omega)
  have hO := ownerPtr_toNat_of_lt (a := p) (by omega)
  have hOw : readPubkey s' (AccountView.ownerPtr p) = readPubkey s (AccountView.ownerPtr p) :=
    readPubkey_eq_of_mem_agree (by omega) (fun x hx => h x (by
      unfold inSpanNat at hx ⊢; rw [h40]
      have : (32 : UInt64).toNat = 32 := rfl
      omega))
  have h72 : (p + ABI.accLamportsOffset).toNat = p.toNat + 72 := by
    have : ABI.accLamportsOffset.toNat = 72 := rfl
    rw [u64_add_toNat_noWrap (by omega), this]
  have hLam : s'.readU64 (p + ABI.accLamportsOffset) = s.readU64 (p + ABI.accLamportsOffset) :=
    readU64_eq_of_mem_agree (by omega) (fun x hx => h x (by
      unfold inSpanNat at hx ⊢; rw [h40]; rw [h72] at hx
      omega))
  have h80 : (p + ABI.accDataLenOffset).toNat = p.toNat + 80 := by
    have : ABI.accDataLenOffset.toNat = 80 := rfl
    rw [u64_add_toNat_noWrap (by omega), this]
  have hLen : s'.readU64 (p + ABI.accDataLenOffset) = s.readU64 (p + ABI.accDataLenOffset) :=
    readU64_eq_of_mem_agree (by omega) (fun x hx => h x (by
      unfold inSpanNat at hx ⊢; rw [h40]; rw [h80] at hx
      omega))
  have hD := dataPtr_toNat_of_lt (a := p) (by omega)
  have hData : ∀ i : Nat, i < n → s'.mem (AccountView.dataPtr p + UInt64.ofNat i) =
      s.mem (AccountView.dataPtr p + UInt64.ofNat i) := by
    intro i hi
    have e := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr p) (k := i) (by omega)
    apply h
    unfold inSpanNat; rw [h40, e, hD]; omega
  unfold readChainAcctFromSlot
  simp only [hOw, hLam, hLen]
  rw [hn]
  unfold readByteArray
  have : (fun i : Fin n => s'.mem (AccountView.dataPtr p + UInt64.ofNat i.val)) =
      fun i : Fin n => s.mem (AccountView.dataPtr p + UInt64.ofNat i.val) :=
    funext fun i => hData i.val i.isLt
  simp only [this]


/-- Per-slot `commitTx` transport: two states agreeing on the owner/lamports/`dataLen`/data window of a writable
non-duplicate slot commit the same account at its key. -/
theorem commitTx_transport (hB : AgaveTxBounds c metas signers ix) {sFee sPost : SvmState}
    {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hWrt : metaIsWritable metas (metas[j]'hj).key = true)
    (hn : (sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset)).toNat =
      (c.acctOrEmpty (metas[j]'hj).key).data.size)
    (h : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40)
      (48 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x → sPost.mem x = sFee.mem x) :
    (commitTx c metas signers sPost).accts (metas[j]'hj).key =
      (commitTx c metas signers sFee).accts (metas[j]'hj).key := by
  have hI := serializeTx_slot_info c metas signers ix Pubkey.zero hB hj hnd
  rw [commitTx_writable_at_slot c metas signers sPost hWrt hj rfl hnd,
    commitTx_writable_at_slot c metas signers sFee hWrt hj rfl hnd,
    readChainAcct_congr hn (by have := hI.2.1; omega) h]

/-- A footprint made of full dirty slots not containing slot `j` misses the commit window of slot `j`. -/
theorem window_not_df (hB : AgaveTxBounds c metas signers ix) {ds : List Nat} {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hjd : j ∉ ds) {x : Ptr}
    (hx : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40)
      (48 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x) : ¬ DF c metas signers ds x := by
  rintro ⟨i, hi, hid, hndi, hfull⟩
  have hI := serializeTx_slot_info c metas signers ix Pubkey.zero hB hj hnd
  have h40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 :=
    u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; have := hI.2.1; omega)
  have hxj : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
      (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
    unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [h40] at hx; omega
  have hne : i ≠ j := fun e => hjd (e ▸ hid)
  exact inSlotFull_disjoint_of_ne c metas signers ix Pubkey.zero hB hi hj hne hndi hnd hxj hfull

/-- Transport of the committed account of an untouched-by-`ds` slot `j` across any step whose footprint lies in
`DF ds` (plus the stack): `sFee ⟶ sPost`. -/
theorem commitTx_transport_df (hB : AgaveTxBounds c metas signers ix) {sFee sPost : SvmState}
    {ds : List Nat} {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hjd : j ∉ ds) (hWrt : metaIsWritable metas (metas[j]'hj).key = true)
    (hMem : MemStackOr sFee sPost (DF c metas signers ds))
    (hn : (sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset)).toNat =
      (c.acctOrEmpty (metas[j]'hj).key).data.size) :
    (commitTx c metas signers sPost).accts (metas[j]'hj).key =
      (commitTx c metas signers sFee).accts (metas[j]'hj).key := by
  have hI := serializeTx_slot_info c metas signers ix Pubkey.zero hB hj hnd
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  refine commitTx_transport hB hj hnd hWrt hn (fun x hx => ?_)
  apply hMem x
  rintro (hs | hd)
  · have h40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 :=
      u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; have := hI.2.1; omega)
    unfold inSpanNat at hx; rw [h40] at hx; have := hI.1; omega
  · exact window_not_df hB hj hnd hjd hx hd


/-- Key of a slot read in a state agreeing with the serialized input on the slot header. -/
theorem slot_key_eq_agree {sMid : SvmState} (hB : AgaveTxBounds c metas signers ix)
    {i : Nat} (hi : i < metas.length)
    (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    {n : Nat} (hn : 88 ≤ n)
    (hAg : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) n x →
      sMid.mem x = (serializeTx c metas signers ix progId).mem x) :
    accKey sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) = (metas[i]'hi).key := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
  have hK := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (by have := hI.2.1; omega)
  unfold accKey
  rw [readPubkey_eq_of_memEqRange (s1 := sMid) (s2 := serializeTx c metas signers ix progId)
    (by have := hI.2.1; omega)
    (fun x hx => hAg x (by unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; exact ⟨by omega, by omega⟩))]
  exact hI.2.2.2.1

/-- Owner of a slot read in a state agreeing with the serialized input on the slot header. -/
theorem slot_owner_eq_agree {sMid : SvmState} (hB : AgaveTxBounds c metas signers ix)
    {i : Nat} (hi : i < metas.length)
    (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    {n : Nat} (hn : 88 ≤ n)
    (hAg : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) n x →
      sMid.mem x = (serializeTx c metas signers ix progId).mem x) :
    accOwner sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) = (c.acctOrEmpty (metas[i]'hi).key).owner := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
  have hK := ownerPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (by have := hI.2.1; omega)
  unfold accOwner
  rw [readPubkey_eq_of_mem_agree (s1 := sMid) (s2 := serializeTx c metas signers ix progId)
    (by have := hI.2.1; omega)
    (fun x hx => hAg x (by unfold inSpanNat at hx; have : (32 : UInt64).toNat = 32 := rfl; exact ⟨by omega, by omega⟩))]
  exact hI.2.2.2.2.1

/-! #### Preconditions of a `SplTransferSlotsGen` (re-derived: the lean-svm lemma is private) -/

theorem gen_slot_preconds (hB : AgaveTxBounds c metas signers ix) {sMid : SvmState}
    (S : SplTransferSlotsGen c metas signers ix progId sMid) :
    let tokP := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iTok
    let srcP := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc
    let mintP := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iMint
    let dstP := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst
    let authP := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iAuth
    ACC_MEM_LO.toNat ≤ tokP.toNat ∧ tokP.toNat + 88 < 2 ^ 64 ∧ accKey sMid tokP = splTokenProgId ∧
    ACC_MEM_LO.toNat ≤ srcP.toNat ∧
    srcP.toNat + 88 + (sMid.readU64 (srcP + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64 ∧
    ACC_MEM_LO.toNat ≤ dstP.toNat ∧
    dstP.toNat + 88 + (sMid.readU64 (dstP + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64 ∧
    ACC_MEM_LO.toNat ≤ mintP.toNat ∧ mintP.toNat + 170 < 2 ^ 64 ∧
    ACC_MEM_LO.toNat ≤ authP.toNat ∧ authP.toNat + 88 < 2 ^ 64 ∧
    accKey sMid srcP ≠ accKey sMid dstP ∧ spansDisjoint srcP 253 dstP 253 ∧
    (sMid.readU64 (srcP + ABI.accDataLenOffset)).toNat = S.srcAcct.data.size ∧
    (sMid.readU64 (dstP + ABI.accDataLenOffset)).toNat = S.dstAcct.data.size := by
  have hIT := serializeTx_slot_info c metas signers ix progId hB S.hiTok S.hNdTok
  have hIS := serializeTx_slot_info c metas signers ix progId hB S.hiSrc S.hNdSrc
  have hIM := serializeTx_slot_info c metas signers ix progId hB S.hiMint S.hNdMint
  have hID := serializeTx_slot_info c metas signers ix progId hB S.hiDst S.hNdDst
  have hIA := serializeTx_slot_info c metas signers ix progId hB S.hiAuth S.hNdAuth
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDS := serializeTx_nonDup_disj_slots c metas signers ix progId hB S.hiSrc S.hiDst S.hNeSD S.hNdSrc S.hNdDst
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
  have hLS := hLenOf S.iSrc S.hiSrc S.hNdSrc S.hAgreeSrc
  have hLD := hLenOf S.iDst S.hiDst S.hNdDst S.hAgreeDst
  have hSA : (c.acctOrEmpty (metas[S.iSrc]'S.hiSrc).key).data.size = S.srcAcct.data.size := by
    unfold Chain.acctOrEmpty; rw [S.hSrcGet]
  have hDA : (c.acctOrEmpty (metas[S.iDst]'S.hiDst).key).data.size = S.dstAcct.data.size := by
    unfold Chain.acctOrEmpty; rw [S.hDstGet]
  have h253 : (253 : UInt64).toNat = 253 := rfl
  refine ⟨hIT.1, by have := hIT.2.1; omega,
    (slot_key_eq_agree hB S.hiTok S.hNdTok (by decide) S.hAgreeTok).trans S.hTokKey,
    hIS.1, by have := hIS.2.1; omega, hID.1, by have := hID.2.1; omega, hIM.1, by have := hIM.2.1; omega,
    hIA.1, by have := hIA.2.1; omega,
    by rw [slot_key_eq_agree hB S.hiSrc S.hNdSrc (by decide) S.hAgreeSrc,
        slot_key_eq_agree hB S.hiDst S.hNdDst (by decide) S.hAgreeDst]
       exact txAccSpecs_nonDup_key_ne c metas signers S.hiSrc S.hiDst S.hNeSD S.hNdSrc S.hNdDst,
    by unfold spansDisjoint; omega, hLS.trans hSA, hLD.trans hDA⟩


/-- Hypotheses of the vault-signed fee transfer `sD ⟶ sF` over an *unconditional* slot context
(`SplTransferSlotsGen`: native / delegated / uninitialised SPL accounts are all allowed; everything is derived
from the successful CPI). -/
structure VaultXferGen (w : TypedWorld) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) (sMid sPost : SvmState) where
  hB : AgaveTxBounds c metas signers ix
  hPol : CpiPolicyAgave w.progId hCpi
  hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers
  S : SplTransferSlotsGen c metas signers ix w.progId sMid
  hHand : sMid.cpiHandler = hCpi
  hCaller : sMid.callerProgramId = pubkeyToBytes w.progId
  hSpLo : 449 ≤ sMid.stackSp.toNat
  hSpHi : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat
  amount : UInt64
  dec : UInt8
  keySeedPtr : Ptr
  bump : UInt8
  hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat
  hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64
  hOk : CPI.tokenTransferCheckedSigned (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iTok)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iMint)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iAuth)
        amount dec TAG_DEX_VAULT keySeedPtr bump sMid = .ok () sPost
  hSrcAuth : (metas[S.iSrc]'S.hiSrc).key = (metas[S.iAuth]'S.hiAuth).key

namespace VaultXferGen

variable {w : TypedWorld} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {hCpi : VerifyCpiHandler} {sMid sPost : SvmState} (X : VaultXferGen w c metas signers ix hCpi sMid sPost)

/-- Seed uniqueness: a transfer signed by `w.vaultKey` is seeded with `(w.dexKey, w.vaultBump)`. -/
theorem seed_eq (hAuth : (metas[X.S.iAuth]'X.S.hiAuth).key = w.vaultKey) :
    readPubkey sMid X.keySeedPtr = w.dexKey ∧ X.bump = w.vaultBump := by
  have hUniq : PdaTargetSeedUnique (metas[X.S.iAuth]'X.S.hiAuth).key
      (pda3SeedsBytes TAG_DEX_VAULT w.dexKey w.vaultBump) (pubkeyToBytes w.progId) := by
    rw [hAuth]; exact w.hVaultUnique
  have h1 := (commitTx_tokenTransferCheckedSigned_general_ok X.hB X.hPol X.S X.hHand X.hCaller X.hSpLo X.hSpHi
    X.hSeedLo X.hSeedNW X.hOk).1 (fun hIn => w.vaultKey_not_mem_signers X.hSig (hAuth ▸ hIn))
  obtain ⟨-, h2, h3⟩ := pda3_target_seed_unique hUniq h1
  exact ⟨h2, h3⟩

theorem auth_ne_vault_of_seed_ne (hSeed : readPubkey sMid X.keySeedPtr ≠ w.dexKey) :
    (metas[X.S.iAuth]'X.S.hiAuth).key ≠ w.vaultKey :=
  fun h => hSeed (X.seed_eq h).1

theorem src_eq_of_get {k : Pubkey} {a : ChainAcct} (hk : (metas[X.S.iSrc]'X.S.hiSrc).key = k)
    (h : c.accts k = some a) : X.S.srcAcct = a := by
  have := X.S.hSrcGet; rw [hk, h] at this; exact Option.some.inj this.symm

theorem dst_eq_of_get {k : Pubkey} {a : ChainAcct} (hk : (metas[X.S.iDst]'X.S.hiDst).key = k)
    (h : c.accts k = some a) : X.S.dstAcct = a := by
  have := X.S.hDstGet; rw [hk, h] at this; exact Option.some.inj this.symm

/-- Both SPL slots of the transfer are 165-byte accounts (derived from the successful CPI at state level). -/
theorem sizes : X.S.srcAcct.data.size = 165 ∧ X.S.dstAcct.data.size = 165 := by
  obtain ⟨hTokLo, hTokNW, hTokId, hSrcLo, hSrcNW, hDstLo, hDstNW, hMintLo, hMintNW, hAuthLo, hAuthNW, hDist,
    hDisj, hLS, hLD⟩ := gen_slot_preconds X.hB X.S
  have hsp := tokenTransferCheckedSigned_general_ok_spec X.hPol X.hHand X.hSpLo X.hSpHi hTokLo hTokNW hTokId
    hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW X.hSeedLo X.hSeedNW hDist hDisj X.hOk
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h32, h33, -, -⟩ := hsp
  have e1 := congrArg UInt64.toNat h32
  have e2 := congrArg UInt64.toNat h33
  have h165 : (165 : UInt64).toNat = 165 := rfl
  exact ⟨by rw [← hLS, e1, h165], by rw [← hLD, e2, h165]⟩

/-- **Debit branch** (same dex): the vault is debited by exactly `amount`; it stays an initialised, non-delegated SPL
account with the same mint/owner, and `w.splBal` drops by `amount`. -/
theorem debit (hInv : w.Inv c) (hAuth : (metas[X.S.iAuth]'X.S.hiAuth).key = w.vaultKey) :
    ∃ vA vA', c.accts w.vaultKey = some vA ∧ (commitTx c metas signers sPost).accts w.vaultKey = some vA' ∧
      vA'.isInitSplTokenV1 ∧ vA'.splMint = vA.splMint ∧ vA'.splOwner = vA.splOwner ∧
      vA'.splDelegateOpt = 0 ∧ X.amount.toNat ≤ vA.splAmount.toNat ∧
      vA'.splAmount.toNat = vA.splAmount.toNat - X.amount.toNat ∧
      w.splBal (commitTx c metas signers sPost) + X.amount.toNat = w.splBal c ∧
      readPubkey sMid X.keySeedPtr = w.dexKey ∧ X.bump = w.vaultBump := by
  obtain ⟨-, vA, -, -, -, -, hvA, -, -, -, hvDel, -, -, -⟩ := hInv
  have hSrcKey : (metas[X.S.iSrc]'X.S.hiSrc).key = w.vaultKey := X.hSrcAuth.trans hAuth
  have hSA := X.src_eq_of_get hSrcKey hvA
  obtain ⟨-, ⟨src', hSrcC, hI, -, -, hM, hO, -, -, hD, hLe, hAmt⟩, -, -⟩ :=
    commitTx_tokenTransferCheckedSigned_general_ok X.hB X.hPol X.S X.hHand X.hCaller X.hSpLo X.hSpHi
      X.hSeedLo X.hSeedNW X.hOk
  rw [hSrcKey] at hSrcC
  rw [hSA] at hM hO hD hLe hAmt
  have hNat : src'.splAmount.toNat = vA.splAmount.toNat - X.amount.toNat := by
    rw [hAmt]; exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLe)
  refine ⟨vA, src', hvA, hSrcC, hI, hM, hO, hD hvDel, hLe, hNat, ?_, X.seed_eq hAuth⟩
  have e1 : (commitTx c metas signers sPost).acctOrEmpty w.vaultKey = src' := by
    unfold Chain.acctOrEmpty; rw [hSrcC]
  have e2 : c.acctOrEmpty w.vaultKey = vA := by unfold Chain.acctOrEmpty; rw [hvA]
  unfold TypedWorld.splBal; rw [e1, e2, hNat]; omega

/-- **Credit-or-untouched branch** (foreign dex seed): the signing PDA is never `w.vaultKey`, so the vault is only
credited (as destination) or untouched; `w.dexKey` is untouched (neither SPL slot can be the 136-byte dex). -/
theorem credit_or_untouched (hInv : w.Inv c) (hSeed : readPubkey sMid X.keySeedPtr ≠ w.dexKey)
    (hMid : ∀ (k : Pubkey) (a : ChainAcct), (k = w.vaultKey ∨ k = w.dexKey) → c.accts k = some a →
      MidAgrees c metas signers ix w.progId sMid k a) :
    (metas[X.S.iAuth]'X.S.hiAuth).key ≠ w.vaultKey ∧ (metas[X.S.iSrc]'X.S.hiSrc).key ≠ w.vaultKey ∧
    (∃ vA vA', c.accts w.vaultKey = some vA ∧ (commitTx c metas signers sPost).accts w.vaultKey = some vA' ∧
      vA'.isInitSplTokenV1 ∧ vA'.splMint = vA.splMint ∧ vA'.splOwner = vA.splOwner ∧
      vA'.splDelegateOpt = 0 ∧ vA.splAmount.toNat ≤ vA'.splAmount.toNat ∧
      w.splBal c ≤ w.splBal (commitTx c metas signers sPost)) ∧
    (commitTx c metas signers sPost).accts w.dexKey = c.accts w.dexKey := by
  obtain ⟨dA, vA, hdA, hDexA, -, -, hvA, hvInit, hvMint, hvOwn, hvDel, -, -, -⟩ := hInv
  have hAuthNe := X.auth_ne_vault_of_seed_ne hSeed
  have hSrcNe : (metas[X.S.iSrc]'X.S.hiSrc).key ≠ w.vaultKey := X.hSrcAuth ▸ hAuthNe
  obtain ⟨hSz1, hSz2⟩ := X.sizes
  obtain ⟨-, ⟨src', hSrcC, -⟩, ⟨dst', hDstC, hI, -, -, hM, hO, -, hD, -, hOv, hAmt⟩, hOther⟩ :=
    commitTx_tokenTransferCheckedSigned_general_ok X.hB X.hPol X.S X.hHand X.hCaller X.hSpLo X.hSpHi
      X.hSeedLo X.hSeedNW X.hOk
  have c136 : Dex.size.toNat = 136 := rfl
  have hDexNeSrc : (metas[X.S.iSrc]'X.S.hiSrc).key ≠ w.dexKey := fun hk => by
    have := X.src_eq_of_get hk hdA
    have h := hDexA.2.1; rw [← this, hSz1] at h; omega
  have hDexNeDst : (metas[X.S.iDst]'X.S.hiDst).key ≠ w.dexKey := fun hk => by
    have := X.dst_eq_of_get hk hdA
    have h := hDexA.2.1; rw [← this, hSz2] at h; omega
  have hDexKept : (commitTx c metas signers sPost).accts w.dexKey = some dA :=
    hOther w.dexKey dA (Ne.symm hDexNeSrc) (Ne.symm hDexNeDst) hdA (hMid _ _ (Or.inr rfl) hdA)
  have hDexEq : (commitTx c metas signers sPost).accts w.dexKey = c.accts w.dexKey := by rw [hDexKept, hdA]
  have e2 : c.acctOrEmpty w.vaultKey = vA := by unfold Chain.acctOrEmpty; rw [hvA]
  refine ⟨hAuthNe, hSrcNe, ?_, hDexEq⟩
  by_cases hd : (metas[X.S.iDst]'X.S.hiDst).key = w.vaultKey
  · have hDA := X.dst_eq_of_get hd hvA
    rw [hd] at hDstC
    rw [hDA] at hM hO hAmt hD hOv
    have hD' : dst'.splDelegateOpt = 0 := by rw [hD]; exact hvDel
    have hAdd : vA.splAmount.toNat ≤ dst'.splAmount.toNat := by
      rw [hAmt, UInt64.toNat_add, Nat.mod_eq_of_lt hOv]; omega
    refine ⟨vA, dst', hvA, hDstC, hI, hM, hO, hD', hAdd, ?_⟩
    have e1 : (commitTx c metas signers sPost).acctOrEmpty w.vaultKey = dst' := by
      unfold Chain.acctOrEmpty; rw [hDstC]
    unfold TypedWorld.splBal; rw [e1, e2]; exact hAdd
  · have hKept : (commitTx c metas signers sPost).accts w.vaultKey = some vA :=
      hOther w.vaultKey vA (Ne.symm hSrcNe) (Ne.symm hd) hvA (hMid _ _ (Or.inl rfl) hvA)
    refine ⟨vA, vA, hvA, hKept, hvInit, rfl, rfl, hvDel, Nat.le_refl _, ?_⟩
    have e1 : (commitTx c metas signers sPost).acctOrEmpty w.vaultKey = vA := by
      unfold Chain.acctOrEmpty; rw [hKept]
    unfold TypedWorld.splBal; rw [e1, e2]; exact Nat.le_refl _

/-- Both SPL slots of the transfer are owned by the SPL token program (derived from the successful CPI). -/
theorem owners : X.S.srcAcct.owner = splTokenProgId ∧ X.S.dstAcct.owner = splTokenProgId := by
  obtain ⟨hTokLo, hTokNW, hTokId, hSrcLo, hSrcNW, hDstLo, hDstNW, hMintLo, hMintNW, hAuthLo, hAuthNW, hDist,
    hDisj, hLS, hLD⟩ := gen_slot_preconds X.hB X.S
  have hsp := tokenTransferCheckedSigned_general_ok_spec X.hPol X.hHand X.hSpLo X.hSpHi hTokLo hTokNW hTokId
    hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW X.hSeedLo X.hSeedNW hDist hDisj X.hOk
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h30, h31, -, -,
    -, -⟩ := hsp
  have hSA : (c.acctOrEmpty (metas[X.S.iSrc]'X.S.hiSrc).key) = X.S.srcAcct := by
    unfold Chain.acctOrEmpty; rw [X.S.hSrcGet]
  have hDA : (c.acctOrEmpty (metas[X.S.iDst]'X.S.hiDst).key) = X.S.dstAcct := by
    unfold Chain.acctOrEmpty; rw [X.S.hDstGet]
  refine ⟨?_, ?_⟩
  · rw [← hSA, ← slot_owner_eq_agree (progId := w.progId) X.hB X.S.hiSrc X.S.hNdSrc (by decide : 88 ≤ 253)
      X.S.hAgreeSrc]
    exact h30
  · rw [← hDA, ← slot_owner_eq_agree (progId := w.progId) X.hB X.S.hiDst X.S.hNdDst (by decide : 88 ≤ 253)
      X.S.hAgreeDst]
    exact h31

end VaultXferGen


/-- What the fee leg did to the chain at the vault and dex keys, for a dex-key case split `sameDex`:
* `sameDex` (the fee is signed by the real vault PDA): the vault is debited by exactly `fee`;
* otherwise the vault is never debited (credited or untouched) and `w.dexKey` is untouched. -/
def FeeSplOut (w : TypedWorld) (c c₁ : Chain) (fee : Nat) (sameDex : Prop) : Prop :=
  (sameDex → ∃ vA vA' : ChainAcct, c.accts w.vaultKey = some vA ∧ c₁.accts w.vaultKey = some vA' ∧
    vA'.isInitSplTokenV1 ∧ vA'.splMint = vA.splMint ∧ vA'.splOwner = vA.splOwner ∧ vA'.splDelegateOpt = 0 ∧
    vA'.splAmount.toNat + fee = vA.splAmount.toNat) ∧
  (¬ sameDex → (∃ vA vA' : ChainAcct, c.accts w.vaultKey = some vA ∧ c₁.accts w.vaultKey = some vA' ∧
    vA'.isInitSplTokenV1 ∧ vA'.splMint = vA.splMint ∧ vA'.splOwner = vA.splOwner ∧ vA'.splDelegateOpt = 0 ∧
    vA.splAmount.toNat ≤ vA'.splAmount.toNat) ∧ c₁.accts w.dexKey = c.accts w.dexKey)

/-- **`liq_fee_spl_gen_bridge`, `liqFee > 0`.**  The vault-PDA-signed `tokenTransferChecked` of `fee` from slot 5
(`vaultPda`) to slot 3 (`liqTok`), through the unconditional `SplTransferSlotsGen` bridge.  `sameDex` is the seed test
`readPubkey sD keySeedPtr = w.dexKey`; in that case the signer is the vault PDA (`hAuthA`, supplied by the
vault guard `accKey vault = Dex.vaultPda` at the real dex). -/
theorem liq_fee_spl_gen_bridge_pos {w : TypedWorld} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {sD sFee : SvmState}
    (X : VaultXferGen w c metas signers ix hCpi sD sFee) (hInv : w.Inv c)
    (hMid : readPubkey sD X.keySeedPtr ≠ w.dexKey → ∀ (k : Pubkey) (a : ChainAcct),
      (k = w.vaultKey ∨ k = w.dexKey) → c.accts k = some a → MidAgrees c metas signers ix w.progId sD k a)
    (fee : Nat) (hAmt : X.amount.toNat = fee)
    (hAuthA : readPubkey sD X.keySeedPtr = w.dexKey → (metas[X.S.iAuth]'X.S.hiAuth).key = w.vaultKey) :
    FeeSplOut w c (commitTx c metas signers sFee) fee (readPubkey sD X.keySeedPtr = w.dexKey) := by
  refine ⟨fun hEq => ?_, fun hNe => ?_⟩
  · obtain ⟨vA, vA', h1, h2, h3, h4, h5, h6, h7, h8, -, -, -⟩ := X.debit hInv (hAuthA hEq)
    exact ⟨vA, vA', h1, h2, h3, h4, h5, h6, by rw [← hAmt]; omega⟩
  · obtain ⟨-, -, hV, hD⟩ := X.credit_or_untouched hInv hNe (hMid hNe)
    obtain ⟨vA, vA', h1, h2, h3, h4, h5, h6, h7, -⟩ := hV
    exact ⟨⟨vA, vA', h1, h2, h3, h4, h5, h6, h7⟩, hD⟩

/-- **`liq_fee_spl_gen_bridge`, `liqFee = 0`.**  No CPI is issued (`sFee = sD`), so the committed vault and dex
accounts are those of the pre-state whenever they are untouched by the kernel footprint (`hV`, `hD`). -/
theorem liq_fee_spl_gen_bridge_zero {w : TypedWorld} {c c₁ : Chain} (hInv : w.Inv c)
    (hV : c₁.accts w.vaultKey = c.accts w.vaultKey) (sameDex : Prop)
    (hD : ¬ sameDex → c₁.accts w.dexKey = c.accts w.dexKey) : FeeSplOut w c c₁ 0 sameDex := by
  obtain ⟨-, vA, -, -, -, -, hvA, hvI, -, -, hvDel, -, -, -⟩ := hInv
  refine ⟨fun _ => ⟨vA, vA, hvA, by rw [hV, hvA], hvI, rfl, rfl, hvDel, rfl⟩, fun h => ⟨⟨vA, vA, hvA, by rw [hV, hvA],
    hvI, rfl, rfl, hvDel, Nat.le_refl _⟩, hD h⟩⟩

/-- Transport of `FeeSplOut` for the vault key across the mode tail when the vault key sits at a slot that the tail
never writes (`j ∉ ds`): the committed vault account is the same at `sPost` as at `sFee`. -/
theorem feeSplOut_transport_vault {w : TypedWorld} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {sFee sPost : SvmState} {ds : List Nat} {fee : Nat} {sameDex : Prop}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hjd : j ∉ ds) (hWrt : metaIsWritable metas (metas[j]'hj).key = true)
    (hMem : MemStackOr sFee sPost (DF c metas signers ds))
    (hn : (sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset)).toNat =
      (c.acctOrEmpty (metas[j]'hj).key).data.size)
    (hk : (metas[j]'hj).key = w.vaultKey)
    (hOut : FeeSplOut w c (commitTx c metas signers sFee) fee sameDex)
    (hDex : ¬ sameDex → (commitTx c metas signers sPost).accts w.dexKey =
      (commitTx c metas signers sFee).accts w.dexKey) :
    FeeSplOut w c (commitTx c metas signers sPost) fee sameDex := by
  have hT := commitTx_transport_df hB hj hnd hjd hWrt hMem hn
  rw [hk] at hT
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨vA, vA', h1, h2, h3, h4, h5, h6, h7⟩ := hOut.1 h
    exact ⟨vA, vA', h1, by rw [hT]; exact h2, h3, h4, h5, h6, h7⟩
  · obtain ⟨⟨vA, vA', h1, h2, h3, h4, h5, h6, h7⟩, hd⟩ := hOut.2 h
    exact ⟨⟨vA, vA', h1, by rw [hT]; exact h2, h3, h4, h5, h6, h7⟩, (hDex h).trans hd⟩

end SplGen

/-! ### Piece 1 glue: program-slot readbacks at `sPost` (no `MemStackOr` frame: they survive the fee CPI) -/

section Readback

open Percolator.Verify.TypedKernelInvPfl (chain_hdr_eq_read chain_leg_eq_read dataAgrees_readChainAcctFromSlot)

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

/-- `Dex` decoded from a committed slot read equals the typed `SvmState` read. -/
theorem dex_readback (sPost : SvmState) (key : Pubkey) (q : Ptr) (exec : Bool)
    (hv : SpanValid (AccountView.dataPtr q) Dex.size)
    (hlen : Dex.size.toNat ≤ (sPost.readU64 (q + ABI.accDataLenOffset)).toNat) :
    dexOf (readChainAcctFromSlot sPost key q exec) = Dex.read sPost (AccountView.dataPtr q) :=
  (svm_codec Dex : TypedStructCodec Dex).readBytes_eq hv (fun k hk => by
    have hk' : k < Dex.size.toNat := hk
    unfold readChainAcctFromSlot
    exact byteArrayRead_readByteArray sPost _ _ k (by omega))

theorem mkt_readback (sPost : SvmState) (key : Pubkey) (q : Ptr) (exec : Bool)
    (hv : SpanValid (AccountView.dataPtr q) Market.size)
    (hlen : Market.size.toNat ≤ (sPost.readU64 (q + ABI.accDataLenOffset)).toNat) :
    mktOf (readChainAcctFromSlot sPost key q exec) = Market.read sPost (AccountView.dataPtr q) :=
  (svm_codec Market : TypedStructCodec Market).readBytes_eq hv (fun k hk => by
    have hk' : k < Market.size.toNat := hk
    unfold readChainAcctFromSlot
    exact byteArrayRead_readByteArray sPost _ _ k (by omega))

/-- Header and leg readback of a committed portfolio slot. -/
theorem pfl_readback (sPost : SvmState) (key : Pubkey) (q : Ptr) (exec : Bool)
    (hv : SpanValid (AccountView.dataPtr q) PflOff.size)
    (hlen : PflOff.size.toNat ≤ (sPost.readU64 (q + ABI.accDataLenOffset)).toNat) :
    pflOf (readChainAcctFromSlot sPost key q exec) = PortfolioHeader.read sPost (AccountView.dataPtr q) ∧
    ∀ j : Nat, j < 8 → legOf (readChainAcctFromSlot sPost key q exec) j =
      Leg.read sPost (legPtrAt (AccountView.dataPtr q) (UInt64.ofNat j)) := by
  have hA := dataAgrees_readChainAcctFromSlot sPost key q exec hlen
  exact ⟨chain_hdr_eq_read hv hA, fun j hj => chain_leg_eq_read hv hA hj⟩

/-- The owner and `dataLen` of slot `j` read at `sPost` are those of the chain account, provided the footprint `W`
(taken relative to `ACC_MEM_LO`) misses the owner span `[p+40, p+72)` and the length span `[p+80, p+88)`. -/
theorem slot_hdr_intact_split (hB : AgaveTxBounds c metas signers ix) {sPost : SvmState} {W : Ptr → Prop}
    (hFoot : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x → sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hWo : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → ¬ W x)
    (hWl : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → ¬ W x) :
    readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) =
      (c.acctOrEmpty (metas[j]'hj).key).owner ∧
    (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset)).toNat =
      (c.acctOrEmpty (metas[j]'hj).key).data.size := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hLo := hI.1
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 :=
    u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; have := hI.2.1; omega)
  have hOn : (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 :=
    ownerPtr_toNat_of_lt (by have := hI.2.1; omega)
  have h80' : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 :=
    u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; have := hI.2.1; omega)
  have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 := by
    have : ABI.accDataLenOffset.toNat = 80 := rfl
    rw [u64_add_toNat_noWrap (by have := hI.2.1; omega), this]
  have hOw : readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) =
      readPubkey (serializeTx c metas signers ix progId)
        (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) :=
    readPubkey_eq_of_mem_agree (by have := hI.2.1; omega) (fun x hx => by
      have h32 : (32 : UInt64).toNat = 32 := rfl
      unfold inSpanNat at hx
      exact hFoot x (by omega) (hWo x (by unfold inSpanNat; rw [h40]; omega)))
  have hLn : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) =
      (serializeTx c metas signers ix progId).readU64
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) :=
    readU64_eq_of_mem_agree (by rw [h80]; have := hI.2.1; omega) (fun x hx => by
      have h8 : (8 : UInt64).toNat = 8 := rfl
      unfold inSpanNat at hx
      exact hFoot x (by omega) (hWl x (by unfold inSpanNat; rw [h80']; rw [h80] at hx; omega)))
  refine ⟨by rw [hOw]; exact hI.2.2.2.2.1, ?_⟩
  rw [hLn, hI.2.2.2.2.2.2.1, UInt64.toNat_ofNat']
  have hSz := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
  exact Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)

/-- 88-byte header form of `slot_hdr_intact_split`. -/
theorem slot_hdr_intact (hB : AgaveTxBounds c metas signers ix) {sPost : SvmState} {W : Ptr → Prop}
    (hFoot : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x → sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hW : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 88 x → ¬ W x) :
    readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) =
      (c.acctOrEmpty (metas[j]'hj).key).owner ∧
    (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset)).toNat =
      (c.acctOrEmpty (metas[j]'hj).key).data.size := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have h40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 :=
    u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; have := hI.2.1; omega)
  have h80' : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 :=
    u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; have := hI.2.1; omega)
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  exact slot_hdr_intact_split hB hFoot hj hnd
    (fun x hx => hW x (by unfold inSpanNat at hx ⊢; rw [h40] at hx; omega))
    (fun x hx => hW x (by unfold inSpanNat at hx ⊢; rw [h80'] at hx; omega))

/-- The committed account at a writable non-duplicate slot is the slot read from `sPost`. -/
theorem commit_slot_eq (sPost : SvmState) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hWrt : metaIsWritable metas (metas[j]'hj).key = true) :
    (commitTx c metas signers sPost).accts (metas[j]'hj).key =
      some (readChainAcctFromSlot sPost (metas[j]'hj).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
        (c.acctOrEmpty (metas[j]'hj).key).executable) :=
  commitTx_writable_at_slot c metas signers sPost hWrt hj rfl hnd


end Readback


/-! ### Piece 1: the abstract four-account + fee-SPL chain environment and the `StepFacts` assembly -/

section Core

open Percolator.Verify.TypedTradeWire1 (GSum DMId UPred sz_dm sz_dp sz_mp magic_ne_closed)

/-- Chain-level environment of a liquidation commit `c ⟶ c'` (`c' = commitTx … sPost`): the three leading
program-owned slots `k0 k1 k2` (dex / market / victim), an optional family `X` of extra program-owned portfolios
(the mode-1 taker; `X = ⊥` for mode 0) and the family `Y` of SPL-owned slots modified by the fee CPI (`liqTok`,
`vaultPda`; `Y = ⊥` when `liqFee = 0`).  Abstract over the chain: no bundle appears. -/
structure Env3 (w : TypedWorld) (c c' : Chain) (k0 k1 k2 : Pubkey) (oD oM oP aD aM aP : ChainAcct)
    (s0 sPost : SvmState) (d m p : Ptr) : Prop where
  hoD : c.accts k0 = some oD
  hoM : c.accts k1 = some oM
  hoP : c.accts k2 = some oP
  preD : IsDexAcct w.progId oD
  preM : IsMktAcct w.progId oM
  preP : IsPflAcct w.progId oP
  cD : c'.accts k0 = some aD
  cM : c'.accts k1 = some aM
  cP : c'.accts k2 = some aP
  ownD : aD.owner = w.progId
  ownM : aM.owner = w.progId
  ownP : aP.owner = w.progId
  szD : aD.data.size = Dex.size.toNat
  szM : aM.data.size = Market.size.toNat
  szP : aP.data.size = PflOff.size.toNat
  rdD : dexOf aD = Dex.read sPost d
  rdM : mktOf aM = Market.read sPost m
  rdP : pflOf aP = PortfolioHeader.read sPost p
  oldD : dexOf oD = Dex.read s0 d
  oldM : mktOf oM = Market.read s0 m
  oldP : pflOf oP = PortfolioHeader.read s0 p
  mdex : (Market.read s0 m).dex = k0
  pdex : (PortfolioHeader.read s0 p).dex = k0
  oldLeg : ∀ j : Nat, j < 8 → legOf oP j = Leg.read s0 (legPtrAt p (UInt64.ofNat j))
  rdLeg : ∀ j : Nat, j < 8 → legOf aP j = Leg.read sPost (legPtrAt p (UInt64.ofNat j))
  hId : DMId s0 sPost d m p
  k01 : k0 ≠ k1
  k02 : k0 ≠ k2
  k12 : k1 ≠ k2

/-- `Env3` plus the optional extra program-owned portfolios `X` (mode-1 taker), the SPL-owned slots `Y` modified by the
fee CPI, and forward untouchedness of every other key. -/
structure Env4 (w : TypedWorld) (c c' : Chain) (k0 k1 k2 : Pubkey) (oD oM oP aD aM aP : ChainAcct)
    (s0 sPost : SvmState) (d m p : Ptr) (X Y : Pubkey → Prop) : Prop
    extends Env3 w c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p where
  xNe : ∀ k, X k → k ≠ k0 ∧ k ≠ k1 ∧ k ≠ k2
  xPfl : ∀ k, X k → ∃ o a : ChainAcct, c.accts k = some o ∧ c'.accts k = some a ∧
    IsPflAcct w.progId o ∧ IsPflAcct w.progId a ∧ (pflOf a).dex = (pflOf o).dex
  yNe : ∀ k, Y k → k ≠ k0 ∧ k ≠ k1 ∧ k ≠ k2 ∧ ¬ X k
  yOld : ∀ k, Y k → ∀ o : ChainAcct, c.accts k = some o → o.owner = splTokenProgId ∧ o.data.size = 165
  yRet : ∀ k, Y k → ∀ o : ChainAcct, c.accts k = some o → IsRetiredAcct w.progId o →
    ∃ a : ChainAcct, c'.accts k = some a ∧ IsRetiredAcct w.progId a
  untouched : ∀ k a, k ≠ k0 → k ≠ k1 → k ≠ k2 → ¬ X k → ¬ Y k → c.accts k = some a → c'.accts k = some a

variable {w : TypedWorld} {c c' : Chain} {k0 k1 k2 : Pubkey} {oD oM oP aD aM aP : ChainAcct}
  {s0 sPost : SvmState} {d m p : Ptr} {X Y : Pubkey → Prop}

theorem Env3.postD (E : Env3 w c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p) : IsDexAcct w.progId aD := by
  refine ⟨E.ownD, E.szD, ?_⟩
  rw [E.rdD, E.hId.1, ← E.oldD]; exact E.preD.2.2

theorem Env3.postM (E : Env3 w c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p) :
    IsMktAcct w.progId aM ∧ (mktOf aM).dex = (mktOf oM).dex := by
  refine ⟨⟨E.ownM, E.szM, ?_⟩, ?_⟩
  · rw [E.rdM, E.hId.2.1, ← E.oldM]; exact E.preM.2.2
  · rw [E.rdM, E.hId.2.2.1, ← E.oldM]

theorem Env3.postP (E : Env3 w c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p) :
    IsPflAcct w.progId aP ∧ (pflOf aP).dex = (pflOf oP).dex := by
  refine ⟨⟨E.ownP, by rw [portfolioLayout_totalSize]; exact E.szP, ?_⟩, ?_⟩
  · rw [E.rdP, E.hId.2.2.2.1, ← E.oldP]; exact E.preP.2.2
  · rw [E.rdP, E.hId.2.2.2.2, ← E.oldP]

/-- Same-dex preconditions of the three-slot kernels (as `TypedTradeWire1.caseA_pre`, for `Env4`). -/
theorem Env3.casePre (E : Env3 w c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p) (hInv : w.Inv c)
    (hA : k0 = w.dexKey) :
    MktGlobalInv (Market.read s0 m) ∧ DexBucketsConserved (Dex.read s0 d) ∧ GSum s0 p := by
  obtain ⟨dA, vA, hdA, hDexA, hVk, hBk, hvA, hvI, hvM, hvO, hvDel, hvBal, hMk, hPf⟩ := hInv
  have hdOD : dA = oD := by
    rw [← hA] at hdA; rw [E.hoD] at hdA; exact (Option.some.inj hdA).symm
  refine ⟨?_, ?_, ?_⟩
  · have := hMk k1 oM E.hoM E.preM (by rw [E.oldM, E.mdex, hA])
    rw [E.oldM] at this; exact this
  · rw [hdOD, E.oldD] at hBk; exact hBk
  · have := hPf k2 oP E.hoP E.preP (by rw [E.oldP, E.pdex, hA])
    exact Percolator.Verify.TypedTradeWire1.dmp_gsum_of_pflMmExact E.oldP E.oldLeg this

/-- The dex key differs from the market and victim keys (sizes). -/
theorem Env3.dexKey_ne (E : Env3 w c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p) {dA : ChainAcct}
    (hdA : c.accts w.dexKey = some dA) (hDexA : IsDexAcct w.progId dA) :
    w.dexKey ≠ k1 ∧ w.dexKey ≠ k2 := by
  constructor
  · intro h
    rw [h, E.hoM] at hdA
    have := (Option.some.inj hdA) ▸ hDexA
    exact sz_dm (this.2.1.symm.trans E.preM.2.1)
  · intro h
    rw [h, E.hoP] at hdA
    have := (Option.some.inj hdA) ▸ hDexA
    exact sz_dp (this.2.1.symm.trans E.preP.2.1)

/-- **`liq_stepFacts_of_env4`**: the chain-level assembly of `StepFacts` for a liquidation commit from the abstract
environment `Env4`, the state-level fee-aware certificate (`hKeep`, `hDexAuth`, `hV`), the universal predicate lift
(`hUniv`) and the SPL facts at the vault/dex keys (`hSame` for `tx.dex = w.dexKey`: the fee debits the vault by exactly
`fee`; `hForeign` for a foreign dex: the vault is never debited and `w.dexKey` is untouched).  `liquidate` is an
outflow opcode, so the "no SPL debit" clause of `StepFacts` is vacuous. -/
theorem liq_stepFacts_of_env4 (hInv : w.Inv c)
    (E : Env4 w c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p X Y) (fee : Nat)
    (hKeep : k0 = w.dexKey → MktGlobalInv (Market.read s0 m) → DexBucketsConserved (Dex.read s0 d) → GSum s0 p →
      MktGlobalInv (Market.read sPost m) ∧ DexBucketsConserved (Dex.read sPost d) ∧ GSum sPost p ∧
      mktFrozenFields (Market.read sPost m) = mktFrozenFields (Market.read s0 m))
    (hDexAuth : k0 = w.dexKey → MktGlobalInv (Market.read s0 m) → DexBucketsConserved (Dex.read s0 d) →
      (Dex.read sPost d).quoteMint = (Dex.read s0 d).quoteMint ∧
      (Dex.read sPost d).vaultPda = (Dex.read s0 d).vaultPda)
    (hV : (Dex.read sPost d).vaultBalance.toNat + fee = (Dex.read s0 d).vaultBalance.toNat)
    (hUniv : ∀ k a', c'.accts k = some a' → UPred w k a')
    (hSame : k0 = w.dexKey → ∃ vA vA' : ChainAcct, c.accts w.vaultKey = some vA ∧
      c'.accts w.vaultKey = some vA' ∧ vA'.isInitSplTokenV1 ∧ vA'.splMint = vA.splMint ∧
      vA'.splOwner = vA.splOwner ∧ vA'.splDelegateOpt = 0 ∧ vA'.splAmount.toNat + fee = vA.splAmount.toNat)
    (hForeign : k0 ≠ w.dexKey → (∃ vA vA' : ChainAcct, c.accts w.vaultKey = some vA ∧
      c'.accts w.vaultKey = some vA' ∧ vA'.isInitSplTokenV1 ∧ vA'.splMint = vA.splMint ∧
      vA'.splOwner = vA.splOwner ∧ vA'.splDelegateOpt = 0 ∧ vA.splAmount.toNat ≤ vA'.splAmount.toNat) ∧
      c'.accts w.dexKey = c.accts w.dexKey) :
    StepFacts w (.live .liquidate) c c' := by
  have hInv' := hInv
  obtain ⟨dA, vA, hdA, hDexA, hVk, hBk, hvA, hvI, hvM, hvO, hvDel, hvBal, -, -⟩ := hInv'
  have c1 : Dex.size.toNat = 136 := rfl
  have c2 : Market.size.toNat = 464 := rfl
  have c3 : portfolioLayout.totalSize.toNat = 976 := by rw [portfolioLayout_totalSize]; rfl
  obtain ⟨hmD, hmM, hmP⟩ := magic_ne_closed
  -- the dex clause shared by `Inv` and `Frozen`
  have hDexOut : ∃ dA', c'.accts w.dexKey = some dA' ∧ IsDexAcct w.progId dA' ∧
      (dexOf dA').quoteMint = (dexOf dA).quoteMint ∧ (dexOf dA').vaultPda = (dexOf dA).vaultPda ∧
      DexBucketsConserved (dexOf dA') ∧
      ((k0 = w.dexKey → (dexOf dA').vaultBalance.toNat + fee = (dexOf dA).vaultBalance.toNat) ∧
       (k0 ≠ w.dexKey → dA' = dA)) := by
    by_cases hA : k0 = w.dexKey
    · obtain ⟨hM0, hC0, hG0⟩ := E.casePre hInv hA
      obtain ⟨-, hC1, -, -⟩ := hKeep hA hM0 hC0 hG0
      have hdOD : dA = oD := by
        rw [← hA] at hdA; rw [E.hoD] at hdA; exact (Option.some.inj hdA).symm
      subst hdOD
      refine ⟨aD, by rw [← hA]; exact E.cD, E.postD, ?_, ?_, ?_, ?_, fun h => absurd hA h⟩
      · rw [E.rdD, E.oldD]; exact (hDexAuth hA hM0 hC0).1
      · rw [E.rdD, E.oldD]; exact (hDexAuth hA hM0 hC0).2
      · rw [E.rdD]; exact hC1
      · intro _; rw [E.rdD, E.oldD]; exact hV
    · obtain ⟨-, hCe⟩ := hForeign hA
      refine ⟨dA, by rw [hCe]; exact hdA, hDexA, rfl, rfl, hBk, fun h => absurd h hA, fun _ => rfl⟩
  obtain ⟨dA', hc1, hIs, hq, hv, hcons', hVrel, hDexSame⟩ := hDexOut
  -- the vault clause shared by `Inv` and the ledger
  have hVault : ∃ vA' : ChainAcct, c'.accts w.vaultKey = some vA' ∧ vA'.isInitSplTokenV1 ∧
      vA'.splMint = vA.splMint ∧ vA'.splOwner = vA.splOwner ∧ vA'.splDelegateOpt = 0 ∧
      ((k0 = w.dexKey → vA'.splAmount.toNat + fee = vA.splAmount.toNat) ∧
       (k0 ≠ w.dexKey → vA.splAmount.toNat ≤ vA'.splAmount.toNat)) := by
    by_cases hA : k0 = w.dexKey
    · obtain ⟨vA0, vA', hv0, hv1, hI', hM', hO', hD', hAm⟩ := hSame hA
      have e : vA0 = vA := Option.some.inj (hv0.symm.trans hvA)
      subst e
      exact ⟨vA', hv1, hI', hM', hO', hD', fun _ => hAm, fun h => absurd hA h⟩
    · obtain ⟨⟨vA0, vA', hv0, hv1, hI', hM', hO', hD', hAm⟩, -⟩ := hForeign hA
      have e : vA0 = vA := Option.some.inj (hv0.symm.trans hvA)
      subst e
      exact ⟨vA', hv1, hI', hM', hO', hD', fun h => absurd h hA, fun _ => hAm⟩
  obtain ⟨vA', hvA', hvI', hvM', hvO', hvDel', hSrel⟩ := hVault
  have hSpl : w.splBal c = vA.splAmount.toNat := by
    unfold TypedWorld.splBal Chain.acctOrEmpty; rw [hvA]
  have hSpl' : w.splBal c' = vA'.splAmount.toNat := by
    unfold TypedWorld.splBal Chain.acctOrEmpty; rw [hvA']
  have hVb : w.vaultBal c = (dexOf dA).vaultBalance.toNat := by
    unfold TypedWorld.vaultBal Chain.acctOrEmpty; rw [hdA]
  have hVb' : w.vaultBal c' = (dexOf dA').vaultBalance.toNat := by
    unfold TypedWorld.vaultBal Chain.acctOrEmpty; rw [hc1]
  have hLedger : w.splBal c + w.vaultBal c' ≤ w.splBal c' + w.vaultBal c ∧
      (dexOf dA').vaultBalance.toNat ≤ vA'.splAmount.toNat := by
    rw [hSpl, hSpl', hVb, hVb']
    by_cases hA : k0 = w.dexKey
    · have h1 := hVrel hA; have h2 := hSrel.1 hA
      constructor <;> omega
    · have h1 := hDexSame hA; subst h1; have h2 := hSrel.2 hA
      constructor <;> omega
  -- authority freezing
  have frozen : AuthFrozen w.progId w.dexKey c c' := by
    refine ⟨fun dA0 hdA0 hDex0 => ?_, fun k a hk hM hd => ?_, fun k a hk hR => ?_⟩
    · have e : dA0 = dA := Option.some.inj (hdA0.symm.trans hdA)
      subst e
      exact ⟨dA', hc1, hIs, hq, hv⟩
    · by_cases e0 : k = k0
      · subst e0; rw [E.hoD] at hk
        have e := Option.some.inj hk; subst e
        have := hM.2.1; have := E.preD.2.1; omega
      by_cases e1 : k = k1
      · subst e1; rw [E.hoM] at hk
        have e := Option.some.inj hk; subst e
        have hA : k0 = w.dexKey := by rw [E.oldM, E.mdex] at hd; exact hd
        obtain ⟨hM0, hC0, hG0⟩ := E.casePre hInv hA
        obtain ⟨-, -, -, hAu⟩ := hKeep hA hM0 hC0 hG0
        refine ⟨aM, E.cM, Or.inl ⟨E.postM.1, ?_, ?_⟩⟩
        · rw [E.postM.2]; exact hd
        · rw [E.rdM, E.oldM]; exact hAu
      by_cases e2 : k = k2
      · subst e2; rw [E.hoP] at hk
        have e := Option.some.inj hk; subst e
        have := hM.2.1; have := E.preP.2.1; omega
      by_cases hX : X k
      · obtain ⟨o, a2, ho, ha2, hPo, hPa, hdd⟩ := E.xPfl k hX
        rw [ho] at hk; have e := Option.some.inj hk; subst e
        have := hM.2.1; have := hPo.2.1; omega
      by_cases hY : Y k
      · obtain ⟨-, hsz⟩ := E.yOld k hY a hk
        have := hM.2.1; omega
      · exact ⟨a, E.untouched k a e0 e1 e2 hX hY hk, Or.inl ⟨hM, hd, rfl⟩⟩
    · by_cases e0 : k = k0
      · subst e0; rw [E.hoD] at hk
        have e := Option.some.inj hk; subst e
        exact absurd (E.preD.2.2.symm.trans hR.2.2) hmD
      by_cases e1 : k = k1
      · subst e1; rw [E.hoM] at hk
        have e := Option.some.inj hk; subst e
        exact absurd (E.preM.2.2.symm.trans hR.2.2) hmM
      by_cases e2 : k = k2
      · subst e2; rw [E.hoP] at hk
        have e := Option.some.inj hk; subst e
        exact absurd (E.preP.2.2.symm.trans hR.2.2) hmP
      by_cases hX : X k
      · obtain ⟨o, a2, ho, ha2, hPo, hPa, hdd⟩ := E.xPfl k hX
        rw [ho] at hk; have e := Option.some.inj hk; subst e
        exact absurd (hPo.2.2.symm.trans hR.2.2) hmP
      by_cases hY : Y k
      · exact E.yRet k hY a hk hR
      · exact ⟨a, E.untouched k a e0 e1 e2 hX hY hk, hR⟩
  refine ⟨⟨dA', vA', hc1, hIs, hv.trans hVk, hcons', hvA', hvI', hvM'.trans (hvM.trans hq.symm), ?_, hvDel',
    hLedger.2, fun k a hk h1 h2 => (hUniv k a hk).1 ⟨h1, h2⟩, fun k a hk h1 h2 => (hUniv k a hk).2 ⟨h1, h2⟩⟩,
    frozen, hLedger.1, fun h => absurd h (by decide)⟩
  rw [hvO'] ; exact hvO

end Core

section Glue

open Percolator.Verify.TypedKernelInvPfl (chain_hdr_eq_read chain_leg_eq_read)

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}

open Percolator.Verify.TypedKernelInvPfl (DataAgrees) in
/-- **Program-slot environment of a liquidation commit.**  From a seven-slot bundle whose slots 0/1/2 are the
dex / market / victim portfolio, the footprint `W` of the whole run (relative to `ACC_MEM_LO`, so it survives the fee
CPI) and the entry-state identities, the committed accounts at the three program keys are the slots read from
`sPost`, with exact typed readbacks (`Env3`). -/
theorem liq_env3 (w : TypedWorld) (hB : AgaveTxBounds c metas signers ix)
    (b : TxSlotBundle c metas signers ix w.progId 7) (hnd : ∀ i, b.nonDup i = true)
    {s0 sPost : SvmState} (hs0 : s0.mem = b.sPre.mem) {oD oM oP : ChainAcct}
    (o0 : c.accts (b.key 0) = some oD ∧ oD.owner = w.progId ∧ oD.data.size = Dex.size.toNat ∧
      byteArrayReadU32 oD.data 0 = MAGIC_DEX)
    (o1 : c.accts (b.key 1) = some oM ∧ oM.owner = w.progId ∧ oM.data.size = Market.size.toNat ∧
      byteArrayReadU32 oM.data 0 = MAGIC_MARKET)
    (o2 : c.accts (b.key 2) = some oP ∧ oP.owner = w.progId ∧ oP.data.size = PflOff.size.toNat ∧
      byteArrayReadU32 oP.data 0 = MAGIC_PORTFOLIO)
    (wD : metaIsWritable metas (b.key 0) = true) (wM : metaIsWritable metas (b.key 1) = true)
    (wP : metaIsWritable metas (b.key 2) = true)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (mdex : (Market.read s0 (b.dataPtr 1)).dex = b.key 0)
    (pdex : (PortfolioHeader.read s0 (b.dataPtr 2)).dex = b.key 0)
    (hId : Percolator.Verify.TypedTradeWire1.DMId s0 sPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    {W : Ptr → Prop}
    (hFoot : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x → sPost.mem x = b.sPre.mem x)
    (hW : ∀ i : Nat, i < 3 → ∀ x, inSpanNat (b.slotPtr i) 88 x → ¬ W x) :
    Env3 w c (commitTx c metas signers sPost) (b.key 0) (b.key 1) (b.key 2) oD oM oP
      (readChainAcctFromSlot sPost (b.key 0) (b.slotPtr 0) (c.acctOrEmpty (b.key 0)).executable)
      (readChainAcctFromSlot sPost (b.key 1) (b.slotPtr 1) (c.acctOrEmpty (b.key 1)).executable)
      (readChainAcctFromSlot sPost (b.key 2) (b.slotPtr 2) (c.acctOrEmpty (b.key 2)).executable)
      s0 sPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) := by
  obtain ⟨hoD, ownD, szD, magD⟩ := o0
  obtain ⟨hoM, ownM, szM, magM⟩ := o1
  obtain ⟨hoP, ownP, szP, magP⟩ := o2
  have hL : 7 ≤ metas.length := b.hLen
  have nd : ∀ i : Nat, ∀ hi : i < 3,
      ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; omega)).isDup = false := fun i hi =>
    b.hNonDup ⟨i, by omega⟩ (hnd ⟨i, by omega⟩)
  have hslot : ∀ (i : Nat) (hi : i < 3) (o : ChainAcct), c.acctOrEmpty (metas[i]'(by omega)).key = o →
      readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) = o.owner ∧
      (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + ABI.accDataLenOffset)).toNat =
        o.data.size := by
    intro i hi o ho
    have h := slot_hdr_intact hB hFoot (by omega) (nd i hi) (hW i hi)
    rw [ho] at h; exact h
  have hAcD : c.acctOrEmpty (metas[0]'(by omega)).key = oD := by unfold Chain.acctOrEmpty; exact (by rw [show (metas[0]'(by omega)).key = b.key 0 from rfl, hoD])
  have hAcM : c.acctOrEmpty (metas[1]'(by omega)).key = oM := by unfold Chain.acctOrEmpty; exact (by rw [show (metas[1]'(by omega)).key = b.key 1 from rfl, hoM])
  have hAcP : c.acctOrEmpty (metas[2]'(by omega)).key = oP := by unfold Chain.acctOrEmpty; exact (by rw [show (metas[2]'(by omega)).key = b.key 2 from rfl, hoP])
  obtain ⟨hO0, hN0⟩ := hslot 0 (by omega) oD hAcD
  obtain ⟨hO1, hN1⟩ := hslot 1 (by omega) oM hAcM
  obtain ⟨hO2, hN2⟩ := hslot 2 (by omega) oP hAcP
  have p0 : b.slotPtr 0 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 := rfl
  have p1 : b.slotPtr 1 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1 := rfl
  have p2 : b.slotPtr 2 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 := rfl
  -- pre-state typed reads
  have hdsz : Dex.size.toNat ≤ (b.acct 0).data.size := by
    show Dex.size.toNat ≤ (c.acctOrEmpty (b.key 0)).data.size
    rw [show c.acctOrEmpty (b.key 0) = oD by unfold Chain.acctOrEmpty; rw [hoD], szD]; exact Nat.le_refl _
  have hmsz : Market.size.toNat ≤ (b.acct 1).data.size := by
    show Market.size.toNat ≤ (c.acctOrEmpty (b.key 1)).data.size
    rw [show c.acctOrEmpty (b.key 1) = oM by unfold Chain.acctOrEmpty; rw [hoM], szM]; exact Nat.le_refl _
  have hpsz : PortfolioHeader.size.toNat ≤ (b.acct 2).data.size := by
    show PortfolioHeader.size.toNat ≤ (c.acctOrEmpty (b.key 2)).data.size
    rw [show c.acctOrEmpty (b.key 2) = oP by unfold Chain.acctOrEmpty; rw [hoP], szP]; decide
  have hAD : b.acct 0 = oD := by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hoD]
  have hAM : b.acct 1 = oM := by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hoM]
  have hAP : b.acct 2 = oP := by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hoP]
  have oldD : dexOf oD = Dex.read s0 (b.dataPtr 0) := by
    have h := Dex.readBytes_eq_read_pre b (hnd 0) hdsz
    rw [hAD] at h; rw [Percolator.Verify.TypedTradeWire1.dmp_dex_mem hs0]; exact h
  have oldM : mktOf oM = Market.read s0 (b.dataPtr 1) := by
    have h := Market.readBytes_eq_read_pre b (hnd 1) hmsz
    rw [hAM] at h; rw [Percolator.Verify.TypedTradeWire1.dmp_mkt_mem hs0]; exact h
  have hag : Percolator.Verify.TypedKernelInvPfl.DataAgrees s0 (b.dataPtr 2) oP := by
    intro off hoff
    have h := (b.slot_info (hnd 2)).2.2.2.2.2.2.2.2.2 off (by rw [hAP, szP]; exact hoff)
    rw [hAP] at h; rw [hs0]; exact h.symm
  have oldP : pflOf oP = PortfolioHeader.read s0 (b.dataPtr 2) := chain_hdr_eq_read pf.vp hag
  have hlD : Dex.size.toNat ≤ (sPost.readU64 (b.slotPtr 0 + ABI.accDataLenOffset)).toNat := by
    have := hN0; have := szD
    show Dex.size.toNat ≤ (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset)).toNat
    omega
  have hlM : Market.size.toNat ≤ (sPost.readU64 (b.slotPtr 1 + ABI.accDataLenOffset)).toNat := by
    have := hN1; have := szM
    show Market.size.toNat ≤ (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1 + ABI.accDataLenOffset)).toNat
    omega
  have hlP : PflOff.size.toNat ≤ (sPost.readU64 (b.slotPtr 2 + ABI.accDataLenOffset)).toNat := by
    have := hN2; have := szP
    show PflOff.size.toNat ≤ (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + ABI.accDataLenOffset)).toNat
    omega
  refine ⟨hoD, hoM, hoP, ⟨ownD, szD, magD⟩, ⟨ownM, szM, magM⟩,
    ⟨ownP, by rw [portfolioLayout_totalSize]; exact szP, magP⟩,
    commit_slot_eq sPost (j := 0) (by omega) (nd 0 (by omega)) wD,
    commit_slot_eq sPost (j := 1) (by omega) (nd 1 (by omega)) wM,
    commit_slot_eq sPost (j := 2) (by omega) (nd 2 (by omega)) wP,
    hO0.trans ownD, hO1.trans ownM, hO2.trans ownP,
    (readChainAcctFromSlot_size sPost _ _ _).trans (hN0.trans szD),
    (readChainAcctFromSlot_size sPost _ _ _).trans (hN1.trans szM),
    (readChainAcctFromSlot_size sPost _ _ _).trans (hN2.trans szP),
    dex_readback sPost (b.key 0) (b.slotPtr 0) _ pf.vd hlD,
    mkt_readback sPost (b.key 1) (b.slotPtr 1) _ pf.vm hlM,
    (pfl_readback sPost (b.key 2) (b.slotPtr 2) _ pf.vp hlP).1,
    oldD, oldM, oldP, mdex, pdex,
    fun j hj => chain_leg_eq_read pf.vp hag hj,
    fun j hj => (pfl_readback sPost (b.key 2) (b.slotPtr 2) _ pf.vp hlP).2 j hj,
    hId,
    b.key_ne (i := 0) (j := 1) (by decide) (hnd 0) (hnd 1),
    b.key_ne (i := 0) (j := 2) (by decide) (hnd 0) (hnd 2),
    b.key_ne (i := 1) (j := 2) (by decide) (hnd 1) (hnd 2)⟩


/-- A bundle's full dirty slots are the index-based `DF`. -/
theorem inDirtySlots_sub_DF {k : Nat} (b : TxSlotBundle c metas signers ix progId k) {ds : List Nat} {x : Ptr}
    (h : b.inDirtySlots ds x) : DF c metas signers ds x := by
  obtain ⟨i, hi, hnd, hx⟩ := h
  exact ⟨i.val, Nat.lt_of_lt_of_le i.isLt b.hLen, hi, b.hNonDup i hnd, hx⟩

/-- The footprint of the SPL transfer between two 165-byte non-duplicate slots lies in their full slots. -/
theorem splFoot_sub_df (hB : AgaveTxBounds c metas signers ix) {i j : Nat} (hi : i < metas.length)
    (hj : j < metas.length)
    (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (szi : (c.acctOrEmpty (metas[i]'hi).key).data.size = 165)
    (szj : (c.acctOrEmpty (metas[j]'hj).key).data.size = 165) {x : Ptr}
    (hx : SplTransferFootprintGen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) x) :
    DF c metas signers [i, j] x := by
  have hIi := serializeTx_slot_info c metas signers ix Pubkey.zero hB hi hndi
  have hIj := serializeTx_slot_info c metas signers ix Pubkey.zero hB hj hndj
  have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDi : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 88 :=
    dataPtr_toNat_of_lt (by have := hIi.2.1; omega)
  have hDj : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 :=
    dataPtr_toNat_of_lt (by have := hIj.2.1; omega)
  have hLi : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + ABI.accLamportsOffset).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 72 := by
    have : ABI.accLamportsOffset.toNat = 72 := rfl
    rw [u64_add_toNat_noWrap (by have := hIi.2.1; omega), this]
  have hLj : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 72 := by
    have : ABI.accLamportsOffset.toNat = 72 := rfl
    rw [u64_add_toNat_noWrap (by have := hIj.2.1; omega), this]
  have h65 : (65 : UInt64).toNat = 65 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h64 : ∀ (a : UInt64), (AccountView.dataPtr a).toNat + 64 < 2 ^ 64 → ((AccountView.dataPtr a) + 64).toNat = (AccountView.dataPtr a).toNat + 64 := fun a h =>
    u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega)
  rcases hx with hx | hx | hx | hx
  · refine ⟨i, hi, by simp, hndi, ?_⟩
    unfold inSpan at hx; unfold inSlotFull inSpanNat
    rw [h64 _ (by have := hIi.2.1; omega), h65] at hx
    rw [szi]; omega
  · refine ⟨j, hj, by simp, hndj, ?_⟩
    unfold inSpan at hx; unfold inSlotFull inSpanNat
    rw [h64 _ (by have := hIj.2.1; omega), h8] at hx
    rw [szj]; omega
  · refine ⟨i, hi, by simp, hndi, ?_⟩
    unfold inSpan at hx; unfold inSlotFull inSpanNat
    rw [hLi, h8] at hx; rw [szi]; omega
  · refine ⟨j, hj, by simp, hndj, ?_⟩
    unfold inSpan at hx; unfold inSlotFull inSpanNat
    rw [hLj, h8] at hx; rw [szj]; omega

/-- **Global untouchedness**: a key that sits at no dirty (non-duplicate) slot keeps its account across `commitTx`,
given the `ACC_MEM_LO`-relative footprint `W ⊆ DF ds`. -/
theorem liq_untouched (hB : AgaveTxBounds c metas signers ix) {sPost : SvmState} {ds : List Nat} {W : Ptr → Prop}
    (hFoot : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x → sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    (hWsub : ∀ x, W x → DF c metas signers ds x) {k : Pubkey}
    (hNotDirty : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      (metas[j]'hj).key = k → j ∉ ds)
    (hNotNew : c.accts k = none → metaIsWritable metas k = false) :
    (commitTx c metas signers sPost).accts k = c.accts k := by
  refine commitTx_untouched_of_not_in_dirtySlots_full c metas signers ix progId sPost ds hB (fun x hx hall => ?_)
    hNotDirty hNotNew
  apply hFoot x hx
  intro hW
  obtain ⟨i, hi, hid, hnd, hfull⟩ := hWsub x hW
  exact hall i hi hnd hid hfull


open Percolator.Verify.TypedTradeWire1 (UPred uPred_lam uPred_empty uPred_old) in
/-- **Universal lift of `UPred` across the liquidation commit.**  If `W ⊆ DF ds` and every writable non-duplicate
dirty slot `j ∈ ds` commits an account satisfying `UPred` (the program slots via `Env3`, the SPL slots by size), then
every account of the committed chain satisfies `UPred`. -/
theorem liq_univ (w : TypedWorld) (hCpi : VerifyCpiHandler) (hB : AgaveTxBounds c metas signers ix)
    (hInv : w.Inv c) {sPost : SvmState} {ds : List Nat} {W : Ptr → Prop}
    (hFoot : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x →
      sPost.mem x = (serializeTxWithCpi c metas signers ix w.progId hCpi).mem x)
    (hWsub : ∀ x, W x → DF c metas signers ds x)
    (hDirtyUP : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      j ∈ ds → metaIsWritable metas (metas[j]'hj).key = true →
      UPred w (metas[j]'hj).key (readChainAcctFromSlot sPost (metas[j]'hj).key
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).executable)) :
    ∀ k a', (commitTx c metas signers sPost).accts k = some a' → UPred w k a' := by
  refine commitTx_preserves_universal_acct_pred (UPred w) (uPred_lam w) (uPred_empty w) c metas signers ix w.progId
    hCpi sPost W hB (uPred_old w hInv) hFoot ?_
  intro k j hj hkj hnd hWrt ⟨x, hx, hWx⟩
  subst hkj
  refine hDirtyUP j hj hnd ?_ hWrt
  obtain ⟨i, hi, hid, hndi, hfull⟩ := hWsub x hWx
  by_cases hij : i = j
  · subst hij; exact hid
  · exfalso
    have hI := serializeTx_slot_info c metas signers ix w.progId hB hj hnd
    have hx' := inSlotHeaderOrData_sub_inSlotFull hI.2.1 hx
    exact inSlotFull_disjoint_of_ne c metas signers ix w.progId hB hi hj hij hndi hnd hx' hfull


/-- The 88-byte header of a non-duplicate slot never meets the data regions of the dirty-data slots. -/
theorem hdr_not_dirtyData {k : Nat} (b : TxSlotBundle c metas signers ix progId k) {dirty : List Nat} {i : Fin k}
    (hnd : b.nonDup i = true) : ∀ x, inSpan (b.slotPtr i.val) 88 x → ¬ b.inDirtyDataSlots dirty x := by
  have hI := b.slot_info hnd
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  rintro x hx ⟨j, _, hjNd, hjIn⟩
  have hJ := b.slot_info hjNd
  have hPD := dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
  unfold inSpan at hx; unfold TxSlotBundle.dataPtr inSpanNat at hjIn; rw [hPD] at hjIn
  have h88 : (88 : UInt64).toNat = 88 := rfl
  by_cases hEq : j = i
  · subst hEq; omega
  · have hd := (b.disj_hdr (fun h => hEq h.symm) hnd hjNd).2
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    unfold spansDisjoint TxSlotBundle.dataPtr at hd; rw [hPD] at hd
    have hNoWJ : (UInt64.ofNat (b.acct j).data.size + ABI.maxPermittedDataIncrease).toNat =
        (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat := by
      have hSz := b.hB.2.1 (b.accMeta j) (List.getElem_mem (Nat.lt_of_lt_of_le j.isLt b.hLen))
      have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
      rw [u64_add_toNat_noWrap, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
    rw [hNoWJ] at hd
    rw [h88] at hx
    rcases hd with h1 | h2 <;> omega


theorem DF_mono {ds ds' : List Nat} (h : ∀ j, j ∈ ds → j ∈ ds') {x : Ptr} (hx : DF c metas signers ds x) :
    DF c metas signers ds' x := by
  obtain ⟨i, hi, hid, hnd, hf⟩ := hx
  exact ⟨i, hi, h i hid, hnd, hf⟩

section YRet

open LeanSVM.Verify.DoStep
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

/-- Retired-account preservation at an SPL slot `j` whose owner / `dataLen` / first four data bytes are outside the
footprint `W` (this is what replaces `hProgNeSpl`). -/
theorem liq_yRet (hB : AgaveTxBounds c metas signers ix) {sPost : SvmState} {W : Ptr → Prop}
    (hFoot : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hWo : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → ¬ W x)
    (hWl : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → ¬ W x)
    (hWm : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 88) 4 x → ¬ W x)
    {o : ChainAcct} (ho : c.accts (metas[j]'hj).key = some o) (hR : IsRetiredAcct progId o) :
    ∃ a, (commitTx c metas signers sPost).accts (metas[j]'hj).key = some a ∧ IsRetiredAcct progId a := by
  obtain ⟨a, hPost⟩ := commitTx_some_of_some c metas signers sPost ho
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  let W' : Ptr → Prop := fun x => W x ∨ x.toNat < ACC_MEM_LO.toNat
  have hOut : memEqOutside sPost.mem (serializeTx c metas signers ix progId).mem W' := fun x hx => by
    apply hFoot x
    · exact Nat.le_of_not_lt fun h => hx (Or.inr h)
    · exact fun h => hx (Or.inl h)
  have hsame : ∀ (j' : Nat) (hj' : j' < metas.length), (metas[j']'hj').key = (metas[j]'hj).key →
      ((txAccSpecs c metas signers)[j']'(by rw [txAccSpecs_length]; exact hj')).isDup = false → j' = j := by
    intro j' hj' hk hnd'
    exact Classical.byContradiction fun hne => txAccSpecs_nonDup_key_ne c metas signers hj' hj hne hnd' hnd hk
  have h40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 :=
    u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; have := hI.2.1; omega)
  have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 :=
    u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; have := hI.2.1; omega)
  have h88 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 88).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 :=
    u64_add_toNat_noWrap (by have : (88 : UInt64).toNat = 88 := rfl; have := hI.2.1; omega)
  have hLo := hI.1
  have hOn : (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 :=
    ownerPtr_toNat_of_lt (by have := hI.2.1; omega)
  have hDn : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 :=
    dataPtr_toNat_of_lt (by have := hI.2.1; omega)
  have hDn' : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat 0).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 := by
    rw [u64_add_ofNat_toNat_noWrap (by rw [hDn]; have := hI.2.1; omega), hDn]
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have mk : ∀ {x : Ptr}, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x → ¬ W' x := fun hx hW h =>
    h.elim hW (fun h => by omega)
  have eo := commitTx_owner_eq_of_mem_eq_outside c metas signers ix progId sPost W' hB ho hPost hOut
    (fun j' hj' hk hnd' x hx => by
      have := hsame j' hj' hk hnd'; subst this
      unfold inSpan at hx; rw [h32, hOn] at hx
      exact mk (by omega) (hWo x (by unfold inSpanNat; rw [h40]; omega)))
  have el := commitTx_dataLen_eq_of_mem_eq_outside c metas signers ix progId sPost W' hB ho hPost hOut
    (fun j' hj' hk hnd' x hx => by
      have := hsame j' hj' hk hnd'; subst this
      have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j' + ABI.accDataLenOffset).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j').toNat + 80 :=
        u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; have := hI.2.1; omega)
      unfold inSpan at hx; rw [h8, hP80] at hx
      exact mk (by omega) (hWl x (by unfold inSpanNat; rw [h80]; omega)))
  obtain ⟨hOw, hSz, hMg⟩ := hR
  have hSz' : 4 ≤ a.data.size := by rw [el]; exact hSz
  refine ⟨a, hPost, eo.trans hOw, hSz', ?_⟩
  have em := commitTx_readU32_eq_of_mem_eq_outside c metas signers ix progId sPost W' 0 (by omega) hB ho hPost hOut
    (fun j' hj' hk hnd' x hx => by
      have := hsame j' hj' hk hnd'; subst this
      have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j' + ABI.accDataLenOffset).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j').toNat + 80 :=
        u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; have := hI.2.1; omega)
      unfold inSpan at hx; rw [h8, hP80] at hx
      exact mk (by omega) (hWl x (by unfold inSpanNat; rw [h80]; omega)))
    (fun j' hj' hk hnd' x hx => by
      have := hsame j' hj' hk hnd'; subst this
      unfold inSpan at hx; rw [h4, hDn'] at hx
      exact mk (by omega) (hWm x (by unfold inSpanNat; rw [h88]; omega)))
  rw [em]; exact hMg


/-- `liq_yRet` for a footprint `W ⊆ A ∪ SP`, `A ⊆ DF ds0` (other slots) and `SP` missing owner / `dataLen` /
head of the slot. -/
theorem liq_yRet_of_split (hB : AgaveTxBounds c metas signers ix) {sPost : SvmState} {W A SP : Ptr → Prop}
    {ds0 : List Nat}
    (hFoot : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    (hWAS : ∀ x, W x → A x ∨ SP x) (hA : ∀ x, A x → DF c metas signers ds0 x)
    {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hnot : j ∉ ds0)
    (hSP : ∀ x, SP x →
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∧
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x ∧
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 88) 4 x)
    {o : ChainAcct} (ho : c.accts (metas[j]'hj).key = some o) (hR : IsRetiredAcct progId o) :
    ∃ a, (commitTx c metas signers sPost).accts (metas[j]'hj).key = some a ∧ IsRetiredAcct progId a := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 :=
    u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; have := hI.2.1; omega)
  have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 :=
    u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; have := hI.2.1; omega)
  have h88 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 88).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 :=
    u64_add_toNat_noWrap (by have : (88 : UInt64).toNat = 88 := rfl; have := hI.2.1; omega)
  have hAn : ∀ x, A x → inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
      (c.acctOrEmpty (metas[j]'hj).key).data.size x → False := by
    intro x hx hxf
    obtain ⟨i, hi, hid, hndi, hfull⟩ := hA x hx
    have hij : i ≠ j := fun h => hnot (h ▸ hid)
    exact inSlotFull_disjoint_of_ne c metas signers ix progId hB hi hj hij hndi hnd hxf hfull
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  refine liq_yRet hB hFoot hj hnd (fun x hx hW => ?_) (fun x hx hW => ?_) (fun x hx hW => ?_) ho hR
  · rcases hWAS x hW with h | h
    · exact hAn x h (by unfold inSlotFull inSpanNat; unfold inSpanNat at hx; rw [h40] at hx; omega)
    · exact (hSP x h).1 hx
  · rcases hWAS x hW with h | h
    · exact hAn x h (by unfold inSlotFull inSpanNat; unfold inSpanNat at hx; rw [h80] at hx; omega)
    · exact (hSP x h).2.1 hx
  · rcases hWAS x hW with h | h
    · exact hAn x h (by unfold inSlotFull inSpanNat; unfold inSpanNat at hx; rw [h88] at hx; omega)
    · exact (hSP x h).2.2 hx

end YRet

open Percolator.Verify.TypedTradeWire1 (UPred) in
/-- Post-state `UPred` of the three program accounts (as `TypedTradeWire1.uPred_post`, for `Env3`). -/
theorem Env3.uPred_post {w : TypedWorld} {c' : Chain} {k0 k1 k2 : Pubkey} {oD oM oP aD aM aP : ChainAcct}
    {s0 sPost : SvmState} {d m p : Ptr}
    (E : Env3 w c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p)
    (hA : k0 = w.dexKey → MktGlobalInv (Market.read sPost m) ∧
      Percolator.Verify.TypedTradeWire1.GSum sPost p) :
    UPred w k0 aD ∧ UPred w k1 aM ∧ UPred w k2 aP := by
  refine ⟨⟨fun ⟨h, _⟩ => absurd (E.szD.symm.trans h.2.1) Percolator.Verify.TypedTradeWire1.sz_dm,
      fun ⟨h, _⟩ => absurd (E.szD.symm.trans h.2.1) Percolator.Verify.TypedTradeWire1.sz_dp⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨_, hd⟩
    have hd' : k0 = w.dexKey := by rw [(E.postM).2, E.oldM, E.mdex] at hd; exact hd
    have := (hA hd').1
    rw [E.rdM]; exact this
  · rintro ⟨h, _⟩
    exact absurd (E.szM.symm.trans h.2.1) Percolator.Verify.TypedTradeWire1.sz_mp
  · rintro ⟨h, _⟩
    exact absurd (E.szP.symm.trans h.2.1)
      (fun e => Percolator.Verify.TypedTradeWire1.sz_mp (by rw [← portfolioLayout_totalSize] at e; exact e.symm))
  · rintro ⟨_, hd⟩
    have hd' : k0 = w.dexKey := by rw [(E.postP).2, E.oldP, E.pdex] at hd; exact hd
    exact TypedCommitAndSplBridge.pflMmExact_of_svmActiveLegSum E.rdP E.rdLeg (hA hd').2


open Percolator.Verify.TypedTradeWire1 (UPred GSum DMId) in
/-- **`liq_stepFacts_of_cert` (mode 0, fee-aware, with the fee-SPL environment).**  From the three program slots of a
seven-slot bundle (`Env3` via `liq_env3`), the state-level fee-aware certificate (`hId`, `hKeep`, `hDexAuth`, `hV`),
the `ACC_MEM_LO`-relative footprint `W = dirtyData[0,1,2] ∪ SP` (`SP` = the fee CPI footprint over the SPL slots `dsS`
— empty when `liqFee = 0`) and the SPL outcome at the vault/dex keys (`hSpl`, produced by
`liq_fee_spl_gen_bridge_pos/_zero` and the transport lemmas), the committed chain satisfies `StepFacts` for the
(outflow) liquidate opcode.  Foreign dexes are covered: `hSpl.2` gives vault-never-debited and `w.dexKey` untouched. -/
theorem liq_stepFacts_of_cert (w : TypedWorld) (hCpi : VerifyCpiHandler) (hB : AgaveTxBounds c metas signers ix)
    (hInv : w.Inv c)
    (b : TxSlotBundle c metas signers ix w.progId 7) (hnd : ∀ i, b.nonDup i = true)
    {s0 sPost : SvmState} (hs0 : s0.mem = b.sPre.mem) {oD oM oP : ChainAcct}
    (o0 : c.accts (b.key 0) = some oD ∧ oD.owner = w.progId ∧ oD.data.size = Dex.size.toNat ∧
      byteArrayReadU32 oD.data 0 = MAGIC_DEX)
    (o1 : c.accts (b.key 1) = some oM ∧ oM.owner = w.progId ∧ oM.data.size = Market.size.toNat ∧
      byteArrayReadU32 oM.data 0 = MAGIC_MARKET)
    (o2 : c.accts (b.key 2) = some oP ∧ oP.owner = w.progId ∧ oP.data.size = PflOff.size.toNat ∧
      byteArrayReadU32 oP.data 0 = MAGIC_PORTFOLIO)
    (wD : metaIsWritable metas (b.key 0) = true) (wM : metaIsWritable metas (b.key 1) = true)
    (wP : metaIsWritable metas (b.key 2) = true)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (mdex : (Market.read s0 (b.dataPtr 1)).dex = b.key 0)
    (pdex : (PortfolioHeader.read s0 (b.dataPtr 2)).dex = b.key 0)
    (hId : DMId s0 sPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)) (fee : Nat)
    (hKeep : b.key 0 = w.dexKey → MktGlobalInv (Market.read s0 (b.dataPtr 1)) →
      DexBucketsConserved (Dex.read s0 (b.dataPtr 0)) → GSum s0 (b.dataPtr 2) →
      MktGlobalInv (Market.read sPost (b.dataPtr 1)) ∧ DexBucketsConserved (Dex.read sPost (b.dataPtr 0)) ∧
      GSum sPost (b.dataPtr 2) ∧ mktFrozenFields (Market.read sPost (b.dataPtr 1)) =
        mktFrozenFields (Market.read s0 (b.dataPtr 1)))
    (hDexAuth : b.key 0 = w.dexKey → MktGlobalInv (Market.read s0 (b.dataPtr 1)) →
      DexBucketsConserved (Dex.read s0 (b.dataPtr 0)) →
      (Dex.read sPost (b.dataPtr 0)).quoteMint = (Dex.read s0 (b.dataPtr 0)).quoteMint ∧
      (Dex.read sPost (b.dataPtr 0)).vaultPda = (Dex.read s0 (b.dataPtr 0)).vaultPda)
    (hV : (Dex.read sPost (b.dataPtr 0)).vaultBalance.toNat + fee = (Dex.read s0 (b.dataPtr 0)).vaultBalance.toNat)
    {dsS : List Nat} (hdsS : ∀ j, j ∈ dsS → j = 3 ∨ j = 5) (SP : Ptr → Prop)
    (hSPsub : ∀ x, SP x → DF c metas signers dsS x)
    (hSPhdr : ∀ j : Nat, j < 7 → j ∈ dsS → ∀ x, SP x →
      ¬ inSpanNat (b.slotPtr j + 40) 32 x ∧ ¬ inSpanNat (b.slotPtr j + 80) 8 x ∧
        ¬ inSpanNat (b.slotPtr j + 88) 4 x)
    (hFoot : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ (b.inDirtyDataSlots [0, 1, 2] x ∨ SP x) →
      sPost.mem x = b.sPre.mem x)
    (hSplTy : ∀ (j : Nat) (hj : j < 7), j ∈ dsS → ∀ o : ChainAcct, c.accts (b.key ⟨j, hj⟩) = some o →
      o.owner = splTokenProgId ∧ o.data.size = 165)
    (hSpl : Percolator.Verify.TypedLiqEnv4.FeeSplOut w c (commitTx c metas signers sPost) fee (b.key 0 = w.dexKey)) :
    StepFacts w (.live .liquidate) c (commitTx c metas signers sPost) := by
  have hL : 7 ≤ metas.length := b.hLen
  let W : Ptr → Prop := fun x => b.inDirtyDataSlots [0, 1, 2] x ∨ SP x
  let ds : List Nat := [0, 1, 2] ++ dsS
  have hWsub : ∀ x, W x → DF c metas signers ds x := by
    rintro x (h | h)
    · exact DF_mono (fun j hj => by simp only [ds, List.mem_append]; exact Or.inl hj)
        (inDirtySlots_sub_DF b (b.inDirtyDataSlots_sub_inDirtySlots h))
    · exact DF_mono (fun j hj => by simp only [ds, List.mem_append]; exact Or.inr hj) (hSPsub x h)
  have hW3 : ∀ i : Nat, i < 3 → ∀ x, inSpanNat (b.slotPtr i) 88 x → ¬ W x := by
    intro i hi x hx hWx
    have hnd' : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; omega)).isDup = false :=
      b.hNonDup ⟨i, by omega⟩ (hnd ⟨i, by omega⟩)
    rcases hWx with h | h
    · exact hdr_not_dirtyData b (dirty := [0, 1, 2]) (i := ⟨i, by omega⟩) (hnd ⟨i, by omega⟩) x
        (by show inSpan (b.slotPtr i) 88 x
            unfold inSpan inSpanNat at *; have : (88 : UInt64).toNat = 88 := rfl; omega) h
    · obtain ⟨j, hj, hjd, hndj, hfull⟩ := hSPsub x h
      have hj3 := hdsS j hjd
      have hij : j ≠ i := by omega
      have hI := serializeTx_slot_info c metas signers ix w.progId hB (j := i) (by omega) hnd'
      have e : b.slotPtr i = accPtr ACC_MEM_LO (txAccSpecs c metas signers) i := rfl
      have hxi : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
          (c.acctOrEmpty (metas[i]'(by omega)).key).data.size x := by
        rw [e] at hx; unfold inSpanNat at hx; unfold inSlotFull inSpanNat; omega
      exact inSlotFull_disjoint_of_ne c metas signers ix w.progId hB hj (by omega) hij hndj hnd' hxi hfull
  have E3 := liq_env3 w hB b hnd hs0 o0 o1 o2 wD wM wP pf mdex pdex hId hFoot hW3
  have hA' : b.key 0 = w.dexKey → MktGlobalInv (Market.read sPost (b.dataPtr 1)) ∧ GSum sPost (b.dataPtr 2) :=
    fun hA => by
      obtain ⟨hM0, hC0, hG0⟩ := E3.casePre hInv hA
      obtain ⟨hM1, -, hG1, -⟩ := hKeep hA hM0 hC0 hG0
      exact ⟨hM1, hG1⟩
  obtain ⟨pD, pM, pP⟩ := E3.uPred_post hA'
  -- SPL-owned dirty slots
  let Y : Pubkey → Prop := fun k => ∃ (j : Nat) (hj : j < 7), j ∈ dsS ∧ k = b.key ⟨j, hj⟩
  have hdsS7 : ∀ j, j ∈ dsS → j < 7 := fun j hj => by rcases hdsS j hj with h | h <;> omega
  have hsub : ∀ (j : Nat) (hj7 : j < 7) (x : Ptr),
      (inSpanNat (b.slotPtr j + 40) 32 x ∨ inSpanNat (b.slotPtr j + 80) 8 x) → inSpan (b.slotPtr j) 88 x := by
    intro j hj7 x hx
    have hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; omega)).isDup = false :=
      b.hNonDup ⟨j, hj7⟩ (hnd ⟨j, hj7⟩)
    have hI := serializeTx_slot_info c metas signers ix w.progId hB (j := j) (by omega) hndj
    have e : b.slotPtr j = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j := rfl
    have h40 : (b.slotPtr j + 40).toNat = (b.slotPtr j).toNat + 40 := by
      rw [e]; exact u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; have := hI.2.1; omega)
    have h80 : (b.slotPtr j + 80).toNat = (b.slotPtr j).toNat + 80 := by
      rw [e]; exact u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; have := hI.2.1; omega)
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    unfold inSpan; unfold inSpanNat at hx
    rcases hx with hx | hx
    · rw [h40] at hx; omega
    · rw [h80] at hx; omega
  have hDirtyUP : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      j ∈ ds → metaIsWritable metas (metas[j]'hj).key = true →
      UPred w (metas[j]'hj).key (readChainAcctFromSlot sPost (metas[j]'hj).key
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).executable) := by
    intro j hj hndj hjd hWrt
    simp only [ds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hjd
    rcases hjd with (rfl | rfl | rfl) | hS
    · exact pD
    · exact pM
    · exact pP
    · have hj7 := hdsS7 j hS
      have hh := slot_hdr_intact_split (progId := w.progId) hB (W := W) hFoot hj hndj
        (fun x hx hWx => by
          rcases hWx with h | h
          · exact hdr_not_dirtyData b (dirty := [0, 1, 2]) (i := ⟨j, hj7⟩) (hnd ⟨j, hj7⟩) x
              (hsub j hj7 x (Or.inl hx)) h
          · exact (hSPhdr j hj7 hS x h).1 hx)
        (fun x hx hWx => by
          rcases hWx with h | h
          · exact hdr_not_dirtyData b (dirty := [0, 1, 2]) (i := ⟨j, hj7⟩) (hnd ⟨j, hj7⟩) x
              (hsub j hj7 x (Or.inr hx)) h
          · exact (hSPhdr j hj7 hS x h).2.1 hx)
      have hsz := (readChainAcctFromSlot_size sPost (metas[j]'hj).key
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).executable).trans hh.2
      have hne : (c.acctOrEmpty (metas[j]'hj).key).data.size ≠ 464 ∧
          (c.acctOrEmpty (metas[j]'hj).key).data.size ≠ 976 := by
        cases hc : c.accts (metas[j]'hj).key with
        | none => unfold Chain.acctOrEmpty; rw [hc]; dsimp only; exact ⟨by simp, by simp⟩
        | some o =>
          have := (hSplTy j hj7 hS o hc).2
          unfold Chain.acctOrEmpty; rw [hc]; dsimp only; omega
      have c2 : Market.size.toNat = 464 := rfl
      have c3 : portfolioLayout.totalSize.toNat = 976 := by rw [portfolioLayout_totalSize]; rfl
      refine ⟨fun ⟨h, _⟩ => ?_, fun ⟨h, _⟩ => ?_⟩
      · have := h.2.1; omega
      · have := h.2.1; omega
  have hFoot' : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x →
      sPost.mem x = (serializeTxWithCpi c metas signers ix w.progId hCpi).mem x := hFoot
  have hUniv := liq_univ w hCpi hB hInv (W := W) (ds := ds) hFoot' hWsub hDirtyUP
  have hUnt : ∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → k ≠ b.key 2 → ¬ False → ¬ Y k →
      c.accts k = some a → (commitTx c metas signers sPost).accts k = some a := by
    intro k a h0 h1 h2 _ hY hk
    have := liq_untouched hB (W := W) (ds := ds) hFoot hWsub (k := k) (fun j hj hndj hkj hjd => by
      simp only [ds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hjd
      rcases hjd with (rfl | rfl | rfl) | hS
      · exact h0 hkj.symm
      · exact h1 hkj.symm
      · exact h2 hkj.symm
      · exact hY ⟨j, hdsS7 j hS, hS, hkj.symm⟩) (fun h => by rw [hk] at h; cases h)
    rw [this]; exact hk
  have E4 : Env4 w c (commitTx c metas signers sPost) (b.key 0) (b.key 1) (b.key 2) oD oM oP _ _ _ s0 sPost
      (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (fun _ => False) Y :=
    { toEnv3 := E3
      xNe := fun _ h => h.elim
      xPfl := fun _ h => h.elim
      yNe := fun k ⟨j, hj, hjd, hk⟩ => by
        have hj3 := hdsS j hjd
        refine ⟨?_, ?_, ?_, fun h => h⟩ <;> rw [hk] <;> intro hEq <;>
          exact b.key_ne (i := ⟨j, hj⟩) (j := ⟨_, by omega⟩) (by simp [Fin.ext_iff]; omega) (hnd _) (hnd _) hEq
      yOld := fun k ⟨j, hj, hjd, hk⟩ o ho => hSplTy j hj hjd o (hk ▸ ho)
      yRet := fun k ⟨j, hj, hjd, hk⟩ o ho hR => by
        subst hk
        have hj3 := hdsS j hjd
        exact liq_yRet_of_split hB (W := W) (A := b.inDirtyDataSlots [0, 1, 2]) (SP := SP) (ds0 := [0, 1, 2])
          hFoot (fun x h => h) (fun x h => inDirtySlots_sub_DF b (b.inDirtyDataSlots_sub_inDirtySlots h))
          (by omega) (b.hNonDup ⟨j, hj⟩ (hnd ⟨j, hj⟩)) (by simp; omega)
          (fun x hx => hSPhdr j hj hjd x hx) ho hR
      untouched := hUnt }
  exact liq_stepFacts_of_env4 hInv E4 fee hKeep hDexAuth hV hUniv hSpl.1 hSpl.2


open Percolator.Verify.TypedTradeWire1 (GSum DMId) in
/-- **Taker (slot 7) readback at `sPost`.**  The committed portfolio at the takeover slot is the slot read from
`sPost`; it is program-owned with `MAGIC_PORTFOLIO`, keeps its `.dex`, and is `PflMmExact` as soon as its guarded
locked-MM sum is exact at `sPost` (`GSum`). -/
theorem liq_taker_env (hB : AgaveTxBounds c metas signers ix) {progId : Pubkey} {sPost : SvmState} {W : Ptr → Prop}
    (hFoot : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x → sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    (h8 : 8 ≤ metas.length)
    (nd7 : ((txAccSpecs c metas signers)[7]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    (wQ : metaIsWritable metas (metas[7]'(by omega)).key = true) {oQ : ChainAcct}
    (hoQ : c.accts (metas[7]'(by omega)).key = some oQ) (ownQ : oQ.owner = progId)
    (szQ : oQ.data.size = PflOff.size.toNat) (magQ : byteArrayReadU32 oQ.data 0 = MAGIC_PORTFOLIO)
    (hWo : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7 + 40) 32 x → ¬ W x)
    (hWl : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7 + 80) 8 x → ¬ W x)
    (sv7 : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) PflOff.size)
    (hMg : (PortfolioHeader.read sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))).magic =
      (pflOf oQ).magic)
    (hDx : (PortfolioHeader.read sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))).dex =
      (pflOf oQ).dex) :
    let aQ := readChainAcctFromSlot sPost (metas[7]'(by omega)).key
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) (c.acctOrEmpty (metas[7]'(by omega)).key).executable
    (commitTx c metas signers sPost).accts (metas[7]'(by omega)).key = some aQ ∧
    IsPflAcct progId oQ ∧ IsPflAcct progId aQ ∧ (pflOf aQ).dex = (pflOf oQ).dex ∧
    (GSum sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) → PflMmExact aQ) := by
  intro aQ
  have hh := slot_hdr_intact_split hB hFoot (j := 7) (by omega) nd7 hWo hWl
  have hAc : c.acctOrEmpty (metas[7]'(by omega)).key = oQ := by unfold Chain.acctOrEmpty; rw [hoQ]
  rw [hAc] at hh
  have hlen : PflOff.size.toNat ≤
      (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7 + ABI.accDataLenOffset)).toNat := by
    rw [hh.2, szQ]; exact Nat.le_refl _
  obtain ⟨hHdr, hLeg⟩ := pfl_readback sPost (metas[7]'(by omega)).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)
    (c.acctOrEmpty (metas[7]'(by omega)).key).executable sv7 hlen
  have hOwn : aQ.owner = progId := hh.1.trans ownQ
  have hSz : aQ.data.size = PflOff.size.toNat :=
    (readChainAcctFromSlot_size sPost _ _ _).trans (hh.2.trans szQ)
  refine ⟨commit_slot_eq sPost (j := 7) (by omega) nd7 wQ, ⟨ownQ, by rw [portfolioLayout_totalSize]; exact szQ, magQ⟩,
    ⟨hOwn, by rw [portfolioLayout_totalSize]; exact hSz, ?_⟩, ?_, fun hg => ?_⟩
  · show (pflOf aQ).magic = MAGIC_PORTFOLIO
    rw [hHdr, hMg]; exact magQ
  · rw [hHdr, hDx]
  · exact TypedCommitAndSplBridge.pflMmExact_of_svmActiveLegSum hHdr hLeg hg


open Percolator.Verify.TypedTradeWire1 (UPred GSum DMId) in
/-- **`liq_stepFacts_of_cert_tk` (mode 1: four program accounts + fee-SPL).**  As `liq_stepFacts_of_cert`, with the
takeover portfolio of slot 7 (`takerPfl`, validated by `liq_taker_cursor_slots`) as the fourth dirty program
account: its data region `DDq` joins the footprint, its header identity (`.magic`/`.dex`) and guarded-sum transport
(`GSum s0 q → GSum sPost q`, under the same-dex invariants) join the certificate. -/
theorem liq_stepFacts_of_cert_tk (w : TypedWorld) (hCpi : VerifyCpiHandler) (hB : AgaveTxBounds c metas signers ix)
    (hInv : w.Inv c)
    (b : TxSlotBundle c metas signers ix w.progId 7) (hnd : ∀ i, b.nonDup i = true)
    {s0 sPost : SvmState} (hs0 : s0.mem = b.sPre.mem) {oD oM oP oQ : ChainAcct}
    (o0 : c.accts (b.key 0) = some oD ∧ oD.owner = w.progId ∧ oD.data.size = Dex.size.toNat ∧
      byteArrayReadU32 oD.data 0 = MAGIC_DEX)
    (o1 : c.accts (b.key 1) = some oM ∧ oM.owner = w.progId ∧ oM.data.size = Market.size.toNat ∧
      byteArrayReadU32 oM.data 0 = MAGIC_MARKET)
    (o2 : c.accts (b.key 2) = some oP ∧ oP.owner = w.progId ∧ oP.data.size = PflOff.size.toNat ∧
      byteArrayReadU32 oP.data 0 = MAGIC_PORTFOLIO)
    (wD : metaIsWritable metas (b.key 0) = true) (wM : metaIsWritable metas (b.key 1) = true)
    (wP : metaIsWritable metas (b.key 2) = true)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (mdex : (Market.read s0 (b.dataPtr 1)).dex = b.key 0)
    (pdex : (PortfolioHeader.read s0 (b.dataPtr 2)).dex = b.key 0)
    (hId : DMId s0 sPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)) (fee : Nat)
    -- the taker slot (slot 7 of the transaction)
    (h8 : 8 ≤ metas.length)
    (nd7 : ((txAccSpecs c metas signers)[7]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    (wQ : metaIsWritable metas (metas[7]'(by omega)).key = true)
    (oQ7 : c.accts (metas[7]'(by omega)).key = some oQ ∧ oQ.owner = w.progId ∧
      oQ.data.size = PflOff.size.toNat ∧ byteArrayReadU32 oQ.data 0 = MAGIC_PORTFOLIO)
    (sv7 : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) PflOff.size)
    (qdex : (PortfolioHeader.read s0 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))).dex =
      b.key 0)
    (hIdQ : (PortfolioHeader.read sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))).magic =
        (PortfolioHeader.read s0 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))).magic ∧
      (PortfolioHeader.read sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))).dex =
        (PortfolioHeader.read s0 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))).dex)
    (hKeep : b.key 0 = w.dexKey → MktGlobalInv (Market.read s0 (b.dataPtr 1)) →
      DexBucketsConserved (Dex.read s0 (b.dataPtr 0)) → GSum s0 (b.dataPtr 2) →
      GSum s0 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) →
      MktGlobalInv (Market.read sPost (b.dataPtr 1)) ∧ DexBucketsConserved (Dex.read sPost (b.dataPtr 0)) ∧
      GSum sPost (b.dataPtr 2) ∧ mktFrozenFields (Market.read sPost (b.dataPtr 1)) =
        mktFrozenFields (Market.read s0 (b.dataPtr 1)) ∧
      GSum sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)))
    (hDexAuth : b.key 0 = w.dexKey → MktGlobalInv (Market.read s0 (b.dataPtr 1)) →
      DexBucketsConserved (Dex.read s0 (b.dataPtr 0)) →
      (Dex.read sPost (b.dataPtr 0)).quoteMint = (Dex.read s0 (b.dataPtr 0)).quoteMint ∧
      (Dex.read sPost (b.dataPtr 0)).vaultPda = (Dex.read s0 (b.dataPtr 0)).vaultPda)
    (hV : (Dex.read sPost (b.dataPtr 0)).vaultBalance.toNat + fee = (Dex.read s0 (b.dataPtr 0)).vaultBalance.toNat)
    {dsS : List Nat} (hdsS : ∀ j, j ∈ dsS → j = 3 ∨ j = 5) (SP : Ptr → Prop)
    (hSPsub : ∀ x, SP x → DF c metas signers dsS x)
    (hSPhdr : ∀ j : Nat, j < 7 → j ∈ dsS → ∀ x, SP x →
      ¬ inSpanNat (b.slotPtr j + 40) 32 x ∧ ¬ inSpanNat (b.slotPtr j + 80) 8 x ∧
        ¬ inSpanNat (b.slotPtr j + 88) 4 x)
    (hFoot : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ (b.inDirtyDataSlots [0, 1, 2] x ∨
        inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))
          ((c.acctOrEmpty (metas[7]'(by omega)).key).data.size + 10240) x ∨ SP x) →
      sPost.mem x = b.sPre.mem x)
    (hSplTy : ∀ (j : Nat) (hj : j < 7), j ∈ dsS → ∀ o : ChainAcct, c.accts (b.key ⟨j, hj⟩) = some o →
      o.owner = splTokenProgId ∧ o.data.size = 165)
    (hSpl : Percolator.Verify.TypedLiqEnv4.FeeSplOut w c (commitTx c metas signers sPost) fee (b.key 0 = w.dexKey)) :
    StepFacts w (.live .liquidate) c (commitTx c metas signers sPost) := by
  obtain ⟨hoQ, ownQ, szQ, magQ⟩ := oQ7
  have hL : 7 ≤ metas.length := b.hLen
  let DDq : Ptr → Prop := fun x =>
    inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))
      ((c.acctOrEmpty (metas[7]'(by omega)).key).data.size + 10240) x
  let W : Ptr → Prop := fun x => b.inDirtyDataSlots [0, 1, 2] x ∨ DDq x ∨ SP x
  let ds : List Nat := [0, 1, 2, 7] ++ dsS
  have hAcQ : c.acctOrEmpty (metas[7]'(by omega)).key = oQ := by unfold Chain.acctOrEmpty; rw [hoQ]
  have hI7 := serializeTx_slot_info c metas signers ix w.progId hB (j := 7) (by omega) nd7
  have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h8' : (8 : UInt64).toNat = 8 := rfl
  have e7p : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7).toNat + 88 :=
    dataPtr_toNat_of_lt (by have := hI7.2.1; omega)
  have h40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7 + 40).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7).toNat + 40 :=
    u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; have := hI7.2.1; omega)
  have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7 + 80).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7).toNat + 80 :=
    u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; have := hI7.2.1; omega)
  have hDDq_full : ∀ x, DDq x → inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)
      (c.acctOrEmpty (metas[7]'(by omega)).key).data.size x := by
    intro x hx
    unfold DDq inSpanNat at hx; unfold inSlotFull inSpanNat; rw [e7p] at hx; omega
  have hWsub : ∀ x, W x → DF c metas signers ds x := by
    rintro x (h | h | h)
    · exact DF_mono (fun j hj => by simp only [ds, List.mem_append]; left; simp at hj ⊢; omega)
        (inDirtySlots_sub_DF b (b.inDirtyDataSlots_sub_inDirtySlots h))
    · exact ⟨7, by omega, by simp [ds], nd7, hDDq_full x h⟩
    · exact DF_mono (fun j hj => by simp only [ds, List.mem_append]; exact Or.inr hj) (hSPsub x h)
  -- a window of any other slot never meets slot 7's full extent
  have hOther7 : ∀ (i : Nat) (hi : i < metas.length) (hndi : ((txAccSpecs c metas signers)[i]'(by
      rw [txAccSpecs_length]; exact hi)).isDup = false), i ≠ 7 → ∀ x,
      inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x →
      ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)
        (c.acctOrEmpty (metas[7]'(by omega)).key).data.size x := fun i hi hndi hne x hx =>
    inSlotFull_disjoint_of_ne c metas signers ix w.progId hB (by omega) hi (Ne.symm hne) nd7 hndi hx
  have hW3 : ∀ i : Nat, i < 3 → ∀ x, inSpanNat (b.slotPtr i) 88 x → ¬ W x := by
    intro i hi x hx hWx
    have hnd' : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; omega)).isDup = false :=
      b.hNonDup ⟨i, by omega⟩ (hnd ⟨i, by omega⟩)
    have hIi := serializeTx_slot_info c metas signers ix w.progId hB (j := i) (by omega) hnd'
    have e : b.slotPtr i = accPtr ACC_MEM_LO (txAccSpecs c metas signers) i := rfl
    have hxi : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
        (c.acctOrEmpty (metas[i]'(by omega)).key).data.size x := by
      rw [e] at hx; unfold inSpanNat at hx; unfold inSlotFull inSpanNat; omega
    rcases hWx with h | h | h
    · exact hdr_not_dirtyData b (dirty := [0, 1, 2]) (i := ⟨i, by omega⟩) (hnd ⟨i, by omega⟩) x
        (by show inSpan (b.slotPtr i) 88 x
            unfold inSpan inSpanNat at *; omega) h
    · exact hOther7 i (by omega) hnd' (by omega) x hxi (hDDq_full x h)
    · obtain ⟨j, hj, hjd, hndj, hfull⟩ := hSPsub x h
      have hj3 := hdsS j hjd
      exact inSlotFull_disjoint_of_ne c metas signers ix w.progId hB hj (by omega) (by omega) hndj hnd' hxi hfull
  have E3 := liq_env3 w hB b hnd hs0 o0 o1 o2 wD wM wP pf mdex pdex hId (W := W) hFoot hW3
  -- taker header spans are never written
  have hWo7 : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7 + 40) 32 x → ¬ W x := by
    intro x hx hWx
    have hxf : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)
        (c.acctOrEmpty (metas[7]'(by omega)).key).data.size x := by
      unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [h40] at hx; omega
    rcases hWx with h | h | h
    · obtain ⟨i, hi, hid, hndi, hfull⟩ := inDirtySlots_sub_DF b (b.inDirtyDataSlots_sub_inDirtySlots h)
      simp at hid
      exact hOther7 i hi hndi (by omega) x hfull hxf
    · unfold DDq inSpanNat at h; unfold inSpanNat at hx; rw [h40] at hx; rw [e7p] at h; omega
    · obtain ⟨j, hj, hjd, hndj, hfull⟩ := hSPsub x h
      have hj3 := hdsS j hjd
      exact hOther7 j hj hndj (by omega) x hfull hxf
  have hWl7 : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7 + 80) 8 x → ¬ W x := by
    intro x hx hWx
    have hxf : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)
        (c.acctOrEmpty (metas[7]'(by omega)).key).data.size x := by
      unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [h80] at hx; omega
    rcases hWx with h | h | h
    · obtain ⟨i, hi, hid, hndi, hfull⟩ := inDirtySlots_sub_DF b (b.inDirtyDataSlots_sub_inDirtySlots h)
      simp at hid
      exact hOther7 i hi hndi (by omega) x hfull hxf
    · unfold DDq inSpanNat at h; unfold inSpanNat at hx; rw [h80] at hx; rw [e7p] at h; omega
    · obtain ⟨j, hj, hjd, hndj, hfull⟩ := hSPsub x h
      have hj3 := hdsS j hjd
      exact hOther7 j hj hndj (by omega) x hfull hxf
  -- pre-state reads of the taker
  have hag : Percolator.Verify.TypedKernelInvPfl.DataAgrees s0
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) oQ := by
    intro off hoff
    have h := hI7.2.2.2.2.2.2.2.2.2 off (by rw [hAcQ, szQ]; exact hoff)
    rw [hAcQ] at h; rw [hs0]; exact h.symm
  have hdrQ := chain_hdr_eq_read sv7 hag
  have hFoot' : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x →
      sPost.mem x = (serializeTx c metas signers ix w.progId).mem x := hFoot
  have TE := liq_taker_env hB hFoot' h8 nd7 wQ hoQ ownQ szQ magQ hWo7 hWl7 sv7
    (hIdQ.1.trans (congrArg PortfolioHeader.magic hdrQ.symm)) (hIdQ.2.trans (congrArg PortfolioHeader.dex hdrQ.symm))
  -- same-dex guarded sum of the taker before the step
  have hGq0 : b.key 0 = w.dexKey →
      GSum s0 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) := by
    intro hA
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hPf⟩ := hInv
    have pm := hPf (metas[7]'(by omega)).key oQ hoQ ⟨ownQ, by rw [portfolioLayout_totalSize]; exact szQ, magQ⟩
      (by rw [hdrQ, qdex]; exact hA)
    exact Percolator.Verify.TypedTradeWire1.dmp_gsum_of_pflMmExact hdrQ
      (fun j hj => chain_leg_eq_read sv7 hag hj) pm
  have hKeep3 : b.key 0 = w.dexKey → MktGlobalInv (Market.read s0 (b.dataPtr 1)) →
      DexBucketsConserved (Dex.read s0 (b.dataPtr 0)) → GSum s0 (b.dataPtr 2) →
      MktGlobalInv (Market.read sPost (b.dataPtr 1)) ∧ DexBucketsConserved (Dex.read sPost (b.dataPtr 0)) ∧
      GSum sPost (b.dataPtr 2) ∧ mktFrozenFields (Market.read sPost (b.dataPtr 1)) =
        mktFrozenFields (Market.read s0 (b.dataPtr 1)) := fun hA hM hC hG => by
    obtain ⟨r1, r2, r3, r4, -⟩ := hKeep hA hM hC hG (hGq0 hA)
    exact ⟨r1, r2, r3, r4⟩
  have hA' : b.key 0 = w.dexKey → MktGlobalInv (Market.read sPost (b.dataPtr 1)) ∧ GSum sPost (b.dataPtr 2) :=
    fun hA => by
      obtain ⟨hM0, hC0, hG0⟩ := E3.casePre hInv hA
      obtain ⟨hM1, -, hG1, -⟩ := hKeep3 hA hM0 hC0 hG0
      exact ⟨hM1, hG1⟩
  obtain ⟨pD, pM, pP⟩ := E3.uPred_post hA'
  have hAQ : UPred w (metas[7]'(by omega)).key (readChainAcctFromSlot sPost (metas[7]'(by omega)).key
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) (c.acctOrEmpty (metas[7]'(by omega)).key).executable) := by
    obtain ⟨-, -, hPa, hdd, hmm⟩ := TE
    refine ⟨fun ⟨h, _⟩ => ?_, fun ⟨_, hd⟩ => hmm ?_⟩
    · exact absurd (hPa.2.1.symm.trans h.2.1) Percolator.Verify.TypedTradeWire1.sz_mp.symm
    · have hA : b.key 0 = w.dexKey := by rw [hdd, hdrQ, qdex] at hd; exact hd
      obtain ⟨hM0, hC0, hG0⟩ := E3.casePre hInv hA
      obtain ⟨-, -, -, -, hq⟩ := hKeep hA hM0 hC0 hG0 (hGq0 hA)
      exact hq
  let Y : Pubkey → Prop := fun k => ∃ (j : Nat) (hj : j < 7), j ∈ dsS ∧ k = b.key ⟨j, hj⟩
  have hdsS7 : ∀ j, j ∈ dsS → j < 7 := fun j hj => by rcases hdsS j hj with h | h <;> omega
  have hsub : ∀ (j : Nat) (hj7 : j < 7) (x : Ptr),
      (inSpanNat (b.slotPtr j + 40) 32 x ∨ inSpanNat (b.slotPtr j + 80) 8 x) → inSpan (b.slotPtr j) 88 x := by
    intro j hj7 x hx
    have hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; omega)).isDup = false :=
      b.hNonDup ⟨j, hj7⟩ (hnd ⟨j, hj7⟩)
    have hI := serializeTx_slot_info c metas signers ix w.progId hB (j := j) (by omega) hndj
    have e : b.slotPtr j = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j := rfl
    have h40' : (b.slotPtr j + 40).toNat = (b.slotPtr j).toNat + 40 := by
      rw [e]; exact u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; have := hI.2.1; omega)
    have h80' : (b.slotPtr j + 80).toNat = (b.slotPtr j).toNat + 80 := by
      rw [e]; exact u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; have := hI.2.1; omega)
    unfold inSpan; unfold inSpanNat at hx
    rcases hx with hx | hx
    · rw [h40'] at hx; omega
    · rw [h80'] at hx; omega
  have hDirtyUP : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      j ∈ ds → metaIsWritable metas (metas[j]'hj).key = true →
      UPred w (metas[j]'hj).key (readChainAcctFromSlot sPost (metas[j]'hj).key
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).executable) := by
    intro j hj hndj hjd hWrt
    simp only [ds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hjd
    rcases hjd with (rfl | rfl | rfl | rfl) | hS
    · exact pD
    · exact pM
    · exact pP
    · exact hAQ
    · have hj7 := hdsS7 j hS
      have hh := slot_hdr_intact_split (progId := w.progId) hB (W := W) hFoot hj hndj
        (fun x hx hWx => by
          rcases hWx with h | h | h
          · exact hdr_not_dirtyData b (dirty := [0, 1, 2]) (i := ⟨j, hj7⟩) (hnd ⟨j, hj7⟩) x
              (hsub j hj7 x (Or.inl hx)) h
          · have hI := serializeTx_slot_info c metas signers ix w.progId hB (j := j) hj hndj
            have hIe : b.slotPtr j = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j := rfl
            have hxf : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
                (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
              have := hsub j hj7 x (Or.inl hx); rw [hIe] at this
              unfold inSpan at this; unfold inSlotFull inSpanNat; omega
            exact hOther7 j hj hndj (by have := hdsS j hS; omega) x hxf (hDDq_full x h)
          · exact (hSPhdr j hj7 hS x h).1 hx)
        (fun x hx hWx => by
          rcases hWx with h | h | h
          · exact hdr_not_dirtyData b (dirty := [0, 1, 2]) (i := ⟨j, hj7⟩) (hnd ⟨j, hj7⟩) x
              (hsub j hj7 x (Or.inr hx)) h
          · have hI := serializeTx_slot_info c metas signers ix w.progId hB (j := j) hj hndj
            have hIe : b.slotPtr j = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j := rfl
            have hxf : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
                (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
              have := hsub j hj7 x (Or.inr hx); rw [hIe] at this
              unfold inSpan at this; unfold inSlotFull inSpanNat; omega
            exact hOther7 j hj hndj (by have := hdsS j hS; omega) x hxf (hDDq_full x h)
          · exact (hSPhdr j hj7 hS x h).2.1 hx)
      have hsz := (readChainAcctFromSlot_size sPost (metas[j]'hj).key
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).executable).trans hh.2
      have hne : (c.acctOrEmpty (metas[j]'hj).key).data.size ≠ 464 ∧
          (c.acctOrEmpty (metas[j]'hj).key).data.size ≠ 976 := by
        cases hc : c.accts (metas[j]'hj).key with
        | none => unfold Chain.acctOrEmpty; rw [hc]; dsimp only; exact ⟨by simp, by simp⟩
        | some o =>
          have := (hSplTy j hj7 hS o hc).2
          unfold Chain.acctOrEmpty; rw [hc]; dsimp only; omega
      have c2 : Market.size.toNat = 464 := rfl
      have c3 : portfolioLayout.totalSize.toNat = 976 := by rw [portfolioLayout_totalSize]; rfl
      refine ⟨fun ⟨h, _⟩ => ?_, fun ⟨h, _⟩ => ?_⟩
      · have := h.2.1; omega
      · have := h.2.1; omega
  have hFoot'' : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x →
      sPost.mem x = (serializeTxWithCpi c metas signers ix w.progId hCpi).mem x := hFoot
  have hUniv := liq_univ w hCpi hB hInv (W := W) (ds := ds) hFoot'' hWsub hDirtyUP
  have hUnt : ∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → k ≠ b.key 2 → ¬ (k = (metas[7]'(by omega)).key) → ¬ Y k →
      c.accts k = some a → (commitTx c metas signers sPost).accts k = some a := by
    intro k a h0 h1 h2 hX hY hk
    have := liq_untouched hB (W := W) (ds := ds) hFoot hWsub (k := k) (fun j hj hndj hkj hjd => by
      simp only [ds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hjd
      rcases hjd with (rfl | rfl | rfl | rfl) | hS
      · exact h0 hkj.symm
      · exact h1 hkj.symm
      · exact h2 hkj.symm
      · exact hX hkj.symm
      · exact hY ⟨j, hdsS7 j hS, hS, hkj.symm⟩) (fun h => by rw [hk] at h; cases h)
    rw [this]; exact hk
  have key7 : ∀ (i : Nat) (hi : i < 7), (metas[i]'(by omega)).key ≠ (metas[7]'(by omega)).key := fun i hi =>
    txAccSpecs_nonDup_key_ne c metas signers (by omega) (by omega) (by omega)
      (b.hNonDup ⟨i, by omega⟩ (hnd ⟨i, by omega⟩)) nd7
  have E4 : Env4 w c (commitTx c metas signers sPost) (b.key 0) (b.key 1) (b.key 2) oD oM oP _ _ _ s0 sPost
      (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (fun k => k = (metas[7]'(by omega)).key) Y :=
    { toEnv3 := E3
      xNe := fun k hk => by
        subst hk
        exact ⟨fun h => key7 0 (by omega) h.symm, fun h => key7 1 (by omega) h.symm,
          fun h => key7 2 (by omega) h.symm⟩
      xPfl := fun k hk => by
        subst hk
        exact ⟨oQ, _, hoQ, TE.1, TE.2.1, TE.2.2.1, TE.2.2.2.1⟩
      yNe := fun k ⟨j, hj, hjd, hk⟩ => by
        have hj3 := hdsS j hjd
        subst hk
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hEq
        · exact b.key_ne (i := ⟨j, hj⟩) (j := 0) (by simp [Fin.ext_iff]; omega) (hnd _) (hnd _) hEq
        · exact b.key_ne (i := ⟨j, hj⟩) (j := 1) (by simp [Fin.ext_iff]; omega) (hnd _) (hnd _) hEq
        · exact b.key_ne (i := ⟨j, hj⟩) (j := 2) (by simp [Fin.ext_iff]; omega) (hnd _) (hnd _) hEq
        · exact key7 j hj hEq
      yOld := fun k ⟨j, hj, hjd, hk⟩ o ho => hSplTy j hj hjd o (hk ▸ ho)
      yRet := fun k ⟨j, hj, hjd, hk⟩ o ho hR => by
        subst hk
        have hj3 := hdsS j hjd
        exact liq_yRet_of_split hB (W := W) (A := fun x => b.inDirtyDataSlots [0, 1, 2] x ∨ DDq x) (SP := SP)
          (ds0 := [0, 1, 2, 7]) hFoot
          (fun x h => by rcases h with h | h | h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h)
          (fun x h => by
            rcases h with h | h
            · exact DF_mono (fun j hj => by simp at hj ⊢; omega)
                (inDirtySlots_sub_DF b (b.inDirtyDataSlots_sub_inDirtySlots h))
            · exact ⟨7, by omega, by simp, nd7, hDDq_full x h⟩)
          (by omega) (b.hNonDup ⟨j, hj⟩ (hnd ⟨j, hj⟩)) (by simp; omega)
          (fun x hx => hSPhdr j hj hjd x hx) ho hR
      untouched := fun k a h0 h1 h2 hX hY hk => hUnt k a h0 h1 h2 hX hY hk }
  exact liq_stepFacts_of_env4 hInv E4 fee hKeep3 hDexAuth hV hUniv hSpl.1 hSpl.2


open Percolator.Verify.TypedLiqMode1 (TakerGuards) in
/-- `liq_taker_cursor_slots` for a footprint stated relative to `ACC_MEM_LO` only (the shape that survives the fee
CPI, whose spec says nothing below `ACC_MEM_LO`): instantiate `W' x := W x ∨ x < ACC_MEM_LO`. -/
theorem liq_taker_cursor_slots_acc (hB : AgaveTxBounds c metas signers ix) (hCpi : VerifyCpiHandler)
    (b : TxSlotBundle c metas signers ix progId 7) (hnd : ∀ i, b.nonDup i = true)
    {sF : SvmState} {W : Ptr → Prop}
    (hFoot : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x →
      sF.mem x = (serializeTxWithCpi c metas signers ix progId hCpi).mem x)
    (hW : ∀ x, W x → x.toNat < (b.slotPtr 6).toNat)
    (hK0 : ∀ x, inSpan (AccountView.keyPtr (b.slotPtr 0)) 32 x → ¬ W x)
    (h9 : 9 ≤ metas.length)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hS0 : Dex.size.toNat ≤ (b.acct 0).data.size) (hS1 : Market.size.toNat ≤ (b.acct 1).data.size)
    (hS2 : PflOff.size.toNat ≤ (b.acct 2).data.size)
    {lq lo : AccountView}
    (hc1 : AccountView.nextCursor (b.slotPtr 6) sF = .ok lq sF)
    (hc2 : AccountView.nextCursor lq sF = .ok lo sF)
    (hg : TakerGuards (b.slotPtr 0) (b.slotPtr 2) lq lo b.progIdPtr sF) :
    TakerSlots c metas signers ix progId hCpi h9 lq lo ∧
    TakerGeom (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (AccountView.dataPtr lq)
      (AccountView.keyPtr (b.slotPtr 1)) := by
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have nd6 : ((txAccSpecs c metas signers)[6]'(by rw [txAccSpecs_length]; omega)).isDup = false :=
    b.hNonDup ⟨6, by omega⟩ (hnd ⟨6, by omega⟩)
  have nd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; omega)).isDup = false :=
    b.hNonDup ⟨0, by omega⟩ (hnd ⟨0, by omega⟩)
  have hI6 := serializeTx_slot_info c metas signers ix progId hB (j := 6) (by omega) nd6
  have hI0 := serializeTx_slot_info c metas signers ix progId hB (j := 0) (by omega) nd0
  have e6 : b.slotPtr 6 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6 := rfl
  have e0 : b.slotPtr 0 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 := rfl
  have hKp : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 8 :=
    keyPtr_toNat_of_lt (by have := hI0.2.1; omega)
  refine liq_taker_cursor_slots hB hCpi b hnd (W := fun x => W x ∨ x.toNat < ACC_MEM_LO.toNat) ?_ ?_ ?_ h9 pf hS0 hS1 hS2
    hc1 hc2 hg
  · intro x hx
    have hx' : ¬ (x.toNat < STACK_MEM_HI.toNat ∨ (W x ∨ x.toNat < ACC_MEM_LO.toNat)) := hx
    have h1 : ¬ W x := fun h => hx' (Or.inr (Or.inl h))
    have h2 : ¬ x.toNat < ACC_MEM_LO.toNat := fun h => hx' (Or.inr (Or.inr h))
    exact hFoot x (Nat.le_of_not_lt h2) h1
  · rintro x (h | h)
    · exact hW x h
    · have := hI6.1; rw [e6]; omega
  · intro x hx hWx
    rcases hWx with h | h
    · exact hK0 x hx h
    · rw [e0] at hx; unfold inSpan at hx; omega


end Glue


end Cursor

end Percolator.Verify.TypedLiqEnv4
